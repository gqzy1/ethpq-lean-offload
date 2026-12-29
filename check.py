#!/usr/bin/env python3
"""Exact local canonical-statement size for an ethPQ formal artifact, no Docker.

Replicates the hosted verifier's measurement (pnp lean/full_lean/export.py
`semantics`): assemble the bundle exactly as verify_full_lean does
(import Init + artifact imports, source wrapped in namespace B_<bundle_hash>),
compile with the pinned Lean 4.36.0 toolchain against the locally built
policy libraries, export with `leanexport` (theorem + primitives + axioms,
same targets as export_candidate), then render with pnp's own `semantics`
with the 32,768-byte budget lifted so the exact byte count is reported
even when over the limit.

Trusted set: hosted audit trusts baseline constants (exported names that
exist in the imported-library environment) plus disclosed dependency
constants. Locally we approximate baseline as every exported constant
outside the bundle namespace. Difference vs hosted: reserved-name
realizations generated during candidate elaboration under a trusted prefix
(e.g. equation lemmas) are realized into the hosted baseline, so hosted
renders them by name; here they are expanded, which can only over-count.
Dependencies (bundle.dependencies non-empty) are not supported yet.

Usage: canonical-size.py ARTIFACT.json [--pnp DIR] [--json] [--top N]
Exit code: 0 if <= 32768, 2 if over, 1 on error.
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
LIMIT = 32768
PRIMITIVES = ['Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.pow', 'Nat.gcd', 'Nat.div', 'Nat.mod',
              'Nat.beq', 'Nat.ble', 'Nat.land', 'Nat.lor', 'Nat.xor', 'Nat.shiftLeft',
              'Nat.shiftRight', 'String.ofList', 'Char.ofNat', 'List', 'eagerReduce',
              'Nat', 'String', 'String.mk', 'Char', 'optParam', 'autoParam', 'semiOutParam',
              'outParam', 'Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind']
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']


def lean_path():
    if os.environ.get('OFFLOAD_LEAN_PATH'):
        return os.environ['OFFLOAD_LEAN_PATH']
    paths=[]
    for cand in sorted(Path('.lake/packages').glob('*/.lake/build/lib/lean'))+[Path('.lake/build/lib/lean')]:
        if cand.is_dir(): paths.append(str(cand.resolve()))
    return ':'.join(paths)


def toolchain_bin(name):
    hits = sorted(Path.home().glob(f'.elan/toolchains/*v4.36.0/bin/{name}'))
    if hits: return str(hits[0])
    import shutil
    w=shutil.which(name)
    if not w: raise SystemExit(f'{name} not found')
    return w


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('artifact')
    ap.add_argument('--pnp', default=os.environ.get('PNP_DIR','pnp'))
    ap.add_argument('--json', action='store_true')
    ap.add_argument('--top', type=int, default=8, help='largest definition lines to show')
    args = ap.parse_args()

    pnp_lean = Path(args.pnp) / 'lean'
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(pnp_lean))
    from full_lean.bundle import assemble, load_closure, theorem
    from full_lean import export as ex

    # pnp format normalization: hosted bundle hash is over these exact bytes.
    raw = (json.dumps(json.loads(Path(args.artifact).read_bytes()),
                      ensure_ascii=False, indent=2) + '\n').encode()
    root, artifacts, order = load_closure(
        raw, b'{\n  "version": 1,\n  "artifacts": []\n}\n', policy_version=7)
    if order:
        raise SystemExit('artifacts with dependencies not supported yet')
    source, imports = assemble([root], policy_version=7)
    target = theorem(root)
    prefix = target.split('.')[0]

    toolchain = str(Path(toolchain_bin('lean')).parent)
    env = dict(os.environ, LEAN_PATH=lean_path(),
               PATH=toolchain + ':' + os.environ.get('PATH', ''))
    with tempfile.TemporaryDirectory(prefix='canonical-size-') as td:
        td = Path(td)
        (td / 'Candidate.lean').write_bytes(source)
        compile_cmd = [toolchain_bin('lean'), f'--root={td}', '--trust=0',
                       '-DmaxHeartbeats=2000000', '-o', str(td / 'Candidate.olean'),
                       str(td / 'Candidate.lean')]
        r = subprocess.run(compile_cmd, env=env, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write((r.stdout+r.stderr)[-8000:])
            raise SystemExit('local compile failed')
        env2 = dict(env, LEAN_PATH=f"{td}:{env['LEAN_PATH']}")
        export_cmd = [toolchain_bin('leanexport'), 'Candidate', '--', target,
                      *PRIMITIVES, *AXIOMS]
        with open(td / 'proof.ndjson', 'wb') as out:
            r = subprocess.run(export_cmd, env=env2, stdout=out,
                               stderr=subprocess.PIPE, text=True)
        if r.returncode != 0:
            sys.stderr.write((r.stdout+r.stderr)[-8000:])
            raise SystemExit('leanexport failed')
        export_bytes=(td/'proof.ndjson').stat().st_size
        if os.environ.get('CANONICAL_EXPORT_LEAN_VERSION'):
            # Disclosed: exporter is verbatim lean4 v4.36.0 LeanExport source
            # compiled under v4.33.1 (policy library oleans are v4.33.1);
            # only the meta version stamp differs. Rewrite stamp so pnp
            # semantics render (version-agnostic) can run; graph unchanged.
            lines=(td/'proof.ndjson').read_bytes().split(b'\n',1)
            meta=json.loads(lines[0]); print('export meta lean', meta.get('lean'))
            meta['lean']['version']='4.36.0'
            (td/'proof.ndjson').write_bytes(json.dumps(meta).encode()+b'\n'+lines[1])
        cand = ex.Export.read(td / 'proof.ndjson',
                              max_export=ex.V7_MAX_EXPORT, max_nodes=ex.V7_MAX_NODES)

    trusted = {n for n in cand.constants if not ex.in_bundle_namespace(n, prefix)}
    ex.MAX_STATEMENT = 10 ** 9  # lift budget: report exact size even if over
    statement, stmt_hash, def_hash, _ = ex.semantics(cand, target, trusted)
    size = len(statement.encode('utf-8'))
    lines = statement.split('\n')
    defs = sorted(((len(l.encode('utf-8')), l.split(' : ')[0]) for l in lines[1:]),
                  reverse=True)
    result = {
        'artifact': args.artifact, 'theorem': target, 'imports': imports,
        'canonical_bytes': size, 'limit': LIMIT, 'over_by': max(0, size - LIMIT),
        'pass': size <= LIMIT and export_bytes <= ex.V7_MAX_EXPORT and len(cand.nodes) <= ex.V7_MAX_NODES,
        'export_bytes': export_bytes, 'export_limit': ex.V7_MAX_EXPORT,
        'nodes': len(cand.nodes), 'nodes_limit': ex.V7_MAX_NODES, 'definition_lines': len(lines) - 1,
        'theorem_line_bytes': len(lines[0].encode('utf-8')),
        'top_definitions': [{'bytes': b, 'decl': d} for b, d in defs[:args.top]],
        'statement_hash': stmt_hash,
    }
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"{'PASS' if result['pass'] else 'FAIL'} canonical {size} B "
              f"(limit {LIMIT}, {'headroom ' + str(LIMIT - size) if result['pass'] else 'over by ' + str(size - LIMIT)})")
        print(f"theorem line {result['theorem_line_bytes']} B, "
              f"{result['definition_lines']} definition/rule lines")
        for d in result['top_definitions']:
            print(f"  {d['bytes']:>7} B  {d['decl']}")
    return 0 if result['pass'] else 2


if __name__ == '__main__':
    raise SystemExit(main())
