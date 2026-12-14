# ethpq-lean-offload
GitHub Actions compile offload for ethPQ Lean artifacts: exact canonical bytes (limit 32768), export bytes, node count. Lean 4.36.0, Mathlib pinned fc4f59e, pnp verifier pinned 93453dc4. No secrets, no wallet, permissions contents:read only.
Run: Actions -> lean-check -> Run workflow. Input a public raw artifact URL, or commit artifact JSON under artifacts/ and give its path.
