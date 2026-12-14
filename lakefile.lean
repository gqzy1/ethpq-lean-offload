import Lake
open Lake DSL
package offload
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
require VCVio from git "https://github.com/Verified-zkEVM/VCVio.git" @ "de1c84d6a948a3f7f6b379d94dd4358904188b34"
-- EthLib's lean-xmss-security/statement deps require `common`/`fast_fields`
-- by relative path inside their leanVM clone; Lake's sparse subdir checkout
-- omits ../common, so materialise those packages explicitly first
-- (Lake keeps one copy of each package name).
require fast_fields from git "https://github.com/leanEthereum/leanVM" @ "7784c66c30b7dd8e06423058190a7cb4f73511ef" / "formal/fast_fields"
require common from git "https://github.com/leanEthereum/leanVM" @ "7784c66c30b7dd8e06423058190a7cb4f73511ef" / "formal/common"
require statement from git "https://github.com/leanEthereum/leanVM" @ "7784c66c30b7dd8e06423058190a7cb4f73511ef" / "formal/Statement"
require «lean-xmss-security» from git "https://github.com/leanEthereum/leanVM" @ "7784c66c30b7dd8e06423058190a7cb4f73511ef" / "formal/lean_xmss"
require EthLib from git "https://github.com/ethereum/EthLib.git" @ "7e6e4b9152463e04e21d1597bcfcd17cd3ca823c"
@[default_target]
lean_lib Offload
