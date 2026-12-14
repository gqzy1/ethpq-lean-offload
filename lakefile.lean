import Lake
open Lake DSL
package offload
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
require VCVio from git "https://github.com/Verified-zkEVM/VCVio.git" @ "de1c84d6a948a3f7f6b379d94dd4358904188b34"
require EthLib from git "https://github.com/ethereum/EthLib.git" @ "7e6e4b9152463e04e21d1597bcfcd17cd3ca823c"
@[default_target]
lean_lib Offload
