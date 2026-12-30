import Lake
open Lake DSL

package «Teorema490NormasMod625» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema490NormasMod625»

lean_lib «Teorema490NormasMod625Verificado»
