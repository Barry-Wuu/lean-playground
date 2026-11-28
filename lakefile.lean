import Lake
open Lake DSL

package playground

@[default_target]
lean_lib Playground

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"
