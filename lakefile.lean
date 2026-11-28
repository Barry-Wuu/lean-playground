import Lake
open Lake DSL

package «playground» {}

@[inline]
lean_lib Playground where
  roots := #[`Playground]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"
