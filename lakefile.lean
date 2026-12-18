import Lake
open Lake DSL

package ReversibleReconstruction where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

lean_lib TetraStereo where
  globs := #[.submodules `TetraStereo]

@[default_target] lean_lib Challenge
@[default_target] lean_lib Solution
