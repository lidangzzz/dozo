import Lake
open Lake DSL

package erdos40 where
  version := v!"0.1.0"

@[default_target]
lean_lib Erdos40 where
  roots := #[`Erdos40]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.12.0"

@[default_target]
lean_exe erdos40 where
  root := `Main
