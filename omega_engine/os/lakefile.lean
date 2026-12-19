import Lake
open Lake DSL

package oeos where
  version := v!"0.1.0"

lean_lib OS where
  roots := #[`OS]

@[default_target]
lean_exe Tests where
  root := `Tests
