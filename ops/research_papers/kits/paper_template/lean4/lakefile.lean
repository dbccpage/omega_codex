import Lake
open Lake DSL

package «{{PAPER_SLUG}}» where
  version := v!"1.0.0"

@[default_target]
lean_lib «Core» where
  srcDir := "."
  roots := #[`Core]
