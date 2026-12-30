import Lean

-- Export-IR v2 fixture: expressions of depth ≥ 1600 built directly as kernel
-- terms (the surface parser is not the point), plus one `mdata` node and
-- alternating binder annotations / `let` dependency flags.

open Lean Elab Command

run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  let mut e : Expr := mkConst ``Nat.zero
  for _ in [0:2000] do
    e := mkApp (mkConst ``Nat.succ) e
  addDecl (.defnDecl { name := `ExpV2Deep.deepApp, levelParams := [], type := nat, value := e, hints := .abbrev, safety := .safe })
  let mut body : Expr := .bvar 1599
  let mut ty : Expr := nat
  for i in [0:1600] do
    let b := if i % 3 == 0 then BinderInfo.default else if i % 3 == 1 then .implicit else .strictImplicit
    body := .lam `x nat body b
    ty := .forallE `x nat ty b
  addDecl (.defnDecl { name := `ExpV2Deep.deepLam, levelParams := [], type := ty, value := body, hints := .abbrev, safety := .safe })
  let mut le : Expr := .bvar 0
  for i in [0:1600] do
    let v := if i == 1599 then mkConst ``Nat.zero else .bvar 0
    le := .letE `y nat v le (i % 2 == 0)
  addDecl (.defnDecl { name := `ExpV2Deep.deepLet, levelParams := [], type := nat, value := le, hints := .abbrev, safety := .safe })
  let md : Expr := .mdata (KVMap.empty.insert `fixture (.ofNat 1)) (mkConst ``Nat.zero)
  addDecl (.defnDecl { name := `ExpV2Deep.withMData, levelParams := [], type := nat, value := md, hints := .abbrev, safety := .safe })
