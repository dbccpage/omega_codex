import SourceConversions
import EmptyElimination
import NativeReplay

namespace Owe200.CoreModel.Source

open Lean Lean4Lean Owe200.CorrectedHost Owe200.DeclarationBridge Owe200.PublishedPrinciples

private def extended : VEnv := (build EmptyElimination.base ordinaryCases).getD .empty

theorem example_stream : build EmptyElimination.base ordinaryCases = some extended := by rfl

/-- The native example includes all three ordinary declaration modes, even
    though the conservation theorem applies to streams of arbitrary length. -/
theorem extended_consistency (V : Type u) [ConLeche.SetTheory V] {U} :
    ¬ ∃ p, extended.HasType U [] p (.const ``False []) :=
  EmptyElimination.no_false V (certified_stream example_stream)

#print axioms example_stream
#print axioms extended_consistency

run_cmd do
  let declarations := [sourceDecl% False] ++ ordinaryCases
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  unless seed.constants.toList.isEmpty && seed.header.trustLevel == 0 && !seed.quotInit do
    throwError "Expected an empty trust-zero environment"
  let some kernel := Owe200.TargetEnvironment.replay seed declarations | throwError "Replay failed"
  let some (.recInfo recursor) := kernel.find? ``False.rec | throwError "Missing False.rec"
  unless recursor.all == [``False] && recursor.levelParams.length == 1 && !recursor.isUnsafe &&
      recursor.numParams == 0 && recursor.numIndices == 0 && recursor.numMotives == 1 &&
      recursor.numMinors == 0 && recursor.rules.isEmpty &&
      decide (lower recursor.levelParams recursor.type = some EmptyElimination.recursorHeader.type) do
    throwError "The corrected recursor differs from the virtual header"
  logInfo "False.rec: exact dependent signature, one motive, zero branches and zero computation rules"
  let aId : FVarId := ⟨`A⟩
  let xId : FVarId := ⟨`x⟩
  let zId : FVarId := ⟨`z⟩
  let fId : FVarId := ⟨`f⟩
  let a := mkFVar aId
  let x := mkFVar xId
  let z := mkFVar zId
  let f := mkFVar fId
  let u := mkLevelParam `u
  let binding := fun (id : FVarId) (ty : Expr) => (⟨id, ty, none⟩ : Binding)
  let ctx := [binding aId (mkSort u), binding xId a]
  let idFn := mkLambda `y .default a (mkBVar 0)
  let idApp := mkApp idFn x
  let ty := mkForall `y .default a a
  let eta := mkLambda `y .default a (mkApp f (mkBVar 0))
  let letX := Expr.letE `y a x (mkBVar 0) false
  let prop := [binding aId (mkSort 0), binding xId a, binding zId a]
  let forward := fun (rule : Rule) (next : Expr) => (⟨rule, .forward, next⟩ : Step Expr)
  let backward := fun (rule : Rule) (next : Expr) => (⟨rule, .backward, next⟩ : Step Expr)
  let compare := fun (label : String) (ps : List Name) (bs : List Binding) (l r A : Expr)
      (path : List (Step Expr)) (native cert : Bool) => do
    let seen ← Owe200.TargetEnvironment.run declarations ps bs l r A
    let built := (certificate (Definitions.ofBuild example_stream) ps bs l r A path).isSome
    unless seen == native && built == cert do
      throwError "{label}: observed {seen}, certified {built}, expected {native}, {cert}"
    logInfo m!"{label}: native {seen}, certificate {built}"
  compare "open beta" [`u] ctx idApp x a [forward .beta x] true true
  compare "open eta with an older type variable" [`u] (ctx ++ [binding fId ty]) eta f ty
    [forward .eta f] true true
  compare "proof irrelevance for different proof variables" [] prop x z a [forward .proofIrrel z] true true
  compare "zeta of a typed expression" [`u] ctx letX x a [forward .beta x] true true
  compare "reverse beta and transitivity" [`u] ctx idApp letX a [forward .beta x, backward .beta letX] true true
  compare "a local definition under a later binder" [`u] (ctx ++ [⟨zId, a, some x⟩, binding fId ty])
    (mkLambda `y .default a z) (mkLambda `y .default a x) ty [] true true
  compare "wrong endpoint for data" [`u] (ctx ++ [binding zId a]) idApp z a [forward .beta z] false false
  compare "respect declared result type" [`u] ctx idApp x (mkSort u) [forward .beta x] false false
  compare "reject an ill-typed local definition" [`u] (ctx ++ [⟨zId, a, some a⟩]) x x a [] false false
  let globalIdentity := mkLambda `T .default (mkSort u) (mkLambda `v .default (mkBVar 0) (mkBVar 0))
  let named := mkApp2 (mkConst ``idFamily [u]) a x
  let expanded := mkApp2 globalIdentity a x
  compare "delta under two applications then two beta steps" [`u] ctx named x a
    [forward (.app (.app (.delta 0) .refl) .refl) expanded,
     forward (.app .beta .refl) idApp, forward .beta x] true true
  compare "a delta step naming the wrong stream entry" [`u] ctx named expanded a
    [forward (.app (.app (.delta 1) .refl) .refl) expanded] true false
  let opaqueUse := mkApp2 (mkConst ``keepData [u]) a x
  compare "an opaque declaration supplies no delta equation" [`u] ctx opaqueUse expanded a
    [forward (.app (.app (.delta 2) .refl) .refl) expanded] false false
  let bot := mkConst ``False
  let eliminate := mkApp2 (mkConst ``False.rec [Level.zero]) (mkLambda `h .default bot bot) x
  let headerOnly : Definitions EmptyProposition.base := ⟨_, [], .nil⟩
  unless (certificate headerOnly [] [binding xId bot] eliminate eliminate bot []).isNone do
    throwError "An uninstalled recursor was unexpectedly certified"
  compare "dependent empty elimination with a beta-converted result type" [] [binding xId bot]
    eliminate eliminate bot [] true true
  let mId : FVarId := ⟨`m⟩
  let m := mkFVar mId
  let dataCtx := [binding mId (mkForall `h .default bot (mkSort u)), binding xId bot]
  let dataElim := mkApp2 (mkConst ``False.rec [u]) m x
  compare "empty elimination into a variable motive universe" [`u] dataCtx
    dataElim dataElim (mkApp m x) [] true true

end Owe200.CoreModel.Source
