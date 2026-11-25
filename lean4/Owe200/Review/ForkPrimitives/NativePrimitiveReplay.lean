import PrimitiveForward
import IffProjections
import PrimitiveIndependence

namespace Owe200.ForkSets.Primitives.Native

open Lean Lean4Lean Owe200.CoreModel.Source Owe200.DeclarationBridge Owe200.CorrectedHost Owe200.TargetEnvironment

private structure Opened where
  bindings : List Binding
  ctx : LocalContext
  args : List Expr
  lhs : Expr
  rhs : Expr
  type : Expr

private def openBodies (count : Nat) (l r T : Expr) (bindings : List Binding := []) (ctx := LocalContext.empty)
    (args : List Expr := []) : Option Opened := do
  match count, l, r, T with
  | k+1, .lam _ A l _, .lam _ B r _, .forallE _ C T _ =>
    guard (A == B && A == C)
    let id : FVarId := ⟨Name.num `arg k⟩
    let x := Expr.fvar id
    openBodies k (l.instantiate1 x) (r.instantiate1 x) (T.instantiate1 x)
      (bindings ++ [⟨id,A,none⟩]) (ctx.mkLocalDecl id id.name A) (x::args)
  | 0, l, r, T => return ⟨bindings,ctx,args,l,r,T⟩
  | _, _, _, _ => none

private def headerMatches (kernel : Kernel.Environment) (h : VConstVal) : Bool := Id.run do
  let some installed := kernel.find? h.name | return false
  return installed.levelParams.length == h.uvars && decide (lower installed.levelParams installed.type = some h.type)

private def projections (env : Environment) : Bool := Id.run do
  let pId : FVarId := ⟨`p⟩
  let qId : FVarId := ⟨`q⟩
  let hId : FVarId := ⟨`h⟩
  let fId : FVarId := ⟨`mp⟩
  let gId : FVarId := ⟨`mpr⟩
  let p := mkFVar pId
  let q := mkFVar qId
  let h := mkFVar hId
  let f := mkFVar fId
  let g := mkFVar gId
  let arrow := fun a b => mkForall .anonymous .default a b
  let mp := arrow p q
  let mpr := arrow q p
  let iffType := mkApp2 (mkConst ``Iff) p q
  let base : List Binding := [⟨pId,mkSort 0,none⟩,⟨qId,mkSort 0,none⟩]
  let neutral := base ++ [⟨hId,iffType,none⟩]
  let ctor := mkApp4 (mkConst ``Iff.intro) p q f g
  let withCtor := base ++ [⟨fId,mp,none⟩,⟨gId,mpr,none⟩]
  let ctx := withCtor.foldl (fun (lc : LocalContext) b => lc.mkLocalDecl b.id b.id.name b.type) LocalContext.empty
  let locals : Locals := [(hId,.bvar 0),(qId,.bvar 1),(pId,.bvar 2)]
  for (s,idx,dst,field) in [(false,0,mp,f),(true,1,mpr,g)] do
    let projection := Expr.proj ``Iff idx h
    let motive := mkLambda .anonymous .default iffType dst
    let branch := mkLambda `mp .default mp (mkLambda `mpr .default mpr (.bvar (if s then 0 else 1)))
    let asRec := mkApp5 (mkConst ``Iff.rec [.zero]) p q motive branch h
    let decoded := Projection.lowerIff [] locals iffType projection
    unless decoded == some (Projection.selected s) && lowerIn [] locals 0 asRec == decoded &&
        observes env [] neutral projection asRec dst &&
        observes env [] withCtor (.proj ``Iff idx ctor) field dst &&
        (Kernel.whnf env ctx (.proj ``Iff idx ctor)).toOption == some field do return false
  let eta := mkApp4 (mkConst ``Iff.intro) p q (.proj ``Iff 0 h) (.proj ``Iff 1 h)
  return observes env [] neutral eta h iffType &&
    (Projection.lowerIff [] locals iffType (.proj ``Iff 2 h)).isNone &&
    (Projection.lowerIff [] locals iffType (.proj ``Eq 0 h)).isNone &&
    (Projection.lowerIff [] locals p (.proj ``Iff 0 h)).isNone

run_cmd do
  unless correctVersion do throwError "The replay requires corrected Lean 4.33.1"
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  unless seed.constants.toList.isEmpty && seed.header.trustLevel == 0 && !seed.quotInit do
    throwError "Expected an empty trust-zero kernel"
  let ds := Logic.formers ++ [sourceDecl% Eq, sourceDecl% Iff, sourceDecl% propext] ++ Logic.definitions
  let some kernel := replay seed ds | throwError "The corrected kernel rejected the permitted source stream"
  let env := Environment.ofKernelEnv kernel
  let some (.axiomInfo ax) := kernel.find? ``propext | throwError "Missing object propext"
  unless primitive ax && ax.type == propextType && (kernel.find? ``Classical.choice).isNone &&
      (kernel.find? ``sorryAx).isNone && [eqH,reflH,iffH,introH,extH,eqRecH,iffRecH].all (headerMatches kernel) do
    throwError "Primitive policy or a semantic header differs"
  logInfo "Trust-zero replay matched seven headers and installed the standard object propext"
  let some (.recInfo eqRec) := kernel.find? ``Eq.rec | throwError "Missing equality eliminator"
  let some (.recInfo iffRec) := kernel.find? ``Iff.rec | throwError "Missing biconditional eliminator"
  let [er] := eqRec.rules | throwError "Expected one equality rule"
  let [ir] := iffRec.rules | throwError "Expected one biconditional rule"
  unless eqRec.all == [``Eq] && eqRec.k && eqRec.numParams == 2 && eqRec.numMotives == 1 &&
      eqRec.numMinors == 1 && eqRec.numIndices == 1 && er.ctor == ``Eq.refl && er.nfields == 0 &&
      decide (lower eqRec.levelParams er.rhs = some eqRule.rhs) &&
      iffRec.all == [``Iff] && !iffRec.k && iffRec.numParams == 2 && iffRec.numMotives == 1 &&
      iffRec.numMinors == 1 && iffRec.numIndices == 0 && ir.ctor == ``Iff.intro && ir.nfields == 2 &&
      decide (lower iffRec.levelParams ir.rhs = some iffRule.rhs) do
    throwError "Native recursor flags or stored constructor computations differ"
  logInfo "Eq.rec and Iff.rec matched their K flags, indices, fields and stored branches"
  for (k,redex,branch,ps) in [(RuleKind.equalityConstructor,``eqRedex,``eqBranch,[`v,`u]),
      (.equalityK,``kRedex,``kBranch,[`v,`u]),(.iffConstructor,``iffRedex,``iffBranch,[`v])] do
    let l ← getConstInfoDefn redex
    let r ← getConstInfoDefn branch
    let some o := openBodies k.binders l.value r.value l.type | throwError "Open telescope differs for {redex}"
    let us := fun i => (ps.map Level.param)[i]?.getD .zero
    let args := fun i => o.args[i]?.getD (.bvar i)
    unless decide (lower ps l.value = some k.rule.lhs) && decide (lower ps r.value = some k.rule.rhs) &&
        decide (lower ps l.type = some k.rule.type) && l.type == r.type &&
        k.endpoints.lhs.native us args == o.lhs && k.endpoints.rhs.native us args == o.rhs &&
        k.endpoints.type.native us args == o.type && observes env ps [] l.value r.value l.type &&
        observes env ps o.bindings o.lhs o.rhs o.type && (Kernel.whnf env o.ctx o.lhs).toOption == some o.rhs do
      throwError "Native syntax, typed conversion or actual branch reduction differs for {redex}"
    logInfo m!"{redex}: closed and open typed equations, three source patterns and open weak-head reduction matched"
  unless projections env do throwError "The neutral projection, field computation, decoder or structure eta differed"
  logInfo "Both raw Iff projections matched the recursor decoder and reduced to their selected constructor fields"
  logInfo "Iff structure eta passed; wrong type, structure name and field index rejected by the decoder"
  for s in [false,true] do
    let n := Logic.name s
    let some (.defnInfo info) := kernel.find? n | throwError "Missing published formula"
    unless decide (lower [] info.value = some (.forallE (.sort .zero) (Logic.instanceBody s))) &&
        observes env [] [] (mkConst n) info.value (mkSort 0) &&
        observes env [] [] (mkApp (mkConst ``Not) (mkConst n))
          (mkForall .anonymous .default (mkConst n) (mkConst ``False)) (mkSort 0) do
      throwError "The published formula or object negation differs for {n}"
  logInfo "Both named principles and both object negations retained their typed unfoldings"

  let some q := step kernel .quotDecl | throwError "Native quotient initialization failed"
  let some both := step q (sourceDecl% Quot.sound) | throwError "The second permitted axiom failed to install"
  let some liftInfo := both.find? ``Quot.lift | throwError "Quotient lift is absent"
  let some (.axiomInfo sound) := both.find? ``Quot.sound | throwError "Quotient soundness is absent"
  let liftTerm := mkConst ``Quot.lift (liftInfo.levelParams.map Level.param)
  unless primitive sound && (both.find? ``Classical.choice).isNone &&
      observes (.ofKernelEnv both) liftInfo.levelParams [] liftTerm liftTerm liftInfo.type do
    throwError "Expected the permitted quotient lift to type at its native signature"
  logInfo "The permitted native quotient extension types Quot.lift, which is absent from the displayed reference basis"

end Owe200.ForkSets.Primitives.Native
