-- Canonical promotion of `atlas/ANA-057-NORMAL-FORMS/lean4/AlephIR.lean`
-- into the single canonical Lean home (`NF-16`). Imports reduced to
-- `import Init`; top-level `#eval` chatter stripped; `#print axioms`
-- recorded for all 17 public theorems at the end of the file.
-- AuthorityEffect: None. `certified_implies_authorized: false`.
import Init


section
-- Source AlephIR_MasterNormalForms
/-!
# AlephIR: a constructive normal-form IR and BQNF core

A single, dependency-light Lean 4 specification combining the supplied
normal-form contracts, typed-IR direction, boundary/quotient spine, and BQNF
change-maintenance examples.

Design discipline:
* a normal form is relative to a carrier, an equivalence, observations, and
  permitted operations; this file does not assert an ontology beyond its stated carriers;
* relational normal forms are predicates on schemas, while canonicalizers are
  stronger objects that choose a representative;
* evidence is not authority;
* BQNF maintenance is exact or explicitly falls back, with integer-scaled
  examples rather than floating-point claims.

Uses Lean's standard library only. No Mathlib import, choice operator, or
noncomputable definition is used.
-/

namespace NormalForms.AlephIR

/-! ## 1. Constructive finite helpers -/

def memB {α : Type} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | x :: xs => if a = x then true else memB a xs

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allB p xs

def subsetB {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  allB (fun x => memB x ys) xs

def nodupB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(memB x xs) && nodupB xs

def countIf {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countIf p xs

/-! ## 2. Typed syntax beneath a surface language -/

/-  A tiny, explicitly typed core. New signatures extend `SymbolDecl`; the
    elaborator must check each symbol occurrence against that signature. -/
inductive IRSort where
  | nat
  | integer
  | boolean
  | text
  | product (left right : IRSort)
  deriving DecidableEq, Repr

inductive Expr : IRSort → Type where
  | variable (index : Nat) : Expr s
  | symbol (symbolId : Nat) : Expr s
  | natLit (value : Nat) : Expr .nat
  | intLit (value : Int) : Expr .integer
  | boolLit (value : Bool) : Expr .boolean
  | textLit (value : String) : Expr .text
  | addNat (left right : Expr .nat) : Expr .nat
  | addInt (left right : Expr .integer) : Expr .integer
  | mulInt (left right : Expr .integer) : Expr .integer
  | equalNat (left right : Expr .nat) : Expr .boolean
  | pair (left : Expr a) (right : Expr b) : Expr (.product a b)
  | fst (value : Expr (.product a b)) : Expr a
  | snd (value : Expr (.product a b)) : Expr b
  deriving Repr

structure SymbolDecl where
  symbolId : Nat
  name : String
  argumentSorts : List IRSort
  resultSort : IRSort
  deriving DecidableEq, Repr

structure Equation where
  sort : IRSort
  lhs : Expr sort
  rhs : Expr sort

structure IRModule where
  symbols : List SymbolDecl
  equations : List Equation

/-! ## 3. Normal-form contracts and canonical representatives -/

inductive NFDomain where
  | relational
  | change
  | cochain
  | topology
  | representation
  | evidence
  | epistemic
  | runtime
  | compilation
  | experimental
  deriving DecidableEq, Repr, BEq

inductive NFMaturity where
  | establishedSourceContract
  | scopedMechanizedContract
  | proposedExtension
  deriving DecidableEq, Repr, BEq

inductive NFCode where
  | nf0 | nf1 | nf2Rel | nf3 | bcnf | nf4 | nf5 | nf6 | dknf
  | bqnf | bqnfFsp | gbqnf | dhnf | tsnf | zfnf | tbnf | eqnf
  | odnf | rpnf | certf | rrnf | hcnf
  | oqnf | tqnf | rcnf | lgnf | mfnf
  deriving DecidableEq, Repr, BEq

structure NFContract where
  code : NFCode
  domain : NFDomain
  maturity : NFMaturity
  statement : String
  deriving Repr

/-  Relational normal forms constrain schemas; they do not, by themselves,
    designate one unique schema or one unique decomposition. -/
structure SchemaNF (Schema : Type) where
  code : NFCode
  valid : Schema → Prop
  decomposition : Schema → List Schema
  lossless : Schema → Prop
  dependencyPreserving : Schema → Prop
  /-  A contract can leave either property unpromised. -/
  claimsLossless : Bool
  claimsDependencyPreserving : Bool

/-  The actual names from the input catalog are kept as contracts. The
    proposed extensions are explicitly labelled as proposals, not results. -/
def nfCatalog : List NFContract :=
  [ ⟨.nf0, .relational, .establishedSourceContract, "raw / unnormalized carrier"⟩
  , ⟨.nf1, .relational, .establishedSourceContract, "atomic attribute values"⟩
  , ⟨.nf2Rel, .relational, .establishedSourceContract, "remove partial functional dependencies"⟩
  , ⟨.nf3, .relational, .establishedSourceContract, "remove transitive dependency anomalies"⟩
  , ⟨.bcnf, .relational, .establishedSourceContract, "every nontrivial FD determinant is a superkey"⟩
  , ⟨.nf4, .relational, .establishedSourceContract, "independent nontrivial MVDs are decomposed"⟩
  , ⟨.nf5, .relational, .establishedSourceContract, "declared join dependencies are losslessly represented"⟩
  , ⟨.nf6, .relational, .establishedSourceContract, "irreducible temporal decomposition under the declared dependencies"⟩
  , ⟨.dknf, .relational, .establishedSourceContract, "all constraints follow from domain and key constraints"⟩
  , ⟨.bqnf, .change, .scopedMechanizedContract, "boundary quotient with exact incremental maintenance or explicit fallback"⟩
  , ⟨.bqnfFsp, .change, .establishedSourceContract, "BQNF repair with a finite-state projection witness"⟩
  , ⟨.gbqnf, .cochain, .scopedMechanizedContract, "closed defect is repaired only by an exhibited primitive"⟩
  , ⟨.dhnf, .cochain, .establishedSourceContract, "exact, coexact, and harmonic components with uniqueness hypotheses"⟩
  , ⟨.tsnf, .topology, .scopedMechanizedContract, "boundary-of-boundary cancellation on the declared chain complex"⟩
  , ⟨.zfnf, .runtime, .establishedSourceContract, "exact integer or rational arithmetic within declared bounds"⟩
  , ⟨.tbnf, .representation, .establishedSourceContract, "token-bounded representation with an explicit alphabet"⟩
  , ⟨.eqnf, .epistemic, .scopedMechanizedContract, "factorization through a quotient exactly when kernels refine"⟩
  , ⟨.odnf, .epistemic, .establishedSourceContract, "observer distinguishability relative to declared probes"⟩
  , ⟨.rpnf, .evidence, .establishedSourceContract, "replay provenance does not itself grant authorization"⟩
  , ⟨.certf, .evidence, .establishedSourceContract, "certificate records a checked claim and its scope"⟩
  , ⟨.rrnf, .evidence, .establishedSourceContract, "refusal preserves the before/after boundary and permitted next actions"⟩
  , ⟨.hcnf, .cochain, .establishedSourceContract, "canonical representative modulo an explicitly supplied exact subspace"⟩
  , ⟨.oqnf, .epistemic, .proposedExtension, "Observation-Quotient NF: canonicalize exactly the distinctions exposed by a declared probe family"⟩
  , ⟨.tqnf, .change, .proposedExtension, "Transition-Quotient NF: quotient observations stable under every admitted event"⟩
  , ⟨.rcnf, .evidence, .proposedExtension, "Rewrite-Certificate NF: normal form plus replayable, scoped rewrite evidence"⟩
  , ⟨.lgnf, .runtime, .proposedExtension, "Loss-Guard NF: every dropped field is enumerated with scope and recovery status"⟩
  , ⟨.mfnf, .compilation, .proposedExtension, "Master NF: typed syntax, quotient semantics, transition stability, loss ledger, and evidence/authority separation"⟩
  ]

/-  A constructive canonicalizer is relative to its declared equivalence. It
    carries both directions of the classification theorem, not just a rewrite
    procedure that happens to terminate. -/
structure Canonicalizer (α : Type) where
  equivalent : α → α → Prop
  normalize : α → α
  normalizerSound : ∀ x, equivalent x (normalize x)
  normalizerComplete : ∀ x y, equivalent x y → normalize x = normalize y
  normalizerReflects : ∀ x y, normalize x = normalize y → equivalent x y
  idempotent : ∀ x, normalize (normalize x) = normalize x

theorem equivalent_iff_same_normal_form {α : Type} (N : Canonicalizer α)
    (x y : α) : N.equivalent x y ↔ N.normalize x = N.normalize y :=
  ⟨N.normalizerComplete x y, N.normalizerReflects x y⟩

theorem canonicalizer_sound {α : Type} (N : Canonicalizer α) (x : α) :
    N.equivalent x (N.normalize x) := N.normalizerSound x

/-! ## 4. Master normal form: the typed contract -/

inductive LossReason where
  | quotienting
  | aggregation
  | projection
  | boundedApproximation
  | redaction
  deriving DecidableEq, Repr, BEq

structure LossRecord where
  sourceField : String
  reason : LossReason
  recoverableFromLedger : Bool
  deriving DecidableEq, Repr

structure EvidenceRecord where
  claimId : String
  inputDigest : String
  outputDigest : String
  checkerId : String
  deriving DecidableEq, Repr

/-  The master NF is deliberately parameterized by the chosen state carrier,
    allowed events, and observations. Its laws state exactly the quotient and
    congruence contract that a backend must preserve. No set/classification is
    selected by choice: the canonicalizer is explicit input data. -/
inductive AuthorityEffect where
  | none
  deriving Repr, DecidableEq, BEq

structure MasterNormalForm (State Event Observation : Type) where
  contract : NFContract
  canonical : Canonicalizer State
  observe : State → Observation
  step : Event → State → State
  observationFactors : ∀ x y, canonical.equivalent x y → observe x = observe y
  transitionFactors : ∀ e x y, canonical.equivalent x y →
    canonical.equivalent (step e x) (step e y)
  lossLedger : State → List LossRecord
  evidence : State → List EvidenceRecord
  authorityEffect : AuthorityEffect := .none

theorem master_normalization_preserves_contract {S E O : Type}
    (M : MasterNormalForm S E O) (x : S) :
    M.canonical.equivalent x (M.canonical.normalize x) :=
  M.canonical.normalizerSound x

theorem master_observation_respects_quotient {S E O : Type}
    (M : MasterNormalForm S E O) {x y : S}
    (h : M.canonical.equivalent x y) : M.observe x = M.observe y :=
  M.observationFactors x y h

theorem master_transition_respects_quotient {S E O : Type}
    (M : MasterNormalForm S E O) (e : E) {x y : S}
    (h : M.canonical.equivalent x y) :
    M.canonical.equivalent (M.step e x) (M.step e y) :=
  M.transitionFactors e x y h

theorem master_certificate_has_no_authority {S E O : Type}
    (M : MasterNormalForm S E O) : M.authorityEffect = .none := by
  cases M.authorityEffect
  rfl

/-! ## 5. Kernel factorization: the exact quotient criterion -/

/-  If every fiber of `p` is contained in a fiber of `q`, then a decoder
    can be constructed on a supplied finite carrier enumeration. It is only
    required to decode values in the image of `p`; no arbitrary off-image
    default is chosen. -/
def KernelRefines {X P Q : Type} (p : X → P) (q : X → Q) : Prop :=
  ∀ x y, p x = p y → q x = q y

def decodeFromFinite {X P Q : Type} [DecidableEq P]
    (xs : List X) (p : X → P) (q : X → Q) : P → Option Q :=
  fun value =>
    (xs.find? (fun x => decide (p x = value))).map q

theorem decodeFromFinite_correct {X P Q : Type} [DecidableEq P]
    (xs : List X) (p : X → P) (q : X → Q)
    (hcomplete : ∀ x, x ∈ xs)
    (hkernel : KernelRefines p q) (x : X) :
    decodeFromFinite xs p q (p x) = some (q x) := by
  suffices ∀ ys : List X, x ∈ ys → decodeFromFinite ys p q (p x) = some (q x) from
    this xs (hcomplete x)
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    intro hx
    by_cases h : p y = p x
    · simp [decodeFromFinite, h, hkernel y x h]
    · have hne : x ≠ y := fun e => h (congrArg p e.symm)
      have ht : x ∈ ys := (List.mem_cons.mp hx).resolve_left hne
      simpa [decodeFromFinite, h] using ih ht

/-! ## 6. Relational dependency IR (schema normal-form predicates) -/

abbrev Tuple (Attr Val : Type) := Attr → Val
abbrev Relation (Attr Val : Type) := List (Tuple Attr Val)

def agreesOn {Attr Val : Type} (attrs : List Attr)
    (left right : Tuple Attr Val) : Prop :=
  ∀ attr, attr ∈ attrs → left attr = right attr

def SatisfiesFD {Attr Val : Type} (rows : Relation Attr Val)
    (lhs rhs : List Attr) : Prop :=
  ∀ left right, left ∈ rows → right ∈ rows → agreesOn lhs left right → agreesOn rhs left right

def Superkey {Attr Val : Type} (rows : Relation Attr Val) (attrs : List Attr) : Prop :=
  ∀ left right, left ∈ rows → right ∈ rows → agreesOn attrs left right → left = right

def IsBCNF {Attr Val : Type} [DecidableEq Attr]
    (rows : Relation Attr Val) (_heading : List Attr) : Prop :=
  ∀ lhs rhs, SatisfiesFD rows lhs rhs →
    (∃ attr, attr ∈ rhs ∧ attr ∉ lhs) → Superkey rows lhs

def Is1NF {Attr Val : Type} (atomic : Val → Prop) (rows : Relation Attr Val)
    (heading : List Attr) : Prop :=
  ∀ row attr, row ∈ rows → attr ∈ heading → atomic (row attr)

structure DeclaredDependencies (Attr Val : Type) where
  heading : List Attr
  candidateKeys : List (List Attr)
  functionalDependencies : List (List Attr × List Attr)
  multivaluedDependencies : List (List Attr × List Attr)
  joinDependencies : List (List (List Attr))
  deriving Repr

/-! ## 7. BQNF: definition at the boundary/quotient level -/

/-  BQNF is not just “a cache with a trigger.” It supplies a boundary
    projection, a canonical quotient of that boundary, a descended update,
    an aggregate over the quotient, and an exact incremental-maintenance law.
    Non-invertible aggregates are handled by certified repair or explicit
    recomputation in the concrete routing contracts below. -/
structure BQNF (State Event Boundary Cache : Type) where
  boundary : State → Boundary
  boundaryNF : Canonicalizer Boundary
  updateState : Event → State → State
  updateBoundary : Event → Boundary → Boundary
  boundaryCommutes : ∀ e s,
    boundaryNF.normalize (boundary (updateState e s)) =
      boundaryNF.normalize (updateBoundary e (boundaryNF.normalize (boundary s)))
  aggregate : Boundary → Cache
  updateCache : Event → Cache → Cache
  cacheMaintenanceExact : ∀ e b,
    aggregate (boundaryNF.normalize (updateBoundary e (boundaryNF.normalize b))) =
      updateCache e (aggregate (boundaryNF.normalize b))

def BQNF.boundaryEquivalent {S E B C : Type} (M : BQNF S E B C)
    (x y : S) : Prop :=
  M.boundaryNF.normalize (M.boundary x) = M.boundaryNF.normalize (M.boundary y)

theorem bqnf_update_preserves_quotient {S E B C : Type}
    (M : BQNF S E B C) (e : E) {x y : S}
    (h : M.boundaryEquivalent x y) :
    M.boundaryEquivalent (M.updateState e x) (M.updateState e y) := by
  unfold BQNF.boundaryEquivalent at *
  calc
    M.boundaryNF.normalize (M.boundary (M.updateState e x)) =
        M.boundaryNF.normalize (M.updateBoundary e (M.boundaryNF.normalize (M.boundary x))) :=
      M.boundaryCommutes e x
    _ = M.boundaryNF.normalize (M.updateBoundary e (M.boundaryNF.normalize (M.boundary y))) :=
      congrArg (fun b => M.boundaryNF.normalize (M.updateBoundary e b)) h
    _ = M.boundaryNF.normalize (M.boundary (M.updateState e y)) :=
      (M.boundaryCommutes e y).symm

theorem bqnf_cache_matches_full_update {S E B C : Type}
    (M : BQNF S E B C) (e : E) (s : S) :
    M.aggregate (M.boundaryNF.normalize (M.boundary (M.updateState e s))) =
      M.updateCache e (M.aggregate (M.boundaryNF.normalize (M.boundary s))) := by
  calc
    M.aggregate (M.boundaryNF.normalize (M.boundary (M.updateState e s))) =
        M.aggregate (M.boundaryNF.normalize (M.updateBoundary e
          (M.boundaryNF.normalize (M.boundary s)))) :=
      congrArg M.aggregate (M.boundaryCommutes e s)
    _ = M.updateCache e (M.aggregate (M.boundaryNF.normalize (M.boundary s))) :=
      M.cacheMaintenanceExact e (M.boundary s)

inductive RepairAction where
  | preserve
  | repairFromCochain
  | recompute
  deriving DecidableEq, Repr, BEq

def routeExtremumDeletion (deletesCurrentExtremum cochainHasSuccessor : Bool) : RepairAction :=
  if !deletesCurrentExtremum then .preserve
  else if cochainHasSuccessor then .repairFromCochain
  else .recompute

theorem nonextremal_deletion_preserves (cochainHasSuccessor : Bool) :
    routeExtremumDeletion false cochainHasSuccessor = .preserve := by
  simp [routeExtremumDeletion]

theorem extremal_deletion_without_successor_recomputes :
    routeExtremumDeletion true false = .recompute := by
  rfl

theorem extremal_deletion_with_successor_repairs :
    routeExtremumDeletion true true = .repairFromCochain := by
  rfl

def routeQuantileRepair (sketchPresent : Bool) (sampleCount error tolerance : Nat) : RepairAction :=
  if sketchPresent && decide (0 < sampleCount) && decide (error ≤ tolerance) then
    .repairFromCochain
  else
    .recompute

theorem quantile_within_certified_tolerance_repairs (count error tolerance : Nat)
    (hcount : 0 < count) (herr : error ≤ tolerance) :
    routeQuantileRepair true count error tolerance = .repairFromCochain := by
  simp [routeQuantileRepair, hcount, herr]

theorem quantile_outside_tolerance_recomputes (sketchPresent : Bool)
    (count error tolerance : Nat) (herr : ¬ error ≤ tolerance) :
    routeQuantileRepair sketchPresent count error tolerance = .recompute := by
  simp [routeQuantileRepair, herr]

/-! ## 8. Exact additive CDC example -/

structure Sale where
  saleId : Nat
  region : String
  amountMinor : Int
  deriving DecidableEq, Repr

structure AdditiveAggregate where
  totalMinor : Int
  rowCount : Nat
  deriving DecidableEq, Repr

def aggregateFor (region : String) : List Sale → AdditiveAggregate
  | [] => ⟨0, 0⟩
  | sale :: rest =>
      let tail := aggregateFor region rest
      if sale.region = region then
        ⟨sale.amountMinor + tail.totalMinor, tail.rowCount + 1⟩
      else tail

def applyInsertDelta (region newRegion : String) (amountMinor : Int)
    (cache : AdditiveAggregate) : AdditiveAggregate :=
  if newRegion = region then
    ⟨amountMinor + cache.totalMinor, cache.rowCount + 1⟩
  else cache

theorem additive_insert_delta_is_exact (region newRegion : String)
    (amountMinor : Int) (rows : List Sale) :
    applyInsertDelta region newRegion amountMinor (aggregateFor region rows) =
      aggregateFor region ({ saleId := 0, region := newRegion, amountMinor } :: rows) := by
  by_cases he : newRegion = region <;> simp [applyInsertDelta, aggregateFor, he]


/-! ## 9. Evidence/authority split and audited compilation -/

structure Certificate where
  claimId : String
  subjectDigest : String
  checkerId : String
  passed : Bool
  deriving DecidableEq, Repr

structure PolicyApproval where
  certificate : Certificate
  actionDigest : String
  policyId : String
  withinBudget : Bool
  contextMatches : Bool
  deriving DecidableEq, Repr

structure AuthorityToken where
  actionDigest : String
  policyId : String
  deriving DecidableEq, Repr

def mintAuthority (approval : PolicyApproval) : Option AuthorityToken :=
  if approval.certificate.passed && approval.withinBudget && approval.contextMatches then
    some ⟨approval.actionDigest, approval.policyId⟩
  else none

/-  The types are distinct; permission is minted only from a policy approval,
    never by a conversion whose input is a bare certificate. -/
def certificateIsEvidenceOnly (c : Certificate) : Certificate := c

/-! ## 10. Compact SQL-facing contract inventory -/

inductive ClaimStatus where
  | scoped
  | proposed
  | experimental
  deriving DecidableEq, Repr, BEq

structure SQLContract where
  id : String
  domain : String
  shortName : String
  claimStatus : ClaimStatus
  authorityEffect : AuthorityEffect := .none
  deriving Repr

def sqlContractInventory : List SQLContract :=
  [ ⟨"nf.classical.1nf", "relational", "1NF", .scoped, .none⟩
  , ⟨"nf.classical.2nf", "relational", "2NF", .scoped, .none⟩
  , ⟨"nf.classical.3nf", "relational", "3NF", .scoped, .none⟩
  , ⟨"nf.classical.bcnf", "relational", "BCNF", .scoped, .none⟩
  , ⟨"nf.classical.4nf", "relational", "4NF", .scoped, .none⟩
  , ⟨"nf.classical.5nf", "relational", "5NF", .scoped, .none⟩
  , ⟨"nf.classical.6nf", "relational", "6NF", .scoped, .none⟩
  , ⟨"nf.change.bqnf", "change", "BQNF", .scoped, .none⟩
  , ⟨"nf.cochain.dhnf", "cochain", "DHNF", .scoped, .none⟩
  , ⟨"nf.runtime.zfnf", "runtime", "ZFNF", .scoped, .none⟩
  , ⟨"nf.epistemic.odnf", "epistemic", "ODNF", .scoped, .none⟩
  , ⟨"nf.evidence.rpnf", "evidence", "RPNF", .scoped, .none⟩
  , ⟨"nf.extension.oqnf", "epistemic", "OQNF", .proposed, .none⟩
  , ⟨"nf.extension.tqnf", "change", "TQNF", .proposed, .none⟩
  , ⟨"nf.extension.rcnf", "evidence", "RCNF", .proposed, .none⟩
  , ⟨"nf.extension.lgnf", "runtime", "LGNF", .proposed, .none⟩
  , ⟨"nf.master.mfnf", "compilation", "MFNF", .proposed, .none⟩
  ]

theorem proposed_extensions_are_explicitly_marked :
    (sqlContractInventory.filter (fun c => c.claimStatus == .proposed)).length = 5 := by
  rfl

theorem all_sql_contracts_have_no_authority :
    sqlContractInventory.all (fun c => c.authorityEffect == .none) = true := by
  rfl

/-! ## 11. Checks and examples -/


-- Axiom reports for all 17 public theorems (`NF-16` promotion gate).
#print axioms equivalent_iff_same_normal_form
#print axioms canonicalizer_sound
#print axioms master_normalization_preserves_contract
#print axioms master_observation_respects_quotient
#print axioms master_transition_respects_quotient
#print axioms master_certificate_has_no_authority
#print axioms decodeFromFinite_correct
#print axioms bqnf_update_preserves_quotient
#print axioms bqnf_cache_matches_full_update
#print axioms nonextremal_deletion_preserves
#print axioms extremal_deletion_without_successor_recomputes
#print axioms extremal_deletion_with_successor_repairs
#print axioms quantile_within_certified_tolerance_repairs
#print axioms quantile_outside_tolerance_recomputes
#print axioms additive_insert_delta_is_exact
#print axioms proposed_extensions_are_explicitly_marked
#print axioms all_sql_contracts_have_no_authority

end NormalForms.AlephIR
end
