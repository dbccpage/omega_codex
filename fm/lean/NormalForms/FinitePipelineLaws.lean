import Init

/-!
# Finite pipeline laws matching `src/normal_forms/`

Finite, deterministic laws corresponding to the invariants implemented and
tested in the Rust crate: authority non-escalation across composition,
CODA_MUR token conservation and generalized protected-determinant refusal,
ASRF self-evaluation/self-reference/depth-overflow refusal, observer freshness
preorder laws, subsumption reachability transitivity, functional-list decoder
soundness by induction, watermark regression refusal and monotonicity,
ledger seal checks, classical/extended demarcation, the 7-level wiring
terminal severity semilattice, single-edge sign-switching composition, and
grouped region-sum append agreement.

These are finite statements on terms. They do not discharge the general
obligations cataloged as `OPEN` in `CoverageRegister.lean`.

AuthorityEffect: None. `certified_implies_authorized: false`.
-/

namespace NormalForms
namespace FinitePipelineLaws

/-- Authority effect tag with a single admitted value. -/
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

/-- Composition of two stages, each carrying an authority effect. -/
def composeAuthority (a b : AuthorityEffect) : AuthorityEffect :=
  match a, b with
  | .none, .none => .none

theorem compose_authority_none :
    composeAuthority .none .none = .none := rfl

#print axioms compose_authority_none

/-- Token conservation for the CODA_MUR projection: when the retained count
does not exceed the source count and the truncated count is the difference,
retained + truncated = source. -/
theorem token_conservation (source retained : Nat) (h : retained ≤ source) :
    retained + (source - retained) = source := by
  omega

#print axioms token_conservation

/-- Protected determinant refusal: if any protected name appears in the
erasure list, the projection outcome is `reject`. -/
inductive ProjectionOutcome where
  | proceed
  | reject
  deriving DecidableEq, Repr

def projectionOutcome (protectedNames erasures : List String) : ProjectionOutcome :=
  if protectedNames.any (fun p => erasures.contains p) then .reject else .proceed

theorem protected_drop_forces_reject
    (protectedNames erasures : List String) (p : String)
    (hp : p ∈ protectedNames) (he : p ∈ erasures) :
    projectionOutcome protectedNames erasures = .reject := by
  unfold projectionOutcome
  have hany : protectedNames.any (fun q => erasures.contains q) = true :=
    List.any_eq_true.mpr ⟨p, hp, List.contains_iff_mem.mpr he⟩
  rw [ite_eq_left hany]

#print axioms protected_drop_forces_reject

/-- ASRF guard outcome: self-evaluation, caller/target hash equality, or
depth overflow forces refusal. -/
inductive GuardOutcome where
  | pass
  | refuse
  deriving DecidableEq, Repr

def asrfOutcome (producer evaluator : String) (callerHash targetHash : String)
    (depth maxDepth : Nat) : GuardOutcome :=
  if producer = evaluator then .refuse
  else if callerHash = targetHash then .refuse
  else if maxDepth < depth then .refuse
  else .pass

theorem asrf_self_evaluation_refuses (p : String) (h1 h2 : String) (d m : Nat) :
    asrfOutcome p p h1 h2 d m = .refuse := by
  simp [asrfOutcome]

theorem asrf_self_reference_refuses (p e : String) (h : String) (d m : Nat) :
    asrfOutcome p e h h d m = .refuse := by
  by_cases hpe : p = e
  · simp [asrfOutcome, hpe]
  · simp [asrfOutcome, hpe]

theorem asrf_depth_overflow_refuses (p e : String) (h1 h2 : String)
    (d m : Nat) (h : m < d) (hpe : p ≠ e) (hh : h1 ≠ h2) :
    asrfOutcome p e h1 h2 d m = .refuse := by
  simp [asrfOutcome, hpe, hh, h]

#print axioms asrf_self_evaluation_refuses
#print axioms asrf_self_reference_refuses
#print axioms asrf_depth_overflow_refuses

/-- Observer freshness precedence on lag budgets (reflexive and transitive). -/
def ObserverLeq (a b : Nat) : Prop := a ≤ b

theorem observer_leq_refl (a : Nat) : ObserverLeq a a := Nat.le_refl a

theorem observer_leq_trans {a b c : Nat} :
    ObserverLeq a b → ObserverLeq b c → ObserverLeq a c :=
  fun h1 h2 => Nat.le_trans h1 h2

#print axioms observer_leq_refl
#print axioms observer_leq_trans

/-- Subsumption reachability over an explicit edge list: reflexive and transitive. -/
inductive Reach (edges : List (String × String)) : String → String → Prop where
  | refl (x : String) : Reach edges x x
  | step {x y z : String} : (x, y) ∈ edges → Reach edges y z → Reach edges x z

theorem reach_trans {edges : List (String × String)} {a b c : String} :
    Reach edges a b → Reach edges b c → Reach edges a c := by
  intro hab hbc
  induction hab with
  | refl _ => exact hbc
  | step hxy _ ih => exact Reach.step hxy (ih hbc)

#print axioms reach_trans

/-- Functional association list: each key maps to at most one value. -/
def FunctionalPairs (pairs : List (String × String)) : Prop :=
  ∀ k v₁ v₂, (k, v₁) ∈ pairs → (k, v₂) ∈ pairs → v₁ = v₂

/-- Finite decoder lookup over an association list of `(fine, coarse)` pairs. -/
def decodeList (pairs : List (String × String)) (fine : String) : Option String :=
  (pairs.find? (fun p => decide (p.1 = fine))).map Prod.snd

/-- Inductive soundness of `decodeList` on any functional association list:
if `(fine, coarse) ∈ pairs`, lookup returns `some coarse`. -/
theorem decode_list_correct (pairs : List (String × String)) (fine coarse : String)
    (hfunc : FunctionalPairs pairs) (hmem : (fine, coarse) ∈ pairs) :
    decodeList pairs fine = some coarse := by
  induction pairs with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold decodeList
    cases hhd : decide (hd.1 = fine) with
    | true =>
      have hk : hd.1 = fine := of_decide_eq_true hhd
      have hmem_hd : (fine, hd.2) ∈ hd :: tl := by
        cases hd with
        | mk a b =>
          dsimp only at hk ⊢
          subst hk
          exact List.mem_cons_self
      have hv : hd.2 = coarse := hfunc fine hd.2 coarse hmem_hd hmem
      have hpos : List.find? (fun p : String × String => decide (p.1 = fine)) (hd :: tl) = some hd :=
        List.find?_cons_of_pos hhd
      rw [hpos]
      exact congrArg some hv
    | false =>
      have hne_fst : hd.1 ≠ fine := of_decide_eq_false hhd
      have hmem_tl : (fine, coarse) ∈ tl := by
        cases List.mem_cons.mp hmem with
        | inl heq => exact False.elim (hne_fst (congrArg Prod.fst heq).symm)
        | inr htl => exact htl
      have hfunc_tl : FunctionalPairs tl :=
        fun k v₁ v₂ h1 h2 => hfunc k v₁ v₂ (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
      have hneg : List.find? (fun p : String × String => decide (p.1 = fine)) (hd :: tl) =
          List.find? (fun p : String × String => decide (p.1 = fine)) tl :=
        List.find?_cons_of_neg (fun h => Bool.noConfusion (hhd.symm.trans h))
      rw [hneg]
      exact ih hfunc_tl hmem_tl

#print axioms decode_list_correct

/-- Watermark transition matching Rust `WatermarkTracker::advance`:
refuses regressions (`none`) and accepts non-decreasing updates (`some next`). -/
def advanceWatermark (current next : Int) : Option Int :=
  if next < current then none else some next

theorem watermark_regression_refused (current next : Int) (h : next < current) :
    advanceWatermark current next = none := by
  simp [advanceWatermark, h]

theorem watermark_advance_monotone (current next v : Int)
    (h : advanceWatermark current next = some v) :
    current ≤ v := by
  unfold advanceWatermark at h
  by_cases hlt : next < current
  · simp [hlt] at h
  · simp [hlt] at h
    subst h
    omega

#print axioms watermark_regression_refused
#print axioms watermark_advance_monotone

/-- Seven-level wiring terminal severity semilattice matching
`src/normal_forms/src/ir::join_canonical_terminals`. -/
inductive WiringTerminal where
  | preserve
  | repair
  | quarantine
  | recompute
  | invalidate
  | reject
  | refuse
  deriving DecidableEq, Repr

def WiringTerminal.rank : WiringTerminal → Nat
  | .preserve => 0
  | .repair => 1
  | .quarantine => 2
  | .recompute => 3
  | .invalidate => 4
  | .reject => 5
  | .refuse => 6

def WiringTerminal.ofRank : Nat → WiringTerminal
  | 0 => .preserve
  | 1 => .repair
  | 2 => .quarantine
  | 3 => .recompute
  | 4 => .invalidate
  | 5 => .reject
  | _ => .refuse

def joinTerminal (a b : WiringTerminal) : WiringTerminal :=
  WiringTerminal.ofRank (max a.rank b.rank)

theorem join_comm (a b : WiringTerminal) :
    joinTerminal a b = joinTerminal b a := by
  cases a <;> cases b <;> rfl

theorem join_assoc (a b c : WiringTerminal) :
    joinTerminal (joinTerminal a b) c = joinTerminal a (joinTerminal b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem join_idem (a : WiringTerminal) :
    joinTerminal a a = a := by
  cases a <;> rfl

theorem join_preserve_left (a : WiringTerminal) :
    joinTerminal .preserve a = a := by
  cases a <;> rfl

#print axioms join_comm
#print axioms join_assoc
#print axioms join_idem
#print axioms join_preserve_left

/-- Ledger seal check on terms: a ledger record is accepted only when its
stored digest equals the recomputed digest carried in the same check. -/
structure LedgerCheck where
  storedDigest : Nat
  recomputedDigest : Nat
  sealed : Bool
  deriving DecidableEq, Repr

def ledgerAccepts (c : LedgerCheck) : Bool :=
  c.sealed && decide (c.storedDigest = c.recomputedDigest)

theorem tampered_ledger_refused (s r : Nat) (h : s ≠ r) :
    ledgerAccepts ⟨s, r, true⟩ = false := by
  simp [ledgerAccepts, h]

theorem unsealed_ledger_refused (s : Nat) :
    ledgerAccepts ⟨s, s, false⟩ = false := by
  simp [ledgerAccepts]

#print axioms tampered_ledger_refused
#print axioms unsealed_ledger_refused

/-- Classical demarcation: the 11 classical true normal form identifiers are
a closed list, and the BQNF change form is not a member of it. -/
def classicalTrueNfIds : List String :=
  ["nf.classical.1nf", "nf.classical.2nf", "nf.classical.3nf",
   "nf.classical.eknf", "nf.classical.bcnf", "nf.classical.4nf",
   "nf.classical.etnf", "nf.classical.rfnf", "nf.classical.sknf",
   "nf.classical.5nf", "nf.classical.6nf"]

theorem classical_list_length : classicalTrueNfIds.length = 11 := rfl

theorem bqnf_not_classical :
    "nf.change.bqnf" ∈ classicalTrueNfIds → False := by
  decide

#print axioms classical_list_length
#print axioms bqnf_not_classical

/-- Sign switching composition on one edge: switching by `a` then by `b`
equals switching by the Bool xor of the two gauges. -/
def switchSign (gauge sign : Bool) : Bool := xor gauge sign

theorem sign_switch_compose (a b s : Bool) :
    switchSign b (switchSign a s) = switchSign (xor a b) s := by
  cases a <;> cases b <;> cases s <;> rfl

#print axioms sign_switch_compose

/-- Grouped region sum over a list of `(region, amount)` entries. -/
def regionSum (target : String) : List (String × Int) → Int
  | [] => 0
  | (r, amt) :: rest =>
      if r = target then amt + regionSum target rest else regionSum target rest

theorem regionSum_cons_same (target : String) (amt : Int) (rows : List (String × Int)) :
    regionSum target ((target, amt) :: rows) = amt + regionSum target rows := by
  simp [regionSum]

theorem regionSum_cons_other (target r : String) (amt : Int) (rows : List (String × Int))
    (h : r ≠ target) :
    regionSum target ((r, amt) :: rows) = regionSum target rows := by
  simp [regionSum, h]

#print axioms regionSum_cons_same
#print axioms regionSum_cons_other

end FinitePipelineLaws
end NormalForms
