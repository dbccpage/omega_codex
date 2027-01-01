/-
Gemini's Lean 4 source extracted verbatim from five fenced blocks in
https://github.com/dbccpage/omega_codex/blob/bef863e584d1188799d279076178c6a3b5969386/omega_engine/moscow/cogops/planning/call_response_1.md

Status: UNCOMPILED. The pinned repository toolchain is Lean 4 v4.35.0.
The first block uses fin_cases without supplying its tactic dependency.
The earlier blocks are historical candidates. Section XI of the source
retracts some surrounding claims. See CallResponse1Extraction.md for scope.
-/

-- Source lines 1224–1355
namespace AnomalonConstitution

/-! ### 1. Typed Separation & Theorem 1: Epistemic–Constitutional Orthogonality -/

structure EpistemicFrame (W PropT Agent : Type) where
  holds     : W → PropT → Prop
  warranted : Agent → W → PropT → Prop

structure InstitutionalModel (W PropT Agent Act : Type) where
  epistemic  : EpistemicFrame W PropT Agent
  authorized : Agent → Act → Prop

/-- Theorem 1: Any epistemic frame admits two institutional models with identical
    truth/warrant structure that disagree on constitutional authorization. -/
theorem epistemic_constitutional_separation
    {W PropT Agent Act : Type}
    (E : EpistemicFrame W PropT Agent) (g : Agent) (a : Act) :
    ∃ M₁ M₂ : InstitutionalModel W PropT Agent Act,
      M₁.epistemic = E ∧ M₂.epistemic = E ∧
      M₁.authorized g a ∧ ¬ M₂.authorized g a :=
  ⟨⟨E, fun _ _ => True⟩, ⟨E, fun _ _ => False⟩, rfl, rfl, trivial, fun h => h⟩

/-! ### 2. Theorem 2: Exact Passive Audit–Enact Commutativity Biconditional -/

def passiveAudit {W C R : Type} (r : W → C → R)
    (s : W × C × List R) : W × C × List R :=
  (s.1, s.2.1, s.2.2 ++ [r s.1 s.2.1])

def enact {W C R : Type}
    (U : W → C → List R → W)
    (V : W → C → List R → C)
    (s : W × C × List R) : W × C × List R :=
  (U s.1 s.2.1 s.2.2, V s.1 s.2.1 s.2.2, s.2.2)

private theorem append_singleton_inj {α : Type} (l : List α) (x y : α) :
    l ++ [x] = l ++ [y] ↔ x = y := by
  induction l with
  | nil => simp
  | cons h t ih => simp [ih]

/-- Theorem 2 (Passive Case): Passive audit and enactment commute at (w, c, l)
    iff enactment ignores the new audit entry (non-gating) AND leaves the
    audited observable invariant (no self-fulfilling / evidence-altering change). -/
theorem passive_audit_enact_comm_iff {W C R : Type}
    (U : W → C → List R → W)
    (V : W → C → List R → C)
    (r : W → C → R)
    (w : W) (c : C) (l : List R) :
    passiveAudit r (enact U V (w, c, l)) = enact U V (passiveAudit r (w, c, l)) ↔
    (U w c l = U w c (l ++ [r w c]) ∧
     V w c l = V w c (l ++ [r w c]) ∧
     r (U w c l) (V w c l) = r w c) := by
  unfold passiveAudit enact
  constructor
  · intro h
    have h1 : U w c l = U w c (l ++ [r w c]) := congrArg Prod.fst h
    have h2 : V w c l = V w c (l ++ [r w c]) := congrArg (fun p => p.2.1) h
    have h3 : l ++ [r (U w c l) (V w c l)] = l ++ [r w c] :=
      congrArg (fun p => p.2.2) h
    exact ⟨h1, h2, (append_singleton_inj l _ _).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact Prod.ext h1 (Prod.ext h2 (by rw [h3]))

/-! ### 3. Theorem 3: Site-Blindness of Internal Cohomology -/

/-- Any invariant (such as Čech cohomology) computed solely from sections over
    a represented sub-site `R ⊆ P` is completely blind to changes outside `R`. -/
theorem site_blindness {P V Out : Type}
    (represented : P → Prop)
    (internalCohom : ({p : P // represented p} → V) → Out)
    (f g : P → V)
    (h_agree : ∀ p, represented p → f p = g p) :
    internalCohom (fun x => f x.val) = internalCohom (fun x => g x.val) := by
  congr 1
  funext x
  exact h_agree x.val x.property

/-! ### 4. Core Finite Countermodels -/

/-- CM-1: Truth + Warrant does not imply Authorization. -/
theorem cm1_true_not_authorized :
    ∃ (E : EpistemicFrame Unit Unit Unit) (M : InstitutionalModel Unit Unit Unit Unit),
      M.epistemic = E ∧ E.holds () () ∧ E.warranted () () () ∧ ¬ M.authorized () () := by
  let E : EpistemicFrame Unit Unit Unit := ⟨fun _ _ => True, fun _ _ _ => True⟩
  exact ⟨E, ⟨E, fun _ _ => False⟩, rfl, trivial, trivial, fun h => h⟩

/-- CM-2: Unanimous consensus under a shared projection does not imply truth. -/
theorem cm2_consensus_not_true :
    ∃ (pi : Bool → Unit) (p : Bool → Prop) (judge : Unit → Prop) (w : Bool),
      (∀ _c : Fin 3, judge (pi w)) ∧ ¬ p w := by
  refine ⟨fun _ => (), fun b => b = true, fun _ => True, false, ?_, ?_⟩
  · intro _; trivial
  · decide

/-- CM-3: Existence of an obstruction whose removal restores consistency yet
    erases the sole truthful witness (impermissible). -/
theorem cm3_obstruction_not_permitted_to_remove :
    ∃ (truth : Bool) (j : Fin 3 → Bool) (remove_idx : Fin 3),
      (∃ a b : Fin 3, j a ≠ j b) ∧
      (∀ a b : Fin 3, a ≠ remove_idx → b ≠ remove_idx → j a = j b) ∧
      j remove_idx = truth ∧
      (∀ a : Fin 3, a ≠ remove_idx → j a ≠ truth) := by
  let j : Fin 3 → Bool := fun i => if i = ⟨2, by decide⟩ then true else false
  refine ⟨true, j, ⟨2, by decide⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩
  · intro a b ha hb
    fin_cases a <;> fin_cases b <;> simp_all [j]
  · simp [j]
  · intro a ha
    fin_cases a <;> simp_all [j]

/-- CM-6: Self-fulfilling enactment fails to commute with passive audit. -/
theorem cm6_audit_enact_noncommuting :
    let U : Bool → Unit → List Bool → Bool := fun _ _ _ => true
    let V : Bool → Unit → List Bool → Unit := fun _ c _ => c
    let r : Bool → Unit → Bool := fun w _ => w
    passiveAudit r (enact U V (false, (), [])) ≠
    enact U V (passiveAudit r (false, (), [])) := by
  decide

/-- CM-9: LGGR / Twisted Z₂ cycle — locally pairwise satisfiable everywhere,
    yet admits no global section. -/
theorem cm9_lggr_no_global_section :
    (∃ a b : Bool, a = b) ∧
    (∃ b c : Bool, b = c) ∧
    (∃ c a : Bool, c ≠ a) ∧
    ¬ (∃ a b c : Bool, a = b ∧ b = c ∧ c ≠ a) := by
  refine ⟨⟨true, true, rfl⟩, ⟨true, true, rfl⟩, ⟨true, false, by decide⟩, ?_⟩
  rintro ⟨a, b, c, hab, hbc, hca⟩
  exact hca (hbc.symm.trans hab.symm)

end AnomalonConstitution

-- Source lines 2168–2264
/-
  Anomalon.ConstitutionalObstruction
  STATUS: UNCOMPILED — PURE LEAN 4 CORE DRAFT (NOT MACHINE-CHECKED)
  Dependencies: Lean 4 Init only (no Mathlib).
-/

namespace Anomalon.ConstitutionalObstruction

/-- Minimal carrier-free Constitutional Projection Obstruction (any codomain Y). -/
theorem projection_obstruction {W F Y : Type _}
    (p1 : W → F) (J : W → Y)
    (w1 w2 : W) (h_eq : p1 w1 = p1 w2) (h_neq : J w1 ≠ J w2) :
    ¬ ∃ B : F → Y, ∀ w : W, B (p1 w) = J w :=
  fun ⟨B, hB⟩ =>
    h_neq ((hB w1).symm.trans ((congrArg B h_eq).trans (hB w2)))

/-- Bureaucratic projection chaining monotonically preserves kernel collisions. -/
theorem composition_preserves_obstruction {W F1 F2 Y : Type _}
    (pi1 : W → F1) (pi2 : F1 → F2) (J : W → Y)
    (w1 w2 : W) (h_eq : pi1 w1 = pi1 w2) (h_neq : J w1 ≠ J w2) :
    ¬ ∃ B : F2 → Y, ∀ w : W, B (pi2 (pi1 w)) = J w :=
  projection_obstruction (fun w => pi2 (pi1 w)) J w1 w2 (congrArg pi2 h_eq) h_neq

/-- Repaired CM-3: Site-blindness with explicit permission predicate `Perm`. -/
structure GlobalState where
  ext  : Bool
  site : Bool

def restrictSite (g : GlobalState) : Bool := g.site
def Perm (g : GlobalState) : Bool := !g.ext

theorem site_blindness_permission :
    ¬ ∃ B : Bool → Bool, ∀ g : GlobalState, B (restrictSite g) = Perm g :=
  projection_obstruction restrictSite Perm
    ⟨false, false⟩ ⟨true, false⟩ rfl (fun h => nomatch h)

/-- CM-4: Non-trivial self-amendment can strictly preserve an invariant. -/
inductive ConstState where
  | c0
  | c1

def amendStep : ConstState → ConstState
  | .c0 => .c1
  | .c1 => .c0

def invI : ConstState → Prop
  | .c0 => True
  | .c1 => True

theorem self_amendment_can_preserve_invariant :
    (amendStep .c0 ≠ .c0) ∧ (∀ c : ConstState, invI c → invI (amendStep c)) :=
  ⟨fun h => nomatch h, fun c _ => match c with | .c0 => trivial | .c1 => trivial⟩

/-- CM-7: Three-valued interface {clear, refuse, unresolved} still has blind spots. -/
inductive Outcome where
  | clear
  | refuse
  | unresolved

inductive Witness3 where
  | consent
  | coerced
  | unsigned

inductive Form2 where
  | signed
  | unsigned

def proj3 : Witness3 → Form2
  | .consent  => .signed
  | .coerced  => .signed
  | .unsigned => .unsigned

def adequacy3 : Witness3 → Outcome
  | .consent  => .clear
  | .coerced  => .refuse
  | .unsigned => .unresolved

theorem no_three_valued_checker_recovers_adequacy :
    ¬ ∃ B : Form2 → Outcome, ∀ w : Witness3, B (proj3 w) = adequacy3 w :=
  projection_obstruction proj3 adequacy3 .consent .coerced rfl (fun h => nomatch h)

/-- CM-8: Removing a witness cleans presentation without resolving lack of warrant. -/
structure InstState where
  hasWarrant     : Bool
  witnessPresent : Bool

def obstructionActive (s : InstState) : Prop := s.hasWarrant = false
def presentationClean (s : InstState) : Prop := s.witnessPresent = false
def removeWitness (s : InstState) : InstState := { s with witnessPresent := false }

theorem remove_witness_preserves_obstruction (s : InstState)
    (h : obstructionActive s) :
    presentationClean (removeWitness s) ∧ obstructionActive (removeWitness s) :=
  ⟨rfl, h⟩

end Anomalon.ConstitutionalObstruction

-- Source lines 2998–3117
/-
  Anomalon.ProtectedDistinctions
  STATUS: UNCOMPILED — PURE LEAN 4 CORE CANDIDATE (NOT MACHINE-CHECKED)
  Dependencies: Lean 4 Init.Prelude only (no Mathlib, no tactics).
-/

namespace Anomalon.ProtectedDistinctions

universe u

private def pairEq {A B : Type u} {a1 a2 : A} {b1 b2 : B}
    (ha : a1 = a2) (hb : b1 = b2) : (a1, b1) = (a2, b2) :=
  (congrArg (fun x => (x, b1)) ha).trans (congrArg (fun y => (a2, y)) hb)

/-- 1. Privacy-Adequacy Compatibility Theorem (constructive, zero Choice). -/
theorem privacy_adequacy_iff {W P Y : Type u}
    (p : W → P) (J : W → Y) (R : W → W → Prop) :
    (∃ (Q : Type u) (q : W → Q) (f : Q → P) (g : Q → Y),
      (∀ w, f (q w) = p w) ∧
      (∀ w, g (q w) = J w) ∧
      (∀ w1 w2, R w1 w2 → q w1 = q w2))
    ↔
    (∀ w1 w2, R w1 w2 → p w1 = p w2 ∧ J w1 = J w2) :=
  ⟨fun ⟨_, q, f, g, hp, hJ, hR⟩ w1 w2 hr =>
    let hq := hR w1 w2 hr
    ⟨(hp w1).symm.trans ((congrArg f hq).trans (hp w2)),
     (hJ w1).symm.trans ((congrArg g hq).trans (hJ w2))⟩,
   fun h =>
    ⟨P × Y, fun w => (p w, J w), Prod.fst, Prod.snd,
     fun _ => rfl, fun _ => rfl,
     fun w1 w2 hr =>
       let ⟨hp, hJ⟩ := h w1 w2 hr
       pairEq hp hJ⟩⟩

/-- 2. Multi-Institution Coalition Privacy-Adequacy Compatibility. -/
theorem coalition_compatibility_iff {W Idx : Type u}
    (P Y : Idx → Type u)
    (p : ∀ i, W → P i) (J : ∀ i, W → Y i)
    (S : Idx → Prop) (R_S : W → W → Prop) :
    (∃ (Q : Idx → Type u) (q : ∀ i, W → Q i)
       (f : ∀ i, Q i → P i) (g : ∀ i, Q i → Y i),
      (∀ i w, f i (q i w) = p i w) ∧
      (∀ i w, g i (q i w) = J i w) ∧
      (∀ w1 w2, R_S w1 w2 → ∀ i, S i → q i w1 = q i w2))
    ↔
    (∀ w1 w2, R_S w1 w2 → ∀ i, S i → p i w1 = p i w2 ∧ J i w1 = J i w2) :=
  ⟨fun ⟨_, q, f, g, hp, hJ, hR⟩ w1 w2 hr i hi =>
    let hq := hR w1 w2 hr i hi
    ⟨(hp i w1).symm.trans ((congrArg (f i) hq).trans (hp i w2)),
     (hJ i w1).symm.trans ((congrArg (g i) hq).trans (hJ i w2))⟩,
   fun h =>
    ⟨fun i => P i × Y i,
     fun i w => (p i w, J i w),
     fun _ x => x.1,
     fun _ x => x.2,
     fun _ _ => rfl,
     fun _ _ => rfl,
     fun w1 w2 hr i hi =>
       let ⟨hp, hJ⟩ := h w1 w2 hr i hi
       pairEq hp hJ⟩⟩

/-- 3. Institutional Composition: Parallel kernel = intersection of kernels. -/
theorem ker_parallel_iff {W P S : Type u} (p : W → P) (s : W → S) (w1 w2 : W) :
    (p w1, s w1) = (p w2, s w2) ↔ (p w1 = p w2 ∧ s w1 = s w2) :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
   fun ⟨hp, hs⟩ => pairEq hp hs⟩

/-- 4. Institutional Composition: Serial projection monotonically enlarges kernel. -/
theorem ker_serial_mono {W P P' : Type u} (p : W → P) (h : P → P') (w1 w2 : W) :
    p w1 = p w2 → h (p w1) = h (p w2) :=
  congrArg h

/-- 5. Diagnosis Without Disclosure Theorem. -/
theorem diagnosis_without_disclosure {W P Y Z : Type u}
    (p : W → P) (J : W → Y) (C : W → Z) (R : W → W → Prop)
    (hRC : ∀ w1 w2, R w1 w2 → p w1 = p w2 ∧ C w1 = C w2)
    (w1 w2 : W) (hR12 : R w1 w2) (hJneq : J w1 ≠ J w2) :
    ∃ (q : W → P × Z),
      (∀ w, (q w).1 = p w) ∧
      (∀ w, (q w).2 = C w) ∧
      (∀ a b, R a b → q a = q b) ∧
      (¬ ∃ g : P × Z → Y, ∀ w, g (q w) = J w) :=
  ⟨fun w => (p w, C w),
   fun _ => rfl,
   fun _ => rfl,
   fun a b hab =>
     let ⟨hp, hC⟩ := hRC a b hab
     pairEq hp hC,
   fun ⟨g, hg⟩ =>
     let ⟨hp, hC⟩ := hRC w1 w2 hR12
     let hq : (p w1, C w1) = (p w2, C w2) := pairEq hp hC
     hJneq ((hg w1).symm.trans ((congrArg g hq).trans (hg w2)))⟩

/-- 6. CM-2: Coalition XOR Secret Reconstruction (neither channel alone suffices). -/
def xorBool (a b : Bool) : Bool :=
  match a, b with
  | false, false => false
  | false, true  => true
  | true,  false => true
  | true,  true  => false

theorem cm2_fst_cannot_reconstruct_xor :
    ¬ ∃ f : Bool → Bool, ∀ w : Bool × Bool, f w.1 = xorBool w.1 w.2 :=
  fun ⟨f, hf⟩ =>
    let h0 : f false = false := hf (false, false)
    let h1 : f false = true  := hf (false, true)
    (fun h : false = true => nomatch h) (h0.symm.trans h1)

theorem cm2_snd_cannot_reconstruct_xor :
    ¬ ∃ f : Bool → Bool, ∀ w : Bool × Bool, f w.2 = xorBool w.1 w.2 :=
  fun ⟨f, hf⟩ =>
    let h0 : f false = false := hf (false, false)
    let h1 : f false = true  := hf (true, false)
    (fun h : false = true => nomatch h) (h0.symm.trans h1)

theorem cm2_pooled_reconstructs_xor :
    ∃ f : Bool × Bool → Bool, ∀ w : Bool × Bool, f (w.1, w.2) = xorBool w.1 w.2 :=
  ⟨fun w => xorBool w.1 w.2, fun _ => rfl⟩

end Anomalon.ProtectedDistinctions

-- Source lines 3913–3996
/-
  Anomalon.DynamicConstitution
  STATUS: UNCOMPILED — PURE LEAN 4 CORE CANDIDATE (NOT MACHINE-CHECKED)
  Dependencies: Lean 4 Init.Prelude only.
-/

namespace Anomalon.DynamicConstitution

universe u

/-- 1. Perfect-retention institutional memory kernel monotonicity: ker(H_{t+1}) ⊆ ker(H_t). -/
theorem memory_kernel_mono {W M P : Type u}
    (H_t : W → M) (p_next : W → P) (w1 w2 : W) :
    (H_t w1, p_next w1) = (H_t w2, p_next w2) → H_t w1 = H_t w2 :=
  congrArg Prod.fst

/-- 2. Dynamic Privacy-Memory Obstruction: present compliance does not erase prior distinction. -/
theorem memory_consent_obstruction {W P0 P1 : Type u}
    (p0 : W → P0) (p1 : W → P1) (w1 w2 : W)
    (h_prior : p0 w1 ≠ p0 w2) (_h_now : p1 w1 = p1 w2) :
    (p0 w1, p1 w1) ≠ (p0 w2, p1 w2) :=
  fun h => h_prior (congrArg Prod.fst h)

/-- 3. Provenance-Collapsed Corroboration Theorem (any number I of derived reports from 1 source). -/
theorem provenance_collapse {W S R Y I : Type u}
    (s0 : W → S) (f : I → S → R) (J : W → Y)
    (w1 w2 : W) (hs : s0 w1 = s0 w2) (hJ : J w1 ≠ J w2) :
    ¬ ∃ B : (I → R) → Y, ∀ w : W, B (fun i => f i (s0 w)) = J w :=
  fun ⟨B, hB⟩ =>
    let hrep : (fun i => f i (s0 w1)) = (fun i => f i (s0 w2)) :=
      congrArg (fun s i => f i s) hs
    hJ ((hB w1).symm.trans ((congrArg B hrep).trans (hB w2)))

/-- 4. Terminality of least sufficient refinement on surjective objects (existence + uniqueness). -/
theorem least_sufficient_terminal {W Q P Y : Type u}
    (q : W → Q) (p : W → P) (J : W → Y)
    (f : Q → P) (g : Q → Y)
    (hp : ∀ w, f (q w) = p w) (hJ : ∀ w, g (q w) = J w)
    (hsurj : ∀ x : Q, ∃ w : W, q w = x) :
    (∃ h : Q → P × Y, ∀ w, h (q w) = (p w, J w)) ∧
    (∀ h1 h2 : Q → P × Y,
      (∀ w, h1 (q w) = (p w, J w)) →
      (∀ w, h2 (q w) = (p w, J w)) →
      ∀ x : Q, h1 x = h2 x) :=
  ⟨⟨fun x => (f x, g x),
    fun w => (congrArg (fun a => (a, g (q w))) (hp w)).trans
             (congrArg (fun b => (p w, b)) (hJ w))⟩,
   fun h1 h2 hh1 hh2 x =>
     let ⟨w, hw⟩ := hsurj x
     ((congrArg h1 hw.symm).trans (hh1 w)).trans
       ((hh2 w).symm.trans (congrArg h2 hw))⟩

/-- 5. Minimal Delegation Algebra: scope shrinkage, upstream revocation, non-delegability. -/
structure Delegation (Act : Type u) where
  scope   : Act → Prop
  redel   : Bool
  revoked : Bool

def composeDelegation {Act : Type u} (d1 d2 : Delegation Act) : Option (Delegation Act) :=
  match d1.redel with
  | false => none
  | true  => some {
      scope   := fun a => d1.scope a ∧ d2.scope a
      redel   := d2.redel
      revoked := d1.revoked || d2.revoked
    }

theorem nondelegable_blocks_composition {Act : Type u}
    (d1 d2 : Delegation Act) (h : d1.redel = false) :
    composeDelegation d1 d2 = none := by
  unfold composeDelegation
  rw [h]

theorem upstream_revocation_propagates {Act : Type u}
    (d1 d2 d12 : Delegation Act)
    (hcomp : composeDelegation d1 d2 = some d12)
    (hrev : d1.revoked = true) :
    d12.revoked = true := by
  unfold composeDelegation at hcomp
  cases hrd : d1.redel
  · rw [hrd] at hcomp; cases hcomp
  · rw [hrd] at hcomp; cases hcomp; simp [hrev]

end Anomalon.DynamicConstitution

-- Source lines 4998–5104
/-
  Anomalon.Core.ConstitutionalClosure
  STATUS: UNCOMPILED — PURE LEAN 4 CORE CANDIDATE (NOT MACHINE-CHECKED)
  Axioms required: NONE (Init.Prelude term-mode only; zero sorry).
-/

namespace Anomalon.Closure

universe u

private def pairEq {A B : Type u} {a1 a2 : A} {b1 b2 : B}
    (ha : a1 = a2) (hb : b1 = b2) : (a1, b1) = (a2, b2) :=
  (congrArg (fun x => (x, b1)) ha).trans (congrArg (fun y => (a2, y)) hb)

/-- THM-01: Carrier-free factorization obstruction (any codomain Y). -/
theorem factorization_obstruction {W P Y : Type u}
    (p : W → P) (J : W → Y)
    (w1 w2 : W) (hp : p w1 = p w2) (hJ : J w1 ≠ J w2) :
    ¬ ∃ B : P → Y, ∀ w : W, B (p w) = J w :=
  fun ⟨B, hB⟩ =>
    hJ ((hB w1).symm.trans ((congrArg B hp).trans (hB w2)))

/-- THM-02a & THM-02b: Serial monotonicity & parallel kernel intersection. -/
theorem ker_serial_mono {W P P' : Type u} (p : W → P) (h : P → P') (w1 w2 : W) :
    p w1 = p w2 → h (p w1) = h (p w2) :=
  congrArg h

theorem ker_parallel_iff {W P S : Type u} (p : W → P) (s : W → S) (w1 w2 : W) :
    (p w1, s w1) = (p w2, s w2) ↔ (p w1 = p w2 ∧ s w1 = s w2) :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
   fun ⟨hp, hs⟩ => pairEq hp hs⟩

/-- THM-04: Privacy-Adequacy Compatibility Theorem. -/
theorem privacy_adequacy_iff {W P Y : Type u}
    (p : W → P) (J : W → Y) (R : W → W → Prop) :
    (∃ (Q : Type u) (q : W → Q) (f : Q → P) (g : Q → Y),
      (∀ w, f (q w) = p w) ∧
      (∀ w, g (q w) = J w) ∧
      (∀ w1 w2, R w1 w2 → q w1 = q w2))
    ↔
    (∀ w1 w2, R w1 w2 → p w1 = p w2 ∧ J w1 = J w2) :=
  ⟨fun ⟨_, q, f, g, hp, hJ, hR⟩ w1 w2 hr =>
    let hq := hR w1 w2 hr
    ⟨(hp w1).symm.trans ((congrArg f hq).trans (hp w2)),
     (hJ w1).symm.trans ((congrArg g hq).trans (hJ w2))⟩,
   fun h =>
    ⟨P × Y, fun w => (p w, J w), Prod.fst, Prod.snd,
     fun _ => rfl, fun _ => rfl,
     fun w1 w2 hr => let ⟨hp, hJ⟩ := h w1 w2 hr; pairEq hp hJ⟩⟩

/-- THM-06: Diagnosis without disclosure (reuses THM-01). -/
theorem diagnosis_without_disclosure {W P Y Z : Type u}
    (p : W → P) (J : W → Y) (C : W → Z) (R : W → W → Prop)
    (hRC : ∀ w1 w2, R w1 w2 → p w1 = p w2 ∧ C w1 = C w2)
    (w1 w2 : W) (hR12 : R w1 w2) (hJneq : J w1 ≠ J w2) :
    ∃ (q : W → P × Z),
      (∀ w, (q w).1 = p w) ∧
      (∀ w, (q w).2 = C w) ∧
      (∀ a b, R a b → q a = q b) ∧
      (¬ ∃ g : P × Z → Y, ∀ w, g (q w) = J w) :=
  let q : W → P × Z := fun w => (p w, C w)
  let hq12 : q w1 = q w2 := let ⟨hp, hC⟩ := hRC w1 w2 hR12; pairEq hp hC
  ⟨q, fun _ => rfl, fun _ => rfl,
   fun a b hab => let ⟨hp, hC⟩ := hRC a b hab; pairEq hp hC,
   factorization_obstruction q J w1 w2 hq12 hJneq⟩

/-- THM-07: Provenance-bounded corroboration (reuses THM-01, zero funext). -/
theorem provenance_kernel_bound {W S R Y I : Type u}
    (s0 : W → S) (f : I → S → R) (J : W → Y)
    (w1 w2 : W) (hs : s0 w1 = s0 w2) (hJ : J w1 ≠ J w2) :
    ¬ ∃ B : (I → R) → Y, ∀ w : W, B (fun i => f i (s0 w)) = J w :=
  factorization_obstruction (fun w i => f i (s0 w)) J w1 w2
    (congrArg (fun s i => f i s) hs) hJ

/-- THM-08: Dynamic memory-consent obstruction (lossless retention). -/
theorem memory_consent_obstruction {W M P : Type u}
    (M_t : W → M) (p_next : W → P) (w1 w2 : W)
    (h_prior : M_t w1 ≠ M_t w2) (_h_now : p_next w1 = p_next w2) :
    (M_t w1, p_next w1) ≠ (M_t w2, p_next w2) :=
  fun h => h_prior (congrArg Prod.fst h)

/-- THM-09: Strictly associative delegation path category (free quiver paths). -/
inductive DPath {Node : Type u} (Edge : Node → Node → Type u) : Node → Node → Type u where
  | nil  {a : Node} : DPath Edge a a
  | cons {a b c : Node} : Edge a b → DPath Edge b c → DPath Edge a c

def DPath.concat {Node : Type u} {Edge : Node → Node → Type u}
    {a b c : Node} : DPath Edge a b → DPath Edge b c → DPath Edge a c
  | .nil,      q => q
  | .cons e p, q => .cons e (DPath.concat p q)

theorem DPath.concat_nil_right {Node : Type u} {Edge : Node → Node → Type u}
    {a b : Node} (p : DPath Edge a b) :
    DPath.concat p .nil = p :=
  match p with
  | .nil       => rfl
  | .cons e p' => congrArg (DPath.cons e) (DPath.concat_nil_right p')

theorem DPath.concat_assoc {Node : Type u} {Edge : Node → Node → Type u}
    {a b c d : Node}
    (p : DPath Edge a b) (q : DPath Edge b c) (r : DPath Edge c d) :
    DPath.concat (DPath.concat p q) r = DPath.concat p (DPath.concat q r) :=
  match p with
  | .nil       => rfl
  | .cons e p' => congrArg (DPath.cons e) (DPath.concat_assoc p' q r)

end Anomalon.Closure
