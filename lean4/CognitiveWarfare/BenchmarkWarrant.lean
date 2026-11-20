/-!
Warrant means that the target is constant on the report fibres inside the scope.
Adequacy quantifies over reports. The necessity proof merges a single pair using
an Option-valued report. No enumeration of the carrier is required.
-/

set_option autoImplicit false

namespace CognitiveWarfare.BenchmarkWarrant

def ScopedWarrant {α β γ : Type} (K : α → Prop) (r : α → β) (q : α → γ) : Prop :=
  ∀ x y, K x → K y → r x = r y → q x = q y

def BenchmarkAdequateFor {α β γ₁ γ₂ : Type}
    (R : (α → β) → Prop)
    (K_bench : α → Prop) (q_bench : α → γ₁)
    (K_ext : α → Prop) (q_ext : α → γ₂) : Prop :=
  ∀ r, R r → ScopedWarrant K_bench r q_bench → ScopedWarrant K_ext r q_ext

def PairSubsumed {α γ₁ γ₂ : Type}
    (K_bench : α → Prop) (q_bench : α → γ₁)
    (K_ext : α → Prop) (q_ext : α → γ₂) : Prop :=
  ∀ x y, K_ext x → K_ext y → q_ext x ≠ q_ext y →
    (K_bench x ∧ K_bench y ∧ q_bench x ≠ q_bench y)

/-- Exact constructive equivalence between benchmark adequacy over all Option-valued reports
    and unresolved-pair subsumption (`AST-03`), without `Classical.choice`. -/
theorem benchmark_adequate_for_all_reports_iff
    {α γ₁ γ₂ : Type} [DecidableEq α] [DecidableEq γ₁] [DecidableEq γ₂]
    (K_bench : α → Prop) [DecidablePred K_bench] (q_bench : α → γ₁)
    (K_ext : α → Prop) (q_ext : α → γ₂) :
    BenchmarkAdequateFor (fun _ : α → Option α => True) K_bench q_bench K_ext q_ext ↔
      PairSubsumed K_bench q_bench K_ext q_ext := by
  constructor
  · intro hadq x y hKx hKy hne
    if hsub : K_bench x ∧ K_bench y ∧ q_bench x ≠ q_bench y then
      exact hsub
    else
      exfalso
      let r_xy : α → Option α := fun z => if decide (z = x ∨ z = y) then none else some z
      have hW_xy : ScopedWarrant K_bench r_xy q_bench := by
        intro a b hKa hKb hr
        dsimp only [r_xy] at hr
        by_cases ha : a = x ∨ a = y
        · have hda : decide (a = x ∨ a = y) = true := decide_eq_true ha
          rw [hda] at hr
          by_cases hb : b = x ∨ b = y
          · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · rfl
            · if hq : q_bench a = q_bench b then exact hq
              else exact False.elim (hsub ⟨hKa, hKb, hq⟩)
            · if hq : q_bench b = q_bench a then exact hq.symm
              else exact False.elim (hsub ⟨hKb, hKa, hq⟩)
            · rfl
          · have hdb : decide (b = x ∨ b = y) = false := decide_eq_false hb
            rw [hdb] at hr
            cases hr
        · have hda : decide (a = x ∨ a = y) = false := decide_eq_false ha
          rw [hda] at hr
          by_cases hb : b = x ∨ b = y
          · have hdb : decide (b = x ∨ b = y) = true := decide_eq_true hb
            rw [hdb] at hr
            cases hr
          · have hdb : decide (b = x ∨ b = y) = false := decide_eq_false hb
            rw [hdb] at hr
            injection hr with hab
            exact congrArg q_bench hab
      have hExt := hadq r_xy trivial hW_xy
      have hrxy : r_xy x = r_xy y := by
        dsimp only [r_xy]
        rw [decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)]
        rfl
      exact hne (hExt x y hKx hKy hrxy)
  · intro hsub r _ hW x y hKx hKy hr
    if hq : q_ext x = q_ext y then
      exact hq
    else
      obtain ⟨hBx, hBy, hBne⟩ := hsub x y hKx hKy hq
      exact False.elim (hBne (hW x y hBx hBy hr))

def AnchoredChainAdmissible {α β γ : Type}
    (K_anchor : α → Prop) (q_anchor : α → γ)
    (steps : List (α → β)) : Prop :=
  ∀ r ∈ steps, ScopedWarrant K_anchor r q_anchor

def RefinesOn {α β₁ β₂ : Type} (K : α → Prop) (r_prev : α → β₁) (r_next : α → β₂) : Prop :=
  ∀ x y, K x → K y → r_next x = r_next y → r_prev x = r_prev y

/-- Every listed report satisfying the pair-subsuming anchor preserves the external target. -/
theorem rsi_anchored_chain_preserves_adequacy
    {α β γ₁ γ₂ : Type} [DecidableEq γ₂]
    (K_anchor : α → Prop) (q_anchor : α → γ₁)
    (K_ext : α → Prop) (q_ext : α → γ₂)
    (hSub : PairSubsumed K_anchor q_anchor K_ext q_ext)
    (steps : List (α → β))
    (hChain : AnchoredChainAdmissible K_anchor q_anchor steps) :
    ∀ r ∈ steps, ScopedWarrant K_ext r q_ext := by
  intro r hr x y hKx hKy hrxy
  if hq : q_ext x = q_ext y then
    exact hq
  else
    obtain ⟨hAx, hAy, hAne⟩ := hSub x y hKx hKy hq
    exact False.elim (hAne (hChain r hr x y hAx hAy hrxy))

theorem rsi_kernel_refining_step_preserves_adequacy
    {α β₁ β₂ γ₁ γ₂ : Type} [DecidableEq γ₂]
    (K_anchor : α → Prop) (q_anchor : α → γ₁)
    (K_ext : α → Prop) (q_ext : α → γ₂)
    (hSub : PairSubsumed K_anchor q_anchor K_ext q_ext)
    (r_prev : α → β₁) (r_next : α → β₂)
    (hPrev : ScopedWarrant K_anchor r_prev q_anchor)
    (hRef : RefinesOn K_anchor r_prev r_next) :
    ScopedWarrant K_ext r_next q_ext := by
  intro x y hKx hKy hrxy
  if hq : q_ext x = q_ext y then
    exact hq
  else
    obtain ⟨hAx, hAy, hAne⟩ := hSub x y hKx hKy hq
    exact False.elim (hAne (hPrev x y hAx hAy (hRef x y hAx hAy hrxy)))

#print axioms benchmark_adequate_for_all_reports_iff
#print axioms rsi_anchored_chain_preserves_adequacy
#print axioms rsi_kernel_refining_step_preserves_adequacy

end CognitiveWarfare.BenchmarkWarrant
