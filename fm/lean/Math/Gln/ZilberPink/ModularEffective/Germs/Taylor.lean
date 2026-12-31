import Mathlib
import Gln.ZilberPink.ModularEffective.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.A

open Filter Topology MvPolynomial

variable {C : IntermediateField ℚ ℂ} {ι : Type}

inductive IsGeneratedGerm (C : IntermediateField ℚ ℂ) {ι : Type} (f : ι → ℂ → ℂ) : (ℂ → ℂ) → Prop
  | const (c : C) : IsGeneratedGerm C f fun _ => (c : ℂ)
  | gen (i : ι) : IsGeneratedGerm C f (f i)
  | add {g h : ℂ → ℂ} : IsGeneratedGerm C f g → IsGeneratedGerm C f h → IsGeneratedGerm C f fun s => g s + h s
  | mul {g h : ℂ → ℂ} : IsGeneratedGerm C f g → IsGeneratedGerm C f h → IsGeneratedGerm C f fun s => g s * h s
  | inv {g : ℂ → ℂ} : IsGeneratedGerm C f g → g 0 ≠ 0 → IsGeneratedGerm C f fun s => (g s)⁻¹
  | congr {g h : ℂ → ℂ} : IsGeneratedGerm C f g → g =ᶠ[𝓝 0] h → IsGeneratedGerm C f h

theorem IsGeneratedGerm.neg {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : IsGeneratedGerm C f g) : IsGeneratedGerm C f fun s => -g s :=
  ((IsGeneratedGerm.const (-1)).mul h).congr (Eventually.of_forall fun s => by simp)

theorem IsGeneratedGerm.sub {f : ι → ℂ → ℂ} {g h : ℂ → ℂ} (hg : IsGeneratedGerm C f g) (hh : IsGeneratedGerm C f h) : IsGeneratedGerm C f fun s => g s - h s :=
  (hg.add hh.neg).congr (Eventually.of_forall fun s => by simp [sub_eq_add_neg])

theorem IsGeneratedGerm.nat {f : ι → ℂ → ℂ} (n : ℕ) : IsGeneratedGerm C f fun _ => (n : ℂ) :=
  (IsGeneratedGerm.const (n : C)).congr (Eventually.of_forall fun s => by simp)

theorem IsGeneratedGerm.pow {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : IsGeneratedGerm C f g) (n : ℕ) : IsGeneratedGerm C f fun s => g s ^ n := by
  induction n with
  | zero => exact (IsGeneratedGerm.nat 1).congr (Eventually.of_forall fun s => by simp)
  | succ n ih => exact (ih.mul h).congr (Eventually.of_forall fun s => by simp [pow_succ])

theorem IsGeneratedGerm.aeval {κ : Type} {f : ι → ℂ → ℂ} {g : κ → ℂ → ℂ} (hg : ∀ k, IsGeneratedGerm C f (g k)) (H : MvPolynomial κ C) :
    IsGeneratedGerm C f fun s => aeval (fun k => g k s) H := by
  induction H using MvPolynomial.induction_on with
  | C c => exact (IsGeneratedGerm.const c).congr (Eventually.of_forall fun s => by simp)
  | add p q hp hq => exact (hp.add hq).congr (Eventually.of_forall fun s => by simp)
  | mul_X p k hp => exact (hp.mul (hg k)).congr (Eventually.of_forall fun s => by simp)

theorem IsGeneratedGerm.an {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) 0) {g : ℂ → ℂ} (h : IsGeneratedGerm C f g) :
    AnalyticAt ℂ g 0 := by
  induction h with
  | const c => exact analyticAt_const
  | gen i => exact hf i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h0 a => exact a.inv h0
  | congr _ e a => exact a.congr e

theorem IsGeneratedGerm.step (D : Derivation C ℂ ℂ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) 0 ∧ D (f i 0) = deriv (f i) 0 ∧ IsGeneratedGerm C f (deriv (f i))) {g : ℂ → ℂ}
    (h : IsGeneratedGerm C f g) : D (g 0) = deriv g 0 ∧ IsGeneratedGerm C f (deriv g) := by
  have an : ∀ {g : ℂ → ℂ}, IsGeneratedGerm C f g → ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ g s := fun h =>
    (h.an fun i => (hf i).1).eventually_analyticAt.mono fun _ hs => hs.differentiableAt
  induction h with
  | const c =>
    refine ⟨by simpa using D.map_algebraMap c, (IsGeneratedGerm.const 0).congr (Eventually.of_forall fun s => by simp)⟩
  | gen i => exact (hf i).2
  | @add g h hg hh a b =>
    have e : (fun s => deriv g s + deriv h s) =ᶠ[𝓝 0] deriv fun s => g s + h s := by
      filter_upwards [an hg, an hh] with s h1 h2 using (deriv_fun_add h1 h2).symm
    exact ⟨by rw [← e.self_of_nhds, map_add, a.1, b.1], (a.2.add b.2).congr e⟩
  | @mul g h hg hh a b =>
    have e : (fun s => deriv g s * h s + g s * deriv h s) =ᶠ[𝓝 0] deriv fun s => g s * h s := by
      filter_upwards [an hg, an hh] with s h1 h2 using (deriv_fun_mul h1 h2).symm
    refine ⟨?_, ((a.2.mul hh).add (hg.mul b.2)).congr e⟩
    rw [← e.self_of_nhds, D.leibniz, a.1, b.1]
    simp only [smul_eq_mul]
    ring
  | @inv g hg h0 a =>
    have e : (fun s => -deriv g s * ((g s)⁻¹ * (g s)⁻¹)) =ᶠ[𝓝 0] deriv fun s => (g s)⁻¹ := by
      filter_upwards [an hg, (hg.an fun i => (hf i).1).continuousAt.eventually_ne h0] with s h1 h2
      rw [deriv_fun_inv'' h1 h2]
      field_simp
    refine ⟨?_, (a.2.neg.mul ((hg.inv h0).mul (hg.inv h0))).congr e⟩
    rw [← e.self_of_nhds, D.leibniz_inv, a.1]
    simp only [smul_eq_mul]
    ring
  | @congr g h _ e a => exact ⟨by rw [← e.self_of_nhds, a.1, e.deriv_eq], a.2.congr e.deriv⟩

theorem IsGeneratedGerm.zero (D : Derivation C ℂ ℂ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) 0 ∧ D (f i 0) = deriv (f i) 0 ∧ IsGeneratedGerm C f (deriv (f i))) {g : ℂ → ℂ}
    (h : IsGeneratedGerm C f g) (h0 : g 0 = 0) : ∀ᶠ s in 𝓝 (0 : ℂ), g s = 0 := by
  have key : ∀ n : ℕ, ∀ g : ℂ → ℂ, IsGeneratedGerm C f g → g 0 = 0 → (n : ℕ∞) ≤ analyticOrderAt g 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => by simp
    | succ n ih =>
      intro g h h0
      obtain ⟨h1, h2⟩ := h.step D hf
      have h3 := (h.an fun i => (hf i).1).analyticOrderAt_deriv_add_one
      simp only [h0, sub_zero] at h3
      rw [← h3, Nat.cast_succ]
      exact add_le_add (ih _ h2 (by rw [← h1, h0, map_zero])) le_rfl
  exact analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n g h h0)

end ModularEffective.A

namespace ModularEffective

open Filter Topology MvPolynomial ModularEffective.A

theorem tay_holds : TaylorExpansionProperty := by
  intro C D ι f A B h H h0
  refine IsGeneratedGerm.zero D (f := f) (fun i => ⟨(h i).1, (h i).2.2.1, ?_⟩) (IsGeneratedGerm.aeval IsGeneratedGerm.gen H) h0
  have hB := IsGeneratedGerm.aeval (C := C) (f := f) IsGeneratedGerm.gen (B i)
  refine ((IsGeneratedGerm.aeval IsGeneratedGerm.gen (A i)).mul (hB.inv (h i).2.1)).congr ?_
  filter_upwards [(h i).2.2.2, (hB.an fun i => (h i).1).continuousAt.eventually_ne (h i).2.1] with s h1 h2
  rw [← h1, mul_inv_cancel_right₀ h2]

end ModularEffective
