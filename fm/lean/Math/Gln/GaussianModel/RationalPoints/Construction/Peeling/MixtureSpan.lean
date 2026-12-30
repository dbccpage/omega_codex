import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Mixture
open Probe
variable {Z : Flow} {S : Zeros.Spectrum Z} {D E J : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [FiniteDimensional ℝ E]

theorem Positive.nonpos {Q : Submodule ℝ (D → ℝ)} {P : Mixture D} {f} (h : Positive Q P) (m : f ∈ Q) (n : ∀ x, 0 ≤ f x) (z : ∀ x ∈ P.support, f x = 0) (x) :
    f x ≤ 0 := by
  obtain ⟨C, -, l⟩ := h.exists_bound (dirac x)
  simpa [show P.eval f = 0 from (eval_eq ..).trans (Finset.sum_eq_zero fun x m => by simp [z x m])] using l f m n

theorem span_of_forms {s : Set E} (h : ∀ g : Form E, (∀ x, 0 ≤ g x) → (∀ x ∈ s, g x = 0) → ∀ x, g x ≤ 0) : span s = ⊤ := by
  obtain ⟨n, p⟩ := Form.exists_posDef (E := E)
  have : IsProbeSpace (span s) := ⟨inferInstance, fun z _ => shift_mem_span z⟩
  by_contra b
  obtain ⟨y, o, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <| LinearMap.ker_ne_bot_of_finrank_lt (f := n.bil.domRestrict₂ (span s)) <| by
    simpa using Submodule.finrank_lt b
  have := h (.comap (n.kappaMap y) (.normSq S)) (by simp) (fun x m => by
    have e := n.inner_kappa y x (n.kappa y x)
    rw [Form.bil_mul, real_inner_self_eq_norm_sq] at e
    simpa using e.trans (LinearMap.congr_fun o ⟨_, IsProbeSpace.mul_mem (subset_span m) _⟩)) y
  exact (p y z).ne' (by rw [← n.bil_self, ← n.τ_kappa, show n.kappa y y = 0 by simpa using this, map_zero])

theorem Positive.span_eq {P : Mixture E} (h : Positive (forms E) P) : span (P.support : Set E) = ⊤ := span_of_forms fun g => h.nonpos g.2

variable {P : Mixture (E ⊕ (J → ℤ))} (h : Positive (sumForms (forms E) (intForms (J → ℤ))) P)
include h

theorem Positive.span_inl : span (Sum.inl ⁻¹' (P.support : Set (E ⊕ (J → ℤ)))) = ⊤ := span_of_forms fun g n z x =>
  h.nonpos (f := Sum.elim g 0) ⟨g.2, zero_mem (intForms _)⟩ (by simpa) (Sum.forall.2 ⟨z, fun _ _ => rfl⟩) (.inl x)

theorem Positive.span_inr (t : J → ℤ) : ∃ n : ℤ, n ≠ 0 ∧ n • t ∈ Submodule.span ℤ (Sum.inr ⁻¹' (P.support : Set (E ⊕ (J → ℤ)))) := by
  set U := Submodule.span ℤ (Sum.inr ⁻¹' (P.support : Set (E ⊕ (J → ℤ))))
  let π := TensorProduct.mk ℤ ℚ ((J → ℤ) ⧸ U) 1
  have : IsLocalizedModule (nonZeroDivisors ℤ) π := (isLocalizedModule_iff_isBaseChange _ ℚ _).2 (TensorProduct.isBaseChange ..)
  obtain ⟨n, e⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) π (m := U.mkQ t)).1 <| (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ℓ => by
    refine (Rat.cast_eq_zero (α := ℝ)).1 ((sq_nonpos_iff _).1 ?_)
    exact h.nonpos (f := Sum.elim 0 fun v => (ℓ (π (U.mkQ v)) : ℝ) ^ 2) ⟨zero_mem (forms E), fun _ _ => by
      simp only [LinearMap.funLeft_apply, Sum.elim_inr, map_add, map_sub]; push_cast; ring⟩
      (by simp [sq_nonneg]) (Sum.forall.2 ⟨fun _ _ => rfl, fun v m => by simp [(Submodule.Quotient.mk_eq_zero U).2 (Submodule.subset_span m)]⟩) (.inr t)
  exact ⟨n, nonZeroDivisors.coe_ne_zero n, (Submodule.Quotient.mk_eq_zero U).1 e⟩

end GaussianFoundations.Points.Construction.Mixture
