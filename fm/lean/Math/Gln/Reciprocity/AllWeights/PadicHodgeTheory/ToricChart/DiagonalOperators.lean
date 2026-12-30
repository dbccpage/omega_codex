import Mathlib

set_option maxHeartbeats 200000

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.TorusSplit

variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] [Algebra A S] [Algebra A S']

theorem exists_mod (p n : ℕ) (f : S →ₗ[A] S') :
    ∃ f' : (S ⧸ Ideal.span {(p : S) ^ n}) →ₗ[A] (S' ⧸ Ideal.span {(p : S') ^ n}),
      ∀ x, f' (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := by
  refine ⟨(Submodule.liftQ ((Ideal.span {(p : S) ^ n}).restrictScalars A)
    ((Ideal.Quotient.mkₐ A (Ideal.span {(p : S') ^ n})).toLinearMap.comp f) ?_).comp
    (Submodule.Quotient.restrictScalarsEquiv A (Ideal.span {(p : S) ^ n})).symm.toLinearMap, fun _ => rfl⟩
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
  have e : (p : S) ^ n * y = p ^ n • y := by rw [nsmul_eq_mul, Nat.cast_pow]
  change Ideal.Quotient.mk _ (f _) = 0
  rw [e, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))

theorem exists_diagonal {I : Type} {d : ℕ} (b : Module.Basis I A S) (o : I) (ho : b o = 1) (σ : Fin d → S →ₗ[A] S)
    (χ : Fin d → I → A) (hσ : ∀ j a, σ j (b a) = χ j a • b a) (c : A) (hc : ∀ a, a ≠ o → ∃ j, χ j a - 1 ∣ c) :
    ∃ u : Fin d → S →ₗ[A] S, (∀ j l x, u j (σ l x) = σ l (u j x)) ∧
      ∀ x, ∑ j, (σ j (u j x) - u j x) = c • (x - algebraMap A S (b.coord o x)) := by
  classical
  have h : ∀ a, ∃ w : Fin d → A, ∑ j, (χ j a - 1) * w j = if a = o then 0 else c := fun a => by
    by_cases e : a = o
    · exact ⟨0, by simp [e]⟩
    · obtain ⟨j, w, hw⟩ := hc a e
      refine ⟨Pi.single j w, ?_⟩
      rw [if_neg e, hw, Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, mul_zero]) (by simp),
        Pi.single_eq_same]
  choose w hw using h
  have hu : ∀ j, ∃ u : S →ₗ[A] S, ∀ a, u (b a) = w a j • b a := fun j =>
    ⟨b.constr A fun a => w a j • b a, fun a => b.constr_basis A _ a⟩
  choose u hu using hu
  refine ⟨u, fun j l => LinearMap.congr_fun (f := (u j).comp (σ l)) (g := (σ l).comp (u j)) (b.ext fun a => ?_), fun x => ?_⟩
  · simp only [LinearMap.comp_apply, hσ, hu, map_smul]
    exact smul_comm _ _ _
  · have k : ∑ j, ((σ j).comp (u j) - u j) = c • (LinearMap.id - (Algebra.linearMap A S).comp (b.coord o)) := by
      refine b.ext fun a => ?_
      have e : ∀ j, ((σ j).comp (u j) - u j) (b a) = ((χ j a - 1) * w a j) • b a := fun j => by
        rw [LinearMap.sub_apply, LinearMap.comp_apply, hu, map_smul, hσ, smul_smul, ← sub_smul]
        congr 1
        ring
      rw [LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_smul, hw]
      by_cases e' : a = o
      · subst e'
        simp [Module.Basis.coord_apply, ← ho]
      · simp [Module.Basis.coord_apply, e', Finsupp.single_apply]
    have := LinearMap.congr_fun k x
    rw [LinearMap.sum_apply] at this
    exact this

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.TorusSplit
