import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.ComplexAutomorphisms

set_option autoImplicit false

open NumberField
open scoped IntermediateField ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Name
namespace SatoTateConjugacyConstructions

def level {R : Type} [CommRing R] (O : Subring R) {c : R} (h : 3 * c = 1) : Subgroup Rˣ where
  carrier := {u | c * (u.val - 1) ∈ O ∧ c * ((u⁻¹).val - 1) ∈ O}
  one_mem' := by simp
  inv_mem' m := ⟨m.2, m.1⟩
  mul_mem' {a b} m m' := by
    have key (x y : R) (p : c * (x - 1) ∈ O) (q : c * (y - 1) ∈ O) : c * (x * y - 1) ∈ O := by
      have e : c * (x * y - 1) = (3 : ℕ) * (c * (x - 1) * (c * (y - 1))) + c * (x - 1) + c * (y - 1) := by
        push_cast; linear_combination -c * (x - 1) * (y - 1) * h
      exact e ▸ add_mem (add_mem (mul_mem (natCast_mem O 3) (mul_mem p q)) p) q
    exact ⟨key _ _ m.1 m'.1, by rw [mul_inv, Units.val_mul]; exact key _ _ m.2 m'.2⟩

theorem third (R : Type) [Field R] [CharZero R] : 3 * (3⁻¹ : R) = 1 := by norm_num

abbrev units (R : Type) [Field R] [CharZero R] : Subgroup Rˣ := level (integralClosure ℤ R).toSubring (third R)

variable (ext : ReciprocityAllWeights.GaloisConjugates.Extension)
include ext

theorem one_le {s : ℂ} (int : IsIntegral ℤ s) (ne : s ≠ 0) : ∃ γ : ℂ ≃+* ℂ, 1 ≤ ‖γ s‖ := by
  have := IntermediateField.adjoin.finiteDimensional (int.tower_top (A := ℚ))
  have : NumberField ℚ⟮s⟯ := {}
  have : Countable ℚ⟮s⟯ := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have i : IsIntegral ℤ (IntermediateField.AdjoinSimple.gen ℚ s) :=
    (isIntegral_algHom_iff (algebraMap ℚ⟮s⟯ ℂ).toIntAlgHom (algebraMap ℚ⟮s⟯ ℂ).injective).1 int
  obtain ⟨σ, h⟩ := exists_conjugate_one_le_norm (α := (⟨_, i⟩ : 𝓞 ℚ⟮s⟯)) fun e => ne (congrArg (fun x : 𝓞 ℚ⟮s⟯ => (x.1 : ℂ)) e)
  obtain ⟨γ, e⟩ := ext _ (algebraMap ℚ⟮s⟯ ℂ) σ
  exact ⟨γ, h.trans_eq (congrArg norm (e _).symm)⟩

theorem eq_one {z : ℂˣ} (m : z ∈ units ℂ) (h : ∀ γ : ℂ ≃+* ℂ, ‖γ z‖ ≤ 1) : z = 1 := by
  by_contra ne
  obtain ⟨γ, le⟩ := one_le ext m.1 (mul_ne_zero (by norm_num) (sub_ne_zero.2 (mt Units.val_eq_one.1 ne)))
  have := norm_sub_le (γ z) 1
  simp only [map_mul, map_inv₀, map_ofNat, map_sub, map_one, norm_mul, norm_inv, Complex.norm_ofNat, norm_one] at le this
  linarith [h γ]

theorem eq_one_of_fixed {z : ℂˣ} (m : z ∈ units ℂ) (h : ∀ γ : ℂ ≃+* ℂ, γ z = z) : z = 1 := by
  rcases le_total ‖(z : ℂ)‖ 1 with le | le
  · exact eq_one ext m fun γ => (h γ).symm ▸ le
  · refine inv_eq_one.1 (eq_one ext (inv_mem m) fun γ => ?_)
    rw [Units.val_inv_eq_inv_val, map_inv₀, h, norm_inv]
    exact inv_le_one_of_one_le₀ le

theorem prod_eq_one {K : Type} [Field K] [NumberField K] {a : (K →+* ℂ) → ℤ} {w : ℤ}
    (h : ∀ (γ : ℂ ≃+* ℂ) τ, a (γ.toRingHom.comp τ) + a (γ.toRingHom.comp (ComplexEmbedding.conjugate τ)) = w)
    {u : Kˣ} (m : u ∈ units K) : ∏ τ : K →+* ℂ, τ u ^ a τ = 1 := by
  have mem (b : (K →+* ℂ) → ℤ) : ∃ z ∈ units ℂ, z.val = ∏ τ : K →+* ℂ, τ u ^ b τ := by
    refine ⟨∏ τ : K →+* ℂ, Units.map τ.toMonoidHom u ^ b τ, prod_mem fun τ _ => Subgroup.zpow_mem _ (And.intro ?_ ?_) _, by simp⟩
    · simpa [map_ofNat, mem_integralClosure_iff] using IsIntegral.map τ.toIntAlgHom m.1
    · simpa [map_ofNat, mem_integralClosure_iff] using IsIntegral.map τ.toIntAlgHom m.2
  have move (γ : ℂ ≃+* ℂ) (b : (K →+* ℂ) → ℤ) :
      γ (∏ τ : K →+* ℂ, τ u ^ b τ) = ∏ τ : K →+* ℂ, τ u ^ b (γ.symm.toRingHom.comp τ) := by
    rw [map_prod]
    refine (Fintype.prod_equiv ⟨fun τ => γ.symm.toRingHom.comp τ, fun τ => γ.toRingHom.comp τ, fun τ => ?_, fun τ => ?_⟩ _ _ fun τ => ?_).symm
    · ext; simp
    · ext; simp
    · simp
  obtain ⟨n, mn, en⟩ := mem fun _ => w
  obtain ⟨z, mz, ez⟩ := mem a
  have one := eq_one_of_fixed ext mn fun γ => by rw [en, move]
  rw [← ez, eq_one ext mz fun γ => ?_, Units.val_one]
  have e : γ z * starRingAut (γ z) = 1 := by
    rw [ez, move, move, ← Finset.prod_mul_distrib, ← Units.val_one, ← one, en]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← zpow_add₀ ((map_ne_zero τ).2 u.ne_zero), ← h γ.symm τ]
    rfl
  have := congrArg norm e
  simp only [starRingAut_apply, norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg (γ z)]

end SatoTateConjugacyConstructions
end MainClauses.ArithmeticGeometry.Name
