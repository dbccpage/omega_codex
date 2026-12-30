import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Series
open WeierstrassCurve Polynomial IsLocalRing

def count {k : Type*} [CommRing k] (W : WeierstrassCurve k) : ℕ := Nat.card {q : k × k // W.toAffine.Equation q.1 q.2}

section
variable {k k' : Type*} [Field k] [Field k'] (W : WeierstrassCurve k)

theorem card_point [Finite k] (h : W.Δ ≠ 0) : Nat.card W.toAffine.Point = count W + 1 := by
  have : W.IsElliptic := ⟨h.isUnit⟩
  rw [Nat.card_congr W.toAffine.pointEquiv]; exact Finite.card_option

theorem count_map (e : k ≃+* k') : count (W.map e.toRingHom) = count W :=
  (Nat.card_congr <| (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun q => (W.toAffine.map_equation (f := e.toRingHom) e.injective q.1 q.2).symm).symm

theorem count_smul (c : VariableChange k) : count (c • W) = count W := by
  have u := c.u.ne_zero
  let e : k × k ≃ k × k := ⟨fun q => (c.u ^ 2 * q.1 + c.r, c.u ^ 3 * q.2 + c.s * c.u ^ 2 * q.1 + c.t),
    fun q => ((q.1 - c.r) / c.u ^ 2, (q.2 - c.s * (q.1 - c.r) - c.t) / c.u ^ 3),
    fun q => by ext <;> dsimp only <;> field_simp <;> ring, fun q => by ext <;> dsimp only <;> field_simp <;> ring⟩
  refine Nat.card_congr (e.subtypeEquiv fun q => ?_)
  rw [Affine.equation_iff', Affine.equation_iff', ← mul_eq_zero_iff_left (pow_ne_zero 6 u)]
  refine Eq.congr_left ?_
  simp only [e, Equiv.coe_fn_mk, toAffine, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp; ring
end

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {p : ℕ} [Fact p.Prime] (e : ResidueField R ≃+* ZMod p) (E : WeierstrassCurve K)
include e

theorem local_good (g : (E.minimal R).HasGoodReduction R) :
    E.localPolynomial R = 1 - C ((p : ℤ) - count ((E.minimal R).reduction R)) * X + C (p : ℤ) * X ^ 2 := by
  have : Finite (ResidueField R) := .of_equiv _ e.symm.toEquiv
  have h := (hasGoodReduction_iff_isElliptic_reduction R).1 g
  rw [localPolynomial, ite_eq_left g, card_point _ h.isUnit.ne_zero, Nat.card_congr e.toEquiv, Nat.card_zmod]
  congr 4; push_cast; ring

theorem local_cases : (∃ W : WeierstrassCurve ℤ, ¬(p : ℤ) ∣ W.Δ ∧
      E.localPolynomial R = 1 - C ((p : ℤ) - count (W.map (Int.castRingHom (ZMod p)))) * X + C (p : ℤ) * X ^ 2) ∨
    E.localPolynomial R = 1 - X ∨ E.localPolynomial R = 1 + X ∨ E.localPolynomial R = 1 := by
  by_cases g : (E.minimal R).HasGoodReduction R
  · have h := (hasGoodReduction_iff_isElliptic_reduction R).1 g
    obtain ⟨W, w⟩ : ∃ W : WeierstrassCurve ℤ, W.map (Int.castRingHom _) = ((E.minimal R).reduction R).map e.toRingHom := by
      generalize ((E.minimal R).reduction R).map e.toRingHom = V
      exact ⟨⟨V.a₁.val, V.a₂.val, V.a₃.val, V.a₄.val, V.a₆.val⟩, by ext <;> simp⟩
    refine .inl ⟨W, fun d => h.isUnit.ne_zero ?_, by rw [w, count_map, local_good R e E g]⟩
    have := congrArg Δ w
    rw [map_Δ, map_Δ, eq_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d] at this
    simpa using this.symm
  · right; rw [localPolynomial, ite_eq_right g]; split_ifs <;> simp

open IsDedekindDomain.HeightOneSpectrum in
theorem local_model (W : WeierstrassCurve ℤ) (c : VariableChange K) (m : W.map (Int.castRingHom K) = c • E) (d : ¬(p : ℤ) ∣ W.Δ) :
    E.localPolynomial R = 1 - C ((p : ℤ) - count (W.map (Int.castRingHom (ZMod p)))) * X + C (p : ℤ) * X ^ 2 := by
  let V := W.map (Int.castRingHom R)
  have v : V.map (algebraMap R K) = c • E := by rw [← m]; ext <;> simp [V]
  have i : WeierstrassCurve.IsIntegral R (c • E) := ⟨V, v.symm⟩
  obtain ⟨k, hk⟩ : ∃ k : VariableChange K, k • c • E = E.minimal R := ⟨(E.exists_isMinimal R).choose * c⁻¹, by rw [mul_smul, inv_smul_smul]; rfl⟩
  have unit : IsUnit V.Δ := by
    rw [← residue_ne_zero_iff_isUnit]; intro z
    exact d ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [V] using congrArg e z))
  have ker := IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid (A := R) (K := K)
  have one : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c • E).Δ = 1 := ker.ge ⟨V.Δ, unit, by rw [← v, map_Δ V]⟩
  have one' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (E.minimal R).Δ = 1 := by
    have b : k⁻¹ • E.minimal R = c • E := by rw [← hk, inv_smul_smul]
    have mx := (IsMinimal.val_Δ_maximal (R := R) (W := E.minimal R)).2 (j := k⁻¹) (by simpa only [b] using i)
    have l := (valuation_Δ_aux R (E.minimal R)).2
    simp only [b, one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, one] at mx l
    exact l.antisymm (mx l)
  have vu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (k.u : K) = 1 := by
    rw [← hk, variableChange_Δ, map_mul, one, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at one'
    simpa using (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 one'
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := ker.le vu
  obtain ⟨r, hr⟩ := variableChange_integral_of_u_integral (R := R) hk (u := u) hu
  have model : integralModel R (E.minimal R) = r • V := map_injective (IsFractionRing.injective R K) <| by
    dsimp only
    rw [← map_variableChange, v]
    exact (baseChange_integralModel_eq R _).trans (hk.symm.trans (by rw [← hr]; rfl))
  rw [local_good R e E ⟨one'⟩, reduction, model, ← map_variableChange, count_smul, ← count_map _ e]
  have : (V.map (residue R)).map e.toRingHom = W.map (Int.castRingHom (ZMod p)) := by ext <;> simp [V]
  rw [this]

end GaussianFoundations.Motives.Series
