import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.HodgeTateWeights
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.TateModuleLine
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.PotentiallyGood
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SolubleExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
namespace EllipticFrobeniusPurity
open TateModuleNonzeroMonodromy EllipticBigImage

variable {p : ℕ} [Fact p.Prime]

theorem det_tr (A : GL (Fin 2) ℤ_[p]) : A.val.det * ((A⁻¹).val).trace = A.val.trace := by
  have h : A.val.det • (A⁻¹).val = A.val.adjugate := by
    calc A.val.det • (A⁻¹).val = (A.val.adjugate * A.val) * (A⁻¹).val := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = A.val.adjugate := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have t := congrArg Matrix.trace h
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two] at t
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, t]; simp [add_comm]

theorem det_det (A : GL (Fin 2) ℤ_[p]) : A.val.det * ((A⁻¹).val).det = 1 := by
  rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]

theorem root_eq (f : ℤ_[p] →+* Ql p) (A : GL (Fin 2) ℤ_[p]) {α : Ql p}
    (h : (f.mapMatrix ((A⁻¹).val)ᵀ).charpoly.IsRoot α) :
    f A.val.det * α ^ 2 - f A.val.trace * α + 1 = 0 := by
  change ((((A⁻¹).val)ᵀ).map f).charpoly.IsRoot α at h
  rw [Matrix.charpoly_map, Matrix.charpoly_transpose, Matrix.charpoly_fin_two, IsRoot.def, eval_map] at h
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X] at h
  have e1 := congrArg f (det_tr A)
  have e2 := congrArg f (det_det A)
  rw [map_mul] at e1 e2
  rw [map_one] at e2
  calc f A.val.det * α ^ 2 - f A.val.trace * α + 1
      = f A.val.det * (α ^ 2 - f ((A⁻¹).val).trace * α + f ((A⁻¹).val).det) := by
        rw [← e1, ← e2]; ring
    _ = 0 := by rw [h, mul_zero]

theorem weil (a q : ℝ) (hq : a ^ 2 ≤ 4 * q) (w : ℂ) (h : w ^ 2 - a * w + q = 0) : Complex.normSq w = q := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [sq] at hr hi
  rw [Complex.normSq_apply]
  by_cases h0 : w.im = 0
  · rw [h0] at hr ⊢
    have : (2 * w.re - a) ^ 2 = 0 := by nlinarith
    have h2 : 2 * w.re - a = 0 := by simpa using this
    nlinarith
  · have h2 : 2 * w.re = a := by
      have : w.im * (2 * w.re - a) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · exact absurd h3 h0
      · linarith
    linear_combination -hr + w.re * h2

def FrL : Prop := ∀ (k : Fld) (P : Ideal Zb) (φ : G), FiniteDimensional ℚ k → P.IsMaximal → IsFrob k P φ → φ ∈ loc k P
def EzF : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (φ : G), FiniteDimensional ℚ k → P.IsMaximal →
  (p : Zb) ∉ P → IsFrob k P φ → ((EllipticTateModule.ez p φ : ℤ_[p]ˣ) : ℤ_[p]) = EllipticTateModule.normOfPlaceUnder k P

theorem residueCard_agree (k : Fld) (P : Ideal Zb) : GaloisComparison.qq k P = EllipticTateModule.normOfPlaceUnder k P := rfl

theorem norm_sq_frobenius_eigenvalue_of_good_reduction (tG : EllipticTateModule.T.TateModuleGoodReduction) (gB : EllipticTateModule.T.GoodReductionBasics) (ι : Ql p ≃+* ℂ) {W : WeierstrassCurve Qb}
    {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]} {K : Fld} (h : EllipticTateModule.IsEllipticCurveOver K W) (hρ : EllipticTateModule.Tate K W e ρ) {P : Ideal Zb}
    (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) {a : ℤ} (ha : EllipticTateModule.GoodAt K W P a) (φ : G) (hφ : IsFrob K P φ) (α : Ql p)
    (hα : (gen (EllipticTateModule.du ρ) φ).val.charpoly.IsRoot α) : ‖ι α‖ ^ 2 = ((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℝ)⁻¹ := by
  obtain ⟨htr, hdet, -⟩ := (tG p K W e ρ P a h hρ hP ha hp).2 φ hφ
  have hb := ((gB K W h).2 P a hP ha).2.2.1
  rw [generic_dual_eq_inv_transpose] at hα
  have r := root_eq (hQ p) (ρ φ) hα
  rw [htr, hdet, map_natCast, map_intCast] at r
  have r2 := congrArg ι r
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_intCast, map_one, map_zero] at r2
  have hb' : (a : ℝ) ^ 2 ≤ 4 * ((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℝ) := by exact_mod_cast hb
  have hq0 : ((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℝ) ≠ 0 := by
    intro h0
    have a0 : (a : ℝ) = 0 := by nlinarith
    have h0' : ((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℂ) = 0 := by exact_mod_cast h0
    have a0' : (a : ℂ) = 0 := by exact_mod_cast a0
    rw [h0', a0'] at r2
    simp at r2
  have hw : (((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℂ) * ι α) ^ 2 - ((a : ℝ) : ℂ) * (((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℂ) * ι α) +
      (((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℝ) : ℂ) = 0 := by
    have e1 : (((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℂ) * ι α) ^ 2 - ((a : ℝ) : ℂ) * (((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℂ) * ι α) +
        (((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℝ) : ℂ) = ((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℂ) * (((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℂ) * ι α ^ 2 - (a : ℂ) * ι α + 1) := by
      push_cast; ring
    rw [e1, r2, mul_zero]
  have n1 := weil _ _ hb' _ hw
  rw [Complex.normSq_mul, show ((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℂ) = (((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.normSq_ofReal] at n1
  rw [Complex.sq_norm]
  have n2 : ((EllipticTateModule.normOfPlaceUnder K P : ℕ) : ℝ) * Complex.normSq (ι α) = 1 :=
    mul_left_cancel₀ hq0 (by rw [mul_one, ← mul_assoc]; exact n1)
  exact eq_inv_of_mul_eq_one_right n2

theorem frobenius_eigenvalue_eq_one_or_inv_qP (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (fL : FrL) (eF : EzF) (ι : Ql p ≃+* ℂ) {M : Fld} [NumberField M]
    {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]} (h : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ)
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (hj : ¬ TotallyRealModularity.IsJIntegralAt W P) :
    ∃ N : Fld, M ≤ N ∧ FiniteDimensional ℚ N ∧ ∀ φ, IsFrob N P φ → ∀ α : Ql p,
      (gen (EllipticTateModule.du ρ) φ).val.charpoly.IsRoot α → ι α = 1 ∨ ((EllipticTateModule.normOfPlaceUnder N P : ℕ) : ℂ) * ι α = 1 := by
  haveI := cM_ell M W h
  obtain ⟨δ, -, ⟨N₀, f₀, hδ⟩, -, -, hl⟩ := mZ M (cM M W h) P hP (not_jInt_of_not_jIntP h hP hj)
  obtain ⟨⟨X, hX⟩, -⟩ := hl p e ρ hp hρ
  have := h.fd
  refine ⟨M ⊔ N₀, le_sup_left, inferInstance, fun φ hφ α hα => ?_⟩
  have φd := Subgroup.mem_inf.1 (fL _ P φ inferInstance hP hφ)
  have gl : φ ∈ loc M P := Subgroup.mem_inf.2 ⟨φd.1, gal_anti le_sup_left φd.2⟩
  have d1 : δ φ = 1 := hδ φ (Subgroup.mem_inf.2 ⟨gl, gal_anti le_sup_right φd.2⟩)
  have e1 := eF p (M ⊔ N₀) P φ inferInstance hP hp hφ
  obtain ⟨h10, h00, h11⟩ := hX φ gl
  rw [d1] at h00 h11
  simp only [Units.val_one, Int.cast_one, one_mul] at h00 h11
  rw [e1] at h00
  have hv : (X * ρ φ * X⁻¹).val = X.val * (ρ φ).val * (X⁻¹).val := by rw [Units.val_mul, Units.val_mul]
  have htr : (ρ φ).val.trace = (EllipticTateModule.normOfPlaceUnder (M ⊔ N₀) P : ℤ_[p]) + 1 := by
    have t := Matrix.trace_units_conj X (ρ φ).val
    rw [← hv, Matrix.trace_fin_two, h00, h11] at t
    exact t.symm
  have hdet : (ρ φ).val.det = (EllipticTateModule.normOfPlaceUnder (M ⊔ N₀) P : ℤ_[p]) := by
    have t := Matrix.det_units_conj X (ρ φ).val
    rw [← hv, Matrix.det_fin_two, h00, h11, h10] at t
    rw [← t]; ring
  rw [generic_dual_eq_inv_transpose] at hα
  have r := root_eq (hQ p) (ρ φ) hα
  rw [htr, hdet, map_add, map_natCast, map_one] at r
  have r2 := congrArg ι r
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one, map_zero] at r2
  have f : (((EllipticTateModule.normOfPlaceUnder (M ⊔ N₀) P : ℕ) : ℂ) * ι α - 1) * (ι α - 1) = 0 := by rw [← r2]; ring
  rcases mul_eq_zero.1 f with t | t
  · exact Or.inr (sub_eq_zero.1 t)
  · exact Or.inl (sub_eq_zero.1 t)

theorem ellipticPurityWeightOne_of (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (pG : TotallyRealModularity.PotentiallyGoodReduction) (tG : EllipticTateModule.T.TateModuleGoodReduction) (gB : EllipticTateModule.T.GoodReductionBasics) (fL : FrL) (eF : EzF) :
    CurveWithPrescribedPoles.EllipticPurityWeightOne := by
  intro p _ ι M _ U W e ρ hM hU hne hW hρ P hP hp
  by_cases hj : TotallyRealModularity.IsJIntegralAt W P
  · obtain ⟨K, hMK, hK, a, ha⟩ := exists_goodAt_of_jInvariant_integral pG hW.ovr hP hj
    refine ⟨K, hMK, hK, fun φ hφ α hα => ⟨0, by norm_num, ?_, fun _ => rfl⟩⟩
    rw [norm_sq_frobenius_eigenvalue_of_good_reduction tG gB ι (curve_definedOver_mono hW.ovr hMK hK) (tate_mono hρ hMK) hP hp ha φ hφ α hα, residueCard_agree]
    norm_num
    rw [Real.rpow_neg_one]
  · have hnz := nz_of_mul mZ hW.ovr hρ hP hp hj
    obtain ⟨N, hMN, hN, hr⟩ := frobenius_eigenvalue_eq_one_or_inv_qP mZ fL eF ι hW.ovr hρ hP hp hj
    refine ⟨N, hMN, hN, fun φ hφ α hα => ?_⟩
    rw [residueCard_agree]
    rcases hr φ hφ α hα with t | t
    · refine ⟨1, by norm_num, ?_, fun hn => absurd hnz hn⟩
      rw [t]; norm_num
    · refine ⟨-1, by norm_num, ?_, fun hn => absurd hnz hn⟩
      have t2 := congrArg (fun z : ℂ => ‖z‖) t
      simp only [norm_mul, Complex.norm_natCast, norm_one] at t2
      have hq : ((EllipticTateModule.normOfPlaceUnder N P : ℕ) : ℝ) ≠ 0 := fun h0 => by rw [h0, zero_mul] at t2; exact zero_ne_one t2
      rw [eq_inv_of_mul_eq_one_right t2]
      norm_num

end EllipticFrobeniusPurity
end DeRhamReciprocity.N
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DeRhamReciprocity.N

theorem eNz_holds : CurveWithPrescribedPoles.ENz := TateModuleNonzeroMonodromy.eNz_of TotallyRealModularity.mulZ TotallyRealModularity.potentiallyGoodReduction_holds EllipticTateModule.L.tateModuleGoodReduction₂

theorem ellipticPurityWeightOne_holds : CurveWithPrescribedPoles.EllipticPurityWeightOne :=
  EllipticFrobeniusPurity.ellipticPurityWeightOne_of TotallyRealModularity.mulZ TotallyRealModularity.potentiallyGoodReduction_holds EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.L.goodReductionBasics₂ (fun _ _ _ hk hP h => LocalLiftingRing.B.frob_loc hk hP h)
    (fun p _ _ _ _ hk hP hp h => TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob (l := p) hk hP hp h)

theorem eBig_holds (hI : AdjointUnipotentIrreducibility.EllipticStronglyIrreducible) (hA : AdjointUnipotentIrreducibility.AdU) : CurveWithPrescribedPoles.EllipticBigImage₂ :=
  EllipticBigImage.eBig_of EllipticTateModule.L.existenceProperty TotallyRealModularity.mulZ (fun p _ _ hP hp _ hg => TotallyRealModularity.FrobeniusRootsBaseChange.cyclotomicCharacter_inertia_eq_one (l := p) hP hp hg) hI hA

end DeRhamReciprocity.N

end
