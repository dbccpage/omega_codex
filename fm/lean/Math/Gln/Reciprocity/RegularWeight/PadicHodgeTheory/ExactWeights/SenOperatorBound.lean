import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.AdmissibleSublattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.TorsionLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.DistinctWeightsLimit
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.RegularityAndLimit
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.RationalVectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.TowerCohomology
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Branching.VanishingIdealSums
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.InverseFrobeniusDensity
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal BreuilKisin.LimitsOfData
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.SenBdRDerivationBound
variable {p : ℕ} [Fact p.Prime]

theorem der' (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h : ℕ) : ∃ D : BdRPlus p →+ BdRPlus p,
    (∀ a ∈ K, ∀ x, D (fD p a * x) = fD p a * D x) ∧
    (∀ j ≤ h, ∀ y, xiBdRPlus p ^ (j + 1) ∣ D (xiBdRPlus p ^ j * y) - j * (xiBdRPlus p ^ j * y)) ∧
    ∀ f : ℕ → ℕ, ∃ c, ∀ y, (∀ κ, Bd κ (f κ) y) → Bd (h + 1) c (D y) := by
  obtain ⟨s, s1, s2, s3⟩ := sec K
  choose δ₀ hδ using fun x : BdRPlus p => (thetaBdR_eq_zero_iff_xi_dvd (x - s (thD p x))).1 (by rw [map_sub, s1, sub_self])
  let δ : BdRPlus p →+ BdRPlus p := AddMonoidHom.mk' δ₀ fun a b => mul_left_cancel₀ xB_ne_zero (by
    rw [mul_add, ← hδ, ← hδ, ← hδ, map_add, map_add]; ring)
  replace hδ : ∀ x, x - s (thD p x) = xiBdRPlus p * δ x := hδ
  have d1 : ∀ y, δ (xiBdRPlus p * y) = y := fun y => mul_left_cancel₀ xB_ne_zero (by
    rw [← hδ, map_mul, thetaBdR_xi, zero_mul, map_zero, sub_zero])
  have d2 : ∀ a ∈ K, ∀ x, δ (fD p a * x) = fD p a * δ x := fun a ha x => mul_left_cancel₀ xB_ne_zero (by
    rw [← hδ, mul_left_comm, ← hδ, map_mul, thetaBdR_algClosureToBdRPlus, s2 a ha, mul_sub])
  have d3 : ∀ κ c, ∃ c', ∀ y, Bd (κ + 1) c y → Bd κ c' (δ y) := fun κ c => by
    obtain ⟨c₁, h1⟩ := s3 (κ + 1)
    refine ⟨c₁ + c, fun y hy => ?_⟩
    have : Bd (κ + 1) (c₁ + c) (y - s (thD p y)) := by
      rw [sub_eq_add_neg]
      refine (hy.mono (by omega)).add (Bd.shift ?_).neg
      obtain ⟨r, d, e⟩ := hy
      rw [← nat_lin, th_bd e]; exact h1 _
    obtain ⟨r, d, e⟩ := this
    rw [hδ] at e
    obtain ⟨r', rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus (r := r) ⟨p ^ (c₁ + c) * δ y - xiBdRPlus p ^ κ * d, by linear_combination -e⟩
    exact ⟨r', d, mul_left_cancel₀ xB_ne_zero (by rw [map_mul] at e; linear_combination e)⟩
  have e1 : ∀ i y, δ^[i] (xiBdRPlus p ^ i * y) = y := fun i y => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Function.iterate_succ_apply, mul_assoc, d1, ih]
  have e2 : ∀ i, ∀ a ∈ K, ∀ x, δ^[i] (fD p a * x) = fD p a * δ^[i] x := fun i a ha x => by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, d2 a ha]
  have e3 : ∀ i κ c, ∃ c', ∀ y, Bd (κ + i) c y → Bd κ c' (δ^[i] y) := fun i => by
    induction i with
    | zero => exact fun κ c => ⟨c, fun y h => h⟩
    | succ i ih =>
      intro κ c
      obtain ⟨c₁, h1⟩ := d3 (κ + i) c
      obtain ⟨c₂, h2⟩ := ih κ c₁
      exact ⟨c₂, fun y hy => h2 _ (h1 _ hy)⟩
  refine ⟨AddMonoidHom.mk' (fun x => ∑ i ∈ Finset.range h, xiBdRPlus p ^ (i + 1) * δ^[i + 1] x) fun a b => by
    simp only [iterate_map_add, mul_add, Finset.sum_add_distrib], fun a ha x => ?_, fun j hj y => ?_, ?_⟩
  · simp only [AddMonoidHom.mk'_apply, e2 _ a ha, Finset.mul_sum, mul_left_comm (fD p a)]
  · rw [AddMonoidHom.mk'_apply, ← Finset.sum_range_add_sum_Ico _ hj, Finset.sum_congr rfl
      (g := fun _ => xiBdRPlus p ^ j * y) fun i hi => ?_]
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_sub_cancel_left]
      exact Finset.dvd_sum fun i hi => (pow_dvd_pow _ (by have := Finset.mem_Ico.1 hi; omega)).mul_right _
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Finset.mem_range.1 hi))
      rw [pow_add (xiBdRPlus p) i.succ, mul_assoc, e1]
  · intro f
    choose c hc using fun i => e3 (i + 1) (h + 1) (f (h + 1 + (i + 1)))
    refine ⟨(Finset.range h).sup fun i => 0 + c i, fun y hy => Bd.sum fun i hi =>
      (Bd.mul ?_ (hc i _ (hy _))).mono (Finset.le_sup (f := fun i => 0 + c i) hi)⟩
    rw [← map_pow]; exact Bd.int _

end NonPolarizableAndCovers.SenBdRDerivationBound
end
end
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Matrix BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.SenOperatorLimit
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 600000 in
theorem sen_gen (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h c : ℕ) (f : ℕ → ℕ)
    (C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop)
    (hU : ∀ (N : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]), C N ρ → ∃ P Q : Matrix (Fin N) (Fin N) (BdRPlus p),
      (∀ g ∈ K.fixingSubgroup, (ρ g).val.map (ιp.comp (aB (p := p) ℤ_[p])) * P.map (σDp g) = P) ∧
      P * Q = ((p : BdRPlus p) ^ c * Z.tD p ^ h) • (1 : Matrix (Fin N) (Fin N) (BdRPlus p)) ∧
      ∀ i j κ, Bd κ (f κ) (P i j) ∧ Bd κ (f κ) (Q i j)) : ∃ η : PadicComplexIntegers₃ p, η ≠ 0 ∧
    ∀ (N : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]), C N ρ →
      ∃ (Θ : Matrix (Fin N) (Fin N) (PadicComplexIntegers₃ p)) (M : GL (Fin N) ℂ_[p]) (lam : Fin N → ℕ), (∀ l, lam l ≤ h) ∧
        (∀ g ∈ K.fixingSubgroup, (ρ g).val.map (zC (p := p)) * M.val.map (σC g) *
          diagonal (fun l => eC g ^ lam l) = M.val) ∧
        Θ.map (complexIntegersInclusion (p := p)) * M.val = M.val * diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - lam l) := by
  obtain ⟨D, D1, D2, D3⟩ := SenBdRDerivationBound.der' K h
  obtain ⟨c₀, D3⟩ := D3 f
  obtain ⟨u, hu⟩ := (Z.associated_tBdRPlus_xi (p := p)).symm
  obtain ⟨k, r₀, d₀, e₀⟩ := D_bdd (u.val ^ h) 1
  have e1 : (p : ℂ_[p]) ^ k * thD p u ^ h = θ p r₀ := by
    rw [← map_pow]; exact th_bd e₀
  have u0 : thD p u ≠ 0 := (G.D_unit _).1 u.isUnit
  have p0 := p_ne_zero (p := p)
  refine ⟨p ^ ((f (h + 1) + c₀) + c) * θ p r₀, fun e => ?_, fun N ρ hρ => ?_⟩
  · have := congrArg Subtype.val e
    push_cast at this
    rw [← e1] at this
    exact mul_ne_zero (pow_ne_zero _ p0) (mul_ne_zero (pow_ne_zero _ p0) (pow_ne_zero _ u0)) this
  obtain ⟨P, Q, a1, a2, hB⟩ := hU N ρ hρ
  obtain ⟨v, hv⟩ := ((G.isUnit_p_bdRPlus (p := p)).pow c).mul (u.isUnit.pow h) |>.exists_right_inv
  obtain ⟨G, M, lam, ⟨G, rfl⟩, g1, g2, ⟨M, rfl⟩⟩ := core_aux (Z.tD p) Z.associated_tBdRPlus_xi Z.galois_tBdRPlus_eq_cyclotomic_mul N h _ P (v • Q)
    K.fixingSubgroup_isOpen (by
      rw [Matrix.mul_smul, a2, smul_smul, ← hu]; congr 1; linear_combination xiBdRPlus p ^ h * hv)
    fun g hg => ⟨GeneralLinearGroup.map (ιp.comp (aB (p := p) ℤ_[p])) (ρ g), a1 g hg⟩
  have eP : P = M⁻¹.val * (diagonal (fun l => Z.tD p ^ lam l) * G.val.map (fD p)) := by
    rw [← g2, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have gK : ∀ i j, G.val i j ∈ K := fun i j => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    exact fun g hg => congrFun (congrFun (g1 g hg) i) j
  have b1 : ∀ l j, Z.tD p ^ lam l * (G.val.map (fD p) * Q) l j = p ^ c * Z.tD p ^ h * M.val l j := fun l j => by
    have := congrArg (· * Q) g2
    simp only [Matrix.mul_assoc, a2, Matrix.mul_smul, Matrix.mul_one] at this
    rw [← diagonal_mul (fun l => Z.tD p ^ lam l), ← this]; rfl
  have le : ∀ l, lam l ≤ h := fun l => by
    by_contra! lt
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt lt
    have := congrFun (congrFun M.mul_inv l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have e : Z.tD p ^ h * (p : BdRPlus p) ^ c = Z.tD p ^ h * (Z.tD p * ∑ j, Z.tD p ^ s *
        (G.val.map (fD p) * Q) l j * M⁻¹.val j l) := by
      rw [← mul_one (_ * _ ^ c), ← this]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := b1 l j
      rw [hs] at this
      linear_combination (-M⁻¹.val j l) * this
    have := congrArg (thD p) (mul_left_cancel₀ (pow_ne_zero _ Z.tBdRPlus_ne_zero) e)
    rw [map_mul, th_t, zero_mul, map_pow, map_natCast] at this
    exact pow_ne_zero _ p0 this
  have b2 : ∀ l j, ∃ y, Z.tD p ^ lam l * D ((G.val.map (fD p) * Q) l j) = xiBdRPlus p ^ h * y ∧
      thD p y = p ^ c * thD p u ^ h * ((h : ℂ_[p]) - lam l) * thD p (M.val l j) := fun l j => by
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (le l)
    have e : (G.val.map (fD p) * Q) l j = xiBdRPlus p ^ s * (p ^ c * u.val ^ s * M.val l j) :=
      mul_left_cancel₀ (pow_ne_zero (lam l) Z.tBdRPlus_ne_zero) (by rw [b1, hs, ← hu]; ring)
    obtain ⟨w, hw⟩ := D2 s (by omega) (p ^ c * u.val ^ s * M.val l j)
    refine ⟨s * p ^ c * u.val ^ h * M.val l j + xiBdRPlus p * u.val ^ lam l * w, ?_, ?_⟩
    · rw [e, sub_eq_iff_eq_add.1 hw, hs, ← hu]; ring
    · simp only [map_add, map_mul, map_pow, map_natCast, thetaBdR_xi, hs]; push_cast; ring
  choose Y y1 y2 using b2
  have b3 : P * Q.map D = xiBdRPlus p ^ h • (M⁻¹.val * of Y) := by
    have : G.val.map (fD p) * Q.map D = (G.val.map (fD p) * Q).map D := by
      ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, D1 _ (gK _ _)]
    rw [eP, Matrix.mul_assoc, Matrix.mul_assoc, this, ← Matrix.mul_smul]
    congr 1; ext i j; rw [diagonal_mul]; exact y1 i j
  have b4 : ∀ i j, ∃ z : PadicComplexIntegers₃ p, (z : ℂ_[p]) = p ^ ((f (h + 1) + c₀)) * thD p ((M⁻¹.val * of Y) i j) := fun i j => by
    have : Bd (h + 1) ((f (h + 1) + c₀)) ((P * Q.map D) i j) := by
      rw [Matrix.mul_apply]
      exact Bd.sum fun l _ => (hB i l (h + 1)).1.mul (D3 _ fun κ => (hB l j κ).2)
    obtain ⟨r, d, e⟩ := this
    rw [b3, Matrix.smul_apply, smul_eq_mul] at e
    obtain ⟨r, rfl⟩ := xi_pow_dvd_of_xB_pow_dvd_aD h r ⟨p ^ ((f (h + 1) + c₀)) * (M⁻¹.val * of Y) i j - xiBdRPlus p * d, by
      linear_combination -e⟩
    refine ⟨θ p r, (th_bd (κ := 0) (d := d) (mul_left_cancel₀ (pow_ne_zero h xB_ne_zero) ?_)).symm⟩
    rw [map_mul, map_pow] at e
    linear_combination e
  choose Z hZ using b4
  refine ⟨of fun i j => p ^ k * Z i j, GeneralLinearGroup.map (thD p) M⁻¹, lam, le, fun g hg => ?_, ?_⟩
  · have e := a1 g hg
    have gG : (G.val.map (fD p)).map (σDp g) = G.val.map (fD p) := by
      conv_rhs => rw [← g1 g hg]
      ext; exact galois_algClosureToBdRPlus _ _
    rw [eP, Matrix.map_mul, Matrix.map_mul, gG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      diagonal_map (map_zero _)] at e
    replace e := (G.isUnit.map (fD p).mapMatrix).mul_right_cancel e
    ext i j
    have := congrFun (congrFun e i) j
    simp only [mul_diagonal, map_pow, PadicHodge.Z.galois_tBdRPlus_eq_cyclotomic_mul, mul_pow, ← mul_assoc] at this
    have := congrArg (thD p) (mul_right_cancel₀ (pow_ne_zero _ PadicHodge.Z.tBdRPlus_ne_zero) this)
    rw [mul_diagonal]
    simp only [Matrix.mul_apply, map_mul, map_sum, map_pow, thetaBdR_algClosureToBdRPlus, Matrix.map_apply, thetaBdR_galois,
      show ∀ a, (ιp.comp (aB (p := p) ℤ_[p])) a = _ from ι_aB] at this
    exact this
  · have e : (of fun i j => p ^ k * Z i j).map (complexIntegersInclusion (p := p)) = M⁻¹.val.map (thD p) *
        (diagonal (fun l => complexIntegersInclusion ((p : PadicComplexIntegers₃ p) ^ ((f (h + 1) + c₀) + c) * θ p r₀) * ((h : ℂ_[p]) - lam l)) *
          M.val.map (thD p)) := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [diagonal_mul, Matrix.map_apply, of_apply, map_mul, map_pow, map_natCast]
      rw [show complexIntegersInclusion (Z i j) = _ from hZ i j, show complexIntegersInclusion (θ p r₀) = _ from e1.symm]
      simp only [Matrix.mul_apply, map_sum, map_mul, of_apply, y2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    change _ * M⁻¹.val.map (thD p) = M⁻¹.val.map (thD p) * _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

end NonPolarizableAndCovers.SenOperatorLimit
end
end
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Matrix BreuilKisin BreuilKisin.LimitsOfData Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.SenUniformPeriodBound
variable {p : ℕ} [Fact p.Prime]

theorem bd_of_smB {x : B0 p} (hx : IsPowMultipleOfAmax p ℤ_[p] 0 x) (κ : ℕ) : Bd κ κ (ιp x) := by
  obtain ⟨z, hz⟩ := hx
  rw [hz, pow_zero, one_mul]
  exact ι_bd κ z

theorem pow_bd {κ c : ℕ} {y : BdRPlus p} (hy : Bd κ c y) (k : ℕ) : Bd κ (k * c) (y ^ k) := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul hy).mono (by rw [Nat.succ_mul])

theorem exists_period_matrices_of_admS (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h : ℕ) : ∃ c : ℕ, ∀ (N : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]),
    IsCrystallineWithBasis K.fixingSubgroup ρ h → ∃ P Q : Matrix (Fin N) (Fin N) (BdRPlus p),
      (∀ g ∈ K.fixingSubgroup, (ρ g).val.map (ιp.comp (aB (p := p) ℤ_[p])) * P.map (σDp g) = P) ∧
      P * Q = ((p : BdRPlus p) ^ c * Z.tD p ^ h) • (1 : Matrix (Fin N) (Fin N) (BdRPlus p)) ∧
      ∀ i j κ, Bd κ κ (P i j) ∧ Bd κ κ (Q i j) := by
  obtain ⟨c, hc⟩ := BreuilKisin.ub' p K h inferInstance
  refine ⟨c, fun N ρ hρ => ?_⟩
  obtain ⟨P₀, Q₀, h1, h2, h3⟩ := hc N ρ hρ
  refine ⟨P₀.map (ιp (p := p)), Q₀.map (ιp (p := p)), fun g hg => ?_, ?_,
    fun i j κ => ⟨bd_of_smB (h3 i j).1 κ, bd_of_smB (h3 i j).2 κ⟩⟩
  · have := congrArg (·.map (ιp (p := p))) (h1 g hg)
    simp only [Matrix.map_mul] at this
    have e : (P₀.map (ιp (p := p))).map (σDp g) = (P₀.map (gB ℤ_[p] g)).map (ιp (p := p)) := by
      ext; exact (ιp_σ _ _).symm
    rw [e, RingHom.coe_comp, ← Matrix.map_map]
    exact this
  · rw [← Matrix.map_mul, h2, LimitsOfData.map_smul', Matrix.map_one _ (map_zero _) (map_one _)]
    simp [Z.tD]

theorem exists_period_matrices_of_semistable (hU : SemistableCompatibility.T.SemistableUniformBound p) (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h : ℕ) : ∃ (c : ℕ) (f : ℕ → ℕ),
    ∀ (N : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]), SemistableCompatibility.IsSemistableBoundedWeights K.fixingSubgroup ρ h → ∃ P Q : Matrix (Fin N) (Fin N) (BdRPlus p),
      (∀ g ∈ K.fixingSubgroup, (ρ g).val.map (ιp.comp (aB (p := p) ℤ_[p])) * P.map (σDp g) = P) ∧
      P * Q = ((p : BdRPlus p) ^ c * Z.tD p ^ h) • (1 : Matrix (Fin N) (Fin N) (BdRPlus p)) ∧
      ∀ i j κ, Bd κ (f κ) (P i j) ∧ Bd κ (f κ) (Q i j) := by
  obtain ⟨c, hc⟩ := hU K h inferInstance
  obtain ⟨l, -, hl⟩ := PadicHodge.Z.ex_ell (p := p)
  choose cl hcl using fun κ => D_bdd l κ
  have bl : ∀ κ, Bd κ (cl κ) l := fun κ => hcl κ
  let ev : SemistableCompatibility.SemistablePeriodRing₂ p ℤ_[p] →+* BdRPlus p := eval₂RingHom (ιp (p := p)) l
  have ev_g : ∀ g x, ev (SemistableCompatibility.galoisActionPolynomial ℤ_[p] g x) = σDp g (ev x) := fun g x => by
    have : ev.comp (SemistableCompatibility.galoisActionPolynomial ℤ_[p] g) = (σDp g).comp ev := Polynomial.ringHom_ext (fun b => by
        simp only [RingHom.comp_apply, SemistableCompatibility.gSp_C, ev, coe_eval₂RingHom, eval₂_C]
        exact ιp_σ g b)
      (by simp only [RingHom.comp_apply, SemistableCompatibility.gSp_X, ev, coe_eval₂RingHom, eval₂_X, eval₂_add, eval₂_C, hl g]; rfl)
    exact RingHom.congr_fun this x
  have ev_bd : ∀ x : SemistableCompatibility.SemistablePeriodRing₂ p ℤ_[p], x.natDegree ≤ h → (∀ k, IsPowMultipleOfAmax p _ 0 (x.coeff k)) →
      ∀ κ, Bd κ (κ + h * cl κ) (ev x) := fun x hd hx κ => by
    simp only [ev, coe_eval₂RingHom]
    rw [eval₂_eq_sum_range]
    refine Bd.sum fun k hk => ((bd_of_smB (hx k) κ).mul (pow_bd (bl κ) k)).mono ?_
    have : k ≤ h := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans hd
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  refine ⟨c, fun κ => κ + h * cl κ, fun N ρ hρ => ?_⟩
  obtain ⟨P₀, Q₀, h1, h2, h3⟩ := hc N ρ hρ
  refine ⟨P₀.map ev, Q₀.map ev, fun g hg => ?_, ?_, fun i j κ => ⟨ev_bd _ (h3 i j).1 (fun k => ((h3 i j).2.2 k).1) κ,
    ev_bd _ (h3 i j).2.1 (fun k => ((h3 i j).2.2 k).2) κ⟩⟩
  · have e1 : (ρ g).val.map (ιp.comp (aB (p := p) ℤ_[p])) = ((ρ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])).map ev := by
      ext; simp [ev]
    have e2 : (P₀.map ev).map (σDp g) = (P₀.map (SemistableCompatibility.galoisActionPolynomial ℤ_[p] g)).map ev := by
      ext; exact (ev_g g _).symm
    rw [e1, e2, ← Matrix.map_mul, h1 g hg]
  · rw [← Matrix.map_mul, h2, LimitsOfData.map_smul', Matrix.map_one _ (map_zero _) (map_one _)]
    simp [ev, Z.tD, eval₂_pow, eval₂_natCast, SemistableCompatibility.tSp, eval₂_C]
end NonPolarizableAndCovers.SenUniformPeriodBound
end
end
section
open scoped Matrix
open PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.SenDirectSumRankEquality
variable {p : ℕ} [Fact p.Prime]

theorem col_cancel {N M : ℕ} {X : Matrix (Fin N) (Fin N) ℤ_[p]} (hX : ∀ a, X *ᵥ a = 0 → a = 0)
    {A B : Matrix (Fin N) (Fin M) ℤ_[p]} (h : X * A = X * B) : A = B := by
  ext i j
  have := hX (fun k => A k j - B k j) (funext fun l => by
    have e := congrFun (congrFun h l) j
    simp only [Matrix.mul_apply] at e
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, e, sub_self, Pi.zero_apply])
  exact sub_eq_zero.1 (congrFun this i)

theorem fin_index {N : ℕ} (Φ : Matrix (Fin N) (Fin N) ℤ_[p]) (hΦ : ∀ a, Φ *ᵥ a = 0 → a = 0) :
    ∃ k : ℕ, ∀ x, ∃ a, (p : ℤ_[p]) ^ k • x = Φ *ᵥ a := by
  have hd : Φ.det ≠ 0 := fun e => by
    obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
    exact hv (hΦ v h0)
  refine ⟨Φ.det.valuation, fun x => ⟨(↑(PadicInt.unitCoeff hd)⁻¹ : ℤ_[p]) • (Φ.adjugate *ᵥ x), ?_⟩⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul]
  congr 1
  have e := PadicInt.unitCoeff_spec hd
  calc (p : ℤ_[p]) ^ Φ.det.valuation
      = (↑(PadicInt.unitCoeff hd)⁻¹ : ℤ_[p]) * ((PadicInt.unitCoeff hd : ℤ_[p]) * (p : ℤ_[p]) ^ Φ.det.valuation) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [← e]

theorem rank_eq {J : Type} [Fintype J] {n : J → ℕ} {s : ℕ} (I : ∀ j, Matrix (Fin s) (Fin (n j)) ℤ_[p])
    (R : ∀ j, Matrix (Fin (n j)) (Fin s) ℤ_[p]) (h1 : ∀ j, R j * I j = 1) (h2 : ∀ i j, i ≠ j → R i * I j = 0)
    (h3 : ∑ j, I j * R j = 1) : s = ∑ j, n j := by
  classical
  let F : (Fin s → ℤ_[p]) →ₗ[ℤ_[p]] (∀ j, Fin (n j) → ℤ_[p]) := LinearMap.pi fun j => (R j).mulVecLin
  let G : (∀ j, Fin (n j) → ℤ_[p]) →ₗ[ℤ_[p]] (Fin s → ℤ_[p]) := ∑ j, (I j).mulVecLin ∘ₗ LinearMap.proj j
  have hF : ∀ x j, F x j = R j *ᵥ x := fun _ _ => rfl
  have hG : ∀ y, G y = ∑ j, I j *ᵥ y j := fun y => by simp [G]
  let e : (Fin s → ℤ_[p]) ≃ₗ[ℤ_[p]] (∀ j, Fin (n j) → ℤ_[p]) := LinearEquiv.ofLinearMap F G
    (LinearMap.ext fun y => funext fun i => by
      rw [LinearMap.comp_apply, hF, hG, Matrix.mulVec_sum, Finset.sum_eq_single i]
      · rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; rfl
      · intro j _ hj; rw [Matrix.mulVec_mulVec, h2 i j (Ne.symm hj), Matrix.zero_mulVec]
      · simp)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, hG]
      simp only [hF, Matrix.mulVec_mulVec]
      rw [← Matrix.sum_mulVec, h3, Matrix.one_mulVec]; rfl)
  have := e.finrank_eq
  simpa [Module.finrank_pi_fintype, Module.finrank_fin_fun] using this

theorem sub_gen (H : Subgroup (Γ p)) (C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop)
    (hconj : ∀ (N : ℕ) (τ σ : Γ p → GL (Fin N) ℤ_[p]) (A B : Matrix (Fin N) (Fin N) ℤ_[p]), C N σ → A * B = 1 →
      B * A = 1 → (∀ g ∈ H, A * (τ g).val = (σ g).val * A) → C N τ)
    (hsum : ∀ (J : Type) [Fintype J] (n : J → ℕ) (σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p]), (∀ j, C _ (σ j)) →
      ∃ (s : ℕ) (τ : Γ p → GL (Fin s) ℤ_[p]) (I : ∀ j, Matrix (Fin s) (Fin (n j)) ℤ_[p])
        (R : ∀ j, Matrix (Fin (n j)) (Fin s) ℤ_[p]), C s τ ∧ (∀ j g, (τ g).val * I j = I j * (σ j g).val) ∧
        (∀ j, R j * I j = 1) ∧ (∀ i j, i ≠ j → R i * I j = 0) ∧ ∑ j, I j * R j = 1)
    (hsub : ∀ (n k : ℕ) (σ : Γ p → GL (Fin n) ℤ_[p]) (L : Submodule ℤ_[p] (Fin n → ℤ_[p])), C n σ →
      (∀ x : Fin n → ℤ_[p], (p : ℤ_[p]) ^ k • x ∈ L) →
      (∀ g ∈ H, ∀ x ∈ L, (σ g).val *ᵥ x ∈ L ∧ (σ g)⁻¹.val *ᵥ x ∈ L) →
      ∃ (X Y : Matrix (Fin n) (Fin n) ℤ_[p]) (σ' : Γ p → GL (Fin n) ℤ_[p]), C n σ' ∧
        (∀ g ∈ H, (σ g).val * X = X * (σ' g).val) ∧ Y * X = (p : ℤ_[p]) ^ k • (1 : Matrix _ _ _) ∧
        ∀ x, x ∈ L ↔ ∃ a, x = X *ᵥ a)
    (J : Type) [Fintype J] (n : J → ℕ) (σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p]) (N : ℕ)
    (τ : Γ p → GL (Fin N) ℤ_[p]) (R : ∀ j, Matrix (Fin (n j)) (Fin N) ℤ_[p]) (hσ : ∀ j, C _ (σ j))
    (hN : N = ∑ j, n j) (hR : ∀ j, ∀ g ∈ H, R j * (τ g).val = (σ j g).val * R j)
    (hx : ∀ x : Fin N → ℤ_[p], (∀ j, R j *ᵥ x = 0) → x = 0) : C N τ := by
  classical
  obtain ⟨s, τ', I, R', hτ', hI, h1, h2, h3⟩ := hsum J n σ hσ
  have hs := rank_eq I R' h1 h2 h3
  obtain rfl : s = N := hs.trans hN.symm
  set Φ : Matrix (Fin s) (Fin s) ℤ_[p] := ∑ j, I j * R j with hΦ
  have hRΦ : ∀ j, R' j * Φ = R j := fun j => by
    rw [hΦ, Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    · intro i _ hi; rw [← Matrix.mul_assoc, h2 j i (Ne.symm hi), Matrix.zero_mul]
    · simp
  have inj : ∀ a, Φ *ᵥ a = 0 → a = 0 := fun a ha => hx a fun j => by
    rw [← hRΦ j, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]
  have eqv : ∀ g ∈ H, (τ' g).val * Φ = Φ * (τ g).val := fun g hg => by
    rw [hΦ, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc, hI, Matrix.mul_assoc, ← hR j g hg, Matrix.mul_assoc]
  have eqv' : ∀ g ∈ H, (τ' g)⁻¹.val * Φ = Φ * (τ g)⁻¹.val := fun g hg => by
    calc (τ' g)⁻¹.val * Φ = (τ' g)⁻¹.val * Φ * ((τ g).val * (τ g)⁻¹.val) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = (τ' g)⁻¹.val * ((τ' g).val * Φ) * (τ g)⁻¹.val := by
          rw [eqv g hg]; simp only [Matrix.mul_assoc]
      _ = Φ * (τ g)⁻¹.val := by rw [← Matrix.mul_assoc (τ' g)⁻¹.val, Units.inv_mul, Matrix.one_mul]
  obtain ⟨k, hk⟩ := fin_index Φ inj
  let L := LinearMap.range Φ.mulVecLin
  have memL : ∀ x, x ∈ L ↔ ∃ a, Φ *ᵥ a = x := fun x => by simp [L]
  obtain ⟨X, Y, σ', hσ', hX, hYX, hL⟩ := hsub _ k τ' L hτ'
    (fun x => (memL _).2 (let ⟨a, ha⟩ := hk x; ⟨a, ha.symm⟩)) (fun g hg x hx => by
      obtain ⟨a, rfl⟩ := (memL x).1 hx
      refine ⟨(memL _).2 ⟨(τ g).val *ᵥ a, ?_⟩, (memL _).2 ⟨(τ g)⁻¹.val *ᵥ a, ?_⟩⟩
      · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, eqv g hg]
      · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, eqv' g hg])
  have injX : ∀ a, X *ᵥ a = 0 → a = 0 := fun a ha => by
    have := congrArg (Y *ᵥ ·) ha
    simp only [Matrix.mulVec_mulVec, hYX, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have col : ∀ (M : Matrix (Fin s) (Fin s) ℤ_[p]) b, M *ᵥ Pi.single b 1 = fun i => M i b :=
    fun M b => funext fun i => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  choose a ha using fun b => (hL (Φ *ᵥ Pi.single b 1)).1 ((memL _).2 ⟨_, rfl⟩)
  choose c hc using fun b => (memL (X *ᵥ Pi.single b 1)).1 ((hL _).2 ⟨_, rfl⟩)
  set A : Matrix (Fin s) (Fin s) ℤ_[p] := Matrix.of fun i b => a b i
  set B : Matrix (Fin s) (Fin s) ℤ_[p] := Matrix.of fun i b => c b i
  have hXA : X * A = Φ := by
    ext i b
    have := congrFun (ha b) i
    rw [col] at this
    simp only at this
    rw [this]; simp [A, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hΦB : Φ * B = X := by
    ext i b
    have := congrFun (hc b) i
    rw [col] at this
    simp only at this
    rw [← this]; simp [B, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hBA : B * A = 1 := col_cancel inj (by rw [← Matrix.mul_assoc, hΦB, hXA, Matrix.mul_one])
  have hAB : A * B = 1 := mul_eq_one_comm.1 hBA
  refine hconj _ τ σ' A B hσ' hAB hBA fun g hg => col_cancel injX ?_
  rw [← Matrix.mul_assoc, hXA, ← eqv g hg, ← hXA, ← Matrix.mul_assoc, hX g hg, Matrix.mul_assoc]
end NonPolarizableAndCovers.SenDirectSumRankEquality
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SenRestrictionOfScalarsMatrix
variable {p : ℕ} [Fact p.Prime]

theorem conj_comm {N : ℕ} {τ σ A B : Matrix (Fin N) (Fin N) ℤ_[p]} (hAB : A * B = 1) (hBA : B * A = 1)
    (he : A * τ = σ * A) : τ * B = B * σ :=
  calc τ * B = B * A * τ * B := by rw [hBA, Matrix.one_mul]
    _ = B * σ * (A * B) := by rw [Matrix.mul_assoc B A, he]; simp only [Matrix.mul_assoc]
    _ = B * σ := by rw [hAB, Matrix.mul_one]

theorem conj_adm {N h : ℕ} {H : Subgroup (Γ p)} (τ σ : Γ p → GL (Fin N) ℤ_[p]) (A B : Matrix (Fin N) (Fin N) ℤ_[p])
    (hσ : IsCrystallineWithBasis H σ h) (hAB : A * B = 1) (hBA : B * A = 1) (he : ∀ g ∈ H, A * (τ g).val = (σ g).val * A) :
    IsCrystallineWithBasis H τ h := by
  obtain ⟨P, Q, hP, hPQ⟩ := hσ
  refine ⟨B.map (aB ℤ_[p]) * P, Q * A.map (aB ℤ_[p]), fun g hg => ?_, ?_⟩
  · have e2 : (B.map (aB ℤ_[p])).map (gB ℤ_[p] g) = B.map (aB ℤ_[p]) := by
      ext i j; simp only [Matrix.map_apply, g_aB]
    rw [Matrix.map_mul, e2, ← Matrix.mul_assoc, ← Matrix.map_mul, conj_comm hAB hBA (he g hg), Matrix.map_mul,
      Matrix.mul_assoc, hP g hg]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPQ, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _)]

theorem isSemistableBoundedWeights_of_conj {N h : ℕ} {H : Subgroup (Γ p)} (τ σ : Γ p → GL (Fin N) ℤ_[p]) (A B : Matrix (Fin N) (Fin N) ℤ_[p])
    (hσ : SemistableCompatibility.IsSemistableBoundedWeights H σ h) (hAB : A * B = 1) (hBA : B * A = 1) (he : ∀ g ∈ H, A * (τ g).val = (σ g).val * A) :
    SemistableCompatibility.IsSemistableBoundedWeights H τ h := by
  obtain ⟨P, Q, hP, hPQ⟩ := hσ
  refine ⟨B.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) * P, Q * A.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]), fun g hg => ?_, ?_⟩
  · have e2 : (B.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])).map (SemistableCompatibility.galoisActionPolynomial ℤ_[p] g) = B.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) := by
      ext i j; simp only [Matrix.map_apply, SemistableCompatibility.PeriodPolynomialScalars.galoisActionPolynomial_coeffToPolynomialPeriods]
    rw [Matrix.map_mul, e2, ← Matrix.mul_assoc, ← Matrix.map_mul, conj_comm hAB hBA (he g hg), Matrix.map_mul,
      Matrix.mul_assoc, hP g hg]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPQ, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _)]

theorem admS_of_jointly_injective_intertwiners (H : Subgroup (Γ p)) (h : ℕ) (J : Type) [Fintype J] (n : J → ℕ) (σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p])
    (N : ℕ) (τ : Γ p → GL (Fin N) ℤ_[p]) (R : ∀ j, Matrix (Fin (n j)) (Fin N) ℤ_[p]) (hσ : ∀ j, IsCrystallineWithBasis H (σ j) h)
    (hN : N = ∑ j, n j) (hR : ∀ j, ∀ g ∈ H, R j * (τ g).val = (σ j g).val * R j)
    (hx : ∀ x : Fin N → ℤ_[p], (∀ j, R j *ᵥ x = 0) → x = 0) : IsCrystallineWithBasis H τ h :=
  SenDirectSumRankEquality.sub_gen H (fun N ρ => IsCrystallineWithBasis H ρ h) (fun N τ σ A B hσ hAB hBA he => conj_adm τ σ A B hσ hAB hBA he)
    (fun J _ n σ hσ => by
      obtain ⟨s, τ, I, R, hτ, hI, -, h1, h2, h3⟩ := FramedDeformation.CrystallineBox.admissibleLatticeSum_holds p J n h H σ hσ
      exact ⟨s, τ, I, R, hτ, hI, h1, h2, h3⟩)
    (fun n k σ L hσ hk hst => by
      obtain ⟨X, Y, σ', hσ', hX, -, hYX, hL⟩ := FramedDeformation.CrystallineBox.subLat_holds p n h k H σ L hσ hk hst
      exact ⟨X, Y, σ', hσ', hX, hYX, hL⟩) J n σ N τ R hσ hN hR hx

theorem sub_st (hL : SemistableCompatibility.CrystallineLimits.SubLat p) (hS : SemistableCompatibility.CrystallineLimits.AdmissibleLatticeFiniteSum p) (H : Subgroup (Γ p)) (h : ℕ) (J : Type) [Fintype J]
    (n : J → ℕ) (σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p]) (N : ℕ) (τ : Γ p → GL (Fin N) ℤ_[p])
    (R : ∀ j, Matrix (Fin (n j)) (Fin N) ℤ_[p]) (hσ : ∀ j, SemistableCompatibility.IsSemistableBoundedWeights H (σ j) h)
    (hN : N = ∑ j, n j) (hR : ∀ j, ∀ g ∈ H, R j * (τ g).val = (σ j g).val * R j)
    (hx : ∀ x : Fin N → ℤ_[p], (∀ j, R j *ᵥ x = 0) → x = 0) : SemistableCompatibility.IsSemistableBoundedWeights H τ h :=
  SenDirectSumRankEquality.sub_gen H (fun N ρ => SemistableCompatibility.IsSemistableBoundedWeights H ρ h) (fun N τ σ A B hσ hAB hBA he => isSemistableBoundedWeights_of_conj τ σ A B hσ hAB hBA he)
    (fun J _ n σ hσ => by
      obtain ⟨s, τ, I, R, hτ, hI, -, h1, h2, h3⟩ := hS J n h H σ hσ
      exact ⟨s, τ, I, R, hτ, hI, h1, h2, h3⟩)
    (fun n k σ L hσ hk hst => by
      obtain ⟨X, Y, σ', hσ', hX, -, hYX, hL⟩ := hL n h k H σ L hσ hk hst
      exact ⟨X, Y, σ', hσ', hX, hYX, hL⟩) J n σ N τ R hσ hN hR hx

theorem rM_apply_eq_repr {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (a : Matrix (Fin n) (Fin n) A) (i j : Fin n) (k l : Fin d) :
    rM e a (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = e.repr (a i j * e l) k := by
  rw [rM, LinearMap.toMatrix_apply, bb_finProdFinEquiv_eq_single, bb, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.repr_reindex_apply, Pi.basis_repr]
  first
    | exact congrArg (fun z => e.repr z k) (dotProduct_single (fun m => a i m) (e l) j)
    | simp [Matrix.mulVec_single, mul_comm]

theorem fd_of_basis {E : PadicCoeffField p} {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) : FiniteDimensional ℚ_[p] E := by
  let f : (Fin d → ℚ_[p]) →ₗ[ℚ_[p]] E := Fintype.linearCombination ℚ_[p] (fun b => (⟨(e b : Qp p), (e b).2.1⟩ : E))
  refine Module.Finite.of_surjective f fun x => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖(p : Qp p) ^ k * (x : Qp p)‖ ≤ 1 := by
    by_cases hx : (x : Qp p) = 0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hx)) (FramedDeformation.CrystallineBox.NormDivisibilityMatrices.norm_p_lt (p := p))
    refine ⟨k, ?_⟩
    rw [norm_mul, norm_pow]
    calc ‖(p : Qp p)‖ ^ k * ‖(x : Qp p)‖ ≤ ‖(x : Qp p)‖⁻¹ * ‖(x : Qp p)‖ :=
          mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)
  let y : OE E := ⟨(p : Qp p) ^ k * x, mul_mem (pow_mem (IntermediateField.natCast_mem E p) k) x.2, hk⟩
  refine ⟨fun b => ((p : ℚ_[p]) ^ k)⁻¹ * algebraMap ℤ_[p] ℚ_[p] (e.repr y b), ?_⟩
  have h1 := congrArg (fun z : OE E => (z : Qp p)) (e.sum_repr y)
  simp only [FramedDeformation.CrystallineBox.NormDivisibilityMatrices.coe_sum_smul] at h1
  apply Subtype.ext
  simp only [f, Fintype.linearCombination_apply, IntermediateField.coe_sum, IntermediateField.coe_smul]
  have hy : (y : Qp p) = (p : Qp p) ^ k * x := rfl
  have hp : (p : Qp p) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have e3 : ∀ c : ℤ_[p], algebraMap ℚ_[p] (Qp p) (algebraMap ℤ_[p] ℚ_[p] c) = algebraMap ℤ_[p] (Qp p) c :=
    fun c => (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p) c).symm
  simp only [Algebra.smul_def, map_mul, map_inv₀, map_pow, map_natCast, e3, mul_assoc, ← Finset.mul_sum, h1, hy]
  rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
end NonPolarizableAndCovers.SenRestrictionOfScalarsMatrix
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SenAdmissibleClassMembership
variable {p : ℕ} [Fact p.Prime]

theorem hodgeTateSpace_congr₃ {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (e : ∀ g ∈ H, ρ' g = ρ g) (γ : Γ p) (i : ℤ) :
    HodgeTateSpace H ρ' γ i = HodgeTateSpace H ρ γ i :=
  Submodule.ext fun x => by
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr_left' (forall₂_congr fun g hg => by rw [e g hg])

theorem adm_congr {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B] {σ : Γ p → B →ₐ[R] B}
    {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (e : ∀ g ∈ H, ρ' g = ρ g) (h : Adm σ H ρ) : Adm σ H ρ' := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W, fun g hg => by simp only [act, e g hg]; exact hW g hg⟩

theorem rep_congr' {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (e : ∀ g ∈ H, ρ' g = ρ g) (h : IsRepL H ρ) :
    IsRepL H ρ' := PerfectRingCohomology.PhiModuleAlgebra.rep_congr h fun g hg => by rw [e g hg]

theorem senWeights_congr {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} {S : Set ℤ} (e : ∀ g ∈ H, ρ' g = ρ g)
    (s : SemistableCompatibility.SWt H ρ S) : SemistableCompatibility.SWt H ρ' S :=
  ⟨⟨rep_congr' e s.1.1, adm_congr e s.1.2⟩, fun γ i hi => s.2 γ i (by rwa [hodgeTateSpace_congr₃ e] at hi)⟩

theorem weightCondition_congr {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} {S : Set ℤ} (e : ∀ g ∈ H, ρ' g = ρ g)
    (s : PerfectRingCohomology.IsCrystallineWithWeights H ρ S) : PerfectRingCohomology.IsCrystallineWithWeights H ρ' S :=
  ⟨⟨rep_congr' e s.1.1, adm_congr e s.1.2⟩, fun γ i hi => s.2 γ i (by rwa [hodgeTateSpace_congr₃ e] at hi)⟩

theorem tau_eq {E : PadicCoeffField p} {N d : ℕ} {H : Subgroup (Γ p)} (e : Module.Basis (Fin d) ℤ_[p] (OE E))
    (ρ' : Γ p → GL (Fin N) (OE E)) (τ σ₀ : Γ p → GL (Fin (N * d)) ℤ_[p]) (h0 : ∀ g, (σ₀ g).val = rM e (ρ' g).val)
    (hτ : ∀ g ∈ H, ∀ i a j b, (τ g).val (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      e.repr ((ρ' g).val i j * e b) a) : ∀ g ∈ H, (τ g).val = (σ₀ g).val := fun g hg => by
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [hτ g hg, h0, SenRestrictionOfScalarsMatrix.rM_apply_eq_repr]

theorem inC_admS_of_cw {H : Subgroup (Γ p)} {h N : ℕ} {ρ : LRep p N} (hi : IsIntegralRepOn H ρ) (hc : PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc 0 h)) :
    NonPolarizableAndCovers.InC p H (fun N ρ => IsCrystallineWithBasis H ρ h) ρ := by
  refine ⟨hc.1.1, hi, fun E d e ρ' τ he hτ => ?_⟩
  have fdE := SenRestrictionOfScalarsMatrix.fd_of_basis e
  have ff : FF p (OE E) := ⟨Module.Finite.of_basis e, Module.Free.of_basis e⟩
  obtain ⟨σ₀, h0, hadm, -⟩ := res e (BreuilKisin.ops p) ((BreuilKisin.fn p) _ ff).1 ρ' H h
  have hr' : IsRepL H (toL ρ') := rep_congr' he hc.1.1
  have cw' : PerfectRingCohomology.IsCrystallineWithWeights H (toL ρ') (Set.Icc 0 h) := weightCondition_congr he hc
  obtain ⟨P, Q, hP, hPQ⟩ := hadm (((BreuilKisin.int' p) E N h H ρ' fdE hr').2 ⟨cw'.1, fun γ i hi => cw'.2 γ i hi⟩)
  have et := tau_eq e ρ' τ σ₀ h0 hτ
  exact ⟨P, Q, fun g hg => by rw [et g hg]; exact hP g hg, hPQ⟩

theorem inC_isSemistableBoundedWeights_of_swt (hO : SemistableCompatibility.T.PeriodFormalOperations p) (hI : SemistableCompatibility.T.SemistableIntegralPeriods p) {H : Subgroup (Γ p)} {h N : ℕ} {ρ : LRep p N} (hi : IsIntegralRepOn H ρ)
    (hs : SemistableCompatibility.SWt H ρ (Set.Icc 0 h)) : NonPolarizableAndCovers.InC p H (fun N ρ => SemistableCompatibility.IsSemistableBoundedWeights H ρ h) ρ := by
  refine ⟨hs.1.1, hi, fun E d e ρ' τ he hτ => ?_⟩
  have fdE := SenRestrictionOfScalarsMatrix.fd_of_basis e
  have ff : FF p (OE E) := ⟨Module.Finite.of_basis e, Module.Free.of_basis e⟩
  obtain ⟨σ₀, r, h0, hr, -⟩ := SemistableCompatibility.PeriodPolynomialScalars.exists_restriction_of_scalars_polynomialPeriods hO ((BreuilKisin.fn p) _ ff).1 e ρ' H h
  have hr' : IsRepL H (toL ρ') := rep_congr' he hs.1.1
  obtain ⟨P, Q, hP, hPQ⟩ := (hI E N h H ρ' fdE hr').1.2 (senWeights_congr he hs)
  obtain ⟨hP0, hPQ0, -⟩ := hr P Q hP hPQ
  have et := tau_eq e ρ' τ σ₀ h0 hτ
  exact ⟨r P, r Q, fun g hg => by rw [et g hg]; exact hP0 g hg, hPQ0⟩
end NonPolarizableAndCovers.SenAdmissibleClassMembership
end
end
section
open PadicHodge BreuilKisin
namespace NonPolarizableAndCovers

theorem senCrystallineLattices_holds : ∀ (p : ℕ) [Fact p.Prime], SenCrystallineLattices p := by
  intro p _ H h ho
  obtain ⟨K, fd, rfl⟩ := (PadicHodge.trans p).fixed H ho
  have := fd
  refine ⟨⟨?_, fun J _ n σ N τ R hσ _ hN hR hx =>
    SenRestrictionOfScalarsMatrix.admS_of_jointly_injective_intertwiners _ h J n σ N τ R (fun j => (hσ j).2) hN hR hx⟩, fun N ρ hi hc => SenAdmissibleClassMembership.inC_admS_of_cw hi hc⟩
  obtain ⟨c, hU⟩ := SenUniformPeriodBound.exists_period_matrices_of_admS K h
  obtain ⟨η, hη, hs⟩ := SenOperatorLimit.sen_gen K h c (fun κ => κ) _ hU
  exact ⟨η, h, hη, hs⟩

theorem senSt_holds : SenSemistableImplication := by
  intro p _ hI hO hT hU hL hS H h ho
  obtain ⟨K, fd, rfl⟩ := (PadicHodge.trans p).fixed H ho
  have := fd
  refine ⟨⟨?_, fun J _ n σ N τ R hσ _ hN hR hx =>
    SenRestrictionOfScalarsMatrix.sub_st hL hS _ h J n σ N τ R (fun j => (hσ j).2) hN hR hx⟩, fun N ρ hi hs => SenAdmissibleClassMembership.inC_isSemistableBoundedWeights_of_swt hO hT hi hs⟩
  obtain ⟨c, f, hU'⟩ := SenUniformPeriodBound.exists_period_matrices_of_semistable hU K h
  obtain ⟨η, hη, hs⟩ := SenOperatorLimit.sen_gen K h c f _ hU'
  exact ⟨η, h, hη, hs⟩
end NonPolarizableAndCovers
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge NonPolarizableAndCovers.GenericFibreOfIntegralRep NonPolarizableAndCovers.LimitCoefficientSum
namespace NonPolarizableAndCovers
theorem lawN' : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p := fun p _ => SemistableCompatibility.A.lawN p
theorem limA_crystalline : J.AlgebraLimitTheorem True := J.crystalline_limit_of_algBox FramedDeformation.CrystallineBox.algBox FramedDeformation.CrystallineBox.tQs_holds fun p _ => ⟨lawN' p, distinctWeightsLimit_holds p, senCrystallineLattices_holds p⟩
theorem limB_crystalline : J.BoxLimitTheorem True := by
  intro p _ d lo hi k _ P ρ u hl hP hp hr _ hu hh
  have h : AutomorphyLifting.X.IsCrystallineWeightsIn d lo hi k P ρ := FramedDeformation.CrystallineBox.algBox p d lo hi k P ρ u hl ⟨inferInstance, hP, hp⟩ (isRep_loc hr) hu fun m => by
    obtain ⟨J, _, n, σ, hσ, hc⟩ := hh m
    refine ⟨J, inferInstance, n, σ, loc k P, subset_rfl, subset_closure, fun j => ?_, fun c hc1 hc0 a b => ?_⟩
    · obtain ⟨-, hcb, -, Mb, hdb, hbb⟩ := hσ j
      exact ⟨hcb trivial, Mb, hdb, hbb⟩
    · rw [← sum_cq_smul_eq]
      exact hc (cq c) (mem_gal_and_norm_le_one_of_mem_support_cq c hc1) (fun j => by rw [sum_cq_smul_eq]; exact hc0 j) a b
  exact ⟨fun _ => h.1, J.RegularWeightSphericalPlace.semistable_of_crystalline₂ (lawN' p) h.1, h.2⟩
section
variable (hI : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableIntegralPeriods p)
include hI
theorem lawsB (p : ℕ) [Fact p.Prime] : SemistableCompatibility.SemistablePeriodLaws p ∧ SemistableCompatibility.T.NilpotentExpLaws p ∧ SemistableCompatibility.T.LogCocycleLaws p :=
  ⟨⟨SemistableCompatibility.A.ivP p, SemistableCompatibility.A.sqP p, SemistableCompatibility.A.opsP p, hI p, SemistableCompatibility.A.lawN p, SemistableCompatibility.A.weilDeligneLaws_holds p⟩, SemistableCompatibility.A.exponentialLaws_holds p, SemistableCompatibility.A.logCocycleLaws_holds p⟩
theorem senSt_of (p : ℕ) [Fact p.Prime] : SenSt p := senSt_holds p (SemistableCompatibility.A.ivP p) (SemistableCompatibility.A.opsP p) (hI p)
  (SemistableCompatibility.semistableUniformBound_of_periodLaws (lawsB hI p).1 (SemistableCompatibility.A.exponentialLaws_holds p) (SemistableCompatibility.A.logCocycleLaws_holds p)) (SemistableCompatibility.CrystallineLimits.subLat_holds p) (SemistableCompatibility.CrystallineLimits.sumZ_holds p)
theorem algBoxS : SemistableCompatibility.CrystallineLimits.AlgBox := SemistableCompatibility.algBox_B (lawsB hI)
theorem limA_semistable : J.AlgebraLimitTheorem False :=
  J.algebraLimitTheorem_of_algBox FramedDeformation.CrystallineBox.algBox (algBoxS hI) FramedDeformation.CrystallineBox.tQs_holds (fun p _ => ⟨distinctWeightsLimit_holds p, senSt_of hI p⟩) _
theorem limB_semistable : J.BoxLimitTheorem False := J.boxLimitOfAlgebraBox_holds FramedDeformation.CrystallineBox.algBox (algBoxS hI) _
end
end NonPolarizableAndCovers
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace NonPolarizableAndCovers.J.StableLocalCondition

def LocCond : Type := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℤ → ℤ → Fld → Ideal Zb → Rep n (Ol p) → Prop

structure IsStableLocalCondition (R : LocCond) : Prop where
  locE : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (lo hi : ℤ) (k k' : Fld) (P : Ideal Zb) (r : Rep n (Ol p)),
    FiniteDimensional ℚ k' → loc k P = loc k' P → R p n lo hi k P r → R p n lo hi k' P r
  mono : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (lo hi lo' hi' : ℤ) (k : Fld) (P : Ideal Zb) (r : Rep n (Ol p)),
    lo' ≤ lo → hi ≤ hi' → R p n lo hi k P r → R p n lo' hi' k P r
  tw : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (r σ : Rep n (Ol p)) (c : ℤ),
    IsRep (loc k P) σ → (∀ g ∈ loc k P, (gen σ g).val = eps p g ^ c • (gen r g).val) →
    R p n lo hi k P r → R p n (lo - c) (hi - c) k P σ

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem localSubgroup_eq_of_decomposition_eq {k k' : Fld} {P : Ideal Zb} (h : loc k P = loc k' P) (j : Qb →+* Ql p) :
    PadicHodge.localGaloisComap j k P = PadicHodge.localGaloisComap j k' P := by
  unfold PadicHodge.localGaloisComap; rw [h]

theorem loc_loc {k k' : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (fd : FiniteDimensional ℚ k') (h : loc k P = loc k' P)
    (hr : PadicHodge.Loc p k P r) : PadicHodge.Loc p k' P r :=
  ⟨fd, hr.2.1, hr.2.2.1, h ▸ hr.2.2.2⟩

theorem all_loc {k k' : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (h : loc k P = loc k' P)
    {Q : (Qb →+* Ql p) → Subgroup (PadicHodge.Γ p) → PadicHodge.LRep p n → Prop}
    (H : ∀ j, PadicHodge.Ind j P → Q j (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j r)) : ∀ j, PadicHodge.Ind j P → Q j (PadicHodge.localGaloisComap j k' P) (PadicHodge.localPullbackRep j r) :=
  fun j hj => by rw [← localSubgroup_eq_of_decomposition_eq h j]; exact H j hj

theorem cris_loc {k k' : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (fd : FiniteDimensional ℚ k') (h : loc k P = loc k' P)
    (hr : PadicHodge.cris n p k P r) : PadicHodge.cris n p k' P r :=
  ⟨loc_loc fd h hr.1, all_loc (Q := fun _ H ρ => PadicHodge.Crys H ρ) h hr.2⟩

theorem sst_of_loc_eq {k k' : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (fd : FiniteDimensional ℚ k') (h : loc k P = loc k' P)
    (hr : PadicHodge.sst n p k P r) : PadicHodge.sst n p k' P r :=
  ⟨loc_loc fd h hr.1, all_loc (Q := fun _ H ρ => PadicHodge.SSt H ρ) h hr.2⟩

theorem deRham_of_decomposition_eq {k k' : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} {M : LocalLiftingRing.HodgeTateWeightFamily p} (fd : FiniteDimensional ℚ k')
    (h : loc k P = loc k' P) (hr : PadicHodge.deRhamWithHodgeTateWeights n p k P r M) : PadicHodge.deRhamWithHodgeTateWeights n p k' P r M :=
  ⟨loc_loc fd h hr.1, all_loc (Q := fun j H ρ => PadicHodge.DeR H ρ ∧ PadicHodge.HasHT H ρ 1 (M j)) h hr.2⟩

theorem loc_tw {k : Fld} {P : Ideal Zb} {r σ : Rep n (Ol p)} (hσ : IsRep (loc k P) σ) (hr : PadicHodge.Loc p k P r) :
    PadicHodge.Loc p k P σ :=
  ⟨hr.1, hr.2.1, hr.2.2.1, hσ⟩

section tw
variable {k : Fld} {P : Ideal Zb} {r σ : Rep n (Ol p)} (c : ℤ) (hσ : IsRep (loc k P) σ)
  (hc : ∀ g ∈ loc k P, (gen σ g).val = eps p g ^ c • (gen r g).val)
include hσ hc

theorem cris_tw (hr : PadicHodge.cris n p k P r) : PadicHodge.cris n p k P σ :=
  ⟨loc_tw hσ hr.1, fun j hj => (EichlerShimuraIwahori.PullbackIsoTwist.pull_tw (PadicHodge.trans p) (PadicHodge.local_admissibility_laws p) c hc).1 (hr.2 j hj)⟩

theorem semistable_twist (hr : PadicHodge.sst n p k P r) : PadicHodge.sst n p k P σ :=
  ⟨loc_tw hσ hr.1, fun j hj => (EichlerShimuraIwahori.PullbackIsoTwist.pull_tw (PadicHodge.trans p) (PadicHodge.local_admissibility_laws p) c hc).2.1 (hr.2 j hj)⟩

theorem deRham_twist₂ {M : LocalLiftingRing.HodgeTateWeightFamily p} (hr : PadicHodge.deRhamWithHodgeTateWeights n p k P r M) : PadicHodge.deRhamWithHodgeTateWeights n p k P σ fun j => (M j).map fun x => x - c :=
  ⟨loc_tw hσ hr.1, fun j hj => ⟨(EichlerShimuraIwahori.PullbackIsoTwist.pull_tw (PadicHodge.trans p) (PadicHodge.local_admissibility_laws p) c hc).2.2.1 (hr.2 j hj).1,
    (EichlerShimuraIwahori.PullbackIsoTwist.pull_tw (PadicHodge.trans p) (PadicHodge.local_admissibility_laws p) c hc).2.2.2 _ (hr.2 j hj).2⟩⟩

end tw

theorem stab_reg (s : Prop) : IsStableLocalCondition fun p _ n lo hi k P r => RegAt s lo hi k P r where
  locE p _ n lo hi k k' P r fd h hr := by
    obtain ⟨a, b, M, hM, hb⟩ := hr
    exact ⟨fun hs => cris_loc fd h (a hs), sst_of_loc_eq fd h b, M, deRham_of_decomposition_eq fd h hM, hb⟩
  mono p _ n lo hi lo' hi' k P r h1 h2 hr := by
    obtain ⟨a, b, M, hM, hb⟩ := hr
    exact ⟨a, b, M, hM, fun j hj => ⟨(hb j hj).1, fun x hx =>
      ⟨h1.trans ((hb j hj).2 x hx).1, ((hb j hj).2 x hx).2.trans h2⟩⟩⟩
  tw p _ n lo hi k P r σ c hσ hc hr := by
    obtain ⟨a, b, M, hM, hb⟩ := hr
    refine ⟨fun hs => cris_tw c hσ hc (a hs), semistable_twist c hσ hc b, _, deRham_twist₂ c hσ hc hM, fun j hj => ⟨?_, ?_⟩⟩
    · exact (hb j hj).1.map sub_left_injective
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      have := (hb j hj).2 y hy
      constructor <;> omega

theorem stab_box (s : Prop) : IsStableLocalCondition fun p _ n lo hi k P r => BoxAt s lo hi k P r where
  locE p _ n lo hi k k' P r fd h hr := by
    obtain ⟨a, b, M, hM, hb⟩ := hr
    exact ⟨fun hs => cris_loc fd h (a hs), sst_of_loc_eq fd h b, M, deRham_of_decomposition_eq fd h hM, hb⟩
  mono p _ n lo hi lo' hi' k P r h1 h2 hr := by
    obtain ⟨a, b, M, hM, hb⟩ := hr
    exact ⟨a, b, M, hM, fun j hj x hx => ⟨h1.trans (hb j hj x hx).1, (hb j hj x hx).2.trans h2⟩⟩
  tw p _ n lo hi k P r σ c hσ hc hr := by
    obtain ⟨a, b, M, hM, hb⟩ := hr
    refine ⟨fun hs => cris_tw c hσ hc (a hs), semistable_twist c hσ hc b, _, deRham_twist₂ c hσ hc hM, fun j hj x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    have := hb j hj y hy
    constructor <;> omega

end NonPolarizableAndCovers.J.StableLocalCondition
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J.LocalConditionGeneralisation
open NonPolarizableAndCovers.J.StableLocalCondition

def RegularForLocalCondition (R : LocCond) (s : Prop) : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (N B n : ℕ) (a : Pl F) (v : UnitarySimilitudeShimura.Over F a)
  (Q : Cusp F (Fin (n + 1))) (wt : (F →+* ℂ) → Fin (n + 1) → ℤ), a ∈ UnitaryTraceFormula.ovP F p → GoodN (F := F) ι s N → n + 1 ≤ N →
  UnitaryTraceFormula.Coh wt Q → Q.IsRegularAlgebraicConjSelfDual → UnitaryTraceFormula.SphIn Q → LevAt s Q a → (∀ τ, OvB ι a τ → ∀ j, |wt τ j| ≤ B) →
  ∃ r : Rep (n + 1) (Ol p), IsAttachedAlmostEverywhere ι Q r ∧ R p (n + 1) (-(B : ℤ)) (B + N) F v.P r

def LimitForLocalCondition (R : LocCond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (lo hi : ℤ) (k : Fld) [NumberField k] (P : Ideal Zb)
  (ρ : Rep d (Ol p)) (u : Ql p),
  lo ≤ hi → P.IsMaximal → (p : Zb) ∈ P → IsRep (Gal k) ρ → Irr (Gal k) (gen ρ) → u ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)),
    (∀ j, IsRep (Gal k) (σ j) ∧ R p (n j) lo hi k P (σ j)) ∧
    ∀ c : G →₀ Ql p, (∀ g ∈ c.support, g ∈ Gal k ∧ ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g x => x • (gen (σ j) g).val) = 0) →
      ∀ i j, ‖(u • c.sum fun g x => x • (gen ρ g).val) i j‖ ≤ ‖(p : Ql p)‖ ^ m) → R p d lo hi k P ρ

def GeometricForLocalCondition (R : LocCond) (s : Prop) : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (N d : ℕ) (P : Cusp F (Fin N))
  (wt : (F →+* ℂ) → Fin N → ℤ) (r : Rep N (Ol p)) (ρ : Rep d (Ol p)) (X : Matrix (Fin d) (Fin N) (Ql p))
  (Y : Matrix (Fin N) (Fin d) (Ql p)) (a : Pl F) (v : UnitarySimilitudeShimura.Over F a),
  0 < N → GoodN (F := F) ι s (2 * N) → P.Wt wt → UnitaryTraceFormula.SphIn P → AtN ι P r → a ∈ UnitaryTraceFormula.ovP F p → LevAt s P a →
  IsRep (Gal F) ρ → Irr (Gal F) (gen ρ) → X * Y = 1 → (∀ g ∈ Gal F, X * (gen r g).val = (gen ρ g).val * X) →
  ∃ lo hi, R p d lo hi F v.P ρ

def regCond (s : Prop) : LocCond := fun p _ n lo hi k P r => RegAt s lo hi k P r
def boxCond (s : Prop) : LocCond := fun p _ n lo hi k P r => BoxAt s lo hi k P r

theorem regularity_eq_for_regularCondition (s : Prop) : PolarisedRegularInWeightBox s = RegularForLocalCondition (regCond s) s := rfl
theorem limit_eq_for_regularCondition (s : Prop) : AlgebraLimitTheorem s = LimitForLocalCondition (regCond s) := rfl
theorem geometric_eq_for_regularCondition (s : Prop) : ConstituentsRegularOverGoodField s = GeometricForLocalCondition (regCond s) s := rfl
theorem regularity_eq_for_boxCondition (s : Prop) : PolarisedBoxAtPlace s = RegularForLocalCondition (boxCond s) s := rfl
theorem limit_eq_for_boxCondition (s : Prop) : BoxLimitTheorem s = LimitForLocalCondition (boxCond s) := rfl
theorem geometric_eq_for_boxCondition (s : Prop) : GeoB0 s = GeometricForLocalCondition (boxCond s) s := rfl

end NonPolarizableAndCovers.J.LocalConditionGeneralisation
end
end
section
open scoped NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.CyclotomicTwistTrace
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def twEps (r : Rep n (Ol p)) (e : ℤ) : Rep n (Ol p) := fun g =>
  Units.map (algebraMap (Ol p) (Matrix (Fin n) (Fin n) (Ol p))).toMonoidHom (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g ^ e) * r g

theorem eps_ne (g : G) : eps p g ≠ 0 := by
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter]
  exact fun h => (Units.ne_zero (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g)) (Subtype.ext (by simp at h))

theorem coe_integralCyclotomic_zpow (g : G) (e : ℤ) : (((WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g ^ e : (Ol p)ˣ) : Ol p) : Ql p) = eps p g ^ e := by
  have h : (Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g ^ e) : (Ql p)ˣ) =
      (Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g)) ^ e := map_zpow _ _ _
  have h2 := congrArg Units.val h
  rw [Units.val_zpow_eq_zpow_val] at h2
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter]
  exact h2

theorem twEps_val (r : Rep n (Ol p)) (e : ℤ) (g : G) :
    (twEps r e g).val = ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g ^ e : (Ol p)ˣ) : Ol p) • (r g).val := by
  rw [Algebra.smul_def]; rfl

theorem gen_twEps (r : Rep n (Ol p)) (e : ℤ) (g : G) : (gen (twEps r e) g).val = eps p g ^ e • (gen r g).val := by
  have h0 : (gen (twEps r e) g).val = (twEps r e g).val.map (algebraMap (Ol p) (Ql p)) := rfl
  have h1 : (gen r g).val = (r g).val.map (algebraMap (Ol p) (Ql p)) := rfl
  ext i j
  rw [h0, h1, twEps_val, ← coe_integralCyclotomic_zpow g e]
  simp [Matrix.map_apply]

theorem eps_mul (a b : G) : eps p (a * b) = eps p a * eps p b := by
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, map_mul, Units.val_mul]; rfl

theorem eps_inv (a : G) : eps p a⁻¹ = (eps p a)⁻¹ := by
  have h : eps p a⁻¹ * eps p a = 1 := by
    rw [← eps_mul, inv_mul_cancel, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, map_one]; rfl
  exact eq_inv_of_mul_eq_one_left h

theorem eps_cont : Continuous (eps p) := LocalLiftingRing.B.eps_cont (l := p)

theorem isRep_twEps {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsRep H r) (e : ℤ) : IsRep H (twEps r e) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, twEps_val, twEps_val, twEps_val, hr.1 a ha b hb, map_mul, mul_zpow, Units.val_mul, Units.val_mul,
      smul_mul_smul_comm]
  · have e1 : (fun g => (gen (twEps r e) g).val) = fun g => eps p g ^ e • (gen r g).val := funext fun g => gen_twEps r e g
    rw [e1]
    exact (((eps_cont (p := p)).continuousOn).zpow₀ e fun g _ => Or.inl (eps_ne g)).smul hr.2

theorem tr_twEps (r : Rep n (Ol p)) (e : ℤ) (g : G) :
    (gen (twEps r e) g).val.trace = eps p g ^ e * (gen r g).val.trace := by
  rw [gen_twEps, Matrix.trace_smul, smul_eq_mul]

section frob
variable {k : Fld} [NumberField k] [NumberField.IsCMField k]

theorem residueCard_eq_absNorm₉ {w : AdelicSymplecticBasics.Pl k} (v : UnitarySimilitudeShimura.Over k w) : GaloisComparison.qq k v.P = Ideal.absNorm w.asIdeal := by
  rw [GaloisComparison.qq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  congr 2
  exact v.ov.symm

theorem eps_frob {w : AdelicSymplecticBasics.Pl k} (v : UnitarySimilitudeShimura.Over k w) (hp : (p : Zb) ∉ v.P) {φ : G} (hφ : IsFrob k v.P φ) :
    eps p φ = (Ideal.absNorm w.asIdeal : Ql p) := by
  rw [LocalLiftingRing.B.eps_frob v.max hp hφ, residueCard_eq_absNorm₉]

theorem card_of {N : ℕ} (ι : Ql p ≃+* ℂ) {M : Matrix (Fin N) (Fin N) (Ql p)} {w : AdelicSymplecticBasics.Pl k} {s : Multiset ℂ}
    (h : M.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial N w s) : s.card = N := by
  have h1 : (M.charpoly.map ι.toRingHom).natDegree = N := by
    rw [Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [h, UnitaryTraceFormula.NormalizedHeckePolynomial] at h1
  have e : (s.map fun α => Polynomial.X - Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)) =
      (s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·)).map fun a => Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [e, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map] at h1
  exact h1

theorem tr_frob {N : ℕ} (hN : 0 < N) (ι : Ql p ≃+* ℂ) {r : Rep N (Ol p)} {w : AdelicSymplecticBasics.Pl k} (v : UnitarySimilitudeShimura.Over k w)
    {s : Multiset ℂ} (hF : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w s)) {φ : G} (hφ : IsFrob k v.P φ) :
    ι (gen r φ⁻¹).val.trace = UnitaryTraceFormula.ev w N 1 s :=
  Crystallinity.CrystallineDefiniteCongruences.tr_ev ι hN (card_of ι (hF.2 φ hφ)) (hF.2 φ hφ)

end frob
end NonPolarizableAndCovers.J.CyclotomicTwistTrace
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.HeckeFrobeniusRelation
open NonPolarizableAndCovers.J.CyclotomicTwistTrace
variable {p : ℕ} [Fact p.Prime]

theorem isRep_mono {n : ℕ} {H H' : Subgroup G} {ρ : Rep n (Ol p)} (h : IsRep H ρ) (hH : H' ≤ H) : IsRep H' ρ :=
  ⟨fun a ha b hb => h.1 a (hH ha) b (hH hb), h.2.mono hH⟩

theorem gen_mul {n : ℕ} {H : Subgroup G} {ρ : Rep n (Ol p)} (h : IsHom H ρ) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (gen ρ (a * b)).val = (gen ρ a).val * (gen ρ b).val := by
  change (ρ (a * b)).val.map _ = (ρ a).val.map _ * (ρ b).val.map _
  rw [h a ha b hb, Units.val_mul, Matrix.map_mul]

theorem loc_eq {F K : Fld} {P : Ideal Zb} (hFK : Gal K ≤ Gal F) (h : loc F P ≤ Gal K) : loc F P = loc K P :=
  le_antisymm (le_inf inf_le_left h) (inf_le_inf_left _ hFK)

theorem tr_cont {n : ℕ} {H : Subgroup G} {ρ : Rep n (Ol p)} (h : IsRep H ρ) :
    ContinuousOn (fun g => (gen ρ g).val.trace) H :=
  (continuous_id.matrix_trace).comp_continuousOn h.2

def virtualTraceFun {I : Type} [Fintype I] (χ : G →* (Ol p)ˣ) (n : I → ℕ) (r : ∀ k, Rep (n k + 1) (Ol p)) (e : I → ℤ)
    (f : I → ℕ) (c : I → Ol p) (g : G) : Ql p :=
  ∑ k, (c k : Ql p) * ((χ g : Ol p) : Ql p) ^ f k * (gen (twEps (r k) (-e k)) g).val.trace

section
variable {F : Fld} {I : Type} [Fintype I] (χ : G →* (Ol p)ˣ) {n : I → ℕ} {r : ∀ k, Rep (n k + 1) (Ol p)} {e : I → ℤ}
  {f : I → ℕ} {c : I → Ol p}

theorem phi_cont (hr : ∀ k, IsRep (Gal F) (r k)) (c0 : (Ol p)ˣ) :
    ContinuousOn (virtualTraceFun χ n r e f c) {g | g ∈ Gal F ∧ χ g = c0} := by
  have h1 : ContinuousOn (fun g => ∑ k, (c k : Ql p) * ((c0 : Ol p) : Ql p) ^ f k *
      (gen (twEps (r k) (-e k)) g).val.trace) {g | g ∈ Gal F ∧ χ g = c0} :=
    continuousOn_finsetSum _ fun k _ =>
      (continuousOn_const.mul (tr_cont (isRep_twEps (hr k) (-e k)))).mono fun g hg => hg.1
  refine h1.congr fun g hg => ?_
  simp only [virtualTraceFun, hg.2]

theorem phi_rel {K : Fld} (hr : ∀ k, IsRep (Gal F) (r k)) (hK : ∀ g ∈ Gal F, g ∈ Gal K ↔ χ g = 1)
    (hKF : Gal K ≤ Gal F) (a : G →₀ Ql p) (ha : ∀ g ∈ a.support, g ∈ Gal K)
    (h0 : ∀ k, (a.sum fun g x => x • (gen (twEps (r k) (-e k)) g).val) = 0) {y : G} (hy : y ∈ Gal F) :
    ∑ g ∈ a.support, a g * virtualTraceFun χ n r e f c (y * g) = 0 := by
  have hk : ∀ k, ∑ g ∈ a.support, a g * ((c k : Ql p) * ((χ (y * g) : Ol p) : Ql p) ^ f k *
      (gen (twEps (r k) (-e k)) (y * g)).val.trace) = 0 := by
    intro k
    have e1 : ∀ g ∈ a.support, a g * ((c k : Ql p) * ((χ (y * g) : Ol p) : Ql p) ^ f k *
        (gen (twEps (r k) (-e k)) (y * g)).val.trace) = (c k : Ql p) * ((χ y : Ol p) : Ql p) ^ f k *
        ((gen (twEps (r k) (-e k)) y).val * (a g • (gen (twEps (r k) (-e k)) g).val)).trace := by
      intro g hg
      have hgK := ha g hg
      rw [map_mul χ, (hK g (hKF hgK)).1 hgK, mul_one, gen_mul (isRep_twEps (hr k) (-e k)).1 hy (hKF hgK),
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    have h0k : ∑ g ∈ a.support, a g • (gen (twEps (r k) (-e k)) g).val = 0 := h0 k
    rw [h0k, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
  unfold virtualTraceFun
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => hk k

end

theorem phi_frob {F : Fld} [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) {I : Type} [Fintype I] (χ : G →* (Ol p)ˣ)
    {n : I → ℕ} {r : ∀ k, Rep (n k + 1) (Ol p)} {e : I → ℤ} {f : I → ℕ} {c : I → Ol p} {u : Pl F}
    (v : UnitarySimilitudeShimura.Over F u) (hp : (p : Zb) ∉ v.P) {φ : G} (hφ : IsFrob F v.P φ) {val : Ol p} (hχ : (χ φ⁻¹ : Ol p) = val)
    {lam : I → Multiset ℂ} (hF : ∀ k, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P (r k) (UnitaryTraceFormula.NormalizedHeckePolynomial (n k + 1) u (lam k))) :
    ι (virtualTraceFun χ n r e f c φ⁻¹) = ∑ k, ι ((c k * val ^ f k : Ol p) : Ql p) * (SymplecticTransfer.qv u : ℂ) ^ e k *
      UnitaryTraceFormula.ev u (n k + 1) 1 (lam k) := by
  unfold virtualTraceFun
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ht := tr_frob (Nat.succ_pos _) ι v (hF k) hφ
  rw [tr_twEps, eps_inv, eps_frob v hp hφ, inv_zpow', neg_neg, hχ, map_mul, map_mul, map_mul, ht, map_zpow₀,
    map_natCast]
  have hq : (SymplecticTransfer.qv u : ℂ) = ((Ideal.absNorm u.asIdeal : ℕ) : ℂ) := by
    simp [SymplecticTransfer.qv]
  rw [hq, Nat.succ_eq_add_one]
  push_cast
  rw [map_mul]
  ring

end NonPolarizableAndCovers.J.HeckeFrobeniusRelation
end
end
section
open scoped NumberField Matrix
open NumberField Filter
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.BlockDecompositionPlaces
open NonPolarizableAndCovers.J.StableLocalCondition NonPolarizableAndCovers.J.LocalConditionGeneralisation NonPolarizableAndCovers.J.CyclotomicTwistTrace NonPolarizableAndCovers.J.HeckeFrobeniusRelation
variable {p : ℕ} [Fact p.Prime]

theorem natCast_not_mem_of_not_mem_places {F : Fld} [NumberField F] {S : Finset (Pl F)} (hSp : UnitaryTraceFormula.ovP F p ⊆ S) {u : Pl F} (hu : u ∉ S)
    (v : UnitarySimilitudeShimura.Over F u) : (p : Zb) ∉ v.P := by
  intro h
  apply hu
  apply hSp
  change (p : 𝓞 F) ∈ u.asIdeal
  rw [v.ov, Ideal.mem_comap, map_natCast]
  exact h

theorem blocks (R : LocCond) (hR : IsStableLocalCondition R) (s : Prop) (hQ : RegularForLocalCondition R s) {F : Fld} [NumberField F] [IsCMField F]
    (ι : Ql p ≃+* ℂ) {N : ℕ} (hG : GoodN (F := F) ι s (2 * N)) {a : Pl F} (v : UnitarySimilitudeShimura.Over F a) (ha : a ∈ UnitaryTraceFormula.ovP F p)
    (χ : G →* (Ol p)ˣ) {K : Fld} (fK : FiniteDimensional ℚ K) (hK : ∀ g ∈ Gal F, g ∈ Gal K ↔ χ g = 1) (hFK : F ≤ K)
    (hloc : loc F v.P ≤ Gal K) {S : Finset (Pl F)} (E : NonPolarizableAndCovers.J.Eta p S) (hSp : UnitaryTraceFormula.ovP F p ⊆ S)
    (hχv : ∀ w ∉ S, ∀ (v : UnitarySimilitudeShimura.Over F w) φ, IsFrob F v.P φ → (χ φ⁻¹ : Ol p) = E.v w)
    {B : ℕ} {J : Type} [Fintype J] (z : J → E.W → Ol p) (hz : ∀ i, NonPolarizableAndCovers.J.VBr ι s E B (2 * N) a (z i)) :
    ∃ (Jσ : Type) (_ : Fintype Jσ) (n : Jσ → ℕ) (σ : ∀ j, Rep (n j) (Ol p)) (Φ : J → G → Ql p) (Sx : Finset (Pl F)),
      (∀ j, IsRep (Gal K) (σ j) ∧ R p (n j) (-(2 * (B : ℤ))) (2 * (B : ℤ) + 2 * (N : ℤ)) K v.P (σ j)) ∧
      (∀ i (c0 : (Ol p)ˣ), ContinuousOn (Φ i) {g | g ∈ Gal F ∧ χ g = c0}) ∧
      (∀ i (w : E.W), w.1.1 ∉ Sx → ∀ (v : UnitarySimilitudeShimura.Over F w.1.1) φ, IsFrob F v.P φ → Φ i φ⁻¹ = z i w) ∧
      (∀ c : G →₀ Ql p, (∀ g ∈ c.support, g ∈ Gal K) → (∀ j, (c.sum fun g x => x • (gen (σ j) g).val) = 0) →
        ∀ y ∈ Gal F, ∀ i, ∑ g ∈ c.support, c g * Φ i (y * g) = 0) := by
  classical
  choose I hI n Q wt e f cc hprop hev using hz
  have hreg : ∀ i k, ∃ r : Rep (n i k + 1) (Ol p), IsAttachedAlmostEverywhere ι (Q i k) r ∧
      R p (n i k + 1) (-(B : ℤ)) (B + (2 * N : ℕ)) F v.P r := fun i k =>
    hQ F p ι (2 * N) B (n i k) a v (Q i k) (wt i k) ha hG (hprop i k).2.2.2.2.2.1 (hprop i k).1 (hprop i k).2.1
      (hprop i k).2.2.1 (hprop i k).2.2.2.1 (hprop i k).2.2.2.2.2.2
  choose rr hrr using hreg
  let Jσ := Σ i, I i
  have fX : ∀ i, {w | ¬ (ι (z i w) = ∑ k, ι (cc i k * E.v w.1.1 ^ f i k : Ol p) * (SymplecticTransfer.qv w.1.1 : ℂ) ^ e i k *
      UnitaryTraceFormula.ev w.1.1 (n i k + 1) 1 (AutomorphicTensorProduct.sat ((Q i k).loc w.1.1)))}.Finite := fun i => Filter.eventually_cofinite.1 (hev i)
  have fY : ∀ j : Jσ, {u : Pl F | ¬ ∀ v : UnitarySimilitudeShimura.Over F u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P (rr j.1 j.2)
      (UnitaryTraceFormula.NormalizedHeckePolynomial (n j.1 j.2 + 1) u (AutomorphicTensorProduct.sat ((Q j.1 j.2).loc u)))}.Finite :=
    fun j => Filter.eventually_cofinite.1 (hrr j.1 j.2).1.2.2
  let Sx : Finset (Pl F) := S ∪ Finset.univ.biUnion (fun i => (fX i).toFinset.image fun w => w.1.1) ∪
    Finset.univ.biUnion fun j => (fY j).toFinset
  refine ⟨Jσ, inferInstance, fun j => n j.1 j.2 + 1, fun j => twEps (rr j.1 j.2) (-e j.1 j.2),
    fun i => virtualTraceFun χ (n i) (rr i) (e i) (f i) (cc i), Sx, fun j => ?_, fun i c0 => ?_, fun i w hw v' φ hφ => ?_,
    fun c hc h0 y hy i => ?_⟩
  · have hrF : IsRep (Gal F) (rr j.1 j.2) := (hrr j.1 j.2).1.1
    refine ⟨isRep_mono (isRep_twEps hrF _) (OpenCosetBound.gal_le hFK), ?_⟩
    have h1 := hR.tw p _ _ _ F v.P (rr j.1 j.2) (twEps (rr j.1 j.2) (-e j.1 j.2)) (-e j.1 j.2)
      (isRep_mono (isRep_twEps hrF _) inf_le_right) (fun g _ => gen_twEps _ _ g) (hrr j.1 j.2).2
    have hb := abs_le.1 (hprop j.1 j.2).2.2.2.2.1
    have h2 := hR.mono p _ _ _ (-(2 * (B : ℤ))) (2 * (B : ℤ) + 2 * (N : ℤ)) F v.P _ (by linarith)
      (by push_cast; linarith) h1
    exact hR.locE p _ _ _ F K v.P _ fK (loc_eq (OpenCosetBound.gal_le hFK) hloc) h2
  · exact phi_cont χ (fun k => (hrr i k).1.1) c0
  · simp only [Sx, Finset.mem_union, not_or] at hw
    obtain ⟨⟨hS, hA⟩, hB⟩ := hw
    have hX : w ∉ (fX i).toFinset := fun h =>
      hA (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ h⟩)
    have hY : ∀ k, w.1.1 ∉ (fY ⟨i, k⟩).toFinset := fun k h =>
      hB (Finset.mem_biUnion.2 ⟨⟨i, k⟩, Finset.mem_univ _, h⟩)
    have e1 := (fX i).mem_toFinset.not.1 hX
    simp only [Set.mem_ofPred_eq, not_not] at e1
    apply ι.injective
    rw [phi_frob ι χ v' (natCast_not_mem_of_not_mem_places hSp hS v') hφ (hχv _ hS v' φ hφ) (fun k => by
      have := (fY ⟨i, k⟩).mem_toFinset.not.1 (hY k)
      simp only [Set.mem_ofPred_eq, not_not] at this
      exact this v'), e1]
  · exact phi_rel χ (fun k => (hrr i k).1.1) hK (OpenCosetBound.gal_le hFK) c hc (fun k => h0 ⟨i, k⟩) hy

end NonPolarizableAndCovers.J.BlockDecompositionPlaces
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.InertiaTriviality
variable {F : Fld} [NumberField F] [IsCMField F]

theorem over_of_max (P : Ideal Zb) (hP : P.IsMaximal) {q : ℕ} (hq : q.Prime) (h : (q : Zb) ∈ P) :
    ∃ (u : Pl F) (v : UnitarySimilitudeShimura.Over F u), (q : 𝓞 F) ∈ u.asIdeal ∧ v.P = P := by
  have hm : ((q : 𝓞 F)) ∈ P.comap (algebraMap (𝓞 F) Zb) := by
    rw [Ideal.mem_comap, map_natCast]; exact h
  let u : Pl F := ⟨P.comap (algebraMap (𝓞 F) Zb), Ideal.IsPrime.comap _, fun h0 => by
    rw [h0, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.2 hq.ne_zero) hm⟩
  exact ⟨u, ⟨P, hP, rfl⟩, hm, rfl⟩

theorem le_norm {q : ℕ} (hq : q.Prime) (u : Pl F) (h : (q : 𝓞 F) ∈ u.asIdeal) : q ≤ Ideal.absNorm u.asIdeal := by
  have hN : Ideal.absNorm u.asIdeal ≠ 0 := fun h0 => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  by_cases hd : q ∣ Ideal.absNorm u.asIdeal
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd
  · exfalso
    have hc : Nat.Coprime q (Ideal.absNorm u.asIdeal) := (Nat.Prime.coprime_iff_not_dvd hq).2 hd
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * q + b * Ideal.absNorm u.asIdeal = 1 := by
      have := Nat.gcd_eq_gcd_ab q (Ideal.absNorm u.asIdeal)
      rw [hc.gcd_eq_one, Nat.cast_one] at this
      exact ⟨q.gcdA (Ideal.absNorm u.asIdeal), q.gcdB (Ideal.absNorm u.asIdeal), by rw [this]; ring⟩
    apply u.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have e : (1 : 𝓞 F) = (a : 𝓞 F) * (q : 𝓞 F) + (b : 𝓞 F) * ((Ideal.absNorm u.asIdeal : ℕ) : 𝓞 F) := by
      have := congrArg (Int.cast : ℤ → 𝓞 F) hab
      push_cast at this
      exact this.symm
    rw [e]
    exact u.asIdeal.add_mem (u.asIdeal.mul_mem_left _ h) (u.asIdeal.mul_mem_left _ (Ideal.absNorm_mem _))

theorem exists_T (Z : Finset (Pl F)) : ∃ T : Finset ℕ, ∀ q, q.Prime → q ∉ T → ∀ u ∈ Z, (q : 𝓞 F) ∉ u.asIdeal := by
  refine ⟨Finset.range (∑ u ∈ Z, Ideal.absNorm u.asIdeal + 1), fun q hq hT u hu h => hT ?_⟩
  rw [Finset.mem_range]
  have := le_norm hq u h
  have := Finset.single_le_sum (f := fun u => Ideal.absNorm u.asIdeal) (fun _ _ => Nat.zero_le _) hu
  omega

theorem exists_S0 {p : ℕ} [Fact p.Prime] {N : ℕ} (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (hSI : UnitaryTraceFormula.SphIn P)
    (hov : ∀ w ∈ UnitaryTraceFormula.ovP F p, cP w ≠ w) :
    ∃ S₀ : Finset (Pl F), (∀ w ∈ S₀, cP w ≠ w ∧ cP w ∈ S₀) ∧ UnitaryTraceFormula.ovP F p ⊆ S₀ ∧ ∀ w ∉ S₀, (P.loc w).Sph := by
  classical
  have f1 : (UnitaryTraceFormula.ovP F p).Finite := UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄
  have f2 : {u : Pl F | ¬ (P.loc u).Sph}.Finite := Filter.eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)
  set A := f1.toFinset ∪ f2.toFinset with hA
  have hAc : ∀ w ∈ A, cP w ≠ w := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact hov w (f1.mem_toFinset.1 h)
    · intro e
      exact (f2.mem_toFinset.1 h) (hSI w e)
  refine ⟨A ∪ A.image cP, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rcases Finset.mem_union.1 hw with h | h
    · exact ⟨hAc w h, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    · obtain ⟨w', h', rfl⟩ := Finset.mem_image.1 h
      rw [UnitaryLift.conjPlace_conjPlace₆]
      exact ⟨fun e => hAc w' h' e.symm, Finset.mem_union_left _ h'⟩
  · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (f1.mem_toFinset.2 hw)))
  · by_contra h
    exact hw (Finset.mem_union_left _ (Finset.mem_union_right _ (f2.mem_toFinset.2 h)))

section grp
variable {p : ℕ} [Fact p.Prime] (χ : G →* (Ol p)ˣ) {K : Fld}

theorem lift_K {M : Type} [Monoid M] {f : G → M} (hf : IsHom (Gal F) f) {I : Subgroup G}
    (hI : ∀ g ∈ Gal F, ∃ s ∈ I ⊓ Gal F, χ s = χ g) (h1 : ∀ s ∈ I ⊓ Gal F, f s = 1)
    (hK : ∀ g ∈ Gal F, g ∈ Gal K ↔ χ g = 1) : ∀ h ∈ Gal F, ∃ h' ∈ Gal K, f h' = f h := by
  intro h hh
  obtain ⟨s, hs, hχ⟩ := hI h hh
  have hs' : s ∈ Gal F := hs.2
  have m1 : h * s⁻¹ ∈ Gal F := mul_mem hh (inv_mem hs')
  refine ⟨h * s⁻¹, (hK _ m1).2 (by rw [map_mul, map_inv, hχ, mul_inv_cancel]), ?_⟩
  have := hf (h * s⁻¹) m1 s hs'
  rw [inv_mul_cancel_right, h1 s hs, mul_one] at this
  exact this.symm

theorem lift_out {M : Type} [Monoid M] {f : G → M} (hf : IsHom (Gal F) f) {I : Subgroup G}
    (hI : ∀ g ∈ Gal F, ∃ s ∈ I ⊓ Gal F, χ s = χ g) (h1 : ∀ s ∈ I ⊓ Gal F, f s = 1)
    (h0 : ∃ g ∈ Gal F, χ g ≠ 1) : ∀ h ∈ Gal F, ∃ y ∈ Gal F, χ y ≠ 1 ∧ f y = f h := by
  intro h hh
  by_cases e : χ h = 1
  · obtain ⟨g0, hg0, hne⟩ := h0
    obtain ⟨s, hs, hχ⟩ := hI g0 hg0
    refine ⟨h * s, mul_mem hh hs.2, by rw [map_mul, e, one_mul, hχ]; exact hne, ?_⟩
    rw [hf h hh s hs.2, h1 s hs, mul_one]
  · exact ⟨h, hh, e, rfl⟩

theorem irr_K {d : ℕ} {ρ : Rep d (Ql p)} (hI : Irr (Gal F) ρ) (hl : ∀ h ∈ Gal F, ∃ h' ∈ Gal K, ρ h' = ρ h) :
    Irr (Gal K) ρ := fun V hV => hI V fun h hh v hv => by
  obtain ⟨h', hh', e⟩ := hl h hh
  rw [← e]
  exact hV h' hh' v hv

end grp

section rho
variable {p N d : ℕ} [Fact p.Prime] {r : Rep N (Ol p)} {ρ : Rep d (Ol p)} {X : Matrix (Fin d) (Fin N) (Ql p)}
  {Y : Matrix (Fin N) (Fin d) (Ql p)}

theorem rho_eq (hXY : X * Y = 1) (hX : ∀ g ∈ Gal F, X * (gen r g).val = (gen ρ g).val * X) {g : G} (hg : g ∈ Gal F) :
    (gen ρ g).val = X * (gen r g).val * Y := by
  rw [hX g hg, Matrix.mul_assoc, hXY, Matrix.mul_one]

theorem rho_one (hXY : X * Y = 1) (hX : ∀ g ∈ Gal F, X * (gen r g).val = (gen ρ g).val * X) {g : G} (hg : g ∈ Gal F)
    (h1 : r g = 1) : gen ρ g = 1 := by
  have e : gen r g = 1 := by
    unfold gen; rw [h1, map_one]
  refine Units.ext ?_
  rw [rho_eq hXY hX hg, e, Units.val_one, Matrix.mul_one, hXY, Units.val_one]

end rho

theorem inert_one {p N : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {r : Rep N (Ol p)} {lam : Pl F → Multiset ℂ}
    {Z : Finset (Pl F)} (hZ : ∀ u : Pl F, u ∉ Z → cP u ≠ u → ∀ v : UnitarySimilitudeShimura.Over F u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N u (lam u)))
    {q : ℕ} (hq : q.Prime) (hqZ : ∀ u ∈ Z, (q : 𝓞 F) ∉ u.asIdeal) (hspl : ∀ u ∈ UnitaryTraceFormula.ovP F q, cP u ≠ u)
    (P : Ideal Zb) (hP : P.IsMaximal) (hqP : (q : Zb) ∈ P) : ∀ s ∈ Ine P ⊓ Gal F, r s = 1 := by
  obtain ⟨u, v, hu, rfl⟩ := over_of_max (F := F) P hP hq hqP
  exact (hZ u (fun h => hqZ u h hu) (hspl u hu) v).1

end NonPolarizableAndCovers.J.InertiaTriviality
end
end
section

open scoped Matrix
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J.GroupAlgebraSpan
variable {p : ℕ} [Fact p.Prime]

theorem entry_bound {d N : ℕ} (X : Matrix (Fin d) (Fin N) (Ql p)) (A : Matrix (Fin N) (Fin N) (Ql p))
    (Y : Matrix (Fin N) (Fin d) (Ql p)) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ k l, ‖A k l‖ ≤ M) (i j : Fin d) :
    ‖(X * A * Y) i j‖ ≤ (∑ i', ∑ k, ‖X i' k‖) * (∑ l, ∑ j', ‖Y l j'‖) * M := by
  set KX := ∑ i', ∑ k, ‖X i' k‖
  set KY := ∑ l, ∑ j', ‖Y l j'‖
  have hrX : ∑ k, ‖X i k‖ ≤ KX :=
    Finset.single_le_sum (f := fun i' => ∑ k, ‖X i' k‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  have hY : ∑ l, ‖Y l j‖ ≤ KY := Finset.sum_le_sum fun l _ =>
    Finset.single_le_sum (f := fun j' => ‖Y l j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h1 : ∀ l, ‖(X * A) i l‖ ≤ KX * M := by
    intro l
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖X i k * A k l‖ ≤ ∑ k, ‖X i k‖ * M := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hA k l) (norm_nonneg _)
      _ = (∑ k, ‖X i k‖) * M := by rw [Finset.sum_mul]
      _ ≤ KX * M := mul_le_mul_of_nonneg_right hrX hM
  have hKX : 0 ≤ KX := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l, ‖(X * A) i l * Y l j‖ ≤ ∑ l, KX * M * ‖Y l j‖ := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h1 l) (norm_nonneg _)
    _ = KX * M * ∑ l, ‖Y l j‖ := by rw [Finset.mul_sum]
    _ ≤ KX * M * KY := mul_le_mul_of_nonneg_left hY (mul_nonneg hKX hM)
    _ = KX * KY * M := by ring

theorem exists_u (K0 : ℝ) : ∃ u : Ql p, u ≠ 0 ∧ ‖u‖ * K0 ≤ 1 := by
  have hp : ‖(p : Ql p)‖ < 1 := by
    have h : ‖(algebraMap ℚ_[p] (Ql p)) (p : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ := norm_algebraMap' _ _
    rw [map_natCast] at h
    rw [h, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hp0 : (p : Ql p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (|K0| + 1) by positivity) hp
  refine ⟨(p : Ql p) ^ k, pow_ne_zero _ hp0, ?_⟩
  rw [norm_pow]
  have h1 : ‖(p : Ql p)‖ ^ k * (|K0| + 1) ≤ 1 := by
    have := mul_lt_mul_of_pos_right hk (show (0 : ℝ) < |K0| + 1 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    exact this.le
  calc ‖(p : Ql p)‖ ^ k * K0 ≤ ‖(p : Ql p)‖ ^ k * (|K0| + 1) :=
        mul_le_mul_of_nonneg_left ((le_abs_self K0).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ ≤ 1 := h1

theorem tr_comb {N : ℕ} {r : Rep N (Ol p)} {H : Subgroup G} (hr : IsHom H r) (c : G →₀ Ql p)
    (hc : ∀ g ∈ c.support, g ∈ H) {y : G} (hy : y ∈ H) :
    ∑ g : c.support, c g * (gen r (y * g)).val.trace = ((gen r y).val * c.sum fun g x => x • (gen r g).val).trace := by
  rw [Finsupp.sum, Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_coe_sort c.support]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [HeckeFrobeniusRelation.gen_mul hr hy (hc g g.2), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem mem_span {N : ℕ} (r : Rep N (Ol p)) {H : Subgroup G} (c : G →₀ Ql p) (hc : ∀ g ∈ c.support, g ∈ H) :
    (c.sum fun g x => x • (gen r g).val) ∈ Submodule.span (Ql p) ((fun g => (gen r g).val) '' (H : Set G)) :=
  Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hc g hg, rfl⟩)

theorem sum_rho {N d : ℕ} {r : Rep N (Ol p)} {ρ : Rep d (Ol p)} {X : Matrix (Fin d) (Fin N) (Ql p)}
    {Y : Matrix (Fin N) (Fin d) (Ql p)} (c : G →₀ Ql p)
    (h : ∀ g ∈ c.support, (gen ρ g).val = X * (gen r g).val * Y) :
    (c.sum fun g x => x • (gen ρ g).val) = X * (c.sum fun g x => x • (gen r g).val) * Y := by
  rw [Finsupp.sum, Finsupp.sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [h g hg, Matrix.mul_smul, Matrix.smul_mul]

end NonPolarizableAndCovers.J.GroupAlgebraSpan
end
end
section
open scoped NumberField Matrix
open NumberField Filter
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.GeometricLimitCore
open NonPolarizableAndCovers.J.StableLocalCondition NonPolarizableAndCovers.J.LocalConditionGeneralisation NonPolarizableAndCovers.J.CyclotomicTwistTrace NonPolarizableAndCovers.J.HeckeFrobeniusRelation NonPolarizableAndCovers.J.InertiaTriviality NonPolarizableAndCovers.J.GroupAlgebraSpan NonPolarizableAndCovers.J.BlockDecompositionPlaces

theorem hom_gen {p N : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep N (Ol p)} (h : IsHom H r) : IsHom H (gen r) :=
  fun a ha b hb => Units.ext (by rw [Units.val_mul]; exact gen_mul h ha hb)

theorem core (R : LocCond) (hR : IsStableLocalCondition R) (s : Prop) (hT : FramedDeformation.CrystallineBox.TQs) (hE : NonPolarizableAndCovers.J.EtaWithGaloisCharacterExists) (hD : NonPolarizableAndCovers.J.DsB s)
    (hQ : RegularForLocalCondition R s) (hL : LimitForLocalCondition R) : GeometricForLocalCondition R s := by
  intro F _ _ p _ ι N d P wt r ρ X Y a v hN hG hW hSI hAt ha hLv hρ hI hXY hX
  classical
  obtain ⟨hrep, hss, hfr⟩ := hAt
  have fZ := Filter.eventually_cofinite.1 hfr
  have hZ : ∀ u : Pl F, u ∉ fZ.toFinset → cP u ≠ u → ∀ v : UnitarySimilitudeShimura.Over F u,
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N u (AutomorphicTensorProduct.sat (P.loc u))) := fun u hu => by
    have := fZ.mem_toFinset.not.1 hu
    simpa only [Set.mem_ofPred_eq, not_not] using this
  obtain ⟨T, hT'⟩ := exists_T fZ.toFinset
  obtain ⟨S₀, hS₀, hpS₀, hsph⟩ := exists_S0 (p := p) P hSI fun w hw => (hG.2.2.1 w hw).1
  obtain ⟨S, E, χ, K, hS0S, hSspl, hq0T, fK, hFK, hK, hsq, hlocp, hIne, ⟨g0, hg0, hg0'⟩, hχv⟩ := hE F p ι T S₀ hS₀
  obtain ⟨P0, hP0, hq0P0⟩ := EllipticTateModule.CMCurveGaloisSide.ex_P E.prime
  have h1r : ∀ g ∈ Ine P0 ⊓ Gal F, r g = 1 := inert_one ι hZ E.prime (hT' E.q₀ E.prime hq0T)
    (fun u hu => (hSspl u (E.mem hu)).1) P0 hP0 hq0P0
  have hIne0 := hIne P0 hP0 hq0P0
  have homr : IsHom (Gal F) (gen r) := hom_gen hrep.1
  have homρ : IsHom (Gal F) (gen ρ) := hom_gen hρ.1
  have h1r' : ∀ g ∈ Ine P0 ⊓ Gal F, gen r g = 1 := fun g hg => by unfold gen; rw [h1r g hg, map_one]
  have h1ρ : ∀ g ∈ Ine P0 ⊓ Gal F, gen ρ g = 1 := fun g hg => rho_one hXY hX hg.2 (h1r g hg)
  have hKF : Gal K ≤ Gal F := OpenCosetBound.gal_le hFK
  have hIK : Irr (Gal K) (gen ρ) := irr_K hI (lift_K χ homρ hIne0 h1ρ hK)
  obtain ⟨⟨E₀, hbase⟩, hbs, hovc, -⟩ := id hG
  have hSp : UnitaryTraceFormula.ovP F p ⊆ (S : Set (Pl F)) := hpS₀.trans (Finset.coe_subset.2 hS0S)
  have hsit : NonPolarizableAndCovers.J.StandingHypotheses ι E₀ N S a := ⟨hbase, hbs, hSspl, hSp, ha, (hovc a ha).2⟩
  obtain ⟨B, hB⟩ := hD F p ι E₀ N P wt S a E hN hsit hW (fun w hw => hsph w fun h => hw (hS0S h)) hLv
  obtain ⟨sT, C, hsT, hC, hTQ⟩ := hT p N (Gal F) (gen r) homr hss
  set KX := ∑ i', ∑ k, ‖X i' k‖
  set KY := ∑ l, ∑ j', ‖Y l j'‖
  obtain ⟨u, hu0, hu⟩ := exists_u (p := p) (KX * KY * C)
  have hpv : (p : Zb) ∈ v.P := by
    have : (p : 𝓞 F) ∈ a.asIdeal := ha
    rw [v.ov, Ideal.mem_comap, map_natCast] at this
    exact this
  have hloc : loc F v.P ≤ Gal K := hlocp v.P v.max hpv
  have : NumberField K := { to_finiteDimensional := fK }
  have hlim := hL p d (-(2 * (B : ℤ))) (2 * (B : ℤ) + 2 * (N : ℤ)) K v.P ρ u (by omega) v.max hpv
    (isRep_mono hρ hKF) hIK hu0 (fun m => ?_)
  · exact ⟨_, _, hR.locE p d _ _ K F v.P ρ inferInstance (loc_eq hKF hloc).symm hlim⟩
  obtain ⟨J, _, z, hzV, hsmall⟩ := hB m
  obtain ⟨Jσ, _, n, σ, Φ, Sx, hσ, hΦc, hΦz, hrel⟩ :=
    blocks R hR s hQ ι hG v ha χ fK hK hFK hloc E hSp hχv z hzV
  refine ⟨Jσ, inferInstance, n, σ, hσ, fun c hc h0 i j => ?_⟩
  set A := c.sum fun g x => x • (gen r g).val with hAd
  have hcF : ∀ g ∈ c.support, g ∈ Gal F := fun g hg => hKF (hc g hg).1
  have htr : ∀ h ∈ Gal F, ‖((gen r h).val * A).trace‖ ≤ ‖(p : Ql p)‖ ^ m := by
    intro h hh
    obtain ⟨y, hy, hχy, hyr⟩ := lift_out χ homr hIne0 h1r' ⟨g0, hg0, hg0'⟩ h hh
    rw [← hyr, hAd, ← tr_comb hrep.1 c hcF hy]
    refine OpenCosetBound.keyBound E χ fK hK hFK hsq hχv r hrep z Φ hΦc
      (fun w => ι.symm (UnitaryTraceFormula.ev w.1.1 N 1 (AutomorphicTensorProduct.sat (P.loc w.1.1)))) (Sx ∪ fZ.toFinset)
      (fun j w hw => hΦz j w fun h => hw (Finset.mem_union_left _ h)) (fun w hw v' φ hφ => ?_) hsmall
      (fun g : c.support => g.1) (fun g => c g.1) (fun g => (hc g.1 g.2).2) hy hχy (fun g => (hc g.1 g.2).1)
      (fun j => (Finset.sum_coe_sort c.support fun g => c g * Φ j (y * g)).trans (hrel c (fun g hg => (hc g hg).1) h0 y hy j))
    have hw' : w.1.1 ∉ fZ.toFinset := fun h => hw (Finset.mem_union_right _ h)
    rw [← tr_frob hN ι v' (hZ w.1.1 hw' w.1.2.2 v') hφ, RingEquiv.symm_apply_apply]
  have hA : ∀ k l, ‖A k l‖ ≤ C * ‖(p : Ql p)‖ ^ m :=
    hTQ A (mem_span r c hcF) _ (by positivity) fun g hg => htr g (hsT g hg)
  rw [sum_rho c fun g hg => rho_eq hXY hX (hcF g hg), Matrix.smul_apply, norm_smul]
  have hb := entry_bound X A Y (by positivity) hA i j
  calc ‖u‖ * ‖(X * A * Y) i j‖ ≤ ‖u‖ * (KX * KY * (C * ‖(p : Ql p)‖ ^ m)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = (‖u‖ * (KX * KY * C)) * ‖(p : Ql p)‖ ^ m := by ring
    _ ≤ 1 * ‖(p : Ql p)‖ ^ m := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = ‖(p : Ql p)‖ ^ m := one_mul _

end NonPolarizableAndCovers.J.GeometricLimitCore

theorem NonPolarizableAndCovers.J.geometricRegularOfLimit_holds : NonPolarizableAndCovers.J.GeometricRegularOfLimit := fun s _ hT hE hD hQ hL =>
  NonPolarizableAndCovers.J.GeometricLimitCore.core (NonPolarizableAndCovers.J.LocalConditionGeneralisation.regCond s) (NonPolarizableAndCovers.J.StableLocalCondition.stab_reg s) s hT hE hD hQ hL

theorem NonPolarizableAndCovers.J.geometricBoxOfLimit_holds : NonPolarizableAndCovers.J.GeometricBoxOfLimit := fun s _ hT hE hD hQ hL =>
  NonPolarizableAndCovers.J.GeometricLimitCore.core (NonPolarizableAndCovers.J.LocalConditionGeneralisation.boxCond s) (NonPolarizableAndCovers.J.StableLocalCondition.stab_box s) s hT hE hD hQ hL
end
end
