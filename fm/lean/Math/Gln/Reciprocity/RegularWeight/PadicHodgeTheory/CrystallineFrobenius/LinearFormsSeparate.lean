import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
import Gln.ForMathlib.Compatibility.MemLp
open scoped TensorProduct
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods PeriodModulesAndTowers PeriodModulesAndTowers.PeriodRingRegularity
namespace EichlerShimuraIwahori.LinearFormsTensorSeparate
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B] [Algebra ℤ_[p] B]
def qm (hp : IsUnit (p : B)) : ℚ_[p] →+* B :=
  IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (g := algebraMap ℤ_[p] B) fun y => by
    rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero y.2)]
    simp only [map_mul, map_pow, map_natCast]
    exact ((Units.isUnit _).map _).mul (hp.pow _)
theorem qm_coe_padicInt (hp : IsUnit (p : B)) (a : ℤ_[p]) : qm hp a = algebraMap _ B a := IsLocalization.lift_eq _ _
theorem qm_algebraMap (hp : IsUnit (p : B)) (a : ℤ_[p]) : qm hp (algebraMap ℤ_[p] ℚ_[p] a) = algebraMap _ B a :=
  IsLocalization.lift_eq _ _
theorem algHom_map_qm {B' : Type} [CommRing B'] [Algebra ℤ_[p] B'] (hp : IsUnit (p : B)) (hp' : IsUnit (p : B'))
    (f : B →ₐ[ℤ_[p]] B') (c : ℚ_[p]) : f (qm hp c) = qm hp' c :=
  RingHom.congr_fun (padic_ringHom_ext_padicInt (f := (f : B →+* B').comp (qm hp)) (g := qm hp') fun a => by simp [qm_coe_padicInt]) c
def L (hp : IsUnit (p : B)) (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) : Qp p ⊗[ℤ_[p]] B →ₗ[ℤ_[p]] B :=
  TensorProduct.lift ((LinearMap.mul ℤ_[p] B).comp
    ((⟨qm hp, qm_coe_padicInt hp⟩ : ℚ_[p] →ₐ[ℤ_[p]] B).toLinearMap.comp (l.restrictScalars ℤ_[p])))
theorem L_t (hp : IsUnit (p : B)) (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) (a : Qp p) (b : B) :
    L hp l (a ⊗ₜ b) = qm hp (l a) * b := rfl
theorem L_map {B' : Type} [CommRing B'] [Algebra ℤ_[p] B'] (hp : IsUnit (p : B)) (hp' : IsUnit (p : B'))
    (f : B →ₐ[ℤ_[p]] B') (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) (x : Qp p ⊗[ℤ_[p]] B) :
    L hp' l (coeffTensorMap (Qp p) f x) = f (L hp l x) := by
  induction x with
  | zero => simp
  | tmul a b => simp [coeffTensorMap, L_t, algHom_map_qm hp hp']
  | add x y hx hy => simp only [map_add, hx, hy]
theorem L_mul (hp : IsUnit (p : B)) (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) (b : B) (x : Qp p ⊗[ℤ_[p]] B) :
    L hp l (((1 : Qp p) ⊗ₜ[ℤ_[p]] b) * x) = b * L hp l x := by
  induction x with
  | zero => simp
  | tmul a c => simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, L_t]; ring
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
theorem smul_tmul_eq_tmul_padic_mul (hp : IsUnit (p : B)) (c : ℚ_[p]) (a : Qp p) (b : B) :
    (c • a) ⊗ₜ[ℤ_[p]] b = a ⊗ₜ[ℤ_[p]] (qm hp c * b) := by
  obtain ⟨u, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) c
  have d0 : algebraMap ℤ_[p] ℚ_[p] d ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hd
  set b' := qm hp (1 / algebraMap ℤ_[p] ℚ_[p] d) * b with hb
  have e1 : b = d • b' := by
    rw [hb, Algebra.smul_def, ← qm_algebraMap hp, ← mul_assoc, ← map_mul, mul_one_div_cancel d0, map_one, one_mul]
  have e2 : qm hp (algebraMap ℤ_[p] ℚ_[p] u / algebraMap ℤ_[p] ℚ_[p] d) * b = u • b' := by
    rw [hb, Algebra.smul_def, ← qm_algebraMap hp, ← mul_assoc, ← map_mul, mul_one_div]
  rw [e2, ← TensorProduct.smul_tmul]
  conv_lhs => rw [e1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  congr 1
  rw [← algebraMap_smul ℚ_[p] d, smul_smul, mul_div_cancel₀ _ d0, algebraMap_smul]
theorem sep (hp : IsUnit (p : B)) {y : Qp p ⊗[ℤ_[p]] B} (h : ∀ l, L hp l y = 0) : y = 0 := by
  classical
  have e := Module.Basis.ofVectorSpace ℚ_[p] (Qp p)
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset y
  let T := S.biUnion fun x => (e.repr x.1).support
  have pure : ∀ x ∈ S, x.1 ⊗ₜ[ℤ_[p]] x.2 = ∑ i ∈ T, (e i) ⊗ₜ[ℤ_[p]] L hp (e.coord i) (x.1 ⊗ₜ x.2) := fun x hx => by
    have h1 : x.1 = ∑ i ∈ T, e.repr x.1 i • e i := by
      conv_lhs => rw [← e.linearCombination_repr x.1]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_subset (Finset.subset_biUnion_of_mem (fun x => (e.repr x.1).support) hx)
        fun i _ hi => by simp [Finsupp.notMem_support_iff.1 hi]
    conv_lhs => rw [h1, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_tmul_eq_tmul_padic_mul hp, L_t]; rfl
  rw [Finset.sum_congr rfl pure, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← TensorProduct.tmul_sum, ← map_sum, h, TensorProduct.tmul_zero]
theorem one_inj (hp : IsUnit (p : B)) {b : B} (h : (1 : Qp p) ⊗ₜ[ℤ_[p]] b = 0) : b = 0 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := Qp p))
  have := congrArg (L hp l) h
  simpa [L_t, hl] using this
end
end EichlerShimuraIwahori.LinearFormsTensorSeparate
