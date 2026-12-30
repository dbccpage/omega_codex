import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.WeightMultisets
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.TateModuleLine
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SolubleExtension
import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.LinearFormExponents
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.SteinbergCondition
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PotentiallyCrystalline.BlockSums
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Span.Basic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.BlockSumField
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Main
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.CurveExistence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.LastTowerCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.BlockWeights
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.BoundedMatrixGroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PotentiallyCrystalline.CrystallineCharacter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.CrystallineLefschetz
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.InertStepIwahoriBaseChange
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.SymplecticMatrixFacts

def StandardAlternatingMatrix (R : Type) [CommRing R] : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![-1, 0]]

theorem transpose_mul_alternating_mul_eq_det_smul {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : Aᵀ * StandardAlternatingMatrix R * A = A.det • StandardAlternatingMatrix R := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [StandardAlternatingMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.vecMul, dotProduct] <;> ring

theorem symJ {R : Type} [CommRing R] (Y : Matrix (Fin 2) (Fin 2) R) (h2 : Y * Y = 1) (hd : Y.det = -1) :
    (StandardAlternatingMatrix R * Y).IsSymm := by
  have e00 := congrFun (congrFun h2 0) 0
  have e01 := congrFun (congrFun h2 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
  rw [Matrix.det_fin_two] at hd
  have ht : Y 1 1 + Y 0 0 = 0 := by linear_combination (-Y 1 1) * e00 + Y 0 0 * hd + Y 1 0 * e01
  ext i j; fin_cases i <;> fin_cases j <;> simp [StandardAlternatingMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
    first | linear_combination ht | linear_combination -ht | ring

theorem det_standardAlternatingMatrix (R : Type) [CommRing R] : (StandardAlternatingMatrix R).det = 1 := by simp [StandardAlternatingMatrix, Matrix.det_fin_two]

theorem sub_one_sq_eq_zero_of_upper_unitriangular {R : Type} [CommRing R] (U : Matrix (Fin 2) (Fin 2) R) (h0 : U 1 0 = 0) (h1 : U 0 0 = 1) (h2 : U 1 1 = 1) :
    (U - 1) ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, h2, Matrix.one_apply]

end DeRhamReciprocity.F.SymplecticMatrixFacts
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.DualTateModulePairing
open DeRhamReciprocity.F.SymplecticMatrixFacts

variable {p : ℕ} [Fact p.Prime]

def ps (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Ql p := (algebraMap ℚ_[p] (Ql p)).comp PadicInt.Coe.ringHom

theorem gen_dual_val₂ (ρ : Rep 2 ℤ_[p]) (g : G) : (gen (EllipticTateModule.du ρ) g).val = (((ρ g)⁻¹.val)ᵀ).map (ps p) := by
  ext i j; rfl

theorem eps_ps (g : G) : eps p g = ps p ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := rfl

theorem det_dual_mul_det (ρ : Rep 2 ℤ_[p]) (g : G) : (gen (EllipticTateModule.du ρ) g).val.det * ps p (ρ g).val.det = 1 := by
  rw [gen_dual_val₂, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose, ← map_mul, ← Matrix.det_mul,
    Units.inv_mul, Matrix.det_one, map_one]

theorem gen_mul {r : Rep 2 (Ol p)} {H : Subgroup G} (h : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (gen r (a * b)).val = (gen r a).val * (gen r b).val := by
  simp only [gen, h a ha b hb, map_mul, Units.val_mul]

theorem one_of {r : Rep 2 (Ol p)} {H : Subgroup G} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  simpa using this

theorem du_eq_one_of_eq_one {ρ : Rep 2 ℤ_[p]} {g : G} (h : ρ g = 1) : EllipticTateModule.du ρ g = 1 := by
  ext i j
  simp only [EllipticTateModule.du, h]
  simp [Matrix.one_apply]

theorem polarised_dual_tateModule {M : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[p]} (o : EllipticTateModule.IsEllipticCurveOver (PolarisedDeformation.kp M) W)
    (t : EllipticTateModule.Tate (PolarisedDeformation.kp M) W e ρ) (hk : PolarisedDeformation.kp M ≤ M) : DeRhamReciprocity.IsSymmetricallyPolarised M 1 (EllipticTateModule.du ρ) := by
  have X := EllipticTateModule.L.existenceProperty (PolarisedDeformation.kp M) W o
  have hr : IsRep (Gal (PolarisedDeformation.kp M)) (EllipticTateModule.du ρ) := ((X.2.2.2.2 p).2 e ρ t).2.1
  have hh := hr.1
  have hd := EllipticTateModule.L.tateDeterminantCyclotomic_holds p (PolarisedDeformation.kp M) W e ρ o t
  have dk : ∀ g ∈ Gal (PolarisedDeformation.kp M), (gen (EllipticTateModule.du ρ) g).val.det * eps p g = 1 := fun g hg => by
    rw [eps_ps, ← hd g hg]; exact det_dual_mul_det ρ g
  intro c hc
  have cK : c ∈ Gal (PolarisedDeformation.kp M) := PolarisedDeformation.hu.conj_mem hc
  have c2 : c * c = 1 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc
  have Y2 : (gen (EllipticTateModule.du ρ) c).val * (gen (EllipticTateModule.du ρ) c).val = 1 := by
    rw [← gen_mul hh cK cK, c2]; simp [gen, one_of hh]
  have Yd : (gen (EllipticTateModule.du ρ) c).val.det = -1 := by
    have := dk c cK; rw [AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc] at this; linear_combination -this
  refine ⟨StandardAlternatingMatrix (Ql p) * (gen (EllipticTateModule.du ρ) c).val, symJ _ Y2 Yd, by rw [Matrix.det_mul, det_standardAlternatingMatrix, Yd]; norm_num, fun g hg => ?_⟩
  have gK : g ∈ Gal (PolarisedDeformation.kp M) := Gal_anti hk hg
  have e1 : (gen (EllipticTateModule.du ρ) (c * g * c)).val = (gen (EllipticTateModule.du ρ) c).val * (gen (EllipticTateModule.du ρ) g).val * (gen (EllipticTateModule.du ρ) c).val := by
    rw [gen_mul hh (mul_mem cK gK) cK, gen_mul hh cK gK]
  rw [e1]
  have key : ((gen (EllipticTateModule.du ρ) g).val)ᵀ * (StandardAlternatingMatrix (Ql p) * (gen (EllipticTateModule.du ρ) c).val) *
      ((gen (EllipticTateModule.du ρ) c).val * (gen (EllipticTateModule.du ρ) g).val * (gen (EllipticTateModule.du ρ) c).val) =
      (gen (EllipticTateModule.du ρ) g).val.det • (StandardAlternatingMatrix (Ql p) * (gen (EllipticTateModule.du ρ) c).val) := by
    rw [show ((gen (EllipticTateModule.du ρ) g).val)ᵀ * (StandardAlternatingMatrix (Ql p) * (gen (EllipticTateModule.du ρ) c).val) *
      ((gen (EllipticTateModule.du ρ) c).val * (gen (EllipticTateModule.du ρ) g).val * (gen (EllipticTateModule.du ρ) c).val) =
      ((gen (EllipticTateModule.du ρ) g).val)ᵀ * StandardAlternatingMatrix (Ql p) * ((gen (EllipticTateModule.du ρ) c).val * (gen (EllipticTateModule.du ρ) c).val) *
        (gen (EllipticTateModule.du ρ) g).val * (gen (EllipticTateModule.du ρ) c).val by simp only [Matrix.mul_assoc],
      Y2, Matrix.mul_one, transpose_mul_alternating_mul_eq_det_smul, Matrix.smul_mul]
  rw [key, smul_smul]
  have dg := dk g gK
  norm_num
  rw [mul_comm, dg, one_smul]

end DeRhamReciprocity.F.DualTateModulePairing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.F.DualTateUnipotence
open DeRhamReciprocity.F.SymplecticMatrixFacts DeRhamReciprocity.F.DualTateModulePairing

variable {p : ℕ} [Fact p.Prime]

theorem ps_inj : Function.Injective (ps p) := fun _ _ h => PadicInt.ext ((algebraMap ℚ_[p] (Ql p)).injective h)

theorem eq_one_of_dual_eq_one {ρ : Rep 2 ℤ_[p]} {g : G} (h : EllipticTateModule.du ρ g = 1) : ρ g = 1 := by
  have h1 : (gen (EllipticTateModule.du ρ) g).val = 1 := by simp [gen, h]
  rw [gen_dual_val₂] at h1
  have h2 : (ρ g)⁻¹.val = 1 := by
    ext i j
    have := congrFun (congrFun h1 j) i
    simp only [Matrix.map_apply, Matrix.transpose_apply] at this
    apply ps_inj
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have : (ρ g)⁻¹ = 1 := Units.ext h2
  simpa using this

theorem uni_of {A X : GL (Fin 2) ℤ_[p]} (h0 : (X * A * X⁻¹).val 1 0 = 0) (h1 : (X * A * X⁻¹).val 0 0 = 1)
    (h2 : (X * A * X⁻¹).val 1 1 = 1) : (A⁻¹.val - 1) ^ 2 = 0 := by
  have hU := sub_one_sq_eq_zero_of_upper_unitriangular _ h0 h1 h2
  have hA : (A.val - 1) ^ 2 = 0 := by
    have e : A.val - 1 = X⁻¹.val * ((X * A * X⁻¹).val - 1) * X.val := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e, sq, show X⁻¹.val * ((X * A * X⁻¹).val - 1) * X.val * (X⁻¹.val * ((X * A * X⁻¹).val - 1) * X.val) =
      X⁻¹.val * (((X * A * X⁻¹).val - 1) * (X.val * X⁻¹.val) * ((X * A * X⁻¹).val - 1)) * X.val by
        simp only [Matrix.mul_assoc], ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one, ← sq, hU]
    simp
  have l : A⁻¹.val - 1 = A⁻¹.val * (1 - A.val) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have r : A⁻¹.val - 1 = (1 - A.val) * A⁻¹.val := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [sq]
  nth_rw 1 [l]; rw [r]
  rw [show A⁻¹.val * (1 - A.val) * ((1 - A.val) * A⁻¹.val) = A⁻¹.val * ((A.val - 1) ^ 2) * A⁻¹.val by
    rw [sq]; noncomm_ring, hA]
  simp

theorem gen_uni {ρ : Rep 2 ℤ_[p]} {g : G} (h : ((ρ g)⁻¹.val - 1) ^ 2 = 0) : ((gen (EllipticTateModule.du ρ) g).val - 1) ^ 2 = 0 := by
  have e : (gen (EllipticTateModule.du ρ) g).val - 1 = (ps p).mapMatrix (((ρ g)⁻¹.val - 1)ᵀ) := by
    rw [gen_dual_val₂, Matrix.transpose_sub, map_sub, Matrix.transpose_one, map_one]; rfl
  rw [e, ← map_pow, ← Matrix.transpose_pow, h]
  simp

end DeRhamReciprocity.F.DualTateUnipotence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.F.MultiplicativeReductionTate
open DeRhamReciprocity.F.SymplecticMatrixFacts DeRhamReciprocity.F.DualTateModulePairing DeRhamReciprocity.F.DualTateUnipotence

variable {p : ℕ} [Fact p.Prime]

theorem mult {M : Fld} {W : WeierstrassCurve Qb} (hM : PolarisedDeformation.Fd M) (o : EllipticTateModule.IsEllipticCurveOver (PolarisedDeformation.kp M) W) {e}
    {ρ : Rep 2 ℤ_[p]} (t : EllipticTateModule.Tate (PolarisedDeformation.kp M) W e ρ) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P)
    (hj : ¬ TotallyRealModularity.IsJIntegralAt W P) : DeRhamReciprocity.F.InertiaImageInfinite M P (EllipticTateModule.du ρ) ∧ ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ g ∈ Ine P ⊓ Gal M ⊓ Gal N, ((gen (EllipticTateModule.du ρ) g).val - 1) ^ 2 = 0 := by
  haveI := o.fd
  haveI : NumberField (PolarisedDeformation.kp M) := { to_charZero := inferInstance, to_finiteDimensional := o.fd }
  let Wk : WeierstrassCurve (PolarisedDeformation.kp M) := ⟨⟨W.a₁, o.a₁⟩, ⟨W.a₂, o.a₂⟩, ⟨W.a₃, o.a₃⟩, ⟨W.a₄, o.a₄⟩, ⟨W.a₆, o.a₆⟩⟩
  have hW : Wk.map (algebraMap (PolarisedDeformation.kp M) Qb) = W := by ext <;> rfl
  haveI : Wk.IsElliptic := ⟨isUnit_iff_ne_zero.2 fun h => o.ne (by rw [← hW, WeierstrassCurve.map_Δ, h, map_zero])⟩
  have nj : ¬ TotallyRealModularity.IsJIntegralAt₂ Wk (TotallyRealModularity.pl (PolarisedDeformation.kp M) P hP) := fun h => hj (hW ▸ TotallyRealModularity.ConstantTraceCosets.jIntegralAtPrime_of_jIntegral Wk _ h rfl)
  obtain ⟨δ, -, ⟨N, fN, hN⟩, -, -, hT⟩ := TotallyRealModularity.mulZ (PolarisedDeformation.kp M) Wk P hP nj
  obtain ⟨⟨X, hX⟩, hne⟩ := hT p e ρ hp t
  have kM : PolarisedDeformation.kp M ≤ M := inf_le_left
  refine ⟨fun N' fN' => ?_, N, fN, fun g hg => ?_⟩
  · obtain ⟨g, hg, hg1⟩ := hne (M ⊔ N') (le_trans kM le_sup_left) (fd_sup hM.1.fd fN')
    rw [Subgroup.mem_inf, mem_Gal_sup] at hg
    exact ⟨g, ⟨⟨hg.1, hg.2.1⟩, hg.2.2⟩, fun h => hg1 (eq_one_of_dual_eq_one h)⟩
  · obtain ⟨⟨gI, gM⟩, gN⟩ := hg
    have gl : g ∈ loc (PolarisedDeformation.kp M) P := ⟨Ideal.inertia_le_stabilizer P gI, Gal_anti kM gM⟩
    have d1 : δ g = 1 := hN g ⟨gl, gN⟩
    have z1 : EllipticTateModule.ez p g = 1 := TotallyRealModularity.FrobeniusRootsBaseChange.cyclotomicCharacter_inertia_eq_one hP hp gI
    obtain ⟨a, b, c⟩ := hX g gl
    exact gen_uni (uni_of a (by rw [b, d1, z1]; simp) (by rw [c, d1]; simp))

end DeRhamReciprocity.F.MultiplicativeReductionTate
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.TateModuleStatements

theorem tateModuleShapePairing_holds : TateModuleShapePairing := by
  intro p _ M W hM o
  obtain ⟨e, ρ, t⟩ := ((EllipticTateModule.L.existenceProperty (PolarisedDeformation.kp M) W o).2.2.2.2 p).1
  have hr := (((EllipticTateModule.L.existenceProperty (PolarisedDeformation.kp M) W o).2.2.2.2 p).2 e ρ t).2.1
  refine ⟨EllipticTateModule.du ρ, ⟨e, ρ, t, rfl⟩, hr, DeRhamReciprocity.F.DualTateModulePairing.polarised_dual_tateModule o t inf_le_left, fun P hP hp =>
    ⟨fun ⟨a, ha⟩ g hg => ?_, fun hj => DeRhamReciprocity.F.MultiplicativeReductionTate.mult hM o t hP hp hj⟩⟩
  exact DeRhamReciprocity.F.DualTateModulePairing.du_eq_one_of_eq_one ((EllipticTateModule.L.tateModuleGoodReduction₂ p (PolarisedDeformation.kp M) W e ρ P a o t hP ha hp).1 g hg)

end DeRhamReciprocity.F.TateModuleStatements

end
end
section

namespace DeRhamReciprocity.F.CayleyHamiltonRationalContra

theorem cayley2 {K : Type*} [Field K] (C : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) (hv : v ≠ 0) (μ : K)
    (h : C.mulVec v = μ • v) : μ ^ 2 - C.trace * μ + C.det = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  have e0 : (μ ^ 2 - (C 0 0 + C 1 1) * μ + (C 0 0 * C 1 1 - C 0 1 * C 1 0)) * v 0 = 0 := by
    linear_combination -(μ - C 1 1) * h0 - C 0 1 * h1
  have e1 : (μ ^ 2 - (C 0 0 + C 1 1) * μ + (C 0 0 * C 1 1 - C 0 1 * C 1 0)) * v 1 = 0 := by
    linear_combination -(μ - C 0 0) * h1 - C 1 0 * h0
  by_contra hne
  apply hv
  funext i
  fin_cases i
  · exact (mul_eq_zero.1 e0).resolve_left hne
  · exact (mul_eq_zero.1 e1).resolve_left hne

theorem rat_contra (q : ℕ) (hq : 2 ≤ q) (k a : ℤ) (h : ((q : ℚ) ^ k) ^ 2 - a * (q : ℚ) ^ k + q = 0)
    (hb : a ^ 2 ≤ 4 * (q : ℤ)) : False := by
  have q0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  set x : ℚ := (q : ℚ) ^ k with hx
  have x0 : 0 < x := zpow_pos q0 k
  have hb' : (a : ℚ) ^ 2 ≤ 4 * q := by exact_mod_cast hb
  have sq0 : (x ^ 2 - q) ^ 2 ≤ 0 := by
    have e : (x ^ 2 - q) ^ 2 = x ^ 2 * ((a : ℚ) ^ 2 - 4 * q) := by
      linear_combination (x ^ 2 + q + (a : ℚ) * x) * h
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith)
  have hx2 : x ^ 2 = q := by nlinarith [sq_nonneg (x ^ 2 - q)]
  have e2 : (q : ℚ) ^ (2 * k) = (q : ℚ) ^ (1 : ℤ) := by
    rw [zpow_one, mul_comm, zpow_mul, zpow_ofNat]
    exact hx2
  have q1 : (q : ℚ) ≠ 1 := by
    have : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
    exact ne_of_gt this
  have := zpow_right_injective₀ q0 q1 e2
  omega

end DeRhamReciprocity.F.CayleyHamiltonRationalContra
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.TateModuleEigenvaluesUp
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.TateLineCharacters

theorem gen_dual_val_eq_transpose {p : ℕ} [Fact p.Prime] (ρ : Rep 2 ℤ_[p]) (g : G) :
    (gen (EllipticTateModule.du ρ) g).val =
      (((ρ g)⁻¹ : GL (Fin 2) ℤ_[p]).val.map ((algebraMap (Ol p) (Ql p)).comp (EllipticTateModule.zO p)))ᵀ := by
  ext i j; rfl

theorem definedOver_of_le {k N : Fld} {W : WeierstrassCurve Qb} (h : EllipticTateModule.IsEllipticCurveOver k W) (hle : k ≤ N) (hN : FiniteDimensional ℚ N) :
    EllipticTateModule.IsEllipticCurveOver N W :=
  ⟨hN, hle h.a₁, hle h.a₂, hle h.a₃, hle h.a₄, hle h.a₆, h.ne⟩

theorem tate_up {p : ℕ} [Fact p.Prime] {k N : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W}
    {ρ : Rep 2 ℤ_[p]} (h : EllipticTateModule.Tate k W e ρ) (hle : k ≤ N) : EllipticTateModule.Tate N W e ρ :=
  ⟨h.1, fun g hg => h.2 g (DeRhamReciprocity.N.TateModuleNonzeroMonodromy.gal_anti hle hg)⟩

theorem eig_inv {p : ℕ} [Fact p.Prime] (ρ : Rep 2 ℤ_[p]) (g : G) (v : Fin 2 → Ql p) (lam : (Ql p)ˣ)
    (h : (gen (EllipticTateModule.du ρ) g).val *ᵥ v = (lam : Ql p) • v) :
    ((ρ g).val.map ((algebraMap (Ol p) (Ql p)).comp (EllipticTateModule.zO p)))ᵀ *ᵥ v = ((lam⁻¹ : (Ql p)ˣ) : Ql p) • v := by
  set ψ := (algebraMap (Ol p) (Ql p)).comp (EllipticTateModule.zO p)
  have hBB : (((ρ g)⁻¹ : GL (Fin 2) ℤ_[p]).val.map ψ) * ((ρ g).val.map ψ) = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, Units.inv_mul, map_one]
  rw [gen_dual_val_eq_transpose] at h
  have e : ((ρ g).val.map ψ)ᵀ *ᵥ ((((ρ g)⁻¹ : GL (Fin 2) ℤ_[p]).val.map ψ)ᵀ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hBB, Matrix.transpose_one, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  calc _ = ((lam⁻¹ : (Ql p)ˣ) : Ql p) • ((lam : Ql p) • (((ρ g).val.map ψ)ᵀ *ᵥ v)) := by
          rw [smul_smul, Units.inv_mul, one_smul]
    _ = _ := by rw [e]

end DeRhamReciprocity.F.TateModuleEigenvaluesUp
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.CyclotomicLineCharacter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.TateLineCharacters

theorem cyclotomicPowerNotLineCharacter_holds : CyclotomicPowerNotLineCharacter := by
  intro tX tG gB tD p _ M W E v χ L a N hN hle hχ
  obtain ⟨e, ρ, hT, rfl⟩ := L.tm
  obtain ⟨B, hB⟩ := (gB (kp M) W L.ovr).1
  obtain ⟨Q, hQ, hQB, hpQ⟩ := SemistableCompatibility.SplitPlaceExistence.ex_off N hN B p (Fact.out)
  obtain ⟨a₀, h₀⟩ := hB Q hQ hQB
  have ovN := TateModuleEigenvaluesUp.definedOver_of_le L.ovr hle hN
  have tN := TateModuleEigenvaluesUp.tate_up hT hle
  obtain ⟨a', h'⟩ := (((gB (kp M) W L.ovr).2 Q a₀ hQ h₀).2.2.2 N hle hN).1
  have hb := ((gB N W ovN).2 Q a' hQ h').2.2.1
  have hfr := (tG p N W e ρ Q a' ovN tN hQ h' hpQ).2
  have : NumberField N := @NumberField.mk _ _ inferInstance hN
  have := hQ
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob N Q
  obtain ⟨htr, hdet, -⟩ := hfr φ hφ
  have hcyc := tD p N W e ρ ovN tN φ hφ.1
  have hφk : φ ∈ Gal (kp M) := DeRhamReciprocity.N.TateModuleNonzeroMonodromy.gal_anti hle hφ.1
  have heig := TateModuleEigenvaluesUp.eig_inv ρ φ v (χ φ) (L.eig φ hφk)
  have hc := CayleyHamiltonRationalContra.cayley2 _ v L.ne _ heig
  rw [Matrix.trace_transpose, Matrix.det_transpose] at hc
  set ψ := (algebraMap (Ol p) (Ql p)).comp (EllipticTateModule.zO p) with hψ
  have htrB : ((ρ φ).val.map ψ).trace = (a' : Ql p) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply]
    rw [← map_sum, show ∑ i, (ρ φ).val i i = (a' : ℤ_[p]) from htr, map_intCast]
  have hdetB : ((ρ φ).val.map ψ).det = (EllipticTateModule.normOfPlaceUnder N Q : Ql p) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_natCast]
  have heps : DworkFamily.St.eps p φ = (EllipticTateModule.normOfPlaceUnder N Q : Ql p) := by
    unfold DworkFamily.St.eps
    rw [← hcyc, hdet]
    simp
  have hχφ : ((χ φ : (Ql p)ˣ) : Ql p) = (EllipticTateModule.normOfPlaceUnder N Q : Ql p) ^ a := by rw [hχ φ hφ.1, heps]
  rw [htrB, hdetB, Units.val_inv_eq_inv_val, hχφ, ← zpow_neg] at hc
  have hq := (GaloisComparison.two_le_residueCard₄ hN hQ : 2 ≤ EllipticTateModule.normOfPlaceUnder N Q)
  refine CayleyHamiltonRationalContra.rat_contra (EllipticTateModule.normOfPlaceUnder N Q) hq (-a) a' ?_ hb
  have : ((((EllipticTateModule.normOfPlaceUnder N Q : ℚ) ^ (-a)) ^ 2 - a' * (EllipticTateModule.normOfPlaceUnder N Q : ℚ) ^ (-a) + (EllipticTateModule.normOfPlaceUnder N Q : ℚ) : ℚ) : Ql p) = 0 := by
    push_cast
    exact hc
  exact_mod_cast this

end DeRhamReciprocity.F.CyclotomicLineCharacter
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.TateModuleStatements

theorem tateModuleStronglyIrreducible_of_chr (hC : DeRhamReciprocity.F.TateLineCharacters.ChrEps) (hH : RegularReciprocity.Hodge) : TateModuleStronglyIrreducible :=
  DeRhamReciprocity.F.TateStrongIrreducibility.tateModuleStronglyIrreducible_of hC DeRhamReciprocity.F.CyclotomicLineCharacter.cyclotomicPowerNotLineCharacter_holds hH EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.L.goodReductionBasics₂ EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.L.ordinaryUnramifiedQuotient_holds

end DeRhamReciprocity.F.TateModuleStatements

end
end
section

namespace DeRhamReciprocity.F.ElementaryNilpotentMembership

variable {F : Type*} [Field F]

theorem upD (a : F) (X : Matrix (Fin 2) (Fin 2) F) (hX : X.trace = 0) :
    !![1, a; 0, 1] * X * !![1, -a; 0, 1] - X =
      !![a * X 1 0, -2 * a * X 0 0 - a ^ 2 * X 1 0; 0, -(a * X 1 0)] := by
  have h11 : X 1 1 = - X 0 0 := by
    rw [Matrix.trace_fin_two] at hX; linear_combination hX
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h11] <;> ring

theorem loD (b : F) (X : Matrix (Fin 2) (Fin 2) F) (hX : X.trace = 0) :
    !![1, 0; b, 1] * X * !![1, 0; -b, 1] - X =
      !![-(b * X 0 1), 0; 2 * b * X 0 0 - b ^ 2 * X 0 1, b * X 0 1] := by
  have h11 : X 1 1 = - X 0 0 := by
    rw [Matrix.trace_fin_two] at hX; linear_combination hX
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h11] <;> ring

section
variable {a b : F} (W : Submodule F (Matrix (Fin 2) (Fin 2) F)) (htr : ∀ X ∈ W, X.trace = 0)
  (hA : ∀ X ∈ W, !![1, a; 0, 1] * X * !![1, -a; 0, 1] ∈ W)
  (hB : ∀ X ∈ W, !![1, 0; b, 1] * X * !![1, 0; -b, 1] ∈ W)
include htr hA hB

theorem dA {X : Matrix (Fin 2) (Fin 2) F} (hX : X ∈ W) :
    !![a * X 1 0, -2 * a * X 0 0 - a ^ 2 * X 1 0; 0, -(a * X 1 0)] ∈ W := by
  rw [← upD a X (htr X hX)]; exact W.sub_mem (hA X hX) hX

theorem dB {X : Matrix (Fin 2) (Fin 2) F} (hX : X ∈ W) :
    !![-(b * X 0 1), 0; 2 * b * X 0 0 - b ^ 2 * X 0 1, b * X 0 1] ∈ W := by
  rw [← loD b X (htr X hX)]; exact W.sub_mem (hB X hX) hX

theorem eUz (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) {X : Matrix (Fin 2) (Fin 2) F} (hX : X ∈ W) (hz : X 1 0 ≠ 0) :
    !![0, 1; 0, 0] ∈ W := by
  have h1 := dA W htr hA hB (dA W htr hA hB hX)
  have e : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) F) = (-2 * a * (a * X 1 0))⁻¹ •
      !![a * (0 : F), -2 * a * (a * X 1 0) - a ^ 2 * 0; 0, -(a * 0)] := by
    have : -2 * a * (a * X 1 0) ≠ 0 := by
      have : (-2 : F) ≠ 0 := neg_ne_zero.mpr h2
      exact mul_ne_zero (mul_ne_zero this ha) (mul_ne_zero ha hz)
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
  rw [e]; apply W.smul_mem; simpa using h1

theorem eUx (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) {X : Matrix (Fin 2) (Fin 2) F} (hX : X ∈ W) (hz : X 1 0 = 0)
    (hx : X 0 0 ≠ 0) : !![0, 1; 0, 0] ∈ W := by
  have h1 := dA W htr hA hB hX
  have e : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) F) = (-2 * a * X 0 0)⁻¹ •
      !![a * X 1 0, -2 * a * X 0 0 - a ^ 2 * X 1 0; 0, -(a * X 1 0)] := by
    have : -2 * a * X 0 0 ≠ 0 := by
      have : (-2 : F) ≠ 0 := neg_ne_zero.mpr h2
      exact mul_ne_zero (mul_ne_zero this ha) hx
    ext i j; fin_cases i <;> fin_cases j <;> simp [hz] <;> field_simp
  rw [e]; exact W.smul_mem _ h1

theorem eLy (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) {X : Matrix (Fin 2) (Fin 2) F} (hX : X ∈ W) (hy : X 0 1 ≠ 0) :
    !![0, 0; 1, 0] ∈ W := by
  have h1 := dB W htr hA hB (dB W htr hA hB hX)
  have e : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) F) = (2 * b * (-(b * X 0 1)))⁻¹ •
      !![-(b * (0 : F)), 0; 2 * b * (-(b * X 0 1)) - b ^ 2 * 0, b * 0] := by
    have : 2 * b * (-(b * X 0 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2 hb) (neg_ne_zero.mpr (mul_ne_zero hb hy))
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
  rw [e]; apply W.smul_mem; simpa using h1

end
end DeRhamReciprocity.F.ElementaryNilpotentMembership
end
section

namespace DeRhamReciprocity.F.UnipotentGenerationTransport
open DeRhamReciprocity.F.ElementaryNilpotentMembership

variable {F : Type*} [Field F]

theorem core (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (W : Submodule F (Matrix (Fin 2) (Fin 2) F)) (htr : ∀ X ∈ W, X.trace = 0)
    (hA : ∀ X ∈ W, !![1, a; 0, 1] * X * !![1, -a; 0, 1] ∈ W)
    (hB : ∀ X ∈ W, !![1, 0; b, 1] * X * !![1, 0; -b, 1] ∈ W) :
    W = ⊥ ∨ ∀ Y : Matrix (Fin 2) (Fin 2) F, Y.trace = 0 → Y ∈ W := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have e12 : !![0, 1; 0, 0] ∈ W := by
    by_cases hz : X 1 0 = 0
    · by_cases hx : X 0 0 = 0
      · have hy : X 0 1 ≠ 0 := by
          intro hy; apply hX0
          have h11 : X 1 1 = - X 0 0 := by
            have := htr X hX; rw [Matrix.trace_fin_two] at this; linear_combination this
          ext i j; fin_cases i <;> fin_cases j <;> simp [hz, hx, hy, h11]
        have e21 := eLy W htr hA hB h2 hb hX hy
        exact eUz W htr hA hB h2 ha e21 (by simp)
      · exact eUx W htr hA hB h2 ha hX hz hx
    · exact eUz W htr hA hB h2 ha hX hz
  have e21 := eLy W htr hA hB h2 hb e12 (by simp)
  have hh : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) F) ∈ W := by
    have h1 := dA W htr hA hB e21
    have e : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) F) =
        a⁻¹ • (!![a * (1 : F), -2 * a * 0 - a ^ 2 * 1; 0, -(a * 1)] + a ^ 2 • !![0, 1; 0, 0]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
    rw [e]; refine W.smul_mem _ (W.add_mem ?_ (W.smul_mem _ e12)); simpa using h1
  intro Y hY
  have h11 : Y 1 1 = - Y 0 0 := by rw [Matrix.trace_fin_two] at hY; linear_combination hY
  have e : Y = Y 0 0 • !![1, 0; 0, -1] + Y 0 1 • !![0, 1; 0, 0] + Y 1 0 • !![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h11]
  rw [e]; exact W.add_mem (W.add_mem (W.smul_mem _ hh) (W.smul_mem _ e12)) (W.smul_mem _ e21)

theorem transport (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (W : Submodule F (Matrix (Fin 2) (Fin 2) F)) (htr : ∀ X ∈ W, X.trace = 0)
    (P n m : Matrix (Fin 2) (Fin 2) F) (hP : IsUnit P.det)
    (hn : ∀ X ∈ W, (1 + n) * X * (1 - n) ∈ W) (hm : ∀ X ∈ W, (1 + m) * X * (1 - m) ∈ W)
    (hn0 : P⁻¹ * n * P = !![0, a; 0, 0]) (hm0 : P⁻¹ * m * P = !![0, 0; b, 0]) :
    W = ⊥ ∨ ∀ Y : Matrix (Fin 2) (Fin 2) F, Y.trace = 0 → Y ∈ W := by
  let W' := W.comap ((LinearMap.mulLeft F P).comp (LinearMap.mulRight F P⁻¹))
  have mem : ∀ X, X ∈ W' ↔ P * (X * P⁻¹) ∈ W := fun X => Iff.rfl
  have back : ∀ Y : Matrix (Fin 2) (Fin 2) F, P * (P⁻¹ * Y * P * P⁻¹) = Y := by
    intro Y; simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv_cancel_left _ _ hP]
  have stab : ∀ k : Matrix (Fin 2) (Fin 2) F, (∀ X ∈ W, (1 + k) * X * (1 - k) ∈ W) →
      ∀ X ∈ W', (1 + P⁻¹ * k * P) * X * (1 - P⁻¹ * k * P) ∈ W' := by
    intro k hk X hX
    have hL : P * (1 + P⁻¹ * k * P) = (1 + k) * P := by
      simp [mul_add, add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP]
    have hR : (1 - P⁻¹ * k * P) * P⁻¹ = P⁻¹ * (1 - k) := by
      simp [mul_sub, sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP]
    rw [mem] at hX ⊢
    have : P * ((1 + P⁻¹ * k * P) * X * (1 - P⁻¹ * k * P) * P⁻¹) = (1 + k) * (P * (X * P⁻¹)) * (1 - k) := by
      calc P * ((1 + P⁻¹ * k * P) * X * (1 - P⁻¹ * k * P) * P⁻¹)
          = (P * (1 + P⁻¹ * k * P)) * X * ((1 - P⁻¹ * k * P) * P⁻¹) := by simp only [Matrix.mul_assoc]
        _ = ((1 + k) * P) * X * (P⁻¹ * (1 - k)) := by rw [hL, hR]
        _ = (1 + k) * (P * (X * P⁻¹)) * (1 - k) := by simp only [Matrix.mul_assoc]
    rw [this]; exact hk _ hX
  have hA : ∀ X ∈ W', !![1, a; 0, 1] * X * !![1, -a; 0, 1] ∈ W' := by
    have e1 : (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) F) = 1 + P⁻¹ * n * P := by
      rw [hn0]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have e2 : (!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) F) = 1 - P⁻¹ * n * P := by
      rw [hn0]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [e1, e2]; exact stab n hn
  have hB : ∀ X ∈ W', !![1, 0; b, 1] * X * !![1, 0; -b, 1] ∈ W' := by
    have e1 : (!![1, 0; b, 1] : Matrix (Fin 2) (Fin 2) F) = 1 + P⁻¹ * m * P := by
      rw [hm0]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have e2 : (!![1, 0; -b, 1] : Matrix (Fin 2) (Fin 2) F) = 1 - P⁻¹ * m * P := by
      rw [hm0]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [e1, e2]; exact stab m hm
  have htr' : ∀ X ∈ W', X.trace = 0 := by
    intro X hX
    have h := htr _ ((mem X).1 hX)
    rwa [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one] at h
  rcases core h2 ha hb W' htr' hA hB with h | h
  · left
    rw [Submodule.eq_bot_iff] at h ⊢
    intro X hX
    have : P⁻¹ * X * P ∈ W' := by rw [mem, back]; exact hX
    rw [← back X, h _ this]; simp
  · right
    intro Y hY
    have : P⁻¹ * Y * P ∈ W' := h _ (by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
      exact hY)
    rw [mem, back] at this; exact this

end DeRhamReciprocity.F.UnipotentGenerationTransport
end
section

namespace DeRhamReciprocity.F.UnipotentSpanDeterminant
open Matrix

variable {F : Type*} [Field F]

theorem nfUp (P n : Matrix (Fin 2) (Fin 2) F) (hP : IsUnit P.det) (hsq : n * n = 0) (hn : n ≠ 0)
    (hk : n *ᵥ P.col 0 = 0) : ∃ a : F, a ≠ 0 ∧ P⁻¹ * n * P = !![0, a; 0, 0] := by
  set n0 := P⁻¹ * n * P with hn0
  have hcol : n0 *ᵥ Pi.single 0 1 = 0 := by
    rw [hn0, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hk, Matrix.mulVec_zero]
  rw [Matrix.mulVec_single_one] at hcol
  have h00 : n0 0 0 = 0 := by simpa using congrFun hcol 0
  have h10 : n0 1 0 = 0 := by simpa using congrFun hcol 1
  have hnn : n * (n * P) = 0 := by rw [← Matrix.mul_assoc, hsq, Matrix.zero_mul]
  have hsq0 : n0 * n0 = 0 := by
    rw [hn0]; simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP, hnn]
  have h11 : n0 1 1 = 0 := by
    have := congrFun (congrFun hsq0 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10] at this
    exact this
  refine ⟨n0 0 1, ?_, ?_⟩
  · intro ha; apply hn
    have hz : n0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, ha]
    have : n = P * n0 * P⁻¹ := by
      rw [hn0]; simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP, Matrix.mul_nonsing_inv _ hP]
    rw [this, hz]; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]

theorem nfLo (P n : Matrix (Fin 2) (Fin 2) F) (hP : IsUnit P.det) (hsq : n * n = 0) (hn : n ≠ 0)
    (hk : n *ᵥ P.col 1 = 0) : ∃ b : F, b ≠ 0 ∧ P⁻¹ * n * P = !![0, 0; b, 0] := by
  set n0 := P⁻¹ * n * P with hn0
  have hcol : n0 *ᵥ Pi.single 1 1 = 0 := by
    rw [hn0, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hk, Matrix.mulVec_zero]
  rw [Matrix.mulVec_single_one] at hcol
  have h01 : n0 0 1 = 0 := by simpa using congrFun hcol 0
  have h11 : n0 1 1 = 0 := by simpa using congrFun hcol 1
  have hnn : n * (n * P) = 0 := by rw [← Matrix.mul_assoc, hsq, Matrix.zero_mul]
  have hsq0 : n0 * n0 = 0 := by
    rw [hn0]; simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP, hnn]
  have h00 : n0 0 0 = 0 := by
    have := congrFun (congrFun hsq0 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01] at this
    exact this
  refine ⟨n0 1 0, ?_, ?_⟩
  · intro hb; apply hn
    have hz : n0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, hb]
    have : n = P * n0 * P⁻¹ := by
      rw [hn0]; simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP, Matrix.mul_nonsing_inv _ hP]
    rw [this, hz]; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h11]

theorem memSpan {v w : Fin 2 → F} (hv : v ≠ 0) (h : v 0 * w 1 - w 0 * v 1 = 0) : w ∈ Submodule.span F {v} := by
  rw [Submodule.mem_span_singleton]
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; ext i; fin_cases i <;> simp [h0, h1]
    refine ⟨w 1 / v 1, ?_⟩
    ext i; fin_cases i
    · simp [h0] at h ⊢; rcases h with h | h <;> simp_all
    · simp; field_simp
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linear_combination -h

theorem outSpan {v : Fin 2 → F} (hv : v ≠ 0) : ∃ w : Fin 2 → F, v 0 * w 1 - w 0 * v 1 ≠ 0 := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; ext i; fin_cases i <;> simp [h0, h1]
    exact ⟨![1, 0], by simpa using h1⟩
  · exact ⟨![0, 1], by simpa using h0⟩

theorem spanDet {v w : Fin 2 → F} (h : w ∈ Submodule.span F {v}) : v 0 * w 1 - w 0 * v 1 = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  simp; ring

end DeRhamReciprocity.F.UnipotentSpanDeterminant
end
section

namespace DeRhamReciprocity.F.SpecialLinearFromUnipotents
open Matrix

variable {F : Type*} [Field F]

theorem eq_bot_or_sl2_le (h2 : (2 : F) ≠ 0) (W : Submodule F (Matrix (Fin 2) (Fin 2) F)) (htr : ∀ X ∈ W, X.trace = 0)
    (n m : Matrix (Fin 2) (Fin 2) F) (hn : ∀ X ∈ W, (1 + n) * X * (1 - n) ∈ W)
    (hm : ∀ X ∈ W, (1 + m) * X * (1 - m) ∈ W) (hsqn : n * n = 0) (hsqm : m * m = 0) (hn0 : n ≠ 0) (hm0 : m ≠ 0)
    (v w : Fin 2 → F) (hv : n *ᵥ v = 0) (hw : m *ᵥ w = 0) (hdet : v 0 * w 1 - w 0 * v 1 ≠ 0) :
    W = ⊥ ∨ ∀ Y : Matrix (Fin 2) (Fin 2) F, Y.trace = 0 → Y ∈ W := by
  set P : Matrix (Fin 2) (Fin 2) F := !![v 0, w 0; v 1, w 1] with hPdef
  have hP : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, hPdef, Matrix.det_fin_two_of]; exact hdet
  have c0 : P.col 0 = v := by funext i; fin_cases i <;> simp [hPdef]
  have c1 : P.col 1 = w := by funext i; fin_cases i <;> simp [hPdef]
  obtain ⟨a, ha, hna⟩ := DeRhamReciprocity.F.UnipotentSpanDeterminant.nfUp P n hP hsqn hn0 (by rw [c0]; exact hv)
  obtain ⟨b, hb, hmb⟩ := DeRhamReciprocity.F.UnipotentSpanDeterminant.nfLo P m hP hsqm hm0 (by rw [c1]; exact hw)
  exact DeRhamReciprocity.F.UnipotentGenerationTransport.transport h2 ha hb W htr P n m hP hn hm hna hmb

end DeRhamReciprocity.F.SpecialLinearFromUnipotents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace DeRhamReciprocity.F.AdjointIrreducibleStabiliser

variable {p : ℕ} [Fact p.Prime]

theorem genMul {H : Subgroup G} {E : Rep 2 (Ol p)} (hE : IsHom H E) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen E (a * b) = gen E a * gen E b := by
  simp only [AutomorphyLiftingStatement.gen, hE a ha b hb, map_mul]

theorem genInv {H : Subgroup G} {E : Rep 2 (Ol p)} (hE : IsHom H E) {a : G} (ha : a ∈ H) :
    gen E a⁻¹ = (gen E a)⁻¹ := by
  have h1 : gen E 1 = 1 := by
    have := genMul hE H.one_mem H.one_mem
    rw [one_mul] at this
    have h' : gen E 1 * gen E 1 = gen E 1 * 1 := by rw [mul_one]; exact this.symm
    exact mul_left_cancel h'
  have := genMul hE ha (H.inv_mem ha)
  rw [mul_inv_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem genOne {E : Rep 2 (Ol p)} {g : G} (h : gen E g = 1) : E g = 1 := by
  ext i j
  have := congrArg (fun u : GL (Fin 2) (Ql p) => u.val i j) h
  simp [AutomorphyLiftingStatement.gen] at this
  rw [this]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem stabN {S : Subgroup G} {r : Rep 2 (Ql p)} {W : Submodule (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p))}
    (hstab : ∀ g ∈ S, ∀ X ∈ W, (r g).val * X * (r g)⁻¹.val ∈ W) {k : G} (hk : k ∈ S)
    (n : Matrix (Fin 2) (Fin 2) (Ql p)) (hA : (r k).val = 1 + n) (hsq : n * n = 0) :
    ∀ X ∈ W, (1 + n) * X * (1 - n) ∈ W := by
  intro X hX
  have e2 : ((r k)⁻¹).val = 1 - n := Units.inv_eq_of_mul_eq_one_right (by rw [hA]; simp [mul_sub, add_mul, hsq])
  rw [← hA, ← e2]; exact hstab k hk X hX

theorem adIrrOf {M : Fld} {E : Rep 2 (Ol p)} (hE : IsHom (Gal M) E) (hirr : Irr (Gal M) (gen E)) {g : G}
    (hg : g ∈ Gal M) (hsq : ((gen E g).val - 1) ^ 2 = 0) (hne : E g ≠ 1) : AdIrr (Gal M) (gen E) := by
  intro W htr hstab
  obtain ⟨n, hn⟩ : ∃ n : Matrix (Fin 2) (Fin 2) (Ql p), (gen E g).val = 1 + n := ⟨(gen E g).val - 1, by abel⟩
  have hsqn : n * n = 0 := by rw [hn, add_sub_cancel_left, pow_two] at hsq; exact hsq
  have hn0 : n ≠ 0 := by
    intro h0; apply hne; apply genOne; ext1; rw [hn, h0, add_zero, Units.val_one]
  obtain ⟨j, hj⟩ : ∃ j, n *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hc; push_neg at hc; apply hn0
    ext i j; have := congrFun (hc j) i; simpa [Matrix.mulVec_single_one] using this
  set v := n *ᵥ Pi.single j 1 with hvdef
  have hv : n *ᵥ v = 0 := by rw [hvdef, Matrix.mulVec_mulVec, hsqn, Matrix.zero_mulVec]
  obtain ⟨h, hh, hdet⟩ : ∃ h ∈ Gal M, v 0 * ((gen E h).val *ᵥ v) 1 - ((gen E h).val *ᵥ v) 0 * v 1 ≠ 0 := by
    by_contra hc; push_neg at hc
    rcases hirr (Submodule.span _ {v}) (by
        intro k hk x hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [Matrix.mulVec_smul]
        exact Submodule.smul_mem _ _ (DeRhamReciprocity.F.UnipotentSpanDeterminant.memSpan hj (hc k hk))) with hb | ht
    · exact hj (Submodule.span_singleton_eq_bot.1 hb)
    · obtain ⟨w, hw⟩ := DeRhamReciprocity.F.UnipotentSpanDeterminant.outSpan hj
      exact hw (DeRhamReciprocity.F.UnipotentSpanDeterminant.spanDet (ht ▸ Submodule.mem_top))
  have hg' : h * g * h⁻¹ ∈ Gal M := Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hg) (Subgroup.inv_mem _ hh)
  have hgen : gen E (h * g * h⁻¹) = gen E h * gen E g * (gen E h)⁻¹ := by
    rw [genMul hE (Subgroup.mul_mem _ hh hg) (Subgroup.inv_mem _ hh), genMul hE hh hg, genInv hE hh]
  set m := (gen E h).val * n * ((gen E h)⁻¹).val with hmdef
  have hA' : (gen E (h * g * h⁻¹)).val = 1 + m := by
    rw [hgen, Units.val_mul, Units.val_mul, hn, hmdef]; simp [mul_add, add_mul]
  have hsqm : m * m = 0 := by
    rw [hmdef]; simp only [mul_assoc]
    rw [← mul_assoc (((gen E h)⁻¹).val) ((gen E h).val), Units.inv_mul, one_mul, ← mul_assoc n n, hsqn,
      zero_mul, mul_zero]
  have hm0 : m ≠ 0 := by
    intro h0; apply hn0
    have : n = ((gen E h)⁻¹).val * m * (gen E h).val := by
      rw [hmdef]; simp only [mul_assoc]; rw [Units.inv_mul, mul_one, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this, h0]; simp
  have hw : m *ᵥ ((gen E h).val *ᵥ v) = 0 := by
    rw [hmdef, Matrix.mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero]
  exact DeRhamReciprocity.F.SpecialLinearFromUnipotents.eq_bot_or_sl2_le two_ne_zero W htr n m (stabN hstab hg n hn hsqn) (stabN hstab hg' m hA' hsqm)
    hsqn hsqm hn0 hm0 v _ hv hw hdet

end DeRhamReciprocity.F.AdjointIrreducibleStabiliser
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

namespace DeRhamReciprocity.F.TateModuleStatements

theorem bigOfStronglyIrreducibleUnipotent_holds : BigOfStronglyIrreducibleUnipotent := by
  intro p _ K E P₀ N hK hE hS hNZ hN hU
  obtain ⟨M, hAv, hred⟩ := DeRhamReciprocity.avoidFieldsAndWitnesses_holds.2.2.2.2.2.2.2.2.1 p 2 K E hK hE
  have hle : Gal M ≤ Gal K := IntermediateField.fixingSubgroup_le hAv.le
  refine ⟨le_refl 2, M, hAv.le, hAv.fin, ?_, ?_⟩
  · have := hAv.fin
    have := hN
    obtain ⟨g, hg, hg1⟩ := hNZ (M ⊔ N) inferInstance
    have hgM : g ∈ Gal M := IntermediateField.fixingSubgroup_le le_sup_left hg.2
    have hgN : g ∈ Gal N := IntermediateField.fixingSubgroup_le le_sup_right hg.2
    exact DeRhamReciprocity.F.AdjointIrreducibleStabiliser.adIrrOf (fun a ha b hb => hE.1 a (hle ha) b (hle hb)) (hS M hAv.le hAv.fin) hgM
      (hU g ⟨hg.1, hgN⟩) hg1
  · intro g hg
    refine ⟨1, ?_⟩
    rw [hred g hg, Units.val_one, Matrix.charpoly_one]
    simp

end DeRhamReciprocity.F.TateModuleStatements

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.CurveModularityPolarisation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace DualTateFrobeniusUnramified

theorem desc {k : Fld} {W : WeierstrassCurve Qb} (h : EllipticTateModule.IsEllipticCurveOver k W) :
    ∃ W' : WeierstrassCurve k, W'.map (algebraMap k Qb) = W :=
  ⟨⟨⟨W.a₁, h.a₁⟩, ⟨W.a₂, h.a₂⟩, ⟨W.a₃, h.a₃⟩, ⟨W.a₄, h.a₄⟩, ⟨W.a₆, h.a₆⟩⟩, by ext <;> rfl⟩

abbrev vP (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : IsDedekindDomain.HeightOneSpectrum (𝓞 k) :=
  (PolarisedDeformation.pt k P hP).v

theorem goodAt_baseChange_iff_good {k : Fld} [NumberField k] (W' : WeierstrassCurve k) (hΔ : W'.Δ ≠ 0) {P : Ideal Zb}
    (hP : P.IsMaximal) :
    EllipticTateModule.IsEllipticCurveOver k (W'.map (algebraMap k Qb)) ∧ EllipticTateModule.normOfPlaceUnder k P = TotallyRealModularity.q (vP k P hP) ∧
    (TotallyRealModularity.Good W' (vP k P hP) → EllipticTateModule.GoodAt k (W'.map (algebraMap k Qb)) P (TotallyRealModularity.a W' (vP k P hP))) ∧
    ∀ b, EllipticTateModule.GoodAt k (W'.map (algebraMap k Qb)) P b → TotallyRealModularity.Good W' (vP k P hP) :=
  EllipticTateModule.br k (algebraMap k Qb) k W' _ P (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩) hΔ hP
    (fun x z e => by
      have : z = algebraMap (𝓞 k) Zb x := Subtype.ext e
      rw [this]; exact Ideal.mem_comap)

theorem q_ne {k : Fld} [NumberField k] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) : TotallyRealModularity.q v ≠ 0 :=
  fun c => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 c)

theorem cp {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {k : Fld} (ρ : Rep 2 ℤ_[l]) (hH : IsHom (Gal k) ρ) {φ : G}
    (hφ : φ ∈ Gal k) (a : ℤ) (q : ℕ) (ht : (ρ φ).val.trace = a) (hd : (ρ φ).val.det = q) :
    (gen (EllipticTateModule.du ρ) φ⁻¹).val.charpoly.map ι.toRingHom = X ^ 2 - C (a : ℂ) * X + C (q : ℂ) := by
  rw [(EllipticTateModule.du' l (Gal k) ρ).2.1 hH φ hφ a q ht (by rw [hd]; push_cast; rfl)]
  simp

theorem unr {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb} (ρ : Rep 2 ℤ_[l]) (h : Unram k P ρ) :
    Unram k P (EllipticTateModule.du ρ) :=
  fun g hg => ((EllipticTateModule.du' l (Gal k) ρ).1 g).2.2.1 (h g hg)

end DualTateFrobeniusUnramified
end DeRhamReciprocity.F.CurveModularityPolarisation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.CurveModularityPolarisation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace EllipticModularityAssembly
open DualTateFrobeniusUnramified

theorem ellipticCurveModularWeightTwo_of (mf : TotallyRealModularity.ModularityTotallyRealSubfields) : EllipticCurveModularWeightTwo := by
  intro p _ ι M _ W E hM hO hT
  obtain ⟨e, ρ, hTa, rfl⟩ := hT
  have : IsTotallyReal (kp M) := hM.1.tr.2
  obtain ⟨W', hW'⟩ := desc hO
  have hΔ : W'.Δ ≠ 0 := fun c => hO.ne (by rw [← hW', WeierstrassCurve.map_Δ, c, map_zero])
  have : W'.IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔ⟩
  subst hW'
  obtain ⟨π, hw2, hgood⟩ := mf (kp M) W'
  have hu : π.Unitary := hw2.1
  have existenceProperty := ((EllipticTateModule.L.existenceProperty (kp M) _ hO).2.2.2.2 p).2 e ρ hTa
  refine ⟨π, hu, ⟨existenceProperty.2.1, ?_⟩, fun φ => (TotallyRealModularity.weightTwoIffInfinitesimalCharacter_holds (kp M) π hu).1 hw2 _, ?_⟩
  · obtain ⟨B, hB⟩ := (EllipticTateModule.L.goodReductionBasics₂ (kp M) _ hO).1
    refine ⟨insert p B, fun P hP hoff => ?_⟩
    have hpP : (p : Zb) ∉ P := hoff p (Finset.mem_insert_self _ _) Fact.out
    obtain ⟨a0, ha0⟩ := hB P hP (fun r hr => hoff r (Finset.mem_insert_of_mem hr))
    obtain ⟨-, hq, hg1, hg2⟩ := goodAt_baseChange_iff_good W' hΔ hP
    have hg := hg2 a0 ha0
    obtain ⟨hsph, hsat⟩ := hgood _ hg
    have hT := EllipticTateModule.L.tateModuleGoodReduction₂ p (kp M) _ e ρ P _ hO hTa hP (hg1 hg) hpP
    refine ⟨⟨hP, hsph⟩, unr ρ hT.1, fun φ hφ => ?_⟩
    obtain ⟨ht, hd, -⟩ := hT.2 φ hφ
    have hs : AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt (kp M) P hP).v) = TotallyRealModularity.sE W' (vP (kp M) P hP) := hsat
    rw [cp ι ρ existenceProperty.1 hφ.1 _ _ ht hd, AutomorphyLifting.E.hp, hs, TotallyRealModularity.sE, show GaloisComparison.qq (kp M) P = EllipticTateModule.normOfPlaceUnder (kp M) P from rfl, hq]
    exact (FrobeniusPolynomialSquares.frob_poly _ _ (q_ne _)).symm
  · rintro P hP ⟨a, ha⟩
    exact ⟨hP, (hgood _ ((goodAt_baseChange_iff_good W' hΔ hP).2.2.2 a ha)).1⟩

end EllipticModularityAssembly
end DeRhamReciprocity.F.CurveModularityPolarisation
end
end
section

namespace DeRhamReciprocity.F.CurveModularityPolarisation

theorem ellipticCurveModularWeightTwo_holds : EllipticCurveModularWeightTwo := EllipticModularityAssembly.ellipticCurveModularWeightTwo_of TotallyRealModularity.modFld

end DeRhamReciprocity.F.CurveModularityPolarisation

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.TateModuleStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements DeRhamReciprocity.F.TateModuleStatements.GoodReductionOverRealSubfield DeRhamReciprocity.F.TateModuleStatements.ConjugateUnramifiedInertia

theorem curveTowerImplication_holds : CurveTowerImplication := by
  intro hFl hIw hAt hBc _ _ hLa hIr hBg hMo hTo
  intro p s _ ι L M Z _ _ I _ σ B₀ U w a b Y πY Un an bn P₀ W h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 hW
  have fM : FiniteDimensional ℚ M := h3.1.fd
  obtain ⟨E, hTm, hRep, hPol, hloc⟩ := hLa p M W h3 hW.1
  have hJ0 : ¬ TotallyRealModularity.IsJIntegralAt W P₀ := hW.2.1 P₀ h20 (Or.inr rfl)
  obtain ⟨hNZ0, N₀, hN₀, hu0⟩ := (hloc P₀ h20 h21).2 hJ0
  have hSI : StrIrr M E := hIr p M W E P₀ N₀ h3 hW.1 hTm hRep hW.2.2.2 hNZ0 hN₀ hu0
  obtain ⟨π, hπ, hsph⟩ := hMo p ι M W E h3 hW.1 hTm hRep hPol (hSI M le_rfl fM)
  obtain ⟨N₁, hN₁, hiw⟩ := hIw 2 M π two_pos h3 hπ.conjSelfDual₂.1
  obtain ⟨q, hq, hqP⟩ : ∃ q : ℕ, q.Prime ∧ (q : Zb) ∈ P₀ := by
    haveI := h20
    exact CharactersWithLocalConditions.exists_prime_under P₀
  haveI := hN₀
  haveI := hN₁
  obtain ⟨L₁, t1, t2, t3, t4, t5, t6, t7, t8⟩ :=
    hTo hFl L M Z (N₀ ⊔ N₁) (insert q B₀) h1 h3 h4 h5 h6 h18 inferInstance
  haveI nK : NumberField (M ⊔ L₁ : Fld) := { to_charZero := inferInstance, to_finiteDimensional := t4.1.fd }
  haveI fL₁ : FiniteDimensional ℚ L₁ := t2.1.fd
  have lMK : M ≤ (M ⊔ L₁ : Fld) := le_sup_left
  have lL : L ≤ L₁ := DeRhamReciprocity.FieldAndWeightBounds.chain_le (DeRhamReciprocity.FieldAndWeightBounds.chain_of_tower₂ t1)
  obtain ⟨π', hπ', hsph'⟩ := hBc p 2 ι M (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun _ => {0, 1}) E π two_pos h3 t4 lMK hπ
    (hSI _ lMK t4.1.fd)
  have hBC : IsWeakBaseChangeOf π π' := (((hAt p 2 M ι π (AutomorphyLifting.E.hf 2) E).2 two_pos hπ.conjSelfDual₂.1 hπ.att).1 _ π' lMK).2 hπ'.att
  have hl : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off (insert q B₀) P → ∀ g ∈ AutomorphyLiftingStatement.loc (M ⊔ L₁ : Fld) P,
      g ∈ Gal N₀ ∧ g ∈ Gal N₁ := fun P hP hB g hg =>
    mem_Gal_sup.1 (t8 P hP hB (AutomorphyLiftingStatement.loc_mono le_sup_right hg))
  have off0 : ¬ Off (insert q B₀) P₀ := fun h => h q (Finset.mem_insert_self _ _) hq hqP
  have offB : ∀ P : Ideal Zb, ¬ Off B₀ P → ¬ Off (insert q B₀) P := fun P h h' =>
    h fun r hr => h' r (Finset.mem_insert_of_mem hr)
  have hu : ∀ g ∈ Ine P₀ ⊓ Gal (M ⊔ L₁ : Fld), ((gen E g).val - 1) ^ 2 = 0 := fun g hg =>
    hu0 g ⟨⟨hg.1, Gal_anti lMK hg.2⟩, (hl P₀ h20 off0 g (ConjugateUnramifiedInertia.inertia_inf_gal_le_decomposition hg)).1⟩
  have hNZ : InertiaImageInfinite (M ⊔ L₁ : Fld) P₀ E := nz_up hNZ0
  have hRepK : IsRep (Gal (M ⊔ L₁ : Fld)) E := PolarisedDeformation.hu.isRep_mono (Gal_anti (inf_le_left.trans lMK)) hRep
  have norms_le_uniformBound : HasBigAdjointImage (M ⊔ L₁ : Fld) E := hBg p (M ⊔ L₁) E P₀ N₀ t4 hRepK (strIrr_up lMK hSI) hNZ hN₀
    fun g hg => hu0 g ⟨⟨hg.1.1, Gal_anti lMK hg.1.2⟩, hg.2⟩
  have hY : ∀ x ∈ Gal L, ∀ t, Unram (M ⊔ L₁ : Fld) P₀ (cjR x (Y t)) :=
    fun x hx t g hg => h24 x hx t g ⟨hg.1, Gal_anti lMK hg.2⟩
  have hpriv : ∀ x ∈ Gal L, x ∉ Gal M → Unram (M ⊔ L₁ : Fld) P₀ (cjR x E) :=
    unramified_conjRep_at_auxiliaryPlace h1 h3 h4 lMK hW h12 h13 h20 h21 h22 h23 fun P hP hp hg => (hloc P hP hp).1 hg
  refine ⟨L₁, nK, fun _ => {0, 1}, E, π', t1, t2, t3, t7, t6,
    fun P hP hB => PolarisedDeformation.hu.spl_mono h1 t2 lL (h9 P hP (Or.inl hB)).1, primeSetCondition_mono h3 t4 lMK h12,
    weightCondition_one_mono h3 t4 lMK h17, ?_, ⟨h20, h21, h22, hNZ, hpriv, hY⟩, hu⟩
  exact { fd := t4, galoisOver := h4, mle := lMK, aut := hπ', stronglyIrreducible := strIrr_up lMK hSI, big := norms_le_uniformBound,
          pol := polarised_of_le lMK hPol,
          nz := fun P hP => nz_up ((hloc P (h12.max P hP) (h12.ne P hP)).2
            (hW.2.1 P (h12.max P hP) (Or.inl ⟨P, hP, rfl⟩))).1,
          iwahoriAtPrimes := fun P hP => hiw (M ⊔ L₁) π' t5 hπ'.conjSelfDual₂.1 hBC P (h12.max P hP)
            fun g hg => (hl P (h12.max P hP) (offB P (h13 P hP)) g hg).2,
          sph := fun P hP hB hU => hsph' P hP (hsph P hP (good_of hW h12 h20 h22 hP hB hU)),
          priv := ⟨P₀, h20, h21, h22, hNZ, hpriv, hY⟩, old := fun t => ⟨(h10 t).aut.att.1, (h10 t).big⟩ }

open DeRhamReciprocity.F.TateModuleStatements.TowerSplitAtPrescribedPlaces in
theorem towerSmallDecompositionGroups_holds : TowerSmallDecompositionGroups := by
  intro hFl L M Z N B hL hM hLM hkM hTw hZ hN
  obtain ⟨Nf, hNf, hNN, hNml⟩ := DeRhamReciprocity.FieldAndWeightBounds.closure_ex N hN
  obtain ⟨L₁, hT1, hF1, hD, hloc⟩ := atB hFl B hL hZ hNf hNml
  have lL : L ≤ L₁ := DeRhamReciprocity.FieldAndWeightBounds.chain_le (DeRhamReciprocity.FieldAndWeightBounds.chain_of_tower₂ hT1)
  refine ⟨L₁, hT1, hF1, hD, PolarisedDeformation.ke.fd_sup hL hM hF1 hLM.1 lL, hFl.2.2.2.1 _ _ _ hL hT1 hTw, ?_,
    DeRhamReciprocity.F.GaloisOverTower.galOver_realSubfield_sup₃ hkM hF1 lL, fun P hP hB => (hloc P hP hB).2.trans (Gal_anti hNN)⟩
  rw [sup_comm]
  exact hFl.2.2.2.1 _ _ _ hL hTw hT1

end DeRhamReciprocity.F.TateModuleStatements

end

end
section

namespace DeRhamReciprocity.F
open TateModuleStatements
theorem admissible_maximalRealSubfield (M : CharactersWithLocalConditions.Fld) (h : PolarisedDeformation.Fd M) : RegularReciprocity.IsTotallyRealNumberField (PolarisedDeformation.kp M) :=
  haveI := h.1.tr.1
  ⟨NumberField.mk, h.1.tr.2⟩
theorem tateModuleStronglyIrreducible_closed : TateModuleStronglyIrreducible :=
  tateModuleStronglyIrreducible_of_chr (LineCharacterCyclotomic.chrEps_of_crH
    ⟨LocalLanglandsCorrespondence.Top.coh, EllipticTateModule.L.cheb, EllipticTateModule.weierstrassProjectiveModel_holds, EllipticTateModule.L.pm, EllipticTateModule.L.existenceProperty, EllipticTateModule.L.goodReductionBasics₂, EllipticTateModule.L.tateModuleGoodReduction₂, EllipticTateModule.L.tateDeterminantCyclotomic_holds, EllipticTateModule.L.n2⟩ admissible_maximalRealSubfield) RegularReciprocity.hodge
theorem towerForCurveSplit_closed : BlockFamilyStatements.TowerForCurveSplit :=
  curveTowerImplication_holds kFl iwPot attachedRepInput_holds AutomorphicTransferProperties.trA.1 jd0 jointDensityByDimension_holds tateModuleShapePairing_holds tateModuleStronglyIrreducible_closed bigOfStronglyIrreducibleUnipotent_holds (curveModularityBaseChange_of_modE CurveModularityPolarisation.ellipticCurveModularWeightTwo_holds) towerSmallDecompositionGroups_holds
theorem yStep_holds : RankTwoBlockExtension := yStep_closed towerForCurveSplit_closed IwahoriLevelConclusion.iwahoriUnipotentBigImage_holds
theorem yStepZ_holds : BlockInductionStep.YStepZ := yStepZ_closed towerForCurveSplit_closed IwahoriLevelConclusion.iwahoriUnipotentBigImage_holds
theorem filPre_holds : FilPre := LocalGlobalFieldsAssembly.filPre_of_yStep yStep_holds
theorem fil_holds (hR : BigAutomorphicHodgeTateRegular) : FIL := fil_of_leaves hR towerForCurveSplit_closed IwahoriLevelConclusion.iwahoriUnipotentBigImage_holds ClusteredWeightChoice.weightChoiceWithClusters_at
theorem fil_of_pZero (h0 : FramedDeformation.T.PolarisedLiftingPotCrystalline) : FIL := fil_holds (bigAutomorphicHodgeTateRegular_of h0)
end DeRhamReciprocity.F
end
