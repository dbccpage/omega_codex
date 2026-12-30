import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.MumfordBundleDescentTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.MumfordBundleDescentSymmetric
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SymmetricBirigidified
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.BirigidifiedMultiplicationPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.MumfordBundleTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.IffMumfordBundleTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TensorUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TranslateSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TheoremOfTheSquare
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianDivisibilityOfPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.ExistsInverse
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Tensor

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open CategoryTheory MonoidalCategory AlgebraicGeometry Polarisation GoodReductionJacobian MonObj
open MainClauses.AbelianCuspForms (law homAsPoint)

theorem toSkeleton_tensorPow {X : Scheme.{0}} (M : X.Modules) (n : ℕ) : toSkeleton (M.tensorPow n) = toSkeleton M ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [pow_succ, ← ih]; exact Skeleton.toSkeleton_tensorObj _ _

theorem eq_cube {M : Type*} [CommMonoid M] {t t₂ l m n q : M} (i : m * n = 1) (j : l * q = 1) (s₁ : t₂ * l = t * t)
    (s₂ : l * (n * (n * n)) * l * l = t₂ * t) : l = (m * (t * q)) ^ 3 := by
  have e₃ : t ^ 3 = l * (n ^ 3 * l ^ 3) := by
    rw [pow_three', ← s₁, mul_right_comm, ← s₂, pow_three, pow_three]
    ac_rfl
  calc l = l * ((m * n) ^ 3 * (l * q) ^ 3) := by rw [i, j, one_pow, _root_.mul_one, _root_.mul_one]
    _ = _ := by rw [mul_pow, mul_pow, mul_pow, mul_pow, e₃]; ac_rfl

theorem sRoot : LineBundleRoots := by
  intro k _ _ B 𝓛 six h𝓛 tor fin
  obtain ⟨hA, hc, -, hd⟩ := MainClauses.AbelianCuspForms.to_bundle.1 k B
  obtain ⟨g, hg, -⟩ := MainClauses.AbelianCuspForms.dimension k B
  replace hd := hd g hg
  have h2 : (2 : k) ≠ 0 := fun h => six (by linear_combination 3 * h)
  have h3 : ((3 : ℕ) : k) ≠ 0 := fun h => six (by push_cast at h; linear_combination 2 * h)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨𝓟, h𝓟, a, b, c⟩ := RiemannForm.exists_pullback_oneProdNsmul_iso_mumfordBundle_of_forall_torsion k B.X.hom (law B.X) hc hA 𝓛 h𝓛 g hd 3 h3
    fun Q hQ => by
      obtain ⟨x, hx⟩ := MainClauses.AbelianCuspForms.toPt_surjective (T := MainClauses.AbelianCuspForms.specAlong (algebraMap k k)) (RelativeGroupLaw.AlgPoints.toPoint Q)
      rw [← hx]
      refine tor x (MainClauses.AbelianCuspForms.toPt_injective ?_)
      rw [pow_three', MainClauses.AbelianCuspForms.toPt_mul, MainClauses.AbelianCuspForms.toPt_mul, hx]
      rw [three'_nsmul] at hQ
      exact congrArg RelativeGroupLaw.AlgPoints.toPoint hQ
  obtain ⟨𝓜, h𝓜, e⟩ := exists_nonempty_iso_mumfordBundle_of_symmetric_of_birigidified_of_two_ne_zero k B.X.hom (law B.X) hc hA g hd h2 𝓟 h𝓟 b c
    (RiemannForm.nonempty_pullback_pullbackSymmetry_iso_of_pullback_oneProdNsmul_iso_mumfordBundle k B.X.hom (law B.X) hc hA 𝓛 h𝓛 g hd 3 h3
      𝓟 h𝓟 a b c)
  have cube : toSkeleton (mumfordBundle B.X.hom (law B.X) 𝓛) = toSkeleton (mumfordBundle B.X.hom (law B.X) 𝓜) ^ 3 := by
    rw [← toSkeleton_eq_toSkeleton_iff.2 e, ← toSkeleton_eq_toSkeleton_iff.2 a, ← toSkeleton_tensorPow]
    exact toSkeleton_eq_toSkeleton_iff.2 (nonempty_pullback_oneProdNsmul_iso_tensorPow_of_birigidified k B.X.hom (law B.X) hc hA g hd 𝓟 h𝓟 b c 3)
  have mul {M N : B.X.left.Modules} (hM : Scheme.Modules.IsInvertible M) (hN : Scheme.Modules.IsInvertible N) :
      toSkeleton (mumfordBundle B.X.hom (law B.X) (M ⊗ N)) =
        toSkeleton (mumfordBundle B.X.hom (law B.X) M) * toSkeleton (mumfordBundle B.X.hom (law B.X) N) :=
    (toSkeleton_eq_toSkeleton_iff.2 (nonempty_mumfordBundle_tensor_iso_tensor k B.X.hom (law B.X) M N hM hN)).trans
      (Skeleton.toSkeleton_tensorObj _ _)
  have zero {M : B.X.left.Modules} (hM : Scheme.Modules.IsInvertible M) :
      InPicZero B.X.hom (law B.X) M ↔ toSkeleton (mumfordBundle B.X.hom (law B.X) M) = 1 :=
    (inPicZero_iff_nonempty_mumfordBundle_iso_unit k B.X.hom (law B.X) hc hA M hM).trans toSkeleton_eq_toSkeleton_iff.symm
  obtain ⟨𝓝, h𝓝, ⟨i⟩⟩ := h𝓜.exists_tensor_inverse
  obtain ⟨𝓚, h𝓚, j⟩ := h𝓛.exists_tensor_inverse
  have inv := (zero (h𝓜.tensor h𝓝)).1 ⟨h𝓜.tensor h𝓝, fun x => ((inPicZero_tensorUnit k B.X.hom (law B.X)).2 x).map fun u =>
    (Scheme.Modules.pullback _).mapIso i ≪≫ u ≪≫ i.symm⟩
  rw [mul h𝓜 h𝓝] at inv
  obtain ⟨x, hx⟩ := exists_nonempty_tensor_iso_pullback_translate_of_inPicZero_of_kernelPts_finite k B.X.hom (law B.X) hc hA 𝓛 h𝓛 fin
    (𝓛 ⊗ 𝓝 ⊗ 𝓝 ⊗ 𝓝) ((zero (h𝓛.tensor (h𝓝.tensor (h𝓝.tensor h𝓝)))).2 (by
      rw [mul h𝓛 (h𝓝.tensor (h𝓝.tensor h𝓝)), mul h𝓝 (h𝓝.tensor h𝓝), mul h𝓝 h𝓝, cube, ← pow_three, ← mul_pow, inv, one_pow]))
  obtain ⟨y, hy⟩ := hA.exists_nsmulPt_eq_of_isAlgClosed_of_isCommutative k (law B.X) hc 3 three_ne_zero x
  obtain rfl : (law B.X).mul _ ((law B.X).mul _ y y) y = x := by
    rw [← hy]
    exact congrArg (fun z => (law B.X).mul _ ((law B.X).mul _ z y) y) ((law B.X).one_mul _ y).symm
  have s₁ := toSkeleton_eq_toSkeleton_iff.2 (nonempty_pullback_translate_mul_tensor_iso k B.X.hom (law B.X) hc hA 𝓛 h𝓛 y y)
  have s₂ := toSkeleton_eq_toSkeleton_iff.2
    (nonempty_pullback_translate_mul_tensor_iso k B.X.hom (law B.X) hc hA 𝓛 h𝓛 ((law B.X).mul _ y y) y)
  rw [Skeleton.toSkeleton_tensorObj, ← toSkeleton_eq_toSkeleton_iff.2 hx] at s₂
  have i' : toSkeleton (𝓜 ⊗ 𝓝) = 1 := congr_toSkeleton_of_iso i
  have j' : toSkeleton (𝓛 ⊗ 𝓚) = 1 := toSkeleton_eq_toSkeleton_iff.2 j
  refine ⟨_, h𝓜.tensor ((h𝓛.pullback ((law B.X).translate y)).tensor h𝓚), toSkeleton_eq_toSkeleton_iff.1 ?_⟩
  rw [toSkeleton_tensorPow]
  simp only [Skeleton.toSkeleton_tensorObj] at s₁ s₂ i' j' ⊢
  exact eq_cube i' j' s₁ s₂

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
