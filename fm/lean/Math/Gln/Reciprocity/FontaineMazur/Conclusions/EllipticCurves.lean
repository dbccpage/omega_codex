import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Basis
import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Uniformisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.Torsion.WeierstrassTorsionCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateModule.WeierstrassFrobeniusCharacteristicPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateModule.WeierstrassUnramifiedAtGoodPrimes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.NumberFields.ValuationSubrings.LocalizationAtPrime
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.FrobeniusCongruenceCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.InertiaFromPrimeIdeal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurveAddition.ParametrizationAdditive
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.WeierstrassGaloisPointsEquivSignTwist
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.WeierstrassVariableChangeGaloisSign
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.WeierstrassTateParameterExists

open FontaineMazurTheory.Inputs NumberField

namespace FontaineMazurTheory.Local.Periods.Tate

open scoped Classical in
theorem card_torsionBy (W : WeierstrassCurve ℤ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
    (h : W.Δ ≠ 0) (n0 : n ≠ 0) : Nat.card (Submodule.torsionBy ℤ (Points W L) n) = n ^ 2 :=
  have : (W.map (Int.castRingHom ℚ)).IsElliptic := ⟨by simpa⟩
  (W.map (Int.castRingHom ℚ)).card_torsion_of_isAlgClosed (K := L) (Nat.cast_ne_zero.2 n0)

open scoped Classical in
theorem card_torsion (W : WeierstrassCurve ℤ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
    (h : W.Δ ≠ 0) (n0 : n ≠ 0) : Nat.card {P : Points W L // n • P = 0} = n ^ 2 :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun P => by rw [Submodule.mem_torsionBy_iff, natCast_zsmul])).trans
    (card_torsionBy W L n h n0)

theorem goodReduction_closure : GoodReduction (AlgebraicClosure ℚ) := by
  intro W ℓ _ b hb σ A hA p hp ne good 𝔓 max mem
  have Δ0 : W.Δ ≠ 0 := fun e => good (e ▸ dvd_zero _)
  have card n := card_torsionBy W (AlgebraicClosure ℚ) (ℓ ^ n) Δ0 (NeZero.ne _)
  have := TateModule.free card
  have := TateModule.finite card
  obtain ⟨one, poly⟩ := hb.matrix_spec (fun n => card_torsion W _ _ Δ0 (NeZero.ne _))
    (TateModule.proj ℓ (Points W (AlgebraicClosure ℚ))) (fun _ _ e => Subtype.ext (funext e)) (fun _ _ _ => rfl)
    (fun x => x.2) (fun y h => ⟨⟨y, h⟩, fun _ => rfl⟩) (((W.map (Int.castRingHom ℚ)).tateModuleRep ℓ card).ρ σ) hA
    fun _ _ => rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨V, lies, hV⟩ := @ValuationSubring.exists_liesOverPrime_mem_inertiaSubgroupIn 𝔓 max p hp mem σ
      fun x => ⟨_, h x, rfl⟩
    exact one (W.tateModuleRep_isUnramifiedAt_of_isGoodPrimeFor ℓ card hp ne good V lies σ hV)
  · obtain ⟨V, hV⟩ := NumberField.exists_valuationSubring_eq_localization 𝔓
    have stable (x : 𝓞 (AlgebraicClosure ℚ)) := (Ideal.add_mem_iff_right 𝔓 (b := x ^ p) (h x)).trans
      (max.isPrime.pow_mem_iff_mem p hp.pos)
    simp only [sub_add_cancel] at stable
    obtain ⟨lies, frob⟩ := ValuationSubring.isFrobeniusAt_of_forall_smul_sub_pow_mem 𝔓 p hp mem σ stable h V hV
    refine (poly _ _ (W.tateModuleRep_charpoly_frobenius ℓ card p hp good ne V lies σ frob)).imp_left fun e => e.trans ?_
    change ((Nat.card (ZMod p) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ_[ℓ]) = _
    rw [Nat.card_zmod]; push_cast; rfl

open scoped Classical in
instance ellipticCurves : EllipticCurves where
  card_torsion := card_torsion
  goodReduction := goodReduction_closure
  uniformisation W q _ Δ0 bad mult split := by
    obtain ⟨a, a0, a1, j, -⟩ := W.exists_tateParameter_of_prime_dvd_discr q Δ0 bad mult
    obtain ⟨_, -, s, -, C, hC, sign⟩ :=
      W.exists_variableChange_tateCurve_algebraicClosure_galois_signBehavior q Δ0 bad mult a a0 a1 j
    obtain ⟨θ, hθ⟩ := W.exists_addEquiv_point_tateCurve_signTwist_of_variableChange_galois_signBehavior q a s C hC sign
    have adds : AddsOnAnnulus (algebraMap _ ℂ_[q] a) := fun _ _ =>
      TateCurve.point_mul_eq_add_of_norm_le_one ((map_ne_zero _).2 a0) (by rwa [nnnorm_algebraMap'])
    exact ⟨a, adds.uniformisation a0 a1 θ fun g =>
      (hθ g).1 (by_contra fun ne => map_ne_neg a1 split hC g ((sign g).2 ne))⟩

end FontaineMazurTheory.Local.Periods.Tate
