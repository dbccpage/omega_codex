import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.PointValues
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.PolynomialTruncation
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WeylGroupOrderLemmas
open InteriorCohomologyKernel CuspidalLimitParts

theorem coeffDiscriminantValue_none_ne_zero {l : ℕ} [Fact l.Prime] {N : ℕ} (c c' qv : Ql l) (e : ℕ) (α : Fin N → Ql l) (hc : c' ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → α a ≠ qv * α b) : coeffDiscriminantValue c c' qv e α none ≠ 0 := by
  show c' ^ 2 * (∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag, (α z.1 - qv * α z.2)) ^ e ≠ 0
  refine mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun z hz => sub_ne_zero.2 ?_))
  exact hs _ _ (Finset.mem_offDiag.1 hz).2.2

theorem coeffDiscriminantValue_some_eq_zero {l : ℕ} [Fact l.Prime] {N : ℕ} (c c' qv : Ql l) (e : ℕ) (α : Fin N → Ql l) (k : ℕ) (hk : N < k) :
    coeffDiscriminantValue c c' qv e α (some k) = 0 := by
  show c * (∏ i, (Polynomial.X - Polynomial.C (α i))).coeff k = 0
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  exact hk

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}

theorem y_le {𝒢 : PointGaloisData Z} {Φ : PowerSeriesCellFamily Z o} {k : ℕ} {y : F.UnitaryPolynomialRing →+* Ql l} {bad : ℕ → Finset ℕ} {P : PatchedPointChosenData Φ}
    (hP : P.Ok 𝒢 k y bad) (t : ∀ n, ROn F n) : ‖P.y' t‖ ≤ 1 := by
  obtain ⟨E', -, hE⟩ := hP.fin
  exact (LocalLiftingRing.mem_coefficientRing_iff.1 (hE t)).2

theorem norm_point_apply_le_one {𝒢 : PointGaloisData Z} {Φ : PowerSeriesCellFamily Z o} {k : ℕ} {y : F.UnitaryPolynomialRing →+* Ql l} {bad : ℕ → Finset ℕ} {P : PatchedPointChosenData Φ}
    (hP : P.Ok 𝒢 k y bad) (b : F.UnitaryPolynomialRing) : ‖y b‖ ≤ 1 := by
  rw [← hP.ext b]; exact y_le hP _

theorem card_ne : (Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : Ql l) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_pos.ne'

theorem card_le : ‖(Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : Ql l)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ _

end
end WeylGroupOrderLemmas
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CuspidalLimitEstimate
open InteriorCohomologyKernel CuspidalLimitParts WeylGroupOrderLemmas
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}

omit [Rank] in
theorem norm_x {x z : Ql l} {K v : ℕ} {m : ℝ} (h : ‖x - z‖ ≤ ‖(l : Ql l)‖ ^ (K + v)) (hv : ‖(l : Ql l)‖ ^ v < m)
    (hm : m ≤ ‖z‖) : ‖x‖ = ‖z‖ := by
  have hK : ‖(l : Ql l)‖ ^ (K + v) ≤ ‖(l : Ql l)‖ ^ v :=
    pow_le_pow_of_le_one (norm_nonneg _) (LocalLiftingRing.norm_l (l := l)).le (Nat.le_add_left v K)
  exact UltrametricLipschitzBound.norm_eq_of_sub_lt (h.trans_lt ((hK.trans_lt hv).trans_le hm))

omit [Rank] in
theorem fin_step {I : Type} (M : ℕ) (Q : MvPolynomial (I ⊕ ℕ) (Ol l)) (f : I → Ql l) (xs a : ℕ → Ql l) (x1 W x2 x3 : Ql l)
    (Nn K v : ℕ) (c0 : ℝ) (hc0 : 0 < c0) (hC : ‖x1 * W * x2 ^ Nn * x3‖ = c0) (hf : ∀ i, ‖f i‖ ≤ 1) (hx : ∀ k, ‖xs k‖ ≤ 1)
    (ha : ∀ k, ‖a k‖ ≤ 1) (ha0 : ∀ k, M < k → a k = 0) (hxa : ∀ k ∈ Finset.range (M + 1), ‖xs k - a k‖ ≤ ‖(l : Ql l)‖ ^ (K + v))
    (hb : ‖x1 * W * x2 ^ Nn * x3 * MvPolynomial.aeval (Sum.elim f xs) (MvPolynomial.bind₁ (MvPolynomialTruncation.trc I M) Q)‖ ≤
      ‖(l : Ql l)‖ ^ (K + v))
    (hKc : ‖(l : Ql l)‖ ^ (K + v) / c0 ≤ ‖(l : Ql l)‖ ^ K) : ‖MvPolynomial.aeval (Sum.elim f a) Q‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hK2 : ‖(l : Ql l)‖ ^ (K + v) ≤ ‖(l : Ql l)‖ ^ K :=
    pow_le_pow_of_le_one (norm_nonneg _) (LocalLiftingRing.norm_l (l := l)).le (Nat.le_add_right K v)
  have hct := MvPolynomialTruncation.cut M Q f xs a (‖(l : Ql l)‖ ^ (K + v)) (‖(l : Ql l)‖ ^ (K + v)) _ (norm_pos_iff.1 (hC ▸ hc0))
    hf hx ha ha0 (fun k hk => hxa k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) (pow_nonneg (norm_nonneg _) _) hb
  rw [hC] at hct
  exact hct.trans (max_le hKc hK2)

theorem van_ev {m : ℕ} (hS : SatakeCuspidalLimit.SphericalSatakeMultisetCard) (ι : Ql l ≃+* ℂ) (S : Finset (Pl L)) (w : Pl L) (c : Ql l)
    (Pc : Fin m → Cusp L (Fin (2 * Rank.r))) (hs : ∀ j, ((Pc j).loc w).Sph) (Q : MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol l))
    (hQ : ∀ j, MvPolynomial.aeval (scaledHeckeEigenvalues ι S w c (Pc j)) Q = 0) (j : Fin m) :
    MvPolynomial.aeval (scaledHeckeEigenvalues ι S w c (Pc j)) (MvPolynomial.bind₁ (MvPolynomialTruncation.trc _ (2 * Rank.r)) Q) = 0 := by
  rw [MvPolynomialTruncation.van]
  · exact hQ j
  · intro kk hkk
    show c * ι.symm ((UnitaryTraceFormula.NormalizedHeckePolynomial (2 * Rank.r) w (AutomorphicTensorProduct.sat ((Pc j).loc w))).coeff kk) = 0
    rw [PolynomialIdentityCoefficients.hp_coeff _ _ _ (hS L (2 * Rank.r) (Pc j) w (Nat.mul_pos two_pos Rank.pos) (hs j)) kk hkk]
    simp

set_option maxHeartbeats 1000000 in
theorem cusp_lim (hS : SatakeCuspidalLimit.SphericalSatakeMultisetCard) {𝒢 : PointGaloisData Z} {N₁ N₂ : ℕ} {bad : ℕ → Finset ℕ} (hL : LevB 𝒢 N₁ N₂ bad)
    {Φ : PowerSeriesCellFamily Z o} {k : ℕ} {y : F.UnitaryPolynomialRing →+* Ql l} {P : PatchedPointChosenData Φ} (hP : P.Ok 𝒢 k y bad)
    (hB : ∀ x, P.y' (fun _ => MvPolynomial.X x) = coeffDiscriminantValue P.c P.c' ((l ^ 𝒢.f : ℕ) : Ql l) P.e (fun i : Fin (2 * Rank.r) =>
      normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) (i.val + 1) / normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) i.val) x) :
    CuspLim 𝒢.ι U F.PlacesWithAuxiliary (F.pv F.v₀) P.w.a P.c (F.yT y) (fun k => P.y' (fun _ => MvPolynomial.X (some k))) := by
  refine ⟨?_, fun K => ?_⟩
  · obtain ⟨E', hfd, hE⟩ := hP.fin
    refine ⟨E', hfd, fun w => ?_, fun e => hE _⟩
    show y (fun n => F.tU n (F.iU n (w n))) ∈ OE E'
    rw [← hP.ext]; exact hE _
  have hz3 : P.y' (fun _ => MvPolynomial.X none) ≠ 0 := by
    rw [hB none]; exact coeffDiscriminantValue_none_ne_zero _ _ _ _ _ hP.c_prime_ne_zero fun a b h => hP.eigenvalueRatiosSeparated a b h
  set z1 : Ql l := y (fun n => F.tU n (P.g₀ n)) with hz1d
  set z2 : Ql l := y (fun n => F.tU n (P.g n)) with hz2d
  set z3 : Ql l := P.y' (fun _ => MvPolynomial.X none) with hz3d
  set c0 : ℝ := ‖z1‖ * ‖(Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : Ql l)‖ * ‖z2‖ ^ (P.N₀ * N₂ + N₁) * ‖z3‖ with hc0d
  have hc0 : 0 < c0 := mul_pos (mul_pos (mul_pos (norm_pos_iff.2 hP.gnz) (norm_pos_iff.2 (card_ne (l := l) (q := q))))
    (pow_pos (norm_pos_iff.2 hP.tnz) _)) (norm_pos_iff.2 hz3)
  have hm0 : 0 < min (min c0 ‖z1‖) (min ‖z2‖ ‖z3‖) := lt_min (lt_min hc0 (norm_pos_iff.2 hP.gnz))
    (lt_min (norm_pos_iff.2 hP.tnz) (norm_pos_iff.2 hz3))
  obtain ⟨v, hv⟩ := exists_pow_lt_of_lt_one hm0 (LocalLiftingRing.norm_l (l := l))
  have hK2 : ‖(l : Ql l)‖ ^ (K + v) ≤ ‖(l : Ql l)‖ ^ K :=
    pow_le_pow_of_le_one (norm_nonneg _) (LocalLiftingRing.norm_l (l := l)).le (Nat.le_add_right K v)
  have hKc : ‖(l : Ql l)‖ ^ (K + v) / c0 ≤ ‖(l : Ql l)‖ ^ K := by
    rw [div_le_iff₀ hc0, pow_add]
    exact mul_le_mul_of_nonneg_left (hv.le.trans ((min_le_left _ _).trans (min_le_left _ _))) (pow_nonneg (norm_nonneg _) _)
  refine ⟨fun n w => P.x (K + v) n (MvPolynomial.C (F.tU n (F.iU n w))), ?_, fun w => ?_⟩
  swap
  · refine (hP.near (K + v) (fun n => MvPolynomial.C (F.tU n (F.iU n (w n))))).mono fun n hn => ?_
    have e := hP.ext (fun n => F.tU n (F.iU n (w n)))
    rw [e] at hn
    exact hn.trans hK2
  filter_upwards [hP.near (K + v) (fun n => MvPolynomial.C (F.tU n (P.g₀ n))),
    hP.near (K + v) (fun n => MvPolynomial.C (F.tU n (P.g n))), hP.near (K + v) (fun _ => MvPolynomial.X none),
    (Filter.eventually_all_finset (Finset.range (2 * Rank.r + 1))).2 fun k _ => hP.near (K + v) (fun _ => MvPolynomial.X (some k)),
    hP.lev (K + v)] with n e1 e2 e3 e4 e5
  rw [hP.ext (fun n => F.tU n (P.g₀ n))] at e1
  rw [hP.ext (fun n => F.tU n (P.g n))] at e2
  have h1 : ‖P.x (K + v) n (MvPolynomial.C (F.tU n (P.g₀ n)))‖ = ‖z1‖ :=
    norm_x e1 hv ((min_le_left _ _).trans (min_le_right _ _))
  have h2 : ‖P.x (K + v) n (MvPolynomial.C (F.tU n (P.g n)))‖ = ‖z2‖ :=
    norm_x e2 hv ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ‖P.x (K + v) n (MvPolynomial.X none)‖ = ‖z3‖ :=
    norm_x e3 hv ((min_le_right _ _).trans (min_le_right _ _))
  have hL1 := hL o Φ (muK Z o k) P.D P.w P.a P.eK P.r P.h P.h' P.e P.c P.c' P.β P.𝒩' P.ε n (P.i (K + v)) (K + v)
    (P.ℓ n) P.N₀ (P.g n) (P.g₀ n) (P.x (K + v) n) hP.phi hP.dok hP.weightAtPlace hP.ihd hP.hint hP.ops hP.adj e5.1 (hP.primeConditions n).1
    (hP.primeConditions n).2.1 (hP.primeConditions n).2.2.1 (hP.primeConditions n).2.2.2.1 (hP.primeConditions n).2.2.2.2.1 (hP.primeConditions n).2.2.2.2.2 e5.2.1 e5.2.2.1 (fun b hb => e5.2.2.2 b hb)
  obtain ⟨m, Pc, hpc, hQ⟩ := hL1
  refine ⟨Fin m, inferInstance, Pc, hpc, fun Q hQv => ?_⟩
  exact fin_step (2 * Rank.r) Q (fun w => P.x (K + v) n (MvPolynomial.C (F.tU n (F.iU n w))))
    (fun i => P.x (K + v) n (MvPolynomial.X (some i))) (fun i => P.y' (fun _ => MvPolynomial.X (some i)))
    (P.x (K + v) n (MvPolynomial.C (F.tU n (P.g₀ n)))) (Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : Ql l)
    (P.x (K + v) n (MvPolynomial.C (F.tU n (P.g n)))) (P.x (K + v) n (MvPolynomial.X none)) (P.N₀ * N₂ + N₁) K v c0 hc0
    (by rw [norm_mul, norm_mul, norm_mul, norm_pow, h1, h2, h3]) (fun w => e5.2.1.1 _) (fun i => e5.2.1.1 _)
    (fun i => y_le hP _) (fun i hi => by rw [hB (some i)]; exact coeffDiscriminantValue_some_eq_zero _ _ _ _ _ i hi) (fun i hi => e4 i hi)
    (hQ _ (van_ev hS 𝒢.ι (F.PlacesWithAuxiliary n) (F.pv F.v₀) P.c Pc (fun j => (hpc j).2.2.2.1) Q hQv)) hKc

end
end CuspidalLimitEstimate
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CuspidalLimitFromSatake
open InteriorCohomologyKernel CuspidalLimitParts WeylGroupOrderLemmas CuspidalLimitEstimate
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}

theorem goal_of (hS : SatakeCuspidalLimit.SphericalSatakeMultisetCard) {𝒢 : PointGaloisData Z} {N₁ N₂ : ℕ} {bad : ℕ → Finset ℕ} (hL : LevB 𝒢 N₁ N₂ bad)
    {Φ : PowerSeriesCellFamily Z o} {k : ℕ} {y : F.UnitaryPolynomialRing →+* Ql l} {P : PatchedPointChosenData Φ} (hP : P.Ok 𝒢 k y bad)
    (hB : ∀ x, P.y' (fun _ => MvPolynomial.X x) = coeffDiscriminantValue P.c P.c' ((l ^ 𝒢.f : ℕ) : Ql l) P.e (fun i : Fin (2 * Rank.r) =>
      normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) (i.val + 1) / normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) i.val) x) :
    Goal 𝒢 o k y := by
  refine ⟨P.w.a, P.c, fun i => P.y' (fun _ => MvPolynomial.X (some i)), hP.cnz, P.w.anti, hP.hts, ?_, cusp_lim hS hL hP hB⟩
  exact PolynomialIdentityCoefficients.poly_id _ _ _ fun e => hB (some e)

end
theorem cuspLimitOfSatake_holds : SatakeCuspidalLimit.CuspLimitOfSatake := by
  intro hS _ l _ E L _ _ q U _ _ F Z hF hZ hB' 𝒢 h𝒢 N₁ N₂ bad hL o Φ k y P hP hB
  exact goal_of hS hL hP hB

end CuspidalLimitFromSatake
end Classicality
end
end
section

namespace Classicality
namespace SatakeCuspidalLimit
theorem sphericalSatakeMultisetCard_holds : SphericalSatakeMultisetCard := fun _ _ _ P v hN hs => PolarisedDeformation.ka.card_sat BaseChangeAndInduction.Main.glob P hN v hs
theorem cuspLimitOfSatake_holds : CuspLimitOfSatake := CuspidalLimitFromSatake.cuspLimitOfSatake_holds
end SatakeCuspidalLimit
namespace CuspidalLimitParts
theorem cuspLimitOfLevelBound_holds : CuspLimitOfLevelBound := CuspidalLimitFromSatake.cuspLimitOfSatake_holds SatakeCuspidalLimit.sphericalSatakeMultisetCard_holds
end CuspidalLimitParts
end Classicality

end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace VanishingElementValue
open InteriorCohomologyKernel CuspidalLimitParts
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}
set_option maxHeartbeats 1000000 in
theorem zU_tU_eq_zeta_cR (Φ : PowerSeriesCellFamily Z o) (g : ∀ n, F.𝒬t.T F.I n) :
    Φ.pointOnThirdRing (fun n => F.tU n (g n)) = Z.ζ (cR _ fun n => Z.ρW n (F.𝒬t.tW F.I n (g n))) := by
  show Z.ζ _ = _
  congr 1
  funext n
  simp only [PowerSeriesCellFamily.ρ₀, piMvPolynomialMap, piPolynomialAugmentation, RingHom.comp_apply, RingHom.pi_apply, Pi.evalRingHom_apply, monomialSubstitution₂, UnitaryHeckeFrame.tU, cR]
  erw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
  congr 1
  show (Algebra.TensorProduct.lift (AlgHom.id (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n)) ((Algebra.ofId (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n)).comp Φ.aug)
      fun _ _ => Commute.all _ _) (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2))
        (F.𝒬t.tW F.I n (g n) ⊗ₜ[OE E] (1 : PS E 2))) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl
theorem norm_l_lt (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  have : ((l : ℚ_[l]) : Ql l) = (l : Ql l) := by simp
  rw [← this, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
theorem ne_of_near {l : ℕ} [Fact l.Prime] {a b : Ql l} {K : ℕ} (h : ‖(l : Ql l)‖ ^ K < ‖a‖) (hb : ‖b - a‖ ≤ ‖(l : Ql l)‖ ^ K) :
    b ≠ 0 := by
  rintro rfl
  rw [zero_sub, norm_neg] at hb
  exact absurd (lt_of_le_of_lt hb h) (lt_irrefl _)
theorem exN {l : ℕ} [Fact l.Prime] {a : Ql l} (ha : a ≠ 0) : ∃ K : ℕ, ‖(l : Ql l)‖ ^ K < ‖a‖ :=
  exists_pow_lt_of_lt_one (norm_pos_iff.2 ha) (norm_l_lt l)
theorem tU_card_mul_eq_cR_inl (g : ∀ n, F.𝒬t.T F.I n) (N : ℕ) :
    (fun n => F.tU n ((Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.T F.I n) * g n ^ N)) = cR (IxU Rank.r) fun n =>
      TensorExtensionRing.inl (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n) ((Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.WeylInvariantLevelRing F.I n) * F.𝒬t.tW F.I n (g n ^ N)) := by
  funext n
  simp only [UnitaryHeckeFrame.tU, cR, RingHom.comp_apply, map_mul, map_natCast]
theorem y_g0 (y : F.UnitaryPolynomialRing →+* Ql l) (g : ∀ n, F.𝒬t.T F.I n) (N : ℕ) :
    y (fun n => F.tU n ((Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.T F.I n) * g n ^ N)) =
      (Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : Ql l) * y (fun n => F.tU n (g n)) ^ N := by
  have e : (fun n => F.tU n ((Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.T F.I n) * g n ^ N)) =
      (Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.UnitaryPolynomialRing) * (fun n => F.tU n (g n)) ^ N := by
    funext n
    simp only [map_mul, map_natCast, map_pow, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]
  rw [e, map_mul, map_natCast, map_pow]
theorem y_g0_ne (y : F.UnitaryPolynomialRing →+* Ql l) (g : ∀ n, F.𝒬t.T F.I n) (N : ℕ) (h : y (fun n => F.tU n (g n)) ≠ 0) :
    y (fun n => F.tU n ((Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.T F.I n) * g n ^ N)) ≠ 0 := by
  rw [y_g0]
  exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ h)
end
end VanishingElementValue
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical
open IwahoriModel.VH (UUq)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TensorNilpotenceKilling
open InteriorCohomologyKernel CuspidalLimitParts
theorem nilP_tensorWithMatrixAction {A Δ : Type} [CommRing A] [Monoid Δ] {d : ℕ} (W : Δ →* Matrix (Fin d) (Fin d) A) (M : ProfiniteCoefficientModule A Δ) (I : Ideal A)
    (h : IsTopologicallyNilpotentOn I M) : IsTopologicallyNilpotentOn I (tensorWithMatrixAction W M) := by
  intro i
  obtain ⟨k, hk⟩ := h i
  refine ⟨k, ?_⟩
  rw [Submodule.smul_le]
  intro r hr x _ j _
  exact hk (Submodule.smul_mem_smul hr Submodule.mem_top)
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {o : F.Lc.V → Bool}
set_option maxHeartbeats 1000000 in
theorem kil_cR_inl_of_twO (hBC : T.TowerBaseRingChange) (hTL : T.TwLaw) (hBr : T.BrF) (hTw : T.TwOf) (hB : ZigzagFinitenessBounds Z) (Φ : PowerSeriesCellFamily Z o) (hΦ : Φ.Ok)
    (μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ) (D : ClassicalWeightData F) (hD : D.Ok μ) (b : ∀ n, F.𝒬t.WeylInvariantLevelRing F.I n) (j : ℕ)
    (hb : KillsAllFiniteCohomology Z.Pkt.𝒟 F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L) j b) :
    ((ClassicalModuleTower D Φ).cy IntegralDuality.InvariantDownwardFamily.all (bdU L)).KillsCohomology₂ U j (cR (IxU Rank.r) fun n => TensorExtensionRing.inl (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n) (b n)) := by
  obtain ⟨D', -, hD2⟩ := hB.uu
  have hN : IsTopologicallyNilpotentOn Φ.𝒳t.I D.V := by
    rw [hΦ.ext.2.2]
    exact nilP_tensorWithMatrixAction _ _ _ hD.nil
  have hc := hBC hTL (OE E) (UUq L) _ (IxU Rank.r) _ U (fun n => F.𝒬t.WeylInvariantLevelRing F.I n) Z.Pkt.𝒟 F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L) (PS E 2) Φ.𝒳t Φ.et
    D.V hΦ.ext.1 hΦ.ext.2.1 hN
  have hFin := hc.1 D' hD2
  have hBr' := hBr (PS E 2) (UUq L) _ (IxU Rank.r) _ U _ Φ.𝒳t F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L)
  have hBnd := hBr'.1 D' hFin
  have hVan := hBr'.2 j _ (hc.2.1 j b hb)
  exact ((hTw (PS E 2) (UUq L) _ (IxU Rank.r) _ U _ Φ.𝒳t F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L) D' hBnd).1 D.V hN).2.2.2.2.2 j _ hVan
end
end TensorNilpotenceKilling
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TowerKillingConditions
open InteriorCohomologyKernel CuspidalLimitParts
set_option maxHeartbeats 4000000 in
theorem towerKillingChoice_holds : TowerAnnihilatorChoice := by
  intro hW hK hGV hBC hBr hTw hSp hTL h5 h6 h7 hKL hIA hIS hIU hVU hFa hGD hSd Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
    o Φ M s hΦ hDir bad
  obtain ⟨S₀, hS₀, hSh⟩ := hF.lev.shp
  obtain ⟨N₁, Nv, hv⟩ := hVU Rank.r (Fintype.card (AutomorphicRepresentationsGL.CP L)) q
  obtain ⟨badV, hbad⟩ := hv L l q 1 U F.Λ F.S S₀ F.Jt F.𝒬t F.twistedPlaceIndex (OE E) (OE E) _ _ F.I (fun _ => F.ϖ) Z.ct Z.Pkt F.Pt F.Gl.jU
    (by have := hF.two; omega) hF.unr hF.unitaryGlobal hS₀ hSh hF.conditionAtPlace (fun _ => Ideal.subset_span rfl)
    (PrimeInIdeal.primeMemFrameIdeal_holds l E L q U F Z hF hZ) rfl rfl rfl h𝒢.base.2.2.1 h𝒢.base.2.1
  obtain ⟨ℓ, hℓ, hz⟩ := hGV l E L q U F Z hF hZ hB 𝒢 h𝒢 (fun n => bad n ∪ badV n)
  obtain ⟨g, hg⟩ : ∃ g : ∀ n, F.𝒬t.T F.I n, ∀ n, IsGenU F.𝒬t F.twistedPlaceIndex F.I n (ℓ n) (g n) :=
    ⟨_, fun n => GenericElementValue.genEx 𝒢 hF n (ℓ n) (hℓ n).2.2.2⟩
  have hWn : ∀ n (v : Pl L), ((ℓ n : ℕ) : 𝓞 L) ∈ v.asIdeal → v ∉ F.PlacesWithAuxiliary n := fun n v hv' => by
    obtain ⟨h1, -⟩ : v ∉ F.PlacesWithAuxiliary n ∧ _ := (hℓ n).2.2.2 v hv'
    exact h1
  have hb := hbad ℓ g fun n => ⟨(hℓ n).1, fun h => (hℓ n).2.1 (Finset.mem_union_right _ h), (hℓ n).2.2.1, hg n⟩
  have hz' : Φ.pointOnThirdRing (fun n => F.tU n (g n)) ≠ 0 := by
    rw [VanishingElementValue.zU_tU_eq_zeta_cR]
    exact hz g hg
  obtain ⟨Nd, hNd⟩ := VanishingElementValue.exN hz'
  refine ⟨Nd, N₁, ℓ, g, fun n => (Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.T F.I n) * g n ^ Nv,
    fun n => ⟨(hℓ n).1, fun h => (hℓ n).2.1 (Finset.mem_union_left _ h), (hℓ n).2.2.1, hWn n, hg n, hb.1 n⟩,
    fun μ D hD => ?_, fun y hy hN => ?_⟩
  · rw [VanishingElementValue.tU_card_mul_eq_cR_inl]
    exact TensorNilpotenceKilling.kil_cR_inl_of_twO hBC hTL hBr hTw hB Φ hΦ μ D hD _ (AutomorphicCohomology.middleDegree L + 1) (hb.2.2 _ (Nat.lt_succ_self _))
  · have h1 : y (fun n => F.tU n (g n)) ≠ 0 := VanishingElementValue.ne_of_near hNd (hN _)
    exact ⟨h1, VanishingElementValue.y_g0_ne y g Nv h1⟩
end TowerKillingConditions
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace NilpotentSideConditions
open InteriorCohomologyKernel CuspidalLimitParts
def TowerSideConditionsEventualAnnihilation : Prop := WtOf → KerEx → GenericElementValue.GenVal → T.TowerBaseRingChange → T.BrF → T.TwOf → SpreadNz → T.TwLaw → T.IntPt → T.ConeInt → T.OperatorQuotientFinite → T.KerLaw → T.IntAdj → T.IntSh → T.LevelIsInducedModule → T.UnitaryCohomologyVanishing → T.IwahoriHeckeIdentity →
  (∀ [Rank], T.IwahoriGaloisDeterminant) → T.SidonMultisetUnique →
  T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) μ (D : ClassicalWeightData F), Φ.Ok → D.Ok μ →
    FiniteDimensional ℚ_[l] E ∧ ((ClassicalModuleTower D Φ).cy IntegralDuality.InvariantDownwardFamily.all (bdU L)).Bdd U ∧ ((ClassicalModuleTower D Φ).cy (Y := UnitaryLines L) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).Bdd U ∧
    (∀ x ∈ maximalIdeal (PS E 2), ((ClassicalModuleTower D Φ).cy (Y := UnitaryLines L) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).Nil U (Φ.𝒳t.al (IxU Rank.r) x)) ∧
    ∀ i, ∀ᶠ n in (U : Filter ℕ), (Φ.𝒳t.I ^ Φ.𝒳t.κ n • ⊤ : Submodule (PS E 2) (D.V.q i).X) = ⊥
end NilpotentSideConditions
end Classicality
end
end
