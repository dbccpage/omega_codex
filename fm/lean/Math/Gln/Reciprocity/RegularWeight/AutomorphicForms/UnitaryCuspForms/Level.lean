import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.DiagonalTorusElement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.IntegralApproximation

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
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
namespace InteriorCohomologyKernel
namespace CuspidalLevelConstruction
open InteriorAnnihilation
theorem polynomialHeckeMap_const [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    (F : UnitaryHeckeFrame l E L q U) (n : ℕ) (t : F.𝒬t.T F.I n) : PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n t) = MvPolynomial.C (F.tU n t) := by
  exact MvPolynomial.map_C (F.tU n) t

theorem polynomialHeckeMap_var [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    (F : UnitaryHeckeFrame l E L q U) (n : ℕ) (k : Option ℕ) : PolynomialHeckeRing.φ F n (PolynomialHeckeRing.x F n k) = MvPolynomial.X k := by
  exact MvPolynomial.map_X (F.tU n) k

set_option maxHeartbeats 20000000 in
theorem levNOf_of (hPl : PlacesOverPrimeExist) (hAl : CompatibleIntegralAlgebra) (hId : TowerIdealAnnihilates) (hSc : ScalarsCompatible) (hKi : AnnihilatorKillsInteriorClasses) (hGA : GenAbs) : LevNOfR := by
  intro hKz hMod hKil hInd hKL hIS hIU hGDI
  unfold T.ForallBoundedGaloisData
  intro Rk l hl E L i1 i2 q U i3 i4 F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨S₀, Jn, hS₀, hJ, hIM⟩ := hInd hKL hIU l E L q U F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨hv, hcv, w₀, hw₀, hw₀v, hw₀c⟩ := hPl l E L q U F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨alg, htoQ⟩ := hAl l E L q U F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨N₁, hN₁⟩ := hGDI (Fintype.card (AutomorphicRepresentationsGL.CP L))
  have hbad := fun n => hN₁ L l (F.PlacesWithAuxiliary n) (Jn n) rfl h𝒢.base.2.2.1 h𝒢.base.2.1
  refine ⟨N₁, (AutomorphicCohomology.middleDegree L + 1) ^ Fintype.card (PlaceRankIndex q (2 * Rank.r)), fun n => Classical.choose (hbad n), ?_⟩
  intro o Φ μ D w a eK r hh hh' e c c' β 𝒩' ε n i K ℓ N₀ g g₀ x k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17
  choose Kf hKf using fun xo => k6 xo i
  have hcomm := hKz l E L q U F Z hF hZ hB 𝒢 h𝒢 μ D a e c c' i Kf k2 (fun xo => (hKf xo).1)
  obtain ⟨𝓜, eM, hMC⟩ := hMod hKL l E L q U F Z hF hZ hB 𝒢 h𝒢 D n i Kf (fun xo => (hKf xo).2.1) hcomm
  have hIdl := hId l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ D n i k1 k8
  obtain ⟨M', i5, i6, kk, W₀, κ', κ, ev, hfin, hkil, hW₀, hκ1, hκ2, hκ, hIndM, hOps, hOpz, hXX⟩ :=
    hIM μ D n i c c' (coeffDiscriminantHeckeElement a e) Kf 𝓜 eM htoQ k2 hMC (fun xo => (hKf xo).1) (fun xo => (hKf xo).2.1) hIdl
  have hKl := hKil hKL hIS l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ D n i Kf 𝓜 eM β 𝒩' ε (g ^ N₀) k1 hMC
    (fun xo => ⟨(hKf xo).2.1, (hKf xo).2.2 n⟩) hcomm k7 k8 k14
  obtain ⟨bG, hbG, hGen⟩ := hGA l E L q U F Z hF hZ hB 𝒢 h𝒢 n ℓ K N₁ g 𝓜 x k15 k9 k11 k12 k13 hXX
  have hvS : F.pv F.v₀ ∈ S₀ := by rw [← Finset.mem_coe, hS₀]; exact hv
  have hcvS : cP (F.pv F.v₀) ∈ S₀ := by rw [← Finset.mem_coe, hS₀]; exact hcv
  have hw₀S : w₀ ∈ S₀ := by rw [← Finset.mem_coe, hS₀]; exact hw₀
  have hGD := Classical.choose_spec (hbad n) ℓ k9 k10 k11 S₀ (Jn n) (hJ n).1 (fun _ _ => rfl)
  have hkill' : ∀ b : PolynomialHeckeRing F n, (∀ y ∈ IntegralDuality.InteriorCohomology (bdU L) 𝓜 (AutomorphicCohomology.middleDegree L), b • y = 0) →
      ‖x (PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n (g₀ * (Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.T F.I n) *
        (g ^ N₀) ^ ((AutomorphicCohomology.middleDegree L + 1) ^ Fintype.card (PlaceRankIndex q (2 * Rank.r)))) * b))‖ ≤ ‖(l : Ql l)‖ ^ K := by
    intro b hb
    have h17 := k17 _ (hKl b hb)
    convert h17 using 2
    simp only [map_mul, polynomialHeckeMap_const]
    ring_nf
  obtain ⟨m, P, hPj, hQ⟩ := hGD hS₀ 𝒢.ι (F.pv F.v₀) w₀ w D.d kk D.LocalWeightRep E M' (PolynomialHeckeRing F n) W₀ κ' κ 𝓜 ev
    (fun y => PolynomialHeckeRing.c F n (F.iU n y)) (fun k => PolynomialHeckeRing.x F n (some k)) (PolynomialHeckeRing.x F n none) a eK r hh hh' e c c' K (fun t => x (PolynomialHeckeRing.φ F n t))
    (PolynomialHeckeRing.c F n (g₀ * (Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.T F.I n) * (g ^ N₀) ^ ((AutomorphicCohomology.middleDegree L + 1) ^ Fintype.card (PlaceRankIndex q (2 * Rank.r)))))
    hF.fd htoQ hfin hkil hvS hw₀S hw₀v hw₀c (((hJ n).2.1 _ hvS).trans (h𝒢.iw F.v₀).1) (((hJ n).2.1 _ hcvS).trans (h𝒢.iw F.v₀).2)
    (hJ n).2.2 k12 k3 k2.int hW₀ hκ1 hκ2 hκ hIndM k4 k5 hOps (fun j => hOpz (some j)) (hOpz none) (PadicNormEstimates.apH_comp_ringHom k15 (PolynomialHeckeRing.φ F n))
    (hSc l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ n K x k1 k15 k16) (fun b hb => by simpa only [map_mul] using hkill' b hb)
  refine ⟨m, P, hPj, fun Q hQ0 => ?_⟩
  have hD := hQ Q hQ0
  have hbk := hkill' bG (hKi L (PolynomialHeckeRing F n) 𝓜 bG hbG)
  rw [map_mul (PolynomialHeckeRing.φ F n) (PolynomialHeckeRing.c F n _) bG] at hbk
  have hA := PadicNormEstimates.norm_map_mul_natCast_mul_pow_sub_le k15 (MvPolynomial.C (F.tU n g₀)) (MvPolynomial.C (F.tU n g)) (Fintype.card (NormFunctor.WQ q (2 * Rank.r)))
    (N₀ * ((AutomorphicCohomology.middleDegree L + 1) ^ Fintype.card (PlaceRankIndex q (2 * Rank.r))))
  refine PadicNormEstimates.fin (k15.1 _) (k15.1 _) (PadicNormEstimates.norm_aeval_le_one₂ _ (fun j => by cases j <;> exact k15.1 _) Q) (k15.1 _) (by rw [polynomialHeckeMap_var]) ?_ hD hGen
    (PadicNormEstimates.close hbk (PadicNormEstimates.norm_map_mul_sub_le k15 _ _)) ?_
  · simp only [polynomialHeckeMap_const, polynomialHeckeMap_var]
  · convert hA using 3
    rw [polynomialHeckeMap_const]
    simp only [map_mul, map_natCast, map_pow, ← pow_mul]
end CuspidalLevelConstruction
theorem levNOfR_holds : LevNOfR :=
  CuspidalLevelConstruction.levNOf_of NearbyCycles.placesOverPrimeExist_holds NearbyCycles.compatibleIntegralAlgebra_holds NearbyCycles.towerIdealAnnihilates_holds NearbyCycles.scalarsCompatible_holds NearbyCycles.annihilatorKillsInteriorClasses_holds NearbyCycles.genAbs_holds
end InteriorCohomologyKernel
end Classicality
