import Gln.Motives.AbelianVarieties.Model.BaseHypothesis
import Gln.Motives.AbelianVarieties.BaseExistence.ExtensionWithZones
import Gln.Motives.AbelianVarieties.BaseExistence.Transfer
import Gln.GaussianModel.FiniteCovers.Assembly.GroundField
import Gln.GaussianModel.Foundations.SlidingFunctions.Assembly.CommonExtension

noncomputable section
namespace AbelianMotives
open BaseExistence₄ GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives MeasureTheory Filter
open GaussianFoundations.Integers (Cover Realisation placesOver)
open Grand (Arith thetaCode matrices)

theorem base_exists : ModelBaseHypothesis := by
  obtain ⟨L₀, _, A, zoned, sat, curve, s⟩ := exists_zoned_saturated_hasCurve_spread
  obtain ⟨N, frob⟩ := exists_atPrimes curve
  obtain ⟨Θ, F, same, spread, ground, ext⟩ := FiniteCoverTheory.Join.exists_spread_ground s (frob.trueFrobenius A.primes_eq)
  obtain ⟨Z', M, packets⟩ := ground.finally_packets
  obtain ⟨Z, K, le⟩ := GaloisCurveConstruction.exists_compositum (Z := fun b : Bool => b.rec (.prod GalQ) Z') fun b => b.rec N (same.symm.cover M)
  obtain ⟨q, r⟩ := GaloisCurveConstruction.exists_restricts K N (le false)
  obtain ⟨E, cover, galois⟩ := ext K r
  obtain ⟨L, _, _, R, -⟩ := RankTwoForms.exists_saturated_realisation E.toCover Set.countable_empty
  obtain ⟨Zn, ⟨mx⟩, fits⟩ := zoned.map R.ext
  have up : AtPrimes ((matrices L₀).map R.ext).splitting (fun v => R.curve.stab v) E.galois := by
    rw [galois, Maass.AllFields.splitting_map]
    clear fits
    generalize E.toCover = C at R cover
    subst cover
    exact frob.realise r same R
  have le' : M.field ≤ E.toCover.field := by rw [cover]; exact le true
  refine ⟨{ L₀, Θ, F, ground, spread, Z, E, packets := packets Z E le', L, R, zones := Zn, mx, tied :=
    ⟨SlidingFunctions.Curves.matches_galois spread E R, E.surjective, fun p _ => ?_, fun p _ => ?_⟩ }⟩
  · have e : Zn.primes.div p = (R.ext.weak.primes (thetaCode L₀).primes).div p := by
      rw [fits.primes, thetaCode, A.primes_eq]; rfl
    exact (congrArg order e).eventuallyEq.trans (ord_eq_of_spread s same R p)
  · filter_upwards [fits.ae_selects_prime_eq_of_fits p, (Integers.placesOver_ac ..).ae_le (up.isFrob p)] with v sel h u k z m e
    exact ⟨_, h u (sel u k).1 (sel u k).2 z m e, by simp⟩

end AbelianMotives
