import Gln.Motives.AbelianVarieties.BaseExistence.SaturatedRealisation
import Gln.Motives.AbelianVarieties.BaseExistence.GroundFieldTransfer
import Gln.Motives.AbelianVarieties.BaseExistence.ClosedOrbits
import Gln.Motives.AbelianVarieties.BaseExistence.TowerFrobenius
import Gln.Motives.AbelianVarieties.BaseExistence.LayerZones
import Gln.Motives.AbelianVarieties.BaseExistence.Limit

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open GaussianFoundations.Motives.GaloisCurveConstruction (Spread Saturated)
open Grand (Arith thetaCode matrices)
variable {L : Lin} [World L]

theorem periods_arith [Arith L] (c : HasCurve (thetaCode L)) : Periods (thetaCode L) :=
  GaussianVarieties.Ground.transfer (P := fun _ _ _ _ _ _ Θ => Periods Θ) periods_ground c

theorem exists_atPrimes [Arith L] (c : HasCurve (thetaCode L)) :
    ∃ N : Cover (thetaCode L) (.prod GalQ), AtPrimes (matrices L).splitting N.act.periods (Flow.snd GalQ) :=
  GaussianVarieties.Ground.transfer (P := fun _ _ _ _ _ W Θ => ∃ N : Cover Θ (.prod GalQ), AtPrimes W.splitting N.act.periods (Flow.snd GalQ)) ⟨_, atPrimes_tower⟩ c

theorem exists_curve [Integers.Large L] (Θ : Integers.Theta L) : ∃ (L' : Lin) (_ : World L') (_ : Integers.Large L') (R : Realisation Θ.cover L'),
    Saturated L' ∧ HasCurve (Θ.map R.ext.weak) := by
  obtain ⟨L', _, _, R, sat, swaps, -⟩ := RankTwoForms.exists_saturated_realisation Θ.cover Set.countable_empty
  exact ⟨L', _, ‹_›, R, sat, ⟨R.base, swaps, ((R.base.hasZeros (Join.weilBound ℚ).zeta).out (GaloisCurveConstruction.arithmetic (GaloisCurveConstruction.toBase R))).binomial⟩, fun _ => rfl⟩

theorem exists_zoned : ∃ (L : Lin) (_ : World L) (_ : Arith L), Zoned (matrices L) := by
  obtain ⟨L₀, _, ⟨A₀⟩⟩ := Grand.exists_arith
  obtain ⟨L₁, _, φ, -, large, copies⟩ := GaloisCurveConstruction.exists_large (thetaCode L₀).primes Integers.Large.swaps
  have := copies.saturated large.swaps
  let A₁ := Arith.map φ
  obtain ⟨Δ, h⟩ := exists_stages (matrices L₁)
  obtain ⟨L₂, _, ψ, swaps, z⟩ := h.exists_zoned large.swaps
  obtain ⟨L₃, _, χ, -, _, -⟩ := GaloisCurveConstruction.exists_large (ψ.weak.primes (thetaCode L₁).primes) swaps
  obtain ⟨Zn, mx, fits⟩ := z.map χ
  exact ⟨L₃, _, Arith.map (χ.comp ψ), Zn, mx, fits.primes, fits.part⟩

theorem exists_zoned_saturated_hasCurve_spread : ∃ (L : Lin) (_ : World L) (_ : Arith L), Zoned (matrices L) ∧ Saturated L ∧ HasCurve (thetaCode L) ∧
    Spread (thetaCode L) (thetaCode L).primes := by
  obtain ⟨L₀, _, _, z⟩ := exists_zoned
  obtain ⟨L₁, _, _, R₁, -, c₁⟩ := exists_curve (thetaCode L₀)
  let A₁ := Arith.map R₁.ext
  obtain ⟨L₂, _, _, R₂, sat, c₂⟩ := exists_curve (thetaCode L₁)
  let A₂ := Arith.map R₂.ext
  exact ⟨L₂, _, A₂, (z.map R₁.ext).map R₂.ext, sat, c₂, spread_of_periods R₂ (periods_arith c₁) (periods_arith (L := L₂) c₂)⟩

end AbelianMotives.BaseExistence₄
