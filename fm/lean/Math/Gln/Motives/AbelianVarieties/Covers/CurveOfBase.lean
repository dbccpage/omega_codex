import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.ColoursFromCover
import Gln.Motives.AbelianVarieties.Covers.Periods
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter ShtukaTheory.ModelOverPrimes
open AbelianMotives (Z kappa logPrime QGroup)
open AbelianMotives.Cloth (IsRed CurveSquareRulesPrice Realised Almost)
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto IsPart)
open GaussianFoundations.Crossings (IsFrob)
open GaussianFoundations.Integers (PrimePlace)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open ShtukaTheory.Scaling (Indep)
open scoped ENNReal
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {S : Sites Zn.D} {𝒲 : HeightedPlaceSystem} {𝒵 : Flow}
  {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}

open GaussianFoundations.SlidingFunctions GaussianFoundations.Motives.GaloisCurveConstruction AbelianMotives.Periods in
theorem fit_curve_of_base (B : AbelianMotives.Base) : Fit B.zones B.R.curve B.E.galois := by
  have := B.ground.large
  have ord := B.spread.ord_eq B.R
  refine ⟨B.tied, fun k _ S ι U => ?_, fun π p θ U lie five f u => ?_⟩
  · obtain ⟨w, π, h⟩ := B.packets.theorems.one U
    refine ⟨w, π, h.weight, (roots_of_inClass h).mono fun p H => ?_⟩
    have same : GaussianFoundations.Integers.placesOver (B.R.ext.weak.primes B.Θ.primes) p = AbelianMotives.Cloth.above B.R.curve p :=
      withDensity_congr_ae ((ord p).mono fun v e => congrArg ENNReal.ofReal e)
    rw [← same]
    exact (ae_stab B.R (Packets.isClosed_orbit (B.ground.tower B.E) (p := p) (z := (B.ground.tower B.E).cls p) (H := ⊤) isOpen_univ)
      ((ae_inClass B.ground B.E p).mono fun v h u m e => (h u m e).imp fun g i => ⟨trivial, i⟩)).mono
        fun v h u m e => H u ((h u m e).imp fun g i => i.2)
  · obtain ⟨C, inside, frob, -, -, good⟩ := B.spread.exists_curve B.R (Curves.choice B.E) π lie
    have eq : ∀ᵐ v ∂GaussianFoundations.Integers.placesOver (B.R.ext.weak.primes B.Θ.primes) p, ∀ z ∈ B.R.curve.stab v, B.Z.pos z = Real.log p → π z = θ v :=
      FiniteCoverTheory.Square.Build.ae_over.2 ((f.eq.and (ord p)).mono fun v h k => h.1 (h.2 ▸ k))
    have both := (B.spread.ae_hasLength B.R p).and eq
    have g : p ∈ C.good := (good p).2 <| both.mono fun v ⟨l, h⟩ z m e => by
      obtain ⟨x, n, t⟩ := l.mem
      have := (h (z * x) (mul_mem m n) (by rw [B.Z.pos_mul, e, t, zero_add])).trans (h x n t).symm
      rwa [map_mul, mul_eq_right] at this
    have me := π.hom.continuous.measurable
    obtain ⟨m, V, n, e⟩ := isPart B.R (θ := fun v => π (B.E.θ (p, v))) (me.comp ((Curves.choice B.E).measurable p)) f.measurable
      ((ae_period inside g).mono fun v h z m e => (h z m e).trans (congrFun frob _))
      (both.mono fun v ⟨l, h⟩ => l.mem.imp fun z k => ⟨k.1, k.2, h z k.1 k.2⟩) u ((B.ground.tower B.E).isPart p (me u))
    refine ⟨m, V, n, ?_⟩
    filter_upwards [e, ord p, B.tied.ord_eq p five] with v a b c
    rw [a]
    by_cases i : v ∈ θ ⁻¹' U
    · rw [indicator_of_mem i, indicator_of_mem i, b, c]
    · rw [indicator_of_notMem i, indicator_of_notMem i]

end ShtukaTheory.Positive.Cover
