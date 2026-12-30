import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.Main
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Means.PlaceAverages
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Stage.Composita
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

theorem covered_of (restrict : RestrictionTheorem) (F : Fit Zn c γ) (I : 𝒲.In S) [Layers S] (m : Motive) : Covered 𝒲 m := by
  obtain ⟨G, π₀, r, real, embeds, coords, ⟨A⟩, m', A', e, top, all, inj⟩ := Realise.exists_cover F m
  obtain ⟨_, _, _, _, _, rules, carries⟩ := exists_colours F I π₀ embeds.lie m.V.S
  obtain ⟨k, stages⟩ := hasStages F.toTied carries real embeds coords m.V.two m.V.three
  obtain ⟨K, cover⟩ := restrict rules (Realise.dense F.toTied carries) coords stages
  obtain ⟨R, -⟩ := Realise.Form.exists_real (h := carries) A F.toTied rfl
  obtain ⟨R', full⟩ := Realise.Form.exists_real (h := carries) A' F.toTied e
  exact ⟨_, K, cover, ⟨R⟩, m', R', full top all inj⟩

end ShtukaTheory.Positive.Cover
