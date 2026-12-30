import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Main
import Gln.Motives.AbelianVarieties.Covers.CurveOfBase
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Sheaves.Main
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Restriction.Main
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Limit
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

theorem restrictionTheorem : RestrictionTheorem := fun {_ _ k} means dense coords stages =>
  have cells := Sheaves.hasCells coords
  have ⟨_, h⟩ := Restrict.holds cells (Sheaves.graphSheaves means cells k) (Sheaves.horizontalSheaves means cells k) stages
  ⟨_, h.isCover means dense⟩

theorem covered (B : AbelianMotives.Base) {S : Sites B.zones.D} [Layers S] {𝒲 : HeightedPlaceSystem} (I : 𝒲.In S) (m : Motive) : Covered 𝒲 m :=
  covered_of restrictionTheorem (fit_curve_of_base B) I m

end ShtukaTheory.Positive.Cover
