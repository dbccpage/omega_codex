import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.Defs
import Gln.Motives.AbelianVarieties.Model.EmbeddedSystem
import Gln.Motives.AbelianVarieties.Shtukas.Model.ReductionsAnyDepth
import Gln.Motives.AbelianVarieties.Model.Average.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Z : ModelOverPrimes.Zones L}

structure HeightedPlaceSystem.In (𝒲 : HeightedPlaceSystem) (S : ModelOverPrimes.Sites Z.D) extends 𝒲.toSystem.In L where
  ht_eq {Ω} (X : 𝒲.L Ω) : 𝒲.ht X = extendedHeight (sub X)
  hn_eq {Ω} {C : AlgebraicPrime → GaussianFoundations.Flag (𝒲.L Ω)} : AlgebraicPrime.Simple C → GaussianFoundations.Flag.map (𝒲.hn C) sub = Z.hn fun v => GaussianFoundations.Flag.map (C v) sub
  place : ModelOverPrimes.Site S × GalQ → 𝒲.Place
  law : MeasurePreserving place (volume.prod haar) volume
  onto : Function.Surjective place
  site : 𝒲.Place → ModelOverPrimes.Site S
  site_place (x) : site (place x) = x.1
  law_site : MeasurePreserving site
  char_site (ω) : 𝒲.char ω = (site ω).pri.p
  prime_site (ω) : 𝒲.pri ω = (site ω).pri
  red_eq (ω Δ Ω) : ∃ e : GaussianFoundations.Flag.Map ((𝒲.R ω Δ).L Ω) ((site ω).Red Δ), GaussianFoundations.Flag.Map.IsEmb e ∧ ∀ X, e ((𝒲.red ω Δ).sub X) = (site ω).red Δ (sub X)

theorem HeightedPlaceSystem.In.len_eval {𝒲 : HeightedPlaceSystem} {S : ModelOverPrimes.Sites Z.D} (I : 𝒲.In S) (ω Δ) {Ω} (p : Formula (𝒲.L Ω)) :
    GaussianFoundations.rk (p.eval (𝒲.red ω Δ).sub) = (I.site ω).share Δ (Model.rename I.sub p) := by
  obtain ⟨e, h, k⟩ := I.red_eq ω Δ Ω
  rw [← ModelOverPrimes.Site.len_eval_red, Model.eval_rename, ← funext k, ← Model.map_eval e h.inf h.sup, h.rk_eq]

end ShtukaTheory
