import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.SpacesOfReadings
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.EmbeddingsHeights
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)

structure System.In (S : System) (L : Lin) [GaussianFoundations.World L] where
  sub {Ω} : GaussianFoundations.Flag.Map (S.L Ω) (L.Sub Unit)
  embed (Ω) : GaussianFoundations.Flag.Map.IsEmb (sub : GaussianFoundations.Flag.Map (S.L Ω) _)
  sites : Set GaussianFoundations.Site
  countable : sites.Countable
  on_sub {Ω} [Finite Ω] [Nonempty Ω] (X : S.L Ω) : On sites (sub X)
  iso {Ω Ω'} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') : ∃ τ : Aut L, On sites (Aut.graph τ) ∧ ∀ X, sub (S.map e X) = τ • sub X
  prod (Ω Ω') [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] : ∃ φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit), IsProd φ ψ ∧
    (∀ X : S.L Ω, sub (S.inl Ω' X) = φ (sub X)) ∧ ∀ Y : S.L Ω', sub (S.inr Ω Y) = ψ (sub Y)
  clear {Ω ι} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} (c t) : IsChart q → extendedHeight (sub (Ω := Ω) ((S.chart q c) t)) = 0
  full (Ω) {Y : L.Sub Unit} : (∀ σ τ : Aut L, (∀ X : S.L Ω, σ • sub X = τ • sub X) → σ • Y = τ • Y) →
    (∀ (τ : Aut L) (T : Set GaussianFoundations.Site), T.Countable → (∀ X : S.L Ω, On T (τ • sub X)) → On T (τ • Y)) → ∃ X : S.L Ω, sub X = Y

end ShtukaTheory
