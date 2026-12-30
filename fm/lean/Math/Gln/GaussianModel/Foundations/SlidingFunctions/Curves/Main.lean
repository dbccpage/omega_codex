import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Covers
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.FrobeniusElements

namespace GaussianFoundations.SlidingFunctions
open Motives

theorem exists_ground_spectral : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : GaussianFoundations.Integers.Theta L) (F : Frobenii Θ.primes), Ground Θ F ∧
    ∀ {Z : Flow} (E : Extension Θ F Z), ∃ T : Tower Θ.primes Z, T.toFrobenius = E.toFrobenius ∧ T.HasLFunctions ∧ ∃ M : Motives.Tower F E.act, T.Curves M ∧
      ∀ (Z' : Flow) (q : Onto Z Z') (h), Curves.Spectral (M.curve q h).toCurve ∧ ∃ N, (M.curve q h).BelongsTo N ∧ Restriction E.toCover N q := by
  obtain ⟨L, _, _, _, Θ, F, l, r, e, s⟩ := Curves.exists_supplies
  refine ⟨L, _, _, _, Θ, F, ⟨l, r, s.appendix, e, fun E => ?_⟩, Curves.exists_tower s.spread⟩
  obtain ⟨T, a, b, M, c, d⟩ := Curves.exists_tower s.spread E
  exact ⟨T, a, b, M, c, fun _ q h => (d _ q h).2⟩

theorem exists_ground : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : GaussianFoundations.Integers.Theta L) (F : Frobenii Θ.primes), Ground Θ F :=
  let ⟨L, _, _, _, Θ, F, G, _⟩ := exists_ground_spectral; ⟨L, _, _, _, Θ, F, G⟩

end GaussianFoundations.SlidingFunctions
