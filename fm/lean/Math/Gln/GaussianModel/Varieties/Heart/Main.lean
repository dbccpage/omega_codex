import Gln.GaussianModel.Varieties.Heart.Cut.Main

namespace GaussianVarieties.Heart
open GaussianFoundations.Laurent

theorem exists_bundleTriple_good (R : Type) [OpField R] [Algebra Qbar R] [RamanujanBound.IsHard (lin R)] (S : Blocks) (a₀ : ℤ) (L : ℕ) :
    ∃ (K : Probes R S.width) (C : ℝ) (grid : Finset ℤ), K.Good S L C a₀ grid := by
  obtain ⟨m, ⟨v, setup⟩, improvable_bound, regularises⟩ := ((eventually_setup (S.var Qbar) R).and <| (eventually_improvable_bound S R).and (eventually_regularises S R)).exists
  obtain ⟨c, _⟩ := exists_gt (m + (m + S.width) + (S.width + 3 + 2) * (m + S.width) + a₀.toNat + 3)
  obtain ⟨s, _, start, small, rig⟩ := exists_scale S R (v + (4 * S.width + 2 * L + 12))
  replace setup := setup s (by omega) start small
  let P : ThreeBundles R m s L := ⟨(rig _ (by omega) _ (by simp)).some, (rig _ (by omega) _ (by simp)).some, (rig _ (by omega) _ (by simp)).some, c, by omega, by omega, by omega⟩
  have : P.c = c := rfl
  obtain ⟨N, balances⟩ := P.balances rfl setup (by omega)
  obtain ⟨C, big, regularises, balances⟩ := ((Filter.eventually_ge_atTop 20).and <| (regularises P _ rfl setup).and balances).exists
  exact ⟨_, C, _, by linarith, fun p => by have := P.src.le p; have := P.tgt.le p; have := P.mid.le p; dsimp only [Bundle.shift]; omega,
    fun _ h => by rw [Finset.mem_Icc] at h; omega, fun p _ => P.mid.K.rank_pos (P.mid.ne_zero start) p, improvable_bound P _ rfl setup C big, regularises, balances⟩

end GaussianVarieties.Heart
