import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.Degree
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.FlatChain
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.Links.Existence
import Gln.GaussianModel.RationalPoints.Construction.Plane.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Filter Topology Plane
open scoped NNReal
variable (k : Type) [Field k] [Ground k] [Uncountable k] [CharZero k] {L₀ L : Lin} [World L₀] [World L] [Module k L.M] [Scalars k L] [Sheaves L] [Places L]
  {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {π : c.spectrum.Zero} {e : c.spectrum.N}
  (φ : Ext L₀ L) (const : ∀ {X : L₀.Sub Unit}, Neutral X → c.C (φ X)) (hard : Hard L₀) (minimal : e.Minimal π)
include const hard minimal

theorem exists_hasBoundedMoments : ∃ w, HasBoundedMoments (Chained.member (k := k) (e := e)) w := by
  have := Recording.halves (L := L) k
  obtain ⟨C, pos, setup⟩ := exists_setup k φ const hard
  obtain ⟨b, ⟨T⟩⟩ := exists_tuned minimal
  obtain ⟨β, pβ, term⟩ := exists_term e b pos T.bound_nonneg
  have key (j : ℕ) : ∃ w : Mixture (Chained k e), w.eval (fun S => rk (⊤ : S.Sub)) = 1 ∧ w.eval (·.member.warmth) ≤ 1 / (j + 1) ∧
      β ≤ w.eval (fun S => S.member.gauss S.member.forgets) ∧ ∀ σ m, w.eval (fun S => S.member.gauss (S.member.moment σ m)) ≤ (exists_moment_le m).choose := by
    obtain ⟨N, term⟩ := term (1 / (j + 1)) (by positivity)
    obtain ⟨K, loss⟩ := T.loss k N
    obtain ⟨η, pη, term⟩ := term K
    obtain ⟨n, pn, s, rec⟩ := ((eventually_gt_atTop 0).and (setup b N η pη)).exists
    obtain ⟨W, f, h⟩ := term pn (fun ρ => T.realises k s ρ) ((s.binomial k).and rec) (loss s pn pη.le rec)
    have p : (0 : ℝ) < Nat.card s.ι := Nat.cast_pos.2 Nat.card_pos
    refine ⟨(Nat.card s.ι : ℝ≥0)⁻¹ • ∑ ρ, Mixture.dirac ⟨T.sheaf k s ρ, W ρ, f ρ, scale s.h.R⟩, ?_⟩
    simp only [Mixture.eval_smul, Mixture.eval_sum, Mixture.eval_dirac, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ p, le_inv_mul_iff₀ p, inv_mul_eq_one₀ p.ne']
    exact ⟨h.rank.symm, h.sumLeMulEpsilon, h.forgets, h.moments⟩
  choose w rank cold forgets moments using key
  exact ⟨w, rank, squeeze_zero (fun _ => Mixture.eval_nonneg _ fun _ => sum_nonneg fun _ _ => add_nonneg ENNReal.toReal_nonneg (by positivity)) cold
    tendsto_one_div_add_atTop_nhds_zero_nat, ⟨β, pβ, .of_forall forgets⟩, fun σ m => ⟨_, (moments · σ m)⟩⟩

theorem exists_flats : Nonempty (Flats k e) := by
  obtain ⟨w, h⟩ := exists_hasBoundedMoments k φ const hard minimal
  obtain ⟨D, pos, W, flat, split, q⟩ := h.exists_flat_bounded minimal
  exact ⟨D, pos, W, flat, split, fun n p m => ((q n).choose_spec.2 p m).2.1, fun n p m => ((q n).choose_spec.2 p m).2.2⟩

end GaussianFoundations.Points.Construction.GaussianMixingBounds
