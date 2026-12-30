import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AwayFromInfinity
import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.BaseDivisors
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.BandTests

noncomputable section
namespace FormsAsCovers.Summit.Generic
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space NumberField Fibres
open Grand (HasField Fld)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)
variable {P : Type} [Divisors P] {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] [NeZero N] [NeZero n] {pr : P → Pair n} {σ C : ℝ} {ψ : ℝ → ℝ}
  {W v : P → ℝ} (places : FormsAsCovers.Tests.Hecke.Places (sharp pr) (fun p => (pr p).chain) fun p => graph (pr p).det) (level : IsConvex fun p => (pr p).chain.zp N)
include places level

theorem isConcaveBand (div : W ∈ (whole P).Div) (cv : IsConvex v) (concave : ∀ p ∈ sharp pr, 0 < W p → v p = -W p) (pos : 0 < C)
    (le : ∀ p s, |s - σ| ≤ 1 / 4 → graph (pr p).det s ≠ 0 → W p ≤ C * graph (pr p).det s) : IsConcaveBandAtFinitePlaces ((W - C • fun p => (pr p).chain.zp N) ⊔ 0) N pr σ := by
  have d := sup_div (sub_mem div (Submodule.smul_mem _ C (mem_div (Y := whole P) level))) (zero_mem _)
  have nn (p) : 0 ≤ (pr p).chain.zp N := le_max_right ..
  refine ⟨d, le_sup_right, ⟨_, ⟨_, cv.add (level.const_mul pos.le), rfl⟩, fun p q => ?_⟩, C, on_div d, fun _ => le_max_right .., pos, fun i p q m l => ?_⟩
  · replace q : 0 < W p - C * (pr p).chain.zp N := (lt_max_iff.1 q).resolve_right (lt_irrefl 0)
    change -max (W p - C * (pr p).chain.zp N) 0 = v p + C * (pr p).chain.zp N
    rw [max_eq_left q.le, concave p p.2 (by nlinarith [nn p])]; ring
  have t := i.lt_graph places q
  refine le_of_le_of_eq (max_le ?_ (mul_pos pos (sub_pos.2 t)).le) (congrArg (C * ·) (i.add_main q m).symm)
  exact (sub_le_sub_right (le p _ l ((nn p).trans_lt t).ne') _).trans (mul_sub ..).ge

theorem isConcaveBand_inf {u} (a : u ∈ Grand.Limit.units P) (b : v ∈ Grand.Limit.units P) (pos : 0 < C)
    (le : ∀ p s, |s - σ| ≤ 1 / 4 → graph (pr p).det s ≠ 0 → min (u p) (v p) ≤ C * graph (pr p).det s) : IsConcaveBandAtFinitePlaces ((u ⊓ v - C • fun p => (pr p).chain.zp N) ⊔ 0) N pr σ :=
  have cv : IsConvex (-(u ⊓ v)) := neg_inf u v ▸ .max (.of_unit (neg_mem a)) (.of_unit (neg_mem b))
  isConcaveBand places level (neg_mem_iff.1 (mem_div (Y := whole P) cv)) cv (fun _ _ _ => rfl) pos le

theorem exists_concaveBand_of_profile (dets : Graph.IsChains fun p => (pr p).det) (smooth : Boundary.Long.IsSmooth ψ) (near : ∀ t, ψ t ≠ 0 → |t - σ| ≤ 1 / 4) :
    ∃ W, IsConvex (-W) ∧ (∀ p, Graph.IsFinite (pr p).det → W p = Graph.band (pr p).det ψ) ∧ IsConcaveBandAtFinitePlaces ((W - fun p => (pr p).chain.zp N) ⊔ 0) N pr σ := by
  obtain ⟨v, cv, e⟩ := (smooth.flat (Ω := {p | Graph.IsFinite (pr p).det}) (d := fun p => (pr p).det) dets fun _ m => by exact m).2
  replace e (p) (m : Graph.IsFinite (pr p).det) : (-v) p = Graph.band (pr p).det ψ := neg_eq_iff_eq_neg.2 (congrFun e ⟨p, m⟩).symm
  refine ⟨-v, by rwa [neg_neg], e, one_smul ℝ (fun p => (pr p).chain.zp N) ▸ isConcaveBand places level (neg_mem (mem_div (Y := whole P) cv)) cv (by simp) one_pos fun p s l ne => ?_⟩
  rw [e p (Graph.isFinite_of_graph (pr p).det_fixed ne), Graph.band, tsum_eq_single s fun t => not_imp_comm.1 fun k => FormsAsCovers.Tests.Global.graph_apart (pr p).det_fixed (left_ne_zero_of_mul k) ne
    (by have := near t (right_ne_zero_of_mul k); have := Real.log_two_gt_d9; grind), mul_comm]
  exact mul_le_mul_of_nonneg_right (smooth.le s) (Graph.graph_nonneg ..)

end FormsAsCovers.Summit.Generic
