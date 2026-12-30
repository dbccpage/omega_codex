import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders

namespace SteinbergRankThree.Gauss.Upper
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped ENNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {σ : Shape F} {ζ : B.Pt} {N A N' A' : F.Sub Unit} {Y : B.κ.Sub Unit} {a s e : ℝ}

theorem exists_copy (n : k N) (h : sys N A = sys N' A') (l : Y ≤ B.c N) : exc N' A' = exc N A ∧ ∃ Y' ≤ B.c N',
    (∀ z : B.Pt, z.type (N' ⊓ A', Y') = z.type (N ⊓ A, Y)) ∧
      ∀ (w : B.Arc) (θ), excMod θ (w.j Y') (w.x (N' ⊓ A')) = excMod θ (w.j Y) (w.x (N ⊓ A)) := by
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 h
  rw [← (perm g).map_inf, B.c.map_perm g n]
  exact ⟨by simp, perm g Y, (perm g).mono l, fun z => by simp only [Fibre.Pt.type, z.x.map_perm, z.j.map_perm, Emb.excess_hom_eq],
    fun w θ => by rw [w.x.map_perm, w.j.map_perm, excMod_perm]⟩

theorem kills_copy (h : σ.Kills ζ N A a s e) (n : k N) (c : sys N A = sys N' A') : σ.Kills ζ N' A' a s e :=
  h.imp fun _ h => ⟨h.1, h.2.mono fun _ ⟨_, l, h⟩ => let ⟨r, Y, l, x, y⟩ := exists_copy n c l; ⟨Y, l, by simpa only [r, x, y] using h⟩⟩

theorem mul_le_ord {w : B.Arc} {d : ℝ≥0∞} {r : ℝ} (h : ∀ θ > 0, .ofReal θ ≤ d → excMod θ (w.j Y) (w.x A) ≤ e) :
    .ofReal (r - e) * d ≤ w.ord r A Y := by
  refine ENNReal.mul_le_of_forall_lt fun x hx y hy => ?_
  obtain rfl | p := eq_zero_or_pos y
  · simp
  have t := ENNReal.toReal_pos p.ne' hy.ne_top
  have q := ENNReal.ofReal_toReal hy.ne_top
  grw [← Fibre.Arc.le_ord t, h _ t (q.trans_le hy.le), ENNReal.ofReal_mul t.le, q, hx, mul_comm]

end SteinbergRankThree.Gauss.Upper
