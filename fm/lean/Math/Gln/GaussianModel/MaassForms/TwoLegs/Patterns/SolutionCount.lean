import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.BubblesAreBoxes
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.BlockComparison
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.MarkedLine.Main
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.Bubbles.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Main

noncomputable section
namespace Maass.Legs.Patterns
open GaussianFoundations Finset Box
open GaussianFoundations.Ideles (Place pnorm IsRadius)
open scoped Classical BigOperators
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓑 : Blocks F L} {c : ℝ}

def Tilted (X : F → L.Sub Unit) (A : Finset F) (c : ℝ) : Prop := ∃ Z, ∀ b ∈ A, rk Z / 2 + c ≤ rk (Z ⊓ X b)

theorem count_two (X : 𝓑.Line) (h : X.unmarkedPoints₂ = ∅) : X.count 1 2 = rk (X.sections 2 #X.pts) / #X.pts / 4 := by
  obtain ⟨o, n⟩ := Infinite.exists_notMem_finset X.pts
  simp [Blocks.Line.count, ← Blocks.Lines.sum_rk_step X _ _ (X.mark_eq_top n), h, expect_eq_sum_div_card, sum_range_succ]; ring

theorem Tilted.le_rk {X : 𝓑.Line} (h : Tilted X.mark X.pts c) (f : 𝓑.sites.Countable) : 2 * c * #X.pts ≤ rk (X.sections 2 #X.pts) := by
  obtain ⟨Z, h⟩ := h
  obtain ⟨o, n⟩ := Infinite.exists_notMem_finset X.pts
  obtain ⟨T, l, t, on⟩ := On.exists_countable_family fun b : X.pts => X.off b
  obtain ⟨U, u, d, z⟩ := exists_on_union T Z
  obtain ⟨g, fix, new⟩ := exists_copy t u f d
  have k := (Blocks.Lines.sumExcessStep₂ X 2 #X.pts (X.mark_eq_top n) (On.mono (On.copy z fix) (Set.union_subset l new.subset_compl_left))).trans
    (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (rk Z / 2 - c) fun b m => by
      rw [← On.fixed (on ⟨b, m⟩) fix, excess_eq_rank_sub_rank_inf₂, ← (perm g).map_inf, Emb.rk_eq, Emb.rk_eq]; linarith [h b m]) (Nat.cast_nonneg 2))
  have := card_nsmul_le_sum (range #X.pts) _ _ fun j _ => rk_le_rk_add_excess (perm g Z) (X.step 2 o j)
  rw [sum_add_distrib, Blocks.Lines.sum_rk_step X _ _ (X.mark_eq_top n)] at this
  simp only [card_range, nsmul_eq_mul, Emb.rk_eq, Nat.cast_ofNat] at this k; linarith

theorem exists_sum_le [HasBlocks] (𝓦 : Wide τ F L) : ∃ C > 0, ∀ {X : Marked F L} {ρ r h c s} {θ : Place F → ℤ} {n : Place F → ℝ} {S : Finset _},
    X.support.Nonempty → IsRadius X.support ρ r → 0 ≤ r → 0 < s → (∀ p ∈ S, Bubbling X.support ρ p (θ p) (n p) h) →
    (∀ p ∈ S, ∀ a ∈ X.support, Tilted X (X.support.filter (Close p (θ p) a)) c) →
      (∑ p ∈ S, h * n p * Real.log (pnorm p)) * ((c - count 𝓦.toMatrices X s (s * #X.support / 2) / (s * #X.support)) / 2 - C * h) ≤ C * r := by
  refine ⟨2 * Module.finrank ℚ F + 10, by positivity, fun {X ρ r h c s θ n S} ne rad r0 ps bub tilt => ?_⟩
  obtain ⟨T, t, on⟩ := exists_on_family fun b : X.support => X b
  obtain ⟨𝓑, d, size⟩ := HasBlocks.out 𝓦 (half_pos ps) t
  let Y := X.line 𝓑 (fun b => by
    by_cases m : X b = ⊤; exacts [m ▸ Class.top _, On.compl (on ⟨b, X.mem_support.2 m⟩) d.symm]) X.support le_rfl
  have pts p a : (Y.bubble p (θ p) a).pts = X.support.filter (Close p (θ p) a) := by ext; simp [Y, Blocks.Line.bubble, Close]
  have e : Y.count 1 2 = count 𝓦.toMatrices X s (s * #X.support / 2) / (s * #X.support) / 2 := by
    have := size.rk_sections (X := X) (Y := Y) #Y.pts rfl two_pos
    rw [count_two _ (by ext; simp [Y]), show count 𝓦.toMatrices X s (s * #X.support / 2) = _ from .trans (by congr 1 <;> simp [Y] <;> ring) this.symm]
    rw [show (#Y.pts : ℝ) = #X.support from rfl]; field_simp; ring
  refine le_trans ?_ ((Blocks.bubbles (𝓜 := 𝓑)).sum_drop Y (θ := θ) (s := n) (h := h) 1 2 S rad r0 fun p m =>
    have b := bub p m
    ⟨b.n_pos, b.h_pos, by push_cast; linarith [b.one_le], b.valuation_le, by simpa only [pts] using! b.le_card, by simpa only [pts] using! b.radius⟩)
  rw [sum_mul]
  refine sum_le_sum fun p m => mul_le_mul_of_nonneg_left ?_ (mul_pos (mul_pos (bub p m).h_pos (bub p m).n_pos) (Theta.log_pnorm_pos p)).le
  rw [Blocks.Line.drop, e, sub_div]; gcongr
  refine le_expect ne fun a i => ?_
  obtain ⟨Z, z⟩ := tilt p m a i
  have := Tilted.le_rk (X := Y.bubble p (θ p) a) (c := c) ⟨Z, fun b k => by
    rw [pts] at k; exact (z b k).trans_eq (by congr 2; exact (ite_eq_left (mem_filter.1 k).2).symm)⟩ size.finite.countable
  rw [← le_div_iff₀ (pts p a ▸ (bub p m).n_pos.trans_le ((bub p m).le_card a i))] at this
  rw [count_two _ (by ext; simp +contextual [Y, Blocks.Line.bubble])]; linarith

end Maass.Legs.Patterns
