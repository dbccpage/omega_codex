import Gln.GaussianModel.Foundations.Lines.Correspondences.BridgeComposition

noncomputable section
namespace GaussianFoundations.Lines.Corr
open Filter Topology ENNReal
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j k l : Λ} {X X' : L} {G : Graded L i} {B : Tripod L k} {B' : Tripod L l}
  {w s t : ℝ} {D : ℝ → L}

def stripsAt (G : Graded L i) (H : Graded L k) (w : ℝ) : Ultrafilter (L × ℝ) :=
  (Ultrafilter.of (𝓝[>] (0 : ℝ))).map fun δ => (G.strip H (w - δ) w, δ)

theorem eventually_stripsAt {q : L × ℝ → Prop} (h : ∀ δ > 0, q (G.strip B.1 (w - δ) w, δ)) : ∀ᶠ p in stripsAt G B.1 w, q p :=
  Ultrafilter.of_le (𝓝[>] (0 : ℝ)) (eventually_nhdsWithin_of_forall h)

namespace Bridge
variable (b : Bridge i j ∅ B B')

theorem corresponds_of_rank (e : b.strips = stripsAt G B.1 w) (a : ℝ) (x : FinRank {i} X) (y : FinRank {j} X')
    (r : rank {i} X = .ofReal (G.unit * a)) {u} (r' : rank {j} X' = .ofReal (u * a)) (hu : B'.unit * u = B.unit * G.unit)
    (h : ∀ δ > 0, 2 * δ < a → ∃ J, Lies {i, k} J ∧ J ≤ meet B B' (G.strip B.1 (w - δ) w, δ) X X' ∧
      G.unit * B.unit * ((a - 2 * δ) * δ) ≤ rk {i, k} J) : b.corr X X' := by
  rw [b.toCorrespondence_iff x y, r, r', ← ofReal_mul B.unit_pos.le, ← ofReal_mul B'.unit_pos.le, ← mul_assoc, ← mul_assoc, hu, and_self]
  obtain n | p := le_or_gt a 0
  · simp [ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_pos B.unit_pos G.unit_pos).le n)]
  have lim := b.tendsto_overlap X X'
  rw [e, stripsAt, Ultrafilter.coe_map, tendsto_map'_iff] at lim
  have c : Continuous fun δ : ℝ => ENNReal.ofReal (B.unit * G.unit * (a - 2 * δ)) := continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto_of_tendsto ((c.tendsto' 0 _ (by simp)).mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)) lim
    (Ultrafilter.of_le (𝓝[>] (0 : ℝ)) ?_)
  filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with δ m
  obtain ⟨J, hJ, le, big⟩ := h δ m.1 (by linarith [m.2])
  rw [Function.comp, ENNReal.le_div_iff_mul_le (.inl (ofReal_pos.2 m.1).ne') (.inl ofReal_ne_top), ← ofReal_mul' m.1.le]
  exact (ofReal_le_of_le_toReal (le_trans (by linarith) big)).trans (rank_mono _ le hJ (b.lies_meet (by legs) x.lies y.lies))

theorem corresponds_deg_inf_x (e : b.strips = stripsAt G B.1 w) (hs : 0 ≤ s) (ht : t ≤ w) (y : FinRank {j} X') {u}
    (r : rank {j} X' = .ofReal (u * (t - s))) (hu : B'.unit * u = B.unit * G.unit)
    (le : G.deg t ⊓ G.x s ⊓ (B.deg (w - s) ⊓ B.x (w - t)) ≤ X') : b.corr (G.deg t ⊓ G.x s) X' := by
  have := G.unit_pos; have := B.unit_pos; have ne := b.ne
  refine b.corresponds_of_rank e _ (by legs) y (G.rank_piece t hs) r hu fun δ p lt =>
    ⟨G.deg (t - δ) ⊓ G.x s ⊓ G.strip B.1 (w - δ) w, by legs, ?_, ?_⟩
  · have h {J} (m : J ≤ G.deg (t - δ) ⊓ G.x s ⊓ G.strip B.1 (w - δ) w) : J ≤ G.deg t ⊓ G.x s ⊓ (B.deg (w - s) ⊓ B.x (w - t)) := by
      simp only [le_inf_iff, G.terms_deg B.1 ne, G.terms_deg' B.1 ne, G.terms_x B.1 ne, G.terms_x' B.1 ne, G.terms_total_deg B.1 ne,
        G.terms_total_x B.1 ne, ← forall₂_and] at m ⊢
      intro q h
      obtain ⟨⟨_, _⟩, _, _⟩ := m q h
      and_intros <;> linarith
    exact le_inf (le_inf inf_le_right (le_sup_of_le_left ((h le_rfl).trans inf_le_left))) (le_sup_of_le_left ((h le_rfl).trans le))
  · rw [G.rk_piece_strip B.1 ne hs (by linarith) (by linarith) (by linarith)]
    gcongr _ * ?_; nlinarith

theorem corresponds_deg_inf_m {U : Tripod L i} (V : Tripod L j) (e : b.strips = stripsAt U.1 B.1 w) (hu : B'.unit * V.unit = B.unit * U.unit)
    (le : U.deg w ⊓ B.deg w ≤ V.deg w) (d : U.IsGraph B D) (box : Box D V.m B'.m) (c : ℝ) :
    b.corr (U.deg w ⊓ U.m c) (V.deg w ⊓ V.m c) := by
  wlog hc : 0 ≤ c generalizing c
  · simpa only [U.flag_m.top, V.flag_m.top, le_refl, le_of_not_ge hc] using this 0 le_rfl
  have := U.unit_pos; have := B.unit_pos
  refine b.corresponds_of_rank e _ (by legs) (by legs) (U.flip.rank_piece w hc) (V.flip.rank_piece w hc) hu fun δ p lt =>
    ⟨D (c + δ) ⊓ U.strip B.1 (w - δ) w, by legs, ?_, ?_⟩
  · have h : D (c + δ) ⊓ U.strip B.1 (w - δ) w ≤ U.deg w ⊓ B.deg w := inf_le_right.trans (inf_le_left.trans (U.total_deg_le B.1 w))
    have cut {i k : Λ} (U : Tripod L i) (B : Tripod L k) (ne : i ≠ k) : U.deg w ⊓ (U.m c ⊔ B.m δ) ≤ U.deg w ⊓ U.m c ⊔ B.m δ := by
      rw [Exact.inf_mixed {i}]; exact sup_le_sup_left inf_le_right _
    exact le_inf (le_inf inf_le_right ((le_inf (h.trans inf_le_left) (inf_le_left.trans (d.box c δ))).trans (cut U B b.ne)))
      ((le_inf (h.trans le) (inf_le_left.trans (box c δ))).trans (cut V B' b.symm.ne))
  · rw [d.rk_strip (by linarith) (by linarith) (by linarith)]
    gcongr _ * ?_; nlinarith

end Bridge
end GaussianFoundations.Lines.Corr
