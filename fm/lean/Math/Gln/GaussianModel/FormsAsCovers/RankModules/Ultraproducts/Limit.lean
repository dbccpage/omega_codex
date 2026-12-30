import Gln.GaussianModel.FormsAsCovers.RankModules.Ultraproducts.Ultraproduct
import Gln.GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.Main

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Maass (FieldUltraproduct ulim tendsto_rk_ultralimit tendsto_exc_ultralimit tendsto_dist_ultralimit)

local notation "𝒰" => hyperfilter ℕ

namespace KroneckerSequence
variable {k L : ℕ → Lin} [∀ n, Tensor (k n)] [∀ n, Complete (k n)] [∀ n, Products (k n)]
  [∀ n, Tensor (L n)] [∀ n, Complete (L n)] [∀ n, Products (L n)] {ι : Type} {M : KroneckerSequence k ι} {j : ∀ n, SitedFieldEmbedding (k n) (L n)}
  {P P' X : ∀ n, (L n).Sub Unit} {Y : ∀ n, (k n).Sub Unit} {W : Set Site} {γ : ℕ → ℝ} {η η' ρ : ℝ}

theorem matched (t : Tendsto γ 𝒰 (𝓝 0)) (h : ∀ n, (M.term n).Matched (γ n)) : M.lim.Matched 0 := by
  have (n : ℕ) : ∃ e f x : Op (k n), e * e = e ∧ f * f = f ∧ Lies M.sitesᶜ e ∧ Lies M.sitesᶜ f ∧ ‖e‖ = (M.term n).l / 4 ∧ ‖f‖ = 1 / 4 ∧
      x ∈ (M.term n).ring ∧ ‖(M.term n).p * e‖ ≤ ‖(M.term n).q * f * x * ((M.term n).p * e)‖ + γ n ∧
      ‖(M.term n).q * f‖ ≤ ‖(M.term n).q * f * x * ((M.term n).p * e)‖ + γ n := by
    obtain ⟨e, f, x, a, b, c, d, u, v, m, h⟩ := h n
    obtain ⟨T, l, t, o⟩ := (lies_prod.2 ⟨c, d⟩).exists_countable
    obtain ⟨g, s, w⟩ := GaussianFoundations.exists_copy (M.term n).countable t M.countable (Set.subset_compl_iff_disjoint_left.1 l)
    have o := lies_prod.1 ((o.image g).mono w.subset_compl_left)
    refine ⟨g • e, g • f, g • x, by rw [← smul_mul', a], by rw [← smul_mul', b], o.1, o.2, by rwa [rank_smul], by rwa [rank_smul], copy_mem_ring m s, ?_⟩
    rw [← Lies.fixed (M.term n).p_mem.2 s, ← Lies.fixed (M.term n).q_mem.2 s]
    simpa only [← smul_mul', rank_smul] using h
  choose e f x a b c d u v m h h' using this
  have n := tendsto_norm_ultralimitOperator (K := k)
  refine ⟨ultralimitOperator e, ultralimitOperator f, ultralimitOperator x, (map_mul ..).symm.trans (congrArg _ (funext a)), (map_mul ..).symm.trans (congrArg _ (funext b)), lies_ultralimitOperator c,
    lies_ultralimitOperator d, tendsto_nhds_unique ((n e).congr u) (M.tendsto.div_const 4), tendsto_nhds_unique ((n f).congr v) tendsto_const_nhds,
    mem_ring.2 ⟨x, m, rfl⟩, ?_⟩
  simp only [lim_p, lim_q, ← map_mul]
  exact ⟨le_of_tendsto_of_tendsto' (n _) ((n _).add t) h, le_of_tendsto_of_tendsto' (n _) ((n _).add t) h'⟩

theorem shadows (d : Disjoint (M.sites ∪ M.spare) W) (h : ∀ n, (M.term n).IsShadow (j n) W (P n) (Y n)) :
    M.lim.Shadows (.uprod 𝒰 j) W (ulim 𝒰 P) (ulim 𝒰 Y) where
  countable := (h 0).countable
  apart := d
  lies := Maass.on_ultralimit (.of_forall fun n => On.mono (h n).lies (Set.union_subset_union_left _ (M.sites_le n)))
  rk_eq := Maass.rk_ultralimit_eq ((tendsto_rk_ultralimit 𝒰 P).congr fun n => (h n).rk_eq.symm)
  tilt_eq := by
    rw [SitedFieldEmbedding.uprod_ultralimit]; exact tendsto_nhds_unique ((M.tendsto_tilt j _).congr fun n => (h n).tilt_eq) (M.tendsto_tilt j P)
  le f := by
    obtain ⟨C, c, rfl⟩ := exists_definable_terms (fun _ m => exists_ring_off m (h 0).countable (d.mono_left Set.subset_union_left)) f
    rw [SitedFieldEmbedding.uprod_ultralimit, ← Maass.ultralimit_inf, ← Maass.ultralimit_inf]
    exact le_of_tendsto_of_tendsto' (tendsto_rk_ultralimit ..) (tendsto_rk_ultralimit ..) fun n => (h n).le (c n)

theorem eventually_tight (h : M.lim.Tight (.uprod 𝒰 j) (ulim 𝒰 P) 0 (ulim 𝒰 X)) (pos : 0 < ρ) :
    ∀ᶠ n in 𝒰, (M.term n).Tight (j n) (P n) ρ (X n) := by
  obtain ⟨D, f, l⟩ := h.near
  obtain ⟨D, d, rfl⟩ := exists_definable_terms (fun _ => exists_off_ultralimitOperator_eq j) f
  rw [← Maass.ultralimit_inf] at l
  have (n : ℕ) : ∃ a ∈ own (M.term n).toMod, exc (img (up (j n) a) (X n)) (X n) ≤ ρ →
      ∀ a ∈ own (M.term n).toMod, exc (img (up (j n) a) (X n)) (X n) ≤ ρ := by
    by_contra! h
    obtain ⟨-, a, m, l⟩ := h 1 (one_mem _)
    exact l.not_ge (h a m).1
  choose a m worst using this
  have e := h.keeps (ultralimitOperator_mem_own m)
  rw [up_ultralimitOperator, img_ultralimitOperator] at e
  filter_upwards [(tendsto_dist_ultralimit 𝒰 _ _).eventually_le_const (l.trans_lt pos), (tendsto_exc_ultralimit 𝒰 _ _).eventually_le_const (e.trans_lt pos),
    (M.tendsto_tilt j X).eventually_le_const (h.tilt.trans_lt pos)] with n u v w
  exact ⟨⟨D n, d n, u⟩, worst n v _, w⟩

variable [Fintype ι]

theorem eventually_term_twins_of_limit {m} (h : M.lim.HaveIsomorphicGradings (.uprod 𝒰 j) η 0 m (ulim 𝒰 P) (ulim 𝒰 P')) (l : η < η') (pos : 0 < ρ) :
    ∀ᶠ n in 𝒰, (M.term n).HaveIsomorphicGradings (j n) η' ρ m (P n) (P' n) := by
  have one {Q} {P : ∀ n, (L n).Sub Unit} {G : Grading ∅ Q} (F : GradingLim G) (d : dist Q (ulim 𝒰 P) ≤ 0)
      (t : ∀ l, M.lim.Tight (.uprod 𝒰 j) (ulim 𝒰 P) 0 (G.step l)) :
      ∀ᶠ n in 𝒰, dist (F.space n) (P n) ≤ ρ ∧ ∀ l, (M.term n).Tight (j n) (P n) ρ ((F.term n).step l) := by
    filter_upwards [(tendsto_dist_ultralimit 𝒰 F.space P).eventually_le_const (lt_of_le_of_lt (by rwa [F.space_eq]) pos),
      (Finset.Iic G.n).eventually_all.2 fun l _ => eventually_tight ((F.step_eq l).symm ▸ t l) pos] with n u v
    refine ⟨u, fun l => (le_total l G.n).elim (fun b => v l (by simpa)) fun b => ?_⟩
    have := v G.n (by simp)
    rwa [(F.term n).step_of_le (by simpa [F.n_eq])] at this ⊢
  obtain ⟨Q, Q', G, G', a, a', d, d', t, t', iso⟩ := h
  obtain ⟨F⟩ : Nonempty (GradingLim G) := inferInstance
  obtain ⟨F'⟩ : Nonempty (GradingLim G') := inferInstance
  simp only [lim_letter, up_ultralimitOperator] at iso
  filter_upwards [one F d t, one F' d' t', F.nearIso F' iso l] with n u v w
  exact ⟨_, _, F.term n, F'.term n, F.n_eq n ▸ a, F'.n_eq n ▸ a', u.1, v.1, u.2, v.2, w⟩

theorem exists_rational_tilt_eq_and_twins [RamanujanBound.IsHard (FieldUltraproduct 𝒰 k)] (closed : ∀ n, SeparablyClosed (k n)) (t : Tendsto γ 𝒰 (𝓝 0)) (p : ∀ n, 0 < γ n)
    (semi : ∀ n X, (M.term n).Rational X → -γ n ≤ (M.term n).tilt (j n) (j n X)) (top : ∀ n, (M.term n).tilt (j n) ⊤ ≤ γ n)
    (h : ∀ n, (M.term n).IsSub (j n) (P n)) (tight : ∀ n, (M.term n).tilt (j n) (P n) ≤ γ n) (pos : 0 < η) :
    ∃ m, ∀ ρ > 0, ∀ᶠ n in 𝒰, ∃ Y, (M.term n).Rational Y ∧ (M.term n).tilt (j n) (j n Y) = (M.term n).tilt (j n) (P n) ∧
      (M.term n).HaveIsomorphicGradings (j n) η ρ m (P n) (j n Y) := by
  obtain ⟨w, i, new⟩ := Site.exists_new ℕ (M.countable.union M.spare_countable)
  have d : Disjoint (M.sites ∪ M.spare) (.range w) := Set.disjoint_right.2 (Set.forall_mem_range.2 new)
  choose Y s using fun n => Kron.exists_shadow (h n) (Set.countable_range w) (Set.infinite_range_of_injective i)
    (d.mono_left (Set.union_subset_union (M.sites_le n) (M.spare_le n)))
  obtain ⟨m, e⟩ := (shadows d s).exists_haveIsomorphicGradings_of_semistable (closed_uprod closed) (isSub j h) (matched t fun n => Kron.matched (p n) (semi n) (top n))
    (le_of_tendsto_of_tendsto' (M.tendsto_tilt j P) t tight) (half_pos pos)
  rw [SitedFieldEmbedding.uprod_ultralimit] at e
  exact ⟨m, fun ρ p => (eventually_term_twins_of_limit e (half_lt_self pos) p).mono fun n e => ⟨Y n, (s n).toRational, (s n).tilt_eq, e⟩⟩

end KroneckerSequence
end FormsAsCovers.Labels
