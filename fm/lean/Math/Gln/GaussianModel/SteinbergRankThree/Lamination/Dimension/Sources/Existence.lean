import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Subspaces
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sources.SingleGenerator
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sources.Metric
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sources.Permutations

noncomputable section

namespace SteinbergRankThree.Lam.Label

open GaussianFoundations Maass RankTwoForms Half MulOpposite Filter MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] {S : Set Site}
  [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [X : IsLamination P Γ H] (L : Label K P Γ H) (j : Cocycle σ P Γ)

theorem exists_controls : ∃ F, L.Controls F (L.sections j) := by
  have := X.transversal.borel
  obtain ⟨ρ, m, k⟩ := j.exists_kept_metric H
  obtain ⟨F, C, h⟩ := L.exists_jets_control m k isOpen_univ (by simpa using L.nonempty)
  refine ⟨F, fun r R => ?_⟩
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt r (mod_cast one_lt_ell : (1 : ℝ) < ℓ)
  obtain ⟨t, b⟩ := (m.toIsWeight.eventually_le R L.bounded).exists
  refine ⟨n + C + t, fun s a e => (h s a n fun z m => ?_).bdd (b.mono fun i b g m z k => ?_)⟩
  · grw [norm_mul_le, L.norm_cut, one_mul, e z m, l, Real.rpow_natCast]
  · grw [size_add _ t, b g (subset_closure m) z k]

theorem exists_dim_le_rank : ∃ C > (0 : ℝ), ∀ A ≤ L.sections j, ∀ e : Bop K, (∀ s ∈ A, ∀ z, e * s z = s z) → dim A ≤ .ofReal (C * e.rank) := by
  obtain ⟨F, h⟩ := L.exists_controls j
  exact ⟨F.card + 1, by positivity, fun A l e k => (h.dim_le l k).trans (ENNReal.ofReal_le_ofReal (by linarith [e.rank_nonneg]))⟩

theorem dim_sections_ne_top : dim (L.sections j) ≠ ⊤ := by
  obtain ⟨C, -, h⟩ := L.exists_dim_le_rank j
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h _ le_rfl 1 (by simp))

theorem dim_T_ne_top (ρ) : dim (L.T j ρ) ≠ ⊤ := dim_ne_top_of_le (L.dim_sections_ne_top j) inf_le_left

theorem exists_source (h : dim (L.sections j) ≤ 1) (c : S.Countable) : ∃ T : L.Source j, T.sites ∩ S ⊆ L.sites ∪ L.chart.sites := by
  classical
  obtain ⟨F, k⟩ := L.exists_controls j
  obtain ⟨t, m, b, e⟩ := k.exists_generator (L.full_sections j) h
  obtain ⟨U, u, o⟩ := Bop.exists_on_family (Sum.elim b fun z : F => t z)
  set A := L.sites ∪ L.chart.sites
  have a : A.Countable := L.countable.union (Finset.countable_toSet _)
  have ot z : (t z).On (A ∪ U) := ⟨_, le_rfl, a.union u, fun g f => by
    obtain ⟨s, n, e⟩ := exists_shuffle m fun x m => f x (.inl m)
    obtain rfl : s = t := k.ext n m fun z m => (e z).trans ((o (.inr ⟨z, m⟩)).fixed fun x m => f x (.inr m))
    simpa using congr((Bop.val $(e z)).graph).symm⟩
  obtain ⟨g, f, d⟩ := exists_perm_disjoint a (a.union u) (c.mono Set.sdiff_subset) (disjoint_sdiff_self_left (x := A) (y := S))
  obtain ⟨t', m', e'⟩ := exists_shuffle m f
  have l : A ⊆ g '' (A ∪ U) := fun x m => ⟨x, .inl m, f x m⟩
  refine ⟨⟨g '' (A ∪ U), (a.union u).image g, fun _ m => l (.inl m), fun _ m => l (.inr m), t', m', fun z => e' z ▸ (ot z).perm g, F,
    fun z => if m : z ∈ F then g • b ⟨z, m⟩ else 0, fun z => ?_, fun {s} n => ?_⟩, fun x m => by_contra fun n => Set.disjoint_left.1 d ⟨m.2, n⟩ m.1⟩
  · split; exacts [((o (.inl _)).mono Set.subset_union_right).perm g, .zero]
  · obtain ⟨s', n', v⟩ := exists_shuffle (g := g⁻¹) n fun x m => g.symm_apply_eq.2 (f x m).symm
    ext1 z
    rw [← Finset.sum_coe_sort]
    simpa [v, e', Finset.smul_sum] using congr(g • $(e s' n') z)

end SteinbergRankThree.Lam.Label
