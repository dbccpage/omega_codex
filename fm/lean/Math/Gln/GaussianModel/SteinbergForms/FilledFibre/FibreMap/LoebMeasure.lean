import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Remez
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Defs
import Gln.GaussianModel.RankTwo.Foundations.Weights.DominatedConvergence

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out y)

theorem eventually_proper {W : Set (Wall n)} (c : W.Countable) : ∀ᶠ x in Y.large, Proper 𝒰 Y.disc (Y.pt x) ∧ Avoids 𝒰 W (Y.pt x) :=
  Y.mem_large.2 ⟨W, ∅, c, by simp, by simp, fun _ a b _ => ⟨a, b⟩⟩

variable [IsScaled V] [Unbounded (𝒰 : Filter I)]

theorem exists_loeb (w : I → Weight (G × Leaf.Shtuka SteinbergRankThree.Half.Cl n)) [∀ i, (w i).IsMean] {ρ} (h : ρ ∈ ranks Y.toFibre) :
    ∃ F, Weight.IsLoeb 𝒰 w F ∧ ∀ᶠ x in Y.large, ρ x = F (Y.pt x) := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨_, .const 0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨⟨_, a, h⟩, _, b, k⟩ := And.intro a b; exact ⟨_, a.add b, (h.and k).mono fun _ h => congrArg₂ (· + ·) h.1 h.2⟩
  | smul c _ _ a => obtain ⟨_, a, h⟩ := a; exact ⟨_, a.const_mul c, h.mono fun _ h => congr(c * $h)⟩
  | mem _ h =>
    obtain ⟨a, ⟨D, m⟩, rfl⟩ := h
    obtain ⟨p, u, q, r, e⟩ := Y.fraction m
    obtain ⟨W, lim⟩ := Y.regular_limited r
    let f (k : ℕ) (c : Bop K) := c.len (k + 1) - c.len k
    have mem {K : Lin} [Tensor K] [ValuedField K] (t) (c : Bop K) : c.len (t + 1) - c.len t ∈ Set.Icc (c.count t) c.rank :=
      Set.Icc_subset_Icc_right (c.count_le_rank (t + 1)) (by simpa only [add_sub_cancel_left, one_mul] using c.len_sub_len_mem (lt_add_one t).le)
    choose F i t using fun k (x : I → _) => isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => f k (q i (x i)))
      (univ_mem' (f := 𝒰.1) fun _ => Set.Icc_subset_Icc (Bop.count_nonneg ..) (Bop.rank_le_one _) (mem ..))
    refine ⟨_, .iSup (C := 1) (fun k => .of_tendsto (f := fun i x => f k (q i x)) (t k) (.of_mem (i k))) fun k x => (abs_of_nonneg (i k x).1).trans_le (i k x).2, ?_⟩
    filter_upwards [e, eventually_proper Y W.countable_toSet, (Y.mem_large (s := {x | (limFun V p (Y.pt x)).lattice = ball 0})).2
      ⟨∅, {p}, by simp, by simp, by simpa, fun _ _ _ h => h p rfl⟩] with x e pr u
    have eq (k : ℕ) := tendsto_nhds_unique (t k (Y.pt x)) ((tendsto_len_limitBoundedOperator V (k + 1) (lim _ pr.1 pr.2)).sub (tendsto_len_limitBoundedOperator V k (lim _ pr.1 pr.2)))
    have top : (Bop.val (limFun V p (Y.pt x))).range = ⊤ := by simpa [Bop.lattice] using congr(span $u)
    have : (a x).rank = (limFun V q (Y.pt x)).rank := by rw [← e, Bop.rank, Bop.rank, Bop.range_mul, top]
    rw [this]
    refine (ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun k => (eq k).trans_le (mem ..).2) fun c l => ?_).symm
    obtain ⟨k, l⟩ := (((tendsto_lead_atTop (limFun V q (Y.pt x)).lattice).comp tendsto_natCast_atTop_atTop).eventually_const_lt
      (u := c) (by simpa [Bop.lattice, Bop.rank] using! l)).exists
    exact ⟨k, l.trans_le ((mem ..).1.trans (eq k).ge)⟩

theorem isLoeb : IsLoeb Y.toric := fun b r => by
  refine ⟨mean_eq fun _ ⟨_, m⟩ => (Y.toric.vertex b r).rank_eq _ m, fun {ρ c} m l => ?_, (Y.toric.vertex b r).ae_le⟩
  obtain ⟨w, _, e⟩ := Y.mean_eq b r
  generalize Y.toric.vertex b r = v at *
  have le {F} (h : Weight.IsLoeb 𝒰 w F) : v.mean.map Y.pt F ≤ Weight.ulim 𝒰 w F := le_of_forall_pos_le_add fun ε p => by
    obtain ⟨U, ⟨B, f, t⟩, a, b⟩ := h.up ε p
    exact (Weight.mono _ a h.1 B).trans ((tendsto_nhds_unique (e t B) (Weight.tendsto_ultralimit₃ w t B)).trans_le b)
  choose F h q using fun N => exists_loeb Y w (sum_mem (t := .range N) fun k _ => (m k).1)
  simp only [Finset.sum_apply] at q
  let H (N x) := min 1 (max 0 (F N x))
  have bd (N x) : |H N x| ≤ 1 := by simp [H, abs_le]
  have loeb (N) : Weight.IsLoeb 𝒰 w (H N) := (Weight.IsLoeb.const 1).min ((Weight.IsLoeb.const 0).max (h N))
  have part (N) : Weight.IsLoeb 𝒰 w (partialSups H N) ∧ ∀ x, |partialSups H N x| ≤ 1 := by
    induction N with
    | zero => simpa using ⟨loeb 0, bd 0⟩
    | succ N ih => rw [partialSups_add_one]; exact ⟨ih.1.max (loeb _), fun x => abs_max_le_max_abs_abs.trans (max_le (ih.2 x) (bd ..))⟩
  have up (x) : BddAbove (Set.range (partialSups H · x)) := ⟨1, Set.forall_mem_range.2 fun N => le_of_abs_le ((part N).2 x)⟩
  obtain ⟨L, t⟩ := (Weight.isSigma_ulim_isLoeb 𝒰 w).lim (part · |>.1) (part · |>.2) fun x => tendsto_atTop_ciSup (fun _ _ l => (partialSups H).mono l x) (up x)
  refine (v.mean.mono_ae ?_ ((Bdd.const 1).indicator _) (L.1.comp Y.pt)).trans ((le L).trans (le_of_tendsto' t fun N => ?_))
  · filter_upwards [v.ae_le (eventually_countable_forall.2 q)] with x q
    refine Set.indicator_apply_le' (fun ⟨k, l⟩ => le_ciSup_of_le (up _) (k + 1) (le_trans ?_ (le_partialSups H _ _))) fun _ => le_ciSup_of_le (up _) 0 (by simp [H])
    exact le_min le_rfl (le_max_of_le_right (q _ ▸ l.trans (Finset.single_le_sum (fun k _ => (m k).2 x) (by simp))))
  refine le_trans (by simpa using le (part N).1.neg) ((v.mean.mono_ae (g := fun x => ∑ k ∈ .range N, ρ k x) ?_ ((part N).1.1.comp Y.pt)
    (.sum _ fun k => bdd (m k).1)).trans (by simpa using l N))
  filter_upwards [v.ae_le (eventually_countable_forall.2 q)] with x q
  rw [Pi.partialSups_apply]
  exact partialSups_le _ _ _ fun k l => min_le_of_right_le (max_le (Finset.sum_nonneg fun k _ => (m k).2 x)
    (q k ▸ Finset.sum_le_sum_of_subset_of_nonneg (by simpa) fun k _ _ => (m k).2 x))

end SteinbergForms.Filling.Map
