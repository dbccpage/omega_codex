import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.LineBundleRay

namespace Maass.Cycles
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties
open scoped Nat
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [DecidableEq ι] {ξ η : 𝓕.Cl} {L : Multiset 𝓕.Cl} {t : ℝ}

theorem exists_greatest_bound {α : Type*} (l : Filter α) [l.NeBot] [CountableInterFilter l] (g : α → ℝ) (p : ∀ a, 0 ≤ g a) :
    ∃ v, ∀ w, w ≤ v ↔ ∀ᶠ a in l, w ≤ g a := by
  have b : IsBoundedUnder (· ≥ ·) l g := isBoundedUnder_of ⟨0, p⟩
  obtain ⟨m, h⟩ : ∃ m : ℕ, ∃ᶠ a in l, g a ≤ m := by
    by_contra! h
    obtain ⟨a, h⟩ := (eventually_countable_forall.2 h).exists
    exact (h _).not_ge (Nat.le_ceil _)
  exact ⟨liminf g l, fun w => ⟨fun o => (eventually_liminf_le b).mono fun _ => o.trans, le_liminf_of_le (.of_frequently_le h)⟩⟩

def points (k : I → ℕ) (s : Finset ι) (L : Multiset 𝓕.Cl) : ℝ := (count (𝓕.scale k)).whole.cuts (L.map (ray k)) s 0

theorem points_nonneg (k s) (L : Multiset 𝓕.Cl) : 0 ≤ points k s L := Count.Cycle.nonneg ..

theorem points_step {s : Finset ι} {i} {a : ι → ℝ} (m : i ∈ s) (h : Nef ξ) (h' : Nef η) (p : 0 ≤ t) (q : ∀ j, 0 ≤ a j) (z : ∀ j ∈ s, a j = 0)
    (o : η + t • 𝓕.ruling i ≤ ξ + ∑ j, a j • 𝓕.ruling j) (l : ℕ) : ∀ᶠ k in 𝓕.slow,
    points k s (.replicate (l + 1) η) + (l + 1) * (t * points k (s.erase i) (.replicate l η)) ≤ points k s (.replicate (l + 1) ξ) := by
  obtain ⟨V, v⟩ := 𝓕.exists_box (Pi.single_nonneg.2 p : (0 : ι → ℝ) ≤ Pi.single i t)
  obtain ⟨W, w⟩ := 𝓕.exists_box q
  rw [← w.cls_eq, show t • 𝓕.ruling i = 𝓕.cls V by simp [v.cls_eq, Pi.single_apply]] at o
  filter_upwards [ray_mono (h'.add (.cls V)) (h.add (.cls W)) o, ray_add h' (.cls V), ray_add h (.cls W), ray_cls v.even.rational, ray_cls w.even.rational,
    even_power v.even.rational, even_power w.even.rational] with k o e e' c c' b b'
  rw [e, e'] at o
  simp only [v.even.deg_eq, w.even.deg_eq, ← Pi.single_smul] at b b'
  simp only [points, Multiset.map_replicate]
  grw [Count.Cycle.mul_le_cut (R := ray k (𝓕.cls V)) _ p fun u => c u ▸ count_newton m ((b u).box (i := i) (by simp +contextual)), Count.Cycle.cuts_add]
  refine (Count.Cycle.cuts_le (β := ray k ξ) _ (fun α r u => ?_) 0).trans (by rw [Multiset.card_replicate])
  rw [Multiset.eq_of_mem_replicate r]
  refine (o s u).trans fun M => ?_
  simpa [c', add_assoc, add_left_comm] using dims_le_zero (s := s) (b' u) (by simp +contextual [z]) (ray k ξ u + M)

variable [Nonempty ι]

theorem volume_le_points (h : Nef ξ) (p : 0 < t) :
    ∀ᶠ k in 𝓕.slow, 𝓕.volume (ξ + t • 𝓕.rulings) ≤ points k .univ (.replicate (Fintype.card ι) (ξ + t • 𝓕.rulings)) / (Fintype.card ι)! := by
  choose f e using fun (l : List ι) (ξ : 𝓕.Cl) => exists_greatest_bound 𝓕.slow (fun k => points k l.toFinset (.replicate l.length ξ) / l.length !)
    fun _ => div_nonneg (points_nonneg ..) (by positivity)
  have n := (Finset.univ (α := ι)).nodup_toList
  suffices b : 𝓕.BoundsDescents Finset.univ.toList f by simpa using (e ..).1 (b.volume_le n (by simp) h p)
  refine ⟨fun _ => (e ..).2 (.of_forall fun k => ?_), fun _ _ => (e ..).2 (.of_forall fun _ => div_nonneg (points_nonneg ..) (by positivity)), ?_⟩
  · simpa [points] using ((dim_dims (𝓕 := 𝓕.scale k) .one).trans (dimOver_empty .one)).ge
  intro i l ξ η δ a u h h' p q z o
  have : i ∉ l := (n.sublist u.sublist).notMem
  rw [e]
  filter_upwards [(e (i :: l) η _).1 le_rfl, (e l η _).1 le_rfl,
    points_step (s := (i :: l).toFinset) (by simp) h h' p.le q (by simpa using z) o l.length] with k a b c
  rw [show (i :: l).toFinset.erase i = l.toFinset by simp [this]] at c
  grw [a, b, List.length_cons, ← c, Nat.factorial_succ]
  push_cast; field_simp; rfl

theorem sharp (h : Nef ξ) (p : 0 < t) : ∀ᶠ k in 𝓕.slow, (count _).whole.Sharp .univ (Fintype.card ι) (ray k (ξ + t • 𝓕.rulings)) := by
  filter_upwards [volume_le_points h p, dim_ray (h.add (𝓕.nef_rulings.smul p.le))] with k a b u
  grw [Count.whole_apply, count_dim, b, a, points, Multiset.map_replicate, mul_div_left_comm]

theorem points_le_volume (h : Nef ξ) : ∀ᶠ k in 𝓕.slow, points k .univ (.replicate (Fintype.card ι) ξ) / (Fintype.card ι)! ≤ 𝓕.volume ξ := by
  filter_upwards [dim_ray h] with k b
  simpa [b, points, div_eq_mul_inv] using (count _).whole.points_le (ray k ξ) .univ (Fintype.card ι) 1

omit [∀ n, Complete (Ω n)] [DecidableEq ι] [Nonempty ι] in
theorem exists_summands (n : ∀ α ∈ L, Nef α) : ∃ γ, Nef γ ∧ ∀ α ∈ L, ∃ β, Nef β ∧ γ = α + β := by
  have (L : Multiset 𝓕.Cl) := L.sum_induction Nef (fun _ _ => .add) .zero
  refine ⟨_, this L n, fun α m => ?_⟩
  obtain ⟨L, rfl⟩ := Multiset.exists_cons_of_mem m
  exact ⟨_, this L (Multiset.forall_mem_cons.1 n).2, by simp⟩

theorem points_add (h : Nef ξ) (h' : Nef η) (n : ∀ α ∈ L, Nef α) (e : L.card + 1 = Fintype.card ι) :
    ∀ᶠ k in 𝓕.slow, points k .univ ((ξ + η) ::ₘ L) = points k .univ (ξ ::ₘ L) + points k .univ (η ::ₘ L) := by
  obtain ⟨γ, g, u⟩ := exists_summands n
  have w := 𝓕.nef_rulings
  have key {ξ η} (h : Nef ξ) (h' : Nef η) : ∀ᶠ k in 𝓕.slow,
      points k .univ ((γ + 𝓕.rulings + ξ + η) ::ₘ L) = points k .univ ((γ + 𝓕.rulings + ξ) ::ₘ L) + points k .univ (η ::ₘ L) := by
    have : ∀ᶠ k in 𝓕.slow, ∀ α ∈ L, ∃ β, ray k (γ + 𝓕.rulings + ξ + η) = ray k α + β := L.finite_toSet.eventually_all.2 fun α m => by
      obtain ⟨β, b, rfl⟩ := u α m
      exact (ray_add (n α m) (((b.add w).add h).add h')).mono fun k e => ⟨_, .trans (by simp only [add_assoc]) e⟩
    filter_upwards [this, sharp ((g.add h).add h') one_pos, ray_add ((g.add w).add h) h', ray_small (((g.add w).add h).add h')] with k m s a c
    rw [show γ + ξ + η + (1 : ℝ) • 𝓕.rulings = γ + 𝓕.rulings + ξ + η by module, ← e, add_comm L.card, ← L.card_map (ray k)] at s
    replace s := s.cuts (c _) (Multiset.forall_mem_map_iff.2 m)
    rw [a] at s c
    simpa [points, a] using s.cut_add (c _)
  filter_upwards [key h h', key .zero h, key .zero (h.add h')] with k a b c
  simp only [add_zero, ← add_assoc] at b c
  linarith

theorem exists_tendsto_points (n : ∀ α ∈ L, Nef α) (e : L.card = Fintype.card ι) : ∃ v, Tendsto (points · .univ L) (Ultrafilter.of 𝓕.slow) (𝓝 v) := by
  obtain ⟨γ, g, u⟩ := exists_summands n
  have l := L.finite_toSet.eventually_all.2 fun α m => ray_mono (n α m) g (by obtain ⟨β, b, rfl⟩ := u α m; simpa using b.nonneg)
  have : ∀ᶠ k in 𝓕.slow, points k .univ L ∈ Set.Icc 0 (𝓕.volume γ * (Fintype.card ι)!) := by
    filter_upwards [l, points_le_volume g] with k l v
    refine ⟨points_nonneg .., (Count.Cycle.cuts_le _ (Multiset.forall_mem_map_iff.2 fun α m => l α m _) 0).trans ?_⟩
    simpa [points, e] using (div_le_iff₀ (by positivity)).1 v
  obtain ⟨v, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds' ((Ultrafilter.of 𝓕.slow).map (points · .univ L)) (Ultrafilter.of_le _ this)
  exact ⟨v, t⟩

structure IsPoints (P : Multiset 𝓕.Cl → ℝ) : Prop where
  other {L : _} : L.card ≠ Fintype.card ι → P L = 0
  add {ξ η L : _} : Nef ξ → Nef η → (∀ α ∈ L, Nef α) → P ((ξ + η) ::ₘ L) = P (ξ ::ₘ L) + P (η ::ₘ L)
  mono {ξ η L : _} : Nef ξ → Nef η → (∀ α ∈ L, Nef α) → ξ ≤ η → P (ξ ::ₘ L) ≤ P (η ::ₘ L)
  ample {ξ : _} {t : ℝ} : Nef ξ → 0 < t → P (.replicate (Fintype.card ι) (ξ + t • 𝓕.rulings)) / (Fintype.card ι)! = 𝓕.volume (ξ + t • 𝓕.rulings)

variable (𝓕) in
theorem exists_isPoints : ∃ P : Multiset 𝓕.Cl → ℝ, IsPoints P := by
  choose! P t using fun L : Multiset 𝓕.Cl => exists_tendsto_points (L := L)
  have u := Ultrafilter.of_le 𝓕.slow
  have c {ξ L} (h : Nef ξ) (n : ∀ α ∈ L, Nef α) (e : L.card + 1 = Fintype.card ι) := t (ξ ::ₘ L) (Multiset.forall_mem_cons.2 ⟨h, n⟩) (by simpa)
  refine ⟨fun L => if L.card = Fintype.card ι then P L else 0, fun h => ite_eq_right h, fun h h' n => ?_, fun h h' n l => ?_, fun h p => ?_⟩
  · simp only [Multiset.card_cons]; split_ifs with e
    exacts [tendsto_nhds_unique_of_eventuallyEq (c (h.add h') n e) ((c h n e).add (c h' n e)) (u (points_add h h' n e)), by simp]
  · simp only [Multiset.card_cons]; split_ifs with e
    exacts [le_of_tendsto_of_tendsto (c h n e) (c h' n e) (u ((ray_mono h h' l).mono fun k l => by simpa [points] using Count.Cycle.cut_mono _ (l _) 0)), le_rfl]
  rw [ite_eq_left (by simp)]
  refine tendsto_nhds_unique_of_eventuallyEq ((t _ (fun α m => ?_) (by simp)).div_const _) tendsto_const_nhds
    (u (EventuallyLE.antisymm (points_le_volume (h.add (𝓕.nef_rulings.smul p.le))) (volume_le_points h p)))
  exact Multiset.eq_of_mem_replicate m ▸ h.add (𝓕.nef_rulings.smul p.le)

end
end Maass.Cycles
