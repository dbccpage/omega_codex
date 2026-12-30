import Gln.GaussianModel.MaassForms.Curve.Measure

noncomputable section

namespace Maass.Divisor

open MeasureTheory Filter Topology Function

variable {G : HaarGroup} {P : Type} [MulAction G P] {I : Type*} {ε : ℝ}

theorem sum_eq_sup {s : Finset I} {E : I → Divisor G P} (h : (s : Set I).PairwiseDisjoint E) : ∑ i ∈ s, E i = s.sup E := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s m ih =>
    rw [Finset.coe_cons, Set.pairwiseDisjoint_insert_of_notMem m] at h
    rw [Finset.sum_cons, Finset.sup_cons, ← ih h.1, sup_eq_add (disjoint_sum_right.2 h.2)]

variable [LocallyFree G P]

theorem disjoint_about {ψ φ : Profile G} {x y : P} (h : ∀ u ∈ tsupport ψ, ∀ v ∈ tsupport φ, u • x ≠ v • y) : Disjoint (ψ.about x) (φ.about y) := by
  refine disjoint_def.2 fun z => ?_
  by_contra! n
  obtain ⟨u, a, e⟩ := about_pos.1 (apply_pos.2 n.1)
  obtain ⟨v, b, rfl⟩ := about_pos.1 (apply_pos.2 n.2)
  exact h u (subset_tsupport ψ a.ne') v (subset_tsupport φ b.ne') e

theorem exists_packing (E : Divisor G P) {V : Set G} (h : V ∈ 𝓝 1) (p : 0 < ε) : ∃ (n : ℕ) (α : Fin n → Profile G) (x : Fin n → P),
    (∀ i, α i ≠ 0 ∧ tsupport (α i) ⊆ V ∧ 0 < E (x i)) ∧ (Pairwise fun i j => ∀ u ∈ tsupport (α i), ∀ v ∈ tsupport (α j), u • x i ≠ v • x j) ∧
      ∑ i, (α i).about (x i) ≤ E ∧ E.mass - ε < ∑ i, (α i).mass := by
  classical
  let := pointTopology G P; borelize P
  let : LinearOrder P := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨W, w, inj⟩ := exists_injOn_smul G P
  obtain ⟨U, n, c, l⟩ := exists_mem_nhds_isClosed_subset (inter_mem h w)
  obtain ⟨β, one, sub, -⟩ := exists_profile_nhds n
  obtain ⟨t, pos, net⟩ := exists_net (s := support E) (E.eventually_zero.mono fun _ => not_not.2) one
  let F (x : P) := ∑ y ∈ t with y < x, β.about y
  let α (N : ℕ) (x : P) := (map₂ (fun a _ => min (max (N * a - 2) 0) 1) β 0).weigh (map₂ (fun a b => a * max (1 - N * b) 0) E (F x)) x
  have e (N x u) : α N x u = min (max (N * β u - 2) 0) 1 * (E (u • x) * max (1 - N * F x (u • x)) 0) := rfl
  clear_value α
  have s (N x) : tsupport (α N x) ⊆ {u | 2 ≤ N * β u ∧ N * F x (u • x) ≤ 1} := by
    have := (F x).continuous_orbit x
    refine closure_minimal (fun u m => ⟨?_, ?_⟩) ((isClosed_le (by fun_prop) (by fun_prop)).and (isClosed_le (by fun_prop) (by fun_prop))) <;>
      exact le_of_not_ge fun r => m (by simp [e, r])
  have small (N x) : tsupport (α N x) ⊆ V ∩ W := fun u m => l (sub fun z => by have := (s N x m).1; norm_num [z] at this)
  have sep (N : ℕ) : Pairwise fun x y => ∀ u ∈ tsupport (α N x), ∀ v ∈ tsupport (α N y), x ∈ t → y ∈ t → u • x ≠ v • y := by
    intro x y d u a v b m n z
    wlog r : x < y generalizing x y u v
    · exact this d.symm v b u a n m z.symm (d.lt_or_gt.resolve_left r)
    have : β u ≤ F y (v • y) := z ▸ (le_about β u x).trans (Finset.single_le_sum (f := β.about) (by simp) (Finset.mem_filter.2 ⟨m, r⟩) _)
    linarith [(s N x a).1, (s N y b).2, mul_le_mul_of_nonneg_left this N.cast_nonneg]
  have le (N : ℕ) : ∑ x ∈ t, (α N x).about x ≤ E := by
    rw [sum_eq_sup fun x m y n d => disjoint_about fun u a v b => sep N d u a v b m n]
    refine Finset.sup_le fun x _ => le_def.2 fun y => ?_
    by_cases z : (α N x).about x y = 0; · simp [z]
    obtain ⟨u, a, rfl⟩ := about_pos.1 (apply_pos.2 z)
    rw [about_eq_single fun v b => inj x (small N x (subset_tsupport _ b.ne')).2 (small N x (subset_tsupport _ a.ne')).2, e]
    exact (mul_le_of_le_one_left (mul_nonneg (nonneg ..) (le_max_right ..)) (min_le_right ..)).trans
      (mul_le_of_le_one_right (nonneg ..) (by simp [mul_nonneg]))
  have lim : Tendsto (fun N => (∑ x ∈ t, (α N x).about x).mass) atTop (𝓝 E.mass) := by
    simp only [← integral_points]
    refine tendsto_integral_of_dominated_convergence E (fun _ => (integrable_points _).1) E.integrable_points
      (fun N => .of_forall fun y => (Real.norm_of_nonneg (nonneg ..)).trans_le (le N y)) (.of_forall fun y => tendsto_nhds_of_eventually_eq ?_)
    by_cases z : E y = 0; · exact .of_forall fun N => le_antisymm (le N y) (z.le.trans (nonneg ..))
    obtain ⟨x, m, min⟩ := (t.filter (0 < β.about · y)).exists_min_image id ((net y z).imp fun x ⟨m, u, a, b⟩ =>
      Finset.mem_filter.2 ⟨m, about_pos.2 ⟨u, one_pos.trans_eq (Eq.symm a), b⟩⟩)
    simp only [Finset.mem_filter] at m min
    have o : F x y = 0 := (sum_apply ..).trans (Finset.sum_eq_zero fun v r => by_contra fun n =>
      (min v ⟨(Finset.mem_filter.1 r).1, apply_pos.2 n⟩).not_gt (Finset.mem_filter.1 r).2)
    obtain ⟨u, a, rfl⟩ := about_pos.1 m.2
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const a).eventually_ge_atTop 3] with N r
    refine le_antisymm (le N _) (le_trans ?_ ((le_about _ u x).trans (Finset.single_le_sum (f := fun x => (α N x).about x) (by simp) m.1 _)))
    rw [e, o, min_eq_right (le_max_of_le_left (by linarith))]; simp
  obtain ⟨N, m⟩ := (lim.eventually_const_lt (sub_lt_self _ p)).exists
  let j := (t.filter (α N · ≠ 0)).equivFin.symm
  have k (i) := Finset.mem_filter.1 (j i).2
  have r : ∑ i, (α N (j i)).about (j i).1 = ∑ x ∈ t, (α N x).about x := ((j.sum_comp fun x => (α N x).about x.1).trans
    (Finset.sum_coe_sort _ fun x => (α N x).about x)).trans (Finset.sum_filter_of_ne fun x _ n z => n (by simp [z]))
  exact ⟨_, fun i => α N (j i), fun i => j i, fun i => ⟨(k i).2, fun u m => (small _ _ m).1, apply_pos.2 (pos (k i).1)⟩,
    fun a b d u m v n => sep N (Subtype.val_injective.ne (j.injective.ne d)) u m v n (k a).1 (k b).1, r ▸ le N, by simpa [← r] using m⟩

theorem exists_thin_packing {s : Set (Profile G)} (h : s ∈ thin G) : ∃ δ > 0, ∀ E : Divisor G P, (∀ x, E x ≤ δ) → ∀ ε > 0,
    ∃ (n : ℕ) (α : Fin n → Profile G) (x : Fin n → P), (∀ i, α i ∈ s ∧ 0 < E (x i)) ∧
      (Pairwise fun i j => ∀ u ∈ tsupport (α i), ∀ v ∈ tsupport (α j), u • x i ≠ v • x j) ∧
        ∑ i, (α i).about (x i) ≤ E ∧ E.mass - ε < ∑ i, (α i).mass := by
  obtain ⟨V, v, δ, d, h⟩ := eventually_thin.1 h
  refine ⟨δ, d, fun E b ε p => ?_⟩
  obtain ⟨n, α, x, a, r⟩ := E.exists_packing v p
  exact ⟨n, α, x, fun i => ⟨h _ (a i).1 ((subset_tsupport _).trans (a i).2.1) fun u => (le_about _ u (x i)).trans
    (((Finset.single_le_sum (f := fun i => (α i).about (x i)) (by simp) (Finset.mem_univ i)).trans r.2.1 _).trans (b _)), (a i).2.2⟩, r⟩

end Maass.Divisor
