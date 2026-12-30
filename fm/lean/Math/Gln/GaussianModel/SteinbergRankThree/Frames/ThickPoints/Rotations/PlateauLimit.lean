import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Shearer
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.PlateauDecomposition

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {G : HaarGroup} {t ε : ℝ} {E E' : Profile G}

theorem exists_level_tiling {O : Set G} (o : IsOpen O) (c : IsCompact (closure O)) (p : 0 < t) {q : Profile G → Prop}
    (h : ∀ᶠ ψ in plateau G t, q ψ) (e : 0 < ε) : ∃ (m : ℕ) (ψ : Fin m → Profile G) (g : Fin m → G),
      (∀ j, q (ψ j) ∧ g j ∈ O ∧ Function.support ((ψ j).about (g j)) ⊆ O) ∧ (Pairwise fun i j => Disjoint ((ψ i).about (g i)) ((ψ j).about (g j))) ∧
        volume.real {x | x ∈ O ∧ ∀ j, ψ j (x * (g j)⁻¹) < t} ≤ ε := by
  obtain ⟨V, v, k⟩ := exists_plateau_subset p h
  let U (x : O) := (· * x.1⁻¹) ⁻¹' interior V
  have u (x) : IsOpen (U x) := isOpen_interior.preimage (continuous_mul_const _)
  have key (s : Finset O) : ∀ W, IsOpen W → W ⊆ ⋃ x ∈ s, U x → ∀ δ ≠ 0, ∃ (m : ℕ) (ψ : Fin m → Profile G) (g : Fin m → G),
      (∀ j, q (ψ j) ∧ g j ∈ O ∧ Function.support ((ψ j).about (g j)) ⊆ W) ∧ (Pairwise fun i j => Disjoint ((ψ i).about (g i)) ((ψ j).about (g j))) ∧
        volume {x | x ∈ W ∧ ∀ j, ψ j (x * (g j)⁻¹) < t} ≤ δ := by
    induction s using Finset.cons_induction with
    | empty => exact fun W _ l δ _ => ⟨0, 0, 1, fun j => j.elim0, fun j => j.elim0, by simp [show W = ∅ by simpa using l]⟩
    | cons x s _ ih =>
      intro W w l δ d
      replace l : W ⊆ U x ∪ ⋃ x ∈ s, U x := by classical rwa [Finset.cons_eq_insert, Finset.set_biUnion_insert] at l
      obtain z | ⟨y, z⟩ := (W ∩ U x).eq_empty_or_nonempty
      · exact ih W w (fun y m => (l m).resolve_left fun n => z.subset ⟨m, n⟩) δ d
      obtain ⟨α, a, i, -, r⟩ := k ((· * x.1) ⁻¹' (W ∩ U x)) (fun y m => interior_subset (by simpa [U] using m.2))
        ((w.inter (u x)).preimage (continuous_mul_const _)) ⟨y * x.1⁻¹, by simpa using z⟩ (δ / 2) (by simpa)
      replace i : tsupport (α.about x.1) ⊆ W ∩ U x := fun y m => by rw [Divisor.tsupport_about_eq] at m; simpa using i m
      obtain ⟨n, ψ, g, b, j, r'⟩ := ih (W \ tsupport (α.about x.1) ∩ ⋃ x ∈ s, U x) ((w.sdiff (isClosed_tsupport _)).inter (isOpen_biUnion fun x _ => u x))
        Set.inter_subset_right (δ / 2) (by simpa)
      have j' (i) : Disjoint ((ψ i).about (g i)) (α.about x.1) := Divisor.disjoint_def.2 fun y => or_iff_not_imp_left.2 fun n =>
        image_eq_zero_of_notMem_tsupport ((b i).2.2 n).1.2
      refine ⟨n + 1, Fin.cons α ψ, Fin.cons x g, Fin.cases ⟨a, x.2, fun y m => (i (subset_tsupport _ m)).1⟩
        fun i => ⟨(b i).1, (b i).2.1, fun y m => ((b i).2.2 m).1.1⟩, pairwise_fin_succ_iff.2 ⟨j', fun i => (j' i).symm, j⟩, ?_⟩
      rw [← measure_preimage_mul_right volume x.1⁻¹] at r
      refine (measure_mono fun y m => ?_).trans ((measure_union_le ..).trans ((add_le_add r r').trans δ.add_halves.le))
      by_cases z : y ∈ U x
      · exact .inl ⟨by simpa using ⟨m.1, z⟩, (m.2 0).ne⟩
      · exact .inr ⟨⟨⟨m.1, fun n => z (i n).2⟩, (l m.1).resolve_left z⟩, fun i => m.2 i.succ⟩
  obtain ⟨s, l⟩ := c.elim_finite_subcover U u fun y m => by
    obtain ⟨x, a, b⟩ := mem_closure_iff.1 m ((y * ·⁻¹) ⁻¹' interior V) (isOpen_interior.preimage (by fun_prop)) (by simpa using mem_interior_iff_mem_nhds.2 v)
    exact Set.mem_iUnion.2 ⟨⟨x, b⟩, a⟩
  obtain ⟨m, ψ, g, a, b, r⟩ := key s O o (subset_closure.trans l) _ (ENNReal.ofReal_pos.2 e).ne'
  exact ⟨m, ψ, g, a, b, ENNReal.toReal_le_of_le_ofReal e.le r⟩

theorem area_le_of_support {O : Set G} (b : ∀ g, E g ≤ t) (s : Function.support E ⊆ O) (f : volume O ≠ ⊤) : E.area ≤ t ^ 2 * volume.real O := by
  rw [Divisor.area, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) fun g m => by simp [Function.support_subset_iff'.1 s g m]]
  exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (f := fun g => E g ^ 2) f.lt_top
    fun g _ => by simpa using pow_le_pow_left₀ (E.nonneg g) (b g) 2)

theorem plateau_hull (p : 0 < t) (e : 0 < ε) :
    ∀ᶠ ψ : Profile G in plateau G t, ∃ O, IsOpen O ∧ tsupport ψ ⊆ O ∧ volume O ≠ ⊤ ∧ t ^ 2 * volume.real O ≤ (1 + ε) * ψ.area := by
  have q := pow_pos p 2
  filter_upwards [(tendsto_area_plateau.const_mul (1 + ε)).eventually_const_lt (lt_mul_left q (by linarith)), plateau_ne_zero] with ψ h z
  rw [← mul_div_assoc, lt_div_iff₀ (pos_of_mul_pos_right ((Divisor.area_pos.2 z).trans_le ψ.area_le) (sq_nonneg _)), ← lt_div_iff₀' q] at h
  obtain ⟨O, s, o, l⟩ := Set.exists_isOpen_lt_of_lt _ _ ((ENNReal.lt_ofReal_iff_toReal_lt (ψ.hasCompactSupport.measure_ne_top (μ := volume))).2 h)
  exact ⟨O, o, s, l.ne_top, (le_div_iff₀' q).1 (ENNReal.toReal_lt_of_lt_ofReal l).le⟩

theorem plateau_cover (p : 0 < t) (e : 0 < ε) {V : Set G} (n : V ∈ 𝓝 1) : ∀ᶠ ψ : Profile G in plateau G t,
    ∃ φ : Profile G, ψ ≤ φ ∧ tsupport φ ⊆ V ∧ (∀ᶠ x in 𝓝ˢ (tsupport ψ), t ≤ φ x) ∧ φ.area ≤ (1 + ε) * ψ.area := by
  filter_upwards [plateau_hull p e, plateau_support (interior_mem_nhds.2 n), plateau_bounds] with ψ ⟨O, o, s, f, l⟩ i b
  replace o := o.inter (isOpen_interior (s := V))
  obtain ⟨K, k, s, w⟩ := exists_compact_between ψ.hasCompactSupport o (Set.subset_inter s i)
  obtain ⟨χ, -, u, one, c⟩ := (⊥ : Level G).exists_cutoff k (fun _ m _ h => by rwa [Level.mem_bot.1 h, mul_one]) (o.mem_nhdsSet.2 w)
  replace u := (χ.tsupport_smul_subset t).trans u
  replace one : ∀ᶠ x in 𝓝ˢ (tsupport ψ), t ≤ (t • χ) x := mem_of_superset (subset_interior_iff_mem_nhdsSet.1 s) fun x m => by simp [one x m, p.le]
  refine ⟨t • χ, Divisor.le_def.2 fun x => ?_, fun x m => interior_subset (u m).2, one,
    (area_le_of_support (fun x => by simpa [p, p.le] using c x) (fun x m => (u (subset_tsupport _ m)).1) f).trans l⟩
  obtain z | z := eq_or_ne (ψ x) 0
  · exact z.trans_le (Divisor.nonneg ..)
  · exact (b.2 x).trans (one.self_of_nhdsSet x (subset_tsupport _ z))

namespace Surface.Var

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {Y A : Ω.Sub Unit}

noncomputable def weight (t : ℝ) (Y A : Ω.Sub Unit) : ℝ := limUnder (plateau G t) (v.acts · Y A)

omit [IsRich Ω] in
private theorem cells (S : Surface Ω G P) : ∀ᶠ E in plateau G t, S.IsCell E := ((plateau_support S.nhd_mem).and plateau_ne_zero).mono fun _ h => ⟨h.1, h.2⟩

private theorem le_one (e : S.IsCell E) (a : v.field A) (Y) : v.acts E Y A ≤ 1 := (v.acts_le_rk e a Y).trans (rk_le_one Y)

private theorem le_add_area (e : S.IsCell E) (a : v.field A) (l : E' ≤ E) (Y) : E.area * v.acts E Y A ≤ E'.area * v.acts E' Y A + (E.area - E'.area) :=
  (v.area_mul_acts_le e a l (Class.top _) le_top).trans <| add_le_add le_rfl <|
    mul_le_of_le_one_right (sub_nonneg.2 (Divisor.area_mono l)) ((excess_le_rk₂ ..).trans (rk_le_one _))

theorem eventually_acts_le_acts (p : 0 < t) (e : 0 < ε) : ∀ᶠ E : Profile G in plateau G t, ∀ (Y A : Ω.Sub Unit) (c : ℝ), v.field Y → v.field A →
    (∀ g ∈ tsupport E, dist (v.act g⁻¹ Y) Y ≤ c) → ∀ᶠ ψ in plateau G t, v.acts E Y A ≤ v.acts ψ Y A + (c + 3 * ε) := by
  obtain ⟨V, o, m, split⟩ := exists_open_nhds_one_split S.nhd_mem
  filter_upwards [plateau_hull p e, plateau_support (o.mem_nhds m), plateau_peak, cells S] with E ⟨O, o', s, f, l⟩ s' k z Y A c y a h
  have pos : 0 ≤ c := let ⟨g, n⟩ := DFunLike.ne_iff.1 z.2; dist_nonneg.trans (h g (subset_tsupport _ n))
  have o'' : IsOpen {g : G | dist (v.act g⁻¹ Y) Y < c + ε} := isOpen_lt (((v.act.continuous y).comp continuous_inv).dist continuous_const) continuous_const
  obtain ⟨W, n, w⟩ := compact_open_separated_mul_left E.hasCompactSupport (o'.inter (o.inter o''))
    fun g m => ⟨s m, s' m, (h g m).trans_lt (lt_add_of_pos_right c e)⟩
  filter_upwards [plateau_cover p e (inter_mem (o.mem_nhds m) (inv_mem_nhds_one G n)), plateau_peak, cells S] with ψ ⟨φ, le, u, flat, r⟩ k' z'
  have b := v.acts_nonneg ψ Y A
  have q := z'.pos
  have key := v.shearer (Y := Y) z.1 a ψ.hasCompactSupport (k ▸ flat)
    ((integrableOn_const (C := ψ.area * (v.acts ψ Y A + c + 2 * ε)) f).integrable_indicator o'.measurableSet) fun g => by
      obtain n | n := eq_or_ne (E ⊓ φ.about g) 0
      · rw [n, Divisor.area_zero, zero_mul]; exact Set.indicator_nonneg (fun _ _ => by positivity) g
      obtain ⟨x, n⟩ := DFunLike.ne_iff.1 n
      replace n : 0 < E x ∧ 0 < φ (x * g⁻¹) := by simpa using Divisor.apply_pos.2 n
      obtain ⟨i, j, d : dist _ _ < _⟩ := @w g ⟨_, Set.inv_mem_inv.1 (by rw [inv_inv]; exact (u (subset_tsupport _ n.2.ne')).2 : (x * g⁻¹)⁻¹⁻¹ ∈ W⁻¹), x,
        subset_tsupport _ n.1.ne', by group⟩
      have c₁ : S.IsCell φ := ⟨fun x n => by simpa using split x (u n).1 1 m, Divisor.area_pos.1 (q.trans_le (Divisor.area_mono le))⟩
      have c₂ : S.IsCell (φ.about g) := ⟨fun x n => by rw [Divisor.tsupport_about_eq] at n; simpa using split _ (u n).1 g j,
        Divisor.area_pos.1 (by simpa using c₁.pos)⟩
      have near := (abs_sub_le_iff.1 (v.abs_acts_sub_le z' a a (v.act g⁻¹ Y) Y)).1
      have move := v.acts_act c₁ a c₂.1 (v.act.mem g⁻¹ y)
      rw [v.act.apply_inv_apply _ y] at move
      grw [Set.indicator_of_mem i, v.area_mul_acts_mono c₂ a inf_le_right, move, Divisor.area_about, le_add_area v c₁ a le, r]
      rw [dist_self] at near; nlinarith
  grw [integral_indicator_const _ o'.measurableSet, smul_eq_mul, ψ.area_le, k'] at key
  have vol := pos_of_mul_pos_right (q.trans_le ψ.area_le) (sq_nonneg _)
  replace key : v.acts E Y A ≤ (1 + ε) * (v.acts ψ Y A + c + 2 * ε) := le_of_mul_le_mul_left
    (by linarith [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ volume.real (tsupport ψ) * (v.acts ψ Y A + c + 2 * ε))]) (mul_pos vol z.pos)
  nlinarith [le_one v z a Y]

theorem tendsto_weight (p : 0 < t) (y : v.field Y) (a : v.field A) : Tendsto (v.acts · Y A) (plateau G t) (𝓝 (v.weight t Y A)) := by
  have := plateau_neBot (G := G) p
  refine tendsto_nhds_limUnder (tendsto_of_no_upcrossings dense_univ (fun b _ c _ l ⟨low, high⟩ => ?_)
    (isBoundedUnder_of_eventually_le ((cells S).mono fun E e => le_one v e a Y)) (isBoundedUnder_of ⟨0, fun E => v.acts_nonneg E Y A⟩))
  obtain ⟨ε, e, l⟩ := exists_pos_mul_lt (sub_pos.2 l) 4
  have n := Metric.tendsto_nhds.1 (((v.act.continuous y).comp continuous_inv).tendsto' 1 Y (by simp [v.act.one_apply y])) ε e
  obtain ⟨E, h, k, s⟩ := (high.and_eventually ((v.eventually_acts_le_acts p e).and (plateau_support n))).exists
  obtain ⟨ψ, h', k⟩ := (low.and_eventually (k Y A ε y a fun g m => le_of_lt (s m))).exists
  linarith

theorem eventually_weight_le (p : 0 < t) (e : 0 < ε) : ∀ᶠ E : Profile G in plateau G t, ∀ (Y A : Ω.Sub Unit) (c : ℝ), v.field Y → v.field A →
    (∀ g ∈ tsupport E, dist (v.act g⁻¹ Y) Y ≤ c) → v.weight t Y A ≤ v.acts E Y A + (c + 3 * ε) := by
  have := plateau_neBot (G := G) p
  filter_upwards [plateau_hull p e, plateau_bounds, cells S] with E ⟨O, _, s, f, l⟩ b z Y A c y a h
  have pos : 0 ≤ c := let ⟨g, n⟩ := DFunLike.ne_iff.1 z.2; dist_nonneg.trans (h g (subset_tsupport _ n))
  have lim := v.tendsto_weight p y a
  obtain ⟨m, ψ, g, q, d, r⟩ := exists_level_tiling E.continuous.isOpen_support E.hasCompactSupport p
    ((cells S).and (plateau_bounds.and (lim.eventually_const_lt (sub_lt_self _ e)))) (div_pos (mul_pos e z.pos) (pow_pos p 2))
  replace d : (↑(Finset.univ (α := Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => (ψ j).about (g j) := d.set_pairwise _
  have small (j) := (closure_mono (q j).2.2).trans z.1
  obtain ⟨D, u⟩ : ∃ D, D = ∑ j, (ψ j).about (g j) := ⟨_, rfl⟩
  have low : D.area * (v.weight t Y A - ε - c) ≤ D.area * v.acts D Y A := by
    rw [u, v.area_mul_acts_sum (fun j _ => small j) d a, Divisor.area_sum d, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Divisor.area_nonneg _)
    obtain ⟨⟨z, -, l⟩, i, -⟩ := q j
    have near := (abs_sub_le_iff.1 (v.abs_acts_sub_le z a a (v.act (g j)⁻¹ Y) Y)).2
    rw [← v.acts_act z a (small j) (v.act.mem _ y), v.act.apply_inv_apply _ y, dist_self] at near
    linarith [h _ (subset_tsupport _ i)]
  rw [← Divisor.finsetSup_eq_sum d] at u
  have ⟨i, k⟩ : tsupport D ⊆ tsupport E ∧ D.peak ≤ t := u ▸ Finset.sup_induction (p := fun D : Profile G => tsupport D ⊆ tsupport E ∧ D.peak ≤ t)
    ⟨Divisor.tsupport_subset bot_le, Divisor.peak_zero.trans_le p.le⟩ (fun _ a _ b => by simp [Divisor.tsupport_sup_eq, a, b])
    fun j _ => ⟨closure_mono (q j).2.2, by simpa using Divisor.peak_le.2 (q j).1.2.1.2⟩
  replace i : tsupport (E ⊔ D : Profile G) ⊆ tsupport E := by simpa [Divisor.tsupport_sup_eq] using i
  have z' : S.IsCell (E ⊔ D) := ⟨i.trans z.1, Divisor.area_pos.1 (z.pos.trans_le (Divisor.area_mono le_sup_left))⟩
  grw [v.area_mul_acts_mono z' a le_sup_right, le_add_area v z' a le_sup_left,
    area_le_of_support (E := E ⊔ D) (fun x => sup_le (b.2 x) (Divisor.peak_le.1 k x)) ((subset_tsupport _).trans (i.trans s)) f, l] at low
  have large : E.area ≤ D.area + ε * E.area := by
    have fin := measure_ne_top_of_subset ((subset_tsupport E).trans s) f
    have cover : Function.support E = {x | x ∈ Function.support E ∧ ∃ j, t ≤ ψ j (x * (g j)⁻¹)} ∪ {x | x ∈ Function.support E ∧ ∀ j, ψ j (x * (g j)⁻¹) < t} := by
      ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, ← and_or_left, ← not_lt, ← not_forall, em', and_true]
    grw [← (le_div_iff₀' (pow_pos p 2)).1 r, ← D.le_area (V := {x | x ∈ Function.support E ∧ ∃ j, t ≤ ψ j (x * (g j)⁻¹)}) p.le, ← mul_add,
      ← measureReal_union_le, ← cover, area_le_of_support b.2 le_rfl fin]
    exact fun x ⟨_, j, l⟩ => l.trans (by simpa [u] using Divisor.le_def.1 (Finset.le_sup (f := fun j => (ψ j).about (g j)) (Finset.mem_univ j)) x)
  have one := le_of_tendsto lim ((cells S).mono fun E e => le_one v e a Y)
  obtain n | n := le_total (v.weight t Y A - ε - c) 0
  · linarith [v.acts_nonneg E Y A]
  refine le_of_mul_le_mul_left ?_ z.pos
  linarith [mul_le_mul_of_nonneg_right large n, mul_le_of_le_one_right (mul_pos e z.pos).le (by linarith : v.weight t Y A - ε - c ≤ 1)]

theorem eventually_abs_weight (p : 0 < t) (e : 0 < ε) : ∀ᶠ E : Profile G in plateau G t, ∀ {Y A : Ω.Sub Unit} {c : ℝ}, v.field Y → v.field A →
    (∀ g ∈ tsupport E, dist (v.act g⁻¹ Y) Y ≤ c) → |v.acts E Y A - v.weight t Y A| ≤ c + ε := by
  have := plateau_neBot (G := G) p
  filter_upwards [v.eventually_acts_le_acts p (div_pos e three_pos), v.eventually_weight_le p (div_pos e three_pos)] with E u l Y A c y a h
  exact abs_sub_le_iff.2 ⟨by linarith [ge_of_tendsto ((v.tendsto_weight p y a).add_const _) (u Y A c y a h)], by linarith [l Y A c y a h]⟩

end Surface.Var
end SteinbergRankThree
