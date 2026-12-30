import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.CellDependence
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Plateau

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Function

variable {G : HaarGroup} {t ε : ℝ} {p : Profile G → Prop} {𝒦 : Set G}

namespace Smooth

theorem exists_plateau (q : 0 < t) (h : ∀ᶠ ψ in plateau G t, p ψ) : ∃ V ∈ 𝓝 (1 : G), ∀ φ : Profile G, φ ≠ 0 → tsupport φ ⊆ V → φ.peak ≤ 1 →
    ∃ ψ : Profile G, p ψ ∧ support ψ ⊆ support φ ∧ t ^ 2 / 2 * φ.area ≤ ψ.area := by
  obtain ⟨⟨V, δ⟩, ⟨n, d⟩, h⟩ := ((((𝓝 (1 : G)).basis_sets.smallSets.comap _).inf_principal _).inf
    ((nhds_basis_Ioo_pos (1 : ℝ)).comap _)).eventually_iff.1 h
  obtain ⟨r, a, b⟩ := exists_between (max_lt (sub_lt_self (1 : ℝ) d) one_half_lt_one)
  rw [max_lt_iff] at a
  refine ⟨V, n, fun φ z s k => ?_⟩
  have o := φ.continuous.isOpen_support
  have f := measure_ne_top_of_subset (subset_tsupport φ) (φ.hasCompactSupport.measure_ne_top (μ := volume))
  have A : φ.area ≤ volume.real (support φ) := by
    rw [← integral_indicator_one o.measurableSet]
    refine integral_mono φ.integrable_sq ((integrableOn_const f).integrable_indicator o.measurableSet) fun g => Set.le_indicator_apply
      (fun _ => pow_le_one₀ (φ.nonneg g) ((φ.le_peak g).trans k)) fun h => by simp [notMem_support.1 h]
  have O := (Divisor.area_pos.2 z).trans_le A
  have r0 : 0 < r := one_half_pos.trans a.2
  obtain ⟨K, sK, c, l⟩ := o.exists_lt_isCompact ((ENNReal.ofReal_lt_iff_lt_toReal (mul_pos r0 O).le f).2 (mul_lt_of_lt_one_left O b))
  have l : _ < volume.real K := (ENNReal.ofReal_lt_iff_lt_toReal (mul_pos r0 O).le c.measure_ne_top).1 l
  obtain ⟨ψ, sψ, top, le⟩ : ∃ ψ : Profile G, tsupport ψ ⊆ support φ ∧ K ⊆ {g | ψ g = t} ∧ ∀ g, ψ g ≤ t := by
    obtain ⟨χ, -, sχ, one, le⟩ := (⊥ : Level G).exists_cutoff c (by rintro g m _ ⟨⟩; simpa) (o.mem_nhdsSet.2 sK)
    exact ⟨t • χ, (Divisor.tsupport_smul_subset ..).trans sχ, fun g m => by simp [one g m, q.le], fun g => by simpa [q.le, q] using le g⟩
  have i : {g | ψ g = t} ⊆ tsupport ψ := fun g h => subset_tsupport _ (h.trans_ne q.ne')
  have f' := measure_ne_top_of_subset sψ f
  have v₁ := measureReal_mono top (measure_ne_top_of_subset i f'); have v₂ := measureReal_mono i f'; have v₃ := measureReal_mono sψ f
  have w : 0 < volume.real (tsupport ψ) := by linarith [mul_pos r0 O]
  have B : t ^ 2 / 2 * φ.area ≤ ψ.area := by
    grw [← ψ.le_area q.le fun g m => (top m).ge, ← l, ← a.2, A]; exact le_of_eq (by ring)
  exact ⟨ψ, h ⟨⟨sψ.trans ((subset_tsupport φ).trans s), Divisor.area_pos.1 (B.trans_lt' (mul_pos (by positivity) (Divisor.area_pos.2 z))), le⟩,
    a.1.trans ((lt_div_iff₀ w).2 (by nlinarith)), (div_le_one_of_le₀ v₂ w.le).trans_lt (lt_add_of_pos_right _ d)⟩, (subset_tsupport ψ).trans sψ, B⟩

theorem tendsto_conj_plateau (c : IsCompact 𝒦) :
    Tendsto (fun x : Profile G × G => (x.2 • x.1).about x.2⁻¹) (plateau G t ×ˢ 𝓟 𝒦) (plateau G t) := by
  refine tendsto_plateau (fun V n => ?_) ((plateau_bounds.prod_inl _).mono fun x h g => by simpa using h.2 _)
    ((tendsto_share_plateau.comp tendsto_fst).congr fun x => ?_)
  · have w := c.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun u g => g * u * g⁻¹ ∈ V) fun g _ =>
      Continuous.tendsto' (f := fun x : G × G => x.2 * x.1 * x.2⁻¹) (by fun_prop) (1, g) 1 (by simp) n
    refine eventually_prod_principal_iff.2 ((plateau_support w).mono fun α s g m u h => ?_)
    rw [Divisor.tsupport_about_eq, Divisor.tsupport_translate_eq] at h
    simpa using s h g m
  · rw [Divisor.tsupport_about_eq, Divisor.tsupport_translate_eq,
      show {g | (x.2 • x.1).about x.2⁻¹ g = t} = (· * x.2) ⁻¹' ((x.2⁻¹ * ·) ⁻¹' {g | x.1 g = t}) by simp]
    simp only [Measure.real, measure_preimage_mul_right, measure_preimage_mul, comp_apply]

end Smooth

namespace Surface.Var
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι] {v : S.Var}
  {B : Ω.Sub ι} {α : Profile G}

theorem acts_act_self {g : G} (s : tsupport α ⊆ S.nhd) (s' : tsupport ((g • α).about g⁻¹) ⊆ S.nhd) (b : v.field B) :
    v.acts α (v.act g B) (v.act g B) = v.acts ((g • α).about g⁻¹) B B := by
  refine (eventually_const (f := v.fresh)).1 ?_
  filter_upwards [v.fresh_mem, v.fresh_fits s', v.fresh_dom b] with T m f a
  have e : (Scaling.inner g).app ((g • α).about g⁻¹) = α := by ext; simp
  have m' := v.translate_mem m g
  have f' : S.Fits (T.translate g) α := ⟨v.subset m', s, by simpa using f.wide⟩
  have n : v.const (T.space.pow ι) := Class.pow _ (v.const_space m)
  have j := v.emb_jets m f (v.act g).toPartialRankEmbedding (.inner g) m' (by rwa [e])
    (fun ψ => (v.act_K g m ψ).trans (by rw [T.K_smul, T.translate_K]; congr 1; ext; simp)) (Map.act v g).const (v.dom_act · g) a
  rw [e] at j
  rw [v.acts_eq m f a a.2, v.acts_eq m' f' (v.dom_act a g) (v.dom_act a g).2, ← j,
    ← (v.act g).exc_apply_apply (Class.inf _ b (v.const_le n)) (v.field_jets m f a), PHom.map_inf _ b (v.const_le n)]
  exact congrArg₂ _ congr(exc (_ ⊓ $((v.act_const g n).symm)) _) (congrArg (T.unit * ·) (by simp))

theorem HolderAlong.compact (h : v.HolderAlong B) (b : v.field B) (c : IsCompact 𝒦) :
    ∃ C : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ α in plateau G (ε ^ C), ∀ g ∈ 𝒦, v.acts α (v.act g B) (v.act g B) ≤ ε :=
  h.imp fun C h => h.mono fun ε h => by
    filter_upwards [plateau_support S.nhd_mem,
      eventually_prod_principal_iff.1 ((Smooth.tendsto_conj_plateau c).eventually (h.and (plateau_support S.nhd_mem)))] with α s h g m
    exact (acts_act_self s (h g m).2 b).trans_le (h g m).1

theorem exists_tiled_cell (q : 0 < t) (e : 0 < ε) (b : v.field B) (h : ∀ᶠ ψ in plateau G t, v.acts ψ B B ≤ ε) (a : S.IsCell α) (k : α.peak ≤ 1)
    (l : ∀ g, 0 < α g → dist (v.act g B) B ≤ ε) :
    ∃ E : Profile G, support E ⊆ support α ∧ E.peak ≤ t ∧ t ^ 2 / 4 * α.area ≤ E.area ∧ E.area * v.acts E B B ≤ E.area * (3 * ε) := by
  obtain ⟨V, n, h⟩ := Smooth.exists_plateau q (h.and ((plateau_support S.nhd_mem).and plateau_bounds))
  have w := (v.act.continuous b).tendsto' 1 B (v.act.one_apply b) (Metric.closedBall_mem_nhds B e)
  obtain ⟨N, φ, g, f, d, A, -⟩ := α.exists_tiles (inter_mem n w) (half_pos a.pos)
  choose ψ y s r using fun i => h (φ i) (f i).1 (fun _ m => ((f i).2.1 m).1) (by simpa using (Divisor.peak_mono (f i).2.2).trans k)
  have s' (i) {u} (m : (ψ i).about (g i) u ≠ 0) : (φ i).about (g i) u ≠ 0 := by rw [Divisor.about_group_apply] at m ⊢; exact s i m
  have pos (i) {u} (m : (φ i).about (g i) u ≠ 0) : 0 < α u := (Divisor.apply_pos.2 m).trans_le ((f i).2.2 u)
  have d' : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fun i => (ψ i).about (g i) := fun i _ j _ z =>
    Divisor.disjoint_def.2 fun u => (Divisor.disjoint_def.1 (d z) u).imp (not_imp_not.1 (s' i)) (not_imp_not.1 (s' j))
  have c (i) : tsupport ((ψ i).about (g i)) ⊆ S.nhd := (closure_mono fun _ m => (pos i (s' i m)).ne').trans a.1
  refine ⟨∑ i, (ψ i).about (g i), fun u m => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, -, m⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Divisor.sum_apply ..).symm.trans_ne m)
    exact (pos i (s' i m)).ne'
  · rw [← Divisor.finsetSup_eq_sum d']
    exact Finset.sup_induction (p := fun E : Profile G => E.peak ≤ t) (by simp [q.le]) (fun _ a _ b => by simp [a, b])
      fun i _ => by rw [Divisor.peak_about]; exact Divisor.peak_le.2 (y i).2.2.2
  · simp only [Divisor.area_sum d', Divisor.area_about]
    grw [← Finset.sum_le_sum fun i _ => r i, ← Finset.mul_sum, ← A]; exact le_of_eq (by ring)
  rw [v.area_mul_acts_sum (fun i _ => c i) d' b, Divisor.area_sum d', Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Divisor.area_nonneg _)
  have z : S.IsCell (ψ i) := ⟨(y i).2.1, (y i).2.2.1⟩
  have x := (abs_le.1 (v.abs_acts_sub_le ⟨c i, Divisor.area_pos.1 (by simpa using z.pos)⟩ b b (v.act (g i) B) B)).1
  rw [v.acts_act z b (c i) b, dist_self] at x
  obtain ⟨u, m⟩ := DFunLike.ne_iff.1 (f i).1
  have l₁ : dist (v.act u B) B ≤ ε := ((f i).2.1 (subset_tsupport _ m)).2
  have l₂ := l (u * g i) (pos i (by simpa using m))
  rw [v.act.mul_apply _ _ b] at l₂
  rw [← (v.act (g i)).dist_eq (v.act.mem u b) b] at l₁
  linarith [(y i).1, dist_triangle_left (v.act (g i) B) B (v.act (g i) (v.act u B))]

theorem HolderAlong.holder (h : v.HolderAlong B) (b : v.field B) {C : ℕ}
    (l : ∀ U ∈ thin G, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ α ∈ U, ε ^ C ≤ α.area ∧ ∀ g, 0 < α g → dist (v.act g B) B ≤ ε) : v.Holder B := by
  obtain ⟨D, h⟩ := h
  refine ⟨4 * D + 2 * C + 1, fun U u => ?_⟩
  obtain ⟨V, n, δ, d, u⟩ := eventually_thin.1 u
  obtain ⟨c, c0, cδ, c1⟩ : ∃ c > 0, c ≤ δ ∧ c ≤ 1 := ⟨min δ 1, by positivity, by simp⟩
  have sq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    ((continuous_pow 2).tendsto' 0 0 (by simp)).inf (tendsto_principal_principal.2 fun _ p => pow_pos (M₀ := ℝ) p 2)
  filter_upwards [sq.eventually h, sq.eventually (l _ ((thin_support n).and (S.thin_isCell.and (thin_le one_pos)))),
    Ioc_mem_nhdsGT (show 0 < c ^ 2 / 4 by positivity)] with ε h ⟨α, ⟨sα, a, k⟩, A, l⟩ ⟨e, small⟩
  obtain ⟨E, s, k, r, x⟩ := exists_tiled_cell (by positivity) (by positivity) b h a (Divisor.peak_le.2 k) l
  have p : 0 < E.area := r.trans_lt' (mul_pos (by positivity) a.pos)
  have i : (c • E).area = c ^ 2 * E.area := by simp [c0.le]
  have p' : 0 < (c • E).area := by rw [i]; positivity
  have val (g) : (c • E) g = c * E g := by simp [c0.le]
  refine ⟨c • E, u _ (Divisor.area_pos.1 p') (fun g m => sα (subset_tsupport _ (s (right_ne_zero_of_mul m)))) fun g => ?_, ?_,
    le_of_mul_le_mul_left ?_ p'⟩
  · grw [val, E.le_peak, k, show ε ≤ 1 by nlinarith]; simpa
  · grw [i, ← r, ← A]
    exact (mul_le_mul_of_nonneg_left small (pow_pos e (4 * D + 2 * C)).le).trans_eq (by ring)
  · grw [v.area_mul_acts_mono ⟨(closure_mono s).trans a.1, Divisor.area_pos.1 p⟩ b (E' := c • E)
      (fun g => (val g).trans_le (mul_le_of_le_one_left (E.nonneg g) c1)), x, i]
    nlinarith [mul_pos p e]

end Surface.Var
end SteinbergRankThree
