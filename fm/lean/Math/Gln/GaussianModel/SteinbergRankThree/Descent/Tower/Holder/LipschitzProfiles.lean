import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile

noncomputable section
namespace Maass.Divisor
open SteinbergRankThree Filter Topology MeasureTheory Finset
open scoped Pointwise

variable {G : HaarGroup} {ι : Type} [Fintype ι] {V : Set G}

theorem Lipschitz.of_normed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ψ : Profile G} {f : G → E} {C : ℝ}
    (v : V ∈ 𝓝 1) (c : ContinuousOn f V) (p : 0 ≤ C) (h : ∀ x ∈ V, ∀ y ∈ V, ∀ u, ψ (u * x) ≤ ψ (u * y) + C * dist (f x) (f y)) : ψ.Lipschitz := by
  let e := (Module.finBasis ℝ E).equivFunL
  obtain ⟨K, k⟩ : ∃ K, AntilipschitzWith K e := ⟨_, e.antilipschitz⟩
  refine ⟨_, inferInstance, fun x => (C * K) • e (f x), V, v, by fun_prop, fun x a y b u => (h x a y b u).trans ?_⟩
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity), mul_assoc]
  gcongr; exact k.le_mul_dist ..

theorem Lipschitz.smul {ψ : Profile G} (l : ψ.Lipschitz) (t : ℝ) : (t • ψ).Lipschitz :=
  let ⟨_, _, _, _, v, c, h⟩ := l
  .of_normed v c (le_max_right t 0) fun x a y b u => by simpa [mul_add] using mul_le_mul_of_nonneg_left (h x a y b u) (le_max_right t 0)

theorem exists_large_fibre {f : G → ι → ℝ} (v : V ∈ 𝓝 1) (c : ContinuousOn f V) : ∃ C : ℕ, ∀ᶠ β : ℝ in 𝓝[>] 0,
    ∃ O ⊆ V, IsOpen O ∧ β ^ C < volume.real O ∧ ∀ x ∈ O, ∀ y ∈ O, dist (f x) (f y) ≤ β / 2 := by
  classical
  obtain ⟨W, w, sub, k⟩ := local_compact_nhds v
  obtain ⟨R, p, r⟩ := (k.image_of_continuousOn (c.mono sub)).isBounded.exists_pos_norm_le
  have fin : volume (interior W) ≠ ⊤ := ne_top_of_le_ne_top k.measure_ne_top (measure_mono interior_subset)
  have pos : 0 < volume.real (interior W) := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (interior_mem_nhds.2 w)).ne' fin
  refine ⟨2 * Fintype.card ι + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT pos, nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun β : ℝ => 8 * R * β + 3 * β ^ 2) (by fun_prop) 0 0
    (by simp)).eventually_le_const one_pos)] with β ⟨b, lt⟩ (small : _ ≤ _)
  have b4 : 0 < β / 4 := by positivity
  let N := ⌈R / (β / 4)⌉₊
  let A (q : ι → ℤ) := interior W ∩ f ⁻¹' Metric.ball (fun i => q i * (β / 4)) (β / 4)
  let s := Fintype.piFinset fun _ : ι => Icc (-N : ℤ) N
  suffices ∃ q, β ^ (2 * Fintype.card ι + 1) < volume.real (A q) by
    obtain ⟨q, h⟩ := this
    refine ⟨A q, fun _ m => sub (interior_subset m.1), (c.mono (interior_subset.trans sub)).isOpen_inter_preimage isOpen_interior Metric.isOpen_ball, h,
      fun x m y n => ?_⟩
    linarith [Metric.mem_ball.1 m.2, Metric.mem_ball.1 n.2, dist_triangle_right (f x) (f y) fun i => q i * (β / 4)]
  by_contra! h
  have cover : ⋃ q ∈ s, A q = interior W := (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left).antisymm fun x m => by
    refine Set.mem_biUnion (x := fun i => ⌊f x i / (β / 4)⌋) (Fintype.mem_piFinset.2 fun i => ?_) ⟨m, (dist_pi_lt_iff b4).2 fun i => ?_⟩
    · have : |f x i / (β / 4)| ≤ N := le_trans (by
        rw [abs_div, abs_of_pos b4]; gcongr; exact (norm_le_pi_norm (f x) i).trans (r _ ⟨x, interior_subset m, rfl⟩)) (Nat.le_ceil _)
      exact mem_Icc.2 ⟨Int.le_floor.2 (by simpa using (abs_le.1 this).1), by exact_mod_cast (Int.floor_le _).trans (abs_le.1 this).2⟩
    · rw [Real.dist_eq, abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ b4)]; exact Int.sub_floor_div_mul_lt _ b4
  have n : (2 * N + 1) * β ^ 2 ≤ 1 := by
    grw [show (N : ℝ) ≤ R / (β / 4) + 1 from (Nat.ceil_lt_add_one (by positivity)).le]
    exact le_trans (le_of_eq (by field_simp; ring)) small
  have card : #s = (2 * N + 1) ^ Fintype.card ι := by simp only [s, Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ]; congr 1; omega
  refine lt.not_ge ?_
  calc _ ≤ ∑ q ∈ s, volume.real (A q) := cover ▸ measureReal_biUnion_finset_le ..
    _ ≤ #s • β ^ (2 * Fintype.card ι + 1) := sum_le_card_nsmul _ _ _ fun q _ => h q
    _ = ((2 * N + 1) * β ^ 2) ^ Fintype.card ι * β := by rw [card, mul_pow]; push_cast [nsmul_eq_mul]; ring
    _ ≤ β := mul_le_of_le_one_left b.le (pow_le_one₀ (by positivity) n)

variable {ψ : ι → Profile G} {ζ : Profile G}

theorem exists_lower_margin (l : ∀ i, (ψ i).Lipschitz) (z : 0 < ζ 1) : ∃ C : ℕ, ∀ᶠ β : ℝ in 𝓝[>] 0,
    ∃ γ ≤ ζ, β ^ C ≤ γ.area ∧ ∀ i, Margin ((ψ i).lower β) γ (ψ i) := by
  choose κ _ f V v c h using l
  obtain ⟨W, w, mul⟩ := exists_nhds_one_split ((ζ.continuous.tendsto 1).eventually_const_le (half_lt_self z))
  obtain ⟨C, fibre⟩ := exists_large_fibre (f := fun x (p : Σ i, κ i) => f p.1 x p.2) (inter_mem (iInter_mem.2 v) (inter_mem w (inv_mem_nhds_one _ w)))
    (continuousOn_pi.2 fun p => (continuousOn_pi.1 (c p.1) p.2).mono fun _ m => Set.mem_iInter.1 m.1 _)
  refine ⟨C + 3, ?_⟩
  filter_upwards [fibre, Ioo_mem_nhdsGT z, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by simp)] with β ⟨O, sub, o, vol, near⟩ ⟨b, lt⟩ ⟨_, small⟩
  obtain ⟨y, m⟩ := nonempty_of_measureReal_ne_zero ((pow_pos b C).trans vol).ne'
  obtain ⟨K, ko, k, big⟩ := (o.preimage (continuous_const_mul y)).exists_lt_isCompact (μ := volume) (r := .ofReal (β ^ C)) (by
    rw [measure_preimage_mul]; exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 vol).trans_le ENNReal.ofReal_toReal_le)
  obtain ⟨φ, one, supp, le⟩ := exists_profile k (o.preimage (continuous_const_mul y)) ko
  have val (x) : ((β / 2) • φ) x = β / 2 * φ x := by rw [smul_apply, max_eq_left (by positivity)]
  refine ⟨(β / 2) • φ, le_def.2 fun x => ?_, le_trans ?_ (le_area (V := K) (half_pos b).le fun g m => by rw [val, one g m, mul_one]), fun i u x p q => ?_⟩
  · by_cases e : φ x = 0
    · simp [e]
    have : ζ 1 / 2 ≤ ζ x := by simpa using mul _ (sub m).2.2 _ (sub (supp e)).2.1
    rw [val]; nlinarith [le x]
  · grw [← show β ^ C ≤ volume.real K from (ENNReal.ofReal_le_iff_le_toReal k.measure_ne_top).1 big.le]
    linarith [mul_le_mul_of_nonneg_left small.le (pow_pos b (C + 2)).le, show β ^ (C + 3) = β ^ (C + 2) * β by ring,
      show (β / 2) ^ 2 * β ^ C = β ^ (C + 2) * (1 / 4) by ring]
  · have n : y * x ∈ O := supp (right_ne_zero_of_mul q.ne')
    have d : dist (f i y) (f i (y * x)) ≤ β / 2 := (dist_pi_le_iff (half_pos b).le).2 fun j => (dist_pi_le_iff (half_pos b).le).1 (near _ m _ n) ⟨i, j⟩
    have := h i _ (Set.mem_iInter.1 (sub m).1 i) _ (Set.mem_iInter.1 (sub n).1 i) (u * y⁻¹)
    rw [inv_mul_cancel_right, mul_assoc, inv_mul_cancel_left] at this
    rw [lower_apply, max_eq_left b.le] at p ⊢
    rw [max_eq_left (by grind), val, smul_eq_mul]; nlinarith [le x]

theorem area_sub_lower_le (ψ : Profile G) {δ : ℝ} (d : 0 ≤ δ) : ψ.area ≤ (ψ.lower δ).area + 2 * δ * ∫ g, ψ g := by
  rw [area, area, ← integral_const_mul, ← integral_add (integrable_sq _) (ψ.integrable.const_mul _)]
  refine integral_mono (integrable_sq _) ((integrable_sq _).add (ψ.integrable.const_mul _)) fun g => ?_
  simp only [lower_apply, max_eq_left d]
  rcases max_cases (ψ g - δ) 0 with ⟨e, l⟩ | ⟨e, l⟩ <;> rw [e] <;> nlinarith [ψ.nonneg g]

theorem exists_margin (l : ∀ i, (ψ i).Lipschitz) (n : ∀ i, ψ i ≠ 0) (z : 0 < ζ 1) : ∃ C : ℕ, ∀ᶠ β : ℝ in 𝓝[>] 0,
    ∃ γ ≤ ζ, β ^ C ≤ γ.area ∧ ∀ i, ∃ χ ≤ ψ i, Margin χ γ (ψ i) ∧ (1 - β) * (ψ i).area < χ.area := by
  obtain ⟨C, h⟩ := exists_lower_margin l z
  have t : Tendsto (fun β : ℝ => β ^ 2) (𝓝[>] 0) (𝓝[>] 0) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).inf
    (tendsto_principal_principal.2 fun _ p => pow_pos (M₀ := ℝ) p 2)
  refine ⟨2 * C, ?_⟩
  filter_upwards [t.eventually h, self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun i =>
    (Continuous.tendsto' (f := fun β : ℝ => 2 * β * ∫ g, ψ i g) (by fun_prop) 0 0 (by simp)).eventually_lt_const (area_pos.2 (n i)))]
    with β ⟨γ, le, big, m⟩ (b : 0 < β) small
  exact ⟨γ, le, by rwa [pow_mul], fun i => ⟨_, lower_le_self _ _, m i, by nlinarith [(ψ i).area_sub_lower_le (sq_nonneg β), small i]⟩⟩

end Maass.Divisor
