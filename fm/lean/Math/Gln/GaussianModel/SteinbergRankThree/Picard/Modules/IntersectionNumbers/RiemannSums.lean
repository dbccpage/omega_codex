import Gln.GaussianModel.SteinbergRankThree.Surface.Profile

namespace SteinbergRankThree.Picard.Modules.Numbers

open Maass Divisor Filter Topology MeasureTheory Set
open scoped Pointwise

variable {G : HaarGroup} {U K O : Set G} {ε : ℝ}

theorem exists_bump (k : IsCompact K) (o : IsOpen O) (l : K ⊆ O) : ∃ ψ : Profile G, (∀ g ∈ K, ψ g = 1) ∧ ψ.peak ≤ 1 ∧ tsupport ψ ⊆ O :=
  let ⟨f, a, b, c, d⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k o l
  ⟨.ofFun f (fun g => (d g).1) f.continuous b, a, peak_le.2 fun g => (d g).2, c⟩

theorem exists_outer (b : IsCompact (closure U)) (n : volume (frontier U) = 0) (o : IsOpen O) (l : closure U ⊆ O) (e : 0 < ε) :
    ∃ ψ : Profile G, (∀ g ∈ closure U, 1 < ψ g) ∧ tsupport ψ ⊆ O ∧ ψ.area ≤ volume.real U + ε := by
  suffices ∀ ε > 0, ∃ ψ : Profile G, (∀ g ∈ closure U, ψ g = 1) ∧ tsupport ψ ⊆ O ∧ ψ.area ≤ volume.real U + ε by
    obtain ⟨ψ, a, s, m⟩ := this _ (half_pos e)
    obtain ⟨c, h, (k : 1 < c)⟩ := ((((Continuous.tendsto' (f := fun c : ℝ => c ^ 2 * ψ.area) (by fun_prop) 1 ψ.area (by simp)).eventually_le_const
      (u := volume.real U + ε) (by linarith)).filter_mono (nhdsWithin_le_nhds (s := Ioi 1))).and self_mem_nhdsWithin).exists
    exact ⟨c • ψ, fun g m => by simp [a g m, k], (tsupport_smul_subset ..).trans s, by rwa [area_smul, max_eq_left (by linarith)]⟩
  intro ε e
  obtain ⟨V, s, v, m⟩ := b.exists_isOpen_lt_add (μ := volume) (ENNReal.ofReal_pos.2 e).ne'
  obtain ⟨ψ, a, p, t⟩ := exists_bump b (o.inter v) (subset_inter l s)
  refine ⟨ψ, a, t.trans inter_subset_left, ?_⟩
  have f := b.measure_ne_top (μ := volume)
  rw [measure_closure_of_null_frontier n] at m f
  grw [ψ.area_le, pow_le_one₀ ψ.peak_nonneg p, one_mul]
  refine (ENNReal.toReal_mono (by finiteness) ((measure_mono (t.trans inter_subset_right)).trans m.le)).trans_eq ?_
  rw [ENNReal.toReal_add f (by simp), ENNReal.toReal_ofReal e.le]; rfl

theorem exists_inner (o : IsOpen U) (f : volume U ≠ ⊤) (e : 0 < ε) : ∃ ψ : Profile G, ψ.peak ≤ 1 ∧ tsupport ψ ⊆ U ∧ volume.real U - ε ≤ ψ.area := by
  obtain ⟨K, s, k, m⟩ := o.measurableSet.exists_isCompact_lt_add f (ENNReal.ofReal_pos.2 e).ne'
  obtain ⟨ψ, a, p, t⟩ := exists_bump k o s
  have c := k.measure_ne_top (μ := volume)
  have x := ENNReal.toReal_mono (by finiteness) m.le
  rw [ENNReal.toReal_add c (by simp), ENNReal.toReal_ofReal e.le] at x
  exact ⟨ψ, p, t, le_trans (by simpa [Measure.real] using x) (le_area zero_le_one fun g m => (a g m).ge)⟩

theorem exists_riemann (o : IsOpen U) (b : IsCompact (closure U)) {f : G → ℝ} (c : Continuous f) {W : G → Set G} (w : ∀ g, W g ∈ 𝓝 g) (e : 0 < ε) :
    ∃ (n : ℕ) (φ : Fin n → Profile G) (g : Fin n → G), (∀ i, φ i ≠ 0 ∧ (φ i).peak ≤ 1 ∧ tsupport (φ i) ⊆ U ∩ W (g i)) ∧
      (Pairwise fun i j => Disjoint (φ i) (φ j)) ∧ (∫ x in U, f x) - ε ≤ ∑ i, f (g i) * (φ i).area := by
  have fin : volume U ≠ ⊤ := ne_top_of_le_ne_top b.measure_ne_top (measure_mono subset_closure)
  obtain ⟨M, M0, bound⟩ := (b.image c).isBounded.exists_pos_norm_le
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (2 * M + volume.real U)
  obtain ⟨V, v, cover⟩ : ∃ V ∈ 𝓝 (1 : G), ∀ x ∈ closure U, ∃ g, ∀ y ∈ V, ∀ z ∈ V, y * z⁻¹ * x ∈ W g ∧ f (y * z⁻¹ * x) ≤ f g + δ := by
    refine Eventually.exists_mem_of_smallSets <| b.induction_on (by simp) (fun _ _ l h => h.mono fun _ h x m => h x (l m))
      (fun _ _ h k => (h.and k).mono fun _ h x m => m.elim (h.1 x) (h.2 x)) fun g _ => ?_
    have := (Continuous.tendsto' (f := fun p : (G × G) × G => p.1.1 * p.1.2⁻¹ * p.2) (by fun_prop) ((1, 1), g) g (by simp)).eventually
      (Eventually.and (w g) ((c.tendsto g).eventually_le_const (lt_add_of_pos_right _ d)))
    rw [nhds_prod_eq, nhds_prod_eq] at this
    obtain ⟨⟨V, N⟩, ⟨v, n⟩, h⟩ := ((𝓝 (1 : G)).basis_sets.prod_self.prod (𝓝 g).basis_sets).eventually_iff.1 this
    exact ⟨N, nhdsWithin_le_nhds n, eventually_smallSets.2 ⟨V, v, fun _ l x m => ⟨g, fun y a z b => @h ((y, z), x) ⟨⟨l a, l b⟩, m⟩⟩⟩⟩
  obtain ⟨ψ, peak, inside, big⟩ := exists_inner o fin d
  obtain ⟨n, χ, x, h, disjoint, sum, -⟩ := ψ.exists_tiles v d
  have sub (i) := (tsupport_subset (h i).2.2).trans inside
  have : ∀ i, ∃ g, ∀ y ∈ tsupport ((χ i).about (x i)), y ∈ W g ∧ f y ≤ f g + δ := fun i => by
    obtain ⟨z, ne⟩ := DFunLike.ne_iff.1 (h i).1
    have m : z ∈ tsupport (χ i) := subset_closure ne
    refine (cover (z * x i) (subset_closure (sub i (by simpa [tsupport_about_eq] using m)))).imp fun g k y a => ?_
    rw [tsupport_about_eq] at a
    simpa [mul_assoc] using k _ ((h i).2.1 a) z ((h i).2.1 m)
  choose g near using this
  refine ⟨n, fun i => (χ i).about (x i), g, fun i => ⟨area_pos.1 (by simpa using area_pos.2 (h i).1), (peak_mono (h i).2.2).trans peak,
    fun y m => ⟨sub i m, (near i y m).1⟩⟩, disjoint, ?_⟩
  replace h (i) := (h i).2.2
  obtain ⟨φ, eq⟩ : ∃ φ : Fin n → Profile G, ∀ i, (χ i).about (x i) = φ i := ⟨_, fun _ => rfl⟩
  simp only [eq] at h sub near disjoint ⊢
  replace sum : ψ.area - δ ≤ ∑ i, (φ i).area := by simpa only [← eq, area_about] using sum
  have one (y) : ∑ i, φ i y ^ 2 ≤ 1 := by
    have : ∑ i, φ i y ≤ 1 := le_trans (by simp [finsetSup_eq_sum (s := .univ) fun _ _ _ _ ne => disjoint ne])
      (peak_le.1 ((peak_mono (Finset.sup_le (s := .univ) fun i _ => h i)).trans peak) y)
    exact (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => (φ i).nonneg y).trans (pow_le_one₀ (Finset.sum_nonneg fun i _ => (φ i).nonneg y) this)
  have int (a : ℝ) : IntegrableOn (fun y => f y - a) U := ((c.sub continuous_const).continuousOn.integrableOn_compact b).mono_set subset_closure
  have key : ∫ y in U, (f y - (M + δ)) ≤ ∑ i, (f (g i) - M) * (φ i).area := by
    simp only [area, ← integral_const_mul]
    rw [← integral_indicator o.measurableSet, ← integral_finsetSum _ fun i _ => (φ i).integrable_sq.const_mul _]
    refine integral_mono ((int _).integrable_indicator o.measurableSet) (integrable_finsetSum _ fun i _ => (φ i).integrable_sq.const_mul _) fun y => ?_
    by_cases m : y ∈ U
    · have : f y ≤ M := (le_abs_self _).trans (bound _ ⟨y, subset_closure m, rfl⟩)
      calc _ ≤ (f y - (M + δ)) * ∑ i, φ i y ^ 2 := by rw [indicator_of_mem m]; nlinarith [one y]
        _ ≤ _ := (Finset.mul_sum ..).trans_le <| Finset.sum_le_sum fun i _ => by
          by_cases k : y ∈ tsupport (φ i)
          exacts [mul_le_mul_of_nonneg_right (by linarith [(near i y k).2]) (sq_nonneg _), by simp [image_eq_zero_of_notMem_tsupport k]]
    · simp [m, fun i => image_eq_zero_of_notMem_tsupport (mt (@sub i y) m)]
  rw [integral_sub (f := f) (by simpa [IntegrableOn] using int 0) (integrableOn_const (C := M + δ) fin).integrable] at key
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, setIntegral_const, smul_eq_mul] at key
  nlinarith

end SteinbergRankThree.Picard.Modules.Numbers
