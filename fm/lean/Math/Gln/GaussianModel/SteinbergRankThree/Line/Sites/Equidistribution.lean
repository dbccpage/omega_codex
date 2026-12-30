import Gln.GaussianModel.SteinbergRankThree.Line.Sites.DigitCentres
import Gln.GaussianModel.MaassForms.Curve.Divisor

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations.Ideles Maass Filter Topology MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : Place K} {r R : ℤ} {a b c : K} {u : Away v}

theorem measurableSet_square : MeasurableSet (square v) := Away.continuous_adele.measurable measurableSet_domain
theorem isCompact_closure_square : IsCompact (closure (square v)) :=
  let ⟨_, _, h⟩ := exists_domain_subset K
  (Away.isClosedEmbedding_adele.isCompact_preimage isCompact_cube).closure_of_subset (Set.preimage_mono h)

@[simp] theorem volume_square : volume (square v) = 1 := by simp only [volume_apply measurableSet_square, ← mem_domain_iff]; exact volume_domain

theorem eq_of_mem_square (x : u + addr v a ∈ square v) (y : u + addr v b ∈ square v) (d : a - b ∈ disc v 0) : a = b :=
  sub_eq_zero.1 ((existsUnique_square (u + addr v b)).unique ⟨d, by simpa⟩ ⟨zero_mem _, by simpa⟩)

theorem ncard_sites_square (h : 0 ≤ R) (u : Away v) : {a | a ∈ disc v R ∧ u + addr v a ∈ square v}.ncard = (pnorm v : ℝ) ^ R := by
  choose f d s using fun c => (existsUnique_square (u + addr v c)).exists
  simp only [add_assoc, ← map_add] at s
  rw [← Set.ncard_congr (s := centres v 0 R) (fun c _ => c + f c), Set.ncard_coe_finset, cast_card_centres h]; · simp
  · exact fun c m => ⟨add_mem (mem_disc_of_centre m) (disc_mono h (d c)), s c⟩
  · exact fun b c x y e => centre_unique x y (by rw [show b - c = f c - f b by grind]; exact sub_mem (d c) (d b))
  · intro a m
    obtain ⟨c, k, e⟩ := exists_centre 0 m.1
    exact ⟨c, k, (eq_of_mem_square m.2 (s c) (sub_sub a c _ ▸ sub_mem e (d c))).symm⟩

theorem denseRange_addr : DenseRange (addr v) := fun u => mem_closure_iff_nhds_zero.2 fun V m => by
  have t : Tendsto (fun n : ℕ => primeIdele v ^ n) atTop (fine K) := tendsto_comap_iff.2 <| by
    simpa only [Function.comp_def, map_pow, inorm_primeIdele] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (one_lt_pnorm' v))
  obtain ⟨n, h⟩ := (t.eventually (exists_round ((Away.continuous_proj (v := v)).neg.tendsto' 0 0 (by simp) m))).exists
  obtain ⟨g, h, -⟩ := h 0
  refine ⟨_, ⟨g (Away.adele u), rfl⟩, ?_⟩
  have : -Away.proj v _ ∈ V := h (Away.adele u)
  rw [map_sub, site, zero_add, proj_smul] at this; simpa using this

theorem eventually_exists_site {V : Set (Away v)} (h : V ∈ 𝓝 u) : ∀ᶠ r in atTop, ∀ u', ∃ a ∈ disc v r, u' + addr v a ∈ V := by
  obtain ⟨R, k⟩ := isCompact_closure_square.elim_directed_cover (fun r => ⋃ a ∈ disc v r, (· + addr v a) ⁻¹' interior V)
    (fun r => isOpen_biUnion fun a _ => isOpen_interior.preimage (continuous_add_const _))
    (fun u' _ => by
      obtain ⟨a, m⟩ := denseRange_addr.exists_mem_open ((isOpen_interior (s := V)).preimage (continuous_const_add u'))
        ⟨u - u', by simpa [mem_interior_iff_mem_nhds]⟩
      exact Set.mem_iUnion.2 ((eventually_mem_disc a).exists.imp fun _ d => Set.mem_biUnion d m))
    (Monotone.directed_le fun _ _ l => Set.biUnion_subset_biUnion_left (disc_mono l))
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 0] with r l p u'
  obtain ⟨a, d, s⟩ := (existsUnique_square u').exists
  obtain ⟨b, e, m⟩ := Set.mem_iUnion₂.1 (k (subset_closure s))
  exact ⟨a + b, add_mem (disc_mono p d) (disc_mono l e), by rw [map_add, ← add_assoc]; exact interior_subset m⟩

variable {f : Away v → ℝ}

theorem sum_sites_add (h : b ∈ disc v r) (u) : ∑ᶠ a ∈ disc v r, f (u + addr v b + addr v a) = ∑ᶠ a ∈ disc v r, f (u + addr v a) := by
  symm; rw [← finsum_comp_equiv (.addLeft b)]; simp only [Equiv.coe_addLeft, add_mem_cancel_left h, map_add, add_assoc]

theorem sum_sites_eq {K} (c : IsCompact K) {u'} (h : ∀ a, f (u' + addr v a) ≠ 0 → u + addr v a ∈ K) :
    ∑ᶠ a ∈ disc v r, f (u' + addr v a) = ∑ a ∈ (finite_sites c r u).toFinset, f (u' + addr v a) :=
  finsum_cond_eq_sum_of_cond_iff _ fun n => by simp [h _ n]

private theorem eventually_oscillation (c : Continuous f) (s : HasCompactSupport f) {ε : ℝ} (h : 0 < ε) : ∀ᶠ r : ℤ in atTop, ∀ u u',
    |∑ᶠ a ∈ disc v r, f (u + addr v a) - ∑ᶠ a ∈ disc v r, f (u' + addr v a)| ≤ ε * (pnorm v : ℝ) ^ r := by
  obtain ⟨W, k, n⟩ := exists_compact_mem_nhds (0 : Away v)
  have k := (IsCompact.prod s k).image continuous_sub
  obtain ⟨C, card⟩ := exists_card_sites_le k
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt h C
  have near := k.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun w x => |f x - f (x + w)| < δ) fun x _ =>
    ((c.comp continuous_snd).sub (c.comp (continuous_snd.add continuous_fst))).abs.continuousAt.eventually_lt continuousAt_const (by simpa)
  filter_upwards [eventually_exists_site (inter_mem n near), eventually_ge_atTop 0] with r dense pos u u'
  obtain ⟨b, d, m, near⟩ := dense (u' - u)
  rw [← sum_sites_add d u', show u' + addr v b = u + (u' - u + addr v b) by abel]
  generalize u' - u + addr v b = w at *
  rw [sum_sites_eq (u := u) k fun a z => ⟨(_, 0), ⟨subset_tsupport f z, mem_of_mem_nhds n⟩, sub_zero _⟩,
    sum_sites_eq (u := u) k fun a z => ⟨(_, w), ⟨subset_tsupport f z, m⟩, by dsimp only; abel⟩, ← Finset.sum_sub_distrib]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ δ fun a m => ?_, nsmul_eq_mul, card r u 0 _ (by simp), ← l]
  · lift r to ℕ using pos; norm_cast; push_cast; exact (mul_right_comm ..).le
  · rw [add_right_comm]; exact (near _ ((Set.Finite.mem_toFinset _).1 m).2).le

private theorem integral_sum_sites (c : Continuous f) (s : HasCompactSupport f) (h : 0 ≤ r) :
    IntegrableOn (fun u => ∑ᶠ a ∈ disc v r, f (u + addr v a)) (square v) ∧
      ∫ u in square v, ∑ᶠ a ∈ disc v r, f (u + addr v a) = (pnorm v : ℝ) ^ r * ∫ u', f u' := by
  classical
  have k := (IsCompact.prod s (isCompact_closure_square (v := v))).image continuous_sub
  have e : (square v).EqOn _ _ := fun u m =>
    sum_sites_eq (u := 0) (r := r) (u' := u) k fun a z => ⟨(_, u), ⟨subset_tsupport f z, subset_closure m⟩, by simp⟩
  have i : Integrable f := c.integrable_of_hasCompactSupport s
  have j a := (i.comp_add_right (addr v a)).restrict (s := square v)
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun a _ => j a) e.symm measurableSet_square, ?_⟩
  have t a : ∫ u in square v, f (u + addr v a) = ∫ u', ((· - addr v a) ⁻¹' square v).indicator f u' := by
    rw [← integral_indicator measurableSet_square, ← integral_sub_right_eq_self _ (addr v a)]; simp [Set.indicator_apply]
  rw [setIntegral_congr_fun measurableSet_square e, integral_finsetSum _ fun a _ => j a, funext t,
    ← integral_finsetSum _ fun a _ => i.indicator (measurable_sub_const _ measurableSet_square), ← integral_const_mul]
  refine congrArg _ (funext fun u' => ?_)
  simp only [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  rw [← ncard_sites_square h u', ← Set.ncard_coe_finset, ← Set.ncard_neg]
  congr 2; ext a
  simp only [Set.mem_neg, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, neg_mem_iff, Set.mem_preimage, map_neg, sub_neg_eq_add]
  exact ⟨fun m => ⟨m.1.1, m.2⟩, fun m => ⟨⟨m.1, (u', _), ⟨subset_tsupport f z, subset_closure m.2⟩, by simp⟩, m.2⟩⟩

theorem eventually_sum_sites {f : Away v → ℝ} (c : Continuous f) (s : HasCompactSupport f) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ r : ℤ in atTop, ∀ u, |(∑ᶠ a ∈ disc v r, f (u + addr v a)) / (pnorm v : ℝ) ^ r - ∫ u', f u'| ≤ ε := by
  filter_upwards [eventually_oscillation c s h, eventually_ge_atTop 0] with r o p u
  obtain ⟨i, e⟩ := integral_sum_sites c s p
  have p := zpow_pos (pnorm_pos v) r
  have := norm_setIntegral_le_of_norm_le_const (E := ℝ) (μ := volume) (s := square v) (by simp) fun u' _ => o u u'
  have _ : Fact (volume (square v) < ⊤) := ⟨by simp⟩
  rw [integral_sub (integrable_const _) i, e] at this
  rw [div_sub' p.ne', abs_div, abs_of_pos p, div_le_iff₀ p]
  simpa [Measure.real] using this

theorem tendsto_sum_sites {f : Away v → ℝ} (c : Continuous f) (s : HasCompactSupport f) {I : Type*} {l : Filter I} {r : I → ℤ} (h : Tendsto r l atTop)
    (u : I → Away v) : Tendsto (fun i => (∑ᶠ a ∈ disc v (r i), f (u i + addr v a)) / (pnorm v : ℝ) ^ r i) l (𝓝 (∫ u', f u')) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p => (h.eventually (eventually_sum_sites c s p)).mono fun _ h => h _

theorem mass_div (D : Div v) : D.mass = ∫ u, D u := Divisor.mass_eq_integral (G := Shift v) D
theorem mass_profile (α : Profile (Shift v)) : α.mass = ∫ u, α (shift u) := α.mass_eq_integral
theorem shift_smul_apply (u' : Away v) (D : Div v) (u) : (shift u' • D) u = D (u - u') := by simp [neg_add_eq_sub]

end SteinbergRankThree.Line
