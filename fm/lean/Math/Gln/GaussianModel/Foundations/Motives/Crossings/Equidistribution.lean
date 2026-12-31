import Gln.GaussianModel.Foundations.Motives.Crossings.Bands
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square MeasureTheory Set Metric ArithmeticFunction
open Zeros (corr)
variable {Z Z' : Flow} {B C g : Z → ℝ} {U : Set Z} {κ : Measure Z} {𝓔 : Zeros.Energy Z}

theorem eventually_high (k : HasCompactSupport g) (a : ℝ) : ∀ᶠ u in comap Z.pos atTop, ∀ z ∈ tsupport (Z.shift u g), a < Z.pos z := by
  obtain ⟨b, h⟩ := IsCompact.bddBelow_image k Z.continuous_pos.continuousOn
  filter_upwards [tendsto_comap.eventually_gt_atTop (a - b)] with u l z m
  have := h ⟨_, (tsupport_shift u).le m, rfl⟩; simp at this; linarith

theorem eventually_integrable (r : Zeros.RadonOn {1}ᶜ κ) (co : Continuous g) (k : HasCompactSupport g) :
    ∀ᶠ u in comap Z.pos atTop, Integrable (Z.shift u g) κ := (eventually_high k 0).mono fun u h =>
  have k := k.comp_homeomorph (.mulRight u⁻¹)
  Zeros.integrable_of_finite (co.comp (by fun_prop)) k (r.finite k fun z m e => (h z m).ne' (e ▸ Z.pos_one))

theorem tendsto_integral_shift_corr (k : 𝓔.Crosses κ) (b : 𝓔.Tame B) (q : 𝓔.Tame C) :
    Tendsto (fun u => (∫ z, Z.shift u (corr B C) z ∂κ) / Z.exp u) (comap Z.pos atTop) (𝓝 (mass B * comass C)) := by
  have t : Tendsto (fun u => (Z.exp u)⁻¹) (comap Z.pos atTop) (𝓝 0) := (Real.tendsto_exp_atTop.comp tendsto_comap).inv_tendsto_atTop
  have t₁ : Tendsto (fun u => 𝓔.E (Zeros.shift u⁻¹ B)) (comap Z.pos atTop) (𝓝 0) := by simpa [(𝓔.shift _ b.1).2] using t.mul_const _
  have t₂ : Tendsto (fun u => 𝓔.E (C + Zeros.shift u⁻¹ B)) (comap Z.pos atTop) (𝓝 (𝓔.E C)) := by
    refine tendsto_order.2 ⟨fun a l => ?_, fun a l => (((t₁.sqrt.const_add √(𝓔.E C)).pow 2).eventually (gt_mem_nhds (by simpa [𝓔.nonneg q.1]))).mono
      fun u => (Real.sqrt_le_iff.1 (𝓔.add q.1 (b.shift _).1).2).2.trans_lt⟩
    obtain ⟨δ, p, h⟩ := 𝓔.cancel q.1 q.2 _ (half_pos (sub_pos.2 l))
    exact (t₁.eventually (ge_mem_nhds p)).mono fun u l => by linarith [h _ (b.shift u⁻¹).1 (b.shift u⁻¹).2 l]
  have := ((t.mul_const (comass B * mass C)).const_add (mass B * comass C)).sub ((t₂.sub t₁).sub_const (𝓔.E C))
  simp only [zero_mul, add_zero, sub_zero, sub_self] at this
  obtain ⟨a, le⟩ := IsCompact.bddAbove_image b.compact Z.continuous_pos.continuousOn
  refine this.congr' ((eventually_high q.compact a).mono fun u h => eq_div_of_mul_eq (Z.exp_pos u).ne' ?_)
  have e := 𝓔.len_shift (b.shift u⁻¹) q u
  rw [show Zeros.shift u (Zeros.shift u⁻¹ B) = B by ext; simp [Zeros.shift],
    k.len .zero b (q.shift u) (disjoint_left.2 fun z m m' => (h z m').not_ge (le ⟨z, m, rfl⟩))] at e
  refine .trans ?_ (e.symm.trans (by simp only [Flow.shift, Zeros.shift, corr, mul_assoc]))
  simp only [Zeros.Energy.len, zero_add, 𝓔.energy_zero, add_comm C, show Zeros.mass = mass (Z := Z) from rfl, show Zeros.comass = comass (Z := Z) from rfl,
    show Zeros.shift = Z.shift from rfl, mass_shift, comass_shift, Z.exp_inv]; ring

variable {L : Lin} [World L] [Sheaves L] [Places L] (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem tendsto_total (co : Continuous g) (k : HasCompactSupport g) :
    Tendsto (fun u => (∫ z, Z.shift u g z ∂c.κTotal) / Z.exp u) (comap Z.pos atTop) (𝓝 (comass g)) := by
  have ev {g : Z → ℝ} := eventually_integrable (g := g) c.crosses_total.radon
  have int {g : Z → ℝ} (co : Continuous g) (k : HasCompactSupport g) : Integrable fun z => Z.exp z * g z :=
    (Z.continuous_exp.mul co).integrable_of_hasCompactSupport k.mul_left
  wlog n : 0 ≤ g generalizing g
  · have k₁ : HasCompactSupport (g ⊔ 0) := k.sup .zero; have c₁ : Continuous (g ⊔ 0) := co.sup continuous_const
    convert ((this c₁ k₁ le_sup_right).sub (this (c₁.sub co) (k₁.sub k) (sub_nonneg.2 le_sup_left))).congr' ?_ using 2
    · rw [comass, comass, comass, ← integral_sub (int c₁ k₁) (int (c₁.sub co) (k₁.sub k))]; simp [mul_sub]
    · filter_upwards [ev c₁ k₁, ev (c₁.sub co) (k₁.sub k)] with u i j
      rw [← sub_div, ← integral_sub i j]; simp [Flow.shift]
  have near {C} (q : c.square.energy.Tame C) {η} (p : 0 < η) : ∃ f, Zeros.Within (cthickening 1 (tsupport C)) f ∧ (∀ z, |f z - C z| ≤ η) ∧
      Tendsto (fun u => (∫ z, Z.shift u f z ∂c.κTotal) / Z.exp u) (comap Z.pos atTop) (𝓝 (comass C)) := by
    obtain ⟨δ, p, h⟩ := q.self.abs_crossCorrelation_sub_le p
    obtain ⟨B, ⟨b, f, m⟩, d⟩ := ((thin_within (c := c) (inter_mem (ball_mem_nhds 1 p) (closedBall_mem_nhds 1 one_pos))).and (c.square.eventually_diagonal one_pos)).exists
    refine ⟨(mass B)⁻¹ • corr B C, ((b.corr q.self).mono ((b.corr q.self).4.trans (mul_subset_iff.2 fun x i y j => mem_cthickening_of_dist_le _ y _ _ j ?_))).smul (by positivity),
      fun z => ?_, ?_⟩
    · rw [← dist_mul_left x⁻¹, ← dist_mul_right _ _ y⁻¹, dist_comm]; simpa using (b.4 i).2
    · have := h B (b.mono fun _ m => (b.4 m).1) z
      rw [show Zeros.comass B = mass B from d.comass, ← inv_mul_le_iff₀ m, ← abs_of_pos (inv_pos.2 m), ← abs_mul] at this
      simpa [mul_sub, m.ne'] using this
    · simpa [Flow.shift, integral_const_mul, mul_div_assoc, m.ne'] using (tendsto_integral_shift_corr c.crosses_total ⟨f, b.1⟩ q).const_mul (mass B)⁻¹
  obtain ⟨Q, q, -, one⟩ := c.square.energy.exists_one_le (IsCompact.cthickening (r := 1) k) isOpen_univ (subset_univ _)
  obtain ⟨G, w, close, tG⟩ := near q one_half_pos
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (5 * comass Q + 5)
  obtain ⟨C, t, lo, hi⟩ := c.square.energy.exists_tame_le co k n p
  obtain ⟨f, w', close', tf⟩ := near t p
  have bound z : |g z - C z| ≤ η * Q z ∧ |g z - f z| ≤ 4 * η * G z := by
    by_cases m : z ∈ cthickening 1 (tsupport g)
    · have := abs_le.1 (close z); have := abs_le.1 (close' z); have := one z m; have := lo z; have := hi z
      simp only [abs_le]; and_intros <;> nlinarith
    · have e := image_eq_zero_of_notMem_tsupport (mt (self_subset_cthickening _ ·) m)
      simpa [e, ((lo z).trans e.le).antisymm (t.nonneg z), p, image_eq_zero_of_notMem_tsupport (f := f)
        (mt (cthickening_subset_of_subset _ (Zeros.tsupport_subset_of_le t.nonneg lo) <| w'.4 ·) m)] using And.intro (q.nonneg z) (w.3 z)
  have l₁ : |comass g - comass C| ≤ η * comass Q := by
    rw [comass, comass, comass, ← integral_sub (int co k) t.integrable_exp, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (q.integrable_exp.const_mul η) (.of_forall fun z => by
      simpa [← mul_sub, mul_left_comm η, abs_of_pos, Z.exp_pos] using (bound z).1)
  filter_upwards [ev co k, ev w.1 w.2, ev w'.1 w'.2, tG.eventually (ge_mem_nhds (lt_add_one _)), Metric.tendsto_nhds.1 tf η p] with u i j i' l₂ l₃
  have l₄ := norm_integral_le_of_norm_le (f := Z.shift u g - Z.shift u f) (j.const_mul (4 * η)) (.of_forall fun z => (bound _).2)
  rw [integral_sub' i i', integral_const_mul, ← div_le_div_iff_of_pos_right (abs_pos.2 (Z.exp_pos u).ne'), Real.norm_eq_abs, ← abs_div, sub_div,
    abs_of_pos (Z.exp_pos u), mul_div_assoc] at l₄
  grw [l₂] at l₄
  grw [dist_triangle4 _ ((∫ z, Z.shift u f z ∂c.κTotal) / Z.exp u) (comass C), l₃.le, dist_comm (comass C), Real.dist_eq, Real.dist_eq, l₁, l₄]; linarith

variable [Arith c]

theorem integrable_rest : IntegrableOn (fun z => (Z.exp z)⁻¹) (Z.pos ⁻¹' (Ioi 1 \ range fun p : Nat.Primes => Real.log p)) c.κTotal := by
  have m : MeasurableSet (Ioi 1 \ range fun p : Nat.Primes => Real.log p) := measurableSet_Ioi.diff (countable_range _).measurableSet
  refine Integrable.comp_measurable (g := fun x => (Real.exp x)⁻¹) ?_ Z.measurable_pos
  rw [← Measure.restrict_map Z.measurable_pos m, ← Measure.restrict_restrict_of_subset (sdiff_subset.trans (Ioi_subset_Ioi zero_le_one)),
    (Arith.solved (c := c)).choose_spec.full, ← IntegrableOn, ← integrable_indicator_iff m, Zeros.integrable_primeMeasure]
  refine ⟨((integrableOn_exp_neg_Ioi 0).const_mul (1 - Real.exp (-2 * 1))⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop (disch := exact m)))
    (.of_forall fun x => ?_), (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_⟩
  · have p : 0 < 1 - Real.exp (-2 * 1) := by simp
    unfold indicator; split_ifs with h; swap; rw [smul_zero, norm_zero]; positivity
    have l : 1 - Real.exp (-2 * 1) ≤ 1 - Real.exp (-2 * x) := by gcongr 2; linarith [h.1.out]
    have := p.trans_le l
    rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), Real.exp_neg x]; gcongr
  · have e : vonMangoldt.residueClass (0 : ZMod 1) n = vonMangoldt n := by simp [vonMangoldt.residueClass, eq_iff_true_of_subsingleton]
    rw [e]; unfold indicator; split_ifs with h p
    · exact (h.2 ⟨⟨n, p⟩, rfl⟩).elim
    · obtain rfl | p := n.eq_zero_or_pos <;> simp [Real.exp_log, div_eq_mul_inv, *]
    · simp
    · rw [norm_zero, mul_zero]; positivity

theorem tendsto_primes (co : Continuous g) (k : HasCompactSupport g) :
    Tendsto (fun u => ∑' p : Nat.Primes, (p : ℝ)⁻¹ * ∫ z in level Z (Real.log p), Z.shift u g z ∂c.κTotal) (comap Z.pos atTop) (𝓝 (∫ z, g z)) := by
  have co' : Continuous fun z => (Z.exp z)⁻¹ * g z := (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne').mul co
  obtain ⟨b, le⟩ := co.bounded_above_of_compact_support k
  have rest := tendsto_integral_filter_of_dominated_convergence (l := comap Z.pos atTop) (F := fun u z => (Z.exp z)⁻¹ * Z.shift u g z) (f := 0) _
    (.of_forall fun u => Measurable.aestronglyMeasurable (by unfold Flow.shift; fun_prop)) (.of_forall fun u => .of_forall fun z => norm_mul_le_of_le le_rfl (le _))
    ((integrable_rest c).norm.mul_const b) (.of_forall fun z => tendsto_const_nhds.congr' ((eventually_high k (Z.pos z)).mono fun u h => by
      simp [image_eq_zero_of_notMem_tsupport (mt (h z) (lt_irrefl _))]))
  have := (tendsto_total c co' k.mul_left).sub rest
  simp only [comass, mul_inv_cancel_left₀ (Z.exp_pos _).ne', integral_zero', sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_integrable c.crosses_total.radon co' k.mul_left, eventually_high k 1] with u i h
  have e z : Z.shift u (fun z => (Z.exp z)⁻¹ * g z) z / Z.exp u = (Z.exp z)⁻¹ * Z.shift u g z := by have := Z.exp_pos u; simp [Flow.shift]; field_simp
  replace i := i.div_const (Z.exp u)
  simp only [← integral_div, e] at i ⊢
  have m (p : Nat.Primes) := measurableSet_level (Z := Z) (Real.log p)
  rw [← integral_add_compl (.iUnion m) i, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Z.pos ⁻¹' (Ioi 1 \ range fun p : Nat.Primes => Real.log p))
    (MeasurableSet.iUnion m).compl (fun z m => by simpa [eq_comm] using m.2) fun z m => by
      rw [image_eq_zero_of_notMem_tsupport (mt (h z) fun l => m.2 ⟨l, by simpa [eq_comm] using m.1⟩), mul_zero], add_sub_cancel_right,
    integral_iUnion m (fun p q ne => .preimage _ (disjoint_singleton.2 fun e => ne (prime_eq (n := 1) one_ne_zero (by simpa)))) i.integrableOn]
  exact tsum_congr fun p => (setIntegral_congr_fun (m p) fun z (e : _ = _) => by rw [Flow.exp, e, exp_log]).trans (integral_const_mul ..)

variable {c} in
theorem equidistributed {q : Motives.Onto Z Z'} {θ : Nat.Primes → L.Place → Z'} (pos : ∀ p v, Z'.pos (θ p v) = Real.log p)
    (h : ∀ᶠ p in cofinite, IsFrob c q p (θ p)) {f : Z' → ℝ} (co : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun t => ∑' p : Nat.Primes, Real.log p / p * ∫ v, f (Z'.real (-t) * θ p v) ∂volume.withDensity fun v => .ofReal (c.ord p v)) atTop (𝓝 (∫ z, f z)) := by
  choose u e using fun t => q.surjective (Z'.real t)
  have me := q.measurePreserving.measurable
  obtain ⟨a, le⟩ := ((eventually_cofinite.1 h).image fun p : Nat.Primes => Real.log p).bddAbove
  rw [← q.measurePreserving.map_eq, integral_map me.aemeasurable co.aestronglyMeasurable]
  refine ((tendsto_primes c (g := f ∘ q) (co.comp q.hom.continuous) (.intro (q.isProperMap.isCompact_preimage k) fun _ => image_eq_zero_of_notMem_tsupport (f := f))).comp
    (f := u) (tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp [← q.pos_hom, e]))).congr' ?_
  filter_upwards [(tendsto_comap_iff (f := Z'.real) |>.2 (tendsto_id.congr (by simp))).eventually (eventually_high k a)] with t high
  have eq z : f (Z'.real (-t) * z) = Z'.shift (Z'.real t) f z := by rw [Z'.real_comm, Z'.real_neg]; rfl
  have eq' z : Z.shift (u t) (f ∘ q) z = Z'.shift (Z'.real t) f (q z) := by simp [Flow.shift, e]
  have co : Continuous (Z'.shift (Z'.real t) f) := co.comp (by fun_prop)
  refine tsum_congr fun p => ?_
  simp only [eq, eq']
  by_cases good : IsFrob c q p (θ p)
  · rw [← integral_map me.aemeasurable co.aestronglyMeasurable, ← good.law, integral_smul_measure, integral_map good.1.aemeasurable co.aestronglyMeasurable,
      ENNReal.toReal_ofReal (log_pos p).le, smul_eq_mul]; ring
  have zero z (e : Z'.pos z = Real.log p) := image_eq_zero_of_notMem_tsupport (mt (high z) (le ⟨p, good, e.symm⟩).not_gt)
  rw [setIntegral_eq_zero_of_forall_eq_zero (t := level Z _) fun z m => zero _ ((q.pos_hom z).trans m)]; simp [zero _ (pos p _)]

end GaussianFoundations.Crossings
