import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Laws

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Places Filter Topology RampLaws
open Motives.Averages (gain)
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] {C : Set L.SubspaceFlag} {y y' ϱ : L.SubspaceFlag}

theorem exists_samples {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : α → L.SubspaceFlag} (h : BddFlags m) (μ : Measure β) [IsFiniteMeasure μ]
    {θ : β → α} (k : Measurable θ) : ∃ g : ℕ → SimpleFunc α α, Tendsto (fun n => ∫ x, d2 (m (g n (θ x))) (m (θ x)) ∂μ) atTop (𝓝 0) := by
  cases isEmpty_or_nonempty α
  · have := θ.isEmpty; exact ⟨fun _ => .ofIsEmpty, by simp [integral_of_isEmpty]⟩
  borelize (Sq (L.Sub Unit))
  have := (StronglyMeasurable.isSeparable_range h.1).separableSpace
  let f x := Sq.mk (m x)
  have o := mem_range_self (f := f) Classical.ofNonempty
  obtain ⟨B, b⟩ := h.2
  refine ⟨fun n => (SimpleFunc.approxOn f (StronglyMeasurable.measurable h.1) _ _ o n).map f.invFun, ?_⟩
  rw [← integral_zero (μ := μ) β ℝ]
  refine tendsto_integral_of_dominated_convergence (fun _ => B + B) (fun n => ((h.1.comp ((SimpleFunc.measurable _).comp k)).d2 (h.1.comp k)).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun x => (abs_of_nonneg (d2_nonneg ..)).trans_le ((d2_le_norm_add ..).trans (add_le_add (b _) (b _))))
    (.of_forall fun x => converges_iff.2 ?_)
  exact (SimpleFunc.tendsto_approxOn (StronglyMeasurable.measurable h.1) o (subset_closure (mem_range_self (θ x)))).congr fun n =>
    (Function.invFun_eq (SimpleFunc.approxOn_mem _ o n _)).symm

theorem _root_.GaussianFoundations.SlidingFunctions.IsFlatCone.exists_sum (c : IsFlatCone C) {ι : Type*} {y : ι → L.SubspaceFlag} (h : ∀ i, y i ∈ C) {a : ι → ℝ} (p : ∀ i, 0 ≤ a i)
    (I : Finset ι) : ∃ x ∈ C, ∀ u ∈ C, pair x u = ∑ i ∈ I, a i * pair (y i) u := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨0, c.zero, by simp⟩
  | cons i I _ ih =>
    obtain ⟨x, k, e⟩ := ih
    exact ⟨_, c.add (c.smul (p i) (h i)) k, fun u j => by rw [c.pair_add j (c.smul (p i) (h i)) k, pair_smul_left _ _ (p i), e u j, Finset.sum_cons]⟩

variable [Sheaves L] [Places L]

theorem response_add_pair_le_response_add (v : L.Place) (a z) (h : y.In (Neutral ·)) (k : y'.In (Neutral ·)) : response v a y z + pair y' z ≤ response v a (y + y') z := by
  at_order N p
  obtain ⟨Q, f, m⟩ := factors_red (v := v) (N := N) (S := ∅) (isLat_class Neutral) (by simp) fun _ _ => redAt_inf
  rw [rampFlag, rampFlag, hat.eq_1 v N (y + y'), (isSpec_redMap v N).scales.map_add fun s t => redAt_inf (h s) (k t),
    ← f.add_assoc (on_base p (unit_pos a)) (m y h) (m y' k)]
  exact (add_le_add le_rfl ((isSpec_redMap v N).pair_le y' z)).trans (le_pair_add_left ..)

variable (D : PrimeDivisors L Nat.Primes) {w : Nat.Primes →₀ ℝ} {s : ℝ} {m : PrimePlace L → L.SubspaceFlag} (h : Loaded w s m)
include h

private theorem flat_finite (c : IsFlatCone C) (k : ∀ ω, m ω ∈ C) (g : SimpleFunc (PrimePlace L) (PrimePlace L)) :
    average D w s (fun ω => m (g ω)) ∈ C ∧ ∀ x ∈ C, pair (average D w s fun ω => m (g ω)) x = ∫ ω, pair (m (g ω)) x ∂loads D w := by
  classical
  let f (A : Finset (PrimePlace L)) ω := if g ω ∈ A then m (g ω) else 0
  have b (A) : BddFlags (f A) := .ite (g.measurableSet_preimage A) (h.marks.comp g.measurable) (.const 0)
  rw [show (fun ω => m (g ω)) = f g.range by simp only [f, g.mem_range_self, ite_true]]
  simp only [show ∀ ω, m (g ω) = f g.range ω by simp only [f, g.mem_range_self, ite_true, implies_true]]
  induction g.range using Finset.induction with
  | empty => simp [show average D w s (f ∅) = 0 from Flag.norm_eq_zero.1 (le_antisymm ((norm_le D (h.of_marks (b ∅))).trans (by simp [f])) (by simp)), c.zero]; simp [f]
  | insert a A n ih =>
    let κ := (g ⁻¹' {a}).indicator fun _ => (1 : ℝ)
    have i : BddReal κ := (BddReal.const 1).indicator (g.measurableSet_preimage _)
    have p : ∀ ω, 0 ≤ κ ω := indicator_nonneg (by simp)
    have q : 0 ≤ ∫ ω, κ ω ∂loads D w := integral_nonneg p
    have e (ω) : f (insert a A) ω = f A ω + κ ω • m a := by by_cases x : g ω = a <;> simp [f, κ, x, n]
    have j {x} (l : x ∈ C) : ∫ ω, pair (f (insert a A) ω) x ∂loads D w = pair (average D w s (f A)) x + (∫ ω, κ ω ∂loads D w) * pair (m a) x := by
      rw [ih.2 x l, ← integral_mul_const, ← integral_add ((b A).pair (.const x)).integrable (i.integrable.mul_const _)]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [e, c.pair_add l (show f A ω ∈ C from ite_mem.2 ⟨fun _ => k _, fun _ => c.zero⟩) (c.smul (p ω) (k a)), pair_smul_left _ _ (p ω)]
    suffices e : average D w s (f (insert a A)) = average D w s (f A) + (∫ ω, κ ω ∂loads D w) • m a from
      e ▸ ⟨c.add ih.1 (c.smul q (k a)), fun x l => by rw [j l, c.pair_add l ih.1 (c.smul q (k a)), pair_smul_left _ _ q]⟩
    have u := pow_le_pow_left₀ (d2_nonneg ..) (d2_le D (h.of_marks (b (insert a A))) (b A)) 2
    simp only [e, d2_add_self, Flag.norm_smul _ (p _), integral_mul_const] at u
    have l := mul_le_mul_of_nonneg_left ((j (k a)).ge.trans (le_pair D (h.of_marks (b _)) (c.neutral (k a)))) q
    refine d2_eq_zero.1 ((sq_nonpos_iff _).1 ((d2_add_sq_le ..).trans ?_))
    rw [pair_self] at l
    rw [Flag.norm_smul _ q, pair_smul_right _ _ q, pair_smul_right _ _ q]; linarith

theorem flat (c : IsFlatCone C) (k : ∀ ω, m ω ∈ C) (i : y ∈ C) (e : ∀ x ∈ C, pair y x = ∫ ω, pair (m ω) x ∂loads D w) : average D w s m = y := by
  obtain ⟨g, t⟩ := exists_samples h.marks (loads D w) measurable_id'
  have b (n) := h.marks.comp (g n).measurable
  have l : Converges _ _ _ := .of_le t (.of_forall fun n => d2_le D (h.of_marks (b n)) h.marks)
  have u {x} (j : x ∈ C) : pair (average D w s m) x ≤ pair y x :=
    le_of_tendsto_of_tendsto' (l.pair (.const x)) (by simpa using (t.mul_const ‖x‖).const_add (pair y x)) fun n => by
      rw [(flat_finite D h c k _).2 x j, e x j, ← integral_mul_const, ← sub_le_iff_le_add',
        ← integral_sub ((b n).pair (.const x)).integrable (h.marks.pair (.const x)).integrable]
      exact integral_mono (((b n).pair (.const x)).sub (h.marks.pair (.const x))).integrable (((b n).d2 h.marks).integrable.mul_const _)
        fun _ => le_of_abs_le (abs_pair_sub_le ..)
  have := le_of_tendsto_of_tendsto' ((Converges.const _).pair l) ((Converges.const y).pair l) fun n => u (flat_finite D h c k (g n)).1
  exact eq_of_le_pair (by simp only [← pair_self]; linarith [e y i, le_pair D h (c.neutral i), Flag.pair_comm y (average D w s m)])

theorem gain_le_bessel {ι : Type} [Fintype ι] {κ : PrimePlace L → ℝ} {y : ι → L.SubspaceFlag} {U : ι → Set (PrimePlace L)} {δ : ℝ} {z : L.SubspaceFlag} (k : BddReal κ)
    (p : ∀ ω, 0 ≤ κ ω) (n : ∀ ω, (m ω).In (Neutral ·)) (o : IsOrthogonalStaircase ϱ y) (u : ∀ i, MeasurableSet (U i)) (cover : ∀ ω, κ ω ≠ 0 → ∃ i, ω ∈ U i)
    (near : ∀ i, ∀ ω ∈ U i, d2 (ϱ + m ω) (ϱ + y i) ≤ δ) (f : z.height ≠ ∞) : gain D w s (fun ω => κ ω • m ω) z ≤
      (√(∑ i, (∫ ω in U i, κ ω ∂loads D w) ^ 2) + δ * ∫ ω, κ ω ∂loads D w) * ‖z‖ + z.height.toReal / s := by
  cases isEmpty_or_nonempty ι
  · simp [gain, show ∀ ω, κ ω = 0 by simpa using cover, div_nonneg, h.pos.le]
  let : MeasurableSpace ι := ⊤
  obtain ⟨j, J, mem⟩ : ∃ j : PrimePlace L → ι, Measurable j ∧ ∀ ω, κ ω ≠ 0 → ω ∈ U (j ω) :=
    ⟨fun ω => Classical.epsilon (ω ∈ U ·), (measurable_of_finite (Classical.epsilon (α := ι))).comp (measurable_pi_iff.2 fun i => (u i).mem), fun ω n => Classical.epsilon_spec (cover ω n)⟩
  obtain ⟨C, c, r, Y⟩ := o.flat
  let a i := ∫ ω in j ⁻¹' {i}, κ ω ∂loads D w
  have a₀ (i) : 0 ≤ a i := integral_nonneg p
  have q : 0 ≤ ∫ ω, κ ω ∂loads D w := integral_nonneg p
  obtain ⟨x, X, e⟩ := c.exists_sum Y a₀ .univ
  have size : ‖x‖ ≤ √(∑ i, (∫ ω in U i, κ ω ∂loads D w) ^ 2) := Real.le_sqrt_of_sq_le <| by
    rw [← pair_self, e x X]
    refine Finset.sum_le_sum fun i _ => le_trans ?_ (pow_le_pow_left₀ (a₀ i) ?_ 2)
    · rw [Flag.pair_comm, e _ (Y i), Fintype.sum_eq_single i fun _ n => by simp [o.pair_eq n], pair_self, ← mul_assoc, ← sq]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by simp) (o.norm_le i))
    · simp only [a]
      rw [← integral_indicator (u i), ← integral_indicator (J trivial)]
      exact integral_mono (k.indicator (J trivial)).integrable (k.indicator (u i)).integrable fun ω => by
        have := mem ω; have := p ω; simp only [indicator]; grind
  have b := (BddFlags.of_finite y).comp J
  have H := h.of_marks (((BddFlags.const ϱ).add b).smul k)
  have g := gain_le D H f
  rw [flat D H c (fun ω => c.smul (p ω) (c.add r (Y _))) (c.add (c.smul q r) X) fun u l => ?_] at g
  · have I := integrable_gain D (h.of_marks (h.marks.smul k)) z
    have l := integral_mono (I.sub (integrable_gain D H z)) (k.integrable.mul_const (δ * ‖z‖ - pair ϱ z)) fun ω => by
      by_cases o : κ ω = 0
      · simp [o]
      have a := response_add_pair_le_response_add ω.2 (markOrder D w s ω) z ((n ω).smul (isLat_class _) (κ ω)) (c.neutral (c.smul (p ω) r))
      have b := le_of_abs_le (abs_rampPairing_sub_left ω.2 (markOrder D w s ω) (κ ω • (ϱ + m ω)) (κ ω • (ϱ + y (j ω))) z)
      have := p ω; have := z.norm_nonneg
      rw [← Flag.smul_add _ _ (p ω), add_comm (m ω), pair_smul_left _ _ (p ω)] at a
      grw [rampDist_le_l2Dist, d2_smul _ _ (p ω), near _ _ (mem ω o)] at b
      dsimp only [Pi.sub_apply]; linarith
    rw [integral_sub' I (integrable_gain D H z), integral_mul_const] at l
    have d := le_of_abs_le (abs_pair_sub_le ((∫ ω, κ ω ∂loads D w) • ϱ + x) ((∫ ω, κ ω ∂loads D w) • ϱ) z)
    rw [d2_add_self, pair_smul_left _ _ q] at d
    unfold gain at g ⊢; linarith [mul_le_mul_of_nonneg_right size z.norm_nonneg]
  · simp only [pair_smul_left _ _ (p _), c.pair_add l r (Y _), mul_add]
    rw [c.pair_add l (c.smul q r) X, pair_smul_left _ _ q, integral_add (k.integrable.mul_const _) (k.mul (b.pair (.const u))).integrable, integral_mul_const,
      e u l, add_right_inj, ← setIntegral_univ, ← show ⋃ i, j ⁻¹' {i} = univ by ext; simp,
      integral_iUnion_fintype (fun _ => J trivial) (pairwise_disjoint_fiber j) fun _ => (k.mul (b.pair (.const u))).integrable]
    exact Finset.sum_congr rfl fun i _ => (integral_mul_const ..).symm.trans (setIntegral_congr_fun (J trivial) fun ω (e : j ω = i) => by simp [e])

end GaussianFoundations.SlidingFunctions.Averages
