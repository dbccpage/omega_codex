import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.CodesAndCurves.Symmetry.Weights

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Means
open Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver window)
variable {Z : Flow} {B B' C ξ ε : ℝ} {f g φ : Z → ℝ}

theorem tendsto_of_abs {X : Type*} {l : Filter X} {u : X → ℝ} {a : ℝ} (K : ℝ) (h : ∀ ε > 0, ∀ᶠ x in l, |u x - a| ≤ K * ε) : Tendsto u l (𝓝 a) :=
  Metric.tendsto_nhds.2 fun ε e => by
    obtain ⟨δ, d, k⟩ := exists_pos_mul_lt e K
    exact (h δ d).mono fun x hx => hx.trans_lt k

theorem isCompact_within (Z : Flow) (B : ℝ) : IsCompact {ζ | |Z.pos ζ| ≤ B} := by simpa [abs_le] using Z.isCompact_setOf_pos_mem_Icc (-B) B

theorem locallyBounded (c : Continuous g) : IsLocallyBounded g := fun B =>
  (isCompact_within Z B).exists_bound_of_continuousOn c.continuousOn

theorem locallyBounded_op (op : ℝ → ℝ → ℝ) (h : IsLocallyBounded f) (k : IsLocallyBounded g)
    (c : Continuous fun x : ℝ × ℝ => op x.1 x.2 := by fun_prop) : IsLocallyBounded fun ζ => op (f ζ) (g ζ) := fun B => by
  obtain ⟨a, h⟩ := h B
  obtain ⟨b, k⟩ := k B
  obtain ⟨C, H⟩ := ((isCompact_closedBall (0 : ℝ) a).prod (isCompact_closedBall (0 : ℝ) b)).exists_bound_of_continuousOn c.continuousOn
  exact ⟨C, fun ζ m => H (f ζ, g ζ) ⟨by simpa using h ζ m, by simpa using k ζ m⟩⟩

structure Within (B : ℝ) (g : Z → ℝ) : Prop where
  measurable : Measurable g
  bounded : IsLocallyBounded g
  zero {ζ} : B < |Z.pos ζ| → g ζ = 0

namespace Within
variable (h : Within B g)
include h

theorem exists_le : ∃ C, ∀ ζ, |g ζ| ≤ C := by
  obtain ⟨C, k⟩ := h.bounded B
  refine ⟨max C 0, fun ζ => ?_⟩
  obtain m | m := le_or_gt |Z.pos ζ| B
  exacts [le_max_of_le_left (k ζ m), by simp [h.zero m]]

theorem mono (l : B ≤ B') : Within B' g := ⟨h.1, h.2, fun m => h.zero (l.trans_lt m)⟩
theorem neg : Within B fun ζ => -g ζ := ⟨h.1.neg, by simpa [IsLocallyBounded] using h.2, fun m => by simp [h.zero m]⟩
theorem abs : Within B fun ζ => |g ζ| := ⟨h.1.abs, by simpa [IsLocallyBounded] using h.2, fun m => by simp [h.zero m]⟩
theorem sub (k : Within B f) : Within B fun ζ => g ζ - f ζ := ⟨h.1.sub k.1, locallyBounded_op (· - ·) h.2 k.2, fun m => by simp [h.zero m, k.zero m]⟩
theorem mul (m : Measurable φ) (b : IsLocallyBounded φ) : Within B fun ζ => φ ζ * g ζ :=
  ⟨m.mul h.1, locallyBounded_op (· * ·) b h.2, fun m => by simp [h.zero m]⟩
theorem compact : HasCompactSupport g := .intro (isCompact_within Z B) fun _ m => h.zero (not_le.1 m)

theorem integrable : Integrable g := by
  obtain ⟨C, k⟩ := h.exists_le
  exact (Measure.integrableOn_of_bounded (isCompact_within Z B).measure_ne_top h.1.aestronglyMeasurable
    (.of_forall k)).integrable_of_forall_notMem_eq_zero fun _ m => h.zero (not_le.1 m)

theorem exists_continuous (e : 0 < ε) : ∃ f, Continuous f ∧ Within (B + 1) f ∧ ∫ ζ, |g ζ - f ζ| ≤ ε := by
  obtain ⟨f, -, l, c, i⟩ := h.integrable.exists_hasCompactSupport_integral_sub_le e
  have c' : Continuous fun ζ => min 1 (max 0 (B + 1 - |Z.pos ζ|)) * f ζ := by fun_prop
  refine ⟨_, c', ⟨c'.measurable, locallyBounded c', fun m => by simp [m.le]⟩,
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (h.integrable.sub i).norm (.of_forall fun ζ => ?_)).trans l⟩
  obtain m | m := le_or_gt |Z.pos ζ| B
  · simp only; rw [min_eq_left (le_max_of_le_right (by linarith))]; simp
  · simp only [h.zero m, zero_sub, abs_neg, abs_mul, Pi.sub_apply, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg (by positivity)]; simp)

theorem exists_above (c : ∀ᵐ ζ, ContinuousAt g ζ) {a} (l : ∫ ζ, g ζ < a) : ∃ f B', Continuous f ∧ Within B' f ∧ g ≤ f ∧ ∫ ζ, f ζ < a := by
  obtain ⟨C, b⟩ := h.exists_le
  have C₀ := (abs_nonneg _).trans (b 1)
  have b' (n : ℕ) (x y) : g y - (n + 1) * dist x y ≤ C := (sub_le_self _ (by positivity)).trans (le_of_abs_le (b y))
  let G (n : ℕ) (x) := ⨆ y, g y - (n + 1) * dist x y
  have le (n : ℕ) (x y) : g y - (n + 1) * dist x y ≤ G n x := le_ciSup ⟨C, forall_mem_range.2 (b' n x)⟩ y
  have ge (n x) : g x ≤ G n x := by simpa using le n x x
  have cont (n) : Continuous (G n) := (LipschitzWith.of_le_add_mul' (n + 1) fun x x' => ciSup_le fun y => by
    nlinarith [le n x' y, dist_triangle_left x' y x, n.cast_nonneg (α := ℝ)]).continuous
  have w (n) : Within (B + C) (G n) := ⟨(cont n).measurable, locallyBounded (cont n), fun {x} m => by
    refine le_antisymm (ciSup_le fun y => ?_) (h.zero (ζ := x) (by linarith) ▸ ge n x)
    obtain k | k := le_or_gt |Z.pos y| B
    · nlinarith [le_of_abs_le (b y), Z.abs_pos_sub_le x y, abs_sub_abs_le_abs_sub (Z.pos x) (Z.pos y), n.cast_nonneg (α := ℝ)]
    · rw [h.zero k, sub_nonpos]; positivity⟩
  have t : Tendsto (fun n => ∫ ζ, G n ζ) atTop (𝓝 (∫ ζ, g ζ)) := by
    have K := isCompact_within Z (B + C)
    refine tendsto_integral_of_dominated_convergence _ (fun n => (cont n).aestronglyMeasurable)
      ((integrableOn_const (C := C) K.measure_ne_top).integrable_indicator K.measurableSet) (fun n => .of_forall fun x => ?_) (c.mono fun x c => ?_)
    · obtain k | k := le_or_gt |Z.pos x| (B + C)
      · simpa [k] using abs_le.2 ⟨(abs_le.1 (b x)).1.trans (ge n x), ciSup_le (b' n x)⟩
      · simp [(w n).zero k, k.not_ge]
    refine tendsto_of_abs 1 fun ε e => ?_
    obtain ⟨δ, d, k⟩ := Metric.continuousAt_iff.1 c ε e
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const d).eventually_ge_atTop (2 * C)] with n hn
    rw [abs_of_nonneg (sub_nonneg.2 (ge n x)), sub_le_iff_le_add]
    refine ciSup_le fun y => ?_
    obtain m | m := lt_or_ge (dist y x) δ
    · nlinarith [lt_of_abs_lt (k m), n.cast_nonneg (α := ℝ), dist_nonneg (x := x) (y := y)]
    · nlinarith [abs_le.1 (b x), abs_le.1 (b y), n.cast_nonneg (α := ℝ), dist_comm x y]
  obtain ⟨n, k⟩ := (t.eventually_lt_const l).exists
  exact ⟨_, _, cont n, w n, ge n, k⟩

end Within

theorem exists_within (c : Continuous g) (k : HasCompactSupport g) : ∃ B, Within B g := by
  obtain ⟨B, h⟩ := k.isCompact.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  exact ⟨B, c.measurable, locallyBounded c, fun m => image_eq_zero_of_notMem_tsupport fun s => m.not_ge (h _ s)⟩

def positionIntervalIndicator (a b : ℝ) : Z → ℝ := (Z.pos ⁻¹' Ico a b).indicator 1

theorem within_abs_add_slab (a b : ℝ) : Within (|a| + |b|) (positionIntervalIndicator a b : Z → ℝ) :=
  ⟨measurable_const.indicator (Z.measurable_pos measurableSet_Ico), fun _ => ⟨1, fun ζ _ => (norm_indicator_le_norm_self ..).trans (by simp)⟩,
    fun m => indicator_of_notMem (by simp only [mem_preimage, mem_Ico]; grind) _⟩

theorem ae_pos_ne (Z : Flow) (a : ℝ) : ∀ᵐ ζ, Z.pos ζ ≠ a := 
  (measure_eq_zero_iff_ae_notMem (s := Z.pos ⁻¹' {a})).1 (by simp [Z.volume_preimage_pos])

theorem ae_continuousAt_slab (a b : ℝ) : ∀ᵐ ζ : Z, ContinuousAt (positionIntervalIndicator a b) ζ := by
  filter_upwards [ae_pos_ne Z a, ae_pos_ne Z b] with ζ h k
  refine ContinuousAt.comp (g := (Ico a b).indicator (1 : ℝ → ℝ)) (continuousOn_const.continuousAt_indicator ?_) Z.continuous_pos.continuousAt
  by_cases l : a < b <;> simp [*]

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

@[fun_prop] theorem measurable_log : Measurable fun ω : PrimePlace L => Real.log ω.1 :=
  (measurable_from_top (f := fun p : Nat.Primes => Real.log p)).comp measurable_fst

theorem window_eq (ℓ P : ℝ) : window D ℓ P = (weights D).restrict {ω | Real.log ω.1 ∈ Ico P (P + ℓ)} := by
  ext S s
  rw [Measure.restrict_apply s]
  exact Integers.Symmetry.window_eq ..

variable (D) in
def near (B ξ : ℝ) : Measure (PrimePlace L) := (weights D).restrict {ω | |Real.log ω.1 - ξ| ≤ B}

instance : IsFiniteMeasure (near D B ξ) := isFiniteMeasure_of_le (window D (2 * B + 1) (ξ - B)) <| by
  rw [window_eq]
  exact Measure.restrict_mono (fun ω h => by simp only [mem_ofPred_eq, mem_Ico] at *; grind) le_rfl

theorem ae_near {Q : PrimePlace L → Prop} : (∀ᵐ ω ∂near D B ξ, Q ω) ↔ ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ| ≤ B → Q ω :=
  ae_restrict_iff' (measurableSet_le (measurable_log.sub_const _).abs measurable_const)

variable (T : Tower D Z)

theorem pos_div (ω) (z : Z) : Z.pos (T.θ ω * z⁻¹) = Real.log ω.1 - Z.pos z := by simp [Z.pos_mul, T.pos_θ, sub_eq_add_neg]

theorem Within.integral_eq (h : Within B g) (ψ : PrimePlace L → ℝ) (z) :
    ∫ ω, ψ ω * g (T.θ ω * z⁻¹) ∂weights D = ∫ ω, ψ ω * g (T.θ ω * z⁻¹) ∂near D B (Z.pos z) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω m => by rw [h.zero (pos_div T ω z ▸ not_le.1 m), mul_zero]).symm

theorem Within.integrable_mul (h : Within B g) {ψ : Z → ℝ} {z} (m : Measurable ψ) (b : ∀ᵐ ω ∂near D B (Z.pos z), |ψ (T.θ ω)| ≤ C) :
    Integrable (fun ω => ψ (T.θ ω) * g (T.θ ω * z⁻¹)) (weights D) := by
  obtain ⟨K, k⟩ := h.exists_le
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero ((Integrable.of_bound (μ := near D B (Z.pos z))
    (h.1.comp (T.measurable_θ.mul_const z⁻¹)).aestronglyMeasurable K (.of_forall fun _ => k _)).bdd_mul (m.comp T.measurable_θ).aestronglyMeasurable b)
    fun ω m => by rw [h.zero (pos_div T ω z ▸ not_le.1 m), mul_zero]

theorem Within.integrable_comp (h : Within B g) (z) : Integrable (fun ω => g (T.θ ω * z⁻¹)) (weights D) := by
  simpa using h.integrable_mul T (ψ := 1) (z := z) (C := 1) measurable_const (by simp)

theorem Within.abs_integral_le (h : Within B g) {ψ : Z → ℝ} {z} (b : ∀ᵐ ω ∂near D B (Z.pos z), |ψ (T.θ ω)| ≤ C) :
    |∫ ω, ψ (T.θ ω) * g (T.θ ω * z⁻¹) ∂weights D| ≤ C * ∫ ω, |g (T.θ ω * z⁻¹)| ∂weights D := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((h.abs.integrable_comp T z).const_mul C) ((ae_near.1 b).mono fun ω k => ?_)
  obtain m | m := le_or_gt |Z.pos (T.θ ω * z⁻¹)| B
  exacts [by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (k (pos_div T ω z ▸ m)) (abs_nonneg _), by simp [h.zero m]]

theorem Within.tendsto_of_continuous (h : Within B g) (c : Continuous g) :
    Tendsto (fun ξ => ∫ ω, g (T.θ ω * (Z.real ξ)⁻¹) ∂weights D) atTop (𝓝 (∫ ζ, g ζ)) := by
  refine (T.equidistributed g c h.compact).congr fun ξ => ?_
  rw [weights, integral_sum_measure (h.integrable_comp T _)]
  refine tsum_congr fun p => ?_
  rw [integral_smul_measure, (measurableEmbedding_prodMk_left p).integral_map, ENNReal.toReal_ofReal (Integers.weight_pos p).le]
  simp only [← Z.real_neg, Z.real_comm, smul_eq_mul]

theorem Within.tendsto (h : Within B g) (c : ∀ᵐ ζ, ContinuousAt g ζ) :
    Tendsto (fun ξ => ∫ ω, g (T.θ ω * (Z.real ξ)⁻¹) ∂weights D) atTop (𝓝 (∫ ζ, g ζ)) := by
  have up {g : Z → ℝ} (h : Within B g) (c : ∀ᵐ ζ, ContinuousAt g ζ) (a) (l : ∫ ζ, g ζ < a) :
      ∀ᶠ ξ in atTop, ∫ ω, g (T.θ ω * (Z.real ξ)⁻¹) ∂weights D < a := by
    obtain ⟨f, B', c, w, le, l⟩ := h.exists_above c l
    exact ((w.tendsto_of_continuous T c).eventually_lt_const l).mono fun ξ =>
      (integral_mono (h.integrable_comp T _) (w.integrable_comp T _) fun _ => le _).trans_lt
  exact tendsto_order.2 ⟨fun a l => by simpa [integral_neg] using up h.neg (c.mono fun _ => .neg) (-a) (by simpa [integral_neg]), up h c⟩

theorem near_le (T : Tower D Z) (B : ℝ) : ∃ C, ∀ᶠ ξ in atTop, (near D B ξ).real univ ≤ C := by
  have w := within_abs_add_slab (Z := Z) (-B) (B + 1)
  refine ⟨_, ((w.tendsto T (ae_continuousAt_slab _ _)).eventually_le_const (lt_add_one _)).mono fun ξ => le_trans ?_⟩
  refine le_trans ?_ (setIntegral_le_integral (s := {ω | |Real.log ω.1 - ξ| ≤ B}) (w.integrable_comp T _)
    (.of_forall fun _ => indicator_nonneg (by simp) _))
  refine le_of_eq_of_le (by simp) (integral_congr_ae (μ := near D B ξ) (f := fun _ => 1) (ae_near.2 (.of_forall fun ω m => ?_))).le
  refine (indicator_of_mem ?_ (1 : Z → ℝ)).symm
  rw [mem_preimage, pos_div, Z.pos_real]; grind

theorem Within.tendsto_mul {X : Type*} {l : Filter X} {z : X → Z} {ψ : X → Z → ℝ} (h : Within B g) (m : ∀ x, Measurable (ψ x))
    (b : ∀ᶠ x in l, ∀ᵐ ω ∂near D (B + 1) (Z.pos (z x)), |ψ x (T.θ ω)| ≤ C) (mφ : Measurable φ) (bφ : IsLocallyBounded φ)
    (mean : ∀ f, Continuous f → Within (B + 1) f → Tendsto (fun x => ∫ ω, ψ x (T.θ ω) * f (T.θ ω * (z x)⁻¹) ∂weights D) l (𝓝 (∫ ζ, φ ζ * f ζ)))
    (even : ∀ f, Continuous f → Within (B + 1) (fun ζ => |g ζ - f ζ|) →
      Tendsto (fun x => ∫ ω, |g (T.θ ω * (z x)⁻¹) - f (T.θ ω * (z x)⁻¹)| ∂weights D) l (𝓝 (∫ ζ, |g ζ - f ζ|))) :
    Tendsto (fun x => ∫ ω, ψ x (T.θ ω) * g (T.θ ω * (z x)⁻¹) ∂weights D) l (𝓝 (∫ ζ, φ ζ * g ζ)) := by
  obtain ⟨K, k⟩ := bφ (B + 1)
  refine tendsto_of_abs (2 * |C| + 1 + |K|) fun ε e => ?_
  obtain ⟨f, c, w, le⟩ := h.exists_continuous e
  replace h := h.mono (lt_add_one B).le
  have d := h.sub w
  have h₁ : ‖∫ ζ, φ ζ * (g ζ - f ζ)‖ ≤ ∫ ζ, |K| * |g ζ - f ζ| := norm_integral_le_of_norm_le (d.abs.integrable.const_mul _) (.of_forall fun ζ => by
    obtain m | m := le_or_gt |Z.pos ζ| (B + 1)
    exacts [by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((k ζ m).trans (le_abs_self K)) (abs_nonneg _), by simp [d.zero m]])
  filter_upwards [b, Metric.tendsto_nhds.1 (mean f c w) ε e, (even f c d.abs).eventually_le_const (u := 2 * ε) (by linarith)] with x b h₂ h₃
  have h₄ := d.abs_integral_le T (b.mono fun _ h => h.trans (le_abs_self C))
  simp only [mul_sub] at h₁ h₄
  rw [integral_sub (h.mul mφ bφ).integrable (w.mul mφ bφ).integrable, integral_const_mul, Real.norm_eq_abs] at h₁
  rw [integral_sub (h.integrable_mul T (m x) b) (w.integrable_mul T (m x) b)] at h₄
  grw [le] at h₁; grw [h₃] at h₄
  rw [abs_le] at h₁ h₄ ⊢
  constructor <;> linarith [abs_lt.1 h₂]

end GaussianFoundations.SlidingFunctions.Means
