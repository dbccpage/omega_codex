import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.SquareIntegrable
import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.AlmostEverywhere

noncomputable section
namespace RamanujanBound.Change.Spectral
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Bounded Automorphic.Tate Filter Topology
open _root_.MeasureTheory.Measure (haar)
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction Pointwise
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {f f' φ : GA n E → ℂ} {κ : GA n E → ℝ} {g : GA n E} {w y : L2 n E} {V : Set (GA n E)}

structure Nice (f : GA n E → ℂ) : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f

theorem nice (k : IsKernel κ) : Nice fun g => κ g := ⟨Complex.continuous_ofReal.comp k.1, k.2.comp_left Complex.ofReal_zero⟩

theorem kernel_right (k : IsKernel κ) (x) : IsKernel fun g => κ (g * x) := ⟨k.1.comp (continuous_mul_const x), k.2.comp_homeomorph (.mulRight x)⟩

theorem kernel_mul (k : IsKernel κ) {χ : GA n E → ℝ} (c : Continuous χ) : IsKernel fun g => χ g * κ g := ⟨c.mul k.1, k.2.mul_left⟩

theorem exists_pairing_bound (c : IsCompact V) : ∃ B : ℝ≥0, ∀ (f : GA n E → ℂ) (ε : ℝ≥0), (∀ g ∉ V, f g = 0) → (∀ g ∈ V, ‖f g‖₊ ≤ ε) →
    ∀ w, ‖∫ g, conj (f g) * fn w g ∂haar‖₊ ≤ ε * B * ‖w‖₊ := by
  refine (exists_local_bound c).imp fun B b f ε z l w => ENNReal.coe_le_coe.1 ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun g o => by simp [z g o]]
  simp only [ENNReal.coe_mul, ← enorm_eq_nnnorm]
  grw [enorm_integral_le_lintegral_enorm, mul_assoc, ← b, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact setLIntegral_mono' c.measurableSet fun g m => by grw [enorm_mul, RCLike.enorm_conj, ← l g m]; rfl

def theta (f : GA n E → ℂ) : L2 n E := Classical.epsilon fun y => ∀ w, ⟪y, w⟫_ℂ = ∫ g, conj (f g) * fn w g ∂haar

namespace Nice
variable (k : Nice f)
include k

theorem left (x) : Nice fun g => f (x * g) := ⟨k.1.comp (continuous_const_mul x), k.2.comp_homeomorph (.mulLeft x)⟩

protected theorem right (x) : Nice fun g => f (g * x) := ⟨k.1.comp (continuous_mul_const x), k.2.comp_homeomorph (.mulRight x)⟩

theorem add (k' : Nice f') : Nice fun g => f g + f' g := ⟨k.1.add k'.1, k.2.add k'.2⟩

theorem mul (c : Continuous φ) : Nice fun g => φ g * f g := ⟨c.mul k.1, k.2.mul_left⟩

theorem conjugate : Nice fun g => conj (f g) := ⟨Complex.continuous_conj.comp k.1, k.2.comp_left (map_zero conj)⟩

theorem integrable (w) : Integrable (fun g => conj (f g) * fn w g) haar := by
  simpa only [smul_eq_mul] using (locallyIntegrable_fn w).integrable_smul_left_of_hasCompactSupport k.conjugate.1 k.conjugate.2

theorem inner (r : Rep w φ) : ⟪theta f, w⟫_ℂ = ∫ g, conj (f g) * φ g ∂haar := by
  have e {w φ} (r : Rep w φ) : ∫ g, conj (f g) * fn w g ∂haar = ∫ g, conj (f g) * φ g ∂haar := integral_congr_ae (EventuallyEq.mul .rfl r)
  refine (Classical.epsilon_spec (p := fun y => ∀ w, ⟪y, w⟫_ℂ = ∫ g, conj (f g) * fn w g ∂haar) ?_ w).trans (e r)
  obtain ⟨B, b⟩ := exists_pairing_bound k.2
  obtain ⟨ε, l⟩ := k.2.exists_bound_of_continuous k.1
  let L : L2 n E →ₗ[ℂ] ℂ := ⟨⟨fun w => ∫ g, conj (f g) * fn w g ∂haar, fun w y => by
    simp only [e ((rep w).add (rep y)), mul_add, integral_add (k.integrable w) (k.integrable y)]⟩, fun c w => by
    simp only [e ((rep w).smul c), mul_left_comm _ c, integral_const_mul]; rfl⟩
  exact ⟨(InnerProductSpace.toDual ℂ _).symm (L.mkContinuous _ (b f ε.toNNReal (fun _ => image_eq_zero_of_notMem_tsupport)
    fun g _ => (l g).trans ε.le_coe_toNNReal)), fun w => InnerProductSpace.toDual_symm_apply⟩

theorem theta_add (k' : Nice f') : theta (fun g => f g + f' g) = theta f + theta f' := ext_inner_right ℂ fun w => by
  simp only [inner_add_left, (k.add k').inner (rep w), k.inner (rep w), k'.inner (rep w), map_add, add_mul, integral_add (k.integrable w) (k'.integrable w)]

theorem right_theta (x) : right x (theta f) = theta fun g => f (g * x) := ext_inner_right ℂ fun w => by
  rw [← star_star (right x), inner_star, unitary_right, k.inner ((rep w).right _), (k.right x).inner (rep w), ← integral_mul_right_eq_self _ x]
  simp only [mul_inv_cancel_right]

theorem continuous_theta : Continuous fun p : GA n E × GA n E => theta fun g => f (p.1 * g * p.2) := by
  refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨W, c, m⟩ := exists_compact_mem_nhds p
  have cpt := ((c.image continuous_fst).inv.mul k.2).mul (c.image continuous_snd).inv
  obtain ⟨B, b⟩ := exists_pairing_bound cpt
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt pos (B : ℝ)
  lift δ to ℝ≥0 using d.le
  have cont : Continuous fun q : (GA n E × GA n E) × GA n E => ‖f (q.1.1 * q.2 * q.1.2) - f (p.1 * q.2 * p.2)‖₊ :=
    ((k.1.comp' (by fun_prop)).fun_sub (k.1.comp' ((continuous_snd.const_mul _).mul_const _))).nnnorm
  have z (q) (m : q ∈ W) (g) (o : g ∉ (Prod.fst '' W)⁻¹ * tsupport f * (Prod.snd '' W)⁻¹) : f (q.1 * g * q.2) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => o ⟨_, Set.mul_mem_mul (Set.inv_mem_inv.2 ⟨q, m, rfl⟩) h, _, Set.inv_mem_inv.2 ⟨q, m, rfl⟩, by group⟩
  filter_upwards [m, cpt.eventually_forall_of_forall_eventually (x₀ := p) (P := fun q g => ‖f (q.1 * g * q.2) - f (p.1 * g * p.2)‖₊ < δ)
    fun g _ => cont.continuousAt.eventually_lt_const (by simpa using d)] with q o near
  rw [dist_eq_norm, ← innerSL_apply_norm ℂ]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_).trans_lt l
  have i (q : GA n E × GA n E) := (k.right q.2).left q.1
  rw [innerSL_apply_apply, inner_sub_left, (i q).inner (rep w), (i p).inner (rep w), ← integral_sub ((i q).integrable w) ((i p).integrable w), mul_comm (B : ℝ)]
  simp only [← sub_mul, ← map_sub]
  exact b _ δ (fun g h => by rw [z q o g h, z p (mem_of_mem_nhds m) g h, sub_self]) (fun g h => (near g h).le) w

end Nice

theorem rep_of_theta (i : LocallyIntegrable φ haar) (e : ∀ κ, IsKernel κ → ⟪theta fun g => κ g, w⟫_ℂ = ∫ g, κ g • φ g ∂haar) : Rep w φ := by
  have := ae_zero_of_forall_integral_smul_eq_zero ((locallyIntegrable_fn w).sub i) isClopen_univ fun κ c k _ => by
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub ((locallyIntegrable_fn w).integrable_smul_left_of_hasCompactSupport c k) (i.integrable_smul_left_of_hasCompactSupport c k),
      ← e κ ⟨c, k⟩, (nice ⟨c, k⟩).inner (rep w)]
    simp
  rw [Measure.restrict_univ] at this
  exact this.mono fun _ => sub_eq_zero.1

@[fun_prop] theorem continuous_right (w : L2 n E) : Continuous fun g => right g w := by
  let M : Submodule ℂ (L2 n E) := ⟨⟨⟨{w | Continuous fun g => right g w}, fun a b => by simpa using! Continuous.fun_add a b⟩, by simpa using continuous_const⟩,
    fun c _ a => by simpa using! Continuous.const_smul a c⟩
  have : IsClosed (M : Set (L2 n E)) := isClosed_of_closure_subset fun w m => continuous_of_uniform_approx_of_continuous fun u h => by
    obtain ⟨ε, p, l⟩ := Metric.mem_uniformity_dist.1 h
    obtain ⟨y, c, d⟩ := Metric.mem_closure_iff.1 m ε p
    exact ⟨_, c, fun g => l (by rwa [dist_eq_norm, ← map_sub, norm_right, ← dist_eq_norm])⟩
  have := this.completeSpace_coe
  refine Submodule.eq_top_iff'.1 (M.orthogonal_eq_bot_iff.1 (Submodule.eq_bot_iff _ |>.2 fun w m => Rep.ext ?_ rep_zero)) w
  refine rep_of_theta locallyIntegrable_zero fun κ k => (m _ ?_).trans (by simp)
  exact ((nice k).continuous_theta.comp (.prodMk_right 1)).congr fun g => by simp [(nice k).right_theta]

def smooth (κ : GA n E → ℝ) : Op n E := Classical.epsilon fun A : Op n E => ∀ w, A w = ∫ h, κ h • right h w ∂haar

def probe (κ : GA n E → ℝ) (g : GA n E) : L2 n E := theta fun h => κ (g⁻¹ * h)

section
variable (k : IsKernel κ)
include k

theorem integrable_right (w) : Integrable (fun h => κ h • right h w) haar := (k.1.smul (continuous_right w)).integrable_of_hasCompactSupport k.2.smul_right

theorem smooth_apply : smooth κ w = ∫ h, κ h • right h w ∂haar :=
  Classical.epsilon_spec (p := fun A : Op n E => ∀ w, A w = ∫ h, κ h • right h w ∂haar)
    ⟨LinearMap.mkContinuous ⟨⟨fun w => ∫ h, κ h • right h w ∂haar, fun w y => by simp [integral_add (integrable_right k w) (integrable_right k y)]⟩,
      fun c w => by simp [smul_comm _ c, integral_smul]⟩ (∫ h, ‖κ h‖ ∂haar) fun w =>
      (norm_integral_le_integral_norm _).trans_eq (by simp [norm_smul, integral_mul_const]), fun _ => rfl⟩ w

theorem inner_smooth : ⟪y, smooth κ w⟫_ℂ = ∫ h, κ h • ⟪y, right h w⟫_ℂ ∂haar := by
  simp only [smooth_apply k, ← integral_inner (integrable_right k w), inner_smul_right_eq_smul]

theorem commute_smooth {A : Op n E} (c : ∀ h, κ h ≠ 0 → Commute A (right h)) : Commute A (smooth κ) := ContinuousLinearMap.ext fun w => by
  change A (smooth κ w) = smooth κ (A w)
  rw [smooth_apply k, smooth_apply k, ← A.integral_comp_comm (integrable_right k w)]
  congr with h : 1
  by_cases z : κ h = 0
  · simp [z]
  · rw [A.map_smul_of_tower]; exact congr(_ • $(c h z) w)

theorem rep_smooth (r : Rep w φ) : Rep (smooth κ w) (conv κ φ) := by
  have i := locallyIntegrable_fn w
  rw [← conv_congr r]
  refine rep_of_theta (k.continuous_conv i).locallyIntegrable fun f l => ?_
  simp only [inner_smooth k, (nice l).inner ((rep w).right _), Bounded.conv, ← integral_smul, Complex.conj_ofReal, ← Complex.real_smul, smul_comm (κ _)]
  refine (integral_integral_swap ((integrable_prod_iff ?_).2 ⟨.of_forall fun g => (k.integrable i g).smul (f g), ?_⟩)).symm
  · have := k.1.measurable; have := l.1.measurable; have := measurable_fn (w := w)
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · simp only [Function.uncurry, norm_smul (f _), integral_const_mul]
    exact (l.1.norm.mul (k.continuous_norm i)).integrable_of_hasCompactSupport l.2.norm.mul_right

theorem inner_probe_eq_conv (r : Rep w φ) : ⟪probe κ g, w⟫_ℂ = conv κ φ g := by simp [probe, ((nice k).left g⁻¹).inner r, conv_eq]

theorem continuous_testVector : Continuous (probe κ) :=
  ((nice k).continuous_theta.comp (continuous_inv.prodMk (continuous_const (y := 1)))).congr fun g => by simp [probe]

end

theorem norm_smooth (b : IsBump V κ) : ‖smooth κ w‖ ≤ ‖w‖ := by
  grw [smooth_apply b.1, norm_integral_le_integral_norm]
  simp [norm_smul, integral_mul_const, abs_of_nonneg (b.nonneg _ : 0 ≤ κ _), b.mass]

theorem exists_near (w : L2 n E) {ε : ℝ} (p : 0 < ε) : ∃ V ∈ 𝓝 1, ∀ κ, IsBump V κ → ∀ m : ℕ, ‖(smooth κ ^ m) w - w‖ ≤ m * ε := by
  refine ⟨_, (continuous_right w).tendsto' 1 w (by simp) (Metric.closedBall_mem_nhds w p), fun κ b m => ?_⟩
  have i := b.continuous.integrable_of_hasCompactSupport (μ := haar) b.compact
  have : ‖∫ h, κ h • (right h w - w) ∂haar‖ ≤ ∫ h, κ h * ε ∂haar := norm_integral_le_of_norm_le (i.mul_const _) <| .of_forall fun h => by
    by_cases z : κ h = 0
    · simp [z]
    · grw [norm_smul, mem_closedBall_iff_norm.1 (b.mem h z), Real.norm_of_nonneg (b.nonneg h)]
  simp only [smul_sub, integral_sub (integrable_right b.1 w) (i.smul_const w), integral_smul_const, integral_mul_const, b.mass, one_smul, one_mul,
    ← smooth_apply b.1] at this
  induction m with
  | zero => simp
  | succ m ih => grw [norm_sub_le_norm_sub_add_norm_sub _ (smooth κ w), this, pow_succ', mul_apply_eq_comp, ← map_sub, norm_smooth b, ih, Nat.cast_succ, add_one_mul]

theorem ext_continuous (e : ∀ x φ, Rep x φ → Continuous φ → (∀ γ g, φ (global γ * g) = φ g) → ⟪w, x⟫_ℂ = ⟪y, x⟫_ℂ) : w = y := by
  refine ext_inner_right ℂ fun x => (isClosed_eq (innerSL ℂ w).2 (innerSL ℂ y).2).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨V, m, near⟩ := exists_near x (half_pos p)
  obtain ⟨κ, b⟩ := exists_bump m
  exact ⟨_, e _ _ (rep_smooth b.1 (rep x)) (b.continuous_conv (locallyIntegrable_fn x)) (by simp [Bounded.conv, mul_assoc, fn_global]),
    lt_of_le_of_lt (by simpa [dist_eq_norm'] using near κ b 1) (half_lt_self p)⟩

end RamanujanBound.Change.Spectral
