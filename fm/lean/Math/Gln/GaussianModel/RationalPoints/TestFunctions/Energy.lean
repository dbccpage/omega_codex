import Gln.GaussianModel.RationalPoints.TestFunctions.ZeroCountGrowth

noncomputable section
namespace GaussianFoundations.Zeros.Spectrum
open Filter Topology MeasureTheory Set Points Tests
open scoped Matrix Matrix.Norms.Frobenius
variable {Z : Flow} {S : Spectrum Z} {α : Type*} {l : Filter α} {f g ψ φ : Z → ℝ} {F G : α → Z → ℝ} {ε : ℝ}

theorem pair_comm (f g) : S.pair f g = S.pair g f := by rw [pair, ← tr_star, star_mul, star_star, pair]
theorem energy_nonneg (f) : 0 ≤ S.energy f := (tsum_nonneg fun π => by have := π.m_pos; positivity).trans (tr_star_mul _).ge
@[simp] theorem energy_zero : S.energy 0 = 0 := Principal.zero.energy
theorem pair_smul_left (c : ℝ) (f g) : S.pair (c • f) g = c * S.pair f g := by simp [pair]
theorem pair_smul_right (c : ℝ) (f g) : S.pair f (c • g) = c * S.pair f g := by simp [pair]
theorem energy_smul (c : ℝ) (f) : S.energy (c • f) = c ^ 2 * S.energy f := by rw [energy, energy, pair_smul_left, pair_smul_right]; ring
theorem eval_smul (c : ℝ) (f z) : S.eval (c • f) z = c * S.eval f z := by simp [eval, mul_left_comm]
@[simp] theorem energy_adj (f) : S.energy (Z.adj f) = S.energy f := by simp [energy, pair, tr_comm (S.cls f)]

theorem energy_shift (h : Test f) (z) : S.energy (Z.shift z f) = Z.exp z * S.energy f := by
  simp only [energy, pair, cls_shift h, star_smul, star_trivial, smul_mul_smul_comm, tr_smul, Real.mul_self_sqrt (Z.exp_pos z).le]
  rw [star_mul, mul_assoc, tr_comm]; simp [mul_assoc, ← map_mul]

theorem eval_shift (h : Test f) (u z) : S.eval (Z.shift u f) z = Z.exp u * S.eval f (z * u⁻¹) := by
  simp only [eval, cls_shift h, star_smul, star_trivial, smul_mul_assoc, tr_smul]
  rw [star_mul, mul_assoc, tr_comm, mul_assoc, star_unit, ← map_mul, ← mul_assoc, ← mul_assoc]
  simp only [sqrt_exp]; simp only [Flow.exp, ← Real.exp_add]; congr 2; simp; ring

theorem energy_eq_traceSq (h : IsBdd f) : S.energy f = traceSq S.τ f := by
  rw [traceSq_eq, energy, pair, tr_star_mul]
  simp only [← normSq_eq_cls h, div_mul_eq_mul_div, tsum_div_const]
  exact congrArg (· / 2) (tsum_subtype_eq_of_support_subset (f := S.terms (normSq · · f)) (Function.support_mul_subset_left _ _))

def total (S : Spectrum Z) (f : Z → ℝ) : ℝ := ∑' π : S.Zero, π.m * π.rep.root * ‖S.cls f π‖

theorem norm_term_le {x : S.Mat} {c} (b : ∀ π, ‖x π‖ ≤ c * π.rep.root) (f) (π : S.Zero) :
    ‖π.m / 2 * ((star (S.cls f) * x) π).trace.re‖ ≤ π.m * π.rep.root * ‖S.cls f π‖ * c := by
  have := π.m_pos
  grw [norm_mul, Real.norm_of_nonneg (by positivity), half_le_self this.le, Real.norm_eq_abs, Complex.abs_re_le_norm, Pi.mul_apply,
    norm_trace_mul_le, b, Pi.star_apply, norm_star]
  exact le_of_eq (by ring)

theorem norm_unit_le (z) (π : S.Zero) : ‖S.unit z π‖ ≤ 1 * π.rep.root := by simp [unit_apply, URep.norm_twist]

variable [S.Growth]

theorem hasSum_total (h : Test f) : HasSum (fun π : S.Zero => π.m * π.rep.root * ‖S.cls f π‖) (S.total f) :=
  let ⟨n, _, s, b⟩ := S.exists_summable; let ⟨c, k⟩ := h.below n
  ((s.mul_left c).of_nonneg_of_le (fun π => by have := π.m_pos; have := π.rep.root_nonneg; positivity) (b k)).hasSum

theorem tendsto_total (h : Converges l F f) : Tendsto (fun i => S.total (F i)) l (𝓝 (S.total f)) :=
  let ⟨n, _, s, b⟩ := S.exists_summable; let ⟨c, k⟩ := h.bounded n
  tendsto_tsum_of_dominated_convergence (s.mul_left c) (fun π => (tendsto_cls h π).norm.const_mul _) (k.mono fun _ k π =>
    (Real.norm_of_nonneg (by have := π.m_pos; have := π.rep.root_nonneg; positivity)).trans_le (b k π))

theorem norm_cls_le (h : Test f) (π : S.Zero) : ‖S.cls f π‖ ≤ S.total f * π.rep.root := by
  have := π.m_pos; have := π.rep.root_nonneg
  grw [← le_hasSum (hasSum_total h) π fun π _ => by have := π.m_pos; have := π.rep.root_nonneg; positivity, ← π.one_le_m, ← π.one_le_root, ← π.one_le_root]
  simp

theorem hasSum_tr (h : Test f) {x : S.Mat} {c} (b : ∀ π, ‖x π‖ ≤ c * π.rep.root) :
    HasSum (fun π : S.Zero => π.m / 2 * ((star (S.cls f) * x) π).trace.re) (S.tr (star (S.cls f) * x)) :=
  (((hasSum_total h).mul_right c).summable.of_norm_bounded (norm_term_le b f)).hasSum

theorem abs_tr_le (h : Test f) {x : S.Mat} {c} (b : ∀ π, ‖x π‖ ≤ c * π.rep.root) : |S.tr (star (S.cls f) * x)| ≤ S.total f * c :=
  tsum_of_norm_bounded ((hasSum_total h).mul_right c) (norm_term_le b f)

theorem tr_cls_add (h : Test f) (k : Test g) {x : S.Mat} {c} (b : ∀ π, ‖x π‖ ≤ c * π.rep.root) :
    S.tr (star (S.cls (f + g)) * x) = S.tr (star (S.cls f) * x) + S.tr (star (S.cls g) * x) :=
  .trans (tsum_congr fun π => by simp [cls_add h k, add_mul, mul_add]) ((hasSum_tr h b).add (hasSum_tr k b)).tsum_eq

theorem hasSum_energy (h : Test f) : HasSum (fun π : S.Zero => π.m / 2 * ‖S.cls f π‖ ^ 2) (S.energy f) :=
  (hasSum_tr h (norm_cls_le h)).congr_fun fun π => by rw [Pi.mul_apply, Pi.star_apply, Matrix.star_eq_conjTranspose, trace_star_mul, Complex.ofReal_re]

theorem pair_add_left (h : Test f) (k : Test g) (t : Test φ) : S.pair (f + g) φ = S.pair f φ + S.pair g φ := tr_cls_add h k (norm_cls_le t)

theorem pair_add_right (t : Test φ) (h : Test f) (k : Test g) : S.pair φ (f + g) = S.pair φ f + S.pair φ g := by
  simp only [pair_comm φ, pair_add_left h k t]

theorem energy_add (h : Test f) (k : Test g) : S.energy (f + g) = S.energy f + 2 * S.pair f g + S.energy g := by
  simp only [energy, pair_add_left h k (h.add k), pair_add_right h h k, pair_add_right k h k, pair_comm g f]; ring

theorem pair_sq_le (h : Test f) (k : Test g) : S.pair f g ^ 2 ≤ S.energy f * S.energy g := by
  have := discrim_le_zero (a := S.energy f) (b := 2 * S.pair f g) (c := S.energy g) fun x =>
    (energy_nonneg (S := S) (x • f + g)).trans_eq (by rw [energy_add (h.smul x) k, energy_smul, pair_smul_left]; ring)
  rw [discrim] at this; linarith

theorem eval_add (h : Test f) (k : Test g) (z) : S.eval (f + g) z = S.eval f z + S.eval g z := by
  simp only [eval, tr_cls_add h k (norm_unit_le z), mul_add]

theorem continuous_eval (h : Test f) : Continuous (S.eval f) := Z.continuous_exp.sqrt.mul <|
  continuous_tsum (fun π => by simp only [Pi.mul_apply, unit_apply]; fun_prop) ((hasSum_total h).mul_right 1).summable
    fun π z => norm_term_le (norm_unit_le z) f π

theorem abs_eval_le (h : Test f) (z) : |S.eval f z| ≤ S.total f * √(Z.exp z) := by
  grw [eval, abs_mul, abs_tr_le h (norm_unit_le z), mul_one, abs_of_pos (sqrt_exp_pos z), mul_comm]

theorem exists_eval_le (h : Test f) : ∃ C, ∀ z, |S.eval f z| ≤ C * √(Z.exp z) := ⟨_, abs_eval_le h⟩

theorem integrable_eval (h : Test f) (k : Test g) : Integrable fun z => g z * S.eval f z :=
  k.rough.integrable_sqrt (continuous_eval h).aestronglyMeasurable (abs_eval_le h)

theorem integral_eval (h : Test f) (k : Test g) : ∫ z, g z * S.eval f z = S.pair f g := by
  have m (π : S.Zero) := π.rep.map_hat π.t k.rough ((π.m / 2) • Complex.reLm ∘ₗ Matrix.traceLinearMap _ ℝ ℂ ∘ₗ .mulLeft ℝ (star (S.cls f π)))
  have : Countable S.Zero := Set.Countable.to_subtype (s := {π : (Z → ℂ) × ℝ | S.m π.1 π.2 ≠ 0}) <|
    ((Irr.countable Z).biUnion fun χ _ => (S.summable χ).countable_support.image (χ, ·)).mono fun π n =>
      by exact mem_biUnion (S.irr n) ⟨π.2, div_ne_zero n (by positivity), rfl⟩
  refine (hasSum_integral_of_dominated_convergence (fun (π : S.Zero) z => |g z| * (√(Z.exp z) * (π.m * π.rep.root * ‖S.cls f π‖ * 1)))
    (fun π => (m π).1.1) (fun π => .of_forall fun z => norm_mul_le_of_le le_rfl
      (norm_mul_le_of_le (abs_of_pos (sqrt_exp_pos z)).le (norm_term_le (norm_unit_le z) f π)))
    (.of_forall fun z => (((hasSum_total h).summable.mul_right 1).mul_left _).mul_left _) ?_
    (.of_forall fun z => ((hasSum_tr h (norm_unit_le z)).mul_left _).mul_left _)).unique ((hasSum_tr h (norm_cls_le k)).congr_fun fun π => (m π).2)
  simp only [tsum_mul_left, ← mul_assoc |g _| (√_)]
  exact (k.rough.abs.integrable_sqrt (g := fun z => √(Z.exp z)) (c := 1) (by fun_prop) (by simp [abs_of_nonneg])).mul_const _

theorem tendsto_pair (h : Converges l F f) (k : Converges l G g) : Tendsto (fun i => S.pair (F i) (G i)) l (𝓝 (S.pair f g)) := by
  have t {F G : α → Z → ℝ} {g} (h : Converges l F 0) (k : Converges l G g) : Tendsto (fun i => S.pair (F i) (G i)) l (𝓝 0) :=
    squeeze_zero_norm (fun i => abs_tr_le (h.1 i) (norm_cls_le (k.1 i))) (by simpa [total] using (tendsto_total (S := S) h).mul (tendsto_total (S := S) k))
  convert ((t h.sub_lim k).add (t k.sub_lim (.const h.lim))).add_const (S.pair f g) using 2 with i
  · rw [add_assoc, pair_comm f g, ← pair_add_left (k.sub_lim.1 i) k.2 h.2, sub_add_cancel, pair_comm (G i) f,
      ← pair_add_left (h.sub_lim.1 i) h.2 (k.1 i), sub_add_cancel]
  · simp

theorem tendsto_energy (h : Converges l F f) : Tendsto (fun i => S.energy (F i)) l (𝓝 (S.energy f)) := tendsto_pair h h

theorem eventually_eval (h : Converges l F f) (pos : 0 < ε) : ∀ᶠ i in l, ∀ z, |S.eval (F i) z - S.eval f z| ≤ ε * √(Z.exp z) :=
  ((tendsto_total (S := S) h.sub_lim).eventually_le_const (u := ε) (by simpa [total])).mono fun i l z => by
    grw [← sub_add_cancel (F i) f, eval_add (h.sub_lim.1 i) h.2, add_sub_cancel_right, abs_eval_le (h.sub_lim.1 i), l]

theorem Gives.of_smooth {𝓔 : Energy Z} (G : S.Gives 𝓔) (h : Smooth ψ) (k : HasCompactSupport ψ) : 𝓔.Fin ψ ∧ 𝓔.E ψ = S.energy ψ := by
  have o := IsOpenProfile.of_continuous h.continuous k h.nonneg
  have s : HasSum (fun π : (Z → ℂ) × ℝ => S.m π.1 π.2 * normSq π.1 π.2 ψ) (2 * S.energy ψ) :=
    (hasSum_subtype_iff_of_support_subset (Function.support_mul_subset_left _ _)).1 <| ((hasSum_energy h.test).mul_left 2).congr_fun fun π =>
      show π.m * normSq π.char π.t ψ = _ by rw [normSq_eq_cls o.isBdd]; ring
  have f := G.fin o s.summable
  exact ⟨f, by linarith [s.unique (G.hasSum f)]⟩

end GaussianFoundations.Zeros.Spectrum
