import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.LowerBoundGap
import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.CharacterAction
import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.Seminorm
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set
open Complex (I)
open scoped FourierTransform
variable {Z : Flow} {𝓔 : Energy Z} {A B C F β : Z → ℝ} {κ : Measure Z} {c : Mode Z →₀ ℂ} {χ : Z → ℂ} {q : ℝ}

theorem N_lineConvolution (a : 𝓔.Tame A) (h : χ ∈ Irr Z) {u v} (x : IsContinuousCompactSupport u) (y : IsContinuousCompactSupport v) {r : ℝ}
    (l : ∀ k ∈ ({1, I} : Finset ℂ), ∀ B, IsBdd B → N 𝓔 A (conv B (lift (idem χ) (k • u))) ≤ r * N 𝓔 A B) :
    N 𝓔 A (lift (idem χ) (lineConvolution u v)) + N 𝓔 A (lift (idem χ) (I • lineConvolution u v)) ≤ 2 * r * (N 𝓔 A (lift (idem χ) v) + N 𝓔 A (lift (idem χ) (I • v))) := by
  have c := continuous_idem h
  have k {v} (y : IsContinuousCompactSupport v) : N 𝓔 A (lift (idem χ) (lineConvolution u v)) ≤ r * N 𝓔 A (lift (idem χ) v) + r * N 𝓔 A (lift (idem χ) (I • v)) := by
    grw [lift_lineConvolution h x y, N_add a ((y.isBdd c).conv (x.isBdd c)) (((y.smul I).isBdd c).conv ((x.smul I).isBdd c)).neg, N_neg,
      ← l 1 (by simp) _ (y.isBdd c), l I (by simp) _ ((y.smul I).isBdd c), one_smul]
  have := k (y.smul I)
  rw [lineConvolution_smul, smul_smul, Complex.I_mul_I, neg_one_smul, lift_neg, N_neg] at this
  linarith [k y]

theorem semi (a : 𝓔.Tame A) (h : χ ∈ Irr Z) : ∃ C, Semi IsContinuousCompactSupport (fun b => N 𝓔 A (lift (idem χ) b) + N 𝓔 A (lift (idem χ) (I • b))) C := by
  have c := continuous_idem h
  have l (z) : ‖idem χ z‖ ≤ ‖χ 1‖ * ‖χ 1‖ := le_of_eq_of_le (by simp [mode_e]) ((mode h 0).norm_e_le z)
  have d := mul_self_nonneg ‖χ 1‖
  generalize ‖χ 1‖ * ‖χ 1‖ = D at l d
  have s := Real.sqrt_nonneg (𝓔.E A)
  refine ⟨2 * D * √(𝓔.E A) + 2 * D + 1, by positivity, fun _ => add_nonneg N_nonneg N_nonneg, fun {b} x => ?_, fun x y => ?_, fun {u v} x y => ?_⟩
  · grw [(le_conv a (x.isBdd c)).N_le, (le_conv a ((x.smul I).isBdd c)).N_le, x.halfMass_le l, (x.smul I).halfMass_le l, l1_smul, Complex.norm_I]
    nlinarith [l1_nonneg b]
  · simp only [smul_add, lift_add]
    linarith [N_add a (x.isBdd c) (y.isBdd c), N_add a ((x.smul I).isBdd c) ((y.smul I).isBdd c)]
  refine (N_lineConvolution a h x y (r := l1 u * D) fun k n B b => ?_).trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg N_nonneg N_nonneg))
  · refine (N_conv a b ((x.smul k).isBdd c) (·.conv_bdd ((x.smul k).isBdd c))).trans (mul_le_mul_of_nonneg_right ?_ N_nonneg)
    simpa [l1_smul, show ‖k‖ = 1 by aesop] using (x.smul k).halfMass_le l
  · nlinarith [l1_nonneg u, mul_nonneg d s]

structure IsTrigPolynomialLimit (𝓔 : Energy Z) (A B : Z → ℝ) : Prop where
  bdd : IsBdd B
  near : ∀ δ > 0, ∃ c F, HasTrigCoefficients c F ∧ ∀ᶠ w in flat, N 𝓔 A (B - weightedProfile w F) ≤ δ

theorem IsTrigPolynomialLimit.add (a : 𝓔.Tame A) (b : IsTrigPolynomialLimit 𝓔 A B) (c : IsTrigPolynomialLimit 𝓔 A C) : IsTrigPolynomialLimit 𝓔 A (B + C) := by
  refine ⟨b.1.add c.1, fun δ p => ?_⟩
  obtain ⟨_, F, s, x⟩ := b.2 _ (half_pos p)
  obtain ⟨_, G, t, y⟩ := c.2 _ (half_pos p)
  refine ⟨_, _, s.add t, ?_⟩
  filter_upwards [x, y, eventually_flat 0] with w x y f
  exact le_of_eq_of_le (congrArg _ (by ext; simp [weightedProfile]; ring)) ((N_add a (b.1.sub (s.isBdd f)) (c.1.sub (t.isBdd f))).trans (by linarith))

namespace Weights
variable (J : Weights 𝓔 κ) (o : J.j (.plain 0) = 0)
include o

theorem energy_null (h : HasTrigCoefficients c F) (p : 0 ≤ F) (z : ∀ π ≠ .plain 0, J.m π ≠ 0 → c π = 0) (a : 𝓔.Tame A) {δ} (q : 0 < δ) :
    ∀ᶠ w in long, IsSeminormBound 𝓔 (conv A (weightedProfile w F)) δ := by
  filter_upwards [J.eventually_energy_add_conv_wave_le h p .zero a (x := δ ^ 2) (by
    rw [Finset.sum_eq_zero (f := fun π => J.m π * _ * _) fun π k => by
      simp [show J.m π = 0 from by_contra fun n => Finsupp.mem_support_iff.1 k (z π (by rintro rfl; simp [m, o] at n) n)]]
    simp; positivity), long_le (eventually_flat 0)] with w l f
  exact .of_tame (h.tame p a f) (Real.sqrt_le_iff.2 ⟨q.le, by simpa using l⟩)

theorem exists_const (h : HasTrigCoefficients c F) (a : 𝓔.Tame A) {δ} (q : 0 < δ) :
    ∃ d G, HasTrigCoefficients d G ∧ 0 ≤ G ∧ (∀ π ≠ .plain 0, d π = c π) ∧ ∀ᶠ w in long, IsSeminormBound 𝓔 (conv A (weightedProfile w F) - conv A (weightedProfile w G)) δ := by
  obtain ⟨C, n, p⟩ := h.exists_const
  refine ⟨_, _, h.add (.const C), p, fun π n => by simp [n], ?_⟩
  filter_upwards [J.energy_null o (.const C) (fun _ => n) (fun π n => by simp [n]) a q, long_le (eventually_flat 0)] with w l f
  convert l.neg
  rw [← conv_sub (bdd a) (h.isBdd f) ((h.add (.const C)).isBdd f), ← conv_neg]; congr 1; ext; simp [weightedProfile]; ring

theorem exists_small (h : χ ∈ Irr Z) {t} (z : J.m (mode h t) = 0) {δ} (q : 0 < δ) :
    ∃ a : ℝ → ℂ, IsContinuousCompactSupport a ∧ 𝓕 a t = 1 ∧ ∀ k ∈ ({1, I} : Finset ℂ), IsSeminormBound 𝓔 (lift (idem χ) (k • a)) (δ + δ) := by
  obtain ⟨β, ⟨a, c, -⟩, n⟩ := (mode h t).exists_mollifierFilter 𝓔
  obtain ⟨b, x, v, e⟩ := conv_lift h a.2 a.compact c
  have small (k : ℂ) : ∀ᶠ w in long, IsSeminormBound 𝓔 (conv β (weightedProfile w fun z => (k * ((mode h t).val β)⁻¹ * (mode h t).e z).re)) (δ + δ) := by
    obtain ⟨d, G, g, p, e, l⟩ := J.exists_const o (.re (mode h t) (k * ((mode h t).val β)⁻¹)) a q
    filter_upwards [l, J.energy_null o g p (fun π k n => by
      simp [e π k, show π ≠ mode h t from fun e => n (e ▸ z), show π ≠ (mode h t).bar from fun e => n (by rwa [e, m_bar])]) a q] with w l k
    simpa only [sub_add_cancel] using l.add k
  obtain ⟨w, l, f⟩ := (((eventually_all_finset {1, I}).2 fun k _ => small k).and ((eventually_flat 0).filter_mono long_le)).exists
  have y := (f.cc (Submodule.subset_span ⟨t, rfl⟩)).smul ((mode h t).val β)⁻¹
  refine ⟨_, x.lineConvolution y, by rw [x.nice.fourier_lineConvolution y.nice, fourier_smul', f.fourier, v, mul_one, mul_inv_cancel₀ n], fun k m => ?_⟩
  rw [← lineConvolution_smul, ← e _ (y.smul k).1]
  convert l k m using 2
  simp only [mode_e, ← mul_assoc]
  rw [← lift_flat w fun x => k * _ * ch (t * x)]; congr 1; ext; simp; ring

theorem wavy_lift_idem (a : 𝓔.Tame A) (h : χ ∈ Irr Z) {b} (x : IsContinuousCompactSupport b) : IsTrigPolynomialLimit 𝓔 A (lift (idem χ) b) := by
  obtain ⟨C, s⟩ := semi a h
  refine ⟨x.isBdd (continuous_idem h), fun δ q => ?_⟩
  obtain ⟨F, m, l⟩ := s.near (Z := {t | J.m (mode h t) ≠ 0})
    (fun t => (((continuous_const_mul (-(2 * Real.pi))).tendsto t).eventually (J.discrete o h _)).mono fun s k n => by simpa using k n)
    (fun t z => by
      obtain ⟨u, y, one, l⟩ := J.exists_small o h (not_not.1 z) (δ := 1 / 8) (by norm_num)
      exact ⟨u, y, one, fun v k => (N_lineConvolution a h y k fun k m B b => N_conv a b (l k m).isBdd (·.conv (l k m))).trans_eq (by ring)⟩) x δ q
  obtain ⟨c, t⟩ := exists_trigCoefficients_of_mem_sines h m
  refine ⟨c, _, t, l.mono fun w l => le_of_add_le_of_nonneg_left ?_ (N_nonneg (𝓔 := 𝓔) (A := A) (B := lift (idem χ) (I • (b - fun x => w x * F x))))⟩
  rwa [← lift_flat, sub_eq_add_neg (lift _ b), ← lift_neg, ← lift_add, ← sub_eq_add_neg]

theorem wavy_lift_of_mem_span (a : 𝓔.Tame A) {p} (m : p ∈ Submodule.span ℂ (Irr Z)) {b} (x : IsContinuousCompactSupport b) : IsTrigPolynomialLimit 𝓔 A (lift p b) := by
  induction m using Submodule.closure_induction with
  | zero => convert J.wavy_lift_idem o a one_mem_irr .zero using 1; ext; simp [lift]
  | add p q _ _ u v => convert u.add a v; ext; simp [lift]; ring
  | smul_mem r χ h =>
    convert J.wavy_lift_idem o a (Irr.star h) (x.smul (r / χ 1)) using 1
    have : χ 1 ≠ 0 := (mode h 0).dim_ne
    ext z; unfold lift; congr 2; simp [idem, ← Irr.inv h]; field_simp

theorem isTrigPolynomialLimit_of_central (a : 𝓔.Tame A) (b : 𝓔.Tame β) (c : Central β) : IsTrigPolynomialLimit 𝓔 A β := by
  have test {B} (m : B ∈ flowTestFunctions Z) : IsTrigPolynomialLimit 𝓔 A fun z => (half z)⁻¹ * ∫ g, B (g * z * (g : Z)⁻¹) ∂haar Z := by
    induction m using flowTestFunctions.induction with
    | gen φ p d k m =>
      have := polys.continuous m
      convert J.wavy_lift_of_mem_span o a (polys.mean_conj m) (b := fun x => φ x) ⟨Complex.continuous_ofReal.comp d.continuous, k.comp_left Complex.ofReal_zero⟩
      rw [lift, Complex.re_ofReal_mul, ← RCLike.re_to_complex, ← integral_re (integrable_haar (by fun_prop))]; simp [integral_const_mul]
    | add B C m n u v =>
      have := flowTestFunctions.continuous m; have := flowTestFunctions.continuous n
      convert u.add a v
      simp only [Pi.add_apply]; rw [integral_add (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)), mul_add]
  refine ⟨bdd b, fun δ q => ?_⟩
  obtain ⟨R, s⟩ := (b.compact.image Z.continuous_pos).isBounded.subset_ball 0
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt (half_pos q) (volume.real (Metric.ball (0 : ℝ) R) * √(𝓔.E A))
  have s := (tsupport_mul_subset_right (f := half)).trans (image_subset_iff.1 s)
  obtain ⟨B, m, u, v⟩ := flowTestFunctions.dense (continuous_half.fun_mul b.2) b.compact.mul_left Metric.isOpen_ball s p
  have k := test m
  obtain ⟨d, F, t, n⟩ := k.2 _ (half_pos q)
  refine ⟨d, F, t, ?_⟩
  filter_upwards [n, eventually_flat 0] with w n f
  have := N_add a ((bdd b).sub k.1) (k.1.sub (t.isBdd f))
  rw [sub_add_sub_cancel] at this
  suffices h : halfMass (β - fun z : Z => (half z)⁻¹ * ∫ g : Z.ker, B (g * z * (g : Z)⁻¹) ∂haar Z) ≤ volume.real (Metric.ball (0 : ℝ) R) • ε by
    grw [this, n, (le_conv a ((bdd b).sub k.1)).N_le, h, smul_eq_mul]; linarith
  have i := integrable_comp_pos (Z := Z) ((integrableOn_const (C := ε) (measure_ball_ne_top (x := (0 : ℝ)) (r := R))).integrable_indicator measurableSet_ball)
  rw [← integral_indicator_const _ measurableSet_ball, ← integral_comp_pos (Z := Z)]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) i (.of_forall fun z => ?_)
  have le (y) : ‖half y * β y - B y‖ ≤ (Metric.ball 0 R).indicator (fun _ => ε) (Z.pos y) := by
    by_cases h : Z.pos y ∈ Metric.ball 0 R
    · rw [indicator_of_mem h]; exact abs_le.2 ⟨by linarith [v y], by linarith [v y]⟩
    · rw [indicator_of_notMem h, image_eq_zero_of_notMem_tsupport (mt (@u y) h), image_eq_zero_of_notMem_tsupport (f := fun y => half y * β y) (mt (@s y) h)]; simp
  have := flowTestFunctions.continuous m
  have x := norm_integral_le_of_norm_le_const (μ := haar Z) (f := fun g => half z * β z - B (g * z * (g : Z)⁻¹))
    (C := (Metric.ball 0 R).indicator (fun _ => ε) (Z.pos z)) (.of_forall fun g => by simpa [half, c _ (g : Z)⁻¹] using le (g * z * (g : Z)⁻¹))
  rw [integral_sub (integrable_const _) (integrable_haar (by fun_prop))] at x
  change half z * |_ - _| ≤ _
  rw [← abs_of_pos (half_pos' z), ← abs_mul]; simpa [mul_sub] using x

theorem sqrt_Q_add (a : IsBdd A) (b : IsBdd B) (S) : √(J.Q S (A + B)) ≤ √(J.Q S A) + √(J.Q S B) := by
  have p := S.sum_nonneg fun π _ => J.term_nonneg o a π
  have q := S.sum_nonneg fun π _ => J.term_nonneg o b π
  simp only [Q, Real.sqrt_div' _ zero_le_two, ← add_div]
  gcongr 1
  grw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt p, Real.sq_sqrt q, mul_assoc, ← Real.sum_sqrt_mul_sqrt_le S (J.term_nonneg o a) (J.term_nonneg o b)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun π _ => ?_
  have m := J.m_nonneg o π
  grw [Mode.sq, (Real.sqrt_le_iff.1 (Irr.sqrt_normSq_add_le π.irr π.t a b)).2, Real.sqrt_mul m, Real.sqrt_mul m, mul_mul_mul_comm, Real.mul_self_sqrt m,
    add_sq, Real.sq_sqrt (Irr.normSq_nonneg π.irr _ a), Real.sq_sqrt (Irr.normSq_nonneg π.irr _ b)]
  linarith

theorem energy_conv_le (a : 𝓔.Tame A) (b : IsMollifier 𝓔 β) (h : ∀ S, J.Q S (conv A β) ≤ q) : 𝓔.E (conv A β) ≤ q := by
  have x := tame_conv a b.tame
  have q0 : 0 ≤ q := by simpa [Q] using h ∅
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨η, e, cancel⟩ := 𝓔.cancel x.1 x.2 _ (half_pos p)
  obtain ⟨δ, d, l₁, l₂⟩ := (((show Continuous fun δ : ℝ => (3 * δ) ^ 2 by fun_prop).tendsto 0 |>.eventually_le_const (u := η) (by simpa)).and
    ((show Continuous fun δ => (√q + 7 * δ) ^ 2 by fun_prop).tendsto 0 |>.eventually_le_const (u := q + ε / 2) (by simpa [q0]))).exists_gt
  obtain ⟨_, F, t, near⟩ := (J.isTrigPolynomialLimit_of_central o a b.tame b.central).2 δ d
  obtain ⟨c, G, g, n, -, const⟩ := J.exists_const o t a d
  have lim := ((tendsto_finsetSum c.support fun π _ => (((g.tendsto_val π).norm.pow 2).const_mul (J.m π)).mul_const (π.sq A)).div_const 2).sqrt
  have up := @eventually_energy_add_conv_wave_le _ _ _ _ _ _ _ J g n .zero a
  generalize (∑ π ∈ c.support, J.m π * ‖c π‖ ^ 2 * π.sq A) / 2 = r at lim up
  obtain ⟨w, ⟨const, up⟩, ⟨near, f⟩, lim⟩ := ((const.and (up (x := (√r + δ / 2) ^ 2) (by simpa using Real.lt_sq_of_sqrt_lt (by linarith)))).and
    (((near.and (eventually_flat 0)).and (lim.eventually_const_le (sub_lt_self _ (half_pos d)))).filter_mono long_le)).exists
  simp only [mul_assoc, ← Mode.sq_conv _ (bdd a) (g.isBdd f) (g.central_wave_function w), ← Q.eq_1] at lim
  have y := g.tame n a f
  have := (le_N a ((bdd b.tame).sub (t.isBdd f)) (near.trans_lt (lt_add_of_pos_right δ d))).add const
  rw [conv_sub (bdd a) (bdd b.tame) (t.isBdd f), sub_add_sub_cancel] at this
  obtain ⟨R', R, u, v, e, l⟩ := this
  rw [sub_eq_sub_iff_add_eq_add] at e
  rw [zero_add, ← Real.sqrt_le_left (by positivity)] at up
  have tri := J.sqrt_Q_add o (bdd u).neg (bdd (x.add v)) c.support
  grw [J.sqrt_Q_add o (bdd x) (bdd v), e, neg_add_cancel_left, show J.Q _ (-R') = J.Q c.support R' by simp [Q], h, J.Q_le o u.1, J.Q_le o v.1] at tri
  have := cancel R v.1 v.2 ((Real.sqrt_le_iff.1 (by linarith [Real.sqrt_nonneg (𝓔.E R')])).2.trans l₁)
  rw [e] at this
  linarith [(Real.sqrt_le_iff.1 ((𝓔.add u.1 y.1).2.trans (by linarith [Real.sqrt_nonneg (𝓔.E R)]))).2.trans l₂]

theorem Q_mollifierFilter (a : IsBdd A) (b : IsMollifier 𝓔 β) (S) : J.Q S (conv A β) ≤ J.Q S A := by
  unfold Q; gcongr with π
  · exact J.m_nonneg o π
  · simpa [b.one, conv_comm b.central] using Irr.normSq_conv_le_right π.irr π.t (bdd b.tame) a

theorem energy_le (a : IsOpenProfile A) (h : ∀ S, J.Q S A ≤ q) : 𝓔.Fin A ∧ 𝓔.E A ≤ q := of_mollifierFilter a fun β b =>
  have t : 𝓔.Tame (conv A β) := conv_comm b.central A ▸ (smooth b.tame.1 a.isBdd a.nonneg).1
  of_mollifierFilter (𝓔.profile t.1) fun _ c => ⟨(tame_conv t c.tame).1,
    J.energy_conv_le o t c fun S => (J.Q_mollifierFilter o (bdd t) c S).trans ((J.Q_mollifierFilter o a.isBdd b S).trans (h S))⟩

end Weights
end GaussianFoundations.Zeros.Formula
