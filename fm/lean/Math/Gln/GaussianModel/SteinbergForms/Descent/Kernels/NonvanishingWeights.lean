import Gln.GaussianModel.SteinbergForms.Descent.Weights

noncomputable section
namespace SteinbergForms.Descent.Kernel
open Filter Topology Real Finset Weight

variable {I : Type} [DecidableEq I] {w : Weight I} {v : ℕ → Weight I} {x : ℝ}

variable (w) in
structure Rising : Prop where
  stable : w.IsStable
  pos (S) : 0 < (w S).1
  edge (S k) : k ∉ S → (w (insert k S)).2 - (w S).2 ∈ Set.Icc 0 π

def Converges (v : ℕ → Weight I) (w : Weight I) : Prop :=
  ∀ S, Tendsto (fun n => (v n S).1) atTop (𝓝 (w S).1) ∧ ((w S).1 ≠ 0 → Tendsto (fun n => (v n S).2) atTop (𝓝 (w S).2))

theorem mem_Icc_of_sin (s : 0 ≤ sin x) (a : -π < x) (b : x < 2 * π) : x ∈ Set.Icc 0 π :=
  ⟨not_lt.1 fun h => s.not_gt (sin_neg_of_neg_of_neg_pi_lt h a),
    not_lt.1 fun h => s.not_gt (sin_sub_two_pi x ▸ sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))⟩

theorem Rising.turn (h : Rising w) {r : ℝ} (z : 0 < r) (ψ) : Rising (w.turn r ψ) :=
  ⟨h.1.turn ψ z.le, fun S => mul_pos z (h.2 S), fun S k m => by simpa only [Weight.turn, add_sub_add_right_eq_sub] using h.3 S k m⟩

theorem Rising.scale (h : Rising w) (k) {r : Bool → ℝ} (z : ∀ b, 0 < r b) : Rising fun S => (r (k ∈ S) * (w S).1, (w S).2) :=
  ⟨h.1.scale k (z · |>.le), fun S => mul_pos (z _) (h.2 S), h.3⟩

theorem Rising.mul {w'} (h : Rising w) (h' : Rising w') (J) : Rising (w.mul w' J) :=
  ⟨h.1.mul J h'.1, fun _ => mul_pos (h.2 _) (h'.2 _), fun S k n => by
    by_cases m : k ∈ J
    · simpa [Weight.mul, m, insert_sdiff_of_mem] using h.3 (S ∩ J) k (by simp [n])
    · simpa [Weight.mul, m, insert_sdiff_of_notMem] using h'.3 (S \ J) k (by simp [n])⟩

section
variable {ν : ℂ} (z : 0 < ν.im)
include z

theorem stretch_mem (x : ℝ) : (cos x + ν * sin x) * Complex.exp (-x * .I) ∈ Complex.slitPlane := by
  rw [← Complex.ofReal_neg, Complex.mem_slitPlane_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, sin_neg, cos_neg]
  by_contra! h
  have := sin_sq_add_cos_sq x
  obtain e | e := eq_or_ne (sin x) 0
  · rw [e] at h this; linarith
  · exact (mul_pos z (sq_pos_of_ne_zero e)).not_ge (by linear_combination sin x ^ 2 * h.1 + sin x * cos x * h.2 - ν.im * sin x ^ 2 * this)

theorem continuous_stretch : Continuous fun x : ℝ => x + ((cos x + ν * sin x) * Complex.exp (-x * .I)).arg :=
  continuous_id.add (Complex.continuousOn_arg.comp_continuous (by fun_prop) (stretch_mem z))

theorem Rising.stretch (h : Rising w) : Rising (w.stretch ν) := by
  let y (x : ℝ) := (cos x + ν * sin x) * Complex.exp (-x * .I)
  let f (x : ℝ) := x + (y x).arg
  have a (x) : f (x + π) = f x + π := by simp [f, y, add_mul, Complex.exp_add, Complex.exp_neg, add_right_comm, Complex.cos_add_pi, Complex.sin_add_pi]
  have e (x) : ‖y x‖ * cos (f x) = cos x + ν.re * sin x ∧ ‖y x‖ * sin (f x) = ν.im * sin x := by
    have : ‖y x‖ * Complex.exp (f x * .I) = cos x + ν * sin x := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm, Complex.norm_mul_exp_arg_mul_I]; simp only [y, neg_mul, Complex.exp_neg]; field
    simpa [Complex.ext_iff, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_cos, -Complex.ofReal_sin] using this
  have m {s t} (p : s ≤ t) (q : t ≤ s + π) : f s ≤ f t := by
    by_contra! n
    obtain ⟨x, ⟨b, c⟩, d⟩ : ∃ x ∈ Set.Ioo t (s + π), f x = f s :=
      intermediate_value_Ioo (f := f) q (continuous_stretch z).continuousOn ⟨n, by simp [a, pi_pos]⟩
    have := (mul_pos z (sin_pos_of_pos_of_lt_pi (x := x - s) (by linarith) (by linarith))).ne'
    have i := d ▸ e x; have j := e s
    rw [sin_sub] at this; clear * - this i j; grind
  refine ⟨h.1.stretch z, fun S => mul_pos (h.2 S) (norm_pos_iff.2 (Complex.slitPlane_ne_zero (stretch_mem z _))), fun S k n => ?_⟩
  obtain ⟨p, q⟩ := h.3 S k n
  exact ⟨sub_nonneg.2 (m (by linarith) (by linarith)), sub_le_iff_le_add'.2 ((m (by linarith) (by linarith)).trans (a _).le)⟩

end

theorem arg_one_add_mul_bounds {ζ s : ℂ} (z : 0 < ζ.im) (h : s.im ≤ 0) :
    1 + ζ * s ≠ 0 ∧ 0 < (ζ / (1 + ζ * s)).im ∧ ζ.arg - π < (1 + ζ * s).arg ∧ (1 + ζ * s).arg ≤ ζ.arg := by
  have n : ζ ≠ 0 := by rintro rfl; simp at z
  have i : (ζ⁻¹ + s).im < 0 := add_neg_of_neg_of_nonpos (by simpa [neg_div, n]) h
  rw [show 1 + ζ * s = ζ * (ζ⁻¹ + s) by field]
  generalize ζ⁻¹ + s = y at i
  have m : y ≠ 0 := by rintro rfl; simp at i
  have := Complex.arg_neg_iff.2 i; have := Complex.arg_nonneg_iff.2 z.le; have := y.neg_pi_lt_arg; have := ζ.arg_le_pi
  rw [Complex.arg_mul n m ⟨by linarith, by linarith⟩, div_mul_cancel_left₀ n]
  exact ⟨mul_ne_zero n m, by simpa [m], by linarith, by linarith⟩

variable [Fintype I]

theorem rising_block {τ : I → ℂ} {ζ : ℂ} {a : I → ℝ} (h : ∀ k, 0 ≤ (τ k).im ∧ τ k ≠ 0 ∧ τ k ≠ 1 ∧ 0 ≤ a k) (z : 0 < ζ.im) : Rising (block univ τ ζ a) := by
  have H (J S : Finset I) := arg_one_add_mul_bounds (s := ∑ k ∈ J, a k / if k ∈ S then τ k else τ k - 1) z <| by
    rw [Complex.im_sum]; refine sum_nonpos fun k _ => ?_
    simpa [Complex.div_im, apply_ite Complex.im] using div_nonneg (mul_nonneg (h k).2.2.2 (h k).1) (Complex.normSq_nonneg _)
  refine ⟨.block (fun k _ => h k) z, fun S => ?_, fun S k m => ?_⟩
  · simp only [block, subset_univ, ite_true]
    exact mul_pos (norm_pos_iff.2 (H _ S).1) (prod_pos fun k _ => by split <;> simp [sub_eq_zero, h k])
  have e {R : Type} [AddCommMonoid R] (f : I → (p : Prop) → [Decidable p] → R) : ∑ l ∈ {k}ᶜ, f l (l ∈ insert k S) = ∑ l ∈ {k}ᶜ, f l (l ∈ S) :=
    sum_congr rfl (by simp +contextual)
  have p := H univ (insert k S); have q := H univ S; obtain ⟨n, r, -⟩ := H {k}ᶜ S
  simp only [block, Fintype.sum_eq_add_sum_compl k, e fun l p _ => a l / if p then τ l else τ l - 1,
    e fun l p _ => (if p then τ l else τ l - 1).arg - if p then 0 else π, mem_insert_self, m, ite_true, ite_false] at p q ⊢
  generalize (∑ l ∈ {k}ᶜ, a l / if l ∈ S then τ l else τ l - 1) = s at *
  obtain ⟨i, n₀, n₁, o⟩ := h k
  rw [← sub_ne_zero] at n₁
  have sn (x y : ℂ) : ‖x‖ * ‖y‖ * sin (y.arg - x.arg) = x.re * y.im - x.im * y.re := by
    rw [← x.norm_mul_cos_arg, ← x.norm_mul_sin_arg, ← y.norm_mul_cos_arg, ← y.norm_mul_sin_arg, sin_sub]; ring
  have a₀ := Complex.arg_nonneg_iff.2 i; have a₁ := Complex.arg_nonneg_iff (z := τ k - 1) |>.2 (by simpa)
  have b₀ := (τ k).arg_le_pi; have b₁ := (τ k - 1).arg_le_pi
  have c := mem_Icc_of_sin (x := (τ k - 1).arg - (τ k).arg) (nonneg_of_mul_nonneg_right (by rw [sn]; simp; linarith) (by positivity))
    (by
      obtain e | e := b₀.eq_or_lt
      · rw [e, Complex.arg_eq_pi_iff.2 (by rw [Complex.arg_eq_pi_iff] at e; simp [e, e.1.trans one_pos])]; simp [pi_pos]
      · linarith) (by linarith [pi_pos])
  set x := 1 + ζ * (a k / τ k + s); set y := 1 + ζ * (a k / (τ k - 1) + s)
  refine mem_Icc_of_sin ?_ (by linarith) (by linarith [c.1])
  have : 0 ≤ sin ((y * (τ k - 1)).arg - (x * τ k).arg) := by
    refine nonneg_of_mul_nonneg_right ?_ (mul_pos (norm_pos_iff.2 (mul_ne_zero p.1 n₀)) (norm_pos_iff.2 (mul_ne_zero q.1 n₁)))
    rw [sn, show x * τ k = (1 + ζ * s) * (τ k + a k * (ζ / (1 + ζ * s))) by simp only [x]; field,
      show y * (τ k - 1) = (1 + ζ * s) * (τ k - 1 + a k * (ζ / (1 + ζ * s))) by simp only [y]; field]
    generalize ζ / (1 + ζ * s) = c at r; generalize 1 + ζ * s = d
    have : 0 ≤ (d.re ^ 2 + d.im ^ 2) * ((τ k).im + a k * c.im) := by positivity
    simp; linarith
  rw [← sin_pi_sub, ← Real.Angle.sin_coe] at this; rw [← Real.Angle.sin_coe]; convert this using 2
  simp only [Real.Angle.coe_sub, Real.Angle.coe_add, Complex.arg_mul_coe_angle p.1 n₀, Complex.arg_mul_coe_angle q.1 n₁, sub_zero]; abel

variable (w) in
def Approached : Prop := ∃ v : ℕ → Weight I, (∀ n, Rising (v n)) ∧ Converges v w

theorem Rising.approached (h : Rising w) : Approached w := ⟨fun _ => w, fun _ => h, by simp [Converges]⟩

theorem Approached.congr {w' : Weight I} (h : Approached w) (e : ∀ S, (w' S).1 = (w S).1 ∧ ((w' S).1 ≠ 0 → (w' S).2 = (w S).2)) : Approached w' :=
  h.imp fun _ h => ⟨h.1, fun S => ⟨(e S).1 ▸ (h.2 S).1, fun n => (e S).2 n ▸ (h.2 S).2 ((e S).1 ▸ n)⟩⟩

theorem tendsto_above (r : ℝ) : Tendsto (fun n : ℕ => r + 1 / (n + 1)) atTop (𝓝 r) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add r

theorem Approached.scale (h : Approached w) (k) {r : Bool → ℝ} (z : 0 ≤ r) : Approached fun S => (r (k ∈ S) * (w S).1, (w S).2) :=
  let ⟨_, a, b⟩ := h
  ⟨_, fun n => (a n).scale k (r := (r · + 1 / (n + 1))) fun b => add_pos_of_nonneg_of_pos (z b) (by positivity),
    fun S => ⟨(tendsto_above _).mul (b S).1, fun n => (b S).2 (right_ne_zero_of_mul n)⟩⟩

theorem Approached.face (h : Approached w) (T J : Finset I) : Approached fun S => (if ∀ k ∈ J, k ∈ S ↔ k ∈ T then 2 ^ #J * (w S).1 else 0, (w S).2) := by
  induction J using Finset.induction with
  | empty => simpa
  | insert k J m H =>
    refine (H.scale k (r := fun b => if b ↔ k ∈ T then 2 else 0) fun b => by dsimp; positivity).congr fun S => ⟨?_, fun _ => rfl⟩
    simp only [forall_mem_insert, card_insert_of_notMem m, decide_eq_true_eq, ite_and]; split_ifs <;> ring

theorem Approached.turn (h : Approached w) {r : ℝ} (z : 0 ≤ r) (ψ) : Approached (w.turn r ψ) :=
  let ⟨_, a, b⟩ := h
  ⟨_, fun n => (a n).turn (r := r + 1 / (n + 1)) (by positivity) ψ, fun S => ⟨(tendsto_above _).mul (b S).1, fun n => ((b S).2 (right_ne_zero_of_mul n)).add_const ψ⟩⟩

theorem approached (h : w.IsStable) : Approached w := by
  have half (p : Prop) [Decidable p] : ‖if p then (2⁻¹ : ℂ) else 2⁻¹ - 1‖ = 2⁻¹ ∧ (if p then (2⁻¹ : ℂ) else 2⁻¹ - 1).arg = if p then 0 else π := by
    split <;> norm_num [Complex.arg_eq_zero_iff, Complex.arg_eq_pi_iff]
  induction h with
  | single T =>
    refine ((rising_block (τ := fun _ => 2⁻¹) (ζ := .I) (a := 0) (by norm_num) one_pos).approached.face T univ).congr fun S => ?_
    simp [block, single, half, Finset.ext_iff]
  | @block J τ ζ a h z =>
    refine ((rising_block (τ := J.piecewise τ fun _ => 2⁻¹) (a := J.piecewise a 0) (fun k => by by_cases m : k ∈ J <;> simp [m, h k]) z).approached.face ∅ Jᶜ).congr fun S => ?_
    have e : (∀ k ∈ Jᶜ, k ∈ S ↔ k ∈ (∅ : Finset I)) ↔ S ⊆ J := by simp; grind
    have p {R : Type} (f g : I → R) (k) (m : k ∈ Jᶜ) := J.piecewise_eq_of_notMem f g (mem_compl.1 m)
    simp +contextual only [e, block, ← sum_add_sum_compl J, ← prod_mul_prod_compl J, piecewise_eq_of_mem, p, half]
    simp; split <;> field
  | turn ψ _ z h => exact h.turn z ψ
  | scale k _ z h => exact h.scale k z
  | mul J _ _ h k =>
    obtain ⟨_, a, b⟩ := h; obtain ⟨_, c, d⟩ := k
    exact ⟨_, fun n => (a n).mul (c n) J, fun S => ⟨(b _).1.mul (d _).1, fun n => ((b _).2 (left_ne_zero_of_mul n)).add ((d _).2 (right_ne_zero_of_mul n))⟩⟩
  | @stretch w ν _ z h =>
    obtain ⟨v, a, b⟩ := h
    refine ⟨_, fun n => (a n).stretch z, fun S => ⟨?_, fun n => ((continuous_stretch z).tendsto _).comp ((b S).2 (left_ne_zero_of_mul n))⟩⟩
    by_cases e : (w S).1 = 0
    · simp only [stretch, e, zero_mul]
      refine (e ▸ (b S).1).zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨1 + ‖ν‖ * 1, fun n => ?_⟩)
      grw [Function.comp, norm_norm, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, norm_add_le, norm_mul, Complex.norm_real,
        Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_cos_le_one, abs_sin_le_one]
    · exact (b S).1.mul ((Continuous.tendsto (f := fun x : ℝ => ‖(cos x + ν * sin x) * Complex.exp (-x * .I)‖) (by fun_prop) _).comp ((b S).2 e))
  | @limit w v _ t h =>
    have k (n : ℕ) : ∃ u, Rising u ∧ ∀ S, dist (u S).1 (v n S).1 < 1 / (n + 1) ∧ ((v n S).1 ≠ 0 → dist (u S).2 (v n S).2 < 1 / (n + 1)) := by
      obtain ⟨u, a, b⟩ := h n
      have z : (0 : ℝ) < 1 / (n + 1) := by positivity
      obtain ⟨m, c⟩ := (eventually_all.2 fun S => (Metric.tendsto_nhds.1 (b S).1 _ z).and
        (eventually_imp_distrib_left.2 fun e => Metric.tendsto_nhds.1 ((b S).2 e) _ z)).exists
      exact ⟨_, a m, c⟩
    choose u a b using k
    exact ⟨u, a, fun S => ⟨(t S).1.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa [dist_comm] using (b n S).1.le) tendsto_one_div_add_atTop_nhds_zero_nat),
      fun e => ((t S).2 e).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
        (((t S).1.eventually_ne e).mono fun n e => by simpa [dist_comm] using ((b n S).2 e).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩⟩

end SteinbergForms.Descent.Kernel
