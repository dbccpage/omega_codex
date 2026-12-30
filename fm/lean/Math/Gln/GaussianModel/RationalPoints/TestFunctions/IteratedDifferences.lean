import Gln.GaussianModel.RationalPoints.TestFunctions.DistanceFromIdentity

noncomputable section
namespace GaussianFoundations.Points.Tests
open Filter Topology MeasureTheory Set
open Zeros (URep)
open scoped ContDiff Matrix.Norms.Frobenius
variable {Z : Flow} {α : Type*} {n m : ℕ} {f g v w : Z → ℝ} {c : ℝ}

namespace Below

theorem le (h : Below n f w) (x) : |f x| ≤ w x := by cases n; exacts [h x, h.1 x]

theorem nonneg (h : Below n f w) (x) : 0 ≤ w x := (abs_nonneg _).trans (h.le x)

theorem mono (h : Below n f v) (l : ∀ x, v x ≤ w x) : Below n f w := by
  induction n generalizing f v w with
  | zero => exact fun x => (h x).trans (l x)
  | succ n ih => exact ⟨fun x => (h.1 x).trans (l x), fun z p => ih (h.2 z p) fun x => mul_le_mul_of_nonneg_left (l x) (size_nonneg z)⟩

protected theorem congr (h : Below n f v) (e : ∀ x, g x = f x) (l : ∀ x, v x ≤ w x) : Below n g w := funext e ▸ h.mono l

theorem pred (h : Below (n + 1) f w) : Below n f w := by
  induction n generalizing f w with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, fun z p => ih (h.2 z p)⟩

protected theorem zero : Below n (0 : Z → ℝ) 0 := by
  induction n with
  | zero => simp [Below]
  | succ n ih => exact ⟨by simp, fun z _ => ih.congr (by simp [diff]) (by simp)⟩

protected theorem add (h : Below n f v) (k : Below n g w) : Below n (f + g) (v + w) := by
  have b x := (abs_add_le _ _).trans (add_le_add (h.le x) (k.le x))
  induction n generalizing f g v w with
  | zero => exact b
  | succ n ih =>
    exact ⟨b, fun z p => (ih (h.2 z p) (k.2 z p) fun x => (abs_add_le _ _).trans (add_le_add ((h.2 z p).le x) ((k.2 z p).le x))).congr
      (fun x => by simp [diff]; ring) (by simp [mul_add])⟩

protected theorem smul (h : Below n f w) (c : ℝ) : Below n (c • f) (|c| • w) := by
  have b {n f w} (h : Below (Z := Z) n f w) (x) : |c * f x| ≤ |c| * w x := by grw [abs_mul, h.le x]
  induction n generalizing f w with
  | zero => exact b h
  | succ n ih => exact ⟨b h, fun z p => (ih (h.2 z p)).congr (by simp [diff, mul_sub]) (by simp [mul_left_comm])⟩

protected theorem neg (h : Below n f w) : Below n (-f) w := by simpa using h.smul (-1)

protected theorem sub (h : Below n f v) (k : Below n g w) : Below n (f - g) (v + w) := h.add k.neg

protected theorem sum {s : Finset α} {F W : α → Z → ℝ} (h : ∀ i ∈ s, Below n (F i) (W i)) : Below n (∑ i ∈ s, F i) (∑ i ∈ s, W i) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i (by simp)).add (ih fun j m => h j (by simp [m]))

protected theorem const (c : ℝ) : Below n (fun _ : Z => c) fun _ => |c| := by
  cases n
  · exact fun _ => le_rfl
  · exact ⟨fun _ => le_rfl, fun z _ => Below.zero.congr (by simp [diff]) fun _ => mul_nonneg (size_nonneg z) (abs_nonneg c)⟩

theorem right (h : Below n f w) (y : Z) : Below n (fun x => f (x * y)) fun x => w (x * y) := by
  induction n generalizing f w with
  | zero => exact fun _ => h _
  | succ n ih => exact ⟨fun _ => h.1 _, fun z p => (ih (h.2 z p)).congr (by simp [diff, mul_assoc]) fun _ => le_rfl⟩

theorem sub_right (h : Below (n + 1) f w) {y : Z} (p : |Z.pos y| ≤ 1) : Below n (fun x => f (x * y) - f x) (size y • w) := by
  have b {n f w} (h : Below (Z := Z) (n + 1) f w) (x) : |f (x * y) - f x| ≤ size y * w x := by
    simpa [diff] using (h.2 (x * y * x⁻¹) (by simpa)).le x
  induction n generalizing f w with
  | zero => exact b h
  | succ n ih => exact ⟨b h, fun z q => (ih (h.2 z q)).congr (fun x => by simp [diff, mul_assoc]; ring) (by simp [mul_left_comm])⟩

protected theorem inv (h : Below n f w) : Below n (fun x => f x⁻¹) fun x => w x⁻¹ := by
  induction n generalizing f w with
  | zero => exact fun _ => h _
  | succ n ih => exact ⟨fun _ => h.1 _, fun z p => (ih (h.sub_right (y := z⁻¹) (by simpa))).congr (by simp [diff]) (by simp)⟩

theorem left (h : Below n f w) (y : Z) : Below n (fun x => f (y * x)) fun x => w (y * x) := by simpa using (h.inv.right y⁻¹).inv

protected theorem mul (h : Below n f v) (k : Below n g w) (c0 : 0 ≤ c) (s : ∀ z x, |Z.pos z| ≤ 1 → w (z * x) ≤ c * w x) :
    Below n (f * g) ((1 + c) ^ n • (v * w)) := by
  have b {n f g v w} (h : Below (Z := Z) n f v) (k : Below n g w) (x) : |f x * g x| ≤ (1 + c) ^ n * (v x * w x) :=
    (norm_mul_le_of_le (a₁ := f x) (h.le x) (k.le x)).trans
      (le_mul_of_one_le_left (mul_nonneg (h.nonneg x) (k.nonneg x)) (one_le_pow₀ (by linarith)))
  induction n generalizing f g v w with
  | zero => exact b h k
  | succ n ih =>
    refine ⟨b h k, fun z p => ((ih (h.2 z p) ((k.pred.left z).mono (w := c • w) (s z · p)) fun y x q => ?_).add
      (ih h.pred (k.2 z p) fun y x q => ?_)).congr (fun x => by simp [diff]; ring) fun x => le_of_eq (by simp; ring)⟩
    · exact mul_le_mul_of_nonneg_left (s y x q) c0
    · exact (mul_le_mul_of_nonneg_left (s y x q) (size_nonneg z)).trans_eq (mul_left_comm ..)

theorem of_tendsto {l : Filter α} [l.NeBot] {F : α → Z → ℝ} (h : ∀ᶠ i in l, Below n (F i) w) (t : ∀ x, Tendsto (F · x) l (𝓝 (f x))) :
    Below n f w := by
  induction n generalizing F f w with
  | zero => exact fun x => le_of_tendsto (t x).abs (h.mono fun _ h => h x)
  | succ n ih => exact ⟨fun x => le_of_tendsto (t x).abs (h.mono fun _ h => h.1 x), fun z p => ih (h.mono fun _ h => h.2 z p) fun x => (t _).sub (t _)⟩

protected theorem integral [MeasurableSpace α] {μ : Measure α} {F W : α → Z → ℝ} (h : ∀ᵐ y ∂μ, Below n (F y) (W y))
    (m : ∀ x, AEStronglyMeasurable (F · x) μ) (i : ∀ x, Integrable (W · x) μ) : Below n (fun x => ∫ y, F y x ∂μ) fun x => ∫ y, W y x ∂μ := by
  induction n generalizing F W with
  | zero => exact fun x => norm_integral_le_of_norm_le (f := (F · x)) (i x) (h.mono fun _ h => h x)
  | succ n ih =>
    have j x : Integrable (F · x) μ := (i x).mono' (m x) (h.mono fun _ h => h.1 x)
    exact ⟨fun x => norm_integral_le_of_norm_le (f := (F · x)) (i x) (h.mono fun _ h => h.1 x), fun z p =>
      (ih (h.mono fun _ h => h.2 z p) (fun x => (m _).sub (m x)) fun x => (i x).const_mul _).congr
        (fun x => (integral_sub (j _) (j x)).symm) fun x => (integral_const_mul ..).le⟩

protected theorem continuous (h : Below (n + 1) f w) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have t : Tendsto (fun y => size (y * x⁻¹)) (𝓝 x) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((t.eventually_le_const one_pos).mono fun y l => ?_) (by simpa using t.mul_const (w x))
  simpa [diff] using (h.2 _ ((abs_pos_le_size _).trans l)).le x

end Below

theorem below_pos {φ v : ℝ → ℝ} (d : ContDiff ℝ ∞ φ) (h : ∀ j ≤ n, ∀ x y : ℝ, |y - x| ≤ n → |iteratedDeriv j φ y| ≤ v x) :
    Below n (fun z => φ (Z.pos z)) fun z => v (Z.pos z) := by
  induction n generalizing φ v with
  | zero => exact fun x => by simpa using h 0 le_rfl (Z.pos x) (Z.pos x)
  | succ n ih =>
    refine ⟨fun x => by simpa using h 0 (Nat.zero_le _) (Z.pos x) (Z.pos x) (by rw [sub_self, abs_zero]; positivity), fun z p => ?_⟩
    have d' : ContDiff ℝ ∞ fun x => φ (Z.pos z + x) := by fun_prop
    refine (ih (v := fun x => size z * v x) (d'.sub d) fun j l x y q => ?_).congr (by simp [diff]) fun _ => le_rfl
    rw [iteratedDeriv_fun_sub (d'.of_le (mod_cast le_top)).contDiffAt (d.of_le (mod_cast le_top)).contDiffAt, iteratedDeriv_comp_const_add]
    have b u (m : u ∈ Metric.closedBall y 1) : ‖deriv (iteratedDeriv j φ) u‖ ≤ v x := by
      rw [← iteratedDeriv_succ]
      exact h _ (by omega) x u (by push_cast; linarith [abs_sub_le u y x, show |u - y| ≤ 1 from m])
    have := (convex_closedBall y 1).norm_image_sub_le_of_norm_deriv_le (x := y) (y := Z.pos z + y)
      (fun u _ => d.differentiable_iteratedDeriv j (mod_cast ENat.natCast_lt_top j) u) b (by simp) (by simpa)
    rw [add_sub_cancel_right, mul_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (abs_pos_le_size z) ((norm_nonneg _).trans (b y (by simp))))

theorem below_exp (n : ℕ) {a : ℝ} (h : |a| ≤ 1) : Below n (fun z => Real.exp (a * Z.pos z)) fun z => Real.exp n * Real.exp (a * Z.pos z) := by
  refine below_pos (φ := fun x => Real.exp (a * x)) (v := fun x => Real.exp n * Real.exp (a * x)) (by fun_prop) fun j _ x y l => ?_
  grw [iteratedDeriv_exp_const_mul, abs_mul, abs_pow, h, one_pow, one_mul, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]
  linarith [(le_abs_self _).trans (norm_mul_le_of_le (a₁ := a) (a₂ := y - x) h l)]

theorem exists_below_exp (n : ℕ) : ∃ C ≥ 0, ∀ {a : ℝ} {f w : Z → ℝ}, |a| ≤ 1 → Below n f w →
    Below n (fun z => Real.exp (a * Z.pos z) * f z) fun z => C * (Real.exp (a * Z.pos z) * w z) := by
  refine ⟨(1 + Real.exp 1) ^ n * Real.exp n, by positivity, fun {a f w} l h =>
    (h.mul (below_exp n l) (Real.exp_nonneg 1) fun z x p => ?_).congr (fun _ => mul_comm ..) fun x => le_of_eq (by simp; ring)⟩
  simp only [← Real.exp_add, Real.exp_le_exp, Z.pos_mul]
  linarith [(le_abs_self _).trans (norm_mul_le_of_le (a₁ := a) (a₂ := Z.pos z) l p)]

theorem exists_below_compact {φ : ℝ → ℝ} (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (n : ℕ) :
    ∃ C ≥ 0, Below n (fun z => φ (Z.pos z)) fun z => C * Real.exp (-(2 * |Z.pos z|)) := by
  have b (j) : ∀ᶠ C in atTop, ∀ y, |iteratedDeriv j φ y| * Real.exp (2 * (|y| + n)) ≤ C := by
    have c := d.continuous_iteratedDeriv j (mod_cast le_top)
    have s : HasCompactSupport (iteratedDeriv j φ) := by clear c; induction j with
      | zero => simpa
      | succ j ih => simpa [iteratedDeriv_succ] using ih.deriv
    obtain ⟨C, h⟩ := (s.abs.mul_right (f' := fun y => Real.exp (2 * (|y| + n)))).exists_bound_of_continuous (c.abs.mul (by fun_prop))
    exact (eventually_ge_atTop C).mono fun _ l y => ((le_abs_self _).trans (h y)).trans l
  obtain ⟨C, p, h⟩ := ((eventually_ge_atTop 0).and ((finite_le_nat n).eventually_all.2 fun j _ => b j)).exists
  refine ⟨C, p, below_pos (v := fun x => C * Real.exp (-(2 * |x|))) d fun j l x y q => ?_⟩
  rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _)]
  exact le_trans (by gcongr; linarith [abs_sub_abs_le_abs_sub x y, abs_sub_comm x y]) (h j l y)

theorem exists_below_poly (lie : Z.Lie) {p : Z → ℂ} (m : p ∈ Zeros.polys Z) (n : ℕ) : ∃ C, Below n (fun z => (p z).re) fun _ => C := by
  obtain ⟨σ, M, rfl⟩ := m
  obtain ⟨C, c, h⟩ := exists_norm_le lie σ
  use (1 + C) ^ n * (‖M‖ * ‖(1 : Matrix σ.ι σ.ι ℂ)‖)
  have b (n M z) : |(σ.coeff M z).re| ≤ (1 + C) ^ n * (‖M‖ * ‖(1 : Matrix σ.ι σ.ι ℂ)‖) := by
    grw [Complex.abs_re_le_norm, URep.coeff, Zeros.norm_trace_mul_le, ← σ.norm_hom_mul z 1, mul_one]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  induction n generalizing M with
  | zero => exact b 0 M
  | succ n ih =>
    refine ⟨b _ M, fun z _ => (ih (M * (σ.hom z - 1))).congr (by simp [diff, URep.coeff, mul_sub, sub_mul, mul_assoc]) fun x => ?_⟩
    have := size_nonneg z
    grw [norm_mul_le, (h z).trans (show _ ≤ (1 + C) * size z by linarith)]
    exact le_of_eq (by simp; ring)

theorem exists_below_comp {Φ : ℝ → ℝ} (d : ContDiff ℝ ∞ Φ) (n : ℕ) (C : ℝ) :
    ∃ C', ∀ f : Z → ℝ, Below n f (fun _ => C) → Below n (Φ ∘ f) fun _ => C' := by
  have b {Φ : ℝ → ℝ} (d : ContDiff ℝ ∞ Φ) := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn d.continuous.continuousOn
  induction n generalizing Φ with
  | zero => exact (b d).imp fun _ h f l x => h _ (abs_le.1 (l x))
  | succ n ih =>
    obtain ⟨A, a⟩ := b d
    obtain ⟨d, d'⟩ := contDiff_infty_iff_deriv.1 d
    obtain ⟨B, ih⟩ := ih d'
    have c := d'.continuous
    refine ⟨max A (2 ^ n * (C * B)), fun f h => ⟨fun x => le_max_of_le_left (a _ (abs_le.1 (h.1 x))), fun z p => ?_⟩⟩
    have := Below.integral (n := n) (μ := volume.restrict (Ioc (0 : ℝ) 1)) (F := fun t x => deriv Φ (f x + t * diff z f x)) (W := fun _ _ => B)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t m => ih _ (((h.pred.smul (1 - t)).add ((h.pred.left z).smul t)).congr
        (fun x => by simp [diff]; ring) fun x => by simp [abs_of_pos m.1, abs_of_nonneg (sub_nonneg.2 m.2), sub_mul]))
      (fun x => by fun_prop) fun _ => integrable_const _
    refine ((h.2 z p).mul this zero_le_one (by simp)).congr (fun x => ?_) fun x => ?_
    · rw [Pi.mul_apply, ← intervalIntegral.integral_of_le zero_le_one]
      simpa [diff] using (intervalIntegral.integral_unitInterval_deriv_eq_sub (f := Φ) (f' := deriv Φ) (z₀ := f x) (z₁ := diff z f x)
        (by fun_prop) fun _ _ => (d _).hasDerivAt).symm
    · exact le_trans (le_of_eq (by simp; ring)) (mul_le_mul_of_nonneg_left (le_max_right ..) (size_nonneg z))

end GaussianFoundations.Points.Tests
