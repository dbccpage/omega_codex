import Gln.GaussianModel.Foundations.Zeros.Margin.Density

noncomputable section
namespace GaussianFoundations.Points.Tests
open MeasureTheory Filter Topology Set Zeros.Margins
open Complex (I)
open scoped ContDiff Real
variable {Γ : Set ℝ} {F B : ℂ → ℂ} {C : ℝ}

def blaschke (γ : ℝ) (t : ℂ) : ℂ := -(4 * I * (t + 2 * I)) / ((t - γ + 4 * I) * (γ + 2 * I))

theorem blaschke_spec (γ : ℝ) {t : ℂ} (h : -2 ≤ t.im) : DifferentiableAt ℂ (blaschke γ) t ∧ (1 + blaschke γ t = 0 ↔ t = γ) ∧
    ‖1 + blaschke γ t‖ ≤ 1 ∧ ‖blaschke γ t‖ ≤ 4 * (3 + ‖t‖) ^ 2 * (1 / (1 + γ ^ 2)) := by
  have a : 1 ≤ ‖t - γ + 4 * I‖ := le_trans (by simp; linarith) (Complex.im_le_norm _)
  have b : ‖γ + 2 * I‖ ^ 2 = γ ^ 2 + 4 := by simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have n : (t - γ + 4 * I) * (γ + 2 * I) ≠ 0 := mul_ne_zero (norm_pos_iff.1 (by linarith)) (by simp [Complex.ext_iff])
  have e : 1 + blaschke γ t = (t - γ) * (γ - 2 * I) / ((t - γ + 4 * I) * (γ + 2 * I)) := by rw [blaschke, one_add_div n]; congr 1; ring
  refine ⟨.div (by fun_prop) (by fun_prop) n, ?_, ?_, ?_⟩
  · rw [e, div_eq_zero_iff, or_iff_left n, mul_eq_zero_iff_right (by simp [Complex.ext_iff]), sub_eq_zero]
  · rw [e, norm_div, div_le_one (norm_pos_iff.2 n), norm_mul, norm_mul]
    gcongr <;> refine Real.sqrt_le_sqrt ?_ <;> simp [Complex.normSq_apply]; linarith
  · have c : ‖t + 2 * I‖ ≤ ‖t‖ + 2 := norm_add_le_of_le le_rfl (by simp)
    have d : ‖γ + 2 * I‖ ≤ ‖t - γ + 4 * I‖ * (3 + ‖t‖) := calc
      _ = ‖t + 2 * I - (t - γ + 4 * I)‖ := by rw [← Complex.norm_conj]; congr 1; simp [map_ofNat]; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by nlinarith [norm_nonneg t])
    rw [blaschke, norm_div, mul_one_div, div_le_div_iff₀ (norm_pos_iff.2 n) (by positivity)]
    calc _ ≤ 4 * (3 + ‖t‖) * (‖γ + 2 * I‖ * (‖t - γ + 4 * I‖ * (3 + ‖t‖))) := by
          gcongr
          · simp; linarith
          · grw [← d]; linarith
      _ = _ := by rw [norm_mul]; ring

theorem exists_blaschke (h : Summable fun γ : Γ => 1 / (1 + γ.1 ^ 2)) : ∃ B : ℂ → ℂ, (∀ t : ℝ, B t = 0 ↔ t ∈ Γ) ∧
    ∀ t : ℂ, -1 ≤ t.im → DifferentiableAt ℂ B t ∧ ‖B t‖ ≤ 1 ∧ ‖1 - B t‖ ≤ 4 * (3 + ‖t‖) ^ 2 * ∑' γ : Γ, 1 / (1 + γ.1 ^ 2) := by
  classical
  have L (γ : Γ) {t : ℂ} (l : -1 ≤ t.im) := blaschke_spec γ (t := t) (by linarith)
  have s {t : ℂ} (l : -1 ≤ t.im) := (h.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) fun γ => (L γ l).2.2.2
  refine ⟨fun t => ∏' γ : Γ, (1 + blaschke γ t), fun t => ⟨fun e => by_contra fun n => tprod_one_add_ne_zero_of_summable
    (fun γ e => n (Complex.ofReal_injective ((L γ (t := t) (by simp)).2.1.1 e) ▸ γ.2)) (s (t := t) (by simp)) e,
    fun m => tprod_of_exists_eq_zero ⟨⟨t, m⟩, (L _ (by simp)).2.1.2 rfl⟩⟩, fun t l => ?_⟩
  have p := (multipliable_one_add_of_summable (s l)).hasProd
  have b (s : Finset Γ) : ‖∏ γ ∈ s, (1 + blaschke γ t)‖ ≤ 1 ∧ ‖1 - ∏ γ ∈ s, (1 + blaschke γ t)‖ ≤ ∑ γ ∈ s, ‖blaschke γ t‖ := by
    induction s using Finset.induction with
    | empty => simp
    | insert γ s hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      refine ⟨(norm_mul_le_of_le (L γ l).2.2.1 ih.1).trans (by simp), ?_⟩
      rw [one_add_mul, ← sub_sub]
      exact (norm_sub_le_of_le ih.2 (norm_mul_le_of_le le_rfl ih.1)).trans (by linarith)
  refine ⟨?_, le_of_tendsto' (Tendsto.norm p) fun s => (b s).1, le_of_tendsto' (Tendsto.const_sub 1 p).norm fun s => (b s).2.trans
    ((Finset.sum_le_sum fun γ _ => (L γ l).2.2.2).trans (sum_le_hasSum s (fun _ _ => by positivity) (h.hasSum.mul_left _)))⟩
  let K := {s : ℂ | -2 < s.im} ∩ {s | ‖s‖ < ‖t‖ + 1}
  have o : IsOpen K := (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have d (γ : Γ) : DifferentiableOn ℂ (blaschke γ) K := fun s m => (blaschke_spec γ m.1.out.le).1.differentiableWithinAt
  have := (h.mul_left (4 * (3 + (‖t‖ + 1)) ^ 2)).hasProdLocallyUniformlyOn_one_add o
    (.of_forall fun γ s m => (blaschke_spec γ m.1.out.le).2.2.2.trans (by gcongr; exact m.2.out.le)) fun γ => (d γ).continuousOn
  exact (TendstoLocallyUniformlyOn.differentiableOn this (.of_forall fun s => .fun_finsetProd fun γ _ => (d γ).const_add 1) o).differentiableAt
    (o.mem_nhds ⟨show -2 < t.im by linarith, by simp⟩)

theorem summable_sparse {Γ'} (h : Sparse Γ) (sub : Γ' ⊆ Γ) : Summable fun γ : Γ' => 1 / (1 + γ.1 ^ 2) :=
  let ⟨_, _, s, l⟩ := h
  (s.subtype (· ∈ Γ')).of_nonneg_of_le (fun _ => by positivity) fun γ => div_le_div_of_nonneg_right (l _ (sub γ.2)) (by positivity)

theorem exists_blaschke_tail (h : Sparse Γ) {ε : ℝ} (p : 0 < ε) : ∃ (s : Finset ℝ) (B : ℂ → ℂ), (∀ t ∈ Γ, t ∉ s → B t = 0) ∧
    DifferentiableOn ℂ B strip ∧ ∀ t ∈ strip, ‖B t‖ ≤ 1 ∧ ‖1 - B t‖ ≤ ε * (1 + t.re ^ 2) := by
  obtain ⟨s, l⟩ := summable_iff_vanishing.1 ((summable_subtype_iff_indicator (f := fun t : ℝ => 1 / (1 + t ^ 2))).1 (summable_sparse h le_rfl))
    _ (Iic_mem_nhds (show 0 < ε / 100 by positivity))
  have sum := summable_sparse h (Γ' := Γ \ s) fun _ m => m.1
  have tail : ∑' γ : ↥(Γ \ s), 1 / (1 + γ.1 ^ 2) ≤ ε / 100 := sum.tsum_le_of_sum_le fun u => by
    have := l (u.map (.subtype _)) (Finset.disjoint_left.2 fun _ m => (Finset.property_of_mem_map_subtype _ m).2)
    rw [Finset.sum_map] at this
    exact le_of_eq_of_le (Finset.sum_congr rfl fun γ _ => by simp [γ.2.1]) this
  obtain ⟨B, z, b⟩ := exists_blaschke sum
  replace b (t) (m : t ∈ strip) := b t (neg_le_of_abs_le m)
  refine ⟨s, B, fun t m n => (z t).2 ⟨m, n⟩, fun t m => (b t m).1.differentiableWithinAt, fun t m => ⟨(b t m).2.1, ?_⟩⟩
  grw [(b t m).2.2, tail, t.norm_le_abs_re_add_abs_im, show |t.im| ≤ 1 from m, ← sq_abs t.re]
  nlinarith [mul_nonneg p.le (sq_nonneg (|t.re| - 1)), mul_nonneg p.le (sq_nonneg |t.re|)]

structure Rapid (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F strip
  le (n : ℕ) : ∃ C, ∀ t ∈ strip, (1 + t.re ^ 2) ^ n * ‖F t‖ ≤ C

theorem Rapid.mul (h : Rapid F) (d : DifferentiableOn ℂ B strip) (b : ∀ t ∈ strip, ‖B t‖ ≤ C) : Rapid fun t => F t * B t :=
  ⟨h.1.mul d, fun n => let ⟨A, a⟩ := h.le n; ⟨A * C, fun t m => by
    rw [norm_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg (a t m) (b t m) (by positivity) ((norm_nonneg _).trans (b t m))⟩⟩

theorem rapid_fourier_translate {φ : ℝ → ℝ} (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (γ : ℝ) : Rapid fun t => ft φ (t - γ) := by
  refine ⟨((differentiable_fourierTransform d.continuous k).comp (by fun_prop)).differentiableOn, fun n => ?_⟩
  obtain ⟨C, _, h⟩ := fourier_rapid_decay_on_strip d k n
  refine ⟨(2 * (1 + γ ^ 2)) ^ n * C, fun t m => ?_⟩
  grw [← h (t - γ) (by simpa [strip] using m), ← mul_assoc, ← mul_pow]
  gcongr ?_ ^ n * _
  rw [Complex.sub_re, Complex.ofReal_re]; nlinarith [sq_nonneg (t.re - 2 * γ), sq_nonneg (γ * (t.re - γ))]

theorem inv_eq_zero (h : ∀ t : ℂ, -1 ≤ t.im → DifferentiableAt ℂ F t ∧ (1 + t.re ^ 2) * ‖F t‖ ≤ C) {x : ℝ} (n : x < 0) : inv F x = 0 := by
  suffices ∀ n : ℕ, ‖inv F x‖ ≤ π * C * Real.exp x ^ n by
    simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg x) (by simpa)).const_mul _) this
  have d {F : ℂ → ℂ} (h : ∀ t : ℂ, -1 ≤ t.im → DifferentiableAt ℂ F t ∧ (1 + t.re ^ 2) * ‖F t‖ ≤ C) :
      DifferentiableOn ℂ F strip ∧ ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C :=
    ⟨fun t m => (h t (neg_le_of_abs_le m)).1.differentiableWithinAt, fun t m => (h t (neg_le_of_abs_le m)).2⟩
  intro j
  induction j generalizing F with
  | zero => simpa using norm_inv_le (σ := 0) (d h).1 (d h).2 (by simp) (fun t e => (h t (by simp [e])).2) x
  | succ j ih =>
    have e : inv F x = inv (fun t => F (t + I)) x * Real.exp x := by
      rw [inv, integral_line (F := fun t => F t * Complex.exp (-(t * x * I))) (C := C * Real.exp (-x)) (σ := 1) ((d h).1.mul (by fun_prop))
        (fun t m => ?_) (by simp), inv, ← integral_mul_const]
      · congr 1; ext t
        rw [mul_assoc (F _), Complex.ofReal_exp, ← Complex.exp_add]; congr 2 <;> simp [Complex.ext_iff]
      · rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg ((d h).2 t m) (by simp [Complex.norm_exp]; nlinarith [neg_le_of_abs_le (a := t.im) m]) (by positivity) (by positivity)
    grw [e, norm_mul, ih fun t l => have := h (t + I) (by simp; linarith); ⟨differentiableAt_comp_add_const.2 this.1, by simpa using this.2⟩]
    simp [pow_succ, mul_assoc]

theorem exists_peak (h : Sparse Γ) (γ : ℝ) : ∃ F, Rapid F ∧ (∀ x < 0, inv F x = 0) ∧ ∀ t ∈ Γ, F t = if t = γ then 1 else 0 := by
  obtain ⟨B, z, b⟩ := exists_blaschke (summable_sparse h (Γ' := Γ \ {γ}) fun _ m => m.1)
  let β : ContDiffBump (2 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have sq {t : ℂ} (l : -1 ≤ t.im) : 1 + t.re ^ 2 ≤ ‖(t + 2 * I) ^ 2‖ := by simp [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  have ne {t : ℂ} (l : -1 ≤ t.im) : (t + 2 * I) ^ 2 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (sq l))
  let c := (γ + 2 * I) ^ 2 / B γ
  have g {t : ℂ} (l : -1 ≤ t.im) : DifferentiableAt ℂ (fun t => c * B t / (t + 2 * I) ^ 2) t ∧ (1 + t.re ^ 2) * ‖c * B t / (t + 2 * I) ^ 2‖ ≤ ‖c‖ :=
    ⟨((b t l).1.const_mul c).div (by fun_prop) (ne l), by grw [sq l, ← norm_mul, mul_div_cancel₀ _ (ne l), norm_mul, (b t l).2.1, mul_one]⟩
  have f {t : ℂ} (l : -1 ≤ t.im) : ‖ft (β.normed volume) t‖ ≤ Real.exp 4 := by
    refine (norm_integral_le_of_norm_le ((β.integrable_normed (μ := volume)).mul_const (Real.exp 4)) (.of_forall fun x => ?_)).trans
      (by rw [integral_mul_const, β.integral_normed, one_mul])
    by_cases e : β.normed volume x = 0
    · simp [e]
    have : |x - 2| < 2 := β.support_normed_eq.le e
    rw [norm_term, abs_of_nonneg (β.nonneg_normed x)]; rw [abs_lt] at this
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (β.nonneg_normed x)
  refine ⟨_, (rapid_fourier_translate (β.contDiff_normed (μ := volume)) β.hasCompactSupport_normed γ).mul (fun t m => (g (neg_le_of_abs_le m)).1.differentiableWithinAt)
    fun t m => (le_mul_of_one_le_left (norm_nonneg _) (by simp [sq_nonneg])).trans (g (neg_le_of_abs_le m)).2,
    fun x => inv_eq_zero (C := Real.exp 4 * ‖c‖) fun t l => ⟨.mul (((differentiable_fourierTransform β.continuous_normed β.hasCompactSupport_normed).comp
      (differentiable_id.sub_const _)) t) (g l).1, by
        grw [Pi.mul_apply, Function.comp, norm_mul, mul_left_comm, (g l).2, f (by simpa)]⟩, fun t m => ?_⟩
  split_ifs with e
  · have : B γ ≠ 0 := by simp [z]
    simp only [e, sub_self, fourierTransform_zero, β.integral_normed, c, div_mul_cancel₀ _ this, div_self (ne (t := γ) (by simp)), Complex.ofReal_one, mul_one]
  · simp [(z t).2 ⟨m, e⟩]

end GaussianFoundations.Points.Tests
