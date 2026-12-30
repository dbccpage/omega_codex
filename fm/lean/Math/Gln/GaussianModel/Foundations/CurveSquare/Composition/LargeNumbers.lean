import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology MeasureTheory
variable {T a b e ε : ℝ}

def soft (T u : ℝ) : ℝ := ‖(⟨u, T⟩ : ℂ)‖

theorem abs_le_soft (T u : ℝ) : |u| ≤ soft T u := Complex.abs_re_le_norm ⟨u, T⟩
theorem soft_sq (T u : ℝ) : soft T u ^ 2 = u ^ 2 + T ^ 2 := by rw [soft, Complex.sq_norm, Complex.normSq_mk]; ring
theorem soft_eq (T u : ℝ) : soft T u = √(u ^ 2 + T ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _

theorem soft_add_le (T u d : ℝ) : soft T (u + d) ≤ soft T u + |d| := by
  convert norm_add_le (⟨u, T⟩ : ℂ) d using 2 <;> simp [soft]; congr; simp

theorem soft_le (p : 0 < T) (u d : ℝ) : soft T (u + d) ≤ soft T u + u / soft T u * d + min (2 * |d|) (d ^ 2 / T) := by
  have l : T ≤ soft T u := Complex.im_le_norm ⟨u, T⟩
  have q := p.trans_le l
  rw [← sub_le_iff_le_add', le_min_iff]; constructor
  · have : |u / soft T u * d| ≤ |d| := by
      rw [abs_mul, abs_div, abs_of_pos q]; exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one q).2 (abs_le_soft ..))
    linarith [soft_add_le T u d, (abs_le.1 this).1]
  · refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg d) p l)
    field_simp; nlinarith [soft_sq T u, soft_sq T (u + d), sq_nonneg (soft T u - soft T (u + d)), sq_nonneg d]

section
variable {m : Measure ℝ} [IsFiniteMeasure m]

theorem integrable_soft (i : Integrable (fun x => x) m) (T u : ℝ) : Integrable (fun x => soft T (u + x)) m :=
  ((integrable_const (soft T u)).add i.abs).mono' (by simp only [soft_eq]; fun_prop) (.of_forall fun x => (norm_norm _).trans_le (soft_add_le T u x))

def Steady (T : ℝ) (m : Measure ℝ) (a ε : ℝ) : Prop := ∀ u, ∫ x, soft T (u + x) ∂m ≤ m.real .univ * (soft T (u + a) + ε)

theorem eventually_steady (i : Integrable (fun x => x) m) (p : 0 < ε) : ∀ᶠ T in atTop, Steady T m (⨍ x, x ∂m) ε := by
  obtain rfl | _ := eq_zero_or_neZero m
  · simp [Steady]
  have z := integral_sub_average m fun x => x
  generalize ⨍ x, x ∂m = a at *
  have j : Integrable (fun x => x - a) m := i.sub (integrable_const a)
  have b {T : ℝ} (p : 0 < T) : ∀ᵐ x ∂m, ‖min (2 * |x - a|) ((x - a) ^ 2 / T)‖ ≤ 2 * |x - a| :=
    .of_forall fun x => (Real.norm_of_nonneg (by positivity)).trans_le (min_le_left ..)
  have t : Tendsto (fun T => ∫ x, min (2 * |x - a|) ((x - a) ^ 2 / T) ∂m) atTop (𝓝 (∫ x, min (2 * |x - a|) 0 ∂m)) :=
    tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ => by fun_prop) ((eventually_gt_atTop 0).mono fun _ => b) (j.abs.const_mul 2)
      (.of_forall fun x => tendsto_const_nhds.min (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [t.eventually_le_const (u := m.real .univ * ε) (by simp [p]), eventually_gt_atTop 0] with T l p u
  have k := (j.abs.const_mul 2).mono' (by fun_prop) (b p)
  have k' := (integrable_const (soft T (u + a))).add (j.const_mul ((u + a) / soft T (u + a)))
  refine (integral_mono (integrable_soft i T u) (k'.add k) fun x => by simpa using soft_le p (u + a) (x - a)).trans ?_
  rw [integral_add' k' k, integral_add' (integrable_const _) (j.const_mul _), integral_const, integral_const_mul, z, smul_eq_mul]; linarith

end

section
variable {L : Lin} [World L] {X X' Y Y' W W' : L.Sub Unit}

def Near (T : ℝ) (Y' Y : L.Sub Unit) (a e : ℝ) : Prop := ∀ u, h0 Y' Y u ≤ (rk Y - rk Y') * (soft T (u + a) + e)

theorem Near.top : Near T (⊥ : L.Sub Unit) ⊤ 0 0 := fun u => by
  simpa [h0_neutral] using ⟨(le_abs_self u).trans (abs_le_soft T u), norm_nonneg _⟩

theorem Near.mono (n : Near T Y' Y a e) (l : Y' ≤ Y) (p : 0 ≤ ε) : Near T Y' Y a (e + ε) :=
  fun u => (n u).trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 (rk_mono l)))

theorem Near.adds (n : Near T Y' Y a e) (p : Adds X' X Y' Y W' W) (s : Steady T (slopes X' X) b ε) : Near T W' W (a + b) (e + ε) := fun u => by
  have i := integrable_soft (integrable_slopes p.left) T (u + a)
  rw [p.h0_eq, p.rk_eq]
  refine (integral_mono_of_nonneg (.of_forall fun _ => h0_nonneg p.right _) ((i.add (integrable_const e)).const_mul (rk Y - rk Y'))
    (.of_forall fun x => (n _).trans_eq (by simp [add_rotate x]))).trans ?_
  have := mul_le_mul_of_nonneg_left (s (u + a)) (sub_nonneg.2 (rk_mono p.right.le))
  rw [integral_const_mul, integral_add' i (integrable_const e), integral_const, smul_eq_mul, ← slopes_univ p.left, ← add_assoc u]; linarith

theorem Near.h0_le (n : Near T Y' Y a e) (q : IsSubbundlePair Y' Y) : h0 Y' Y (-|a|) ≤ (rk Y - rk Y') * (|T| + e) :=
  (h0_mono q (neg_le_neg (le_abs_self a))).trans (by simpa [soft_eq, Real.sqrt_sq_eq_abs] using n (-a))

end

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] {p : ι → ℝ} {q c c' K : ℝ} {f : (ι → ℝ) → ℝ}

def walk (p : ι → ℝ) (s : ι → M) (g : M → ℝ) (x : M) : ℝ := ∑ i, p i * g (x + s i)

theorem walk_le (s : ι → M) (p₀ : 0 ≤ p) (sum : ∑ i, p i = q) (q₀ : 0 < q) (bdd : ∀ k ≥ 0, ∑ i, k i = q → f k ≤ K) (near : ∀ᶠ k in 𝓝 p, 0 ≤ k → f k ≤ c)
    (l : c < c') : ∀ᶠ n : ℕ in atTop, ∀ g, ∀ t ≥ 0, (∀ k ≥ 0, g ((n / q) • ∑ i, k i • s i) ≤ t * f k) → (walk p s)^[n] g 0 ≤ q ^ n * t * c' := by
  classical
  obtain ⟨D, D₀, maj⟩ : ∃ D ≥ 0, ∀ k ≥ 0, ∑ i, k i = q → f k ≤ c + D * ∑ i, (k i - p i) ^ 2 := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 near
    refine ⟨|K - c| / δ ^ 2, by positivity, fun k k₀ e => ?_⟩
    obtain l | l := lt_or_ge (∑ i, (k i - p i) ^ 2) (δ ^ 2)
    · exact le_add_of_le_of_nonneg (h ((dist_pi_lt_iff hδ).2 fun i => abs_lt_of_sq_lt_sq
        ((Finset.single_le_sum (fun i _ => sq_nonneg (k i - p i)) (Finset.mem_univ i)).trans_lt l) hδ.le) k₀) (by positivity)
    · grw [← l, div_mul_cancel₀ _ (by positivity), ← le_abs_self]; linarith [bdd k k₀ e]
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (D * q ^ 2)).eventually_le_const (sub_pos.2 l)] with n n₀ l g t t₀ h
  suffices k : ∀ N : ℕ, ∀ k : ι → ℝ, 0 ≤ k → ∑ i, k i + N * (q / n) = q →
      (walk p s)^[N] g ((n / q) • ∑ i, k i • s i) ≤ q ^ N * t * (c + D * (∑ i, (k i - (1 - N / n) * p i) ^ 2 + N * (q / n) ^ 2)) by
    have := k n 0 le_rfl (by simp; field_simp)
    simp [n₀.ne'] at this
    exact this.trans (by gcongr; rw [← le_sub_iff_add_le']; exact le_of_eq_of_le (by field_simp) l)
  intro N
  induction N with
  | zero => exact fun k k₀ e => (h k k₀).trans (by simpa using mul_le_mul_of_nonneg_left (maj k k₀ (by simpa using e)) t₀)
  | succ N ih =>
    intro k k₀ e
    let d i := k i - (1 - N / n) * p i
    have one j : (walk p s)^[N] g ((n / q) • ∑ i, k i • s i + s j) ≤
        q ^ N * t * (c + D * (∑ i, d i ^ 2 + (N + 1) * (q / n) ^ 2)) + q ^ N * t * D * (2 * q / n) * d j := by
      have := ih (k + Pi.single j (q / n)) (add_nonneg k₀ (Pi.single_nonneg.2 (by positivity))) (by simp [Finset.sum_add_distrib] at e ⊢; linarith)
      have e i : ((k + Pi.single j (q / n) : ι → ℝ) i - (1 - N / n) * p i) ^ 2 = d i ^ 2 + if i = j then 2 * q / n * d j + (q / n) ^ 2 else 0 := by
        split <;> simp [d, *]; ring
      simp only [e] at this
      simp [add_smul, Finset.sum_add_distrib, smul_smul, n₀.ne', q₀.ne'] at this
      linarith
    have v : ∑ i, d i ^ 2 + 2 / n * ∑ i, p i * d i ≤ ∑ i, (k i - (1 - (N + 1) / n) * p i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by simp only [d]; linear_combination sq_nonneg (p i / n)
    rw [Function.iterate_succ_apply']
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (one j) (p₀ j)).trans ?_
    simp only [mul_add (p _), mul_left_comm (p _) _ (d _), Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum, Nat.cast_succ]
    linear_combination mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ q ^ (N + 1) * t * D)

end GaussianFoundations.Rules.Compose
