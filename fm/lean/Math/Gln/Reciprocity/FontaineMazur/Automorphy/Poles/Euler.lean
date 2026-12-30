import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Places
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Products
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Contour

noncomputable section

open Filter Topology Real Finset

namespace FontaineMazurTheory.Automorphy.Poles

variable {K : Type} [Field K] [NumberField K] {N M : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {c : Place K → ι → ℂ}
  {θ : ℝ} {s : ℂ}

def power (v : Place K) (s : ℂ) : ℂ := Complex.exp (-s * log (RamanujanSelberg.q v))

def euler (c : Place K → ι → ℂ) (s : ℂ) : ℂ := Complex.exp (∑' v, ∑ i, -Complex.log (1 - c v i * power v s))

def factor (N : ℕ) (c : Place K → ι → ℂ) (s : ℂ) : ℂ := ∏ v ∈ above K N, ∏ i, (1 - c v i * power v s)

def twist (w : ℂ) (c : Place K → ι → ℂ) (v : Place K) (i : ι) : ℂ := power v w * c v i

def Bounded (θ : ℝ) (c : Place K → ι → ℂ) : Prop := ∀ v i, ‖c v i‖ ≤ RamanujanSelberg.q v ^ θ

variable (K ι) in
def eulerBound : ℝ := ∑' v : Place K, Fintype.card ι * (2 * RamanujanSelberg.q v ^ (-2 : ℝ))

theorem norm_power (v : Place K) (s : ℂ) : ‖power v s‖ = RamanujanSelberg.q v ^ (-s.re) := by rw [power, norm_kernel, q_rpow]

theorem power_add (v : Place K) (s w : ℂ) : power v (s + w) = power v s * power v w := by
  simp only [power, neg_add, add_mul, Complex.exp_add]

@[fun_prop] theorem differentiable_power (v : Place K) : Differentiable ℂ (power v) := by unfold power; fun_prop

@[fun_prop] theorem differentiable_factor (N : ℕ) (c : Place K → ι → ℂ) : Differentiable ℂ (factor N c) := by
  unfold factor; fun_prop

theorem euler_ne_zero (c : Place K → ι → ℂ) (s : ℂ) : euler c s ≠ 0 := Complex.exp_ne_zero _

theorem euler_twist (a : Place K → κ → ℂ) (c : Place K → ι → ℂ) (s w : ℂ) :
    euler (off N (tensor a (twist w c))) s = euler (off N (tensor a c)) (s + w) := by
  simp only [← tensor_off]
  unfold euler
  congr! 7 with v i
  simp only [tensor, twist, power_add]; ring_nf

theorem q_rpow_le (v : Place K) {x y : ℝ} (h : x ≤ y) : RamanujanSelberg.q v ^ x ≤ RamanujanSelberg.q v ^ y :=
  rpow_le_rpow_of_exponent_le (one_le_two.trans (two_le_q v)) h

theorem q_rpow_le_half (v : Place K) {σ : ℝ} (h : 1 ≤ σ) : RamanujanSelberg.q v ^ (-σ) ≤ 1 / 2 := by
  grw [q_rpow_le v (neg_le_neg h), rpow_neg_one, ← two_le_q v, one_div]

theorem logNorm_nonneg (e : Place K →₀ ℕ) : 0 ≤ logNorm e :=
  sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (log_q_pos v).le

private theorem prod_power (f : Place K → ℕ → ℂ) (s : ℂ) (e : Place K →₀ ℕ) :
    (e.prod fun v m => f v m * power v s ^ m) = e.prod f * Complex.exp (-s * logNorm e) := by
  simp only [Finsupp.prod, logNorm, Finsupp.sum, prod_mul_distrib, power, ← Complex.exp_nat_mul, ← Complex.exp_sum,
    Complex.ofReal_sum, mul_sum, Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm (-s)]

namespace Bounded

theorem of_off (h : ∀ v, ¬Divides v N → ∀ i, ‖c v i‖ ≤ RamanujanSelberg.q v ^ θ) : Bounded θ (off N c) := fun v i => by
  by_cases k : Divides v N <;> simp [off, k, h, rpow_nonneg (q_pos v).le]

protected theorem off (h : Bounded θ c) (N : ℕ) : Bounded θ (off N c) := of_off fun v _ => h v

theorem mul (h : Bounded θ (off N c)) (M : ℕ) : Bounded θ (off (N * M) c) := off_mul c ▸ h.off M

theorem norm_le (h : Bounded θ c) {σ : ℝ} (hs : θ + σ ≤ s.re) (v : Place K) (i : ι) :
    ‖c v i * power v s‖ ≤ RamanujanSelberg.q v ^ (-σ) := by
  grw [norm_mul, h v i, norm_power, ← rpow_add (q_pos v)]
  exact q_rpow_le v (by linarith)

theorem norm_le_half (h : Bounded θ c) (hs : θ + 1 ≤ s.re) (v : Place K) (i : ι) : ‖c v i * power v s‖ ≤ 1 / 2 :=
  (h.norm_le hs v i).trans (q_rpow_le_half v le_rfl)

theorem mem_slitPlane (h : Bounded θ c) (hs : θ + 1 ≤ s.re) (v : Place K) (i : ι) :
    1 - c v i * power v s ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one (z := -_) (by rw [norm_neg]; linarith [h.norm_le_half hs v i])

theorem norm_log_le (h : Bounded θ c) {σ : ℝ} (hσ : 1 < σ) (hs : θ + σ ≤ s.re) (v : Place K) :
    ‖∑ i, -Complex.log (1 - c v i * power v s)‖ ≤ ∑ _ : ι, 3 / 2 * RamanujanSelberg.q v ^ (-σ) :=
  norm_sum_le_of_le _ fun i _ => by
    grw [norm_neg, sub_eq_add_neg, Complex.norm_log_one_add_half_le_self
      ((norm_neg _).trans_le (h.norm_le_half (by linarith) v i)), norm_neg, h.norm_le hs]

theorem summable (h : Bounded θ c) (hs : θ + 1 < s.re) : Summable fun v => ∑ i, -Complex.log (1 - c v i * power v s) :=
  have hσ : 1 < s.re - θ := by linarith
  (summable_sum fun _ _ => (summable_q hσ).mul_left _).of_norm_bounded (h.norm_log_le hσ (by simp))

theorem hasProd (h : Bounded θ c) (hs : θ + 1 < s.re) : HasProd (fun v => ∏ i, (1 - c v i * power v s)⁻¹) (euler c s) :=
  (h.summable hs).hasSum.cexp.congr_fun fun v => by
    simp only [Function.comp_apply, Complex.exp_sum, Complex.exp_neg,
      Complex.exp_log (Complex.slitPlane_ne_zero (h.mem_slitPlane hs.le v _))]

theorem hasProd_inv (h : Bounded θ c) (hs : θ + 1 < s.re) :
    HasProd (fun v => ∏ i, (1 - c v i * power v s)) (euler c s)⁻¹ := by
  simpa [HasProd] using Tendsto.inv₀ (h.hasProd hs) (euler_ne_zero c s)

theorem differentiableOn (h : Bounded θ c) : DifferentiableOn ℂ (euler c) {s | θ + 1 < s.re} := fun s hs => by
  obtain ⟨σ, h₁, h₂⟩ := _root_.exists_between (show 1 < s.re - θ from lt_sub_iff_add_lt'.2 hs)
  exact ((Complex.differentiableOn_tsum_of_summable_norm (F := fun v s => ∑ i, -Complex.log (1 - c v i * power v s))
    (summable_sum fun _ _ => (summable_q h₁).mul_left _)
    (fun v => .fun_sum fun i _ => (DifferentiableOn.clog (by fun_prop) fun (z : ℂ) (hz : θ + σ < z.re) =>
      h.mem_slitPlane (by linarith) v i).neg) (isOpen_right (θ + σ))
    fun v _ hz => h.norm_log_le h₁ (le_of_lt hz) v).differentiableAt
    ((isOpen_right _).mem_nhds (lt_sub_iff_add_lt'.1 h₂))).cexp.differentiableWithinAt

theorem euler_mul (h : Bounded θ (off N c)) (hM : 0 < M) (hs : θ + 1 < s.re) :
    euler (off (N * M) c) s = euler (off N c) s * factor M (off N c) s := by
  classical
  rw [off_mul]
  generalize off N c = c at h
  have k : HasProd (fun v => if v ∈ above K M then ∏ i, (1 - c v i * power v s) else 1) (factor M c s) := by
    rw [factor, ← prod_ite_of_true (fun _ h => h) _ fun _ => 1]
    exact hasProd_prod_of_ne_finset_one fun v hv => if_neg hv
  refine ((h.off M).hasProd hs).unique (((h.hasProd hs).mul k).congr_fun fun v => ?_)
  have := prod_ne_zero_iff (s := univ).2 fun i _ => Complex.slitPlane_ne_zero (h.mem_slitPlane hs.le v i)
  by_cases hv : Divides v M <;> simp [off, mem_above hM, hv, this]

theorem sumsTo (h : Bounded 1 c) (hs : 3 ≤ s.re) :
    SumsTo (fun e => coefficient c e * Complex.exp (-s * logNorm e)) (euler c s) (eulerBound K ι) := by
  simp only [coefficient, ← prod_power]
  exact SumsTo.finsupp (by simp) (fun v => .prod univ fun i => .geometric (h.norm_le (by linarith) v i)
    (q_rpow_le_half v one_le_two)) (fun v => by have := q_pos v; positivity)
    (((summable_q one_lt_two).mul_left _).mul_left _) (h.hasProd (by linarith))

theorem sumsTo_inv (h : Bounded 1 c) (hs : 3 ≤ s.re) :
    SumsTo (fun e => invCoefficient c e * Complex.exp (-s * logNorm e)) (euler c s)⁻¹ (eulerBound K ι) := by
  simp only [invCoefficient, ← prod_power]
  exact SumsTo.finsupp (by simp) (fun v => .prod univ fun i => .linear (h.norm_le (by linarith) v i))
    (fun v => by have := q_pos v; positivity) (((summable_q one_lt_two).mul_left _).mul_left _) (h.hasProd_inv (by linarith))

theorem dirichlet_eq (h : Bounded 1 c) (hs : 3 ≤ s.re) : dirichlet logNorm (coefficient c) s = euler c s := (h.sumsTo hs).3

theorem dirichlet_inv (h : Bounded 1 c) (hs : 3 ≤ s.re) : dirichlet logNorm (invCoefficient c) s = (euler c s)⁻¹ :=
  (h.sumsTo_inv hs).3

theorem absSumLEExp_coefficient (h : Bounded 1 c) : AbsSumLEExp logNorm (coefficient c) (eulerBound K ι) 3 := by
  obtain ⟨h₁, h₂, -⟩ := h.sumsTo (s := 3) le_rfl
  simp only [norm_mul, norm_kernel] at h₁ h₂
  exact ⟨logNorm_nonneg, h₁, h₂⟩

theorem absSumLEExp_invCoefficient (h : Bounded 1 c) : AbsSumLEExp logNorm (invCoefficient c) (eulerBound K ι) 3 := by
  obtain ⟨h₁, h₂, -⟩ := h.sumsTo_inv (s := 3) le_rfl
  simp only [norm_mul, norm_kernel] at h₁ h₂
  exact ⟨logNorm_nonneg, h₁, h₂⟩

theorem log_norm_le (h : Bounded 0 c) {σ S : ℝ} (hσ : 1 < σ) {f : Place K → ℝ} (hf : ∀ v, (∑ i, c v i).re ≤ f v)
    (sum : HasSum (fun v => f v * RamanujanSelberg.q v ^ (-σ)) S) : log ‖euler c σ‖ ≤ S + eulerBound K ι := by
  rw [euler, Complex.norm_exp, log_exp]
  refine hasSum_le (fun v => ?_) (Complex.hasSum_re (h.summable (s := σ) (by simpa)).hasSum)
    (sum.add (((summable_q one_lt_two).mul_left _).mul_left _).hasSum)
  have := q_pos v
  grw [← hf v, ← nsmul_eq_mul, ← card_univ, ← sum_const, Complex.re_sum, Complex.re_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h₁ := h.norm_le (s := σ) (σ := 1) (by simpa using hσ.le) v i
  have h₂ := h₁.trans (q_rpow_le_half v le_rfl)
  have re : (c v i).re * RamanujanSelberg.q v ^ (-σ) = (c v i * power v σ).re := by
    rw [← Complex.re_mul_ofReal, q_rpow, power]; simp
  rw [re, show (-2 : ℝ) = -1 * (2 : ℕ) by norm_num, rpow_mul_natCast this.le]
  generalize c v i * power v σ = x at h₁ h₂
  have k := (Complex.abs_re_le_norm _).trans (Complex.norm_log_one_add_sub_self_le (z := -x) (by rw [norm_neg]; linarith))
  grw [norm_neg, show (1 - ‖x‖)⁻¹ ≤ 4 by rw [inv_le_comm₀] <;> linarith, h₁, ← sub_eq_add_neg] at k
  simp only [Complex.sub_re, Complex.neg_re] at k ⊢
  linarith [(abs_le.1 k).1]

end Bounded

theorem finite_logNorm (x : ℝ) : {e : Place K →₀ ℕ | logNorm e ≤ x}.Finite := by
  have h : Bounded 1 fun (_ : Place K) (_ : Unit) => 1 := fun v _ => by simpa using one_le_two.trans (two_le_q v)
  refine Set.Finite.subset (h.absSumLEExp_coefficient.2.tendsto_cofinite_zero.eventually_lt_const (exp_pos (-3 * x))) fun e he => ?_
  simpa [coefficient] using he

theorem HalfLineExponentialBound.finsum_eq {r M σ : ℝ} {g : ℝ → ℂ} (h : HalfLineExponentialBound r M σ g) (f : (Place K →₀ ℕ) → ℂ) (x : ℝ) :
    ∑ᶠ e, f e * g (x - logNorm e) = shiftSum logNorm f g x :=
  (tsum_eq_finsum ((finite_logNorm (x - r)).subset fun e he => show logNorm e ≤ x - r from
    not_lt.1 fun k => he (mul_eq_zero_of_right _ (h.2 _ (by linarith))))).symm

theorem finsum_test {α : ℝ → ℝ} (hα : Weil.IsTest α) (f : (Place K →₀ ℕ) → ℂ) (x : ℝ) :
    ∑ᶠ e, α (x - logNorm e) * f e = shiftSum logNorm f (fun t => α t) x :=
  let ⟨_, _, h⟩ := halfLineExponentialBound_of_isTest hα 0
  (finsum_congr fun _ => mul_comm ..).trans (h.finsum_eq f x)

theorem smoothSum_eq {α : ℝ → ℝ} (hα : Weil.IsTest α) (c : Place K → ι → ℂ) :
    smoothSum α c = shiftSum logNorm (coefficient c) fun t => α t :=
  funext (finsum_test hα _)

theorem unitary_tensor {a : Place K → κ → ℂ} (ha : IsUnitary a) (hc : IsUnitary c) : IsUnitary (tensor a c) := fun v i => by
  simp [tensor, ha v, hc v]

theorem bounded_of_unitary (hc : IsUnitary c) : Bounded 1 c := fun v i => by
  simpa [hc v] using one_le_two.trans (two_le_q v)

theorem one_le_norm_factor (hc : IsUnitary c) (hs : s.re ≤ -1) : 1 ≤ ‖factor M (off N c) s‖ := by
  simp only [factor, norm_prod]
  refine one_le_prod₀ fun v _ => one_le_prod₀ fun i _ => ?_
  unfold off
  split_ifs
  · simp
  grw [norm_sub_rev, ← norm_sub_norm_le, norm_mul, hc v i, norm_power, ← q_rpow_le v (le_neg.1 hs), rpow_one, norm_one]
  linarith [two_le_q v]

end FontaineMazurTheory.Automorphy.Poles
