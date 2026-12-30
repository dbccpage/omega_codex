import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
open Finset
variable {T s : ℝ} {a h c : Bool → ℝ}

def form (T : ℝ) (a h c : Bool → ℝ) : ℝ :=
  (8 * T) ^ 3 * ∑ f, (5 * T + c f) - (8 * T) ^ 2 * (∏ f, (5 * T + c f) + ∏ f, (T + a f)) +
    ∏ f, (8 * T * (T + a f) - ((T + a f) * (5 * T + c f) - (2 * T + h f) ^ 2))

theorem exists_lipschitz : ∃ C ≥ (0 : ℝ), ∀ {T δ : ℝ} (v w : Fin 3 → Bool → ℝ), 0 < T → δ ≤ T → (∀ k f, |v k f| ≤ T) → (∀ k f, |w k f - v k f| ≤ δ) →
    form T (v 0) (v 1) (v 2) ≤ form T (w 0) (w 1) (w 2) + C * T ^ 3 * δ := by
  let F (v : Fin 3 → Bool → ℝ) := form 1 (v 0) (v 1) (v 2)
  have : ContDiff ℝ 1 F := by simp only [F, form, Fintype.sum_bool, Fintype.prod_bool]; fun_prop
  obtain ⟨C, hC⟩ := this.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 2)
  refine ⟨C, C.2, fun {T δ} v w hT hδ hv hw => ?_⟩
  have scale (v : Fin 3 → Bool → ℝ) : form T (v 0) (v 1) (v 2) = T ^ 4 * F (T⁻¹ • v) := by
    simp only [F, form, Fintype.sum_bool, Fintype.prod_bool, Pi.smul_apply, smul_eq_mul]; field_simp
  have norm {v : Fin 3 → Bool → ℝ} {r} (l : ∀ k f, |v k f| ≤ r) : ‖T⁻¹ • v‖ ≤ r / T := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_eq_div]
    gcongr
    exact (pi_norm_le_iff_of_nonempty _).2 fun k => (pi_norm_le_iff_of_nonempty _).2 (l k)
  have mem {v : Fin 3 → Bool → ℝ} (l : ∀ k f, |v k f| ≤ 2 * T) : T⁻¹ • v ∈ Metric.closedBall 0 2 := by simpa [hT.ne'] using norm l
  have := hC.dist_le_mul _ (mem (v := w) fun k f => by linarith [hv k f, hw k f, abs_sub_abs_le_abs_sub (w k f) (v k f)])
    _ (mem (v := v) fun k f => by linarith [hv k f])
  rw [Real.dist_eq, dist_eq_norm, ← smul_sub] at this
  have := (abs_le.1 (this.trans (mul_le_mul_of_nonneg_left (norm (v := w - v) hw) C.coe_nonneg))).1
  rw [scale, scale]
  calc _ ≤ T ^ 4 * (F (T⁻¹ • w) + C * (δ / T)) := by gcongr; linarith
    _ = _ := by field_simp

variable {ι : Type} [Fintype ι] (e : Bool ↪ ι) {g : Bool → Matrix ι ι ℝ}

def taylor (T : ℝ) (g : Bool → Matrix ι ι ℝ) : ℝ :=
  3505 * T ^ 4 + T ^ 3 * ∑ f, (185 * g f (e !f) (e !f) - 43 * g f (e f) (e f) + 28 * g f (e true) (e false)) + T ^ 2 * bellForm e g

def cubic (T : ℝ) (g : Bool → Matrix ι ι ℝ) : ℝ := min (size g ^ 3 / T) (size g ^ 2)

theorem abs_entry_le (g : Bool → Matrix ι ι ℝ) (f j k) : |g f j k| ≤ size g := by
  simp only [size, ← Fintype.sum_prod_type']
  exact single_le_sum (f := fun p : Bool × ι × ι => |g p.1 p.2.1 p.2.2|) (fun _ _ => abs_nonneg _) (mem_univ (f, j, k))

theorem zero_le_size (g : Bool → Matrix ι ι ℝ) : 0 ≤ size g := by unfold size; positivity

theorem cubic_nonneg (hT : 0 < T) (g : Bool → Matrix ι ι ℝ) : 0 ≤ cubic T g := by have := zero_le_size g; unfold cubic; positivity

theorem mul_between {x y r t : ℝ} (p : |x| ≤ r) (q : |y| ≤ t) : -(r * t) ≤ x * y ∧ x * y ≤ r * t := by
  rw [← abs_le, abs_mul]; exact mul_le_mul p q (abs_nonneg _) ((abs_nonneg _).trans p)

theorem abs_linear_le (g : Bool → Matrix ι ι ℝ) (f) : |3 * g f (e f) (e f) - g f (e !f) (e !f) + 4 * g f (e true) (e false)| ≤ 8 * size g := by
  have l (j k) := abs_le.1 (abs_entry_le g f (e j) (e k))
  exact abs_le.2 (by constructor <;> linarith [l f f, l (!f) !f, l true false])

theorem abs_quadratic_le (g : Bool → Matrix ι ι ℝ) (f) : |g f (e true) (e false) ^ 2 - g f (e f) (e f) * g f (e !f) (e !f)| ≤ 2 * size g ^ 2 := by
  have l (j k) := abs_entry_le g f (e j) (e k)
  exact abs_le.2 (by constructor <;> linarith [mul_between (l f f) (l (!f) !f), mul_between (l true false) (l true false)])

theorem near_taylor (hT : 0 < T) (good : size g ≤ T / 100) : |poly e T g - taylor e T g| ≤ 10 ^ 10 * T ^ 2 * cubic T g := by
  have p := zero_le_size g
  have : T ^ 2 * cubic T g = T * size g ^ 3 := by
    rw [cubic, min_eq_left (by rw [div_le_iff₀ hT, pow_succ]; gcongr; linarith)]; field_simp
  have l (f f') := mul_between (abs_of_pos hT).le (abs_le.2 (mul_between (abs_linear_le e g f) (abs_quadratic_le e g f')))
  have l₁ := l true false
  have l₂ := l false true
  have l₃ := mul_between (abs_quadratic_le e g true) (abs_quadratic_le e g false)
  have l₄ := mul_le_mul_of_nonneg_left good (pow_nonneg p 3)
  have l₅ := pow_nonneg p 4
  rw [mul_assoc, this, abs_le]
  simp only [poly, taylor, bellForm, Fintype.sum_bool, Fintype.prod_bool]
  constructor <;> linarith

theorem far_taylor (hT : 0 < T) (bad : ¬size g ≤ T / 100) : (8 * T) ^ 4 + |taylor e T g| ≤ 10 ^ 10 * T ^ 2 * cubic T g := by
  have p := zero_le_size g
  have k : size g ^ 2 / 100 ≤ cubic T g :=
    le_min (by rw [le_div_iff₀ hT]; nlinarith [sq_nonneg (size g), not_le.1 bad]) (by linarith [sq_nonneg (size g)])
  have t : |T| ≤ 100 * size g := by rw [abs_of_pos hT]; linarith
  have l (f j k) := abs_entry_le g f (e j) (e k)
  have m (f j k) := mul_between t (l f j k)
  have : |taylor e T g / T ^ 2| ≤ 4 * 10 ^ 7 * size g ^ 2 := by
    rw [show taylor e T g / T ^ 2 = 3505 * T ^ 2 + T * ∑ f, (185 * g f (e !f) (e !f) - 43 * g f (e f) (e f) + 28 * g f (e true) (e false)) +
      bellForm e g by unfold taylor; field_simp, abs_le]
    simp only [bellForm, Fintype.sum_bool, Fintype.prod_bool]
    constructor <;> linarith [mul_between t t, m true true true, m true true false, m true (!true) !true, m false false false, m false true false,
      m false (!false) !false, mul_between (abs_linear_le e g true) (abs_linear_le e g false), abs_le.1 (abs_quadratic_le e g true),
      abs_le.1 (abs_quadratic_le e g false), mul_between (l true true true) (l false false false), mul_between (l true (!true) !true) (l false (!false) !false)]
  calc _ = T ^ 2 * (4096 * T ^ 2 + |taylor e T g / T ^ 2|) := by rw [abs_div, abs_sq]; field_simp; ring
    _ ≤ T ^ 2 * (10 ^ 10 * cubic T g) := by gcongr; linarith [mul_between t t, sq_nonneg (size g)]
    _ = _ := by ring

theorem guess_le (hT : 0 < T) (g : Bool → Matrix ι ι ℝ) : guess e T g ≤ taylor e T g + 10 ^ 10 * T ^ 2 * cubic T g := by
  unfold guess
  split_ifs with h
  · linarith [abs_le.1 (near_taylor e hT h)]
  · linarith [far_taylor e hT h, neg_abs_le (taylor e T g)]

omit [Fintype ι] in
theorem before_sub_after (N : Numbers ι) (T : ℝ) :
    N.before (taylor e T) - N.after (taylor e T) = T ^ 2 * (N.before (bellForm e) - N.after (bellForm e)) := by
  have (i) (x y : ℝ) : N.r i * (x * y) = x * (N.r i * y) := by ring
  simp only [Numbers.before, Numbers.after, taylor, Fintype.sum_bool, mul_add, mul_sub, this, sum_add_distrib, sum_sub_distrib, ← mul_sum, N.sum_g,
    Matrix.map_apply, ← sum_mul, N.sum_r, sum_const, card_univ, nsmul_eq_mul]
  ring
