import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Gln.GaussianModel.RationalPoints.Construction.Poincare.BellInequalityConstants

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open MeasureTheory ComplexConjugate Filter Topology Complex

theorem exists_bound {X U V : Type} [NormedAddCommGroup X] [ProperSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] (G : X → U → V → ℝ) (c : Continuous fun p : X × U × V => G p.1 p.2.1 p.2.2)
    (h : ∀ z u w (l : ℝ), G z (l • u) (l ^ 2 • w) = l ^ 2 * G z u w) (R : ℝ) :
    ∃ C ≥ 0, ∀ z u w, ‖z‖ ≤ R → |G z u w| ≤ C * (1 + ‖u‖ ^ 2 + ‖w‖) := by
  obtain ⟨C, b⟩ := ((isCompact_closedBall (0 : X) R).prod (isCompact_closedBall (0 : U × V) 1)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨|C|, abs_nonneg C, fun z u w hz => ?_⟩
  obtain ⟨l, p, e⟩ : ∃ l : ℝ, 0 < l ∧ l ^ 2 = 1 + ‖u‖ ^ 2 + ‖w‖ := ⟨√(1 + ‖u‖ ^ 2 + ‖w‖), by positivity, Real.sq_sqrt (by positivity)⟩
  have := b (z, l⁻¹ • u, l⁻¹ ^ 2 • w) (by
    simp [hz, norm_smul, abs_of_pos p, inv_mul_le_iff₀, p]
    constructor <;> nlinarith [norm_nonneg w, norm_nonneg u])
  rw [h, norm_mul, norm_pow, norm_inv, Real.norm_of_nonneg p.le, inv_pow, inv_mul_le_iff₀' (by positivity), e] at this
  exact this.trans (by gcongr; exact le_abs_self C)

namespace Params
variable (t : Params) (m : ℝ) (a₁ a₂ : ℂ) (η' : ℝ) (x : Chern)

def scale (N : ℝ) : Params := ⟨N * t.a, N * t.A, N * t.s, N * t.b, N * t.φ, N * t.ℓ, N * t.q₁, N * t.q₂, N * t.v⟩

def r₁ : ℝ := -t.q₂ * x (1, 0) + (t.ℓ - t.q₁) * x (1, 1) + 2 * t.v.re * x (1, 2)
def r₂ : ℝ := x (1, 2) * x (1, 2) - x (1, 0) * x (1, 1)
def X₀ : ℝ := -t.a * t.s - m * t.φ ^ 2 - (t.a * normSq a₂ - t.s * normSq a₁ - 2 * t.φ * (conj a₁ * a₂).re) * η'
def X₁ : ℝ := (-t.s - normSq a₂ * η') * x (0, 0) + (t.a - normSq a₁ * η') * x (0, 1) + 2 * ((conj a₁ * a₂).re * η' / m - t.φ) * x (0, 2)
def X₂ : ℝ := x (0, 0) * x (0, 1) - m⁻¹ * (x (0, 2) * x (0, 2))

def f₀ : ℝ := -2 * t.s * t.A * t.ℓ * t.q₁ + t.rank * t.X₀ m a₁ a₂ η'
def f₁ : ℝ := 2 * t.A * t.ℓ * (t.q₁ * x (0, 1) - t.s * x (1, 0)) + t.rank * t.X₁ m a₁ a₂ η' x + t.X₀ m a₁ a₂ η' * t.r₁ x
def f₂ : ℝ := 2 * t.A * t.ℓ * (x (0, 1) * x (1, 0)) + t.rank * X₂ m x + t.X₁ m a₁ a₂ η' x * t.r₁ x + t.X₀ m a₁ a₂ η' * r₂ x

def linear (η : ℝ) (c : ℝ × ℝ × ℂ) : ℝ :=
  (η * (t.a * (t.q₁ - t.ℓ) - t.s * t.q₂ + 2 * t.φ * t.v.re) + c.1 * t.q₂ + c.2.1 * (t.q₁ - t.ℓ) - (c.2.2 * t.v).re) / 2

def rest (y : Chern) (ζ η : ℝ) (c : ℝ × ℝ × ℂ) : ℝ :=
  t.f₂ m a₁ a₂ η' x + (t.r₁ y + r₂ y) * X₂ m x + r₂ x * t.X₁ m a₁ a₂ η' y + (t.shift m y).linear η c - ζ * η / 4

theorem value_eq {m n : ℝ} (hm : m ≠ 0) (hn : n ≠ 0) (g : Chern) (η c) :
    ((t.scale (n ^ 2)).shift m x).value m (n * a₁) (n * a₂) η η' (n ^ 2 • c) / n ^ 4 - (n ^ 4 * t.f₀ m a₁ a₂ η' + n ^ 2 * t.f₁ m a₁ a₂ η' g) =
      t.rest m a₁ a₂ η' x ((n ^ 2)⁻¹ • x) (η / n ^ 4) η c + t.f₁ m a₁ a₂ η' (n ^ 2 • (x - g)) := by
  simp only [value, scale, shift, rest, linear, f₀, f₁, f₂, X₀, X₁, X₂, r₁, r₂, rank, normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im,
    ofReal_re, ofReal_im, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, smul_re, smul_im]
  field_simp; ring

theorem continuous_rest : Continuous fun p : (Chern × ℝ × ℝ) × Chern × ℝ × ℝ × ℝ × ℂ => t.rest m a₁ a₂ p.1.2.2 p.2.1 p.1.1 p.1.2.1 p.2.2.1 p.2.2.2 := by
  simp only [shift, rest, linear, f₂, X₀, X₁, X₂, r₁, r₂]; fun_prop

@[fun_prop] theorem continuous_f₀ : Continuous (t.f₀ m a₁ a₂) := by unfold f₀ X₀; fun_prop
@[fun_prop] theorem continuous_f₁ : Continuous fun p : ℝ × Chern => t.f₁ m a₁ a₂ p.1 p.2 := by unfold f₁ X₀ X₁ r₁; fun_prop
@[fun_prop] theorem continuous_f₂ : Continuous fun p : ℝ × Chern => t.f₂ m a₁ a₂ p.1 p.2 := by unfold f₂ X₀ X₁ X₂ r₁ r₂; fun_prop

@[fun_prop] theorem continuous_value : Continuous fun p : Chern × ℝ × ℝ × ℝ × ℝ × ℂ => (t.shift m p.1).value m a₁ a₂ p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [shift, value, rank]; fun_prop

theorem exists_f_le (s : ℝ) : ∃ C ≥ 0, ∀ η', |η'| ≤ s → ∀ (N : ℝ) (x : Chern),
    |N ^ 2 * t.f₀ m a₁ a₂ η'| + |N * t.f₁ m a₁ a₂ η' x| + |t.f₂ m a₁ a₂ η' x| ≤ C * (1 + N ^ 2 + ‖x‖ ^ 2) := by
  obtain ⟨C, p, h⟩ := exists_bound (fun η' (u : ℝ × Chern) (_ : ℝ) => |u.1 ^ 2 * t.f₀ m a₁ a₂ η'| + |u.1 * t.f₁ m a₁ a₂ η' u.2| + |t.f₂ m a₁ a₂ η' u.2|)
    (by fun_prop) (fun z u _ l => by
      rw [mul_add, mul_add, ← abs_sq l]; simp only [← abs_mul]
      congr 2 <;> [congr 1; congr 1; skip] <;> simp [f₁, f₂, X₁, X₂, r₁, r₂] <;> ring) s
  refine ⟨C, p, fun η' l N x => (le_of_abs_le (h η' (N, x) 0 l)).trans (mul_le_mul_of_nonneg_left ?_ p)⟩
  rcases le_total |N| ‖x‖ with k | k <;> simp [k, sq_nonneg]

end Params

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → Chern} {η η' : Ω → ℝ} {c : Ω → ℝ × ℝ × ℂ} {s ε m : ℝ}

theorem measurableSet_good (hg : Measurable g) (hη : Measurable η) (ε n) : MeasurableSet (good g η ε n) :=
  (measurableSet_le hg.norm measurable_const).inter (measurableSet_le hη measurable_const)

structure Variables (μ : Measure Ω) (g : Ω → Chern) (η η' : Ω → ℝ) (c : Ω → ℝ × ℝ × ℂ) (s : ℝ) : Prop where
  mg : Measurable g
  mη : Measurable η
  mη' : Measurable η'
  memLp : MemLp g 2 μ
  integrable : Integrable η μ
  coef : Integrable c μ
  bounds : ∀ᵐ ω ∂μ, 0 ≤ η ω ∧ |η' ω| ≤ s

namespace Variables
variable (h : Variables μ g η η' c s) (t : Params) (a₁ a₂ : ℂ)
include h

theorem integrable_f (m) : Integrable (fun ω => t.f₀ m a₁ a₂ (η' ω)) μ ∧ Integrable (fun ω => t.f₁ m a₁ a₂ (η' ω) (g ω)) μ ∧
    Integrable (fun ω => t.f₂ m a₁ a₂ (η' ω) (g ω)) μ := by
  obtain ⟨C, -, b⟩ := t.exists_f_le m a₁ a₂ s
  have := h.mg; have := h.mη'
  have i : Integrable (fun ω => C * (1 + 1 ^ 2 + ‖g ω‖ ^ 2)) μ := ((integrable_const _).add h.memLp.norm.integrable_sq).const_mul C
  refine ⟨?_, ?_, ?_⟩ <;> refine i.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (h.bounds.mono fun ω l => le_trans ?_ (b _ l.2 1 _)) <;>
    simp <;> grind

theorem tendsto (hm : m ≠ 0) (pos : 0 < ε) {r : ℕ → Ω → Chern} (mr : ∀ n, Measurable (r n))
    (near : ∀ n, ∀ᵐ ω ∂μ, ω ∈ good g η ε n → dist (r n ω) (g ω) ≤ 1 / n ^ 3) :
    Tendsto (fun n : ℕ => (∫ ω in good g η ε n, ((t.scale (n ^ 2)).shift m (r n ω)).value m (n * a₁) (n * a₂) (η ω) (η' ω) ((n : ℝ) ^ 2 • c ω) ∂μ) / n ^ 4 -
      (n ^ 4 * ∫ ω, t.f₀ m a₁ a₂ (η' ω) ∂μ + n ^ 2 * ∫ ω, t.f₁ m a₁ a₂ (η' ω) (g ω) ∂μ)) atTop
      (𝓝 (∫ ω, t.f₂ m a₁ a₂ (η' ω) (g ω) + t.linear (η ω) (c ω) ∂μ)) := by
  let V (n : ℕ) ω := ((t.scale (n ^ 2)).shift m (r n ω)).value m (n * a₁) (n * a₂) (η ω) (η' ω) ((n : ℝ) ^ 2 • c ω)
  let P (n : ℕ) ω := n ^ 4 * t.f₀ m a₁ a₂ (η' ω) + n ^ 2 * t.f₁ m a₁ a₂ (η' ω) (g ω)
  let F (n : ℕ) ω := (good g η ε n).indicator (V n) ω / n ^ 4 - P n ω
  obtain ⟨i₀, i₁, -⟩ := h.integrable_f t a₁ a₂ m
  have iP n : Integrable (P n) μ := (i₀.const_mul _).add (i₁.const_mul _)
  have mG := measurableSet_good h.mg h.mη ε
  have mF n : AEStronglyMeasurable (F n) μ := by
    have := ((t.scale (n ^ 2)).continuous_value m (n * a₁) (n * a₂)).comp_aestronglyMeasurable ((mr n).aestronglyMeasurable.prodMk <|
      h.mη.aestronglyMeasurable.prodMk <| h.mη'.aestronglyMeasurable.prodMk <| h.coef.1.fun_const_smul ((n : ℝ) ^ 2))
    dsimp only at this
    simp only [F, div_eq_mul_inv]
    exact ((this.indicator (mG n)).mul_const _).sub (iP n).1
  have eq {n : ℕ} (p : 1 ≤ n) {ω} (k : ω ∈ good g η ε n) : F n ω = t.rest m a₁ a₂ (η' ω) (r n ω) (((n : ℝ) ^ 2)⁻¹ • r n ω) (η ω / n ^ 4) (η ω) (c ω) +
      t.f₁ m a₁ a₂ (η' ω) ((n : ℝ) ^ 2 • (r n ω - g ω)) := by
    rw [← t.value_eq _ _ _ _ hm (by positivity)]; simp [F, k, V, P]
  have close {n : ℕ} (p : 1 ≤ n) {x y : Chern} (d : dist x y ≤ 1 / n ^ 3) : ‖(n : ℝ) ^ 2 • (x - y)‖ ≤ 1 / n ∧ dist x y ≤ 1 / n := by
    have p : (1 : ℝ) ≤ n := mod_cast p
    refine ⟨?_, d.trans (by gcongr; exact le_self_pow₀ p (by simp))⟩
    grw [norm_smul, ← dist_eq_norm, d]; apply le_of_eq; simp; field_simp
  obtain ⟨C, dom⟩ : ∃ C, ∀ n ≥ 1, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ C * (1 + ‖g ω‖ ^ 2 + ‖(η ω, c ω)‖) := by
    obtain ⟨C, p, b⟩ := t.exists_f_le m a₁ a₂ s
    obtain ⟨C', p', b'⟩ := exists_bound (fun (z : Chern × ℝ × ℝ) x (w : ℝ × ℝ × ℝ × ℂ) => t.rest m a₁ a₂ z.2.2 x z.1 z.2.1 w.1 w.2) (t.continuous_rest m a₁ a₂)
      (fun z u w l => by
        simp only [Params.rest, Params.linear, Params.f₂, Params.X₁, Params.X₂, Params.r₁, Params.r₂, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
          mul_re, smul_re, smul_im]; ring) (ε + 1 + |s|)
    refine ⟨3 * C' + 3 * C + C * (1 + ε⁻¹ ^ 2 + ε⁻¹), fun n l => ?_⟩
    have l' : (1 : ℝ) ≤ n := mod_cast l
    filter_upwards [h.bounds, near n] with ω ⟨z, k⟩ d
    have w : η ω ≤ ‖(η ω, c ω)‖ := (le_abs_self _).trans (norm_fst_le (η ω, c ω))
    have sq := sq_nonneg ‖g ω‖
    rw [add_mul]
    by_cases G : ω ∈ good g η ε n
    · obtain ⟨d₁, d₂⟩ := close l (d G)
      have one : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ l' (by positivity)
      have q : ‖r n ω‖ ≤ ‖g ω‖ + 1 := norm_le_norm_add_const_of_dist_le (d₂.trans one)
      have h₁ := b' (((n : ℝ) ^ 2)⁻¹ • r n ω, η ω / n ^ 4, η' ω) (r n ω) (η ω, c ω) (by
        refine norm_prod_le_iff.2 ⟨le_add_of_le_of_nonneg ?_ (abs_nonneg s), norm_prod_le_iff.2 ⟨?_, by simp; grind⟩⟩
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]; nlinarith [G.1]
        · rw [Real.norm_of_nonneg (by positivity)]; linarith [(div_le_iff₀ (by positivity)).2 G.2, abs_nonneg s])
      have h₂ := b _ k 1 ((n : ℝ) ^ 2 • (r n ω - g ω))
      grw [d₁, one] at h₂; grw [q] at h₁
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [eq l G, add_mul]
      refine (abs_add_le ..).trans (add_le_add (h₁.trans ?_) ?_)
      · rw [mul_comm 3, mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖g ω‖ - 1)]) p'
      · simp only [one_mul] at h₂
        nlinarith [abs_nonneg (1 ^ 2 * t.f₀ m a₁ a₂ (η' ω)), abs_nonneg (t.f₂ m a₁ a₂ (η' ω) ((n : ℝ) ^ 2 • (r n ω - g ω))), mul_nonneg p sq, mul_nonneg p (z.trans w)]
    · have big : ((n : ℝ) ^ 2) ^ 2 ≤ ε⁻¹ ^ 2 * ‖g ω‖ ^ 2 + ε⁻¹ * ‖(η ω, c ω)‖ := by
        rcases not_and_or.1 G with G | G <;> replace G := (le_inv_mul_iff₀ pos).2 (not_le.1 G).le
        · exact le_add_of_le_of_nonneg (by rw [← mul_pow]; gcongr) (by positivity)
        · exact le_add_of_nonneg_of_le (by positivity) (by grw [← w, ← G, ← pow_mul])
      refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_ ((b _ k (n ^ 2) (g ω)).trans ?_))
      · simp only [F, P, Set.indicator_of_notMem G, zero_div, zero_sub, norm_neg, ← pow_mul]
        exact le_add_of_le_of_nonneg (abs_add_le ..) (abs_nonneg _)
      · grw [big, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ p
        rw [← sub_nonneg]; ring_nf; positivity
  have iB : Integrable (fun ω => C * (1 + ‖g ω‖ ^ 2 + ‖(η ω, c ω)‖)) μ :=
    (((integrable_const _).add h.memLp.norm.integrable_sq).add (h.integrable.prodMk h.coef).norm).const_mul C
  refine (tendsto_integral_filter_of_dominated_convergence _ (.of_forall mF) (eventually_atTop.2 ⟨1, dom⟩) iB ?_).congr' (eventually_atTop.2 ⟨1, fun n l => ?_⟩)
  · filter_upwards [ae_all_iff.2 near] with ω d
    have top (j : ℕ) (p : j ≠ 0) : Tendsto (fun n : ℕ => (n : ℝ) ^ j) atTop atTop := (tendsto_pow_atTop p).comp tendsto_natCast_atTop_atTop
    have ev : ∀ᶠ n in atTop, 1 ≤ n ∧ ω ∈ good g η ε n := (eventually_ge_atTop 1).and <|
      (((top 2 (by simp)).const_mul_atTop pos).eventually_ge_atTop _).and (((top 4 (by simp)).const_mul_atTop pos).eventually_ge_atTop _)
    have l₁ : Tendsto (r · ω) atTop (𝓝 (g ω)) := tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero' (.of_forall fun _ => dist_nonneg) (ev.mono fun n k => (close k.1 (d n k.2)).2) tendsto_one_div_atTop_nhds_zero_nat
    have l₂ := squeeze_zero_norm' (ev.mono fun n k => (close k.1 (d n k.2)).1) tendsto_one_div_atTop_nhds_zero_nat
    have l₃ := ((t.continuous_rest m a₁ a₂).tendsto _).comp ((((top 2 (by simp)).inv_tendsto_atTop.smul l₁).prodMk_nhds
      (((tendsto_const_nhds (x := η ω)).div_atTop (top 4 (by simp))).prodMk_nhds (tendsto_const_nhds (x := η' ω)))).prodMk_nhds
        (l₁.prodMk_nhds (tendsto_const_nhds (x := (η ω, c ω)))))
    have l₄ := ((t.continuous_f₁ m a₁ a₂).tendsto _).comp ((tendsto_const_nhds (x := η' ω)).prodMk_nhds l₂)
    convert (l₃.add l₄).congr' (ev.mono fun n k => (eq k.1 k.2).symm) using 2
    simp [Params.rest, Params.f₁, Params.X₁, Params.r₁, Params.r₂, Params.shift]
  · have := integral_add (iB.mono' (mF n) (dom n l)) (iP n)
    simp only [F, sub_add_cancel, integral_div, integral_indicator (mG n)] at this
    rw [integral_add (i₀.const_mul _) (i₁.const_mul _), integral_const_mul, integral_const_mul] at this
    exact eq_sub_of_add_eq this.symm

end Variables
end GaussianFoundations.Points.Construction.Poincare
