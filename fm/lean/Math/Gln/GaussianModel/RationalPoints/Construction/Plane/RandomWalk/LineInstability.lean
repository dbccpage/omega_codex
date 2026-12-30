import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.PenalisedMinimum

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open MeasureTheory ProbabilityTheory Matrix Mixture Filter Topology
open scoped Matrix.Norms.Elementwise
universe u v
variable {I C : Type*} [Fintype I] [DecidableEq I] [Preorder C] {m : Side → ℝ}

namespace Walk
variable (σ : Side) (ϑ : ℝ) (s : I → ℝ) {μ : Mixture (Mats I)}

def jump (t : I → ℝ) : Mats I := outerProductOnSide σ s t + outerProductOnSide σ t s + ϑ • (outerProductOnSide σ t t - unit σ)

theorem tame_jump : Tame (jump σ ϑ s) := by unfold jump; fun_prop

theorem integral_jump {ℓ : Mats I → ℝ} (h : IsLinearMap ℝ ℓ) : ∫ t, ℓ (ϑ • jump σ ϑ s t) ∂std I = 0 := by
  have p : Tame fun t => ℓ (outerProductOnSide σ s t + outerProductOnSide σ t s) := .linear h (by fun_prop)
  have q : Tame fun t => ℓ (outerProductOnSide σ t t) := .linear h (by fun_prop)
  simp only [jump, h.2, h.1 (_ + _), h.map_sub, smul_eq_mul]
  rw [integral_const_mul, mean_add p (.mul (.const _) (q.sub (.const _))), integral_const_mul, mean_sub q (.const _), integral_linear σ h,
    integral_odd p.1 fun t => by simp only [← neg_one_smul ℝ t, (bilinear_outerProduct σ).expand, h.1, h.2, smul_eq_mul]; ring]
  simp

theorem Symm.integral_jump (h : Symm μ) (n : m σ ≠ 0) : ∫ t, second μ (ϑ • jump σ ϑ s t) (ϑ • jump σ ϑ s t) ∂std I =
    2 * m σ * (2 * ϑ ^ 2 * bracket m μ (unit σ) (outerProductOnSide σ s s) + ϑ ^ 4 * bracket m μ (unit σ) (unit σ)) := by
  have := tame_jump σ ϑ s
  simp only [second, bracket_unit, ← eval_const_mul, ← eval_fun_add]
  rw [integral_eval _ (by fun_prop)]
  refine eval_congr' fun g k => ?_
  have sy t : s ⬝ᵥ g σ *ᵥ t = (g σ *ᵥ s) ⬝ᵥ t := by rw [dotProduct_mulVec, ← mulVec_transpose, (h g k σ).eq]
  have e t : value (ϑ • jump σ ϑ s t) g * value (ϑ • jump σ ϑ s t) g = 4 * ϑ ^ 3 * ((g σ *ᵥ s) ⬝ᵥ t) * (t ⬝ᵥ g σ *ᵥ t - (g σ).trace) +
      (4 * ϑ ^ 2 * ((g σ *ᵥ s) ⬝ᵥ t) ^ 2 + ϑ ^ 4 * ((t ⬝ᵥ g σ *ᵥ t) ^ 2 - 2 * (g σ).trace * (t ⬝ᵥ g σ *ᵥ t) + (g σ).trace ^ 2)) := by
    simp only [jump, bilin_value.expand, value_outerProduct, value_unit, sy, dotProduct_comm t (g σ *ᵥ s), smul_eq_mul]; ring
  simp only [e]
  rw [mean_add (by fun_prop) (by fun_prop), integral_odd (by fun_prop) (by simp [mulVec_neg])]
  simp (disch := fun_prop) only [mean_add, mean_sub, integral_const_mul, integral_dot_sq, integral_form_sq (h g k σ), integral_form]
  rw [outerProductOnSide, Pi.single_eq_same, mul_vecMulVec, trace_vecMulVec, dotProduct_comm _ s, ← mulVec_mulVec, sy]
  simp [unit]; field_simp; ring

omit [DecidableEq I] in
theorem dot_sq_le (s t : I → ℝ) : (s ⬝ᵥ t) ^ 2 ≤ (s ⬝ᵥ s) * (t ⬝ᵥ t) := by
  simpa only [sq, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq .univ s t

end Walk

namespace System
open Walk
variable (Y : System I C m) (c : C) (σ : Side) {Δ : Mats I}

theorem best_step (d : Δ.Pos) (short : ∀ᶠ Ξ in 𝓝 0, Y.Short Δ Ξ) : ∃ Z : (ℝ × ℝ) × (I → ℝ) × (I → ℝ) → ℝ, Tame Z ∧ ∀ b > 0, ∀ ϑ > 0, ∀ s,
    let B s (b : ℝ) := Y.best c Δ (outerProductOnSide σ s s + b • unit σ)
    ∫ t, B (s + ϑ • t) b ∂std I ≤ B s (b + ϑ ^ 2) + 2 * m σ * (ϑ ^ 2 / (b + ϑ ^ 2) * (B s (b + ϑ ^ 2) - Y.heat c (outerProductOnSide σ s s)) +
      2 * ϑ ^ 2 * Y.ν (unit σ) (outerProductOnSide σ s s) + ϑ ^ 4 * Y.ν (unit σ) (unit σ)) + ϑ ^ 3 * ∫ t, Z ((b, ϑ), s, t) ∂std I := by
  obtain ⟨r, pos, short⟩ := Metric.eventually_nhds_iff.1 short
  let Z (p : (ℝ × ℝ) × (I → ℝ) × (I → ℝ)) := let s' := p.2.1 + p.1.2 • p.2.2; let X' := outerProductOnSide σ s' s' + |p.1.1| • unit σ
    (‖jump σ p.1.2 p.2.1 p.2.2‖ / r) ^ 3 * |Y.cost c Δ X' - (2 * Y.ν Δ X' + Y.ν Δ Δ - Y.cost c Δ (outerProductOnSide σ p.2.1 p.2.1 + (|p.1.1| + p.1.2 ^ 2) • unit σ))|
  have z : Tame Z := by simp only [Z, jump]; tame
  refine ⟨Z, z, fun b hb ϑ hϑ s => ?_⟩
  have hm := Y.m_pos σ
  have hw : 0 < ϑ ^ 2 / (b + ϑ ^ 2) := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (1 + 2 * m σ * (ϑ ^ 2 / (b + ϑ ^ 2)))
  set X := outerProductOnSide σ s s + (b + ϑ ^ 2) • unit σ with hX
  obtain ⟨c', le, near, ℓ, lin, H⟩ := Y.exists_touch c (X := X) d (by rw [hX]; pos_mats) hη
  have P t : Y.best c Δ (outerProductOnSide σ (s + ϑ • t) (s + ϑ • t) + b • unit σ) ≤
      ℓ (ϑ • jump σ ϑ s t) + (Y.best c Δ X + η + second (Y.law c') (ϑ • jump σ ϑ s t) (ϑ • jump σ ϑ s t) + ϑ ^ 3 * Z ((b, ϑ), s, t)) := by
    have p : (outerProductOnSide σ (s + ϑ • t) (s + ϑ • t) + b • unit σ).Pos := by pos_mats
    obtain ⟨A, B⟩ := H (ϑ • jump σ ϑ s t)
    rw [show X + ϑ • jump σ ϑ s t = outerProductOnSide σ (s + ϑ • t) (s + ϑ • t) + b • unit σ by simp only [X, jump, (bilinear_outerProduct σ).expand]; module] at A B
    obtain k | k := lt_or_ge (ϑ * ‖jump σ ϑ s t‖) r
    · linarith [B p (short (by simpa [norm_smul, abs_of_pos hϑ])), show 0 ≤ ϑ ^ 3 * Z ((b, ϑ), s, t) by positivity]
    simp only [Z, ← mul_assoc, ← mul_pow, ← mul_div_assoc, abs_of_pos hb]
    grw [← (one_le_div pos).2 k, ← le_abs_self]; linarith [Y.best_le c d p le_rfl]
  clear_value Z
  have j := tame_jump σ ϑ s
  have l : Tame fun t => ℓ (ϑ • jump σ ϑ s t) := .linear lin (by fun_prop)
  refine (integral_mono (Y.integrable_best c _ (.const _) (by fun_prop) (fun _ => d) (by pos_mats)) (l.add (by fun_prop)).integrable P).trans ?_
  rw [mean_add l (by fun_prop), integral_jump σ ϑ s lin, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop),
    (Y.symm_law c').integral_jump σ ϑ s hm.ne', integral_const_mul, integral_const, probReal_univ, one_smul]
  have A := Y.chainInstability_add_bracket_le c' (pos_outerProduct_self σ s) (pos_smul (pos_unit σ) (sq_nonneg ϑ))
  have B := Y.chainInstability_convex c' (X' := (b + ϑ ^ 2) • unit σ) (pos_outerProduct_self σ s) (by pos_mats) hw.le (div_le_one_of_le₀ (by linarith) (by positivity))
  rw [smul_smul, div_mul_cancel₀ _ (by positivity)] at B
  simp only [Y.bilin_ν.expand, (bilin_bracket _).expand, smul_eq_mul] at A
  linear_combination 2 * m σ * (A + B + ϑ ^ 2 / (b + ϑ ^ 2) * (near + Y.instabilityMono le (pos_outerProduct_self σ s))) + small

def lineHeat : ℝ := ∫ s, Y.heat c (outerProductOnSide σ s s) ∂std I

theorem lineHeat_nonneg : 0 ≤ Y.lineHeat c σ := integral_nonneg fun s => Y.gaussianSecondMoment_nonneg c (pos_outerProduct_self σ s)

omit [Fintype I] [DecidableEq I] in
theorem outerProduct_smul_smul (x : ℝ) (s : I → ℝ) : outerProductOnSide σ (x • s) (x • s) = x ^ 2 • outerProductOnSide σ s s := by simp only [(bilinear_outerProduct σ).expand, smul_smul, sq]

theorem mean_best_step (d : Δ.Pos) (short : ∀ᶠ Ξ in 𝓝 0, Y.Short Δ Ξ) : ∃ K, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (1 : ℝ) 2, ∀ ϑ ∈ Set.Ioc (0 : ℝ) 1,
    let Φ (a b : ℝ) := ∫ s, Y.best c Δ (a • outerProductOnSide σ s s + b • unit σ) ∂std I
    Φ (a + ϑ ^ 2) b ≤ Φ a (b + ϑ ^ 2) + 2 * m σ * (ϑ ^ 2 / (b + ϑ ^ 2) * (Φ a (b + ϑ ^ 2) - a ^ 2 * Y.lineHeat c σ) +
      (2 * ϑ ^ 2 * a + ϑ ^ 4) * Y.ν (unit σ) (unit σ)) + ϑ ^ 3 * K := by
  obtain ⟨Z, z, H⟩ := Y.best_step c σ d short
  have z' : Tame fun p : (ℝ × ℝ × ℝ) × (I → ℝ) × (I → ℝ) => Z (p.1.2, √p.1.1 • p.2.1, p.2.2) := by fun_prop
  obtain ⟨K, k⟩ := (isCompact_Icc (a := (0, 1, 0)) (b := (1, 2, 1))).bddAbove_image (z'.continuous_integral (μ := (std I).prod (std I))).continuousOn
  refine ⟨K, fun a ha b hb ϑ hϑ => ?_⟩
  have ⟨a0, b0, ϑ0⟩ : 0 ≤ a ∧ 0 < b ∧ 0 < ϑ := ⟨ha.1, one_pos.trans_le hb.1, hϑ.1⟩
  have k := k ⟨(a, b, ϑ), ⟨⟨ha.1, hb.1, ϑ0.le⟩, ha.2, hb.2, hϑ.2⟩, rfl⟩
  have iZ : Integrable (fun p => Z ((b, ϑ), √a • p.1, p.2)) ((std I).prod (std I)) := Tame.integrable (by fun_prop)
  have iB := Y.integrable_best c ((std I).prod (std I)) (X := fun p => outerProductOnSide σ (√a • p.1 + ϑ • p.2) (√a • p.1 + ϑ • p.2) + b • unit σ) (.const Δ) (by fun_prop)
    (fun _ => d) (by pos_mats)
  have iA := Y.integrable_best c (std I) (X := fun s => a • outerProductOnSide σ s s + (b + ϑ ^ 2) • unit σ) (.const Δ) (by fun_prop) (fun _ => d) (by pos_mats)
  have e := integral_smul_add (a := √a) (b := ϑ) (c := √(a + ϑ ^ 2)) (by rw [Real.sq_sqrt a0, Real.sq_sqrt (by positivity)])
    (Y.measurable_best c (X := fun s => outerProductOnSide σ s s + b • unit σ) (.const Δ) (by fun_prop) (fun _ => d) (by pos_mats))
  set w := 2 * m σ * (ϑ ^ 2 / (b + ϑ ^ 2))
  have R : Tame fun s => 2 * m σ * (2 * ϑ ^ 2 * a * Y.ν (unit σ) (outerProductOnSide σ s s) + ϑ ^ 4 * Y.ν (unit σ) (unit σ)) - w * a ^ 2 * Y.heat c (outerProductOnSide σ s s) := by tame
  have i := (iA.const_mul (1 + w)).fun_add (iZ.integral_prod_left.const_mul (ϑ ^ 3))
  have := integral_mono iB.integral_prod_left (i.fun_add R.integrable) fun s => (H b b0 ϑ ϑ0 (√a • s)).trans_eq <| by
    simp only [outerProduct_smul_smul, Real.sq_sqrt a0, Y.instabilitySmul c _ a0, Y.bilin_ν.expand, smul_eq_mul]; ring
  rw [integral_add i R.integrable, integral_add (iA.const_mul _) (iZ.integral_prod_left.const_mul _), integral_const_mul, integral_const_mul,
    ← integral_prod _ iB, ← integral_prod _ iZ, e, mean_sub (by tame) (by tame), integral_const_mul, mean_add (by tame) (by tame), integral_const,
    integral_const_mul, integral_const_mul, integral_linear σ (Y.bilin_ν.2 _)] at this
  simp only [outerProduct_smul_smul, Real.sq_sqrt (add_nonneg a0 (sq_nonneg ϑ)), probReal_univ, one_smul, lineHeat] at this k ⊢
  linear_combination this + ϑ ^ 3 * k

theorem lineHeat_le_of_le (d : Δ.Pos) (short : ∀ᶠ Ξ in 𝓝 0, Y.Short Δ Ξ) {ρ : ℝ} (pos : 0 ≤ ρ)
    (h : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∫ s, Y.best c Δ (a • outerProductOnSide σ s s + (2 - a) • unit σ) ∂std I - a ^ 2 * Y.lineHeat c σ ≤ ρ) :
    ∫ s, Y.heat c (outerProductOnSide σ s s + unit σ) ∂std I ≤ ρ + 2 * m σ * (ρ + Y.ν (unit σ) (unit σ)) := by
  obtain ⟨K, H⟩ := Y.mean_best_step c σ d short
  have hm := Y.m_pos σ
  refine (integral_mono (Tame.integrable (by tame)) (Y.integrable_best c _ (.const Δ) (by fun_prop) (fun _ => d) (by pos_mats))
    fun s => Y.le_best c d (pos_add (pos_outerProduct_self σ s) (pos_unit σ))).trans ?_
  refine sub_nonpos.1 (ge_of_tendsto (f := fun n : ℕ => √(1 / n) * K) (by simpa using tendsto_one_div_atTop_nhds_zero_nat.sqrt.mul_const K)
    ((eventually_gt_atTop 0).mono fun n p => ?_))
  have e : n * √(1 / n) ^ 2 = 1 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have q : √(1 / n) ∈ Set.Ioc 0 1 := ⟨by positivity, Real.sqrt_le_one.2 (div_le_one_of_le₀ (mod_cast p) n.cast_nonneg)⟩
  generalize √(1 / n) = ϑ at e q
  suffices ∀ k : ℕ, k * ϑ ^ 2 ≤ 1 → ∫ s, Y.best c Δ ((k * ϑ ^ 2) • outerProductOnSide σ s s + (2 - k * ϑ ^ 2) • unit σ) ∂std I ≤
      ρ + 2 * m σ * (k * ϑ ^ 2 * ρ + (k * ϑ ^ 2) ^ 2 * Y.ν (unit σ) (unit σ)) + k * ϑ ^ 2 * (ϑ * K) by
    specialize this n e.le; norm_num [e] at this; linarith
  intro k l
  induction k with
  | zero => simpa using h 0 (by simp)
  | succ k ih =>
    rw [Nat.cast_succ, add_one_mul] at l ⊢
    have a : k * ϑ ^ 2 ∈ Set.Icc 0 1 := ⟨by positivity, by linarith [sq_nonneg ϑ]⟩
    have A := H _ a (2 - (k * ϑ ^ 2 + ϑ ^ 2)) ⟨by linarith, sub_le_self _ (by positivity)⟩ ϑ q
    simp only [show 2 - (k * ϑ ^ 2 + ϑ ^ 2) + ϑ ^ 2 = 2 - k * ϑ ^ 2 by ring] at A
    have b : 1 ≤ 2 - k * ϑ ^ 2 := by linarith [a.2]
    grw [h _ a, div_le_self (sq_nonneg ϑ) b] at A
    linarith [ih a.2]

theorem lineHeat_le {ε : ℝ} (pos : 0 < ε) : let ρ := ε * Y.lineHeat c σ + (1 + ε⁻¹) * (8 * Y.heat c (unit σ))
    Y.lineHeat c σ ≤ ρ + 2 * m σ * (ρ + Y.ν (unit σ) (unit σ)) + 3 * (Y.ν (unit σ) (unit σ) - bracket m (Y.law c) (unit σ) (unit σ)) := by
  have := Y.lineHeat_nonneg c σ
  have := Y.gaussianSecondMoment_nonneg c (pos_unit σ)
  have := Y.gaussianSecondMoment_nonneg c pos_one
  let ρ (δ : ℝ) := ε * Y.lineHeat c σ + (1 + ε⁻¹) * (8 * Y.heat c (unit σ) + 2 * δ ^ 2 * Y.heat c 1) + |4 * δ * Y.ν 1 (unit σ) + δ ^ 2 * Y.ν 1 1|
  have A : ∫ s, Y.heat c (outerProductOnSide σ s s + unit σ) ∂std I ≤ ρ 0 + 2 * m σ * (ρ 0 + Y.ν (unit σ) (unit σ)) := by
    refine ge_of_tendsto (x := 𝓝[>] 0) (Continuous.continuousWithinAt (f := fun δ => ρ δ + 2 * m σ * (ρ δ + Y.ν (unit σ) (unit σ))) (by fun_prop))
      (eventually_nhdsWithin_of_forall fun δ (p : 0 < δ) => ?_)
    have d : (δ • 1 : Mats I).Pos := by pos_mats
    have e (X : Mats I) : push 1 X = X := funext (by simp [push])
    refine Y.lineHeat_le_of_le c σ d ((Y.eventually_short I p).mono fun _ h => by simpa only [e] using h 1) (by positivity) fun a ⟨a0, a1⟩ => ?_
    have b0 : 0 ≤ 2 - a := by linarith
    have B := Y.gaussianSecondMoment_add_le c (pos_smul (pos_unit σ) b0) d one_pos
    grw [Y.instabilitySmul c _ b0, Y.instabilitySmul c _ p.le, show (2 - a) ^ 2 ≤ 4 by nlinarith] at B
    have L s : Y.best c (δ • 1) (a • outerProductOnSide σ s s + (2 - a) • unit σ) ≤ (a ^ 2 + ε) * Y.heat c (outerProductOnSide σ s s) + 2 * δ * a * Y.ν 1 (outerProductOnSide σ s s) +
        ((1 + ε⁻¹) * (8 * Y.heat c (unit σ) + 2 * δ ^ 2 * Y.heat c 1) + 2 * δ * (2 - a) * Y.ν 1 (unit σ) + δ ^ 2 * Y.ν 1 1) := by
      have := Y.gaussianSecondMoment_nonneg c (pos_outerProduct_self σ s)
      grw [Y.best_le c d (by pos_mats) le_rfl, cost, add_assoc (a • _), Y.gaussianSecondMoment_add_le c (by pos_mats) (by pos_mats) pos, B, Y.instabilitySmul c _ a0,
        ← Y.bracket_nonneg c d d]
      simp only [Y.bilin_ν.expand, smul_eq_mul]; linear_combination ε * Y.heat c (outerProductOnSide σ s s) * pow_le_one₀ (n := 2) a0 a1
    have := integral_mono (Y.integrable_best c (std I) (.const _) (by fun_prop) (fun _ => d) (by pos_mats)) (Tame.integrable (by tame)) L
    rw [mean_add (by tame) (.const _), mean_add (by tame) (by tame), integral_const_mul, integral_const_mul, integral_linear σ (Y.bilin_ν.2 _), integral_const,
      probReal_univ, one_smul, ← lineHeat] at this
    linarith [le_abs_self (4 * δ * Y.ν 1 (unit σ) + δ ^ 2 * Y.ν 1 1)]
  have B := mean_mono (std I) (fun s => Y.chainInstability_add_bracket_le c (pos_outerProduct_self σ s) (pos_unit σ)) (by tame) (by tame)
  simp (disch := tame) only [mean_add, integral_const_mul, integral_linear σ (Y.bilin_ν.2 _), integral_linear σ ((bilin_bracket _).2 _)] at B
  simp [ρ, lineHeat] at A B ⊢; linarith

def standardSecondMomentWithError : ℝ := ∑ σ, (Y.heat c (unit σ) + second Y.err (unit σ) (unit σ))

def bulk (s : I → ℝ) : ℝ := ∑ σ, second Y.base (outerProductOnSide σ s s) (outerProductOnSide σ s s)

def size : ℝ := ∫ s, Y.bulk s ∂std I

def defect : ℝ := Y.heat c (unit σ) + Y.ν (unit σ) (unit σ) - bracket m (Y.law c) (unit σ) (unit σ)

def lossOn (s : I → ℝ) : ℝ := let X := outerProductOnSide σ s s; (Y.heat c X - second (Y.law c) X X) + (Y.heat c X - second Y.base X X) + second Y.err X X

@[fun_prop] theorem tame_bulk : Tame Y.bulk := by unfold bulk; fun_prop
@[fun_prop] theorem tame_lossOn : Tame (Y.lossOn c σ) := by unfold lossOn; dsimp only; tame
@[fun_prop] theorem tame_loss : Tame (Y.loss c) := .sum _ (Y.tame_lossOn c)

theorem bulk_nonneg (s) : 0 ≤ Y.bulk s := Finset.sum_nonneg fun _ _ => second_nonneg ..
theorem size_nonneg : 0 ≤ Y.size := integral_nonneg Y.bulk_nonneg

theorem abs_le_lossOn (s) : |second (Y.law c) (outerProductOnSide σ s s) (outerProductOnSide σ s s) - second Y.base (outerProductOnSide σ s s) (outerProductOnSide σ s s)| ≤ Y.lossOn c σ s := by
  simp only [lossOn, abs_le]; constructor <;> linarith [Y.law_le c (pos_outerProduct_self σ s), Y.base_le c (pos_outerProduct_self σ s), second_nonneg Y.err (outerProductOnSide σ s s)]

theorem lossOn_nonneg (s) : 0 ≤ Y.lossOn c σ s := (abs_nonneg _).trans (Y.abs_le_lossOn c σ s)

theorem le_instabilityBound : Y.heat c (unit σ) + second Y.err (unit σ) (unit σ) ≤ Y.standardSecondMomentWithError c :=
  Finset.single_le_sum (fun σ _ => add_nonneg (Y.gaussianSecondMoment_nonneg c (pos_unit σ)) (second_nonneg Y.err (unit σ))) (Finset.mem_univ σ)

theorem instabilityBound_nonneg : 0 ≤ Y.standardSecondMomentWithError c := (add_nonneg (Y.gaussianSecondMoment_nonneg c (pos_unit _)) (second_nonneg ..)).trans (Y.le_instabilityBound c .A)

theorem size_eq : Y.size = ∑ σ, (second Y.base (unit σ) (unit σ) + 2 * cross Y.base σ σ) :=
  (integral_finsetSum _ fun _ _ => Tame.integrable (by fun_prop)).trans (by simp only [Y.symm_base.integral])

theorem le_size : second Y.base (unit σ) (unit σ) + 2 * cross Y.base σ σ ≤ Y.size := Y.size_eq ▸
  Finset.single_le_sum (fun σ _ => add_nonneg (second_nonneg Y.base (unit σ)) (mul_nonneg zero_le_two (Y.symm_base.cross_nonneg σ))) (Finset.mem_univ σ)

theorem defect_nonneg : 0 ≤ Y.defect c σ := by simpa [defect, Y.bilin_ν.expand, (bilin_bracket _).expand] using Y.chainInstability_add_bracket_le c pos_zero (pos_unit σ)

theorem mul_ν : m σ * Y.ν (unit σ) (unit σ) = cross Y.base σ σ + m σ * (second Y.err (unit σ) (unit σ) - second Y.base (unit σ) (unit σ)) := by
  have := Y.m_pos σ; simp [ν, bracket_unit_unit]; field_simp; ring

theorem mul_defect : m σ * Y.defect c σ = cross Y.base σ σ - cross (Y.law c) σ σ +
    m σ * (Y.heat c (unit σ) + second Y.err (unit σ) (unit σ) - second Y.base (unit σ) (unit σ)) := by
  have := Y.m_pos σ; simp [defect, ν, bracket_unit_unit]; field_simp; ring

theorem cross_err_le : cross Y.err σ σ ≤ second Y.err (unit σ) (unit σ) := eval_le fun g h => by
  obtain ⟨_, v, e⟩ := posSemidef_iff_eq_sum_vecMulVec.1 (Y.err_pos g h σ)
  simp only [value_unit, e, Finset.sum_mul_sum, trace_sum, vecMulVec_mul_vecMulVec, trace_vecMulVec, star_trivial, dotProduct_smul, smul_eq_mul]
  gcongr 2 with i _ j; simpa only [sq] using dot_sq_le (v i) (v j)

theorem abs_cross_sub_le : 2 * |cross (Y.law c) σ σ - cross Y.base σ σ| ≤ ∫ s, Y.lossOn c σ s ∂std I + Y.standardSecondMomentWithError c := by
  have := abs_le.1 (abs_integral_le_integral_abs.trans (mean_mono (std I) (Y.abs_le_lossOn c σ)))
  rw [mean_sub (by fun_prop) (by fun_prop), Y.symm_base.integral, (Y.symm_law c).integral] at this
  obtain e | e := abs_choice (cross (Y.law c) σ σ - cross Y.base σ σ) <;>
    linarith [Y.le_instabilityBound c σ, Y.law_le c (pos_unit σ), Y.base_le c (pos_unit σ), second_nonneg Y.err (unit σ), second_nonneg Y.base (unit σ),
      second_nonneg (Y.law c) (unit σ)]

theorem exists_loss_le (m : Side → ℝ) (σ) (hm : 0 < m σ) {ε : ℝ} (pos : 0 < ε) : ∃ K ≥ 0, ∀ {I : Type u} {C : Type v} [Fintype I] [DecidableEq I] [Preorder C]
    (Y : System I C m) c, ∫ s, Y.lossOn c σ s ∂std I ≤ (12 + 2 * m σ) * Y.defect c σ + ε * Y.size + K * Y.standardSecondMomentWithError c := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt (show 0 < min (1 / 2) (ε / 4) by positivity) (1 + 2 * m σ)
  obtain ⟨l, l'⟩ := lt_min_iff.1 l
  refine ⟨4 * (8 * (1 + 2 * m σ) * (1 + δ⁻¹) + 2 * m σ) + 3, by positivity, fun Y c => ?_⟩
  have A := Y.lineHeat_le c σ p
  have h := Y.gaussianSecondMoment_nonneg c (pos_unit σ)
  have γ := second_nonneg Y.base (unit σ)
  have hc : Y.heat c (unit σ) ≤ Y.standardSecondMomentWithError c := by linarith [Y.le_instabilityBound c σ, second_nonneg Y.err (unit σ)]
  have ec : second Y.err (unit σ) (unit σ) ≤ Y.standardSecondMomentWithError c := by linarith [Y.le_instabilityBound c σ]
  have := Y.instabilityBound_nonneg c
  have := Y.defect_nonneg c σ
  have := Y.symm_base.cross_nonneg σ
  have B : Y.lineHeat c σ - 2 * cross Y.base σ σ ≤ ε * cross Y.base σ σ + 2 * (8 * (1 + 2 * m σ) * (1 + δ⁻¹) + 2 * m σ) * Y.standardSecondMomentWithError c + 6 * Y.defect c σ := by
    obtain k | k := le_total (Y.lineHeat c σ - 2 * cross Y.base σ σ) 0
    · exact k.trans (by positivity)
    simp only [defect] at A ⊢
    linear_combination 2 * A + 2 * mul_le_mul_of_nonneg_left l.le k + 4 * cross Y.base σ σ * l'.le + 16 * (1 + 2 * m σ) * (1 + δ⁻¹) * hc + 4 * Y.mul_ν σ +
      4 * m σ * (ec + γ) + 6 * h
  simp (disch := tame) only [lossOn, mean_add, mean_sub, Y.symm_base.integral, Y.symm_err.integral, (Y.symm_law c).integral]
  rw [lineHeat] at B
  linear_combination 2 * B + ε * (Y.le_size σ + γ) - 2 * Y.mul_defect c σ + 2 * m σ * (Y.base_le c (pos_unit σ) + second_nonneg Y.err (unit σ)) +
    2 * Y.cross_err_le σ + 3 * ec + γ + second_nonneg (Y.law c) (unit σ)

end System
end GaussianFoundations.Points.Construction.Plane
