import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.LineInstability
import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.ParaboloidMinimum

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open MeasureTheory Matrix Mixture
open scoped Matrix.Norms.Elementwise
universe u v
variable {I J K C : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] [Preorder C] {m : Side → ℝ} {σ τ : Side} {ε : ℝ} {M : Matrix I I ℝ}

namespace Walk

theorem value_spread (n : σ ≠ τ) (θ A) (g : Mats I) : value (spread θ A) g = θ σ * (g σ * A).trace + θ τ * (g τ * A).trace := by
  simp [value, spread, sum_sides n]

theorem trace_mul_tracelessDirection {g : Matrix I I ℝ} (h : g.IsSymm) (i j) : (g * traceOrthogonalSymmetric M i j).trace = 2 * (g i j - M i j * g.trace) := by
  simp [traceOrthogonalSymmetric, mul_add, mul_sub, trace_mul_single, h.apply i j]; ring

theorem Symm.sum_tracelessDirection_variance {μ : Mixture (Mats I)} (h : Symm μ) (n : σ ≠ τ) (pos : 0 < ε) (hM : ∑ i, ∑ j, M i j ^ 2 ≤ 1) {θ : Side → ℝ} (a : θ σ = 1) (b : θ τ = ε) :
    let V := ∑ i, ∑ j, second μ (spread θ (traceOrthogonalSymmetric M i j)) (spread θ (traceOrthogonalSymmetric M i j))
    let R := 8 * ε * cross μ τ τ + 8 * ε⁻¹ * second μ (spread θ 1) (spread θ 1)
    4 * (1 - ε) * cross μ σ σ ≤ V + R ∧ (1 - ε) * V ≤ 4 * cross μ σ σ + R ∧
      ∑ i, ∑ j, second μ (Pi.single τ (traceOrthogonalSymmetric M i j)) (Pi.single τ (traceOrthogonalSymmetric M i j)) ≤ 8 * cross μ τ τ + 8 * second μ (unit τ) (unit τ) := by
  have S X : ∑ i, ∑ j, M i j ^ 2 * second μ X X ≤ second μ X X := by
    simp only [← Finset.sum_mul]; exact mul_le_of_le_one_left (second_nonneg ..) hM
  have H (x y z : ℝ) : (1 - ε) * x ^ 2 ≤ (x + ε * y + z) ^ 2 + 2 * ε * y ^ 2 + 2 * ε⁻¹ * z ^ 2 :=
    (le_add_of_nonneg_right (show 0 ≤ ε⁻¹ * ((ε * (x + y) + z) ^ 2 + (ε * y - z) ^ 2) + (ε * y + z) ^ 2 by positivity)).trans_eq (by field_simp; ring)
  dsimp only
  grw [← S (spread θ 1), ← S (unit τ)]
  simp only [h.cross_eq, second, ← eval_const_mul, ← eval_fun_sum, ← eval_fun_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_⟩ <;> refine eval_le fun g k => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_ <;>
    simp only [value_spread n, value_single, value_unit, trace_mul_tracelessDirection (h g k _), a, b, mul_one]
  · linarith [H (g σ i j) (g τ i j) (-M i j * ((g σ).trace + ε * (g τ).trace))]
  · linarith [H (g σ i j + ε * g τ i j - M i j * ((g σ).trace + ε * (g τ).trace)) (-g τ i j) (M i j * ((g σ).trace + ε * (g τ).trace))]
  · linarith [sq_nonneg (g τ i j + M i j * (g τ).trace)]

omit [DecidableEq I] in
theorem spreads_second (μ : Mixture (Mats I)) : Spreads (fun s => ∑ σ, second μ (outerProductOnSide σ s s) (outerProductOnSide σ s s)) fun s => 3 * ∑ σ, second μ (outerProductOnSide σ s s) (outerProductOnSide σ s s) :=
  normalMoment_one ▸ (Spreads.homogeneous (Tame.continuous (by fun_prop)) (fun _ => Finset.sum_nonneg fun _ _ => second_nonneg ..) fun t s => by
    simp only [System.outerProduct_smul_smul, (bilin_second _).expand, smul_eq_mul, ← Finset.mul_sum]; ring).1

end Walk

namespace System
open Walk
variable (Y : System I C m) (c : C)

omit [DecidableEq I] in
theorem pull_pull (L : Matrix I J ℝ) (L' : Matrix J K ℝ) : (Y.pull L).pull L' = Y.pull (L * L') := by
  simp [pull, push_push, Mixture.map, ← Finsupp.mapDomain_comp, Function.comp_def]

def parab (τ : Side) (ε : ℝ) (X X' : Mats I) : ℝ := (1 - ε) * second Y.base X X' - ε⁻¹ * second Y.base (Pi.single τ (X τ)) (Pi.single τ (X' τ))

omit [DecidableEq I] in
theorem bilin_parab (τ ε) : Bilin (Y.parab τ ε) := by
  refine ⟨fun _ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩, fun _ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩⟩ <;>
    simp only [parab, Pi.add_apply, Pi.smul_apply, Pi.single_add, Pi.single_smul, (bilin_second _).expand, smul_eq_mul] <;> ring

omit [DecidableEq I] in
theorem parab_spread {θ : Side → ℝ} (pos : 0 < ε) (b : θ τ = ε) (A) : Y.parab τ ε (spread θ A) (spread θ A) =
    (1 - ε) * second Y.base (spread θ A) (spread θ A) - ε * second Y.base (Pi.single τ A) (Pi.single τ A) := by
  simp only [parab, spread, b, Pi.single_smul, (bilin_second _).expand, smul_eq_mul, inv_mul_cancel_left₀ pos.ne']

theorem spread_one {θ : Side → ℝ} (n : σ ≠ τ) (a : θ σ = 1) (b : θ τ = ε) : (spread θ 1 : Mats I) = unit σ + ε • unit τ := by
  rw [← Finset.univ_sum_single (spread θ 1), sum_sides n]; simp [spread, a, b, unit, Pi.single_smul]

theorem defect_le_of_variance {θ : Side → ℝ} (n : σ ≠ τ) (pos : 0 < ε) (one : ε ≤ 1) (a : θ σ = 1) (b : θ τ = ε) (hM : ∑ i, ∑ j, M i j ^ 2 ≤ 1) :
    let P := spread (I := I) θ
    let B := Y.heat c (P 1) - Y.parab τ ε (P 1) (P 1) + ∑ ρ, second Y.err (unit ρ) (unit ρ)
    Y.standardSecondMomentWithError c ≤ ε⁻¹ * (4 + 3 * (ε ^ 2)⁻¹) * B ∧ 4 * m σ * Y.defect c σ ≤
      (1 - ε) * ∑ i, ∑ j, (Y.parab τ ε (P (traceOrthogonalSymmetric M i j)) (P (traceOrthogonalSymmetric M i j)) - second (Y.law c) (P (traceOrthogonalSymmetric M i j)) (P (traceOrthogonalSymmetric M i j))) +
        22 * ε * Y.size + 16 * ε⁻¹ ^ 2 * B + (4 * m σ + 8 * ε * m τ) * Y.standardSecondMomentWithError c := by
  intro P B
  have e : P 1 = _ := spread_one n a b
  have p : (P 1).Pos := by rw [e]; pos_mats
  have r := sub_nonneg.2 one
  have γ ρ := second_nonneg Y.base (unit ρ)
  have er ρ := second_nonneg Y.err (unit ρ)
  have h0 := Y.gaussianSecondMoment_nonneg c p
  have hB : Y.heat c (P 1) + second Y.base (unit τ) (unit τ) + second Y.err (unit σ) (unit σ) + second Y.err (unit τ) (unit τ) ≤ ε⁻¹ * B := by
    simp only [le_inv_mul_iff₀ pos, B, P, Y.parab_spread pos b, sum_sides n, ← unit.eq_1]; linear_combination (1 - ε) * (Y.base_le c p + er σ + er τ)
  constructor
  · have A := Y.gaussianSecondMoment_le_add c (pos_unit σ) (pos_smul (pos_unit τ) pos.le)
    have A' := Y.gaussianSecondMoment_le_add c (pos_smul (pos_unit τ) pos.le) (pos_unit σ)
    have G := second_nonneg Y.base (unit σ + (2 * ε) • unit τ)
    have G' := Y.base_le c p
    have E := second_nonneg Y.err (unit σ - ε • unit τ)
    have l := pow_le_one₀ (n := 2) pos.le one
    simp only [e, add_comm (ε • _) (unit σ), Y.instabilitySmul c _ pos.le, ν, (bilin_second _).expand, (bilin_bracket _).expand, smul_eq_mul, bracket_unit_unit, n, n.symm,
      ite_false, second_comm _ (unit τ) (unit σ)] at A A' G G' E hB h0
    have u := mul_le_of_le_one_left (γ τ) l
    have v := mul_le_of_le_one_left (er τ) l
    have : Y.heat c (unit τ) ≤ (ε ^ 2)⁻¹ * (3 * (ε⁻¹ * B)) := (le_inv_mul_iff₀ (by positivity)).2 (by linarith [er σ, er τ])
    rw [standardSecondMomentWithError, sum_sides n]; linarith [er σ, er τ, γ τ]
  obtain ⟨A, -, A'⟩ := Y.symm_base.sum_tracelessDirection_variance n pos hM a b
  obtain ⟨-, G, -⟩ := (Y.symm_law c).sum_tracelessDirection_variance n pos hM a b
  have T ρ : 2 * cross Y.base ρ ρ ≤ Y.size := by linarith [Y.le_size ρ, γ ρ]
  have S := A'.trans (show _ ≤ 8 * Y.size by linarith [Y.le_size τ, Y.symm_base.cross_nonneg τ])
  have D ρ : m ρ * Y.defect c ρ ≤ cross Y.base ρ ρ - cross (Y.law c) ρ ρ + m ρ * Y.standardSecondMomentWithError c := by
    have := Y.m_pos ρ; linear_combination Y.mul_defect c ρ + m ρ * (Y.le_instabilityBound c ρ + γ ρ)
  have := Y.symm_base.cross_nonneg σ
  have := Y.symm_base.cross_nonneg τ
  have := second_nonneg Y.base (spread θ 1)
  have := Y.size_nonneg
  have three : ε ≤ 3 := by linarith
  simp only [P, Y.parab_spread pos b, Finset.sum_sub_distrib, ← Finset.mul_sum] at hB p ⊢
  linear_combination 4 * D σ + (1 - ε) ^ 2 * A + G + (1 - ε) * ε * S + 8 * ε * Y.size * pos.le +
    (8 * ε * cross Y.base τ τ + 8 * ε⁻¹ * second Y.base (spread θ 1) (spread θ 1)) * pow_le_one₀ (n := 2) r (sub_le_self _ pos.le) +
    4 * ε ^ 2 * cross Y.base σ σ * three + 6 * ε * T σ + 8 * ε * (T τ + D τ + mul_nonneg (Y.m_pos τ).le (Y.defect_nonneg c τ)) +
    8 * ε⁻¹ * (Y.base_le c p + Y.law_le c p + 2 * (hB + γ τ + er σ + er τ))

theorem exists_round (hm : ∀ σ, 0 < m σ) (σ) {w ε : ℝ} (hw : 0 ≤ w) (pos : 0 < ε) : ∃ K ≥ 0, ∀ {I : Type u} {C : Type v} [Fintype I] [DecidableEq I] [Preorder C]
    (Y : System I C m) c {φ ψ}, Spreads φ ψ → ∀ η > 0, ∃ (n : ℕ) (L : Matrix I (Fin n) ℝ), ∃ c' ≥ c,
      w * ((Y.pull L).defect c' σ + (Y.pull L).standardSecondMomentWithError c') + ε * (Y.pull L).size + ∫ u, φ (L *ᵥ u) ∂std _ ≤ 6 * ε * Y.size + K * Y.standardSecondMomentWithError c + ∫ s, ψ s ∂std I + η := by
  obtain ⟨τ, n⟩ : ∃ τ, σ ≠ τ := by cases σ <;> decide
  have := hm σ
  have := hm τ
  obtain ⟨v, hv, e⟩ : ∃ v ≥ 0, w = v * (4 * m σ) := ⟨w / (4 * m σ), by positivity, by field_simp⟩
  obtain ⟨δ, hδ, l⟩ := exists_pos_mul_lt pos (22 * v + ε)
  have one : δ ≤ 1 := by nlinarith
  have r := sub_nonneg.2 one
  let θ ρ := if σ = ρ then 1 else δ
  have ⟨a, b⟩ : θ σ = 1 ∧ θ τ = δ := by simp [θ, n]
  obtain ⟨K, hK, eK⟩ : ∃ K ≥ 0, K = 16 * v * δ⁻¹ ^ 2 + (w + v * (4 * m σ + 8 * δ * m τ)) * (δ⁻¹ * (4 + 3 * (δ ^ 2)⁻¹)) := ⟨_, by positivity, rfl⟩
  refine ⟨9 * K, by positivity, fun {I C} _ _ _ Y c φ ψ sp η hη => ?_⟩
  obtain ⟨k, L, M, hM, c', le, H⟩ := Y.exists_variance c (θ := θ) (fun _ => by simp only [θ, Pi.zero_apply]; positivity) (Y.bilin_parab τ δ)
    (fun X p => by rw [parab]; linear_combination Y.base_le c p + δ * second_nonneg Y.base X + δ⁻¹ * second_nonneg Y.base (Pi.single τ (X τ)))
    (mul_nonneg hv r) hK ((sp.add ((spreads_second Y.err).mul hK)).add ((spreads_second Y.base).mul (show 0 ≤ 2 * ε by positivity))) hη
  refine ⟨k, L, c', le, ?_⟩
  obtain ⟨A, B⟩ := (Y.pull L).defect_le_of_variance c' n hδ one a b hM
  have P X : (Y.pull L).parab τ δ X X = Y.parab τ δ (push L X) (push L X) := by
    have : push L (Pi.single τ (X τ)) = Pi.single τ (push L X τ) := funext fun ρ => by by_cases h : ρ = τ <;> simp [push, h]
    simp [parab, this]
  have E : ∑ ρ, second (Y.pull L).err (unit ρ) (unit ρ) ≤ ∫ u, ∑ ρ, second (Y.pull L).err (outerProductOnSide ρ u u) (outerProductOnSide ρ u u) ∂std _ := by
    rw [integral_finsetSum _ fun _ _ => Tame.integrable (by fun_prop)]
    exact Finset.sum_le_sum fun ρ _ => by linarith [(Y.pull L).symm_err.integral ρ, (Y.pull L).symm_err.cross_nonneg ρ]
  have O : Y.heat c (spread θ 1) - Y.parab τ δ (spread θ 1) (spread θ 1) + 3 * ∫ s, ∑ ρ, second Y.err (outerProductOnSide ρ s s) (outerProductOnSide ρ s s) ∂std I ≤ 9 * Y.standardSecondMomentWithError c := by
    have h ρ := Y.gaussianSecondMoment_nonneg c (pos_unit ρ)
    have := Y.gaussianSecondMoment_add_le c (pos_unit σ) (pos_smul (pos_unit τ) hδ.le) one_pos
    rw [Y.instabilitySmul c _ hδ.le, ← spread_one n a b] at this
    rw [integral_finsetSum _ fun _ _ => Tame.integrable (by fun_prop)]
    simp only [Y.parab_spread hδ b, standardSecondMomentWithError, sum_sides n, Y.symm_err.integral, ← unit.eq_1]
    linarith [Y.cross_err_le σ, Y.cross_err_le τ, h σ, h τ, mul_le_of_le_one_left (h τ) (pow_le_one₀ (n := 2) hδ.le one), Y.base_le c (pos_unit τ),
      mul_le_of_le_one_left (second_nonneg Y.base (unit τ)) one, mul_nonneg r (second_nonneg Y.base (spread θ 1))]
  have Z := mul_le_mul_of_nonneg_right (show 22 * v * δ ≤ ε by nlinarith only [l, hδ, pos]) (Y.pull L).size_nonneg
  have := sp.1
  have := sp.2
  simp (disch := fun_prop) only [mean_add, integral_const_mul] at H
  simp only [P, pull_chainInstability, pull_law, pull_err, pull_base, size, bulk, push_outerProduct] at A B E Z ⊢
  have E := mul_le_mul_of_nonneg_left (add_le_add E O) hK
  subst eK e
  linear_combination H + v * B + (v * (4 * m σ) + v * (4 * m σ + 8 * δ * m τ)) * A + E + Z

def varianceDefect : ℝ := ∫ s, Y.loss c s ∂std I + Y.standardSecondMomentWithError c

theorem varianceDefect_eq : Y.varianceDefect c = ∑ σ, ∫ s, Y.lossOn c σ s ∂std I + Y.standardSecondMomentWithError c := by
  rw [← integral_finsetSum _ fun σ _ => (Y.tame_lossOn c σ).integrable]; rfl

theorem le_varianceDefect (σ) : ∫ s, Y.lossOn c σ s ∂std I + Y.standardSecondMomentWithError c ≤ Y.varianceDefect c := Y.varianceDefect_eq c ▸ add_le_add_left
  (Finset.single_le_sum (f := fun σ => ∫ s, Y.lossOn c σ s ∂std I) (fun σ _ => integral_nonneg (Y.lossOn_nonneg c σ)) (Finset.mem_univ σ)) _

theorem instabilityBound_le_totalDefect : Y.standardSecondMomentWithError c ≤ Y.varianceDefect c := le_of_add_le_of_nonneg_right (Y.le_varianceDefect c .A) (integral_nonneg (Y.lossOn_nonneg c _))

theorem defect_le_of_le {c c' : C} (l : c ≤ c') (σ) : Y.defect c' σ ≤ (m σ)⁻¹ * (∫ s, Y.lossOn c σ s ∂std I + (1 + m σ) * Y.standardSecondMomentWithError c') := by
  have p := Y.m_pos σ
  have : Y.standardSecondMomentWithError c ≤ Y.standardSecondMomentWithError c' := Finset.sum_le_sum fun σ _ => add_le_add_left (Y.instabilityMono l (pos_unit σ)) _
  have B := Y.bracket_mono l (pos_unit σ) (pos_unit σ)
  simp only [bracket_unit_unit, ite_true, mul_le_mul_iff_right₀ (inv_pos.2 p)] at B
  rw [le_inv_mul_iff₀ p]
  linear_combination Y.mul_defect c' σ + m σ * (Y.le_instabilityBound c' σ + second_nonneg Y.base (unit σ)) + B + this + Y.abs_cross_sub_le c σ +
    neg_abs_le (cross (Y.law c) σ σ - cross Y.base σ σ) + abs_nonneg (cross (Y.law c) σ σ - cross Y.base σ σ)

theorem exists_varianceDefect_le (hm : ∀ σ, 0 < m σ) (pos : 0 < ε) : ∃ K ≥ 0, ∀ {I : Type u} {C : Type v} [Fintype I] [DecidableEq I] [Preorder C]
    (Y : System I C m) c {φ ψ χ}, Spreads φ ψ → Spreads ψ χ → ∀ η > 0, ∃ (n : ℕ) (L : Matrix I (Fin n) ℝ), ∃ c' ≥ c,
      (Y.pull L).varianceDefect c' + ∫ u, φ (L *ᵥ u) ∂std _ ≤ ε * Y.size + K * Y.standardSecondMomentWithError c + ∫ s, χ s ∂std I + η := by
  have := hm .A
  have := hm .M
  obtain ⟨δ, p, rfl⟩ : ∃ δ > 0, ε = 78 * δ := ⟨ε / 78, by positivity, by ring⟩
  obtain ⟨KA, a, A⟩ := exists_loss_le.{0, v} m .A (hm _) p
  obtain ⟨KM, b, B⟩ := exists_loss_le.{0, v} m .M (hm _) p
  obtain ⟨v, hv, ev⟩ : ∃ v ≥ 0, v = (12 + 2 * m .A) * (m .A)⁻¹ := ⟨_, by positivity, rfl⟩
  obtain ⟨δ', p', l⟩ := exists_pos_mul_lt p (3 * v)
  obtain ⟨KA', a', A'⟩ := exists_loss_le.{0, v} m .A (hm _) p'
  obtain ⟨K₂, k₂, second⟩ := exists_round.{0, v} hm .M (w := 12 + 2 * m .M + (1 + KA + KM + v * (1 + m .A))) (ε := 2 * δ) (by positivity) (by positivity)
  obtain ⟨K₁, k₁, first⟩ := exists_round.{u, v} hm .A (w := 3 * v * (12 + 2 * m .A) + (K₂ + 3 * v * KA')) (ε := 13 * δ) (by positivity) (by positivity)
  refine ⟨K₁, k₁, fun Y c φ ψ χ s s' η hη => ?_⟩
  obtain ⟨n, L, c₁, l₁, H₁⟩ := first Y c s' _ (half_pos hη)
  have sp := (Spreads.homogeneous (k := 1) ((Y.pull L).tame_lossOn c₁ .A).1 (lossOn_nonneg _ _ _) fun t s => by
    simp only [lossOn, outerProduct_smul_smul, instabilitySmul _ _ _ (sq_nonneg t), (bilin_second _).expand, smul_eq_mul]; ring).1
  obtain ⟨k, L', c₂, l₂, H₂⟩ := second (Y.pull L) c₁ ((s.comp L).add (sp.mul hv)) _ (half_pos hη)
  refine ⟨k, L * L', c₂, l₁.le.trans l₂, ?_⟩
  simp only [← pull_pull, ← mulVec_mulVec, varianceDefect_eq, sum_sides (σ := .A) (τ := .M) (by simp)]
  generalize Y.pull L = Z at H₁ H₂ ⊢
  have e u : Z.lossOn c₁ .A (L' *ᵥ u) = (Z.pull L').lossOn c₁ .A u := by simp [lossOn, push_outerProduct]
  have := s.1
  have := s.2
  simp (disch := fun_prop) only [mean_add, integral_const_mul, e, normalMoment_one] at H₂
  generalize Z.pull L' = Z' at H₂ ⊢
  have := Z.size_nonneg
  have D := mul_le_mul_of_nonneg_left (Z'.defect_le_of_le l₂ .A) (show 0 ≤ 12 + 2 * m .A by positivity)
  rw [← mul_assoc, ← ev] at D
  linear_combination H₁ + H₂ + A Z' c₂ + B Z' c₂ + D + 3 * v * A' Z c₁ + Z.size * l.le +
    (12 + 2 * m .M) * Z'.instabilityBound_nonneg c₂ + (1 + KA + KM + v * (1 + m .A)) * Z'.defect_nonneg c₂ .M + 3 * v * (12 + 2 * m .A) * Z.instabilityBound_nonneg c₁ +
    (K₂ + 3 * v * KA') * Z.defect_nonneg c₁ .A

end System
end GaussianFoundations.Points.Construction.Plane
