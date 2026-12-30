import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.System
open MeasureTheory ProbabilityTheory Matrix Mixture Filter Topology Walk
open scoped Matrix.Norms.Elementwise
variable {E I K C : Type*} [NormedAddCommGroup E] [Fintype I] [Fintype K] [Preorder C] {m : Side → ℝ} (Y : System I C m) (c : C) {X Δ : Mats I} {η : ℝ}

theorem exists_settled (p : X.Pos) (pos : 0 < η) : ∃ c' ≥ c, Y.heat c' X ≤ Y.heat c X + η ∧ Y.heat c' X ≤ second (Y.law c') X X + η ∧ ∀ X' : Mats I, X'.Pos →
    Y.heat c X - second (Y.law c) X X ≤
      3 * (Y.heat c X' - second (Y.law c) X' X') + 3 * (second (Y.law c') (X - X') (X - X') - second (Y.law c) (X - X') (X - X')) + η := by
  obtain ⟨ε, q, l⟩ := Eventually.exists_gt (((by fun_prop : Continuous fun ε : ℝ => ε + 2 * (ε * √(Y.heat c X - second (Y.law c) X X)) + 3 * ε ^ 2).tendsto' 0 0
    (by simp)).eventually_le_const pos)
  obtain ⟨c', le, a, b⟩ := Y.settle c p q
  have A {X} p := Real.sq_sqrt (sub_nonneg.2 (Y.law_le c (X := X) p))
  have B X := Real.sq_sqrt (sub_nonneg.2 (Y.second_mono X le))
  have r := Real.sqrt_nonneg (Y.heat c X - second (Y.law c) X X)
  refine ⟨c', le, by nlinarith, ?_, fun X' p' => ?_⟩
  · have := b 0 pos_zero
    simp only [gaussianSecondMoment_zero, (bilin_second _).expand.2.2.2.2.2.2, sub_zero, Real.sqrt_zero] at this
    linarith [A p, B X, mul_le_mul_of_nonneg_left this r, sq_nonneg ε,
      sq_nonneg (√(Y.heat c X - second (Y.law c) X X) - √(second (Y.law c') X X - second (Y.law c) X X))]
  · have H (x y : ℝ) : (x + y + ε) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + ε ^ 2) := by linarith [sq_nonneg (x - y), sq_nonneg (x - ε), sq_nonneg (y - ε)]
    linarith [(pow_le_pow_left₀ r (b X' p') 2).trans (H ..), A p, A p', B (X - X'), mul_nonneg q.le r]

def cost (Δ X : Mats I) : ℝ := Y.heat c (X + Δ) - bracket m (Y.law c) Δ Δ / 2 + 2 * Y.ν Δ X + Y.ν Δ Δ

def best (Δ X : Mats I) : ℝ := ⨅ c' : Set.Ici c, Y.cost c' Δ X

@[simp] theorem cost_penalisedSecondMoment_zero : Y.cost c 0 X = Y.heat c X := by simp [cost, Y.bilin_ν.expand, (bilin_bracket _).expand]

@[fun_prop] theorem cost_tame_penalisedInstability {Δ X : E → Mats I} (a : Tame Δ) (b : Tame X) (d : ∀ x, (Δ x).Pos) (p : ∀ x, (X x).Pos) : Tame fun x => Y.cost c (Δ x) (X x) :=
  (((Y.tame_gaussianSecondMoment c (b.add a) fun x => pos_add (p x) (d x)).sub (by fun_prop)).add (by fun_prop)).add (by fun_prop)

def Short (Δ Ξ : Mats I) : Prop := ∀ c c', c ≤ c' →
  6 * (second (Y.law c') Ξ Ξ - second (Y.law c) Ξ Ξ) ≤ bracket m (Y.law c') Δ Δ - bracket m (Y.law c) Δ Δ

section
variable (d : Δ.Pos) (p : X.Pos)
include d p

theorem add_bracket_le_penalisedInstability_for_cost : Y.heat c X + bracket m (Y.law c) Δ Δ / 2 ≤ Y.cost c Δ X := by
  rw [cost]; linarith [Y.chainInstability_add_bracket_le c p d, Y.bracket_nonneg c d p]

theorem le_penalisedSecondMoment_for_cost (c' : Set.Ici c) : Y.heat c X ≤ Y.cost c' Δ X := by linarith [Y.add_bracket_le_penalisedInstability_for_cost c' d p, Y.bracket_nonneg c' d d, Y.instabilityMono c'.2 p]

theorem le_best : Y.heat c X ≤ Y.best c Δ X := le_ciInf (Y.le_penalisedSecondMoment_for_cost c d p)

theorem best_le {c'} (l : c ≤ c') : Y.best c Δ X ≤ Y.cost c' Δ X := ciInf_le ⟨_, Set.forall_mem_range.2 (Y.le_penalisedSecondMoment_for_cost c d p)⟩ ⟨c', l⟩

theorem exists_touch (pos : 0 < η) : ∃ c' ≥ c, Y.heat c' X ≤ Y.best c Δ X + η ∧ ∃ ℓ : Mats I → ℝ, IsLinearMap ℝ ℓ ∧ ∀ Ξ,
    let r := Y.best c Δ X + ℓ Ξ + second (Y.law c') Ξ Ξ + η
    2 * Y.ν Δ (X + Ξ) + Y.ν Δ Δ - Y.cost c Δ X ≤ r ∧ ((X + Ξ).Pos → Y.Short Δ Ξ → Y.best c Δ (X + Ξ) ≤ r) := by
  have q : 0 < η / 8 := by positivity
  obtain ⟨a, A⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (Y.best c Δ X) q)
  obtain ⟨b, ab, B, S, -⟩ := Y.exists_settled a (pos_add p d) q
  have mono : bracket m (Y.law a) Δ Δ ≤ bracket m (Y.law b) Δ Δ := Y.bracket_mono ab d d
  have near : Y.cost b Δ X ≤ Y.best c Δ X + η / 4 := by simp only [cost] at A ⊢; linarith
  have low := Y.add_bracket_le_penalisedInstability_for_cost b d p
  have L := Y.law_le b (pos_add p d)
  refine ⟨b, a.2.trans ab, by linarith [Y.bracket_nonneg b d d], fun Ξ => 2 * second (Y.law b) (X + Δ) Ξ + 2 * Y.ν Δ Ξ, ?_, fun Ξ => ?_⟩
  · constructor <;> intros <;> simp only [Y.bilin_ν.expand, (bilin_second _).expand, smul_eq_mul] <;> ring
  have e : second (Y.law b) (X + Ξ + Δ) (X + Ξ + Δ) = second (Y.law b) (X + Δ) (X + Δ) + 2 * second (Y.law b) (X + Δ) Ξ + second (Y.law b) Ξ Ξ := by
    simp only [(bilin_second _).expand, second_comm _ Ξ X, second_comm _ Ξ Δ]; ring
  have n := (Y.bilin_ν.2 Δ).1 X Ξ
  rw [cost] at near low
  refine ⟨by linarith [Y.best_le c d p le_rfl, Y.gaussianSecondMoment_nonneg b p, second_nonneg (Y.law b) (X + Ξ + Δ)], fun p' short => ?_⟩
  obtain ⟨b', l, U, -, T⟩ := Y.exists_settled b (pos_add p' d) q
  specialize T _ (pos_add p d)
  rw [show X + Ξ + Δ - (X + Δ) = Ξ by abel] at T
  refine (Y.best_le c d p' (a.2.trans (ab.le.trans l))).trans ?_
  rw [cost]; linarith [short _ _ l]

end

theorem measurable_best [MeasurableSpace E] [BorelSpace E] {Δ X : E → Mats I} (a : Tame Δ) (b : Tame X) (d : ∀ x, (Δ x).Pos) (p : ∀ x, (X x).Pos) :
    Measurable fun x => Y.best c (Δ x) (X x) :=
  (upperSemicontinuous_ciInf (fun x => ⟨_, Set.forall_mem_range.2 (Y.le_penalisedSecondMoment_for_cost c (d x) (p x))⟩) fun c' => (Y.cost_tame_penalisedInstability c' a b d p).1.upperSemicontinuous).measurable

theorem integrable_best [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] {Δ X : E → Mats I}
    (a : Tame Δ) (b : Tame X) (d : ∀ x, (Δ x).Pos) (p : ∀ x, (X x).Pos) : Integrable (fun x => Y.best c (Δ x) (X x)) μ :=
  integrable_of_le_of_le (Y.measurable_best c a b d p).aestronglyMeasurable (.of_forall fun x => Y.le_best c (d x) (p x))
    (.of_forall fun x => Y.best_le c (d x) (p x) le_rfl) (Y.tame_gaussianSecondMoment c b p).integrable (Y.cost_tame_penalisedInstability c a b d p).integrable

variable (K) in
theorem eventually_short [DecidableEq K] {δ : ℝ} (pos : 0 < δ) : ∀ᶠ Ξ : Mats K in 𝓝 0, ∀ L : Matrix I K ℝ, Y.Short (push L (δ • 1)) (push L Ξ) := by
  let J := Side × K × K
  have H (j : J) : ∀ᶠ Ξ : Mats K in 𝓝 0, 6 * Fintype.card J * Ξ j.1 j.2.1 j.2.2 ^ 2 ≤ δ ^ 2 / m j.1 :=
    (Continuous.tendsto' (((continuous_apply j.1).matrix_elem _ _).pow 2 |>.const_mul _) 0 0 (by simp)).eventually_le_const (by have := Y.m_pos j.1; positivity)
  filter_upwards [eventually_all.2 H] with Ξ h L c c' le
  let e (j : J) : Mats K := outerProductOnSide j.1 (Pi.single j.2.1 1) (Pi.single j.2.2 1)
  let B X X' := second ((Y.pull L).law c') X X' - second ((Y.pull L).law c) X X'
  have b : Bilin B := by
    refine ⟨fun _ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩, fun _ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩⟩ <;> simp only [B, (bilin_second _).expand, smul_eq_mul] <;> ring
  have p X : 0 ≤ B X X := sub_nonneg.2 ((Y.pull L).second_mono X le)
  have S (x : J → Mats K) : B (∑ j, x j) (∑ j, x j) ≤ ∑ j, Fintype.card J * B (x j) (x j) := by
    have := Finset.sum_nonneg (s := .univ) fun i _ => Finset.sum_nonneg (s := .univ) fun j _ => p (x i - x j)
    simp only [b.expand, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, b.sum] at this ⊢
    linarith [Finset.sum_comm (s := .univ) (t := .univ) (f := fun i j => B (x i) (x j))]
  have T c := ((Y.pull L).symm_law c).bracket_eq (m := m) (J := fun _ => K) (J' := fun _ => K) (X := 1) (X' := 1) (fun _ i => Pi.single i 1) (fun _ i => Pi.single i 1)
    (fun _ => by simp [← single_eq_single_vecMulVec_single, sum_single_one]) fun _ => by simp [← single_eq_single_vecMulVec_single, sum_single_one]
  calc _ = 6 * B Ξ Ξ := by simp [B]
    _ ≤ ∑ j : J, δ ^ 2 / m j.1 * B (e j) (e j) := by
      have : Ξ = ∑ j : J, Ξ j.1 j.2.1 j.2.2 • e j := by
        simp only [J, e, outerProductOnSide, Fintype.sum_prod_type, ← single_eq_single_vecMulVec_single]
        funext σ; simpa [Pi.single_apply] using matrix_eq_sum_single (Ξ σ)
      grw [this, S, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by simp only [b.expand, smul_eq_mul]; linarith [mul_le_mul_of_nonneg_right (h j) (p (e j))]
    _ = bracket m ((Y.pull L).law c') (δ • 1) (δ • 1) - bracket m ((Y.pull L).law c) (δ • 1) (δ • 1) := by
      simp only [(bilin_bracket _).expand, T, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, J, Fintype.sum_prod_type, B, e]; congr! 3; ring
    _ = _ := by simp only [pull, bracket_map]

end GaussianFoundations.Points.Construction.Plane.System
