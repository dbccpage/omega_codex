import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.Minimax

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open MeasureTheory ProbabilityTheory Matrix Mixture Filter Walk
open scoped Matrix.Norms.Elementwise
universe u v

namespace System
variable {I C : Type*} [Fintype I] [Preorder C] {m : Side → ℝ} (Y : System I C m) (c : C) (σ τ : Side) (s t s' t' : Fin 2 → ℝ)

def surplus (L : Matrix I (Fin 2) ℝ) : ℝ :=
  second (Y.law c) (outerProductOnSide σ (L *ᵥ s) (L *ᵥ t)) (outerProductOnSide τ (L *ᵥ s') (L *ᵥ t')) - second Y.base (outerProductOnSide σ (L *ᵥ s) (L *ᵥ t)) (outerProductOnSide τ (L *ᵥ s') (L *ᵥ t'))

@[fun_prop] theorem tame_surplus : Tame (Y.surplus c σ τ s t s' t') := by unfold surplus; fun_prop

variable [DecidableEq I]

theorem integral_surplus : ∫ x, Y.surplus c σ τ s t s' t' (frame x) ∂std _ =
    (s ⬝ᵥ t) * (s' ⬝ᵥ t') * (second (Y.law c) (unit σ) (unit τ) - second Y.base (unit σ) (unit τ)) +
      ((s ⬝ᵥ s') * (t ⬝ᵥ t') + (s ⬝ᵥ t') * (t ⬝ᵥ s')) * (cross (Y.law c) σ τ - cross Y.base σ τ) := by
  simp (disch := fun_prop) only [surplus, mean_sub, Y.symm_base.integral_frame, (Y.symm_law c).integral_frame]; ring

variable {s t s' t'} in
theorem abs_integral_surplus (a : s ⬝ᵥ s = 1) (b : t ⬝ᵥ t = 1) (a' : s' ⬝ᵥ s' = 1) (b' : t' ⬝ᵥ t' = 1) :
    |∫ x, Y.surplus c σ τ s t s' t' (frame x) - (if σ = τ then 0 else (s ⬝ᵥ s') * (t ⬝ᵥ t') + (s ⬝ᵥ t') * (t ⬝ᵥ s')) *
      Y.surplus c .A .M ![1, 0] ![0, 1] ![1, 0] ![0, 1] (frame x) ∂std _| ≤ 3 * Y.varianceDefect c := by
  have U {s t : Fin 2 → ℝ} (a : s ⬝ᵥ s = 1) (b : t ⬝ᵥ t = 1) : |s ⬝ᵥ t| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by simpa only [a, b, mul_one] using dot_sq_le s t)
  have S (μ : Mixture (Mats I)) (h : ∀ σ, second μ (unit σ) (unit σ) ≤ Y.heat c (unit σ)) : |second μ (unit σ) (unit τ)| ≤ Y.standardSecondMomentWithError c := by
    have p := second_nonneg μ (unit σ + unit τ)
    have q := second_nonneg μ (unit σ - unit τ)
    have r σ := (h σ).trans (le_of_add_le_of_nonneg_left (Y.le_instabilityBound c σ) (second_nonneg ..))
    simp only [(bilin_second _).expand, second_comm _ (unit τ) (unit σ)] at p q
    exact abs_le.2 ⟨by linarith [r σ, r τ], by linarith [r σ, r τ]⟩
  rw [mean_sub (by fun_prop) (by fun_prop), integral_const_mul, integral_surplus, integral_surplus, add_sub_assoc]
  refine (abs_add_le ..).trans ((add_le_add (b := Y.varianceDefect c + Y.varianceDefect c) (d := Y.varianceDefect c) ?_ ?_).trans_eq (by ring))
  · grw [abs_mul, abs_mul, U a b, U a' b', abs_sub, S _ fun σ => Y.law_le c (pos_unit σ), S _ fun σ => Y.base_le c (pos_unit σ), Y.instabilityBound_le_totalDefect]; simp
  split_ifs with e
  · grw [← e, zero_mul, sub_zero, abs_mul, abs_add_le, abs_mul, abs_mul, U a a', U b b', U a b', U b a']; linarith [Y.abs_cross_sub_le c σ, Y.le_varianceDefect c σ]
  have this (μ : Mixture (Mats I)) : cross μ σ τ = cross μ .A .M := by
    cases σ <;> cases τ <;> first | contradiction | rfl | exact eval_congr' fun _ _ => trace_mul_comm ..
  simpa [this] using (Y.instabilityBound_nonneg c).trans (Y.instabilityBound_le_totalDefect c)

end System

theorem exists_sample (m : Side → ℝ) : ∃ R : ℕ → ℝ, ∀ ε > 0, ∃ K : ℝ, ∀ {I : Type u} {C : Type v} [Fintype I] [DecidableEq I] [Preorder C]
    (Y : System I C m) (c : C) (scale : ℝ) (T : Finset (Fin 2 → ℝ)) {J : Type} [Finite J] (f : J → (I → ℝ) → ℝ) (k : J → ℕ),
    (∀ u ∈ T, u ⬝ᵥ u = 1) → (∀ j, Continuous (f j) ∧ 0 ≤ f j ∧ ∀ (t : ℝ) s, f j (t • s) = t ^ (4 * k j) * f j s) → ∀ η > 0,
    let gauss (f : (I → ℝ) → ℝ) := ∫ ξ, f (scale • ξ) ∂.pi fun _ : I => gaussianReal 0 1
    let X σ : Mats I := Pi.single σ (scale ^ 2 • 1)
    let small := ε * ∑ σ, gauss (fun s => second Y.base (outerProductOnSide σ s s) (outerProductOnSide σ s s)) + K * ∑ σ, (Y.heat c (X σ) + second Y.err (X σ) (X σ)) + η
    ∃ (P : Mixture (C × Matrix I (Fin 2) ℝ)) (D : ℝ), P.eval (fun _ => 1) = 1 ∧ (∀ p ∈ P.support, c ≤ p.1 ∧ ∀ i j, ∃ q : ℚ, p.2 i j = q) ∧
      (∀ u ∈ T, P.eval (fun p => Y.loss p.1 (p.2 *ᵥ u)) ≤ small) ∧
      (∀ u ∈ T, ∀ j, P.eval (fun p => f j (p.2 *ᵥ u)) ∈ Set.Icc (gauss (f j) - η) (R (k j) * gauss (f j) + η)) ∧
      ∀ σ τ, ∀ s ∈ T, ∀ t ∈ T, ∀ s' ∈ T, ∀ t' ∈ T,
        |(P.eval fun p => let Ξ := outerProductOnSide σ (p.2 *ᵥ s) (p.2 *ᵥ t); let Ξ' := outerProductOnSide τ (p.2 *ᵥ s') (p.2 *ᵥ t')
          second (Y.law p.1) Ξ Ξ' - second Y.base Ξ Ξ') - if σ = τ then 0 else D * ((s ⬝ᵥ s') * (t ⬝ᵥ t') + (s ⬝ᵥ t') * (t ⬝ᵥ s')) / 2| ≤ small := by
  refine ⟨(normalMoment · ^ 2), fun ε pos => ?_⟩
  by_cases hm : ∀ σ, 0 < m σ; swap
  · exact ⟨0, fun Y => (hm Y.m_pos).elim⟩
  obtain ⟨K, hK, H⟩ := System.exists_filter.{u, v} hm (show 0 < ε / 3 by positivity)
  refine ⟨3 * K, fun {I C} _ _ _ Y c scale T J _ f k one hf η hη => ?_⟩
  intro gauss X small
  obtain ⟨l, ne, H⟩ := H Y c (scale • 1)
  have e : small = 3 * (ε / 3 * (Y.pull (K := I) (scale • 1)).size + K * (Y.pull (K := I) (scale • 1)).standardSecondMomentWithError c) + η := by
    have this σ : push (scale • 1 : Matrix I I ℝ) (unit σ) = X σ := funext fun τ => by by_cases h : τ = σ <;> simp [push, unit, X, h, smul_smul, sq]
    simp only [small, gauss, System.size, System.bulk, System.standardSecondMomentWithError, System.pull_base, System.pull_chainInstability, System.pull_err, push_outerProduct, this, smul_mulVec, one_mulVec]
    rw [integral_finsetSum _ fun _ _ => Tame.integrable (by fun_prop)]; ring
  have U {φ : (I → ℝ) → ℝ} (p : Continuous φ) {u} (h : u ∈ T) {n} (L : Matrix I (Fin n) ℝ) :
      ∫ x, φ ((L * frame x) *ᵥ u) ∂std (Fin n × Fin 2) = ∫ s, φ (L *ᵥ s) ∂std _ := by
    simpa only [one u h, Real.sqrt_one, one_smul, mulVec_mulVec] using integral_frame (f := fun s => φ (L *ᵥ s)) u (Continuous.measurable (by fun_prop))
  have A (Φ : C × Matrix I (Fin 2) ℝ → ℝ) (t : ∀ c, Tame fun L => Φ (c, L))
      (h : ∀ c n (L : Matrix I (Fin n) ℝ), ∫ x, Φ (c, L * frame x) ∂std (Fin n × Fin 2) ≤ 3 * (Y.pull L).varianceDefect c) : ∀ᶠ P in l, P.eval Φ ≤ small :=
    (H Φ small ⟨t, 3, by simp, _, _, _, .const 0, .const 0, by simpa [e], by simpa⟩).mono fun _ => le_of_lt
  let D (p : C × Matrix I (Fin 2) ℝ) := Y.surplus p.1 .A .M ![1, 0] ![0, 1] ![1, 0] ![0, 1] p.2
  suffices ∀ᶠ P in l, _ from let ⟨P, p, q⟩ := (ne.and_eventually this).exists; ⟨P, 2 * P.eval D, p.1, p.2, q⟩
  simp only [eventually_and, eventually_all_finset]
  refine ⟨fun u h => A _ (fun c => (Y.tame_loss c).comp (by fun_prop)) fun c n L => ?_, fun u h => eventually_all.2 fun j => ?_, eventually_all.2 fun σ => eventually_all.2 fun τ => ?_⟩
  · have : (Y.pull L).varianceDefect c = ∫ s, Y.loss c (L *ᵥ s) ∂std _ + (Y.pull L).standardSecondMomentWithError c := by simp [System.varianceDefect, System.loss, push_outerProduct]
    linarith [U (Y.tame_loss c).1 h L, (Y.pull L).instabilityBound_nonneg c, (Y.pull L).instabilityBound_le_totalDefect c]
  · obtain ⟨up, down⟩ := Spreads.homogeneous (hf j).1 (hf j).2.1 (hf j).2.2
    filter_upwards [H (fun p => f j (p.2 *ᵥ u)) (normalMoment (k j) ^ 2 * gauss (f j) + η) ⟨fun _ => up.1.comp (by fun_prop), 0, le_rfl, _, _, _, up,
      up.mul (normalMoment_nonneg _), by simpa [integral_const_mul, smul_mulVec, gauss, sq, mul_assoc], fun _ _ L => by simpa using (U up.1.1 h L).le⟩,
      H (fun p => -f j (p.2 *ᵥ u)) (-gauss (f j) + η) ⟨fun _ => down.1.comp (by fun_prop), 0, le_rfl, _, _, _, down, down,
      by simpa [integral_neg, smul_mulVec, gauss], fun _ _ L => by simpa using (U down.1.1 h L).le⟩] with P p q
    exact ⟨by rw [eval_fun_neg] at q; linarith, p.le⟩
  simp only [eventually_all_finset]
  intro s a t b s' a' t' b'
  let Φ (p : C × Matrix I (Fin 2) ℝ) := Y.surplus p.1 σ τ s t s' t' p.2 - (if σ = τ then 0 else (s ⬝ᵥ s') * (t ⬝ᵥ t') + (s ⬝ᵥ t') * (t ⬝ᵥ s')) * D p
  have tΦ c : Tame fun L => Φ (c, L) := by simp only [Φ, D]; fun_prop
  have B c n (L : Matrix I (Fin n) ℝ) : |∫ x, Φ (c, L * frame x) ∂std (Fin n × Fin 2)| ≤ 3 * (Y.pull L).varianceDefect c := by
    simpa only [Φ, D, System.surplus, System.pull_law, System.pull_base, push_outerProduct, mulVec_mulVec] using
      (Y.pull L).abs_integral_surplus c σ τ (one _ a) (one _ b) (one _ a') (one _ b')
  filter_upwards [A Φ tΦ fun c n L => le_of_abs_le (B c n L),
    A (-Φ ·) (fun c => (tΦ c).neg) fun c n L => by rw [integral_neg]; exact (neg_le_abs _).trans (B c n L)] with P p q
  refine le_of_eq_of_le (congrArg abs ?_) (abs_le'.2 ⟨p, eval_fun_neg P Φ ▸ q⟩)
  conv_rhs => rw [eval_fun_sub, eval_const_mul]
  congr 1; split_ifs <;> ring

end GaussianFoundations.Points.Construction.Plane
