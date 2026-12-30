import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

noncomputable section
namespace SteinbergForms.Minors
open Finset Polynomial Metric Real
open scoped InnerProductSpace

variable {R E : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exists_blaschke (B : Rˣ) {C : ℝ} (h : ∀ z : ℂ, 1 ≤ ‖z - 1‖ → ∃ U : Rˣ, U = 1 - z • B.1 ∧ ‖U⁻¹.1‖ ≤ C) (S : Finset ℝ) (pos : ∀ s ∈ S, 0 < s) :
    ∃ G, aeval B.1 ((∏ s ∈ S, (1 + s • X)) * X ^ 2 : ℝ[X]) * G = aeval B.1 (∏ s ∈ S, (1 - s • X) : ℝ[X]) ∧
      ‖G - B⁻¹ * B⁻¹‖ ≤ 2 * C * C * ∑ s ∈ S, s := by
  have unit (z : ℂ) (n : z ≠ 0) (l : ‖z‖ ≤ 1) : ∃ U : Rˣ, U = z • 1 + (1 - z) • B.1 ∧ ‖U⁻¹.1‖ ≤ ‖z‖⁻¹ * C := by
    obtain ⟨U, e, k⟩ := h (1 - z⁻¹) (by simpa [one_le_inv₀, n])
    exact ⟨Units.mk0 z n • U, by simp [e, smul_sub, smul_smul, mul_sub, n]; module, by simp [norm_smul, Units.smul_def]; gcongr⟩
  let W (z : ℂ) := Ring.inverse (z • 1 + (1 - z) • B.1)
  have diff : DifferentiableOn ℂ W (closedBall 0 1) := .inverse (by fun_prop) fun z l =>
    (eq_or_ne z 0).elim (by simp +contextual) fun n => (unit z n (by simpa using l)).imp fun _ => And.left
  have mean {f : ℂ → R} (d : DifferentiableOn ℂ f (closedBall 0 1)) : circleAverage f 0 1 = f 0 := (d.diffContOnCl_ball (by simp)).circleAverage
  let Calc (H : R) := ∃ Q : ℂ → R, ∃ f : ℂ → ℂ, DifferentiableOn ℂ Q (closedBall 0 1) ∧ DifferentiableOn ℂ f (closedBall 0 1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ 1 ∧ H * W z⁻¹ = f z • W z⁻¹ + z • Q z
  have bound {H} : Calc H → ‖H * B⁻¹‖ ≤ C := fun ⟨Q, f, q, _, e⟩ => by
    have d : DifferentiableOn ℂ (fun z => z • Q z) (closedBall 0 1) := by fun_prop
    have : circleAverage (fun z => H * W z⁻¹ - z • Q z) 0 1 = H * B⁻¹ := by
      rw [circleAverage_fun_sub _ ((d.continuousOn.mono sphere_subset_closedBall).circleIntegrable zero_le_one),
        circleAverage_zero_one_congr_inv (f := (H * W ·)), mean d, mean (diff.const_mul H)]
      · simp [W]
      · exact ((diff.const_mul H).continuousOn.comp (continuousOn_inv₀.mono (by simp)) (by simp +contextual [Set.MapsTo])).circleIntegrable zero_le_one
    rw [← this, circleAverage, norm_smul, norm_inv, inv_mul_le_iff₀' (by simp [pi_pos])]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t _ => ?_).trans (by simp)
    obtain ⟨U, u, l⟩ := unit (circleMap 0 1 t)⁻¹ (by simp) (by simp)
    obtain ⟨a, b⟩ := e (circleMap 0 1 t) (by simp)
    grw [b, add_sub_cancel_right, norm_smul, a]; simpa [W, ← u] using l
  suffices ∃ H, Calc H ∧ Commute B.1 H ∧ aeval B.1 (∏ s ∈ S, (1 + s • X) : ℝ[X]) * H = aeval B.1 (∏ s ∈ S, (1 - s • X) : ℝ[X]) ∧
      ‖H * B⁻¹ * B⁻¹ - B⁻¹ * B⁻¹‖ ≤ 2 * C * C * ∑ s ∈ S, s by
    obtain ⟨H, -, c, e, l⟩ := this
    exact ⟨_, by simp [← e, sq, mul_assoc, c.left_comm, -map_prod], l⟩
  induction S using Finset.cons_induction with
  | empty => exact ⟨1, ⟨0, 1, by fun_prop, by fun_prop, by simp⟩, by simp⟩
  | cons s S _ ih =>
    obtain ⟨p, pos⟩ := forall_mem_cons .. |>.1 pos
    obtain ⟨H, k, c, e, l⟩ := ih pos
    obtain ⟨V, v, small⟩ := h (-s) (by norm_cast; simp [le_abs, p.le])
    replace v : V.1 = 1 + (s : ℂ) • B.1 := by simpa using v
    have inv : V⁻¹.1 + (s : ℂ) • (V⁻¹.1 * B) = 1 := by simpa only [v, mul_add, mul_one, mul_smul_comm] using V.inv_mul
    have ne (z) (m : z ∈ closedBall (0 : ℂ) 1) : 1 - z + s ≠ 0 := fun e => by
      have := congr(($e).re); simp at this m; linarith [z.re_le_norm]
    refine ⟨((2 : ℂ) • V⁻¹.1 - 1) * H, ?_, ((Commute.units_inv_right (by simp [v, Commute.smul_right])).smul_right _ |>.sub_right (.one_right _)).mul_right c, ?_, ?_⟩
    · obtain ⟨Q, f, _, _, k⟩ := k
      refine ⟨fun z => (f z * (2 * s) / (1 - z + s)) • V⁻¹.1 + ((2 : ℂ) • V⁻¹.1 - 1) * Q z, fun z => f z * ((1 - z - s) / (1 - z + s)),
        by fun_prop (disch := assumption), by fun_prop (disch := assumption), fun z o => ⟨?_, ?_⟩⟩
      · grw [norm_mul, (k z o).1, one_mul, norm_div]
        exact div_le_one_of_le₀ (Real.sqrt_le_sqrt (by simp [Complex.normSq]; nlinarith [z.re_le_norm])) (norm_nonneg _)
      have n : z ≠ 0 := by rintro rfl; simp at o
      have := ne z (by simp [o])
      obtain ⟨U, u, -⟩ := unit z⁻¹ (by simpa) (by simp [o])
      have a := congr(V⁻¹.1 * $(U.mul_inv)); have b := congr($inv * U⁻¹.1)
      rw [mul_assoc, (k z o).2]; simp only [W, ← u, Ring.inverse_unit]
      simp only [u, add_mul, mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, one_mul, mul_one] at a b ⊢
      linear_combination (norm := skip) (2 * f z * z * s / (1 - z + s)) • a + (2 * f z * (1 - z) / (1 - z + s)) • b
      match_scalars <;> field_simp <;> ring
    · have : aeval B.1 (1 + s • X : ℝ[X]) * ((2 : ℂ) • V⁻¹.1 - 1) = aeval B.1 (1 - s • X : ℝ[X]) := by
        simp only [map_add, map_sub, map_one, map_smul, aeval_X, ← Complex.coe_smul, ← v, mul_sub, mul_smul_comm, V.mul_inv, mul_one]; rw [v]; module
      rw [prod_cons, prod_cons, mul_comm (1 + _), map_mul, mul_assoc, ← mul_assoc _ _ H, this, ← mul_assoc, ← map_mul, mul_comm _ (1 - _), map_mul, mul_assoc, e, map_mul]
    · have : ((2 : ℂ) • V⁻¹.1 - 1) * H * B⁻¹ * B⁻¹ - H * B⁻¹ * B⁻¹ = (-2 * s : ℂ) • (V⁻¹.1 * (H * B⁻¹)) := by
        have := congr($inv * (H * B⁻¹ * B⁻¹))
        simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc, one_mul, c.left_comm, Units.mul_inv_cancel_left] at this ⊢
        linear_combination (norm := module) (2 : ℂ) • this
      have p' := (norm_nonneg _).trans small
      grw [norm_sub_le_norm_sub_add_norm_sub _ (H * B⁻¹ * B⁻¹), this, l, norm_smul, norm_mul_le V⁻¹.1, small, bound k]
      exact le_of_eq (by simp [abs_of_pos p, -cons_eq_insert]; ring)

def NearPositive (δ : ℝ) (A : E →L[ℂ] E) : Prop := ∀ x, ‖x‖ = 1 → ∃ t : ℝ, 1 ≤ t ∧ ‖⟪x, A x⟫_ℂ - t‖ ≤ δ

theorem exists_unit_of_inner {A : E →L[ℂ] E} {c : ℝ} (p : 0 < c) (h : ∀ x, ‖x‖ = 1 → c ≤ ‖⟪x, A x⟫_ℂ‖) : ∃ U : (E →L[ℂ] E)ˣ, U = A ∧ ‖U⁻¹.1‖ ≤ c⁻¹ := by
  replace h (x) : ‖x‖ ^ 2 * c ≤ ‖⟪A x, x⟫_ℂ‖ := by
    obtain rfl | n := eq_or_ne x 0
    · simp
    · simpa [le_inv_mul_iff₀, n, sq, mul_assoc, norm_inner_symm x, inner_smul_left, inner_smul_right] using h _ (norm_smul_inv_norm (𝕜 := ℂ) n)
  obtain ⟨U, rfl⟩ := A.isUnit_of_forall_le_norm_inner_map (c := ⟨c, p.le⟩) p h
  refine ⟨U, rfl, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => (le_inv_mul_iff₀ p).2 ?_⟩
  have l := (h (U⁻¹.1 x)).trans (norm_inner_le_norm ..)
  rw [show U.1 (U⁻¹.1 x) = x from congr($U.mul_inv x)] at l
  obtain e | e := (norm_nonneg (U⁻¹.1 x)).eq_or_lt; exacts [by simp [← e], by nlinarith]

theorem exists_resolvent {a : ℕ} (n : a ≠ 0) : ∃ δ > 0, ∃ C, ∀ A : E →L[ℂ] E, NearPositive δ A →
    (∃ U : (E →L[ℂ] E)ˣ, U = A ∧ ‖U⁻¹.1‖ ≤ 2) ∧ ∀ z : ℂ, 1 ≤ ‖z - 1‖ → ∃ U : (E →L[ℂ] E)ˣ, U = 1 - z • A ^ a ∧ ‖U⁻¹.1‖ ≤ C := by
  obtain ⟨κ, p, near⟩ := Metric.continuous_iff.1 (continuous_pow (M := ℂ) a) 1 1 one_pos
  obtain ⟨δ, d, e⟩ : ∃ δ > 0, δ * (2 * (1 + κ)) = κ := ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  refine ⟨δ, d, δ⁻¹ ^ a, fun A h => ⟨by
    simpa using exists_unit_of_inner (A := A) (c := 2⁻¹) (by simp) fun x o => by
      obtain ⟨t, l, k⟩ := h x o
      have := norm_le_insert ⟪x, A x⟫_ℂ t
      rw [Complex.norm_of_nonneg (by linarith)] at this; nlinarith, fun z l => ?_⟩⟩
  have k {ρ : ℂ} (r : ρ ^ a = z) : ∃ U : (E →L[ℂ] E)ˣ, U = 1 - ρ • A ∧ ‖U⁻¹.1‖ ≤ δ⁻¹ := exists_unit_of_inner d fun x o => by
    obtain ⟨t, one, k⟩ := h x o
    have far : κ ≤ ‖ρ * t - 1‖ := not_lt.1 fun c => by
      replace c := near (ρ * t) (by rwa [dist_eq_norm])
      have u := one_le_pow₀ one (n := a)
      have := norm_sub_le ((ρ * t) ^ a - 1) (t ^ a - 1 : ℝ)
      rw [show (ρ * t) ^ a - 1 - (t ^ a - 1 : ℝ) = (t ^ a : ℝ) * (z - 1) by rw [← r]; push_cast; ring, norm_mul, Complex.norm_of_nonneg (by linarith),
        Complex.norm_of_nonneg (by linarith)] at this
      rw [one_pow, dist_eq_norm] at c; nlinarith
    have u := norm_add_le ⟪x, (1 - ρ • A) x⟫_ℂ (ρ * (⟪x, A x⟫_ℂ - t))
    grw [show ⟪x, (1 - ρ • A) x⟫_ℂ + ρ * (⟪x, A x⟫_ℂ - t) = -(ρ * t - 1) by simp [o, inner_sub_right, inner_smul_right]; ring, norm_neg, norm_mul ρ (_ - _), k] at u
    have v := norm_le_insert' (ρ * t) 1
    grw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_one, ← le_mul_of_one_le_right (norm_nonneg _) one] at v
    have : δ ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero n)
  have prim := Complex.isPrimitiveRoot_exp a n
  have f := (prim.map_of_injective (C_injective (R := ℂ))).pow_sub_pow_eq_prod_sub_mul 1 (ρ • X) (Nat.pos_of_ne_zero n)
  suffices ∃ U : (E →L[ℂ] E)ˣ, U = aeval A (∏ ζ ∈ nthRootsFinset a (1 : ℂ[X]), (1 - ζ * ρ • X)) ∧ ‖U⁻¹.1‖ ≤ δ⁻¹ ^ #(nthRootsFinset a (1 : ℂ[X])) by
    rw [← f, (prim.map_of_injective (C_injective (R := ℂ))).card_nthRootsFinset] at this; simpa [_root_.smul_pow] using this
  refine induction_on' (nthRootsFinset a (1 : ℂ[X])) ⟨1, by simp, by simpa using! ContinuousLinearMap.norm_id_le⟩ fun ζ S m _ new ⟨U, u, l⟩ => ?_
  rw [mem_nthRootsFinset (Nat.pos_of_ne_zero n)] at m
  obtain ⟨ζ, -, rfl⟩ := Polynomial.isUnit_iff.1 (.of_pow_eq_one m n)
  obtain ⟨V, v, k⟩ := @k (ρ * ζ) (by simp [mul_pow, C_injective (a₁ := ζ ^ a) (a₂ := 1) (by simpa)])
  exact ⟨V * U, by rw [prod_insert new, map_mul, ← u]; simp [v, ← smul_eq_C_mul, mul_smul],
    by grw [mul_inv_rev, Units.val_mul, norm_mul_le, l, k, card_insert_of_notMem new, pow_succ]⟩

end SteinbergForms.Minors
