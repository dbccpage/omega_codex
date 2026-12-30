import Gln.GaussianModel.SteinbergRankThree.Separation.Rigidity.BoundedMatrices
import Mathlib.Analysis.SpecificLimits.Basic

namespace SteinbergRankThree.Separation.Rigid
open Filter Topology Matrix
open scoped MatrixGroups

structure ContractsLineExpandsPlane (v l : Vec) (a : SL(3, ℝ)) : Prop where
  one : l ⬝ᵥ v = 1
  le (w) : ‖(l ⬝ᵥ w) • v‖ ≤ ‖w‖
  eq (w) : a • w = (2 : ℝ) • w - (7 / 4 : ℝ) • (l ⬝ᵥ w) • v

variable {v l l' : Vec} {a a' c e : SL(3, ℝ)} {K δ : ℝ}

theorem exists_pinch (h : v ≠ 0) : ∃ l a, ContractsLineExpandsPlane v l a := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖
  have n : v i ≠ 0 := fun e => h (funext fun j => by simpa [e] using hi j)
  have o : Pi.single i (v i)⁻¹ ⬝ᵥ v = 1 := by simp [n]
  obtain ⟨a, e⟩ := exists_stretch two_ne_zero o
  refine ⟨_, a, o, fun w => ?_, fun w => by rw [e]; module⟩
  grw [norm_smul, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi, ← norm_le_pi_norm w i, ← norm_mul]
  rw [single_dotProduct, mul_right_comm, inv_mul_cancel₀ n, one_mul]

namespace ContractsLineExpandsPlane
variable (h : ContractsLineExpandsPlane v l a)
include h

theorem bounded : Bounded 4 a := fun w => by
  grw [h.eq, norm_sub_le, norm_smul, norm_smul, h.le]
  norm_num
  linarith [norm_nonneg w]

theorem sub_le (w) : ‖w - (l ⬝ᵥ w) • v‖ ≤ 2 * ‖w‖ := by grw [norm_sub_le, h.le, two_mul]

theorem parallel (h' : ContractsLineExpandsPlane (c • v) l' a') (b : Bounded K c) (k : 0 ≤ K) (n : ℕ) : Bounded (3 * K) (a' ^ n * c * (a ^ n)⁻¹) := by
  have (w : Vec) : (a' ^ n * c * (a ^ n)⁻¹) • w = c • w - (1 - 8⁻¹ ^ n : ℝ) • (l' ⬝ᵥ c • (w - (l ⬝ᵥ w) • v)) • c • v := by
    induction n generalizing w with
    | zero => simp
    | succ n ih =>
      obtain ⟨w, rfl⟩ := MulAction.surjective a w
      rw [show (a' ^ (n + 1) * c * (a ^ (n + 1))⁻¹) • a • w = a' • (a' ^ n * c * (a ^ n)⁻¹) • w by simp [pow_succ', mul_smul], ih]
      simp only [h.eq, h'.eq]
      simp only [smul_sub, smul_comm c (_ : ℝ), dotProduct_sub, dotProduct_smul (_ : ℝ), h.one, h'.one, smul_eq_mul]
      generalize c • v = p, c • w = q
      module
  intro w
  have t : ‖(1 - 8⁻¹ ^ n : ℝ)‖ ≤ 1 := abs_sub_le_of_nonneg_of_le zero_le_one le_rfl (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  grw [this, norm_sub_le, norm_smul (_ : ℝ), h'.le, t, b w, b _, h.sub_le]
  linarith

theorem step (p : 0 < δ) (d : δ ≤ 1) (he : Close (δ / 32) (e • ·)) {w z : Vec} (hz : z = e • a • w) :
    (δ * ‖(l ⬝ᵥ w) • v‖ < ‖w - (l ⬝ᵥ w) • v‖ → δ * ‖(l ⬝ᵥ z) • v‖ < ‖z - (l ⬝ᵥ z) • v‖ ∧ ‖w - (l ⬝ᵥ w) • v‖ ≤ ‖z - (l ⬝ᵥ z) • v‖) ∧
    (‖w - (l ⬝ᵥ w) • v‖ ≤ δ * ‖(l ⬝ᵥ w) • v‖ → ‖(l ⬝ᵥ z) • v‖ ≤ 2⁻¹ * ‖(l ⬝ᵥ w) • v‖) := by
  have r : ‖z - a • w‖ ≤ δ / 32 * (4 * (‖(l ⬝ᵥ w) • v‖ + ‖w - (l ⬝ᵥ w) • v‖)) := by grw [hz, he _, h.bounded w, ← norm_le_insert']
  obtain ⟨s, rfl⟩ := add_left_surjective (a • w) z
  simp only [add_sub_cancel_left] at r ⊢
  have e : (l ⬝ᵥ (a • w + s)) • v = (4⁻¹ : ℝ) • (l ⬝ᵥ w) • v + (l ⬝ᵥ s) • v := by
    simp only [h.eq, dotProduct_add, dotProduct_sub, dotProduct_smul, h.one, smul_eq_mul]
    module
  have A : ‖(l ⬝ᵥ (a • w + s)) • v‖ ≤ 4⁻¹ * ‖(l ⬝ᵥ w) • v‖ + ‖s‖ := by
    grw [e, norm_add_le, norm_smul, h.le s]
    simp
  have B : ‖(2 : ℝ) • (w - (l ⬝ᵥ w) • v)‖ ≤ ‖a • w + s - (l ⬝ᵥ (a • w + s)) • v‖ + 2 * ‖s‖ := by
    grw [← h.sub_le s, ← norm_sub_le]
    exact (congrArg _ (by rw [e, h.eq]; module)).le
  rw [norm_smul, Real.norm_two] at B
  have P := norm_nonneg ((l ⬝ᵥ w) • v)
  have Q := norm_nonneg (w - (l ⬝ᵥ w) • v)
  have := mul_le_of_le_one_left P d
  have := mul_le_of_le_one_left Q d
  have := mul_le_of_le_one_left (norm_nonneg s) d
  have := mul_le_mul_of_nonneg_left A p.le
  exact ⟨fun k => ⟨by linarith, by linarith⟩, fun k => by linarith⟩

theorem stable (p : 0 < δ) (d : δ ≤ 1) {f : ℕ → SL(3, ℝ)} (zero : f 0 = 1) (succ : ∀ n, ∃ e, Close (δ / 32) (e • ·) ∧ f (n + 1) = e * a * f n) :
    ∃ v', ‖v' - v‖ ≤ δ * ‖v‖ ∧ ∀ w, Tendsto (f · • w) atTop (𝓝 0) ↔ w ∈ ℝ ∙ v' := by
  choose e he succ using succ
  have S (n w) := h.step p d (he n) (w := f n • w) (z := f (n + 1) • w) (by simp only [succ, mul_smul])
  let K := {w | ‖w - (l ⬝ᵥ w) • v‖ ≤ δ * ‖(l ⬝ᵥ w) • v‖}
  have cone {w} (t : Tendsto (f · • w) atTop (𝓝 0)) : w ∈ K := le_of_not_gt fun k => by
    have (n : ℕ) : δ * ‖(l ⬝ᵥ f n • w) • v‖ < ‖f n • w - (l ⬝ᵥ f n • w) • v‖ ∧ ‖w - (l ⬝ᵥ w) • v‖ ≤ ‖f n • w - (l ⬝ᵥ f n • w) • v‖ := by
      induction n with
      | zero => simpa [zero] using k
      | succ n ih => exact ((S n w).1 ih.1).imp_right ih.2.trans
    refine k.not_ge ((ge_of_tendsto' (t.norm.const_mul 2) fun n => (this n).2.trans (h.sub_le _)).trans ?_)
    rw [norm_zero, mul_zero]
    positivity
  have flat {w} (k : w ∈ K) (z : l ⬝ᵥ w = 0) : w = 0 := by simpa [K, z] using k
  have cl (n) : IsClosed ((f n • ·) ⁻¹' K) := (isClosed_le (by fun_prop) (by fun_prop)).preimage (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => Metric.sphere 0 1 ∩ (f n • ·) ⁻¹' K)
    (fun n w k => ⟨k.1, le_of_not_gt fun t => ((S n w).1 t).1.not_ge k.2⟩)
    (fun n => ⟨‖(f n)⁻¹ • v‖⁻¹ • (f n)⁻¹ • v, by
      have : (f n)⁻¹ • v ≠ 0 := (smul_ne_zero_iff_ne _).2 fun z => by simpa [z] using h.one
      simp [norm_smul, this], by
      simp [K, smul_comm (f n) (_ : ℝ), h.one]
      positivity⟩)
    ((isCompact_sphere _ _).inter_right (cl 0)) fun n => Metric.isClosed_sphere.inter (cl n)
  rw [Set.mem_iInter] at hu
  have t : Tendsto (f · • u) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (1 + δ) * (2⁻¹ ^ n * ‖(l ⬝ᵥ f 0 • u) • v‖)) (fun n => ?_) ?_
    · grw [← le_geom (u := fun n => ‖(l ⬝ᵥ f n • u) • v‖) (by simp) n fun n _ => (S n u).2 (hu n).2, one_add_mul]
      exact (norm_le_insert' _ _).trans (add_le_add le_rfl (hu n).2)
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) (by norm_num)).mul_const _).const_mul (1 + δ)
  have n : l ⬝ᵥ u ≠ 0 := fun z => by simpa [flat (cone t) z] using (hu 0).1
  have mul (s : ℝ) {w : Vec} (t : Tendsto (f · • w) atTop (𝓝 0)) : Tendsto (f · • s • w) atTop (𝓝 0) := by
    simpa only [smul_comm (f _) s, smul_zero] using t.const_smul s
  obtain ⟨u, o, t⟩ : ∃ u, l ⬝ᵥ u = 1 ∧ Tendsto (f · • u) atTop (𝓝 0) := ⟨_, by simp [n], mul (l ⬝ᵥ u)⁻¹ t⟩
  refine ⟨u, by simpa [K, o] using cone t, fun w => ?_⟩
  rw [Submodule.mem_span_singleton]
  refine ⟨fun k => ⟨l ⬝ᵥ w, sub_eq_zero.1 (flat (cone ?_) (by simp [o]))⟩, fun ⟨s, k⟩ => k ▸ mul s t⟩
  simpa [smul_sub] using (mul (l ⬝ᵥ w) t).sub k

end SteinbergRankThree.Separation.Rigid.ContractsLineExpandsPlane
