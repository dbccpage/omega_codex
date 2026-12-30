import Mathlib

noncomputable section
namespace QuaternionForms.Position
open Module
open scoped RealInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def casimir (J : Fin 3 → End ℝ V) : End ℝ V := (4⁻¹ : ℝ) • 1 - ∑ s, J s * J s

theorem casimir_apply (J : Fin 3 → End ℝ V) (v : V) : casimir J v = (4⁻¹ : ℝ) • v - ∑ s, J s (J s v) := by simp [casimir]

theorem map_casimir {W : Type*} [AddCommGroup W] [Module ℝ W] {J : Fin 3 → End ℝ V} {J' : Fin 3 → End ℝ W} (L : V →ₗ[ℝ] W)
    (h : ∀ s v, J' s (L v) = L (J s v)) (v : V) : casimir J' (L v) = L (casimir J v) := by simp [casimir_apply, h]

def Skew (J : Fin 3 → End ℝ V) : Prop :=
  ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ v w, B v w = B w v) ∧ (∀ v, B v v ≤ 0 → v = 0) ∧ ∀ s v w, B (J s v) w = -B v (J s w)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : Fin 3 → End ℝ E}

theorem exists_spins_aux (h : ∀ s v w, ⟪J s v, w⟫ = -⟪v, J s w⟫) :
    ∃ (n : ℕ) (e : Basis (Fin n) ℝ E) (κ : Fin n → ℝ), ∀ i, 2⁻¹ ≤ κ i ∧ casimir J (e i) = κ i ^ 2 • e i := by
  have s : (casimir J).IsSymmetric := fun v w => by
    simp [casimir_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  have l (i) : 4⁻¹ ≤ s.eigenvalues rfl i := by
    have := congr(⟪$(s.apply_eigenvectorBasis rfl i), s.eigenvectorBasis rfl i⟫)
    simp only [casimir_apply, inner_sub_left, sum_inner, inner_smul_left, h _ (J _ _)] at this
    simp at this
    rw [← this]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨_, (s.eigenvectorBasis rfl).toBasis, fun i => √(s.eigenvalues rfl i), fun i => ⟨Real.le_sqrt_of_sq_le (by linarith [l i]), ?_⟩⟩
  rw [Real.sq_sqrt (by linarith [l i])]; simp

theorem commutator_eq_zero_of_nahm_relation (h : ∀ s v w, ⟪J s v, w⟫ = -⟪v, J s w⟫) (R : End ℝ E)
    (e : ∀ s, R * J s - J s * R = J s + (J (s + 1) * J (s + 2) - J (s + 2) * J (s + 1))) (s) : R * J s - J s * R = 0 := by
  let B (s) := R * J s - J s * R
  let b := stdOrthonormalBasis ℝ E
  have sk (s v w) : ⟪B s v, w⟫ = -⟪v, B s w⟫ := by
    simp [B, e, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, h]; ring
  have sq (s) : (B s * B s).trace ℝ E = -∑ i, ‖B s (b i)‖ ^ 2 := by
    simp only [LinearMap.trace_eq_sum_inner _ b, ← real_inner_self_eq_norm_sq, sk]; simp
  have c := LinearMap.trace_mul_comm ℝ (M := E)
  have t (s) : (B s * B s).trace ℝ E = (B s * (J (s + 1) * J (s + 2) - J (s + 2) * J (s + 1))).trace ℝ E := by
    conv_lhs => enter [2, 2]; simp only [B, e]
    simp only [mul_add, map_add, add_eq_right]
    simp [B, sub_mul, mul_assoc, c (J s) (R * J s)]
  have : ∑ s, (B s * B s).trace ℝ E = 0 := by
    simp only [t]
    simp [Fin.sum_univ_three, B, sub_mul, mul_sub, mul_assoc, c (J _) (R * _)]; ring
  simp only [sq, Finset.sum_neg_distrib, neg_eq_zero] at this
  refine b.toBasis.ext fun i => ?_
  simpa [B] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 this s (by simp)) i (by simp)

end

@[instance_reducible] def innerCore (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (s : ∀ v w, B v w = B w v) (p : ∀ v, B v v ≤ 0 → v = 0) : InnerProductSpace.Core ℝ V where
  inner v w := B v w
  conj_inner_symm v w := s w v
  re_inner_nonneg v := (le_total (B v v) 0).elim (fun h => by simp [p v h]) id
  add_left := by simp
  smul_left := by simp
  definite v h := p v h.le

variable [FiniteDimensional ℝ V] {J : Fin 3 → End ℝ V}

theorem Skew.exists_spins (h : Skew J) :
    ∃ (n : ℕ) (e : Basis (Fin n) ℝ V) (κ : Fin n → ℝ), ∀ i, 2⁻¹ ≤ κ i ∧ casimir J (e i) = κ i ^ 2 • e i := by
  obtain ⟨B, s, p, h⟩ := h
  let c := innerCore B s p
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  exact exists_spins_aux h

theorem Skew.nahm_pole_commute_and_bracket (h : Skew J) (R : End ℝ V) (e : ∀ s, R * J s - J s * R = J s + (J (s + 1) * J (s + 2) - J (s + 2) * J (s + 1))) (s) :
    R * J s = J s * R ∧ J (s + 1) * J (s + 2) - J (s + 2) * J (s + 1) = -J s := by
  obtain ⟨B, t, p, h⟩ := h
  let c := innerCore B t p
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  have : R * J s - J s * R = 0 := commutator_eq_zero_of_nahm_relation h R e s
  exact ⟨sub_eq_zero.1 this, eq_neg_of_add_eq_zero_right ((e s).symm.trans this)⟩

end QuaternionForms.Position
