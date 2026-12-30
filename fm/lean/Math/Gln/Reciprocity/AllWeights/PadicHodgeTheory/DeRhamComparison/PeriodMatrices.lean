import Mathlib

noncomputable section

open Matrix Filter Topology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {k B Ω Γ n m : Type} [Field k] [Field B] [Field Ω] [Algebra k B] [Algebra k Ω] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def Adm (α : Γ → B →ₐ[k] B) (H : Set Γ) (R : Γ → Matrix n n k) : Prop :=
  ∃ U : Matrix n n B, U.det ≠ 0 ∧ ∀ g ∈ H, (R g).map (algebraMap k B) * U.map (α g) = U

def Summand [Group Γ] [TopologicalSpace Γ] [TopologicalSpace k] (α : Γ → B →ₐ[k] B) (H : Set Γ) (L : Γ → GL n Ω) : Prop :=
  ∃ (d : ℕ) (R : Γ →* Matrix (Fin d) (Fin d) k) (R' : Γ → Matrix n n k) (π : Matrix n (Fin d) k) (s : Matrix (Fin d) n k),
    Continuous R ∧ Adm α Set.univ R ∧ π * s = 1 ∧ (∀ g ∈ H, (L g).val = (R' g).map (algebraMap k Ω) ∧ π * R g = R' g * π) ∧
      ∀ᶠ g in 𝓝 1, R g * s = s * R' g

variable {α : Γ → B →ₐ[k] B} {H : Set Γ}

theorem PeriodMatrixMinor.exists_minor {P : Matrix n m B} {Q : Matrix m n B} (h : P * Q = 1) : ∃ c : n → m, (P.submatrix id c).det ≠ 0 := by
  by_contra hc
  have hc' : ∀ c : n → m, (P.submatrix id c).det = 0 := fun c => by_contra fun h' => hc ⟨c, h'⟩
  have e : (P * Q)ᵀ = Matrix.of fun i => ∑ j, Q j i • Pᵀ j := by
    ext i a
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  have d : ((P * Q)ᵀ).det = 0 := by
    rw [e]
    change (Matrix.detRowAlternating (n := n) (R := B)).toMultilinearMap (fun i => ∑ j, Q j i • Pᵀ j) = 0
    rw [MultilinearMap.map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [MultilinearMap.map_smul_univ]
    have : (Matrix.detRowAlternating (n := n) (R := B)).toMultilinearMap (fun i => Pᵀ (c i)) = 0 :=
      (Matrix.det_transpose (P.submatrix id c)).trans (hc' c)
    rw [this, smul_zero]
  simp [h] at d

theorem Adm.dual {R R' : Γ → Matrix n n k} (h : Adm α H R) (inv : ∀ g ∈ H, (R' g)ᵀ * R g = 1) : Adm α H R' := by
  obtain ⟨U, hU, h⟩ := h
  have u : IsUnit U.det := isUnit_iff_ne_zero.2 hU
  refine ⟨U⁻¹ᵀ, ?_, fun g hg => ?_⟩
  · rw [Matrix.det_transpose]
    exact (Matrix.isUnit_nonsing_inv_det U u).ne_zero
  · have e1 : U⁻¹.map (α g) * U.map (α g) = 1 := by
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul U u]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have e2 : ((R' g).map (algebraMap k B))ᵀ * (R g).map (algebraMap k B) = 1 := by
      rw [← Matrix.transpose_map, ← Matrix.map_mul, inv g hg]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have e3 : ((R' g).map (algebraMap k B))ᵀ * U = U.map (α g) := by
      conv_lhs => rw [← h g hg, ← Matrix.mul_assoc, e2, Matrix.one_mul]
    have e4 : U⁻¹.map (α g) * ((R' g).map (algebraMap k B))ᵀ = U⁻¹ := by
      refine (Matrix.inv_eq_left_inv ?_).symm
      rw [Matrix.mul_assoc, e3, e1]
    rw [Matrix.transpose_map]
    conv_rhs => rw [← e4, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem Adm.quot {R : Γ → Matrix m m k} {R' : Γ → Matrix n n k} (h : Adm α Set.univ R) {π : Matrix n m k} {s : Matrix m n k}
    (one : π * s = 1) (comm : ∀ g ∈ H, π * R g = R' g * π) : Adm α H R' := by
  obtain ⟨U, hU, h⟩ := h
  have u : IsUnit U.det := isUnit_iff_ne_zero.2 hU
  have e : π.map (algebraMap k B) * U * (U⁻¹ * s.map (algebraMap k B)) = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left U _ u, ← Matrix.map_mul, one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨c, hc⟩ := PeriodMatrixMinor.exists_minor e
  refine ⟨_, hc, fun g hg => ?_⟩
  have e1 : (π.map (algebraMap k B)).map (α g) = π.map (algebraMap k B) := by
    ext i j
    simp
  have e2 : (R' g).map (algebraMap k B) * (π.map (algebraMap k B) * U).map (α g) = π.map (algebraMap k B) * U := by
    rw [Matrix.map_mul, e1, ← Matrix.mul_assoc, ← Matrix.map_mul, ← comm g hg, Matrix.map_mul, Matrix.mul_assoc, h g trivial]
  ext i j
  exact congrFun (congrFun e2 i) (c j)

theorem Summand.mul [Group Γ] [TopologicalSpace Γ] [TopologicalSpace k] {H : Subgroup Γ} {L : Γ → GL n Ω} (h : Summand α (H : Set Γ) L) :
    ∀ a ∈ H, ∀ b ∈ H, L (a * b) = L a * L b := by
  obtain ⟨d, R, R', π, s, -, -, one, h, -⟩ := h
  intro a ha b hb
  have hab := h (a * b) (H.mul_mem ha hb)
  have e : R' (a * b) * π = R' a * R' b * π := by
    rw [← hab.2, map_mul, ← Matrix.mul_assoc, (h a ha).2, Matrix.mul_assoc, (h b hb).2, Matrix.mul_assoc]
  have e' : R' (a * b) = R' a * R' b := by
    rw [← Matrix.mul_one (R' (a * b)), ← one, ← Matrix.mul_assoc, e, Matrix.mul_assoc _ π, one, Matrix.mul_one]
  apply Units.ext
  rw [Units.val_mul, hab.1, (h a ha).1, (h b hb).1, e', Matrix.map_mul]

theorem Summand.continuousOn [Group Γ] [TopologicalSpace Γ] [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace Ω]
    (cont : Continuous (algebraMap k Ω)) {L : Γ → GL n Ω} (h : Summand α H L) : ContinuousOn (fun g => (L g).val) H := by
  obtain ⟨d, R, R', π, s, c, -, one, h, -⟩ := h
  have c' : Continuous fun g => (π * R g * s).map (algebraMap k Ω) :=
    ((continuous_const.matrix_mul c).matrix_mul continuous_const).matrix_map cont
  refine c'.continuousOn.congr fun g hg => ?_
  simp only [(h g hg).1, (h g hg).2, Matrix.mul_assoc, one, Matrix.mul_one]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
