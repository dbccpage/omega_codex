import Gln.GaussianModel.QuaternionForms.Complements.Fields.Examples.Matrices

noncomputable section
namespace QuaternionForms.Text.Examples
open Matrix

variable {K n : Type} [Fintype n] [DecidableEq n]

section
variable [NormedField K] [IsUltrametricDist K]

variable (K n) in
def integralMatrices : Subring (Matrix n n K) := (NormedField.valuation (K := K)).integer.matrix

theorem mem_integralMatrices {a : Matrix n n K} : a ∈ integralMatrices K n ↔ ∀ i j, ‖a i j‖ ≤ 1 := .rfl

theorem exists_smith_on (J : Finset n) (a : Matrix n n K) (z : ∀ i j, i ≠ j → i ∉ J ∨ j ∉ J → a i j = 0) :
    ∃ g ∈ (integralMatrices K n).units, ∃ h ∈ (integralMatrices K n).units, (g.1 * a * h.1).IsDiag := by
  induction J using Finset.strongInduction generalizing a with | H J ih => ?_
  obtain rfl | ne := J.eq_empty_or_nonempty
  · exact ⟨1, one_mem _, 1, one_mem _, fun i j h => by simpa using z i j h⟩
  obtain ⟨⟨p, q⟩, m, big⟩ := (J ×ˢ J).exists_max_image (fun x => ‖a x.1 x.2‖) (ne.product ne)
  simp only [Finset.mem_product, Prod.forall] at m big
  obtain ⟨σ, mσ, e⟩ : ∃ σ ∈ (integralMatrices K n).units, ∀ i j, (a * σ.1) i j = a i (Equiv.swap p q j) := by
    have i : (Equiv.swap p q).permMatrix K * (Equiv.swap p q).permMatrix K = 1 := by rw [← permMatrix_mul]; simp
    have k : (Equiv.swap p q).permMatrix K ∈ integralMatrices K n := fun _ _ => by simp only [PEquiv.toMatrix_apply]; split_ifs <;> simp
    exact ⟨⟨_, _, i, i⟩, ⟨k, k⟩, by simp [PEquiv.mul_toMatrix_toPEquiv]⟩
  obtain ⟨b, eb⟩ : ∃ b, a * σ.1 = b := ⟨_, rfl⟩
  rw [eb] at e
  replace z i j (h : i ≠ j) (k : i ∉ J ∨ j ∉ J) : b i j = 0 := (e i j).trans (z _ _ (by grind) (by grind))
  replace big i j (h : i ≠ j) : ‖b i j‖ ≤ ‖b p p‖ := by
    by_cases k : i ∉ J ∨ j ∉ J
    · simp [z i j h k]
    · rw [e, e, Equiv.swap_apply_left]; exact big _ _ (by grind)
  have shear (u w : n → K) (hu : ∀ i, ‖u i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) (o : w ⬝ᵥ u = 0) : ∃ g ∈ (integralMatrices K n).units, g.1 = 1 - vecMulVec u w :=
    have k : vecMulVec u w ∈ integralMatrices K n := mem_integralMatrices.2 fun i j => by grw [vecMulVec_apply, norm_mul, hu, hw, mul_one]
    ⟨⟨1 - vecMulVec u w, 1 + vecMulVec u w, by simp [mul_add, sub_mul, vecMulVec_mul_vecMulVec, o],
      by simp [mul_sub, add_mul, vecMulVec_mul_vecMulVec, o]⟩, ⟨Subring.sub_mem _ (one_mem _) k, Subring.add_mem _ (one_mem _) k⟩, rfl⟩
  have quot (x : n → K) (h : ∀ i ≠ p, ‖x i‖ ≤ ‖b p p‖) : ∃ u : n → K, (∀ i, ‖u i‖ ≤ 1) ∧ u p = 0 ∧ ∀ i ≠ p, u i * b p p = x i ∧ (x i = 0 → u i = 0) := by
    refine ⟨fun i => if i = p then 0 else x i / b p p, fun i => ?_, by simp, fun i k => ⟨?_, by simp +contextual⟩⟩
    · dsimp only; split_ifs with k; exacts [by simp, norm_div (x i) _ ▸ div_le_one_of_le₀ (h i k) (norm_nonneg _)]
    · simpa [k] using div_mul_cancel_of_imp fun o => by simpa [o] using h i k
  have one i : ‖Pi.single (M := fun _ => K) p 1 i‖ ≤ 1 := by rw [Pi.single_apply]; split_ifs <;> simp
  obtain ⟨u, lu, up, hu⟩ := quot (b · p) fun i => big i p
  obtain ⟨w, lw, wp, hw⟩ := quot (b p ·) fun j h => big p j h.symm
  obtain ⟨g, mg, eg⟩ := shear u _ lu one (by simpa)
  obtain ⟨h, mh, eh⟩ := shear _ w one lw (by simpa)
  obtain ⟨g', mg', h', mh', d⟩ := ih _ (J.erase_ssubset m.1) (g.1 * b * h.1) fun i j k o => by
    have : (g.1 * b * h.1) i j = b i j - u i * b p j - (b i p - u i * b p p) * w j := by
      rw [eh, mul_one_sub, mul_vecMulVec, eg, one_sub_mul, vecMulVec_mul]; simp [vecMulVec_apply]
    have := z i j k; have := z i p; have := z p j; have := hu i; have := hw j
    clear z hu hw e quot shear ih big one
    simp only [Finset.mem_erase] at o
    by_cases i = p <;> by_cases j = p <;> grind
  exact ⟨g' * g, mul_mem mg' mg, σ * h * h', mul_mem (mul_mem mσ mh) mh', by simpa only [← eb, Units.val_mul, mul_assoc] using d⟩

instance valuedNorm : MatNorm K where
  err := 0
  Le s a := ∀ i j, ‖a i j‖ ≤ Real.exp (-s)
  mono h l i j := (h i j).trans (by simpa)
  add h k i j := (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [h, k])
  mul h k i j := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) fun l _ => by grw [norm_mul, h, k, neg_add, Real.exp_add]
  diagonal h i j := by rw [diagonal_apply]; split_ifs <;> simp [h, Real.exp_nonneg]
  entry := id
  perm σ i j := by simp only [PEquiv.toMatrix_apply]; split_ifs <;> simp
  inflate e _ _ h i j := by rw [inflate_apply]; split_ifs <;> simp [h, Real.exp_nonneg]
  smith a := by
    obtain ⟨g, p, h, q, d⟩ := exists_smith_on .univ a (by simp)
    simp only [neg_zero, Real.exp_zero]
    exact ⟨g, h, _, p, q, d.diagonal_diag.symm⟩

end

open scoped Matrix.Norms.L2Operator ComplexOrder

def singular (a : Matrix n n ℂ) (j : n) : ℝ := √((isHermitian_conjTranspose_mul_self a).eigenvalues j)

theorem exists_singular (a : Matrix n n ℂ) : ∃ g h : unitaryGroup n ℂ, g.1 * a * h.1 = diagonal fun j => (singular a j : ℂ) := by
  have H := isHermitian_conjTranspose_mul_self a
  have d : (a * H.eigenvectorUnitary.1)ᴴ * (a * H.eigenvectorUnitary.1) = diagonal fun j => (singular a j : ℂ) ^ 2 := by
    convert H.conjStarAlgAut_star_eigenvectorUnitary using 1
    · simp [mul_assoc, star_eq_conjTranspose]
    · congr 1; ext j; simp [singular, ← Complex.ofReal_pow, Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg a j)]
  generalize H.eigenvectorUnitary = h, singular a = s at d
  let c j : EuclideanSpace ℂ n := .toLp 2 fun i => (a * h.1) i j
  have o i j : inner ℂ (c i) (c j) = if i = j then (s i : ℂ) ^ 2 else 0 := by
    rw [← diagonal_apply fun j => (s j : ℂ) ^ 2, ← d, mul_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  obtain ⟨b, e⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (v := fun j => (s j : ℂ)⁻¹ • c j) (s := {j | s j ≠ 0})
    (by simp) <| orthonormal_iff_ite.2 fun ⟨i, p⟩ ⟨j, q⟩ => by
      change inner ℂ ((s i : ℂ)⁻¹ • c i) ((s j : ℂ)⁻¹ • c j) = _
      have : (s j : ℂ) ≠ 0 := mod_cast q
      simp only [inner_smul_left, inner_smul_right, o, Subtype.mk.injEq, map_inv₀, Complex.conj_ofReal]
      split_ifs with k; exacts [by subst k; field_simp, by simp]
  let g : unitaryGroup n ℂ := ⟨_, (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have : a * h.1 = g.1 * diagonal fun j => (s j : ℂ) := ext fun i j => by
    rw [mul_diagonal]; change c j i = b j i * _
    by_cases z : s j = 0
    · simp [z, (inner_self_eq_zero (𝕜 := ℂ)).1 ((o j j).trans (by simp [z]))]
    · have : (s j : ℂ) ≠ 0 := mod_cast z
      rw [e j z, PiLp.smul_apply, smul_eq_mul]; field_simp
  exact ⟨star g, h, by rw [mul_assoc, this, ← mul_assoc]; simp⟩

theorem column_le (a : Matrix n n ℂ) (j) : ∑ i, ‖a i j‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (a.l2_opNorm_mulVec (EuclideanSpace.single j 1)) 2
  simpa [EuclideanSpace.norm_sq_eq] using this

instance complexNorm : MatNorm ℂ where
  err := .log 2
  Le s a := ‖a‖ ≤ Real.exp (-s)
  mono h l := h.trans (by simpa)
  add h k := (norm_add_le_of_le h k).trans_eq (by rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos, two_mul])
  mul h k := (norm_mul_le_of_le h k).trans_eq (by rw [neg_add, Real.exp_add])
  diagonal h := by rwa [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)]
  entry {_ _ _ _ a} h i j := le_trans (le_of_sq_le_sq
    ((Finset.single_le_sum (f := fun i => ‖a i j‖ ^ 2) (by simp) (Finset.mem_univ i)).trans (column_le a j)) (norm_nonneg _)) h
  perm σ := by simpa using permMatrix_l2_opNorm_le (𝕜 := ℂ) σ
  inflate {n m _} _ _ _ _ _ _ e _ a := le_trans <| NonUnitalStarAlgHom.norm_apply_le (F := Matrix n n ℂ →⋆ₙₐ[ℂ] Matrix m m ℂ)
    { inflate e with
      map_smul' _ _ := by ext; simp [inflate_apply]
      map_star' _ := by ext; simp [inflate_apply, apply_ite (starRingEnd ℂ), eq_comm] } a
  smith {n} _ _ a :=
    have l (g : unitaryGroup n ℂ) : ‖g.1‖ ≤ Real.exp (-0) := by
      rw [← mul_one g.1, CStarRing.norm_coe_unitary_mul]; simpa using permMatrix_l2_opNorm_le (𝕜 := ℂ) (1 : Equiv.Perm n)
    let ⟨g, h, e⟩ := exists_singular a; ⟨Unitary.toUnits g, Unitary.toUnits h, _, ⟨l g, l g⁻¹⟩, ⟨l h, l h⁻¹⟩, e⟩

theorem isSmith_singular (a : Matrix n n ℂ) : IsSmith a fun j => singular a j :=
  have l (g : unitaryGroup n ℂ) : ‖g.1‖ ≤ Real.exp (-0) := by
    rw [← mul_one g.1, CStarRing.norm_coe_unitary_mul]; simpa using permMatrix_l2_opNorm_le (𝕜 := ℂ) (1 : Equiv.Perm n)
  let ⟨g, h, e⟩ := exists_singular a; ⟨Unitary.toUnits g, Unitary.toUnits h, ⟨l g, l g⁻¹⟩, ⟨l h, l h⁻¹⟩, e⟩

end QuaternionForms.Text.Examples
