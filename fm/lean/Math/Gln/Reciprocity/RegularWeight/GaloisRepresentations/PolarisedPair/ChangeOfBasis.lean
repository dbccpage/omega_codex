import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements
namespace LevelZeroBasisChange

theorem mul_row {k : Type} [Field k] {n : ℕ} (R S : Matrix (Fin n) (Fin n) k) (i j : Fin n)
    (hR : ∀ m, R i m = if i = m then 1 else 0) : (R * S) i j = S i j := by
  rw [Matrix.mul_apply]
  simp [hR]

theorem mul_col {k : Type} [Field k] {n : ℕ} (R S : Matrix (Fin n) (Fin n) k) (i j : Fin n)
    (hR : ∀ m, R m j = if m = j then 1 else 0) : (S * R) i j = S i j := by
  rw [Matrix.mul_apply]
  simp [hR]

def IsIdentityOffLevelZero {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ i j, l i ≠ 0 → P i j = if i = j then 1 else 0) ∧ (∀ i j, l j ≠ 0 → P i j = if i = j then 1 else 0)

theorem isIdentityOffLevelZero_inv {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : GL (Fin n) k) (h : IsIdentityOffLevelZero l P.val) :
    IsIdentityOffLevelZero l P⁻¹.val := by
  constructor
  · intro i j hi
    have h1 := congrFun (congrFun (Units.mul_inv P) i) j
    rw [mul_row _ _ i j (fun m => h.1 i m hi)] at h1
    rw [h1, Matrix.one_apply]
  · intro i j hj
    have h1 := congrFun (congrFun (Units.inv_mul P) i) j
    rw [mul_col _ _ i j (fun m => h.2 m j hj)] at h1
    rw [h1, Matrix.one_apply]

theorem conj_mul_val {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (Q P : GL (Fin n) k) (g : Γ) :
    ((Q * P)⁻¹ * r g * (Q * P)).val = P⁻¹.val * (Q⁻¹ * r g * Q).val * P.val := by
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

theorem conj_nz {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : GL (Fin n) k) (h : IsIdentityOffLevelZero l P.val)
    (A : Matrix (Fin n) (Fin n) k) (i j : Fin n) (hi : l i ≠ 0) (hj : l j ≠ 0) :
    (P⁻¹.val * A * P.val) i j = A i j := by
  rw [mul_col _ _ i j (fun m => h.2 m j hj), mul_row _ _ i j (fun m => (isIdentityOffLevelZero_inv l P h).1 i m hi)]

theorem conj_graded_apply_of_levelZero {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : GL (Fin n) k) (h : IsIdentityOffLevelZero l P.val)
    (A : Matrix (Fin n) (Fin n) k) (i j : Fin n) (hi : l i = 0) (hj : l j = 0) :
    (P⁻¹.val * grd l A * P.val) i j = (P⁻¹.val * A * P.val) i j := by
  have hI := isIdentityOffLevelZero_inv l P h
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : l p = 0
  · congr 1
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : l m = 0
    · simp [grd, hm, hp]
    · have hne : i ≠ m := fun e => hm (e ▸ hi)
      rw [hI.2 i m hm, if_neg hne, zero_mul, zero_mul]
  · have hne : p ≠ j := fun e => hp (e ▸ hj)
    rw [h.1 p j hp, if_neg hne, mul_zero, mul_zero]

theorem conj_graded_apply_eq_zero {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : GL (Fin n) k) (h : IsIdentityOffLevelZero l P.val)
    (A : Matrix (Fin n) (Fin n) k) (i j : Fin n) (hi : l i ≠ 0) (hj : l j = 0) :
    (P⁻¹.val * grd l A * P.val) i j = 0 := by
  have hI := isIdentityOffLevelZero_inv l P h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [mul_row _ _ i p (fun m => hI.1 i m hi)]
  by_cases hp : l p = 0
  · have hne : l i ≠ l p := by rw [hp]; exact hi
    simp [grd, hne]
  · have hne : p ≠ j := fun e => hp (e ▸ hj)
    rw [h.1 p j hp, if_neg hne, mul_zero]

end LevelZeroBasisChange
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockElimination
variable {O : Type} [CommRing O]

def blk {n : ℕ} (a : O) (u v : Fin n → O) (B : Matrix (Fin n) (Fin n) O) : Matrix (Fin (n + 1)) (Fin (n + 1)) O :=
  Matrix.of (Fin.cons (Fin.cons a v) (fun i => Fin.cons (u i) (B i)))

@[simp] theorem borderedMatrix_zero_zero₂ {n : ℕ} (a : O) (u v : Fin n → O) (B : Matrix (Fin n) (Fin n) O) : blk a u v B 0 0 = a := rfl
@[simp] theorem borderedMatrix_zero_succ₂ {n : ℕ} (a : O) (u v : Fin n → O) (B : Matrix (Fin n) (Fin n) O) (j : Fin n) :
    blk a u v B 0 j.succ = v j := rfl
@[simp] theorem blk_sz {n : ℕ} (a : O) (u v : Fin n → O) (B : Matrix (Fin n) (Fin n) O) (i : Fin n) :
    blk a u v B i.succ 0 = u i := rfl
@[simp] theorem borderedMatrix_succ_succ₂ {n : ℕ} (a : O) (u v : Fin n → O) (B : Matrix (Fin n) (Fin n) O) (i j : Fin n) :
    blk a u v B i.succ j.succ = B i j := rfl

theorem blk_mul {n : ℕ} (a b : O) (X Y : Matrix (Fin n) (Fin n) O) :
    blk a 0 0 X * blk b 0 0 Y = blk (a * b) 0 0 (X * Y) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem blk_one {n : ℕ} : blk (1 : O) 0 0 (1 : Matrix (Fin n) (Fin n) O) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero]
  all_goals (intro h; exact absurd h.symm (Fin.succ_ne_zero _))

theorem blk_diag {n : ℕ} (a : O) (d : Fin n → O) :
    blk a 0 0 (Matrix.diagonal d) = Matrix.diagonal (Fin.cons a d) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.diagonal_apply, Fin.succ_ne_zero]
  all_goals (intro h; exact absurd h.symm (Fin.succ_ne_zero _))

theorem blk_unit {n : ℕ} (X : Matrix (Fin n) (Fin n) O) (h : IsUnit X.det) : IsUnit (blk (1 : O) 0 0 X).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := blk 1 0 0 X⁻¹) ?_
  rw [blk_mul, Matrix.mul_nonsing_inv X h, one_mul, blk_one]

theorem elim {n : ℕ} (a : O) (x y : Fin n → O) (B : Matrix (Fin n) (Fin n) O) :
    blk a (fun i => a * x i) (fun j => a * y j) B =
      blk 1 x 0 1 * blk a 0 0 (B - Matrix.of fun i j => x i * a * y j) * blk 1 0 y 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Finset.sum_ite_eq', Finset.sum_ite_eq] <;> ring

theorem elim_unit {n : ℕ} (x : Fin n → O) : IsUnit (blk (1 : O) x 0 1).det ∧ IsUnit (blk (1 : O) 0 x 1).det := by
  constructor
  · refine Matrix.isUnit_det_of_right_inverse (B := blk 1 (-x) 0 1) ?_
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Fin.succ_ne_zero]
    all_goals (intro h; exact absurd h.symm (Fin.succ_ne_zero _))
  · refine Matrix.isUnit_det_of_right_inverse (B := blk 1 0 (-x) 1) ?_
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Fin.succ_ne_zero]
    all_goals (intro h; exact absurd h.symm (Fin.succ_ne_zero _))

end BlockElimination
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SmithNormalFormValuation
open BlockElimination
variable {O : Type} [CommRing O]

theorem pivot [IsDomain O] [ValuationRing O] {X : Type} (s : Finset X) (hs : s.Nonempty) (f : X → O) :
    ∃ x ∈ s, ∀ y ∈ s, f x ∣ f y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | insert b s hb ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst h
      refine ⟨b, by simp, fun y hy => ?_⟩
      simp at hy
      subst hy
      exact dvd_rfl
    · obtain ⟨x, hx, hxy⟩ := ih h
      rcases ValuationRing.dvd_total (f b) (f x) with h1 | h1
      · refine ⟨b, by simp, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact dvd_rfl
        · exact h1.trans (hxy y hy)
      · refine ⟨x, by simp [hx], fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact h1
        · exact hxy y hy

theorem perm_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) O) (σ τ : Equiv.Perm (Fin m)) :
    A.submatrix σ τ = σ.permMatrix O * A * Equiv.Perm.permMatrix O τ.symm := by
  show _ = σ.toPEquiv.toMatrix * A * τ.symm.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp

theorem perm_unit {m : ℕ} (σ : Equiv.Perm (Fin m)) : IsUnit (σ.permMatrix O).det := by
  rw [Matrix.det_permutation]
  have := (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom O)
  simpa using this

theorem smith_mat [IsDomain O] [ValuationRing O] : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) O),
    ∃ (U V : Matrix (Fin n) (Fin n) O) (d : Fin n → O), IsUnit U.det ∧ IsUnit V.det ∧
      A = U * Matrix.diagonal d * V
  | 0, A => ⟨1, 1, 0, by simp, by simp, Subsingleton.elim _ _⟩
  | n + 1, A => by
    classical
    obtain ⟨⟨i0, j0⟩, -, hp⟩ := pivot (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1)))
      Finset.univ_nonempty (fun q => A q.1 q.2)
    set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i0 with hσ
    set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j0 with hτ
    set B := A.submatrix σ τ with hBd
    have hB : ∀ i j, A i0 j0 ∣ B i j := fun i j => hp (σ i, τ j) (Finset.mem_univ _)
    choose x hx using fun i : Fin n => hB i.succ 0
    choose y hy using fun j : Fin n => hB 0 j.succ
    have hB0 : B 0 0 = A i0 j0 := by simp [hBd, hσ, hτ]
    have hBe : B = blk (A i0 j0) (fun i => A i0 j0 * x i) (fun j => A i0 j0 * y j)
        (Matrix.of fun i j => B i.succ j.succ) := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [hB0]
      · simp [hy]
      · simp [hx]
      · simp
    obtain ⟨U', V', d', hU', hV', e'⟩ := smith_mat n
      ((Matrix.of fun i j => B i.succ j.succ) - Matrix.of fun i j => x i * A i0 j0 * y j)
    have hm : blk (A i0 j0) 0 0 (U' * Matrix.diagonal d' * V') =
        blk 1 0 0 U' * Matrix.diagonal (Fin.cons (A i0 j0) d') * blk 1 0 0 V' := by
      rw [← blk_diag, blk_mul, blk_mul, one_mul, mul_one]
    have h1 : A = σ.permMatrix O * B * Equiv.Perm.permMatrix O τ.symm := by
      rw [← perm_eq]
      ext i j
      simp [hBd, hσ, hτ]
    refine ⟨σ.permMatrix O * blk 1 x 0 1 * blk 1 0 0 U', blk 1 0 0 V' * blk 1 0 y 1 * Equiv.Perm.permMatrix O τ.symm,
      Fin.cons (A i0 j0) d', ?_, ?_, ?_⟩
    · simp only [Matrix.det_mul]
      exact ((perm_unit σ).mul (elim_unit x).1).mul (blk_unit U' hU')
    · simp only [Matrix.det_mul]
      exact ((blk_unit V' hV').mul (elim_unit y).2).mul (perm_unit _)
    · conv_lhs => rw [h1]
      rw [hBe, elim, e', hm]
      simp only [Matrix.mul_assoc]

theorem smithV : FlagRescalingStatements.SmithV := by
  intro O _ _ _ n A
  obtain ⟨U, V, d, hU, hV, e⟩ := smith_mat n A
  exact ⟨Matrix.nonsingInvUnit U hU, Matrix.nonsingInvUnit V hV, d, e⟩

end SmithNormalFormValuation
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace SelfDualLattice

def ExistsMidpointBasis : Prop := ∀ (p n : ℕ) [Fact p.Prime] (J : Matrix (Fin n) (Fin n) (Ql p)), Jᵀ = J → J.det ≠ 0 →
  ∃ (P : GL (Fin n) (Ql p)) (C : GL (Fin n) (Ol p)), C.valᵀ = C.val ∧
    C.val.map (algebraMap (Ol p) (Ql p)) = P.valᵀ * J * P.val ∧
    ∀ T : Matrix (Fin n) (Fin n) (Ql p), (∀ i j, T i j ∈ Ol p) → (∀ i j, (J * T * J⁻¹) i j ∈ Ol p) →
      ∀ i j, ((P⁻¹).val * T * P.val) i j ∈ Ol p

def MidpointOfSmithForm : Prop := FlagRescalingStatements.SmithV → ExistsMidpointBasis

def MidSdL : Prop := ExistsMidpointBasis → FlagRescalingStatements.SdL

theorem selfDualLattice_of_smithForm (hS : FlagRescalingStatements.SmithV) (h1 : MidpointOfSmithForm) (h2 : MidSdL) : FlagRescalingStatements.SdL := h2 (h1 hS)

end SelfDualLattice
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace IntegralSymmetricBound
variable {p : ℕ} [Fact p.Prime]

theorem le_one_of_sq {y : Ql p} (h : ‖y‖ ^ 2 ≤ 1) : ‖y‖ ≤ 1 :=
  (pow_le_one_iff_of_nonneg (norm_nonneg y) two_ne_zero).1 h

theorem sym_bound {n : ℕ} (t : Fin n → Ql p) (ht : ∀ i, t i ≠ 0) (W : Matrix (Fin n) (Fin n) (Ql p))
    (hW : ∀ i j, ‖W i j‖ ≤ 1) (hs : (Matrix.diagonal t * W * Matrix.diagonal t⁻¹)ᵀ = Matrix.diagonal t * W * Matrix.diagonal t⁻¹)
    (i j : Fin n) : ‖(Matrix.diagonal t * W * Matrix.diagonal t⁻¹) i j‖ ≤ 1 := by
  have hM : ∀ i j, (Matrix.diagonal t * W * Matrix.diagonal t⁻¹) i j = t i * W i j * (t j)⁻¹ := by
    intro i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hji : (Matrix.diagonal t * W * Matrix.diagonal t⁻¹) i j = (Matrix.diagonal t * W * Matrix.diagonal t⁻¹) j i := by
    conv_lhs => rw [← hs]
    rfl
  apply le_one_of_sq
  have e : ‖(Matrix.diagonal t * W * Matrix.diagonal t⁻¹) i j‖ ^ 2 = ‖W i j‖ * ‖W j i‖ := by
    rw [sq]
    conv_lhs => arg 2; rw [hji]
    rw [hM, hM]
    have hi : ‖t i‖ ≠ 0 := norm_ne_zero_iff.2 (ht i)
    have hj : ‖t j‖ ≠ 0 := norm_ne_zero_iff.2 (ht j)
    simp only [norm_mul, norm_inv]
    field_simp
  rw [e]
  exact mul_le_one₀ (hW i j) (norm_nonneg _) (hW j i)

theorem stab_bound (x ai aj ti tj : Ql p) (hti : ti ≠ 0) (htj : tj ≠ 0) (hi : ti ^ 2 = ai) (hj : tj ^ 2 = aj)
    (hx : ‖x‖ ≤ 1) (hy : ‖ai⁻¹ * x * aj‖ ≤ 1) : ‖ti⁻¹ * x * tj‖ ≤ 1 := by
  apply le_one_of_sq
  have e : ‖ti⁻¹ * x * tj‖ ^ 2 = ‖x‖ * ‖ai⁻¹ * x * aj‖ := by
    rw [← hi, ← hj]
    have h1 : ‖ti‖ ≠ 0 := norm_ne_zero_iff.2 hti
    simp only [norm_mul, norm_inv, norm_pow]
    field_simp
  rw [e]
  exact mul_le_one₀ hx (norm_nonneg _) hy

theorem scale {n : ℕ} (M : Matrix (Fin n) (Fin n) (Ql p)) : ∃ μ : Ql p, μ ≠ 0 ∧ ∀ i j, ‖μ * M i j‖ ≤ 1 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (Ql p)
  have hS0 : (0 : ℝ) ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hpos : (0 : ℝ) < 1 / ((∑ i, ∑ j, ‖M i j‖) + 1) := div_pos one_pos (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hx1
  refine ⟨x ^ N, pow_ne_zero _ (norm_pos_iff.1 hx0), fun i j => ?_⟩
  have hle : ‖M i j‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (M i j))
      (Finset.mem_univ i))
    exact Finset.single_le_sum (fun j _ => norm_nonneg (M i j)) (Finset.mem_univ j)
  rw [norm_mul, norm_pow]
  have hN' : ‖x‖ ^ N * ((∑ i, ∑ j, ‖M i j‖) + 1) < 1 := by
    rw [lt_div_iff₀ (by linarith)] at hN
    exact hN
  have h0 : 0 ≤ ‖x‖ ^ N := pow_nonneg (norm_nonneg x) N
  calc ‖x‖ ^ N * ‖M i j‖ ≤ ‖x‖ ^ N * ((∑ i, ∑ j, ‖M i j‖) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h0
    _ ≤ 1 := hN'.le

theorem int_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) (Ql p)) (hM : ∀ i j, M i j ∈ Ol p) (hN : ∀ i j, N i j ∈ Ol p)
    (i j : Fin n) : (M * N) i j ∈ Ol p := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hM i k) (hN k j)

theorem int_map {n : ℕ} (M : Matrix (Fin n) (Fin n) (Ol p)) (i j : Fin n) :
    M.map (algebraMap (Ol p) (Ql p)) i j ∈ Ol p := (M i j).2

end IntegralSymmetricBound
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace MidpointConjugationEntries
variable {F : Type} [Field F] {n : ℕ}

theorem hat {a t : Fin n → F} (ht : ∀ i, t i ^ 2 = a i) (ht0 : ∀ i, t i ≠ 0) :
    (fun i => a⁻¹ i * t i) = t⁻¹ := by
  funext i
  simp only [Pi.inv_apply]
  rw [← ht i, pow_two, mul_inv, mul_assoc, inv_mul_cancel₀ (ht0 i), mul_one]

theorem hta {a t : Fin n → F} (ht : ∀ i, t i ^ 2 = a i) (ht0 : ∀ i, t i ≠ 0) :
    (fun i => t⁻¹ i * a i) = t := by
  funext i
  simp only [Pi.inv_apply]
  rw [← ht i, pow_two, ← mul_assoc, inv_mul_cancel₀ (ht0 i), one_mul]

theorem dinv (t : Fin n → F) (ht0 : ∀ i, t i ≠ 0) :
    Matrix.diagonal t * Matrix.diagonal t⁻¹ = 1 ∧ Matrix.diagonal t⁻¹ * Matrix.diagonal t = 1 := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i => t i * t⁻¹ i) = fun _ => (1 : F) := funext fun i => by simp [ht0 i]
  have h2 : (fun i => t⁻¹ i * t i) = fun _ => (1 : F) := funext fun i => by simp [ht0 i]
  rw [h1, h2]
  exact ⟨Matrix.diagonal_one, Matrix.diagonal_one⟩

variable (J Uf Ui Vf Vi : Matrix (Fin n) (Fin n) F) (a t : Fin n → F)

theorem gram (hU2 : Ui * Uf = 1) (ht : ∀ i, t i ^ 2 = a i) (ht0 : ∀ i, t i ≠ 0)
    (hJ : J = Vi * Matrix.diagonal a⁻¹ * Ui) :
    (Uf * Matrix.diagonal t)ᵀ * J * (Uf * Matrix.diagonal t) =
      Matrix.diagonal t * (Ufᵀ * Vi) * Matrix.diagonal t⁻¹ := by
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hJ]
  calc Matrix.diagonal t * Ufᵀ * (Vi * Matrix.diagonal a⁻¹ * Ui) * (Uf * Matrix.diagonal t)
      = Matrix.diagonal t * (Ufᵀ * Vi) * (Matrix.diagonal a⁻¹ * (Ui * Uf) * Matrix.diagonal t) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hat ht ht0]

theorem gram_inv_eq_diagonal_conj (hU2 : Ui * Uf = 1) (ht : ∀ i, t i ^ 2 = a i) (ht0 : ∀ i, t i ≠ 0)
    (hJi : J⁻¹ = Uf * Matrix.diagonal a * Vf) :
    (Matrix.diagonal t⁻¹ * Ui) * J⁻¹ * (Matrix.diagonal t⁻¹ * Ui)ᵀ =
      Matrix.diagonal t * (Vf * Uiᵀ) * Matrix.diagonal t⁻¹ := by
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hJi]
  calc Matrix.diagonal t⁻¹ * Ui * (Uf * Matrix.diagonal a * Vf) * (Uiᵀ * Matrix.diagonal t⁻¹)
      = (Matrix.diagonal t⁻¹ * (Ui * Uf) * Matrix.diagonal a) * (Vf * Uiᵀ) * Matrix.diagonal t⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hta ht ht0]

theorem diagonal_conj_eq_form_conj (hV1 : Vf * Vi = 1) (hJi : J⁻¹ = Uf * Matrix.diagonal a * Vf)
    (hJ : J = Vi * Matrix.diagonal a⁻¹ * Ui) (T : Matrix (Fin n) (Fin n) F) :
    Matrix.diagonal a⁻¹ * (Ui * T * Uf) * Matrix.diagonal a = Vf * (J * T * J⁻¹) * Vi := by
  have hVV : ∀ X : Matrix (Fin n) (Fin n) F, Vf * (Vi * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV1, Matrix.one_mul]
  rw [hJi, hJ]
  simp only [Matrix.mul_assoc, hVV, hV1, Matrix.mul_one]

theorem diagonal_conj_assoc (T : Matrix (Fin n) (Fin n) F) :
    Matrix.diagonal t⁻¹ * Ui * T * (Uf * Matrix.diagonal t) =
      Matrix.diagonal t⁻¹ * (Ui * T * Uf) * Matrix.diagonal t := by
  simp only [Matrix.mul_assoc]

theorem entry (M : Matrix (Fin n) (Fin n) F) (s u : Fin n → F) (i j : Fin n) :
    (Matrix.diagonal s * M * Matrix.diagonal u) i j = s i * M i j * u j := by
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

end MidpointConjugationEntries
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace MidpointFromSmithForm
open IntegralSymmetricBound MidpointConjugationEntries
variable {p : ℕ} [Fact p.Prime]

theorem gl_map {n : ℕ} (U : GL (Fin n) (Ol p)) :
    U.val.map (algebraMap (Ol p) (Ql p)) * (U⁻¹).val.map (algebraMap (Ol p) (Ql p)) = 1 ∧
    (U⁻¹).val.map (algebraMap (Ol p) (Ql p)) * U.val.map (algebraMap (Ol p) (Ql p)) = 1 := by
  constructor
  · rw [← Matrix.map_mul, U.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, U.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

theorem smMid : SelfDualLattice.MidpointOfSmithForm := by
  intro hS p n _ J hJs hJd
  obtain ⟨μ, hμ, hμJ⟩ := scale J⁻¹
  let A : Matrix (Fin n) (Fin n) (Ol p) := Matrix.of fun i j => ⟨μ * J⁻¹ i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hμJ i j)⟩
  obtain ⟨U, V, d, hUDV⟩ := hS (Ol p) n A
  set ι := algebraMap (Ol p) (Ql p) with hι
  have hA : A.map ι = μ • J⁻¹ := by ext i j; rfl
  set Uf := U.val.map ι with hUf
  set Ui := (U⁻¹).val.map ι with hUi
  set Vf := V.val.map ι with hVf
  set Vi := (V⁻¹).val.map ι with hVi
  obtain ⟨hU1, hU2⟩ := gl_map U
  obtain ⟨hV1, hV2⟩ := gl_map V
  have hE : μ • J⁻¹ = Uf * Matrix.diagonal (fun i => ι (d i)) * Vf := by
    rw [← hA, hUDV, Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero ι)]
  have hJi0 : (J⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv]
    exact Ring.inverse_eq_inv (J.det) ▸ inv_ne_zero hJd
  have hd : ∀ i, ι (d i) ≠ 0 := by
    intro i h
    have hdet := congrArg Matrix.det hE
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero, zero_mul] at hdet
    exact mul_ne_zero (pow_ne_zero _ hμ) hJi0 hdet
  set a : Fin n → Ql p := fun i => μ⁻¹ * ι (d i) with hadef
  have ha : ∀ i, a i ≠ 0 := fun i => mul_ne_zero (inv_ne_zero hμ) (hd i)
  have hJi : J⁻¹ = Uf * Matrix.diagonal a * Vf := by
    have h1 : Matrix.diagonal a = μ⁻¹ • Matrix.diagonal (fun i => ι (d i)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [hadef]
      · simp [Matrix.diagonal_apply, h]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, ← hE, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (a i) two_pos
  have ht0 : ∀ i, t i ≠ 0 := fun i h => ha i (by rw [← ht i, h, zero_pow two_ne_zero])
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJd
  have hJ : J = Vi * Matrix.diagonal a⁻¹ * Ui := by
    have h1 : J⁻¹ * (Vi * Matrix.diagonal a⁻¹ * Ui) = 1 := by
      rw [hJi]
      calc Uf * Matrix.diagonal a * Vf * (Vi * Matrix.diagonal a⁻¹ * Ui)
          = Uf * (Matrix.diagonal a * (Vf * Vi) * Matrix.diagonal a⁻¹) * Ui := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [hV1, Matrix.mul_one, (dinv a ha).1, Matrix.mul_one, hU1]
    rw [← Matrix.nonsing_inv_nonsing_inv J hu]
    exact Matrix.inv_eq_right_inv h1
  obtain ⟨dt1, dt2⟩ := dinv t ht0
  have hP1 : (Uf * Matrix.diagonal t) * (Matrix.diagonal t⁻¹ * Ui) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal t), dt1, Matrix.one_mul, hU1]
  have hP2 : (Matrix.diagonal t⁻¹ * Ui) * (Uf * Matrix.diagonal t) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ui, hU2, Matrix.one_mul, dt2]
  let P : GL (Fin n) (Ql p) := ⟨Uf * Matrix.diagonal t, Matrix.diagonal t⁻¹ * Ui, hP1, hP2⟩
  set Cf := (Uf * Matrix.diagonal t)ᵀ * J * (Uf * Matrix.diagonal t) with hCfd
  set Cif := (Matrix.diagonal t⁻¹ * Ui) * J⁻¹ * (Matrix.diagonal t⁻¹ * Ui)ᵀ with hCifd
  have hCfT : Cfᵀ = Cf := by
    simp only [hCfd, Matrix.transpose_mul, Matrix.transpose_transpose, hJs, Matrix.mul_assoc]
  have hCifT : Cifᵀ = Cif := by
    simp only [hCifd, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hJs,
      Matrix.mul_assoc]
  have hW : ∀ i j, ‖(Ufᵀ * Vi) i j‖ ≤ 1 := fun i j => by
    rw [hUf, hVi, ← Matrix.transpose_map, ← Matrix.map_mul]
    exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (int_map _ i j)
  have hW' : ∀ i j, ‖(Vf * Uiᵀ) i j‖ ≤ 1 := fun i j => by
    rw [hVf, hUi, ← Matrix.transpose_map, ← Matrix.map_mul]
    exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (int_map _ i j)
  have hCb : ∀ i j, ‖Cf i j‖ ≤ 1 := by
    have e := gram J Uf Ui Vi a t hU2 ht ht0 hJ
    intro i j
    rw [hCfd, e]
    refine sym_bound t ht0 _ hW ?_ i j
    rw [← e]
    exact hCfT
  have hCib : ∀ i j, ‖Cif i j‖ ≤ 1 := by
    have e := gram_inv_eq_diagonal_conj J Uf Ui Vf a t hU2 ht ht0 hJi
    intro i j
    rw [hCifd, e]
    refine sym_bound t ht0 _ hW' ?_ i j
    rw [← e]
    exact hCifT
  have hCC : Cf * Cif = 1 := by
    have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hu
    calc Cf * Cif = (Uf * Matrix.diagonal t)ᵀ * (J * ((Uf * Matrix.diagonal t) * (Matrix.diagonal t⁻¹ * Ui)) * J⁻¹)
          * (Matrix.diagonal t⁻¹ * Ui)ᵀ := by simp only [hCfd, hCifd, Matrix.mul_assoc]
      _ = ((Matrix.diagonal t⁻¹ * Ui) * (Uf * Matrix.diagonal t))ᵀ := by
          rw [hP1, Matrix.mul_one, hJJ, Matrix.mul_one, ← Matrix.transpose_mul]
      _ = 1 := by rw [hP2, Matrix.transpose_one]
  let Co : Matrix (Fin n) (Fin n) (Ol p) := Matrix.of fun i j => ⟨Cf i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hCb i j)⟩
  let Cinv : Matrix (Fin n) (Fin n) (Ol p) := Matrix.of fun i j => ⟨Cif i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hCib i j)⟩
  have hCo : Co * Cinv = 1 := by
    have h : (Co * Cinv).map ι = (1 : Matrix (Fin n) (Fin n) (Ol p)).map ι := by
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)]
      exact hCC
    exact Matrix.map_injective (fun x y hxy => Subtype.ext hxy) h
  let C : GL (Fin n) (Ol p) := ⟨Co, Cinv, hCo, mul_eq_one_comm.1 hCo⟩
  refine ⟨P, C, ?_, ?_, ?_⟩
  · ext i j
    exact congrFun (congrFun hCfT i) j
  · ext i j
    rfl
  · intro T hT hJT i j
    have hT' : ∀ i j, (Ui * T * Uf) i j ∈ Ol p := int_mul _ _ (int_mul _ _ (int_map _) hT) (int_map _)
    have hK : ∀ i j, (Matrix.diagonal a⁻¹ * (Ui * T * Uf) * Matrix.diagonal a) i j ∈ Ol p := by
      rw [diagonal_conj_eq_form_conj J Uf Ui Vf Vi a hV1 hJi hJ T]
      exact int_mul _ _ (int_mul _ _ (int_map _) hJT) (int_map _)
    show (Matrix.diagonal t⁻¹ * Ui * T * (Uf * Matrix.diagonal t)) i j ∈ Ol p
    rw [diagonal_conj_assoc Uf Ui t T, entry]
    have hk := hK i j
    rw [entry] at hk
    exact mem_padicClosureIntegers_iff_norm_le_one₂.2 (stab_bound _ (a i) (a j) (t i) (t j) (ht0 i) (ht0 j) (ht i) (ht j)
      (mem_padicClosureIntegers_iff_norm_le_one₂.1 (hT' i j)) (by simpa using mem_padicClosureIntegers_iff_norm_le_one₂.1 hk))

end MidpointFromSmithForm
end DeRhamReciprocity
end
end
section

noncomputable section
namespace DeRhamReciprocity
namespace FlagRescalingStatements

theorem smithV_holds : SmithV := SmithNormalFormValuation.smithV

theorem uniformBoundBelowOne_holds : UniformBoundBelowOne := UniformCongruenceBound.unif

end FlagRescalingStatements

namespace SelfDualLattice

theorem smMid_holds : MidpointOfSmithForm := MidpointFromSmithForm.smMid

theorem existsMidpointBasis_holds : ExistsMidpointBasis := MidpointFromSmithForm.smMid FlagRescalingStatements.smithV_holds

theorem selfDualLattice_of_midpoint (h : MidSdL) : FlagRescalingStatements.SdL := h existsMidpointBasis_holds

end SelfDualLattice
end DeRhamReciprocity

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace RestrictionAndIsomorphism
variable {p n m : ℕ} [Fact p.Prime]

theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem rep_up {K L : Fld} {r : Rep n (Ol p)} (h : IsRep (Gal K) r) (le : K ≤ L) : IsRep (Gal L) r :=
  ⟨fun a ha b hb => h.1 a (gal_anti le ha) b (gal_anti le hb), h.2.mono (gal_anti le)⟩

theorem pol_up {K L : Fld} {e : ℤ} {r : Rep n (Ol p)} (h : IsSymmetricallyPolarised K e r) (le : K ≤ L) : IsSymmetricallyPolarised L e r := by
  intro c hc
  obtain ⟨J, h1, h2, h3⟩ := h c hc
  exact ⟨J, h1, h2, fun g hg => h3 g (gal_anti le hg)⟩

omit [Fact p.Prime] in
theorem mu_up {K L : Fld} (h : ContainsTwoPRootsOfUnity p K) (le : K ≤ L) : ContainsTwoPRootsOfUnity p L := fun z hz => le (h z hz)

theorem isIrreducibleOnCyclotomicTower_of_spans {K : Fld} {r r' : Rep n (Ol p)} (h : Spans (RegularElements K r') (gen r)) : IsIrreducibleOnCyclotomicTower K r := by
  unfold IsIrreducibleOnCyclotomicTower Spans at *
  exact eq_top_iff.2 (h.symm.le.trans (Submodule.span_mono (Set.image_mono fun g hg => hg.1)))

theorem gap_mono {κ κ' : ℤ} {ν : HodgeTateWeightFamily p} (h : Gap κ' ν) (le : κ ≤ κ') : Gap κ ν :=
  fun j x hx y hy hxy => lt_of_le_of_lt le (h j x hx y hy hxy)

theorem sdA_false_of_sdA {T : Prop} {L : Fld} [NumberField L] {ι : Ql p ≃+* ℂ} {e : ℤ} {ν : HodgeTateWeightFamily p} {A : Rep m (Ol p)}
    {π : Cusp L (Fin m)} (h : IsInitialAutomorphicRep T L ι e ν A π) : IsInitialAutomorphicRep False L ι e ν A π := by
  obtain ⟨ν', h1, -⟩ := h.pcr
  exact ⟨h.aut, h.sph, h.pol, h.big, h.pure, ⟨ν', h1, False.elim⟩⟩

theorem iso_refl {H : Subgroup G} {r : Rep n (Ql p)} : Iso H r r := ⟨1, fun h _ => by simp⟩

theorem nodup_sumset_of_spread_le_gap {s t : Multiset ℤ} {C κ : ℤ} (hs : s.Nodup) (ht : t.Nodup)
    (hC : ∀ x ∈ s, ∀ y ∈ s, |x - y| ≤ C) (hg : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → κ < |x - y|) (le : C ≤ κ) :
    (multisetSumset s t).Nodup := by
  unfold multisetSumset
  rw [Multiset.nodup_bind]
  refine ⟨fun a _ => ht.map (fun x y h => by simpa using h), ?_⟩
  refine hs.pairwise fun a ha b hb hab => ?_
  show Disjoint _ _
  rw [Multiset.disjoint_left]
  intro z hza hzb
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hza
  obtain ⟨y', hy', hyy⟩ := Multiset.mem_map.1 hzb
  have hne : y' ≠ y := fun h => hab (by subst h; omega)
  have h1 := hg y' hy' y hy hne
  have h2 := hC a ha b hb
  have : y' - y = a - b := by omega
  rw [this] at h1
  omega

end RestrictionAndIsomorphism
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AuxiliaryFactorAssembly

theorem pt_of (𝓛 : LocalTheoryOverP) (b T : Prop) (hL : 𝓛.Laws) (kit : AvoidFieldsAndWitnesses) (seed : InitialAutomorphicRepExists T) (lift : AutomorphyLiftingStatement₂ 𝓛 b T) (ssl : LatticesWithEqualReductions b)
    (auxiliaryHypothesis₃ : TnL) (isol : IsomorphismInvariance₂) (upl : UpL) (relt : PotentiallyCrystallineLaws) (frat : FrattiniAvoidFieldKeepsJointImage) (bcx : BcX) (tenx : TensorProductProperties) (jd0 : JointDensityDichotomy)
    (jd1 : JointDensityByDimension) (spant : TensorProductSpans) : PT 𝓛 b := by
  intro p n _ ι K Y _ μ ρ B π m₀ κ hn hK hMu hY hM hbp
  obtain ⟨k1, k2, -, k4, k5, -, -, -, k9, k10⟩ := kit
  have rB : IsRep (Gal K) B := hM.aut.att.1
  obtain ⟨M1, hM1, kM1⟩ := k9 p n K ρ hK hM.rep
  obtain ⟨M2, hM2, kM2⟩ := k9 p n K B hK rB
  obtain ⟨M, hMav, hMle⟩ := k1 K (M1 ⊔ M2) hK (by have := hM1.fin; have := hM2.fin; infer_instance)
  have kill : ∀ g ∈ Gal M, red ρ g = 1 ∧ red B g = 1 := fun g hg =>
    ⟨kM1 g (RestrictionAndIsomorphism.gal_anti (le_sup_left.trans hMle) hg), kM2 g (RestrictionAndIsomorphism.gal_anti (le_sup_right.trans hMle) hg)⟩
  have hn0 : 0 < n := by omega
  obtain ⟨Y1, hY1, hup⟩ := (upl frat bcx jd0 jd1 spant relt p n ι K (AutomorphyLifting.E.hf n) μ B π hn0 hK).1 𝓛 ρ hL hM
  obtain ⟨Y', hY', hYle⟩ := k1 K (Y ⊔ Y1) hK (by have := hY.fin; have := hY1.fin; infer_instance)
  obtain ⟨C, hC⟩ := k10 p n K ι (AutomorphyLifting.E.hf n) μ B π hM.aut
  obtain ⟨m, L, hLn, α, A, ν, hm, hext, hsd, hgap, habs⟩ := seed p ι K M Y' (max m₀ (2 * n + 1)) (max κ C)
    (fun m => AutomorphyLifting.E.hf (n * m) - AutomorphyLifting.E.hf n) hK hMu hMav hY'
  have hKL : K ≤ L := k4 K L Y' hext
  have hLfd : Fd L := hext.fd
  have hm1 : 2 * n + 1 < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hm0 : 0 < m := by omega
  obtain ⟨πL, hML⟩ := hup L hLfd hKL (k5 K L Y1 Y' hext.disj (le_sup_right.trans hYle))
  have rρL : IsRep (Gal L) ρ := hML.rep
  have rBL : IsRep (Gal L) B := hML.aut.att.1
  have rAL : IsRep (Gal L) A := hsd.aut.att.1
  have sp := spant p m n L A ρ B hm0 inferInstance rAL rρL rBL
  have jd := jd1 jd0 p m (n + n) L A (repDirectSum ρ B) inferInstance rAL sp.2.2.1 hsd.big
  have hdens : Dens L A (repDirectSum ρ B) := jd.1 (by omega)
  have hspan : RegularElementsSpan₂ L (tn ρ A) (tn B A) := sp.2.1 hdens hML.span
  have irrA : Irr (Gal L) (gen A) := jd.2.1 L le_rfl inferInstance
  have tρ := auxiliaryHypothesis₃ p n m L ρ B A hLfd rρL rBL rAL
  have tB := auxiliaryHypothesis₃ p n m L B B A hLfd rBL rBL rAL
  have rT : IsRep (Gal L) (tn ρ A) := tρ.1
  have rTB : IsRep (Gal L) (tn B A) := tB.1
  have irrTB : Irr (Gal L) (gen (tn B A)) :=
    (spant p m (n * m) L A (tn B A) (tn B A) hm0 inferInstance rAL rTB rTB).2.2.2 (RestrictionAndIsomorphism.isIrreducibleOnCyclotomicTower_of_spans hspan.2)
  have hnod : ∀ j, (multisetSumset (μ j) (ν j)).Nodup := fun j =>
    RestrictionAndIsomorphism.nodup_sumset_of_spread_le_gap (hM.aut.reg j).1 (hsd.aut.reg j).1 (hC j) (hgap j) (le_max_right _ _)
  have he : AutomorphyLifting.E.hf n + (AutomorphyLifting.E.hf (n * m) - AutomorphyLifting.E.hf n) = AutomorphyLifting.E.hf (n * m) := add_sub_cancel _ _
  obtain ⟨Ψ, hΨ, hΨs⟩ := tenx p n m ι L (AutomorphyLifting.E.hf n) _ μ ν B A πL α hn0 hm0 hLfd hML.aut hsd.aut hnod irrTB
  rw [he] at hΨ
  have hcong : Cong L (tn ρ A) (tn B A) := tρ.2.2.2.2 K M hKL hM.rep rB habs kill
  have polT : IsSymmetricallyPolarised L (AutomorphyLifting.E.hf (n * m)) (tn B A) := by
    have := tB.2.1 _ _ hML.pol hsd.pol
    rwa [he] at this
  have polR : b → IsSymmetricallyPolarised L (AutomorphyLifting.E.hf (n * m)) (tn ρ A) := fun hb => by
    have := tρ.2.1 _ _ (RestrictionAndIsomorphism.pol_up (hbp hb) hKL) hsd.pol
    rwa [he] at this
  obtain ⟨S, S', rS, rS', iS, iS', hcg⟩ :=
    ssl p (n * m) L (AutomorphyLifting.E.hf (n * m)) (tn ρ A) (tn B A) hLfd rT rTB (fun hb => ⟨polR hb, polT⟩) hcong
  have hnm : 0 < n * m := Nat.mul_pos hn0 hm0
  have iso := isol p (n * m) ι L (tn ρ A) (tn B A) S S' hnm rS rS' rT iS iS' hLfd
  have isoA := isol p m ι L A A A A hm0 rAL rAL rAL RestrictionAndIsomorphism.iso_refl RestrictionAndIsomorphism.iso_refl hLfd
  have unrA : AutomorphyLifting.UnrAe L A := isoA.2.2.2.2.2.2.1 _ _ _ hsd.aut
  obtain ⟨ν', hpcr, hTν⟩ := hsd.pcr
  have laws := hL p n ι L ρ B μ hLfd rρL rBL hML.geo hML.geometricCondition hML.rel
  obtain ⟨g1, g2, r12⟩ := laws.2.1 m A ν' ν _ α hpcr hsd.aut hsd.sph irrA
  have laws2 := hL p (n * m) ι L (tn ρ A) (tn B A) _ hLfd rT rTB g1 g2 r12
  obtain ⟨gS, gS', rSS⟩ := laws2.2.2 S S' rS rS' iS iS'
  obtain ⟨Y'', hY'', hYY⟩ := k1 L Y hLfd hY.fin
  have h1nm : 1 < n * m := lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n hm0)
  obtain ⟨L2, hL2n, π2, hext2, haut2, hsph2⟩ := lift p (n * m) ι L Y'' (fun j => multisetSumset (μ j) (ν j)) S S' Ψ h1nm hLfd
    (RestrictionAndIsomorphism.mu_up hMu hKL) hY'' rS (iso.1 (tρ.2.2.2.1 hML.unr unrA)) (iso.2.2.2.2.2.1 _ _ _ hΨ)
    (fun hs P hP hp => hΨs P hP (hML.sph hs P hP hp) (hsd.sph P hP hp)) (iso.2.2.2.2.1 _ polT) hcg (iso.2.1 hspan)
    (fun P hP hp => ⟨iso.2.2.1 P (tρ.2.2.1 P (hML.mon P hP hp).1),
      iso.2.2.2.1 P ((hML.mon P hP hp).2 m L A le_rfl inferInstance rAL (hsd.pure P hP hp))⟩) rSS
    ⟨fun j => multisetSumset (μ j) (ν' j), gS, gS', fun t => by funext j; rw [hTν t]⟩
  have hLL2 : L ≤ L2 := k4 L L2 Y'' hext2
  obtain ⟨α2, hsd2⟩ := (upl frat bcx jd0 jd1 spant relt p m ι L _ ν A α hm0 hLfd).2 T hsd L2 hext2.fd hLL2
  exact ⟨m, L2, hL2n, α2, A, ν, π2, lt_of_le_of_lt (le_max_left _ _) hm,
    k2 K L L2 Y Y'' ⟨hext.fd, hext.chain, k5 K L Y Y' hext.disj (le_sup_left.trans hYle)⟩ hext2 hYY,
    RestrictionAndIsomorphism.sdA_false_of_sdA hsd2, RestrictionAndIsomorphism.gap_mono hgap (le_max_left _ _), iso.2.2.2.2.2.2.2 L2 b _ _ _ hLL2 haut2, hsph2⟩

end AuxiliaryFactorAssembly
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace ConjugateRepresentationIso
variable {p n : ℕ} [Fact p.Prime]

theorem map_val {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : GL (Fin n) R) :
    (Matrix.GeneralLinearGroup.map f A).val = A.val.map f := rfl

theorem isHom_one {H : Subgroup G} {M : Type} [Group M] {r : G → M} (h : IsHom H r) : r 1 = 1 := by
  have h1 := h 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h1
  exact mul_left_cancel (h1.symm.trans (mul_one _).symm)

def redHom {K : Fld} (S : Rep n (Ol p)) (h : IsRep (Gal K) S) : Gal K →* GL (Fin n) (kl p) where
  toFun g := red S g
  map_one' := by
    show red S 1 = 1
    simp only [red, isHom_one h.1, map_one]
  map_mul' a b := by
    show red S (a * b) = red S a * red S b
    simp only [red, h.1 a a.2 b b.2, map_mul]

theorem redHom_apply {K : Fld} (S : Rep n (Ol p)) (h : IsRep (Gal K) S) (g : Gal K) : redHom S h g = red S g := rfl

theorem red_charpoly {K : Fld} {R S : Rep n (Ol p)} (h : Iso (Gal K) (gen R) (gen S)) :
    ∀ g ∈ Gal K, (red R g).val.charpoly = (red S g).val.charpoly := fun g hg => by
  obtain ⟨X, hX⟩ := h
  have e1 : (gen R g).val.charpoly = (gen S g).val.charpoly := by
    rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
    exact (Matrix.charpoly_units_conj X (gen R g).val).symm
  have inj : Function.Injective (algebraMap (Ol p) (Ql p)) := Subtype.val_injective
  simp only [gen, map_val, Matrix.charpoly_map] at e1
  have e2 := Polynomial.map_injective _ inj e1
  simp only [red, map_val, Matrix.charpoly_map, e2]

theorem lift_gl (X : GL (Fin n) (kl p)) :
    ∃ Y : GL (Fin n) (Ol p), Matrix.GeneralLinearGroup.map (residue (Ol p)) Y = X := by
  choose s hs using residue_surjective (R := Ol p)
  have e : (X.val.map s).map (residue (Ol p)) = X.val := by ext i j; simp [hs]
  have hu : IsUnit (X.val.map s) := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
    simp only [RingHom.mapMatrix_apply, e]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero)
  exact ⟨hu.unit, Units.ext (by rw [map_val]; exact e)⟩

def cj (Y : GL (Fin n) (Ol p)) (S : Rep n (Ol p)) : Rep n (Ol p) := fun g => Y⁻¹ * S g * Y

theorem gen_conjRep (Y : GL (Fin n) (Ol p)) (S : Rep n (Ol p)) (g : G) :
    gen (cj Y S) g = (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Y)⁻¹ * gen S g *
      Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Y := by
  simp only [gen, cj, map_mul, map_inv]

theorem red_conjRep (Y : GL (Fin n) (Ol p)) (S : Rep n (Ol p)) (g : G) :
    red (cj Y S) g = (Matrix.GeneralLinearGroup.map (residue (Ol p)) Y)⁻¹ * red S g *
      Matrix.GeneralLinearGroup.map (residue (Ol p)) Y := by
  simp only [red, cj, map_mul, map_inv]

theorem isRep_conjRep {H : Subgroup G} (Y : GL (Fin n) (Ol p)) {S : Rep n (Ol p)} (h : IsRep H S) : IsRep H (cj Y S) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · simp only [cj, h.1 a ha b hb, mul_assoc, mul_inv_cancel_left]
  · have e : (fun g => (gen (cj Y S) g).val) = fun g =>
        (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Y)⁻¹.val * (gen S g).val *
          (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Y).val := by
      funext g; rw [gen_conjRep]; rfl
    rw [e]
    exact (continuousOn_const.mul h.2).mul continuousOn_const

theorem iso_conjRep {H : Subgroup G} (Y : GL (Fin n) (Ol p)) {R S : Rep n (Ol p)} (h : Iso H (gen R) (gen S)) :
    Iso H (gen R) (gen (cj Y S)) := by
  obtain ⟨X, hX⟩ := h
  refine ⟨(Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Y)⁻¹ * X, fun g hg => ?_⟩
  rw [gen_conjRep, hX g hg]
  group

end ConjugateRepresentationIso
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace EqualReductionsUnpolarised

theorem latticesWithEqualReductions_false_of (bnc : BNc) (sse : SSe) : LatticesWithEqualReductions False := by
  intro p n _ K e R R' hK rR rR' _ hc
  obtain ⟨S, rS, iS, ssS⟩ := sse p n K R hK.1.fd rR
  obtain ⟨S0, rS0, iS0, ssS0⟩ := sse p n K R' hK.1.fd rR'
  obtain ⟨X, hX⟩ := bnc (kl p) n (Gal K) (ConjugateRepresentationIso.redHom S rS) (ConjugateRepresentationIso.redHom S0 rS0)
    (fun V hV => by
      obtain ⟨V', h1, h2⟩ := ssS V fun g hg v hv => hV ⟨g, hg⟩ v hv
      exact ⟨V', fun g v hv => h1 g g.2 v hv, h2⟩)
    (fun V hV => by
      obtain ⟨V', h1, h2⟩ := ssS0 V fun g hg v hv => hV ⟨g, hg⟩ v hv
      exact ⟨V', fun g v hv => h1 g g.2 v hv, h2⟩)
    (fun g => by
      simp only [ConjugateRepresentationIso.redHom_apply]
      rw [← ConjugateRepresentationIso.red_charpoly iS g g.2, hc g g.2, ConjugateRepresentationIso.red_charpoly iS0 g g.2])
  obtain ⟨Y, hY⟩ := ConjugateRepresentationIso.lift_gl X
  refine ⟨S, ConjugateRepresentationIso.cj Y S0, rS, ConjugateRepresentationIso.isRep_conjRep Y rS0, iS, ConjugateRepresentationIso.iso_conjRep Y iS0, fun g hg => ?_, fun h => h.elim⟩
  have h1 := hX ⟨g, hg⟩
  simp only [ConjugateRepresentationIso.redHom_apply] at h1
  rw [ConjugateRepresentationIso.red_conjRep, hY, h1]
  group

end EqualReductionsUnpolarised
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace ConjugationPairingMatrix
variable {p n : ℕ} [Fact p.Prime]

theorem cc_one {c : G} (hc : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext x
  simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply]
  apply φ.injective
  rw [hφ, hφ, Complex.conj_conj]

theorem c_mem {K : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun _ hx =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx.2 c (Subgroup.subset_closure hc)

theorem complexConj_conj_mem_gal₃ {K : Fld} (hK : Fd K) {c : G} (hc : GreenbergWilesCohomology.Conj c) {g : G} (hg : g ∈ Gal K) : c * g * c ∈ Gal K := by
  have hF : Gal K ≤ Gal (kp K) := RestrictionAndIsomorphism.gal_anti inf_le_left
  have h1 := c_mem (K := K) hc
  have hcg : c * g ∉ Gal K := fun h => hK.1.cx c hc (by
    have := (Gal K).mul_mem h ((Gal K).inv_mem hg)
    simpa using this)
  exact hK.1.two (c * g) ((Gal _).mul_mem h1 (hF hg)) c h1 hcg (hK.1.cx c hc)

def thHom {K : Fld} (c : G) (cc : c * c = 1) (h : ∀ g ∈ Gal K, c * g * c ∈ Gal K) : Gal K →* Gal K where
  toFun g := ⟨c * g * c, h g g.2⟩
  map_one' := Subtype.ext (by show c * 1 * c = 1; rw [mul_one, cc])
  map_mul' a b := Subtype.ext (by
    show c * (a * b : G) * c = c * a * c * (c * b * c)
    rw [show c * (a : G) * c * (c * b * c) = c * a * (c * c) * b * c by group, cc]
    group)

theorem thHom_apply {K : Fld} (c : G) (cc : c * c = 1) (h : ∀ g ∈ Gal K, c * g * c ∈ Gal K) (g : Gal K) :
    (thHom c cc h g : G) = c * g * c := rfl

theorem thHom_invol {K : Fld} (c : G) (cc : c * c = 1) (h : ∀ g ∈ Gal K, c * g * c ∈ Gal K) (g : Gal K) :
    thHom c cc h (thHom c cc h g) = g := Subtype.ext (by
  rw [thHom_apply, thHom_apply, show c * (c * (g : G) * c) * c = (c * c) * g * (c * c) by group, cc]
  group)

def nm (S : Rep n (Ol p)) (X : GL (Fin n) (Ol p)) (c g : G) : Matrix (Fin n) (Fin n) (Ol p) :=
  (S g).valᵀ * X.val * (S (c * g * c)).val

theorem twistedGram_map {R : Type} [CommRing R] (f : Ol p →+* R) (S : Rep n (Ol p)) (X : GL (Fin n) (Ol p)) (c g : G) :
    (nm S X c g).map f = ((S g).val.map f)ᵀ * X.val.map f * (S (c * g * c)).val.map f := by
  rw [nm, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]

theorem twistedGram_mul_inv (S : Rep n (Ol p)) (X : GL (Fin n) (Ol p)) (c g : G) :
    nm S X c g * ((S (c * g * c))⁻¹.val * (X⁻¹).val * ((S g)⁻¹.val)ᵀ) = 1 := by
  have e : nm S X c g * ((S (c * g * c))⁻¹.val * (X⁻¹).val * ((S g)⁻¹.val)ᵀ) =
      (S g).valᵀ * (X.val * ((S (c * g * c)).val * (S (c * g * c))⁻¹.val) * (X⁻¹).val) * ((S g)⁻¹.val)ᵀ := by
    simp only [nm, mul_assoc]
  rw [e, Units.mul_inv, mul_one, Units.mul_inv, mul_one, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

end ConjugationPairingMatrix
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace PairingUnderConjugation
open ConjugationPairingMatrix
variable {p n : ℕ} [Fact p.Prime]

theorem pairing_twistedGram {K : Fld} {e : ℤ} {c : G} {S : Rep n (Ol p)} {X : GL (Fin n) (Ol p)} (h : IsSymmetricUnimodularPairing K e c S X) {g : G}
    (hg : g ∈ Gal K) : eps p g ^ e • (nm S X c g).map (algebraMap (Ol p) (Ql p)) = X.val.map (algebraMap (Ol p) (Ql p)) := by
  have hP := h.2 g hg
  simp only [gen, ConjugateRepresentationIso.map_val] at hP
  rwa [twistedGram_map]

theorem key {K : Fld} {e : ℤ} {c : G} {S : Rep n (Ol p)} {X : GL (Fin n) (Ol p)} (h : IsSymmetricUnimodularPairing K e c S X) {g : G}
    (hg : g ∈ Gal K) (u : Ol p) (hu : algebraMap (Ol p) (Ql p) u = eps p g ^ e) : u • nm S X c g = X.val := by
  have hP := pairing_twistedGram h hg
  ext i j
  have := congrFun (congrFun hP i) j
  rw [← hu] at this
  simpa [Matrix.smul_apply, Matrix.map_apply] using this

theorem eps_int {K : Fld} {e : ℤ} {c : G} {S : Rep n (Ol p)} {X : GL (Fin n) (Ol p)} (h : IsSymmetricUnimodularPairing K e c S X) {g : G}
    (hg : g ∈ Gal K) (hn : 0 < n) : ∃ u : Ol p, algebraMap (Ol p) (Ql p) u = eps p g ^ e := by
  have hP := pairing_twistedGram h hg
  have h1 : eps p g ^ e • (1 : Matrix (Fin n) (Fin n) (Ql p)) =
      (X.val * ((S (c * g * c))⁻¹.val * (X⁻¹).val * ((S g)⁻¹.val)ᵀ)).map (algebraMap (Ol p) (Ql p)) := by
    rw [Matrix.map_mul, ← hP, Matrix.smul_mul, ← Matrix.map_mul, twistedGram_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨(X.val * ((S (c * g * c))⁻¹.val * (X⁻¹).val * ((S g)⁻¹.val)ᵀ)) ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
  have := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  simpa [Matrix.smul_apply, Matrix.map_apply] using this.symm

theorem u_ex {K : Fld} {e : ℤ} {c : G} {S S0 : Rep n (Ol p)} {X X0 : GL (Fin n) (Ol p)} (h : IsSymmetricUnimodularPairing K e c S X)
    (h0 : IsSymmetricUnimodularPairing K e c S0 X0) {g : G} (hg : g ∈ Gal K) :
    ∃ u : Ol p, u • nm S X c g = X.val ∧ u • nm S0 X0 c g = X0.val := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · obtain ⟨u, hu⟩ := eps_int h hg hn
    exact ⟨u, key h hg u hu, key h0 hg u hu⟩

theorem pair_red {S : Rep n (Ol p)} {X : GL (Fin n) (Ol p)} {c g : G} {u : Ol p} (h : u • nm S X c g = X.val) :
    residue (Ol p) u • ((red S g).valᵀ * X.val.map (residue (Ol p)) * (red S (c * g * c)).val) =
      X.val.map (residue (Ol p)) := by
  have e : (u • nm S X c g).map (residue (Ol p)) = residue (Ol p) u • (nm S X c g).map (residue (Ol p)) := by
    ext i j; simp
  rw [h, twistedGram_map] at e
  simp only [red, ConjugateRepresentationIso.map_val]
  exact e.symm

theorem pairing_conjRep {K : Fld} {e : ℤ} {c : G} {S0 : Rep n (Ol p)} {X0 : GL (Fin n) (Ol p)} (Y : GL (Fin n) (Ol p))
    (h : Pair K e c S0 (X0.val.map (algebraMap (Ol p) (Ql p)))) :
    Pair K e c (ConjugateRepresentationIso.cj Y S0) ((Y.valᵀ * X0.val * Y.val).map (algebraMap (Ol p) (Ql p))) := by
  intro g hg
  have hP := h g hg
  set A := Y.val.map (algebraMap (Ol p) (Ql p)) with hA
  set Ai := (Y⁻¹).val.map (algebraMap (Ol p) (Ql p)) with hAi
  have k2 : A * Ai = 1 := by
    rw [hA, hAi, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have k1 : Aiᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, k2, Matrix.transpose_one]
  have gv : ∀ x, (gen (ConjugateRepresentationIso.cj Y S0) x).val = Ai * (gen S0 x).val * A := fun x => by
    rw [ConjugateRepresentationIso.gen_conjRep, ← map_inv, Units.val_mul, Units.val_mul, ConjugateRepresentationIso.map_val, ConjugateRepresentationIso.map_val]
  rw [gv, gv, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.transpose_mul, Matrix.transpose_mul]
  have e : Aᵀ * ((gen S0 g).valᵀ * Aiᵀ) * (Aᵀ * X0.val.map (algebraMap (Ol p) (Ql p)) * A) *
      (Ai * (gen S0 (c * g * c)).val * A) =
      Aᵀ * ((gen S0 g).valᵀ * X0.val.map (algebraMap (Ol p) (Ql p)) * (gen S0 (c * g * c)).val) * A := by
    calc _ = Aᵀ * ((gen S0 g).valᵀ * (Aiᵀ * Aᵀ) * X0.val.map (algebraMap (Ol p) (Ql p)) * (A * Ai) *
          (gen S0 (c * g * c)).val) * A := by simp only [mul_assoc]
      _ = _ := by rw [k1, k2, mul_one, mul_one]
  rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, hP]

theorem exists_gl_eq_transpose_mul_mul (Y X0 : GL (Fin n) (Ol p)) : ∃ X' : GL (Fin n) (Ol p), X'.val = Y.valᵀ * X0.val * Y.val := by
  have dY := (Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit
  have dX := (Matrix.isUnit_iff_isUnit_det _).1 X0.isUnit
  exact ⟨((Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; exact (dY.mul dX).mul dY)).unit, rfl⟩

end PairingUnderConjugation
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace EqualReductionsPolarised

theorem latticesWithEqualReductions_true_of (bnc : BNc) (nfu : NFu) (nfe : NFe) : LatticesWithEqualReductions True := by
  intro p n _ K e R R' hK rR rR' polarization_condition hc
  obtain ⟨c, hcc⟩ := PolarisedDeformation.hu.conj_ex
  obtain ⟨hPR, hPR'⟩ := polarization_condition trivial
  obtain ⟨S, X, s, rS, iS, pS, hs, nS⟩ := nfe p n K e c R hK hcc rR hPR
  obtain ⟨S0, X0, s0, rS0, iS0, pS0, hs0, nS0⟩ := nfe p n K e c R' hK hcc rR' hPR'
  have cc := ConjugationPairingMatrix.cc_one hcc
  have cm : ∀ g ∈ Gal K, c * g * c ∈ Gal K := fun g hg => ConjugationPairingMatrix.complexConj_conj_mem_gal₃ hK hcc hg
  choose u hu using fun g : Gal K => PairingUnderConjugation.u_ex pS pS0 g.2
  obtain ⟨Y, hY, hYX⟩ := nfu bnc (kl p) n (Gal K) (ConjugationPairingMatrix.thHom c cc cm) (fun g => residue (Ol p) (u g)) s s0
    (Matrix.GeneralLinearGroup.map (residue (Ol p)) X) (Matrix.GeneralLinearGroup.map (residue (Ol p)) X0)
    (ConjugationPairingMatrix.thHom_invol c cc cm)
    (by rw [ConjugateRepresentationIso.map_val, ← Matrix.transpose_map, pS.1])
    (by rw [ConjugateRepresentationIso.map_val, ← Matrix.transpose_map, pS0.1])
    (fun g => by
      rw [hs, hs, ConjugateRepresentationIso.map_val]
      exact PairingUnderConjugation.pair_red (hu g).1)
    (fun g => by
      rw [hs0, hs0, ConjugateRepresentationIso.map_val]
      exact PairingUnderConjugation.pair_red (hu g).2)
    nS nS0
    (fun g => by rw [hs, hs0, ← ConjugateRepresentationIso.red_charpoly iS g g.2, hc g g.2, ConjugateRepresentationIso.red_charpoly iS0 g g.2])
  obtain ⟨Z, hZ⟩ := ConjugateRepresentationIso.lift_gl Y
  obtain ⟨X', hX'⟩ := PairingUnderConjugation.exists_gl_eq_transpose_mul_mul Z X0
  have hZv : Z.val.map (residue (Ol p)) = Y.val := by rw [← ConjugateRepresentationIso.map_val, hZ]
  refine ⟨S, ConjugateRepresentationIso.cj Z S0, rS, ConjugateRepresentationIso.isRep_conjRep Z rS0, iS, ConjugateRepresentationIso.iso_conjRep Z iS0, fun g hg => ?_,
    fun _ => ⟨c, X, X', hcc, pS, ⟨?_, ?_⟩, ?_⟩⟩
  · have h1 : red S0 g = Y * red S g * Y⁻¹ := by
      have := hY ⟨g, hg⟩
      rwa [hs0, hs] at this
    rw [ConjugateRepresentationIso.red_conjRep, hZ, h1]
    group
  · rw [hX', Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, pS0.1, mul_assoc]
  · rw [hX']
    exact PairingUnderConjugation.pairing_conjRep Z pS0.2
  · rw [hX', Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hZv]
    exact hYX.symm

end EqualReductionsPolarised
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem pTOf_holds : PTOf := fun 𝓛 b T hL kit seed lift ssl auxiliaryHypothesis₃ isol upl relt frat bcx tenx jd0 jd1 spant =>
  AuxiliaryFactorAssembly.pt_of 𝓛 b T hL kit seed lift ssl auxiliaryHypothesis₃ isol upl relt frat bcx tenx jd0 jd1 spant

theorem sSa_holds : SSa :=
  ⟨fun bnc sse => EqualReductionsUnpolarised.latticesWithEqualReductions_false_of bnc sse, fun bnc nfu nfe => EqualReductionsPolarised.latticesWithEqualReductions_true_of bnc nfu nfe⟩

end DeRhamReciprocity
end
end
