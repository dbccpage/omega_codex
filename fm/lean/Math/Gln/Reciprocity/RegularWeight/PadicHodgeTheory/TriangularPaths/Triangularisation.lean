import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.UnramifiedWeilDeligne
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
section

open Matrix

namespace SemistableCompatibility
namespace ClassPreservingTriangularisation
variable {K : Type} [Field K]

def ClsPres {ι : Type} (f : ι → ℕ) (M : Matrix ι ι K) : Prop := ∀ i j, M i j ≠ 0 → f i = f j

theorem ClsPres.mul {ι : Type} [Fintype ι] {f : ι → ℕ} {M M' : Matrix ι ι K} (h : ClsPres f M) (h' : ClsPres f M') :
    ClsPres f (M * M') := fun i j e => by
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  exact (h i l (left_ne_zero_of_mul hl)).trans (h' l j (right_ne_zero_of_mul hl))

def extOne {n : ℕ} (k : Fin (n + 1)) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Fin.insertNth k (Fin.insertNth k (1 : K) 0) fun i => Fin.insertNth k 0 (M i)

section
variable {n : ℕ} (k : Fin (n + 1)) (M : Matrix (Fin n) (Fin n) K)
@[simp] theorem extOne_self_self : extOne k M k k = 1 := by simp [extOne]
@[simp] theorem extOne_self_succAbove (j) : extOne k M k (k.succAbove j) = 0 := by simp [extOne]
@[simp] theorem extOne_sk (i) : extOne k M (k.succAbove i) k = 0 := by simp [extOne]
@[simp] theorem extOne_succAbove_succAbove (i j) : extOne k M (k.succAbove i) (k.succAbove j) = M i j := by simp [extOne]

theorem extOne_mul (M' : Matrix (Fin n) (Fin n) K) : extOne k M * extOne k M' = extOne k (M * M') := by
  ext i j
  rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨i, rfl⟩ <;>
  rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨j, rfl⟩ <;> (try subst i) <;> (try subst j) <;>
  simp [mul_apply, Fin.sum_univ_succAbove _ k]

theorem extOne_one : extOne k (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨i, rfl⟩ <;>
  rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨j, rfl⟩ <;> (try subst i) <;> (try subst j) <;>
  simp [one_apply, Fin.succAbove_ne, (Fin.succAbove_ne k _).symm]

theorem extOne_conj (C : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (M' : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (extOne k M * C * extOne k M') (k.succAbove i) (k.succAbove j) =
      (M * C.submatrix k.succAbove k.succAbove * M') i j := by
  simp [mul_apply, Fin.sum_univ_succAbove _ k, Finset.sum_mul]

theorem extOne_col (C : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (M' : Matrix (Fin n) (Fin n) K) (i) :
    (extOne k M * C * extOne k M') i k = (extOne k M * C) i k := by
  simp [mul_apply (M := extOne k M * C), Fin.sum_univ_succAbove _ k]
end

def colRep {n : ℕ} (k : Fin n) (w : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if j = k then w i else if i = j then 1 else 0
def colRepInv {n : ℕ} (k : Fin n) (w : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if j = k then (if i = k then (w k)⁻¹ else -(w i) * (w k)⁻¹) else if i = j then 1 else 0

theorem colRepInv_mul {n : ℕ} (k : Fin (n + 1)) (w : Fin (n + 1) → K) (hk : w k ≠ 0) :
    colRepInv k w * colRep k w = 1 := by
  ext i j
  simp only [mul_apply, colRep, colRepInv, one_apply]
  rw [Fin.sum_univ_succAbove _ k]
  rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨i, rfl⟩ <;>
  rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨j, rfl⟩ <;> (try subst i) <;> (try subst j) <;>
  simp [Fin.succAbove_ne, (Fin.succAbove_ne k _).symm, hk]

theorem eigVec [IsAlgClosed K] {n : ℕ} (f : Fin (n + 1) → ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hA : ClsPres f A) : ∃ (α : K) (k : Fin (n + 1)) (w : Fin (n + 1) → K), w k ≠ 0 ∧
      (∀ i, w i ≠ 0 → f i = f k) ∧ A *ᵥ w = α • w := by
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  have hv' : A *ᵥ v = α • v := by rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv.2
  refine ⟨α, k, fun i => if f i = f k then v i else 0, by simpa using hk, fun i h => ?_, ?_⟩
  · by_contra e; exact h (if_neg e)
  funext i
  have e := congrFun hv' i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e ⊢
  by_cases hi : f i = f k
  · rw [if_pos hi, ← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · by_cases a : A i j = 0
      · simp [a]
      · exact absurd ((hA i j a).symm.trans hi) hj
  · rw [if_neg hi, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · by_cases a : A i j = 0
      · simp [a]
      · exact absurd ((hA i j a).trans hj) hi
    · rw [mul_zero]

theorem tri_fin [IsAlgClosed K] : ∀ (n : ℕ) (f : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) K), ClsPres f A →
    ∃ Q Q' : Matrix (Fin n) (Fin n) K, Q * Q' = 1 ∧ ClsPres f Q ∧ ClsPres f Q' ∧
      ∃ s : Fin n → ℕ, ∀ i j, i ≠ j → (Q' * A * Q) i j ≠ 0 → s i < s j
  | 0, _, _, _ => ⟨1, 1, by simp, fun i => i.elim0, fun i => i.elim0, 0, fun i => i.elim0⟩
  | n + 1, f, A, hA => by
    obtain ⟨α, k, w, hwk, hwf, hAw⟩ := eigVec f A hA
    set R := colRep k w
    set R' := colRepInv k w
    have hRR : R' * R = 1 := colRepInv_mul k w hwk
    have hRR' : R * R' = 1 := mul_eq_one_comm.1 hRR
    have cR : ClsPres f R := fun i j h => by
      simp only [R, colRep] at h; split_ifs at h with a b
      · subst a; exact hwf i h
      · exact congrArg f b
      · exact absurd rfl h
    have cR' : ClsPres f R' := fun i j h => by
      simp only [R', colRepInv] at h; split_ifs at h with a b c
      · rw [a, b]
      · subst a; exact hwf i (fun e => h (by rw [e, neg_zero, zero_mul]))
      · exact congrArg f c
      · exact absurd rfl h
    set B := R' * A * R
    have hB : ClsPres f B := (cR'.mul hA).mul cR
    have hRw : R' *ᵥ w = Pi.single k 1 := by
      funext i
      have := congrFun (congrFun hRR i) k
      simp only [mul_apply, R, colRep, if_true] at this
      rw [one_apply] at this
      rw [Pi.single_apply, mulVec, dotProduct, this]
    have hBk : ∀ l, B l k = if l = k then α else 0 := fun l => by
      have : B l k = (R' *ᵥ (A *ᵥ w)) l := by
        simp only [B, mul_apply, R, colRep, if_true, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; simp only [mul_assoc]
      rw [this, hAw, mulVec_smul, hRw, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp
    obtain ⟨Q₁, Q₁', h1, c1, c1', s', hs'⟩ :=
      tri_fin n (f ∘ k.succAbove) (B.submatrix k.succAbove k.succAbove) fun i j h => hB _ _ h
    have cE : ∀ M : Matrix (Fin n) (Fin n) K, ClsPres (f ∘ k.succAbove) M → ClsPres f (extOne k M) :=
      fun M hM i j h => by
        rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨i, rfl⟩ <;>
        rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨j, rfl⟩ <;> (try subst i) <;> (try subst j)
        · rfl
        · exact absurd (extOne_self_succAbove k M j) h
        · exact absurd (extOne_sk k M i) h
        · exact hM i j (by rwa [extOne_succAbove_succAbove] at h)
    refine ⟨R * extOne k Q₁, extOne k Q₁' * R', ?_, cR.mul (cE _ c1), (cE _ c1').mul cR',
      Fin.insertNth (α := fun _ => ℕ) k 0 fun i => s' i + 1, fun i j hij h => ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (extOne k Q₁), extOne_mul, h1, extOne_one, Matrix.one_mul, hRR']
    have e : extOne k Q₁' * R' * A * (R * extOne k Q₁) = extOne k Q₁' * B * extOne k Q₁ := by
      simp only [B, Matrix.mul_assoc]
    rw [e] at h
    rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨i, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨j, rfl⟩ <;> (try subst i) <;> (try subst j)
    · exact absurd rfl hij
    · simp
    · exfalso; apply h
      rw [extOne_col, mul_apply, Finset.sum_eq_single k (fun l _ hl => by rw [hBk, if_neg hl, mul_zero])
        (by simp), extOne_sk, zero_mul]
    · rw [extOne_conj] at h
      have := hs' i j (fun e => hij (by rw [e])) h
      simpa using this

theorem triCls [IsAlgClosed K] {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (A : Matrix ι ι K)
    (hA : ClsPres f A) : ∃ Q Q' : Matrix ι ι K, Q * Q' = 1 ∧ ClsPres f Q ∧ ClsPres f Q' ∧
      ∃ s : ι → ℕ, ∀ i j, i ≠ j → (Q' * A * Q) i j ≠ 0 → s i < s j := by
  set e := Fintype.equivFin ι
  obtain ⟨Q, Q', h1, c, c', s, hs⟩ := tri_fin _ (f ∘ e.symm) (A.submatrix e.symm e.symm) fun i j h => hA _ _ h
  refine ⟨Q.submatrix e e, Q'.submatrix e e, ?_, fun i j h => by simpa using c _ _ h,
    fun i j h => by simpa using c' _ _ h, s ∘ e, fun i j hij h => hs _ _ (e.injective.ne hij) ?_⟩
  · rw [submatrix_mul_equiv, h1, submatrix_one_equiv]
  · have : A = (A.submatrix e.symm e.symm).submatrix e e := by simp
    rw [this, submatrix_mul_equiv, submatrix_mul_equiv] at h
    simpa using h
end ClassPreservingTriangularisation
end SemistableCompatibility
end
section

open Matrix Finset

namespace SemistableCompatibility
namespace JordanCentraliserConjugation
variable {K : Type} [Field K] {a : ℕ} (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh a)

theorem eq_top {x : Fin a} (h : μ.lev x + 1 = μ.ν (μ.blk x)) : x = μ.top (μ.blk x) :=
  μ.inj _ _ (μ.blk_top _).symm (by have := μ.lev_top (μ.blk x); omega)

theorem J_mul (X : Matrix (Fin a) (Fin a) K) {x w} (h : μ.blk x = μ.blk w) (h' : μ.lev x + 1 = μ.lev w) (y) :
    (μ.J K 1 * X) x y = X w y := by
  rw [mul_apply, sum_eq_single w]
  · simp [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J, h, h']
  · intro b _ hb
    rw [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J, if_neg, zero_mul]
    exact fun e => hb (μ.inj _ _ (e.1.symm.trans h) (by omega))
  · simp

theorem jordan_mul_apply_eq_zero_of_last_level (X : Matrix (Fin a) (Fin a) K) {x} (h : μ.lev x + 1 = μ.ν (μ.blk x)) (y) :
    (μ.J K 1 * X) x y = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun b _ => ?_
  rw [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J, if_neg, zero_mul]
  intro e; have := μ.lt b; rw [← e.1] at this; omega

section cen
variable {μ}
variable {Y : Matrix (Fin a) (Fin a) K} (hY : μ.J K 1 * Y = Y * μ.J K 1)
include hY

theorem lev_le : ∀ x y, Y x y ≠ 0 → μ.lev x ≤ μ.lev y := by
  have key : ∀ k x y, μ.lev y = k → μ.lev y < μ.lev x → Y x y = 0 := by
    intro k
    induction k with
    | zero =>
      intro x y hy hxy
      obtain ⟨w, h1, h2⟩ := μ.down x (Nat.sub_le (μ.lev x) 1)
      rw [← J_mul μ Y h1 (by omega), hY, μ.mul_J0 _ (by omega)]
    | succ k ih =>
      intro x y hy hxy
      obtain ⟨w, h1, h2⟩ := μ.down x (Nat.sub_le (μ.lev x) 1)
      obtain ⟨v, h3, h4⟩ := μ.down y (Nat.sub_le (μ.lev y) 1)
      rw [← J_mul μ Y h1 (by omega), hY, μ.mul_J _ h3 (by omega)]
      exact ih w v (by omega) (by omega)
  intro x y h
  by_contra e
  exact h (key _ x y rfl (by omega))

theorem co_le : ∀ x y, Y x y ≠ 0 → μ.ν (μ.blk y) - μ.lev y ≤ μ.ν (μ.blk x) - μ.lev x := by
  have key : ∀ k x y, μ.ν (μ.blk x) - μ.lev x = k + 1 → k + 1 < μ.ν (μ.blk y) - μ.lev y → Y x y = 0 := by
    intro k
    induction k with
    | zero =>
      intro x y hx hy
      obtain ⟨v, h1, h2⟩ := μ.ex (μ.blk y) (μ.lev y + 1) (by omega)
      rw [← μ.mul_J Y h1.symm h2.symm, ← hY, jordan_mul_apply_eq_zero_of_last_level μ _ (by have := μ.lt x; omega)]
    | succ k ih =>
      intro x y hx hy
      obtain ⟨v, h1, h2⟩ := μ.ex (μ.blk y) (μ.lev y + 1) (by omega)
      obtain ⟨w, h3, h4⟩ := μ.ex (μ.blk x) (μ.lev x + 1) (by omega)
      rw [← μ.mul_J Y h1.symm h2.symm, ← hY, J_mul μ Y h3.symm h4.symm]
      exact ih w v (by rw [h3, h4]; omega) (by rw [h1, h2]; omega)
  intro x y h
  by_contra e
  have := μ.lt x
  exact h (key (μ.ν (μ.blk x) - μ.lev x - 1) x y (by omega) (by omega))

theorem top_eq : ∀ x y, μ.ν (μ.blk x) = μ.ν (μ.blk y) → μ.lev x = μ.lev y →
    Y x y = Y (μ.top (μ.blk x)) (μ.top (μ.blk y)) := by
  have key : ∀ k x y, μ.ν (μ.blk x) - μ.lev x = k + 1 → μ.ν (μ.blk x) = μ.ν (μ.blk y) → μ.lev x = μ.lev y →
      Y x y = Y (μ.top (μ.blk x)) (μ.top (μ.blk y)) := by
    intro k
    induction k with
    | zero =>
      intro x y hx he hl
      have := μ.lt x
      rw [← eq_top μ (x := x) (by omega), ← eq_top μ (x := y) (by omega)]
    | succ k ih =>
      intro x y hx he hl
      obtain ⟨v, h1, h2⟩ := μ.ex (μ.blk y) (μ.lev y + 1) (by omega)
      obtain ⟨w, h3, h4⟩ := μ.ex (μ.blk x) (μ.lev x + 1) (by omega)
      rw [← μ.mul_J Y h1.symm h2.symm, ← hY, J_mul μ Y h3.symm h4.symm, ih w v (by rw [h3, h4]; omega) (by rw [h1, h3]; exact he)
        (by omega), h1, h3]
  intro x y he hl
  have := μ.lt x
  exact key (μ.ν (μ.blk x) - μ.lev x - 1) x y (by omega) he hl
end cen

open SemistableCompatibility.ClassPreservingTriangularisation (ClsPres)

def liftQ (Q : Matrix μ.κ μ.κ K) : Matrix (Fin a) (Fin a) K :=
  fun x y => if μ.lev x = μ.lev y then Q (μ.blk x) (μ.blk y) else 0

noncomputable def topEntryMatrix (X : Matrix (Fin a) (Fin a) K) : Matrix μ.κ μ.κ K :=
  fun c d => if μ.ν c = μ.ν d then X (μ.top c) (μ.top d) else 0

theorem topEntryMatrix_preserves_classes (X : Matrix (Fin a) (Fin a) K) : ClsPres μ.ν (topEntryMatrix μ X) := fun c d h => by
  by_contra e; exact h (if_neg e)

theorem ite_mul_ne {P R : Prop} [Decidable P] [Decidable R] {u v : K}
    (h : (if P then u else 0) * (if R then v else 0) ≠ 0) : P ∧ R :=
  ⟨(ite_ne_right_iff.1 (left_ne_zero_of_mul h)).1, (ite_ne_right_iff.1 (right_ne_zero_of_mul h)).1⟩

variable {μ}

theorem liftQ_mul {Q Q' : Matrix μ.κ μ.κ K} (hQ : ClsPres μ.ν Q) :
    liftQ μ Q * liftQ μ Q' = liftQ μ (Q * Q') := by
  ext x y
  simp only [mul_apply, liftQ]
  by_cases hl : μ.lev x = μ.lev y
  · rw [if_pos hl]
    refine sum_bij_ne_zero (fun z _ _ => μ.blk z) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
    · intro z1 _ h1 z2 _ h2 e
      exact μ.inj _ _ e (by have := (ite_mul_ne h1).1; have := (ite_mul_ne h2).1; omega)
    · intro c _ hc
      have hν := hQ _ _ (left_ne_zero_of_mul hc)
      obtain ⟨z, hz1, hz2⟩ := μ.ex c (μ.lev x) (by have := μ.lt x; omega)
      refine ⟨z, mem_univ _, ?_, hz1⟩
      rw [if_pos hz2.symm, if_pos (hz2.trans hl), hz1]; exact hc
    · intro z _ h
      rw [if_pos (ite_mul_ne h).1, if_pos (ite_mul_ne h).2]
  · rw [if_neg hl]
    refine sum_eq_zero fun z _ => ?_
    by_contra h
    have := ite_mul_ne h
    exact hl (this.1.trans this.2)

theorem liftQ_one : liftQ μ (1 : Matrix μ.κ μ.κ K) = 1 := by
  ext x y
  simp only [liftQ, one_apply]
  by_cases e : x = y
  · simp [e]
  · rw [if_neg e]
    split_ifs with h1 h2
    · exact absurd (μ.inj _ _ h2 h1) e
    · rfl
    · rfl

theorem liftQ_lev {Q : Matrix μ.κ μ.κ K} {x y} (h : liftQ μ Q x y ≠ 0) : μ.lev x = μ.lev y :=
  (ite_ne_right_iff.1 h).1

theorem liftQ_comm {Q : Matrix μ.κ μ.κ K} (hQ : ClsPres μ.ν Q) :
    μ.J K 1 * liftQ μ Q = liftQ μ Q * μ.J K 1 := by
  ext x y
  have hx := μ.lt x
  have hy := μ.lt y
  rcases Nat.lt_or_ge (μ.lev x + 1) (μ.ν (μ.blk x)) with h1 | h1 <;>
  rcases Nat.eq_zero_or_pos (μ.lev y) with h2 | h2
  · obtain ⟨w, hw1, hw2⟩ := μ.ex (μ.blk x) (μ.lev x + 1) h1
    rw [J_mul μ _ hw1.symm hw2.symm, μ.mul_J0 _ (by omega), liftQ, if_neg (by omega)]
  · obtain ⟨w, hw1, hw2⟩ := μ.ex (μ.blk x) (μ.lev x + 1) h1
    obtain ⟨v, hv1, hv2⟩ := μ.down y (Nat.sub_le (μ.lev y) 1)
    rw [J_mul μ _ hw1.symm hw2.symm, μ.mul_J _ hv1 (by omega), liftQ, liftQ, hw1, hv1]
    by_cases e : μ.lev x + 1 = μ.lev y
    · rw [if_pos (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  · rw [jordan_mul_apply_eq_zero_of_last_level μ _ (by omega), μ.mul_J0 _ (by omega)]
  · obtain ⟨v, hv1, hv2⟩ := μ.down y (Nat.sub_le (μ.lev y) 1)
    rw [jordan_mul_apply_eq_zero_of_last_level μ _ (by omega), μ.mul_J _ hv1 (by omega), liftQ, hv1]
    split_ifs with e
    · by_contra h; have := hQ _ _ (Ne.symm h); omega
    · rfl

theorem nz_top {Q : Matrix μ.κ μ.κ K} (hQ : ClsPres μ.ν Q) {c z} (h : liftQ μ Q (μ.top c) z ≠ 0) :
    z = μ.top (μ.blk z) ∧ μ.ν c = μ.ν (μ.blk z) := by
  have h1 := (ite_ne_right_iff.1 h).1
  have h2 := hQ _ _ (ite_ne_right_iff.1 h).2
  rw [μ.blk_top] at h2
  have := μ.lev_top c
  exact ⟨eq_top μ (by omega), h2⟩

theorem rowTop {Q : Matrix μ.κ μ.κ K} (hQ : ClsPres μ.ν Q) (c) (h : Fin a → K) :
    ∑ z, liftQ μ Q (μ.top c) z * h z = ∑ d, Q c d * h (μ.top d) := by
  refine sum_bij_ne_zero (fun z _ _ => μ.blk z) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro z1 _ h1 z2 _ h2 e
    rw [(nz_top hQ (left_ne_zero_of_mul h1)).1, (nz_top hQ (left_ne_zero_of_mul h2)).1, e]
  · intro d _ hd
    have hν := hQ _ _ (left_ne_zero_of_mul hd)
    refine ⟨μ.top d, mem_univ _, ?_, μ.blk_top d⟩
    have := μ.lev_top c
    have := μ.lev_top d
    rw [liftQ, if_pos (by omega), μ.blk_top, μ.blk_top]; exact hd
  · intro z _ hz
    obtain ⟨e1, -⟩ := nz_top hQ (left_ne_zero_of_mul hz)
    have h1 := (ite_ne_right_iff.1 (left_ne_zero_of_mul hz)).1
    have e2 : liftQ μ Q (μ.top c) z = Q c (μ.blk z) := by unfold liftQ; rw [if_pos h1, μ.blk_top]
    rw [e2, ← e1]

theorem colTop {Q : Matrix μ.κ μ.κ K} (hQ : ClsPres μ.ν Q) (c) (h : Fin a → K) :
    ∑ z, h z * liftQ μ Q z (μ.top c) = ∑ d, h (μ.top d) * Q d c := by
  have hT : ClsPres μ.ν Qᵀ := fun i j e => (hQ j i e).symm
  have := rowTop hT c h
  simp only [liftQ, transpose_apply] at this ⊢
  simp only [eq_comm (a := μ.lev _) (b := μ.lev (μ.top c))]
  rw [show (∑ z, h z * if μ.lev (μ.top c) = μ.lev z then Q (μ.blk z) (μ.blk (μ.top c)) else 0) =
      ∑ z, (if μ.lev (μ.top c) = μ.lev z then Q (μ.blk z) (μ.blk (μ.top c)) else 0) * h z from
      sum_congr rfl fun _ _ => mul_comm _ _, this]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem conjTop {Q Q' : Matrix μ.κ μ.κ K} (hQ : ClsPres μ.ν Q) (hQ' : ClsPres μ.ν Q')
    (X : Matrix (Fin a) (Fin a) K) (c d) (hcd : μ.ν c = μ.ν d) :
    (liftQ μ Q' * X * liftQ μ Q) (μ.top c) (μ.top d) = (Q' * topEntryMatrix μ X * Q) c d := by
  rw [Matrix.mul_assoc, mul_apply, rowTop hQ']
  simp only [mul_apply, colTop hQ, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun e _ => ?_
  by_cases h1 : Q' c e = 0
  · simp [h1]
  by_cases h2 : Q f d = 0
  · simp [h2]
  rw [topEntryMatrix, if_pos ((hQ' _ _ h1).symm.trans (hcd.trans (hQ _ _ h2).symm)), mul_assoc]
end JordanCentraliserConjugation
end SemistableCompatibility
end
section

open Matrix Finset
open SemistableCompatibility.ClassPreservingTriangularisation (ClsPres)

namespace SemistableCompatibility
namespace TriangularConjugationDeterminant
variable {K : Type} [Field K] {a : ℕ}

theorem det_tri (M : Matrix (Fin a) (Fin a) K) (w : Fin a → ℤ) (h : ∀ i j, i ≠ j → M i j ≠ 0 → w i < w j) :
    M.det = ∏ i, M i i := by
  let b : Fin a → Lex (ℤ × Fin a) := fun i => toLex (w i, i)
  have hb : Function.Injective b := fun i j e => by simpa [b] using congrArg (fun z => (ofLex z).2) e
  have hT : M.BlockTriangular b := by
    intro i j hji
    by_contra hne
    have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ hji
    have := h i j hij hne
    have hl : b i < b j := Prod.Lex.lt_iff.2 (Or.inl this)
    exact absurd hji (not_lt.2 hl.le)
  rw [hT.det, prod_image fun i _ j _ e => hb e]
  refine prod_congr rfl fun i _ => ?_
  have hc : Fintype.card {j // b j = b i} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun ⟨j, hj⟩ => Subtype.ext (hb hj)⟩
  rw [det_eq_elem_of_card_eq_one hc ⟨i, rfl⟩]
  rfl

variable [IsAlgClosed K] (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh a)

theorem conj_tri {X Xi : Matrix (Fin a) (Fin a) K} (hX : X * Xi = 1) (hc : μ.J K 1 * X = X * μ.J K 1) :
    ∃ Z Z' : Matrix (Fin a) (Fin a) K, Z * Z' = 1 ∧ (∀ x y, Z x y ≠ 0 → μ.lev x = μ.lev y) ∧
      μ.J K 1 * Z = Z * μ.J K 1 ∧ ∃ (w₀ : Fin a → ℤ) (L : ℤ) (β : μ.κ → K), 0 < L ∧
      (∀ x y, μ.J K 1 x y ≠ 0 → w₀ y = w₀ x + L) ∧ (∀ i, β i ≠ 0) ∧
      (∀ x, (Z' * X * Z) x x = β (μ.blk x)) ∧ ∀ x y, x ≠ y → (Z' * X * Z) x y ≠ 0 → w₀ x < w₀ y := by
  obtain ⟨Q, Q', hQ, cQ, cQ', s, hs⟩ := ClassPreservingTriangularisation.triCls μ.ν (JordanCentraliserConjugation.topEntryMatrix μ X) (JordanCentraliserConjugation.topEntryMatrix_preserves_classes μ X)
  have hZ : JordanCentraliserConjugation.liftQ μ Q * JordanCentraliserConjugation.liftQ μ Q' = 1 := by
    rw [JordanCentraliserConjugation.liftQ_mul cQ, hQ, JordanCentraliserConjugation.liftQ_one]
  have cZ := JordanCentraliserConjugation.liftQ_comm (μ := μ) cQ
  have cZ' := JordanCentraliserConjugation.liftQ_comm (μ := μ) cQ'
  have lZ : ∀ x y, JordanCentraliserConjugation.liftQ μ Q x y ≠ 0 → μ.lev x = μ.lev y := fun x y h => JordanCentraliserConjugation.liftQ_lev h
  have cT : ∀ c d, μ.ν c = μ.ν d → (JordanCentraliserConjugation.liftQ μ Q' * X * JordanCentraliserConjugation.liftQ μ Q) (μ.top c) (μ.top d) =
      (Q' * JordanCentraliserConjugation.topEntryMatrix μ X * Q) c d := fun c d h => JordanCentraliserConjugation.conjTop cQ cQ' X c d h
  generalize JordanCentraliserConjugation.liftQ μ Q = Z at *
  generalize JordanCentraliserConjugation.liftQ μ Q' = Z' at *
  have hZ' : Z' * Z = 1 := mul_eq_one_comm.1 hZ
  have hX'0 : μ.J K 1 * (Z' * X * Z) = (Z' * X * Z) * μ.J K 1 := by
    calc μ.J K 1 * (Z' * X * Z) = (μ.J K 1 * Z') * X * Z := by simp only [Matrix.mul_assoc]
    _ = Z' * (μ.J K 1 * X) * Z := by rw [cZ']; simp only [Matrix.mul_assoc]
    _ = Z' * X * (μ.J K 1 * Z) := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = Z' * X * Z * μ.J K 1 := by rw [cZ]; simp only [Matrix.mul_assoc]
  have hXi : (Z' * X * Z) * (Z' * Xi * Z) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Z Z', hZ, Matrix.one_mul, ← Matrix.mul_assoc X, hX, Matrix.one_mul, hZ']
  generalize hXd : Z' * X * Z = X' at *
  have hX' := hX'0
  set β : μ.κ → K := fun c => (Q' * JordanCentraliserConjugation.topEntryMatrix μ X * Q) c c
  have hdiag : ∀ x, X' x x = β (μ.blk x) := fun x => by
    rw [JordanCentraliserConjugation.top_eq hX' x x rfl rfl, cT _ _ rfl]
  set S : ℕ := ∑ c, s c
  have hS : ∀ c, s c ≤ S := fun c => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)
  set w₀ : Fin a → ℤ := fun x => ((S : ℤ) + 1) * (2 * (μ.lev x : ℤ) - μ.ν (μ.blk x)) + s (μ.blk x)
  have htri : ∀ x y, x ≠ y → X' x y ≠ 0 → w₀ x < w₀ y := by
    intro x y hxy h
    have h1 := JordanCentraliserConjugation.lev_le hX' x y h
    have h2 := JordanCentraliserConjugation.co_le hX' x y h
    have l1 := μ.lt x
    have l2 := μ.lt y
    have s1 := hS (μ.blk x)
    have s2 := hS (μ.blk y)
    by_cases e : μ.lev x = μ.lev y ∧ μ.ν (μ.blk x) = μ.ν (μ.blk y)
    · have hb : μ.blk x ≠ μ.blk y := fun b => hxy (μ.inj _ _ b e.1)
      rw [JordanCentraliserConjugation.top_eq hX' x y e.2 e.1, cT _ _ e.2] at h
      have := hs _ _ hb h
      simp only [w₀, e.1, e.2]
      omega
    · have hd : 2 * (μ.lev x : ℤ) - μ.ν (μ.blk x) + 1 ≤ 2 * (μ.lev y : ℤ) - μ.ν (μ.blk y) := by omega
      simp only [w₀]
      nlinarith
  have hβ : ∀ c, β c ≠ 0 := by
    have hd : X'.det ≠ 0 := fun e => by
      have := congrArg det hXi
      rw [det_mul, e, zero_mul, det_one] at this
      exact zero_ne_one this
    rw [det_tri X' w₀ htri] at hd
    intro c
    rw [← μ.blk_top c, ← hdiag]
    exact prod_ne_zero_iff.1 hd _ (mem_univ _)
  refine ⟨Z, Z', hZ, lZ, cZ, w₀, 2 * ((S : ℤ) + 1), β, by positivity,
    fun x y h => ?_, hβ, by rw [hXd]; exact hdiag, by rw [hXd]; exact htri⟩
  have e : μ.blk x = μ.blk y ∧ μ.lev x + 1 = μ.lev y := by
    by_contra e; exact h (if_neg e)
  simp only [w₀, e.1, ← e.2]
  push_cast
  ring
end TriangularConjugationDeterminant
end SemistableCompatibility
end
section

open Matrix Finset

namespace SemistableCompatibility
namespace TriangularScaling
variable {K : Type} [NormedField K] [IsAlgClosed K] {a : ℕ} (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh a)

theorem core {X Xi : Matrix (Fin a) (Fin a) K} (hX : X * Xi = 1) (hc : μ.J K 1 * X = X * μ.J K 1)
    (t : K) (t0 : t ≠ 0) (t1 : ‖t‖ < 1) :
    ∃ (W W' : Matrix (Fin a) (Fin a) K) (c : K) (β : μ.κ → K), W * W' = 1 ∧
      (∀ x y, W x y ≠ 0 → μ.lev x = μ.lev y) ∧ c ≠ 0 ∧ μ.J K 1 * W = c • (W * μ.J K 1) ∧
      (∀ i, β i ≠ 0) ∧
      ∀ x y, ‖(W' * X * W) x y - (if x = y then β (μ.blk x) else 0)‖ ≤ ‖t‖ * ‖β (μ.blk x)‖ := by
  obtain ⟨Z, Z', hZ, lZ, cZ, w₀, L, β, hL, hw, hβ, hd, htri⟩ := TriangularConjugationDeterminant.conj_tri μ hX hc
  generalize hXd : Z' * X * Z = X' at hd htri
  have tp : 0 < ‖t‖ := norm_pos_iff.2 t0
  have bp : ∀ x, 0 < ‖β (μ.blk x)‖ := fun x => norm_pos_iff.2 (hβ _)
  set B : ℝ := ∑ x, ∑ y, ‖X' x y‖ / ‖β (μ.blk x)‖
  have hB : ∀ x y, ‖X' x y‖ ≤ B * ‖β (μ.blk x)‖ := fun x y => by
    rw [← div_le_iff₀ (bp x)]
    refine le_trans ?_ (single_le_sum (f := fun x => ∑ y, ‖X' x y‖ / ‖β (μ.blk x)‖)
      (fun x _ => sum_nonneg fun y _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) (mem_univ x))
    exact single_le_sum (f := fun y => ‖X' x y‖ / ‖β (μ.blk x)‖)
      (fun y _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) (mem_univ y)
  have B0 : 0 ≤ B := sum_nonneg fun x _ => sum_nonneg fun y _ => div_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (B + 1) by positivity) t1
  have hnB : ‖t‖ ^ n * B ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hn
    nlinarith [pow_nonneg tp.le n]
  set D : ℕ := n + 1
  set d : Fin a → K := fun x => t ^ ((D : ℤ) * w₀ x)
  set d' : Fin a → K := fun x => t ^ (-((D : ℤ) * w₀ x))
  have dd : ∀ x, d x * d' x = 1 := fun x => by
    simp only [d, d', _root_.zpow_neg]; exact mul_inv_cancel₀ (zpow_ne_zero _ t0)
  refine ⟨Z * diagonal d, diagonal d' * Z', t ^ ((D : ℤ) * L), β, ?_, fun x y h => ?_, zpow_ne_zero _ t0,
    ?_, hβ, fun x y => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal,
      show (fun i => d i * d' i) = fun _ => (1 : K) from funext dd, diagonal_one, Matrix.one_mul, hZ]
  · rw [mul_diagonal] at h
    exact lZ x y (left_ne_zero_of_mul h)
  · have hJ : μ.J K 1 * diagonal d = t ^ ((D : ℤ) * L) • (diagonal d * μ.J K 1) := by
      ext x y
      rw [mul_diagonal, Matrix.smul_apply, diagonal_mul, smul_eq_mul]
      by_cases h : μ.J K 1 x y = 0
      · simp [h]
      · simp only [d]
        rw [hw x y h, mul_add, zpow_add₀ t0]
        ring
    rw [← Matrix.mul_assoc, cZ, Matrix.mul_assoc, hJ, Matrix.mul_smul, Matrix.mul_assoc]
  · have e : (diagonal d' * Z' * X * (Z * diagonal d)) x y = d' x * X' x y * d y := by
      rw [← hXd, ← Matrix.mul_assoc, mul_diagonal, Matrix.mul_assoc (diagonal d'), Matrix.mul_assoc (diagonal d'),
        diagonal_mul]
    rw [e]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, hd, mul_comm (d' x), mul_assoc, mul_comm (d' x), dd, mul_one, sub_self, norm_zero]
      exact mul_nonneg tp.le (norm_nonneg _)
    rw [if_neg hxy, sub_zero]
    by_cases h0 : X' x y = 0
    · rw [h0, mul_zero, zero_mul, norm_zero]; exact mul_nonneg tp.le (norm_nonneg _)
    have hlt := htri x y hxy h0
    have e2 : d' x * X' x y * d y = t ^ ((D : ℤ) * (w₀ y - w₀ x)) * X' x y := by
      simp only [d, d']
      rw [mul_sub, sub_eq_add_neg, zpow_add₀ t0]
      ring
    rw [e2, norm_mul, norm_zpow]
    have k1 : ‖t‖ ^ ((D : ℤ) * (w₀ y - w₀ x)) ≤ ‖t‖ ^ (D : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ tp t1.le (by nlinarith)
    rw [zpow_natCast] at k1
    have k2 : ‖t‖ ^ D = ‖t‖ * ‖t‖ ^ n := by simp only [D]; ring
    calc ‖t‖ ^ ((D : ℤ) * (w₀ y - w₀ x)) * ‖X' x y‖ ≤ ‖t‖ ^ D * (B * ‖β (μ.blk x)‖) :=
          mul_le_mul k1 (hB x y) (norm_nonneg _) (pow_nonneg tp.le _)
      _ = ‖t‖ * (‖t‖ ^ n * B) * ‖β (μ.blk x)‖ := by rw [k2]; ring
      _ ≤ ‖t‖ * 1 * ‖β (μ.blk x)‖ := by gcongr
      _ = ‖t‖ * ‖β (μ.blk x)‖ := by ring
end TriangularScaling
end SemistableCompatibility
end
section

open Matrix Finset
open PadicHodge

namespace SemistableCompatibility
namespace BlockCommutantTriangularisation
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_lt : ‖(p : Qp p)‖ < 1 := by
  rw [show ((p : ℕ) : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) by simp, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem p_ne_zero : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem diag_comm {a : ℕ} (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh a) (q : Qp p) :
    μ.J (Qp p) 1 * diagonal (fun x => q ^ μ.lev x) = q • (diagonal (fun x => q ^ μ.lev x) * μ.J (Qp p) 1) := by
  ext x y
  rw [mul_diagonal, Matrix.smul_apply, diagonal_mul, smul_eq_mul]
  by_cases h : μ.blk x = μ.blk y ∧ μ.lev x + 1 = μ.lev y
  · rw [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J, if_pos h, ← h.2, pow_succ]; ring
  · rw [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J, if_neg h]; ring

theorem lev_comm {a : ℕ} (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh a) (f : ℕ → Qp p) (W : Matrix (Fin a) (Fin a) (Qp p))
    (hW : ∀ x y, W x y ≠ 0 → μ.lev x = μ.lev y) :
    W * diagonal (fun x => f (μ.lev x)) = diagonal (fun x => f (μ.lev x)) * W := by
  ext x y
  rw [mul_diagonal, diagonal_mul]
  by_cases h : W x y = 0
  · simp [h]
  · rw [hW x y h, mul_comm]

theorem blk_comm {a : ℕ} (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh a) (f : μ.κ → Qp p) :
    μ.J (Qp p) 1 * diagonal (fun x => f (μ.blk x)) = diagonal (fun x => f (μ.blk x)) * μ.J (Qp p) 1 := by
  ext x y
  rw [mul_diagonal, diagonal_mul]
  by_cases h : μ.blk x = μ.blk y ∧ μ.lev x + 1 = μ.lev y
  · rw [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J, if_pos h, h.1, mul_comm]
  · rw [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J, if_neg h, zero_mul, mul_zero]
theorem main_step {m : ℕ} (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (F : ℕ) (Φ : GL (Fin m) (Qp p)) (N : Matrix (Fin m) (Fin m) (Qp p))
    (hN : ∀ i, (N ^ i).rank = μ.r i) (hΦ : N * Φ.val = (p : Qp p) ^ F • (Φ.val * N)) :
    ∃ (Y : GL (Fin m) (Qp p)) (β : μ.κ → Qp p) (c : (Qp p)ˣ) (η : Matrix (Fin m) (Fin m) (Qp p)),
      (∀ i, β i ≠ 0) ∧ (∀ i j, ‖η i j‖ ≤ ‖(p : Qp p)‖) ∧ η * μ.J (Qp p) 1 = μ.J (Qp p) 1 * η ∧
      Φ.val * Y.val = Y.val * (diagonal (fun i => β (μ.blk i) * ((p : Qp p) ^ F) ^ μ.lev i) * (1 + η)) ∧
      N * Y.val = Y.val * ((c : Qp p) • μ.J (Qp p) 1) := by
  set q := (p : Qp p) ^ F
  have q0 : q ≠ 0 := pow_ne_zero _ p_ne_zero
  obtain ⟨g, hg, hNg⟩ := TameTaylorWilesSystems.TameRingJordanTypes.conj_jordan_of_rank_pow_eq μ N hN
  have hd := (isUnit_iff_isUnit_det g).1 hg
  have hgg : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have hgg' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  generalize g⁻¹ = gi at hgg hgg'
  set J₀ := μ.J (Qp p) 1
  have hgN : gi * N = J₀ * gi := by
    calc gi * N = gi * (N * g) * gi := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hgg, Matrix.mul_one]
    _ = J₀ * gi := by rw [hNg, ← Matrix.mul_assoc, hgg', Matrix.one_mul]
  set h := diagonal (fun x => q ^ μ.lev x)
  set hi := diagonal (fun x => q⁻¹ ^ μ.lev x)
  have hhi : hi * h = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; rw [← mul_pow, inv_mul_cancel₀ q0, one_pow]
  have hih : h * hi = 1 := mul_eq_one_comm.1 hhi
  set Φ₁ := gi * Φ.val * g
  set X := hi * Φ₁
  have hX : X * (gi * (Φ⁻¹).val * g * h) = 1 := by
    simp only [X, Φ₁, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g gi, hgg, Matrix.one_mul, ← Matrix.mul_assoc Φ.val, Units.mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc gi g, hgg', Matrix.one_mul, hhi]
  have hJΦ : J₀ * Φ₁ = q • (Φ₁ * J₀) := by
    calc J₀ * Φ₁ = (J₀ * gi) * Φ.val * g := by simp only [Φ₁, Matrix.mul_assoc]
    _ = gi * (N * Φ.val) * g := by rw [← hgN]; simp only [Matrix.mul_assoc]
    _ = q • (gi * Φ.val * (N * g)) := by
        rw [hΦ, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    _ = q • (Φ₁ * J₀) := by rw [hNg]; simp only [Φ₁, Matrix.mul_assoc]
  have hc : J₀ * X = X * J₀ := by
    calc J₀ * X = (J₀ * hi) * Φ₁ := by rw [Matrix.mul_assoc]
    _ = q⁻¹ • (hi * (J₀ * Φ₁)) := by rw [diag_comm μ q⁻¹, Matrix.smul_mul, Matrix.mul_assoc]
    _ = X * J₀ := by rw [hJΦ, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ q0, one_smul, ← Matrix.mul_assoc]
  obtain ⟨W, W', c, β, hWW, lW, c0, hJW, hβ, hn⟩ := TriangularScaling.core μ hX hc (p : Qp p) p_ne_zero norm_p_lt
  have hW'W : W' * W = 1 := mul_eq_one_comm.1 hWW
  set M := W' * X * W
  have hW'J : W' * J₀ = c • (J₀ * W') := by
    calc W' * J₀ = W' * (J₀ * W) * W' := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hWW, Matrix.mul_one]
    _ = c • (J₀ * W') := by
        rw [hJW, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hW'W, Matrix.one_mul]
  have hWJ : W * J₀ = c⁻¹ • (J₀ * W) := by rw [hJW, smul_smul, inv_mul_cancel₀ c0, one_smul]
  have hM : M * J₀ = J₀ * M := by
    calc M * J₀ = c⁻¹ • (W' * (J₀ * X) * W) := by
          simp only [M]; rw [Matrix.mul_assoc, hWJ, Matrix.mul_smul, hc]; simp only [Matrix.mul_assoc]
    _ = J₀ * M := by
          rw [← Matrix.mul_assoc W', hW'J, Matrix.smul_mul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ c0,
            one_smul]; simp only [M, Matrix.mul_assoc]
  set Db := diagonal (fun x => (β (μ.blk x))⁻¹)
  have hDb : J₀ * Db = Db * J₀ := blk_comm μ (fun i => (β i)⁻¹)
  refine ⟨⟨g * W, W' * gi, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, hWW, Matrix.one_mul, hgg],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc gi, hgg', Matrix.one_mul, hW'W]⟩, β, Units.mk0 c c0,
    Db * M - 1, hβ, fun x y => ?_, ?_, ?_, ?_⟩
  · have e : (Db * M - 1) x y = (β (μ.blk x))⁻¹ * (M x y - if x = y then β (μ.blk x) else 0) := by
      rw [Matrix.sub_apply, diagonal_mul, one_apply, mul_sub]
      congr 1
      split_ifs
      · rw [inv_mul_cancel₀ (hβ _)]
      · rw [mul_zero]
    have bp : 0 < ‖β (μ.blk x)‖ := norm_pos_iff.2 (hβ _)
    rw [e, norm_mul, norm_inv]
    calc ‖β (μ.blk x)‖⁻¹ * ‖M x y - if x = y then β (μ.blk x) else 0‖
        ≤ ‖β (μ.blk x)‖⁻¹ * (‖(p : Qp p)‖ * ‖β (μ.blk x)‖) := by gcongr; exact hn x y
      _ = ‖(p : Qp p)‖ := by field_simp
  · rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hM, ← Matrix.mul_assoc,
      ← hDb, Matrix.mul_assoc]
  · have e1 : diagonal (fun i => β (μ.blk i) * q ^ μ.lev i) * (1 + (Db * M - 1)) = h * M := by
      rw [add_sub_cancel, ← Matrix.mul_assoc, diagonal_mul_diagonal]
      congr 2; funext x; field_simp [hβ (μ.blk x)]
    have hWh : W * h = h * W := lev_comm μ (fun l => q ^ l) W lW
    show Φ.val * (g * W) = g * W * (diagonal (fun i => β (μ.blk i) * q ^ μ.lev i) * (1 + (Db * M - 1)))
    rw [e1]
    simp only [M, X, Φ₁, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W h, hWh, Matrix.mul_assoc h W, ← Matrix.mul_assoc W W', hWW, Matrix.one_mul,
      ← Matrix.mul_assoc h hi, hih, Matrix.one_mul, ← Matrix.mul_assoc g gi, hgg, Matrix.one_mul]
  · show N * (g * W) = g * W * (c • J₀)
    rw [← Matrix.mul_assoc, hNg, Matrix.mul_assoc, hJW, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
end BlockCommutantTriangularisation

variable {p : ℕ} [Fact p.Prime]

theorem nForm : T.PhiNPairNormalForm p := by
  intro m F J hJ
  obtain ⟨e, he⟩ := hJ
  have hq : (J.map (Int.castRingHom ℚ)) ^ e = 0 := by
    rw [← Matrix.map_pow, he, Matrix.map_zero _ (map_zero _)]
  obtain ⟨μ, hμ⟩ := TameTaylorWilesSystems.TameRingJordanTypes.jordan _ hq
  have hr : ∀ i, rkJ J i = μ.r i := fun i => hμ.rank i
  refine ⟨μ.J ℤ 1, fun x => (Fintype.equivFin μ.κ (μ.blk x)).val, μ.lev, fun i => by rw [NilpotentIntegralJordanForm.rank_pow_jordanShape, hr],
    fun i j h => ?_, fun Φ N hN hΦ => ?_⟩
  · have e : μ.blk i = μ.blk j ∧ μ.lev i + 1 = μ.lev j := by
      by_contra e; exact h (if_neg e)
    exact ⟨by simp only [e.1], e.2.symm⟩
  · rw [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J_map]
    obtain ⟨Y, β, c, η, hβ, h1, h2, h3, h4⟩ := BlockCommutantTriangularisation.main_step μ F Φ N (fun i => (hN i).trans (hr i)) hΦ
    refine ⟨Y, fun k => if hk : k < Fintype.card μ.κ then Units.mk0 (β ((Fintype.equivFin μ.κ).symm ⟨k, hk⟩))
      (hβ _) else 1, c, η, h1, h2, ?_, h4⟩
    convert h3 using 5 with i
    simp
end SemistableCompatibility
end
