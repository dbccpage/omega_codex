import Gln.Reciprocity.FontaineMazur.Boxes.CoefficientField

noncomputable section

open Function
open scoped Pointwise

namespace FontaineMazurTheory.Boxes.Base

variable (B : Base) {M M' : Type} [AddCommGroup M] [Module B.Adic M] [AddCommGroup M'] [Module B.Adic M']
  {k m n : ℕ}

local notation "⟪" f "⟫" => Submodule.Quotient.mk f

@[elab_as_elim] theorem Level.ind {B : Base} {M : Type} [AddCommGroup M] [Module B.Adic M]
    {motive : B.Level M n → Prop} (mk : ∀ f : M, motive ⟪f⟫) (x : B.Level M n) : motive x :=
  Submodule.Quotient.induction_on _ x mk

def atLevel (n : ℕ) (l : M →ₗ[B.Adic] M') : B.Level M n →+ B.Level M' n := (QuotSMulTop.map _ l).toAddMonoidHom

def along (n : ℕ) (ψ : M) : B.Digits n →+ B.Level M n := B.atLevel n (LinearMap.toSpanSingleton _ _ ψ)

def shift (m n : ℕ) : B.Level M m →+ B.Level M n :=
  (Submodule.mapQ _ _ (B.gen ^ (n - m) • LinearMap.id) (by
    rintro _ ⟨f, -, rfl⟩
    refine ⟨B.gen ^ (m - n) • f, trivial, ?_⟩
    simp only [DistribSMul.toLinearMap_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_add]
    congr 2; omega)).toAddMonoidHom

variable (l : M →ₗ[B.Adic] M') (ψ f : M) (a : B.Adic)

@[simp] theorem atLevel_mk : B.atLevel n l ⟪f⟫ = ⟪l f⟫ := rfl

@[simp] theorem along_mk : B.along n ψ ⟪a⟫ = ⟪a • ψ⟫ := rfl

@[simp] theorem shift_mk : B.shift m n ⟪f⟫ = ⟪B.gen ^ (n - m) • f⟫ := rfl

@[simp] theorem atLevel_smul (x : B.Level M n) : B.atLevel n l (a • x) = a • B.atLevel n l x :=
  map_smul (QuotSMulTop.map _ l) a x

@[simp] theorem along_smul (x : B.Digits n) : B.along n ψ (a • x) = a • B.along n ψ x := B.atLevel_smul _ a x

@[simp] theorem shift_smul (x : B.Level M m) : B.shift m n (a • x) = a • B.shift m n x := by
  induction x using Level.ind with | mk f => exact congrArg Submodule.Quotient.mk (smul_comm (B.gen ^ (n - m)) a f)

@[simp] theorem smul_along (x : B.Digits n) : B.along n (a • ψ) x = a • B.along n ψ x := by
  induction x using Level.ind with | mk b => exact congrArg Submodule.Quotient.mk (smul_comm b a ψ)

@[simp] theorem shift_self (x : B.Level M n) : B.shift n n x = x := by
  induction x using Level.ind with | mk f => simp

@[simp] theorem atLevel_shift (x : B.Level M m) : B.atLevel n l (B.shift m n x) = B.shift m n (B.atLevel m l x) := by
  induction x using Level.ind with | mk f => simp

@[simp] theorem shift_along (x : B.Digits m) : B.shift m n (B.along m ψ x) = B.along n ψ (B.shift m n x) :=
  (B.atLevel_shift _ x).symm

@[simp] theorem atLevel_along (l : M →ₗ[B.Adic] B.Adic) (x : B.Digits n) :
    B.atLevel n l (B.along n ψ x) = l ψ • x := by
  induction x using Level.ind with
  | mk b => exact congrArg Submodule.Quotient.mk ((map_smul l b ψ).trans (mul_comm b (l ψ)))

theorem atLevel_surjective {l : M →ₗ[B.Adic] M'} (h : Surjective l) : Surjective (B.atLevel n l) :=
  QuotSMulTop.map_surjective _ h

theorem shift_shift (h : k ≤ m ∧ m ≤ n ∨ n ≤ m ∧ m ≤ k) (x : B.Level M k) :
    B.shift m n (B.shift k m x) = B.shift k n x := by
  induction x using Level.ind with
  | mk f => rw [shift_mk, shift_mk, shift_mk, smul_smul, ← pow_add]; congr 3; omega

theorem shift_surjective (h : n ≤ m) : Surjective (B.shift (M := M) m n) := fun x => by
  induction x using Level.ind with | mk f => exact ⟨⟪f⟫, by simp [h]⟩

theorem shift_eq_zero_iff (h : k + m = n) {x : B.Level M n} : B.shift n k x = 0 ↔ ∃ y, B.shift m n y = x := by
  subst h
  constructor
  · induction x using Level.ind with | mk f => ?_
    rw [shift_mk, mk_eq_zero]
    exact fun ⟨f', e⟩ => ⟨⟪f'⟫, by rw [shift_mk]; simp only [Nat.add_sub_cancel, e]; simp⟩
  · rintro ⟨y, rfl⟩
    induction y using Level.ind with | mk f => exact B.mk_eq_zero.2 ⟨f, by simp⟩

theorem read_shift (h : m ≤ n) (l : M →ₗ[B.Adic] B.Adic) (x : B.Level M m) :
    B.read n l (B.shift m n x) = B.read m l x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  induction x using Level.ind with | mk f => rw [shift_mk, read_mk, read_mk, map_smul]; simp [frac_pow_mul]

theorem read_atLevel (l : M →ₗ[B.Adic] B.Adic) (x : B.Level M n) : B.read n .id (B.atLevel n l x) = B.read n l x := by
  induction x using Level.ind with | mk f => rfl

def mul (c : B.Space) (m n : ℕ) (z : B.Digits m) : B.Digits n :=
  ⟪algebraMap _ B.Adic (B.floor (c * (B.radix ^ m * B.seed z)))⟫

private theorem gen_pow_ne (n : ℕ) : B.gen ^ n ≠ 0 := pow_ne_zero _ fun h => by
  obtain ⟨c, e⟩ := (B.gen_pow_dvd_iff (n := 2) (a := B.ϖ)).1 (by simp [h])
  have one : B.ϖ ^ 1 ∣ 1 := ⟨c, mul_left_cancel₀ B.ϖ_ne_zero (by linear_combination e)⟩
  simpa [h] using B.gen_pow_dvd_iff.2 one

variable [Module.Free B.Adic M]

theorem shift_injective (h : m ≤ n) : Injective (B.shift (M := M) m n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  refine (injective_iff_map_eq_zero _).2 fun x => ?_
  induction x using Level.ind with | mk f => ?_
  rw [shift_mk, mk_eq_zero, mk_eq_zero]
  exact Exists.imp fun f' e => smul_right_injective M (B.gen_pow_ne k) (by simpa [pow_add, mul_smul] using e)

theorem exists_shift_eq_iff (h : m ≤ n) {x : B.Level M n} : (∃ y, B.shift m n y = x) ↔ B.gen ^ m • x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [← B.shift_eq_zero_iff rfl, ← map_eq_zero_iff _ (B.shift_injective (Nat.le_add_right k m))]
  induction x using Level.ind with | mk f => simp

end FontaineMazurTheory.Boxes.Base
