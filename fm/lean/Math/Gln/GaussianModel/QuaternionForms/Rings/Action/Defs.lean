import Gln.GaussianModel.QuaternionForms.Rings.Main
import Gln.GaussianModel.QuaternionForms.Rings.QuotientBasis

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {A A' B D κ κ' : Type} [Ring A] [Ring A'] [Ring B] [Ring D] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 A'] [MulSemiringAction 𝔖 B]
  [MulSemiringAction 𝔖 D] {γ ι : Type*} [MulAction 𝔖 γ] {z : γ} {a : A} {g : 𝔖}

@[simp] theorem apart_unit [Nominal γ] : z ⫫ () := .symm (.of_fixed fun _ => rfl)

instance Act.matrixAction [Fintype κ] [DecidableEq κ] : MulSemiringAction 𝔖 (Matrix κ κ B) where
  smul_one g := by ext; simp [Matrix.one_apply]
  smul_mul g _ _ := by ext; simp [Matrix.mul_apply, Finset.smul_sum]

instance Act.nominal_matrix [Countable κ] [Countable κ'] [Nominal B] : Nominal (Matrix κ κ' B) := inferInstanceAs (Nominal (κ → κ' → B))

theorem _root_.GaussianFoundations.Laurent.Apart.entry {M : Matrix κ κ' B} (h : M ⫫ z) (i j) : M i j ⫫ z := h.of fun _ e => congrFun₂ e i j

namespace Act

def Agrees (ρ τ : Act A B) : Prop := ∀ ⦃a⦄, a ⫫ ρ → a ⫫ τ → ρ a = τ a

def Commutes (ρ : Act A B) (τ : Act A' B) : Prop := ∀ ⦃a b⦄, a ⫫ b → a ⫫ ρ → a ⫫ τ → b ⫫ ρ → b ⫫ τ → Commute (ρ a) (τ b)

def Preserves (ρ : Act A B) (I : RIdeal B) : Prop := ∀ ⦃a⦄, a ⫫ ρ → a ⫫ I → ρ a ∈ RIdeal.stab I

def IsCorner (τ ρ : Act A B) (e : B) : Prop := ∀ ⦃a⦄, a ⫫ τ → a ⫫ ρ → a ⫫ e → τ a = e * ρ a * e

instance instZero : Zero (Act A B) := ⟨⟨0, ∅, countable_empty, by simp⟩⟩

@[simp] theorem zero_apply : (0 : Act A B) a = 0 := rfl
@[simp] theorem one_mul_apply (ρ : Act A B) (a) : ρ 1 * ρ a = ρ a := by rw [← map_mul, one_mul]
@[simp] theorem apply_mul_one (ρ : Act A B) (a) : ρ a * ρ 1 = ρ a := by rw [← map_mul, mul_one]

def mapMatrix [Fintype κ] [DecidableEq κ] (ρ : Act A B) : Act (Matrix κ κ A) (Matrix κ κ B) where
  toFun M := M.map ρ
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp [Matrix.mul_apply]
  exists_sites := ρ.exists_sites.imp fun _ h => ⟨h.1, fun g k _ => Matrix.ext fun _ _ => h.2 g k _⟩

@[simp] theorem mapMatrix_apply [Fintype κ] [DecidableEq κ] (ρ : Act A B) (M : Matrix κ κ A) : ρ.mapMatrix M = M.map ρ := rfl

def of [Nominal γ] (z : γ) (F : A → B) (add : ∀ a b, F (a + b) = F a + F b) (mul : ∀ a b, F (a * b) = F a * F b)
    (e : ∀ g : 𝔖, g • z = z → ∀ a, F (g • a) = g • F a) : Act A B :=
  ⟨⟨⟨F, mul⟩, by simpa using add 0 0, add⟩, let ⟨S, c, l⟩ := exists_lies z; ⟨S, c, fun g h => e g (l.fixed h)⟩⟩

@[simp] theorem coe_of [Nominal γ] (z : γ) (F : A → B) (h k e) : ⇑(of z F h k e) = F := rfl

variable [Nominal B]

def conj (ρ : Act A B) (u w : B) (h : w * u * ρ 1 = ρ 1) : Act A B :=
  of (ρ, u, w) (fun a => u * ρ a * w) (by simp [mul_add, add_mul])
    (fun a b => by rw [map_mul]; nth_rw 1 [← ρ.one_mul_apply b, ← h]; simp only [mul_assoc, ← mul_assoc (ρ 1), one_mul_apply])
    fun g e a => by simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_iff] at e; simp [e]

@[simp] theorem conj_apply (ρ : Act A B) (u w h) : ρ.conj u w h a = u * ρ a * w := rfl

omit [Nominal B] in
theorem mul_eq_zero {ρ : Act A B} {τ : Act A' B} (h : ρ 1 * τ 1 = 0) (a b) : ρ a * τ b = 0 := by
  rw [← ρ.apply_mul_one, ← τ.one_mul_apply, mul_assoc, ← mul_assoc (ρ 1), h, zero_mul, mul_zero]

def add (ρ τ : Act A B) (h : ρ 1 * τ 1 = 0) (k : τ 1 * ρ 1 = 0) : Act A B :=
  of (ρ, τ) (fun a => ρ a + τ a) (by simp [add_add_add_comm]) (by simp [mul_add, add_mul, mul_eq_zero h, mul_eq_zero k])
    fun g e a => by simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_iff] at e; simp [e]

def sum [Fintype ι] (ρ : ι → Act A B) (h : Pairwise fun i j => ρ i 1 * ρ j 1 = 0) : Act A B :=
  of ρ (fun a => ∑ i, ρ i a) (by simp [Finset.sum_add_distrib])
    (fun a b => by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_eq_single i fun j n => mul_eq_zero (h n.symm) a b, map_mul])
    fun g e a => by simp only [funext_iff, Pi.smul_apply, smul_eq_iff] at e; simp [e, Finset.smul_sum]

omit [Nominal B]

@[simp] theorem add_apply (ρ τ : Act A B) (h k) : ρ.add τ h k a = ρ a + τ a := rfl
@[simp] theorem sum_apply [Fintype ι] (ρ : ι → Act A B) (h) : sum ρ h a = ∑ i, ρ i a := rfl

end Act
end QuaternionForms
