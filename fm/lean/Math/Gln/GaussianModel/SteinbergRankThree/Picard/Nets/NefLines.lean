import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TropicalFunctions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Defs

noncomputable section

namespace SteinbergRankThree.Picard

open Half Lam Bundles Set
open scoped NNReal

variable [Datum] (P Γ H : Type) [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasurableSpace H] [MulAction Γ H]

variable {P} in
def IsSemiample (ρ : P → ℝ≥0) : Prop := ∀ R, ∃ n > 0, NefOn ⊥ (region P R) (ρ ^ n)

namespace IsSemiample

variable {P} {ρ τ : P → ℝ≥0}

theorem _root_.SteinbergRankThree.Half.Nef.semiample (h : Nef ⊥ ρ) : IsSemiample ρ := fun R => ⟨1, one_pos, by simpa using h R⟩

theorem exists_common (h : IsSemiample ρ) (k : IsSemiample τ) (R) : ∃ n > 0, NefOn ⊥ (region P R) (ρ ^ n) ∧ NefOn ⊥ (region P R) (τ ^ n) :=
  let ⟨m, p, a⟩ := h R; let ⟨n, q, b⟩ := k R
  ⟨m * n, Nat.mul_pos p q, pow_mul ρ .. ▸ a.pow n, pow_mul' τ .. ▸ b.pow m⟩

protected theorem mul (h : IsSemiample ρ) (k : IsSemiample τ) : IsSemiample (ρ * τ) := fun R =>
  (h.exists_common k R).imp fun n ⟨p, a, b⟩ => ⟨p, mul_pow ρ τ n ▸ a.mul b⟩

protected theorem sup (h : IsSemiample ρ) (k : IsSemiample τ) : IsSemiample (ρ ⊔ τ) := fun R =>
  (h.exists_common k R).imp fun n ⟨p, a, b⟩ => ⟨p, (a.sup b).congr fun _ _ => ((pow_left_mono n).map_max).symm⟩

protected theorem comp {Q : Type} [Leaf Q] (h : IsSemiample ρ) {φ : Q → P} (k : IsFn ⊥ φ) : IsSemiample fun z => ρ (φ z) := fun R =>
  let ⟨R', m⟩ := k.exists_mapsTo R
  (h R').imp fun _ h => ⟨h.1, h.2.comp k m⟩

end IsSemiample

@[ext] structure Line where
  factor : Γ → P → Cl
  ω : H → P → ℝ≥0
  unit (γ) : IsUnitFn (factor γ)
  factor_mul (γ δ : Γ) (z) : factor (γ * δ) z = factor γ z * factor δ (γ⁻¹ • z)
  keeps (γ : Γ) (g z) : ‖factor γ z‖₊ * ω (γ⁻¹ • g) (γ⁻¹ • z) = ω g z
  step (R) : IsStep fun g (z : region P R) => ω g z
  nef (g) : IsSemiample (ω g)

variable {P Γ H}

namespace Line

variable (μ ν : Line P Γ H) (γ : Γ) (g : H) (z : P)

instance instZero : Zero (Line P Γ H) := ⟨⟨fun _ _ => 1, fun _ _ => 1, fun _ => .one, by simp, by simp, fun _ => .const _, fun _ => Nef.one.semiample⟩⟩

instance instAdd : Add (Line P Γ H) := ⟨fun μ ν => ⟨fun γ z => μ.factor γ z * ν.factor γ z, fun g z => μ.ω g z * ν.ω g z, fun γ => (μ.unit γ).mul (ν.unit γ),
  fun _ _ _ => by rw [μ.factor_mul, ν.factor_mul, mul_mul_mul_comm], fun _ _ _ => by rw [nnnorm_mul, mul_mul_mul_comm, μ.keeps, ν.keeps],
  fun R => (μ.step R).map₂ (ν.step R) (· * ·), fun g => (μ.nef g).mul (ν.nef g)⟩⟩

@[simp] theorem zero_factor : (0 : Line P Γ H).factor γ z = 1 := rfl
@[simp] theorem zero_ω : (0 : Line P Γ H).ω g z = 1 := rfl
@[simp] theorem add_factor : (μ + ν).factor γ z = μ.factor γ z * ν.factor γ z := rfl
@[simp] theorem add_ω : (μ + ν).ω g z = μ.ω g z * ν.ω g z := rfl

instance instAddCommMonoid : AddCommMonoid (Line P Γ H) where
  add_assoc _ _ _ := by ext : 3 <;> simp [mul_assoc]
  add_comm _ _ := by ext : 3 <;> simp [mul_comm]
  zero_add _ := by ext : 3 <;> simp
  add_zero _ := by ext : 3 <;> simp
  nsmul := nsmulRec

@[simp] theorem nsmul_factor (n : ℕ) : (n • μ).factor γ z = μ.factor γ z ^ n := by induction n <;> simp [*, succ_nsmul, pow_succ]
@[simp] theorem nsmul_ω (n : ℕ) : (n • μ).ω g z = μ.ω g z ^ n := by induction n <;> simp [*, succ_nsmul, pow_succ]

@[simp] theorem sum_factor {α : Type*} (s : Finset α) (μ : α → Line P Γ H) : (∑ a ∈ s, μ a).factor γ z = ∏ a ∈ s, (μ a).factor γ z := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] theorem sum_ω {α : Type*} (s : Finset α) (μ : α → Line P Γ H) : (∑ a ∈ s, μ a).ω g z = ∏ a ∈ s, (μ a).ω g z := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] theorem factor_ne_zero : μ.factor γ z ≠ 0 := (μ.unit γ).ne_zero z

@[simp] theorem factor_one : μ.factor 1 z = 1 := by simpa using μ.factor_mul 1 1 z

@[simps] def sup (e : μ.factor = ν.factor) : Line P Γ H where
  __ := μ
  ω g z := μ.ω g z ⊔ ν.ω g z
  keeps γ g z := by rw [mul_max, μ.keeps, e, ν.keeps]
  step R := (μ.step R).map₂ (ν.step R) (· ⊔ ·)
  nef g := (μ.nef g).sup (ν.nef g)

variable (P Γ H) in
@[simps] def const (n : ℤ) : Line P Γ H :=
  ⟨fun _ _ => 1, fun _ _ => (ℓ : ℝ≥0) ^ n, fun _ => .one, by simp, by simp, fun _ => .const _, fun _ => (Nef.ell n).semiample⟩

end Line

end SteinbergRankThree.Picard
