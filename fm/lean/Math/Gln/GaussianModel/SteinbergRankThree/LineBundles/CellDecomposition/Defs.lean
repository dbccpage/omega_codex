import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TropicalFunctions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set Filter MeasureTheory
open scoped NNReal Pointwise

variable [Datum] (P Γ H P' Γ' H' : Type) [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  [Leaf P'] [Group Γ'] [MulAction Γ' P'] [TopologicalSpace H'] [MeasureSpace H'] [MulAction Γ' H']

@[ext] structure Line where
  factor : Γ → P → Cl
  log : H → P → ℝ
  unit (γ) : IsUnitFn (factor γ)
  mul (γ δ : Γ) (z) : factor (γ * δ) z = factor γ z * factor δ (γ⁻¹ • z)
  keeps (γ : Γ) (g z) : lg (factor γ z) + log (γ⁻¹ • g) (γ⁻¹ • z) = log g z
  step (R) : IsStep fun g (z : region P R) => log g z
  trop (g) : IsTrop (log g)

structure Sect where
  line : Line P Γ H
  α : Type
  Z : α → Set H
  θ : α → P → Cl
  measurable (a) : MeasurableSet (Z a)
  unit (a) : IsUnitFn (θ a)
  le {a g} : g ∈ Z a → ∀ z, lg (θ a z) ≤ line.log g z
  permutes (γ : Γ) : ∃ e : α ≃ α, ∀ a, Z (e a) = γ • Z a ∧ ∀ z, θ (e a) z = line.factor γ z * θ a (γ⁻¹ • z)
  small (R T) {C} : IsCompact C → {a | (Z a ∩ C).Nonempty ∧ ∃ z ∈ region P R, T ≤ lg (θ a z)}.Finite
  apart {a b g z} : g ∈ Z a → g ∈ Z b → line.log g z - 1 < lg (θ a z) → line.log g z - 1 < lg (θ b z) → a = b

structure Map where
  hom : Γ →* Γ'
  leaf : P → P'
  base : H → H'
  isFn : IsFn ⊥ leaf
  continuous : Continuous base
  measurable : Measurable base
  leaf_smul (γ z) : leaf (γ • z) = hom γ • leaf z
  base_smul (γ g) : base (γ • g) = hom γ • base g

variable {P Γ H}

def Sect.supp (s : Sect P Γ H) : Set (H × P) := {x | ∃ a, x.1 ∈ s.Z a ∧ lg (s.θ a x.2) = s.line.log x.1 x.2}

variable (P Γ H) in
structure BasePointFreeSections where
  line : Line P Γ H
  m : ℕ
  sect : Fin m → Sect P Γ H
  line_sect (c) : (sect c).line = line
  cover (x) : ∃ c, x ∈ (sect c).supp

variable (Γ) in
structure IsVertical (δ : H → P → ℝ) : Prop where
  smul (γ : Γ) (g z) : δ (γ • g) (γ • z) = δ g z
  step (R) : IsStep fun g (z : region P R) => δ g z
  trop (g) : IsTrop (δ g)

namespace Line

variable (μ ν : Line P Γ H) (γ : Γ) (g : H) (z : P)

def ω : ℝ≥0 := (ℓ : ℝ≥0) ^ μ.log g z

@[simp] theorem ne_zero : μ.factor γ z ≠ 0 := (μ.unit γ).3 z

@[simp] theorem factor_one : μ.factor 1 z = 1 := by simpa using μ.mul 1 1 z

instance instZero : Zero (Line P Γ H) := ⟨⟨fun _ _ => 1, fun _ _ => 0, fun _ => .one, by simp, by simp, fun _ => .const _, fun _ => .zero⟩⟩

instance instAdd : Add (Line P Γ H) := ⟨fun μ ν => ⟨fun γ z => μ.factor γ z * ν.factor γ z, fun g z => μ.log g z + ν.log g z, fun γ => (μ.unit γ).mul (ν.unit γ),
  fun _ _ _ => by rw [μ.mul, ν.mul, mul_mul_mul_comm], fun γ g z => by rw [logNorm_mul₃ (by simp) (by simp), add_add_add_comm, μ.keeps, ν.keeps],
  fun R => (μ.step R).map₂ (ν.step R) (· + ·), fun g => (μ.trop g).add (ν.trop g)⟩⟩

instance instNeg : Neg (Line P Γ H) := ⟨fun μ => ⟨fun γ z => (μ.factor γ z)⁻¹, fun g z => -μ.log g z, fun γ => (μ.unit γ).inv,
  fun _ _ _ => by rw [μ.mul, mul_inv], fun γ g z => by rw [logNorm_inv₂, ← neg_add, μ.keeps], fun R => (μ.step R).map (-·), fun g => (μ.trop g).neg⟩⟩

@[simp] theorem factor_zero : (0 : Line P Γ H).factor γ z = 1 := rfl
@[simp] theorem log_zero : (0 : Line P Γ H).log g z = 0 := rfl
@[simp] theorem factor_add : (μ + ν).factor γ z = μ.factor γ z * ν.factor γ z := rfl
@[simp] theorem log_add : (μ + ν).log g z = μ.log g z + ν.log g z := rfl
@[simp] theorem factor_neg : (-μ).factor γ z = (μ.factor γ z)⁻¹ := rfl
@[simp] theorem log_neg : (-μ).log g z = -μ.log g z := rfl

instance instAddCommGroup : AddCommGroup (Line P Γ H) where
  add_assoc _ _ _ := by ext <;> simp [mul_assoc, add_assoc]
  add_comm _ _ := by ext <;> simp [mul_comm, add_comm]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem factor_sub : (μ - ν).factor γ z = μ.factor γ z / ν.factor γ z := by simp [sub_eq_add_neg, div_eq_mul_inv]
@[simp] theorem log_sub : (μ - ν).log g z = μ.log g z - ν.log g z := by simp [sub_eq_add_neg]
@[simp] theorem factor_nsmul (n : ℕ) : (n • μ).factor γ z = μ.factor γ z ^ n := by induction n <;> simp [succ_nsmul, pow_succ, *]
@[simp] theorem log_nsmul (n : ℕ) : (n • μ).log g z = n * μ.log g z := by induction n <;> simp [succ_nsmul, add_mul, *]
@[simp] theorem factor_zsmul (n : ℤ) : (n • μ).factor γ z = μ.factor γ z ^ n := by obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
@[simp] theorem log_zsmul (n : ℤ) : (n • μ).log g z = n * μ.log g z := by obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

@[simp] theorem factor_sum {α : Type*} (s : Finset α) (μ : α → Line P Γ H) : (∑ a ∈ s, μ a).factor γ z = ∏ a ∈ s, (μ a).factor γ z := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] theorem log_sum {α : Type*} (s : Finset α) (μ : α → Line P Γ H) : (∑ a ∈ s, μ a).log g z = ∑ a ∈ s, (μ a).log g z := by
  induction s using Finset.cons_induction <;> simp [*]

def Nef : Prop := ∃ W : BasePointFreeSections P Γ H, W.line = μ

def Under (p : Polarisation P Γ) : Prop := ∃ (ν : Line P Γ H) (k : ℕ), ν.Nef ∧ ∀ γ z, μ.factor γ z * ν.factor γ z = p.factor γ z ^ k

def Tame (p : Polarisation P Γ) : Prop := μ.Under p ∧ (-μ).Under p

def TrivialOn (p : Polarisation P Γ) (A : Set (H × P)) : Prop :=
  ∃ s t : Sect P Γ H, s.line.Tame p ∧ t.line.Tame p ∧ s.line = t.line + μ ∧ A ⊆ s.supp ∧ A ⊆ t.supp

end Line

variable (Γ) in
open Classical in
def vert (δ : H → P → ℝ) : Line P Γ H :=
  if h : IsVertical Γ δ then ⟨fun _ _ => 1, δ, fun _ => .one, by simp, by simp [h.smul], h.step, h.trop⟩ else 0

variable (H) in
@[simps] def _root_.SteinbergRankThree.Lam.Polarisation.line (p : Polarisation P Γ) [LeafAction P Γ] : Line P Γ H where
  factor := p.factor
  log _ z := Real.logb ℓ (p.ω z)
  unit γ := ⟨p.isFn γ, by
    convert (p.isFn γ⁻¹).comp (LeafAction.isFn γ⁻¹) using 2 with z
    exact inv_eq_of_mul_eq_one_right (by rw [← p.mul, mul_inv_cancel, p.one]), by simp⟩
  mul := p.mul
  keeps γ _ z := by rw [← p.keeps γ z, NNReal.coe_mul, Real.logb_mul (by simp) (by simp)]; rfl
  step _ := .const _
  trop _ := p.ample.isTrop

end SteinbergRankThree.Bundles
