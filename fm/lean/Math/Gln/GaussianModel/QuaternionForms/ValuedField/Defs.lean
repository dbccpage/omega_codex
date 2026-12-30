import Gln.GaussianModel.QuaternionForms.Foundations.ValuedField

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

section
variable {k R : Type} [NRing k] [NRing R] (c : k →ᵣ R) (A : Set R)

def swapsOf : Set (𝔖 × k) := {p | IsUnit p.2 ∧ ∀ a ∈ A, c p.2 * a = p.1 • a * c p.2}

def swapHull : Subring R where
  carrier := {a | ∀ p ∈ swapsOf c A, c p.2 * a = p.1 • a * c p.2}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' h k p m := by simp [mul_add, add_mul, h p m, k p m]
  neg_mem' h p m := by simp [h p m]
  mul_mem' h k p m := by rw [← mul_assoc, h p m, mul_assoc, k p m, smul_mul', mul_assoc]

def IsGeneric (γ : k) : Prop := ∀ (E : Type) [OpField E] (j : k →ᵣ E) (X : Submodule Eᵐᵒᵖ (E × E)), X.FG →
  (∀ p ∈ swapsOf c A, ∀ x ∈ X, ∃ y ∈ X, p.1 • x = (j p.2 * y.1, j p.2 * y.2)) →
    (∀ u, (u, j γ * u) ∈ X → u = 0) ∨ ∀ w, ∃ x ∈ X, x.2 - j γ * x.1 = w

def generic : Filter k := ⨅ (A : Set R) (_ : A.Countable), 𝓟 {γ | IsGeneric c A γ}

end

variable {E E' : Type} [VField E] [VField E']

def Divides (a b : E) : Prop := ∃ c, 0 ≤ v c ∧ b = a * c

@[inherit_doc] scoped infix:50 " ∣ᵥ " => Divides

structure IsRow (a b d : E) : Prop where
  left : d ∣ᵥ a
  right : d ∣ᵥ b
  span : ∃ x y, 0 ≤ v x ∧ 0 ≤ v y ∧ d = a * x + b * y

structure Splits (s : ℝ) (a b : E) : Prop where
  quasi : b * a * b = b
  left : 0 ≤ v (a * b)
  right : 0 ≤ v (b * a)
  inv : (-s : ℝ) ≤ v b
  rest : s ≤ v (a - a * b * a)
  null : rks s (a - a * b * a) = 0

def law (a : E) : Measure EReal := Classical.epsilon fun μ => IsProbabilityMeasure μ ∧ ∀ s : ℝ, μ (Iic (s : EReal)) = .ofReal (rks s a)

def poleAt (s : ℝ) (a : E) : ℝ≥0∞ := ∫⁻ r in Iio s, .ofReal (rks r a)

theorem pole_eq_poleAt (a : E) : pole a = poleAt 0 a := rfl

def ell (a : E) : EReal := (len a : EReal) - pole a

structure HasMean (a : E) : Prop where
  len : len a ≠ ∞
  pole : pole a ≠ ∞

def mean (a : E) : ℝ := (len a).toReal - (pole a).toReal

def TendstoMean {α : Type*} (f : α → E) (l : Filter α) (a : E) : Prop := ∀ s, Tendsto (fun i => poleAt s (f i - a)) l (𝓝 0)

def NHom.depth (x : 𝒪 E →ᵣ 𝒪 E') : ℝ≥0∞ := ⨆ (a : 𝒪 E) (_ : len (a : E) ≤ 1), len (x a : E')

end QuaternionForms
