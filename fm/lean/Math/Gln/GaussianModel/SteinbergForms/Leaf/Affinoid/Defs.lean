import Gln.GaussianModel.SteinbergForms.Leaf.Period.BoundedPoints

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} {α : Sort*}

abbrev Pt (n : ℕ) := Shtuka Cl n

abbrev Stage := Coef × ℕ

def zeta (k : ℕ) (p : Fin n × Fin n) (z : Pt n) : Cl := z.entry p.1 p.2 ((ℓ : ℚ_[ℓ])⁻¹ ^ k)

namespace Stage
variable (s : Stage)

def Conj (τ : Cl ≃ₐ[s.1.field] Cl) (y z : Pt n) : Prop := ∀ p, zeta s.2 p z = τ (zeta s.2 p y)

def Fixes (w : Pt n → α) : Prop := ∀ ⦃τ y z⦄, s.Conj τ y z → w z = w y

variable (n) in
def fns : Subalgebra s.1.field (Pt n → Cl) where
  carrier := {f | ∀ ⦃τ y z⦄, s.Conj τ y z → f z = τ (f y)}
  mul_mem' a b _ _ _ h := by simp [a h, b h]
  add_mem' a b _ _ _ h := by simp [a h, b h]
  algebraMap_mem' c τ _ _ _ := (τ.commutes c).symm

variable (n) in
def polys : Subalgebra s.1.field (Pt n → Cl) := Algebra.adjoin _ {f | ∃ i j a, ‖a‖ ≤ (ℓ : ℝ) ^ s.2 ∧ f = fun z : Pt n => z.entry i j a}

def Analytic (Y : Set (Pt n)) (f : Pt n → Cl) : Prop :=
  ∀ ε > (0 : ℝ≥0), ∃ g ∈ s.polys n, ∃ d ∈ s.polys n, ∀ z ∈ Y, 1 ≤ ‖d z‖₊ ∧ ‖f z - g z / d z‖₊ ≤ ε

def Nef (Y : Set (Pt n)) (w : Pt n → ℝ≥0) : Prop := ∃ t : Finset (Pt n → Cl), (∀ f ∈ t, s.Analytic Y f) ∧ ∀ z ∈ Y, w z = t.sup (‖· z‖₊)

end Stage

def Analytic (Y : Set (Pt n)) (f : Pt n → Cl) : Prop := ∃ s : Stage, s.Analytic Y f

variable [NeZero n]

def Bounded (Y : Set (Pt n)) : Prop := ∃ r < 1, ∃ c > 0, ∀ z ∈ Y, ‖z.entry‖ ≤ r ∧ c ≤ ‖Roots.log z.base‖

structure Affinoid (Y : Set (Pt n)) : Prop where
  bounded : Bounded Y
  out : ∃ s : Stage, ∃ d ∈ s.polys n, ∃ t : Finset (Pt n → Cl), (∀ g ∈ t, g ∈ s.polys n) ∧ Y = {z | 1 ≤ ‖d z‖₊ ∧ ∀ g ∈ t, ‖g z‖₊ ≤ ‖d z‖₊}

protected structure Stage.Affinoid (s : Stage) (Y : Set (Pt n)) : Prop where
  bounded : Bounded Y
  out : ∃ d ∈ s.polys n, ∃ t : Finset (Pt n → Cl), (∀ g ∈ t, g ∈ s.polys n) ∧ Y = {z | 1 ≤ ‖d z‖₊ ∧ ∀ g ∈ t, ‖g z‖₊ ≤ ‖d z‖₊}

def Nearly (Y : Set (Pt n)) (w : Pt n → ℝ≥0) (f : Pt n → ℂ_[ℓ]) : Prop := ∃ q < 1, ∃ t : Finset (Set (Pt n)), Y ⊆ ⋃₀ t ∧
  ∀ V ∈ t, Affinoid V ∧ ∃ g, Analytic V g ∧ ∀ z ∈ Y ∩ V, ‖f z - toC (g z)‖₊ ≤ q * w z

def Vertical (w : Pt n → ℝ≥0) : Prop := ∀ Y, Affinoid Y → ∃ (s : Stage) (u v : _), s.Nef Y u ∧ s.Nef Y v ∧ ∃ c > 0, ∀ z ∈ Y, c ≤ u z ∧ c ≤ v z ∧ w z = u z / v z

def Free {S ι E : Type*} [NormedField E] (l : Filter S) (t : ι → S → E) : Prop :=
  ∀ F : MvPolynomial ι ℤ, F.map (Int.castRingHom (ZMod ℓ)) ≠ 0 → ∀ᶠ z in l, ‖MvPolynomial.aeval (t · z) F‖₊ = 1

end SteinbergForms.Leaf
