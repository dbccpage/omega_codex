import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev Sub (m i : ℕ) : Type := {s : Finset (Fin m) // s.card = i}

def cmp {R : Type} [CommRing R] {m : ℕ} (i : ℕ) (M : Matrix (Fin m) (Fin m) R) :
    Matrix (Sub m i) (Sub m i) R := fun s u =>
  (M.submatrix (fun a => s.1.orderEmbOfFin s.2 a) (fun a => u.1.orderEmbOfFin u.2 a)).det

def twistedExteriorPower₂ {A : Type} [CommRing A] {m : ℕ} (i : ℕ) (ρ : Γ p → Matrix (Fin m) (Fin m) A) (η : Γ p → Aˣ)
    (g : Γ p) : Matrix (Sub m i) (Sub m i) A := (((η g)⁻¹ : Aˣ) : A) • cmp i (ρ g)

structure Rp {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
    (V : Γ p → Matrix ι ι A) : Prop where
  op : IsOpen (H : Set (Γ p))
  one : V 1 = 1
  mul : ∀ a ∈ H, ∀ b ∈ H, V (a * b) = V a * V b
  cts : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, g ∈ H → ∀ i j, (p : A) ^ k ∣ (V g - 1) i j

def Big (H : Subgroup (Γ p)) (E : PadicCoeffField p) : Prop := ∀ a : Qp p, (∀ h ∈ H, h a = a) → ∀ γ : Γ p, γ a ∈ E

def bcR {A C : Type} [CommRing A] [CommRing C] {ι : Type} (y : A →+* C) (V : Γ p → Matrix ι ι A) :
    Γ p → Matrix ι ι C := fun g => (V g).map y

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

def Per (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι A) (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ) (k : Sg E → ℕ)
    (x : ι → BmaxPlusWithCoefficients p A) : Prop :=
  (∀ i, BreuilKisin.fB A (x i) = (p : BmaxPlusWithCoefficients p A) ^ g * x i) ∧
  (∀ h ∈ H, (V h).map (BreuilKisin.aB A) *ᵥ (fun i => BreuilKisin.gB A h (x i)) = (PadicHodge.W.zB p A (chi h) ^ g) • x) ∧
  ∀ σ i, xiD p A ^ k σ ∣ xD o (eS E σ) * iota p A (x i)

def HasPer (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι A) (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ) (k : Sg E → ℕ) : Prop :=
  ∃ x, Per H V o g k x ∧ x ≠ 0

def baseChangePeriodVector {C : Type} [CommRing C] [Algebra ℤ_[p] C] (y : A →ₐ[ℤ_[p]] C) (x : ι → BmaxPlusWithCoefficients p A) : ι → BmaxPlusWithCoefficients p C :=
  fun i => (mx y).B (x i)
def lc {C : Type} [CommRing C] [Algebra ℤ_[p] C] (y : A →ₐ[ℤ_[p]] C) {r : ℕ} (x : Fin r → ι → BmaxPlusWithCoefficients p A)
    (v : Fin r → C) : ι → BmaxPlusWithCoefficients p C :=
  fun i => ∑ l, BreuilKisin.aB C (v l) * (mx y).B (x l i)
end

abbrev IntegralDualNumber (E : PadicCoeffField p) : Type := DualNumber (OE E)

end
end PeriodModule
