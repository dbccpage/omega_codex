import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.NumberTheory.NumberField.House

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thick
open MvPowerSeries

variable {R S P : Type} [CommRing R]

abbrev Series (R : Type) := MvPowerSeries (Fin 3 ⊕ Fin 3) R

abbrev Box (n : ℕ) := Fin 3 → Fin n

def exps {H T : ℕ} (r : Box H × Box T) : Fin 3 ⊕ Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => r.1 j) fun k => r.2 k)

@[simp] theorem exps_inl {H T : ℕ} (r : Box H × Box T) (j) : exps r (.inl j) = r.1 j := rfl

@[simp] theorem exps_inr {H T : ℕ} (r : Box H × Box T) (k) : exps r (.inr k) = r.2 k := rfl

def cube {ι : Type} (H T : ℕ) (f : Fin 3 → ι → Series R) : Matrix (Box H × Box T) ((Fin 3 → ι) × Box T) R :=
  .of fun r u => coeff (exps r) ((∏ k, X (.inr k) ^ (u.2 k).1) * ∏ j, f j (u.1 j))

variable (R S) in
structure Grid where
  pos : S → Fin 3 → R
  vel : S → Fin 3 → Fin 3 → R
  ρ : R

namespace Grid
variable (𝒢 : Grid R S)

def slide (s : S) (j : Fin 3) : Series R := X (.inl j) + ∑ k, C (𝒢.vel s k j) * X (.inr k)

def coord (s : S) (j : Fin 3) : Series R := C (𝒢.pos s j) + C 𝒢.ρ * 𝒢.slide s j

def plain (d H T : ℕ) (s : S) := cube H T fun j (k : Fin d) => 𝒢.coord s j ^ k.1

def IsFrac (pole : P → R) (φ : S → Fin 3 → P → Series R) : Prop := ∀ s j p, (𝒢.coord s j - C (pole p)) * φ s j p = C 𝒢.ρ

end Grid

def fractions (φ : S → Fin 3 → P → Series R) (n H T : ℕ) (s : S) := cube H T fun j (p : P × Fin n) => φ s j p.1 ^ (p.2.1 + 1)

def Splits {γ κ ι : Type} (A : S → Matrix κ ι R) (cl : S → γ) (I : Ideal R) (M : ℝ) : Prop :=
  ∃ (cl' : ι → γ) (μ : Type) (_ : Fintype μ) (g : S → Matrix κ μ R) (e : Matrix μ ι R), Fintype.card μ ≤ M ∧
    ∀ s r u, cl s ≠ cl' u → A s r u - (g s * e) r u ∈ I

end SteinbergRankThree.Coordinates.Many.Thick
