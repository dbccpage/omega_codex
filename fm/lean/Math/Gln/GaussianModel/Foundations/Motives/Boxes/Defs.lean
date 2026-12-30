import Gln.GaussianModel.Foundations.Motives.Boxes.Registers
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Defs
import Gln.GaussianModel.Foundations.Motives.Averages.Marks

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Filter Real Motives.Boxes
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] {ℓ r : ℕ} [Fact ℓ.Prime] {R : Readings L ℓ Boxes.Digit} {M : Lead R} {S : System ℓ r}

structure Box (M : Lead R) (S : System ℓ r) where
  N : ℕ
  κ : ℕ

namespace Box
variable (B : Box M S) (j n : ℕ)

def U : ℝ := ℓ ^ B.κ

def Fits : Prop := B.N ≤ log j ^ 2

def arg (σ : GalQ) (δ : UnitAddCircle) (x : Boxes.Digit → Fin ℓ) : UnitAddCircle :=
  value σ ((coefs S B.N false j).read x).1 + (control ℓ B.κ).u x • δ

def mark (σ : GalQ) (δ : UnitAddCircle) : L.SubspaceFlag := if j = 0 then 0 else M.mark (control ℓ B.κ) (B.arg j σ δ)

def gal : GalQ →* Aut L := R.gate.comp ((coefs S B.N false j).act GalQ)

def push : AddChar (S.V B.N j) (Aut L) := R.gate.compAddChar ((coefs S B.N false j).push (off_control (κ := B.κ)))

def low : L.SubspaceFlag := R.q (ones (block (S.rank B.N) false j n))

def negLow : L.SubspaceFlag := R.q (-ones (block (S.rank B.N) false j n))

end Box

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

variable (D) in
structure Style where
  strength : PrimePlace L → ℝ
  shift : PrimePlace L → UnitAddCircle
  strength_mem (ω) : strength ω ∈ Icc 0 1
  marks_strength : IsMarks D strength
  marks_shift : IsMarks D shift

@[simps] def Style.ofShift (δ : PrimePlace L → UnitAddCircle) (h : IsMarks D δ) : Style D := ⟨fun _ => 1, δ, by simp, .const _, h⟩

@[simps!] def Style.ofPrime (δ : Nat.Primes → ℝ) : Style D := .ofShift (fun ω => δ ω.1) (.of_prime fun p => (δ p : UnitAddCircle))

@[simps!] def Style.plain : Style D := .ofShift (fun _ => 0) (.const _)

namespace Box
variable (B : Box M S) (F : Frobenii D) (ι t : ℝ)

def thin (j : ℕ) (ξ : ℝ) (A : Style D) : L.SubspaceFlag :=
  average D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω) (A.shift ω)

abbrev box (j : ℕ) (ξ : ℝ) : L.SubspaceFlag := B.thin F ι t j ξ .plain

abbrev upper (j : ℕ) (ξ : ℝ) (ω : PrimePlace L) (k : ℕ) : L.SubspaceFlag := B.gal j (F ω ^ k) • B.box F ι t j (ξ + k * log ω.1)

def Compares (j n : ℕ) (ξ ξ' : ℝ) (v : L.Place) (a η : ℝ) : Prop := ∀ b ≥ a, ∀ (A A' : Style D) (g g' : GalQ),
  let δ (l : ℕ) := rampDist v b (B.gal l g • B.thin F ι t l ξ A) (B.gal l g' • B.thin F ι t l ξ' A')
  δ j ≤ δ n + η ∧ (ξ = ξ' → g = g' → δ n ≤ δ j + η)

end Box

structure Boxes.Facts (M : Lead R) (S : System ℓ r) (F : Frobenii D) (ι : ℝ) : Prop where
  lower : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n) (B.gal j g • B.thin F ι t j ξ A + B.low j n) ≤ ε j
  project : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n + B.negLow j n) (B.gal j g • B.thin F ι t j ξ A) ≤ ε j
  energy : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ≥ j, ∀ t ξ A, Far n ξ →
    |‖B.thin F ι t n ξ A‖ ^ 2 - ‖B.thin F ι t j ξ A‖ ^ 2| ≤ ε j
  le_energy : ∀ᶠ J in atTop, ∀ B : Box M S, B.Fits J → B.κ ≤ J → ∀ n ≥ J, ∀ t ξ, Far n ξ → 2 * ((J : ℝ) ^ 2)⁻¹ ≤ ‖B.box F ι t n ξ‖ ^ 2
  crossing (B : Box M S) : ∀ ε > 0, ∃ h > 0, ∀ᶠ n in atTop, ∀ (t ξ) (p : Nat.Primes), S.Good p → Far n ξ → WithError D p ε fun v η =>
    ∀ k, flagDist v (D.thick h (ξ - t) (p, v)) (B.box F ι t n ξ) (B.upper F ι t n ξ (p, v) k) ≤ η
  ramps (B : Box M S) : ∀ ε > 0, ∃ h > 0, ∀ᶠ n in atTop, ∀ (t ξ) (p : Nat.Primes), S.Good p → Far n ξ → WithError D p ε fun v η =>
    ∀ k, ∀ a > 0, a ≤ D.thick h (ξ - t) (p, v) → rampDist v a (B.box F ι t n ξ) (B.upper F ι t n ξ (p, v) k) ≤ η
  ramp_bound_small : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ (t ξ) (p : Nat.Primes), S.Good p → Far j ξ → WithError D p (ε j) fun v η =>
    ∀ k, ∀ a > 0, a ≤ exp (ξ / 2 - t) * D.ord p v → rampDist v a (B.box F ι t j ξ) (B.upper F ι t j ξ (p, v) k) ≤ η
  levels : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ p : Nat.Primes, S.Good p → ∀ n ≥ j, ∀ t ξ ξ' μ,
    Far n (ξ - 2 * log p) → Far n (ξ' - 2 * log p) → Far n (μ - 2 * log p) →
      WithError D p (ε j) fun v => B.Compares F ι t j n ξ ξ' v (exp (μ - t) * D.ord p v)
  levels_mostly : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ c > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ n ≥ j, ∀ t ξ ξ' μ,
    Far n (ξ - 2 * log p) → Far n (ξ' - 2 * log p) → Far n (μ - 2 * log p) →
      placesOver D p {v | ¬B.Compares F ι t j n ξ ξ' v (exp (μ - t) * D.ord p v) (ε j)} ≤ .ofReal c
  responds : ∃ C : ℕ, ∀ᶠ J in atTop, ∀ B : Box M S, B.Fits J → B.κ ≤ J → ∀ j ≥ J, ∀ t, let c := ((J : ℝ) ^ 2)⁻¹
    ∃ ζ ∈ Icc (ι * c / 100) (ι - ι * c / 100), ∃ A : Nat.Primes → Set L.Place, (∀ p, MeasurableSet (A p)) ∧
      ∑' p, placesOver D p (A p) ≤ .ofReal ((j : ℝ) ^ C) ∧
      ∀ p, ∀ᵐ v ∂placesOver D p, v ∉ A p → ∀ (ξ : ℝ) (k : ℕ), Far j ξ → |k * log p - ξ - ζ| ≤ ι * c / 100 →
        c ≤ response v (D.thick ((j : ℝ) ^ C)⁻¹ (-t) (p, v)) (B.mark j (F (p, v) ^ k) 0) (B.box F ι t j ξ)

class Boxes (F : Frobenii D) (S : System ℓ r) : Prop where
  out {R : Readings L ℓ Boxes.Digit} (M : Lead R) {ι : ℝ} : ι ∈ Ioc 0 (1 / 2) → Boxes.Facts M S F ι

theorem Boxes.facts {F : Frobenii D} (M : Lead R) (S : System ℓ r) [Boxes F S] {ι : ℝ} (h : ι ∈ Ioc 0 (1 / 2)) : Boxes.Facts M S F ι := Boxes.out M h

end GaussianFoundations.Motives
