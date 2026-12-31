import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.PrescribedSplitting

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped ComplexConjugate

namespace ReciprocityAllWeights

abbrev Place (F : Type) [Field F] := HeightOneSpectrum (𝓞 F)
abbrev System (F : Type) [Field F] := Place F → Multiset ℂ

section
variable {F : Type} [Field F] [NumberField F]

def residueDegree (v : Place F) : ℕ := v.asIdeal.inertiaDeg ℤ
def traces (Z : System F) (v : Place F) : ℂ := (Z v).sum
def product (Z Z' : System F) : System F := fun v => (Z v).bind fun z => (Z' v).map (z * ·)
def powerSum (f : ℕ) (Z : Multiset ℂ) (j : ℕ) : ℂ := if f ∣ j then (Z.map (· ^ (j / f))).sum else 0
def induced (Z : System F) : System ℚ := fun v =>
  ∑ᶠ w ∈ {w : Place F | w.under (𝓞 ℚ) = v}, (Z w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg ℤ))
variable (F) in
def restriction (Y : System ℚ) : System F := fun v => (Y (v.under (𝓞 ℚ))).map (· ^ residueDegree v)
variable (F) in
def ramifiedPrimes : Finset ℕ := (discr F).natAbs.primeFactors
variable (K : Type) [Field K] [NumberField K] [Algebra F K]
def baseChange (Z : System F) : System K := fun u => (Z (u.under (𝓞 F))).map (· ^ u.asIdeal.inertiaDeg (𝓞 F))
variable (F) in
def permutation : System F := fun v =>
  ∑ᶠ w ∈ {w : Place K | w.under (𝓞 F) = v}, ({1} : Multiset ℂ).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))
end

structure Setting where
  char : ∀ {F : Type} [Field F] [NumberField F], Place F → ℕ
  above : ∀ (F : Type) [Field F] [NumberField F], ℕ → Finset (Place F)
  Mean : (ℕ → ℝ) → ℝ → Prop
  Automorphic : ∀ {F : Type} [Field F] [NumberField F], Finset ℕ → System F → Prop
  Cuspidal : ∀ {F : Type} [Field F] [NumberField F], Finset ℕ → System F → Prop

namespace Setting

variable (S : Setting)

def degreeOne (F : Type) [Field F] [NumberField F] (p : ℕ) : Finset (Place F) := {v ∈ S.above F p | residueDegree v = 1}
def inducedTrace {F R : Type} [Field F] [NumberField F] [AddCommMonoid R] (x : Place F → R) (p : ℕ) : R := ∑ v ∈ S.degreeOne F p, x v
def Inner {F : Type} [Field F] [NumberField F] (x y : Place F → ℂ) (m : ℝ) : Prop :=
  S.Mean (fun p => (∑ v ∈ S.degreeOne F p, x v * conj (y v)).re) m
def MeanLE (f : ℕ → ℝ) (b : ℝ) : Prop := ∃ g, ∃ m ≤ b, S.Mean g m ∧ ∀ p, f p ≤ g p

structure Means : Prop where
  add : ∀ {f g m m'}, S.Mean f m → S.Mean g m' → S.Mean (fun p => f p + g p) (m + m')
  const_mul : ∀ {f m}, S.Mean f m → ∀ c : ℝ, S.Mean (fun p => c * f p) (c * m)
  congr : ∀ {f g m}, S.Mean f m → (∀ᶠ p in cofinite, p.Prime → f p = g p) → S.Mean g m
  le : ∀ {f g m m'}, S.Mean f m → S.Mean g m' → (∀ᶠ p in cofinite, p.Prime → f p ≤ g p) → m ≤ m'
  obtuse : ∀ {X : Type} {T : ℕ → Finset X} {c : X → ℝ} {w : ℕ → X → ℝ} {u : ℕ → ℝ} {A B m : ℝ} {I : Set ℕ}, I.Infinite →
    S.MeanLE (fun p => ∑ z ∈ T p, c z ^ 2) A → (∀ j k, S.MeanLE (fun p => ∑ z ∈ T p, w j z * w k z) (if j = k then B else 0)) →
    (∀ k ∈ I, S.Mean (fun p => u p + ∑ z ∈ T p, c z * w k z) m) → S.Mean u m

structure Over (F : Type) [Field F] [NumberField F] : Prop where
  prime : ∀ v : Place F, (S.char v).Prime
  char_mem : ∀ v : Place F, (S.char v : 𝓞 F) ∈ v.asIdeal
  mem_above : ∀ {v : Place F} {p}, v ∈ S.above F p ↔ S.char v = p
  card_le : ∀ p, (S.degreeOne F p).card ≤ Module.finrank ℚ F
  mean_card : S.Mean (fun p => (S.degreeOne F p).card) 1
  frequently : ∃ᶠ v : Place F in cofinite, residueDegree v = 1
  sum_induced : ∀ (Z : System F) (v : Place ℚ) (i : ℕ),
    ((induced Z v).map (· ^ i)).sum = ∑ u ∈ S.above F (S.char v), residueDegree u * powerSum (residueDegree u) (Z u) i
  reciprocity : ∀ {Z : System F} {Y m}, S.Inner (traces Z) (traces (restriction F Y)) m ↔ S.Inner (traces (induced Z)) (traces Y) m
  mono : ∀ {bad bad'} {Z : System F}, S.Automorphic bad Z → bad ⊆ bad' → S.Automorphic bad' Z
  congr : ∀ {bad} {Z Z' : System F}, S.Automorphic bad Z → (∀ v, S.char v ∉ bad → Z v = Z' v) → S.Automorphic bad Z'
  bound : ∀ {bad} {Z : System F}, S.Automorphic bad Z → ∃ C, ∀ v, ‖traces Z v‖ ≤ C
  unit : ∀ {bad} {Z : System F}, S.Automorphic bad Z → ∀ v, S.char v ∉ bad → Z v ≠ 0 ∧ ∀ z ∈ Z v, ‖z‖ = 1
  parts : ∀ {bad} {Z : System F}, S.Automorphic bad Z → ∃ (ι : Type) (_ : Fintype ι) (Y : ι → System F),
    (∀ i, S.Cuspidal bad (Y i) ∧ S.Automorphic bad (Y i) ∧ S.Inner (traces (Y i)) (traces (Y i)) 1) ∧ ∀ v, S.char v ∉ bad → Z v = ∑ i, Y i v
  one : S.Automorphic ∅ fun _ : Place F => {1}
  mul : ∀ {bad} {Z Z' : System F}, S.Automorphic bad Z → S.Automorphic bad Z' → S.Automorphic bad (product Z Z')
  induce : ∀ {bad} {Z : System F}, S.Automorphic bad Z → ramifiedPrimes F ⊆ bad → S.Automorphic bad (induced Z)
  restrict : ∀ {bad} {Y : System ℚ}, S.Automorphic bad Y → S.Automorphic bad (restriction F Y)
  change : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] {bad} {Z : System F}, S.Automorphic bad Z → S.Automorphic bad (baseChange K Z)
  permute : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], S.Automorphic (ramifiedPrimes K) (permutation F K)
  exists_inner : ∀ {bad bad'} {Z Z' : System F}, S.Automorphic bad Z → S.Automorphic bad' Z' → ∃ m : ℕ, S.Inner (traces Z) (traces Z') m
  one_le : ∀ {bad} {Z : System F} {m}, S.Automorphic bad Z → S.Inner (traces Z) (traces Z) m → 1 ≤ m
  apply_eq : ∀ {bad} {Z Z' : System F} {a b c v}, S.Automorphic bad Z → S.Automorphic bad Z' → S.Inner (traces Z) (traces Z) a →
    S.Inner (traces Z') (traces Z') b → S.Inner (traces Z) (traces Z') c → a + b ≤ 2 * c → S.char v ∉ bad → Z v = Z' v
  cuspidal_induction : ∀ {bad} {Z : System F} {u : Place F}, S.Automorphic bad Z → ramifiedPrimes F ⊆ bad → S.Inner (traces Z) (traces Z) 1 →
    S.char u ∉ bad → residueDegree u = 1 → (∀ v : Place F, S.char v = S.char u → (1 ∈ Z v ↔ v = u)) →
    S.Inner (traces (induced Z)) (traces (induced Z)) 1

structure Laws : Prop where
  means : S.Means
  field : ∀ (F : Type) [Field F] [NumberField F], S.Over F

def HasInducedChanges {F : Type} [Field F] [NumberField F] (bad : Finset ℕ) (Z : System F) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], S.Automorphic (bad ∪ ramifiedPrimes K) (induced (baseChange K Z))

end Setting

end ReciprocityAllWeights
