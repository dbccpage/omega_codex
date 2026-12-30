import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.AutomorphicSystems

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped ComplexConjugate

namespace ReciprocityAllWeights.Setting

variable (S : Setting)

structure Plain (F : Type) [Field F] [NumberField F] : Prop where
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
  exists_inner : ∀ {bad bad'} {Z Z' : System F}, S.Automorphic bad Z → S.Automorphic bad' Z' → ∃ m : ℕ, S.Inner (traces Z) (traces Z') m
  one_le : ∀ {bad} {Z : System F} {m}, S.Automorphic bad Z → S.Inner (traces Z) (traces Z) m → 1 ≤ m
  apply_eq : ∀ {bad} {Z Z' : System F} {a b c v}, S.Automorphic bad Z → S.Automorphic bad Z' → S.Inner (traces Z) (traces Z) a →
    S.Inner (traces Z') (traces Z') b → S.Inner (traces Z) (traces Z') c → a + b ≤ 2 * c → S.char v ∉ bad → Z v = Z' v

variable (𝒜 : ∀ (K : Type) [Field K] [NumberField K], Prop)

structure Within : Prop where
  means : S.Means
  field : ∀ (F : Type) [Field F] [NumberField F], S.Plain F
  quadratic : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], 𝒜 F → Module.finrank F K = 2 → 𝒜 K
  mul : ∀ {F : Type} [Field F] [NumberField F], 𝒜 F → ∀ {bad} {Z Z' : System F},
    S.Automorphic bad Z → S.Automorphic bad Z' → S.Automorphic bad (product Z Z')
  induce : ∀ {F : Type} [Field F] [NumberField F], 𝒜 F → ∀ {bad} {Z : System F},
    S.Automorphic bad Z → ramifiedPrimes F ⊆ bad → S.Automorphic bad (induced Z)
  restrict : ∀ {F : Type} [Field F] [NumberField F], 𝒜 F → ∀ {bad} {Y : System ℚ}, S.Automorphic bad Y → S.Automorphic bad (restriction F Y)
  change : ∀ {F : Type} [Field F] [NumberField F] (K : Type) [Field K] [NumberField K] [Algebra F K], 𝒜 F → 𝒜 K → ∀ {bad} {Z : System F},
    S.Automorphic bad Z → S.Automorphic bad (baseChange K Z)
  permute : ∀ {F : Type} [Field F] [NumberField F] (K : Type) [Field K] [NumberField K] [Algebra F K], 𝒜 F → 𝒜 K →
    S.Automorphic (ramifiedPrimes K) (permutation F K)
  cuspidal_induction : ∀ {F : Type} [Field F] [NumberField F], 𝒜 F → ∀ {bad} {Z : System F} {u : Place F}, S.Automorphic bad Z →
    ramifiedPrimes F ⊆ bad → S.Inner (traces Z) (traces Z) 1 → S.char u ∉ bad → residueDegree u = 1 →
    (∀ v : Place F, S.char v = S.char u → (1 ∈ Z v ↔ v = u)) → S.Inner (traces (induced Z)) (traces (induced Z)) 1

def HasChangesWithin {F : Type} [Field F] [NumberField F] (bad : Finset ℕ) (Z : System F) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], 𝒜 K → S.Automorphic (bad ∪ ramifiedPrimes K) (induced (baseChange K Z))

end ReciprocityAllWeights.Setting
