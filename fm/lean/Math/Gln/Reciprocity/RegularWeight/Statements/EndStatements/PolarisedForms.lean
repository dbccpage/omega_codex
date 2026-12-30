import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
open scoped NumberField Pointwise
open DworkFamily.St
namespace RegularReciprocity.St
def PolSat {F : Fld} [NumberField F] {n : ℕ} (φ : RamanujanSelberg.G F n → ℂ) : Prop := ∃ η : AbsGaloisRat → ℂˣ,
  (∀ a ∈ Gal F ⊔ Subgroup.closure {c | IsComplexConjugationElement c}, ∀ b ∈ Gal F ⊔ Subgroup.closure {c | IsComplexConjugationElement c}, η (a * b) = η a * η b) ∧
  (∃ N : Fld, FiniteDimensional ℚ N ∧ F ≤ N ∧ ∀ g ∈ Gal N, η g = 1) ∧ (∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → η c = η c') ∧
  ∀ c, IsComplexConjugationElement c → ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v v' : RamanujanSelberg.Pl F) (a a' : Multiset ℂ) (f : AbsGaloisRat), P.IsMaximal → Off B P →
    v.asIdeal = P.under (𝓞 F) → v'.asIdeal = (c • P).under (𝓞 F) → RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v' φ a' → IsFrob F P f →
    a' = a.map fun z => (η f⁻¹ : ℂ) * z⁻¹
def GaloisRepresentationPolarised (k : Kind) : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => PolSat f.φ →
  ∃ (ρ : Rep p f.n) (μ : _), RegGeom k F μ ρ ∧ IsSemisimpleOver F ρ ∧ Wt ι f.φ e μ ∧ AttachedAlmostEverywhere ι f.φ e ρ
end RegularReciprocity.St
