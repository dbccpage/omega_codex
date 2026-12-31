import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces

open Classicality

noncomputable section
namespace ChangeOfWeight
namespace T

def OpGen : Prop := ∀ {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData F l q U) (m : ℕ)
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (Γ Z : Type) [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {O : Type} [CommRing O] [Algebra O A] {h : ℕ} (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ)
  (x : 𝒬.WeylInvariantLevelRing J n), Eqv c →
  let S : Set (𝒬.WeylInvariantLevelRing J n) := Set.range (𝒬.tW J n ∘ MvPolynomial.C ∘ Ideal.Quotient.mk (J ^ Λ.κ n)) ∪
    Set.range (fun i => 𝒬.tW J n (MvPolynomial.X i)) ∪ {y | ∃ i k, k ≤ m ∧ 𝒬.IsElementarySymmetricInvariant J n i k y}
  ∃ x' ∈ Subring.closure (S ∪ {y | ∃ x ∈ S, x * y = 1}), ∀ (X : ModuleCat.{0} A) (v : ((Pk.𝒟.F n).obj X).V),
    x • v = x' • v
end T
end ChangeOfWeight
