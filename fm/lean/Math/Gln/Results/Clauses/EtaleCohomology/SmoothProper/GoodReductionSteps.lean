import Gln.Results.Clauses.EtaleCohomology.SmoothProper.GoodReductionStatement
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Main

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

def ProperBaseChangeAffine : Prop := ∀ (Λ : Type) [CommRing Λ] (n : ℕ) [EtaleCohomologyTheory.Tor Λ n] (R : Type) [CommRing R], IsUnit (n : R) →
  ∀ {X : Scheme.{0}} (f : X ⟶ EtaleCohomologyTheory.Sp R), IsProper f → EtaleCohomologyTheory.UniversalPushforwardBaseChange Λ f

def IsUnramifiedAway {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (i : ℕ) (v : HeightOneSpectrum (𝓞 k)) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → (ℓ : 𝓞 k) ∉ v.asIdeal →
    ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ σ ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/k), ρ σ = 1

def St_Inertia : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (d i v), HasGoodReduction d f v → IsUnramifiedAway f i v

def St_Shrink : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (i b A U D m), HasBettiNumber CharactersWithLocalConditions.Qb f i b →
  IsLFunctionOfCohomology f (b := b) i A U D m → IsLFunctionOutside (IsUnramifiedAway f i) f i A U D m

theorem goodReduction_of (inertia : St_Inertia) (shrink : St_Shrink) (main : HasseWeilSerre) : GoodReduction := by
  intro k _ X f d hf i
  obtain ⟨b, betti, zero, A, U, D, m, h⟩ := main k X f d hf i
  obtain ⟨S, P, bad, rest⟩ := shrink k f i b A U D m betti h
  exact ⟨b, betti, zero, A, U, D, m, S, P, fun v hv g => bad v hv (inertia k f d i v g), rest⟩

end MainClauses.ArithmeticGeometry.Proper
