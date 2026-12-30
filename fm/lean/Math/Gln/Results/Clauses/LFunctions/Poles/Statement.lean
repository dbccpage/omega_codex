import Gln.Results.Clauses.GaloisRepresentations.IsobaricSums.Defs
import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.Defs

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob cf)

section
variable {k : Fld} [NumberField k]
def normTwist (z : ℂ) (π : CF k) : CF k := cf (π.f.twAbs z) π.2
def contragredient (π : CF k) : CF k := cf π.f.dual π.2
variable (k) in
def normPower (z : ℂ) : CF k := normTwist z (cf (AutomorphicRepresentationsGL.Hecke.one k).cusp one_pos)
def poles (A : Isob k) : Multiset ℝ := A.bind fun π => if h : ∃ τ : ℝ, π = normPower k (-(τ * I)) then {h.choose} else 0
end

def NormPowers : Prop := ∀ (k : Fld) [NumberField k],
  (∀ (z : ℂ) (π : CF k), (normTwist z π).f.1 = π.f.1.map (AutomorphicRepresentationsGL.mulFn fun g => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ z)) ∧
  (∀ π : CF k, (contragredient π).f.1 = π.f.1.map (LinearMap.funLeft ℂ ℂ AutomorphicRepresentationsGL.adelicOuterInvolution)) ∧
  (∀ z : ℂ, (normPower k z).f.1 = Submodule.span ℂ {fun g => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ z}) ∧
  ∀ τ : ℝ, (normPower k (-(τ * I))).f.Unitary ∧ ∀ A : Isob k, (poles A).count τ = A.count (normPower k (-(τ * I)))

def GrandRiemannWithPoles : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k), AutomorphicTensorProduct.Unit A →
  (∃ C η Λ, LocalLanglandsTheory.Completes (LocalLanglandsTheory.localLFactorInv A) (LocalLanglandsTheory.shifts A) (poles A) C η Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2) ∧
  (∀ μ T C η Λ, LocalLanglandsTheory.Completes (LocalLanglandsTheory.localLFactorInv A) μ T C η Λ → (∀ s, Λ s = 0 → s.re ≠ 1) → T = poles A) ∧
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ (∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → HasProd (fun v => (LocalLanglandsTheory.localLFactorInv A v s)⁻¹) (f s / ((poles A).map fun τ : ℝ => s - 1 - τ * I).prod)

def CuspFormsEntire : Prop := ∀ (k : Fld) [NumberField k] (π : CF k), π.f.Unitary → (∀ τ : ℝ, π ≠ normPower k (-(τ * I))) →
  (∃ C η Λ, LocalLanglandsTheory.Completes (LocalLanglandsTheory.localLFactorInv {π}) (LocalLanglandsTheory.shifts {π}) 0 C η Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2) ∧
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ RankinSelbergTheory.Poly L ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v => (LocalLanglandsTheory.localLFactorInv {π} v s)⁻¹) (L s)

def PolesOfProducts : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → (∃ Y, AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y) ∧
  ∀ Y, AutomorphicTensorProduct.Unit Y → AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y → ∀ τ : ℝ, (poles Y).count τ = (A.map fun π => B.count (normTwist (-(τ * I)) (contragredient π))).sum

def Occurs {G E : Type} [Group G] [Field E] {r : ℕ} (ρ : G →* GL (Fin r) E) (χ : G → E) (m : ℕ) : Prop :=
  ∀ (n : ℕ) (W : ℕ → Submodule E (Fin r → E)), W 0 = ⊥ → W n = ⊤ →
    (∀ i < n, Minimal (fun U => W i < U ∧ ∀ g, ∀ v ∈ U, (ρ g).val *ᵥ v ∈ U) (W (i + 1))) →
    m = Set.ncard {i | i < n ∧ ∀ g, ∀ v ∈ W (i + 1), (ρ g).val *ᵥ v - χ g • v ∈ W i}

def tateCharacter (F : Type) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (j : ℤ) (g : Gal(AlgebraicClosure F/F)) : PadicAlgCl ℓ :=
  algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter (AlgebraicClosure F) ℓ g.toRingEquiv) ^ (-j)

def PolesOfGaloisRepresentations : Prop := ∀ (F : Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (A : Isob F), Continuous ρ → IsLAlgebraic A → Matches σ ρ A →
  (∀ j : ℤ, Occurs ρ (tateCharacter F ℓ j) (A.count (normPower F (-j)))) ∧
  ∀ w : ℤ, ∃ m, poles (A.map (normTwist ((w : ℂ) / 2))) = Multiset.replicate m 0 ∧ (Odd w → m = 0) ∧
    (∀ j : ℤ, w = 2 * j → Occurs ρ (tateCharacter F ℓ j) m) ∧ (∀ n : ℕ, w = n → FontaineMazurTheory.HasTateMultiplicity ρ n m) ∧
    (AutomorphicTensorProduct.Unit (A.map (normTwist ((w : ℂ) / 2))) → ∃ C η Λ, LocalLanglandsTheory.Completes (LocalLanglandsTheory.localLFactorInv (A.map (normTwist ((w : ℂ) / 2))))
      (LocalLanglandsTheory.shifts (A.map (normTwist ((w : ℂ) / 2)))) (Multiset.replicate m 0) C η Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2)

def Poles : Prop := NormPowers ∧ GrandRiemannWithPoles ∧ CuspFormsEntire ∧ PolesOfProducts ∧ PolesOfGaloisRepresentations

end MainClauses.ArithmeticGeometry
