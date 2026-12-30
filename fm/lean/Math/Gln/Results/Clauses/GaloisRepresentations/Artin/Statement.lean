import Gln.Results.Clauses.GaloisRepresentations.Artin.Steps
import Gln.Results.Clauses.LFunctions.Poles.Statement
import Gln.Results.Clauses.LFunctions.SerreFactors.ConductorStatement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Artin
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob)

section
variable {k : Fld} [NumberField k] {n : ℕ} {r : Gal k →* LocalLanglandsTheory.Mat n}

def restriction (h : IsArtin r) (P : Ideal (𝓞 Qb)) : WeilDeligneRep₂ k P ℂ n where
  ρ := r.comp (Subgroup.inclusion ((Subgroup.closure_le _).2 fun _ f => f.1))
  N := 0
  smooth := h.2.imp fun _ f => ⟨f.1, fun _ _ g => f.2 _ g⟩
  nil := .zero
  rel _ := by simp
abbrev atPlace (h : IsArtin r) (v : AutomorphicTensorProduct.Pl k) : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ n := restriction h (ptV k v).P
def IsConjugation (w : RP k) (c : Gal k) : Prop := ∃ e : Qb →+* ℂ, along e 1 k = w.1.embedding ∧ ∀ a, e ((c : GQ) a) = conj (e a)
variable (r) in
def IsSignature (p m : RP k → ℕ) : Prop := ∀ w, (∃ c, IsConjugation w c) ∧ ∀ c, IsConjugation w c →
  Module.finrank ℂ (Module.End.eigenspace (r c).mulVecLin 1) = p w ∧ Module.finrank ℂ (Module.End.eigenspace (r c).mulVecLin (-1)) = m w
def realSignCharacter (e : Bool) : SymmetricPowerDeduction.RI × ℝ := (.inl (e, 0), 0)
def IsArtinType (A : Isob k) : Prop := ∀ π ∈ A, ∀ τ, π.f.inf τ = Multiset.replicate π.rk 0

structure Corresponds (h : IsArtin r) (A : Isob k) : Prop where
  unitary : AutomorphicTensorProduct.Unit A
  finite : ∀ v, finiteParameter (ptV k v) A = (atPlace h v).par
  prime : ∀ P hP, finiteParameter (ptP k inferInstance P hP) A = (restriction h P).par
  real : ∃ p m, IsSignature r p m ∧ ∀ w, realParameter A w = Multiset.replicate (p w) (realSignCharacter false) + Multiset.replicate (m w) (realSignCharacter true)
  complex : ∀ w, complexParameter A w = Multiset.replicate n (0, 0)
end

def Bijection : Prop := ∀ (k : Fld) [NumberField k],
  (∀ A : Isob k, AutomorphicTensorProduct.Unit A → IsArtinType A → ∃ (r : Gal k →* LocalLanglandsTheory.Mat (AutomorphicTensorProduct.rank A)) (h : IsArtin r), Corresponds h A) ∧
  ∀ (n : ℕ) (r : Gal k →* LocalLanglandsTheory.Mat n) (h : IsArtin r), (∃! A, Corresponds h A) ∧ ∀ A, Corresponds h A →
    IsArtinType A ∧ AutomorphicTensorProduct.rank A = n ∧ (A.card = 1 ↔ Irred r) ∧
    (∀ (r' : Gal k →* LocalLanglandsTheory.Mat n) (h' : IsArtin r'), Corresponds h' A ↔ ∃ a : GL (Fin n) ℂ, ∀ g, r g * a.val = a.val * r' g) ∧
    (∀ A', AutomorphicTensorProduct.Unit A' → (∀ᶠ v in cofinite, finiteParameter (ptV k v) A' = (atPlace h v).par) → A' = A) ∧
    ∀ v, localLFactorInv A v = (atPlace h v).InverseLFactor₂ ∧ localEpsilonFactor A v = WeilDeligneRep₂.eps (ptV k v) (atPlace h v) (psi (ptV k v)) ∧
      (AutomorphicTensorProduct.SphI A v → AutomorphicTensorProduct.satI A v = (atPlace h v).Fr.charpoly.roots)

def Unramified : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (r : Gal k →* LocalLanglandsTheory.Mat n) (h : IsArtin r) (A : Isob k), Corresponds h A → (∀ᶠ v in cofinite, AutomorphicTensorProduct.SphI A v) ∧
  ∀ v, (AutomorphicTensorProduct.SphI A v ↔ ∀ g : Gal k, (g : GQ) ∈ LocalInertiaGroup k (ptV k v).P → r g = 1) ∧ (AutomorphicTensorProduct.SphI A v → ∀ π ∈ A, ∃ α, HeckeM (π.f.loc v) α ∧ AutomorphicTensorProduct.sat (π.f.loc v) = ms α)

def Components : Prop := ∀ (k : Fld) [NumberField k] (π : CF k),
  (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, HasRealParameter (jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, HasComplexParameter (jC v) π.f.1 (π.f.parC v)

def ArtinConjectureAndRiemannHypothesis : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (r : Gal k →* LocalLanglandsTheory.Mat n) (h : IsArtin r),
  (∃ (p m : RP k → ℕ) (a : AutomorphicTensorProduct.Pl k → ℕ) (η : ℂ) (Λ : ℂ → ℂ), IsSignature r p m ∧ (Function.support a).Finite ∧ (∀ v, IsArtinExponent (atPlace h v) (a v)) ∧
    ∀ C : ℝ, C = ((discr k).natAbs ^ n * ∏ᶠ v, Ideal.absNorm v.asIdeal ^ a v : ℕ) →
    Completes (fun v => (atPlace h v).InverseLFactor₂) (∑ w, (Multiset.replicate (p w) 0 + Multiset.replicate (m w) 1) + ∑ _w : CP k, n • {0, 1})
      (Multiset.replicate (Module.finrank ℂ (invariants r)) 0) C η Λ ∧ (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
    (∀ᶠ v in cofinite, WeilDeligneRep₂.eps (ptV k v) (atPlace h v) (psi (ptV k v)) = 1) ∧
    ∀ s, η * (C : ℂ) ^ (1 / 2 - s) = (∏ w, I ^ m w) * ∏ᶠ v, WeilDeligneRep₂.eps (ptV k v) (atPlace h v) (psi (ptV k v)) s) ∧
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ (∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → HasProd (fun v => ((atPlace h v).InverseLFactor₂ s)⁻¹) (f s / (s - 1) ^ Module.finrank ℂ (invariants r))

def RootsOfUnity : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k), AutomorphicTensorProduct.Unit A → IsArtinType A → ∃ M : ℕ, 0 < M ∧ ∀ v,
  (AutomorphicTensorProduct.SphI A v → ∀ α ∈ AutomorphicTensorProduct.satI A v, α ^ M = 1) ∧
  ∃ b : Multiset ℂ, (∀ α ∈ b, α ^ M = 1) ∧ ∀ s, localLFactorInv A v s = (b.map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod

def RankTwo : Prop := ∀ (k : Fld) [NumberField k] (π : Cusp k (Fin 2)), π.Unitary → (∀ τ, π.inf τ = {0, 0}) →
  ∃ (r : Gal k →* LocalLanglandsTheory.Mat 2) (h : IsArtin r), Irred r ∧ Corresponds h {AutomorphicTensorProduct.cf π two_pos} ∧ ∀ w c, IsConjugation w c →
    ((r c).det = 1 ∧ ∃ e, π.parR w = {realSignCharacter e, realSignCharacter e}) ∨ ((r c).det = -1 ∧ π.parR w = {realSignCharacter false, realSignCharacter true})

def Correspondence : Prop := IsRecs rec' ∧ LocalConstantsAreDeligne ∧ Components ∧ Bijection ∧ Unramified ∧ ArtinConjectureAndRiemannHypothesis ∧ RootsOfUnity ∧ RankTwo

end MainClauses.ArithmeticGeometry.Artin
