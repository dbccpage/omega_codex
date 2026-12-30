import Gln.Results.AllFields.Rationality.Statement
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Statement
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings

set_option autoImplicit false

open NumberField Filter
open scoped TensorProduct Classical

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
open WeilDeligneTheory (Pt ptV)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp IsAutC rationalityField IsIsomorphicRep FiniteAdelicGLAwayFrom)
open AutomorphicTensorProduct (Pl)
open LocalLanglandsTheory.ConjugatesUnderAutComplex (IsDefinedOver recTateNormalised IsConjParameter)

def St_exists : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (n : ℕ), 0 < n →
  (∀ σ : ∀ v : Pl F, Rp (GLv (Fin n) v), (∀ v, (σ v).Good) → (∀ᶠ v in cofinite, (σ v).Sph) → ∃ ρ, Factors ρ σ) ∧
  ∀ (Q : Cusp F (Fin n)) ρ, Q.IsFin ρ → Factors ρ Q.loc
def St_coefficient : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (n : ℕ) (σ : ∀ v : Pl F, Rp (GLv (Fin n) v)) (ρ : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ n))
  (y : ∀ v, (σ v).Y) (l : ∀ v, (σ v).Y →ₗ[ℂ] ℂ), 0 < n → (∀ v, (σ v).Good) → Factors ρ σ → (∀ v, l v (y v) = 1) →
  (∀ᶠ v in cofinite, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), (σ v).π k (y v) = y v ∧ ∀ z, l v ((σ v).π k z) = l v z) →
  ∃ (Y : ρ.Y) (L : ρ.Y →ₗ[ℂ] ℂ), L Y = 1 ∧ ∀ g, L (ρ.π g Y) = ∏ᶠ v, l v ((σ v).π (LocalLanglandsTheory.ConjugatesUnderAutComplex.FinPart.pr v g) (y v))
def St_product : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (n : ℕ) (σ : ∀ v : Pl F, Rp (GLv (Fin n) v)) (ρ : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ n)), 0 < n →
  (∀ v, (σ v).Good) → (∀ᶠ v in cofinite, (σ v).Sph) → Factors ρ σ →
  (∀ γ σ' ρ', (∀ v, IsAutC γ (σ v) (σ' v)) → (Factors ρ' σ' ↔ IsAutC γ ρ ρ')) ∧
  (∀ σ' : ∀ v : Pl F, Rp (GLv (Fin n) v), (∀ v, (σ' v).Good) → Factors ρ σ' → ∀ v, IsIsomorphicRep (σ v) (σ' v)) ∧
  ∀ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E → (∀ v, rationalityField (σ v) ≤ E ∧ IsDefinedOver (σ v) (rationalityField (σ v))) → IsDefinedOver ρ E

def IsEmbedding {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] (P : Submodule ℂ (H → X)) (ρ : Rp H) (T : ρ.Y →ₗ[ℂ] (H → X)) : Prop :=
  Function.Injective T ∧ (∀ y, T y ∈ P) ∧ ∀ g y, T (ρ.π g y) = SymplecticTransfer.rt g (T y)
def St_socle : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good → SymplecticTransfer.Admis ρ.π ∧
  ∃ (β : SymplecticTransfer.Blocks n) (τ : ∀ i, Rp (GLv (β.B i) x.v)) (e : Fin β.r → ℝ) (T : ρ.Y →ₗ[ℂ] _),
    (∀ i, (τ i).Good ∧ AutomorphicRepresentationsGL.Generic (AutomorphicRepresentationsGL.reindexToFin (τ i)) (WeilDeligneTheory.psi x) ∧ AutomorphicRepresentationsGL.rec' x _ (τ i) = Multiset.filter (fun a : WeilDeligneTheory.IrrF x × ℝ => a.2 = e i) (AutomorphicRepresentationsGL.rec' x _ ρ)) ∧
    IsEmbedding (AutomorphicComparison.ParabolicInducedSpace β τ 0) ρ T ∧ ∀ T', IsEmbedding (AutomorphicComparison.ParabolicInducedSpace β τ 0) ρ T' → T'.range = T.range
def St_model : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good →
  (∀ γ, IsAutC γ ρ ρ → ∀ t : ℝ, IsConjParameter (x := x) γ (Multiset.filter (fun a : WeilDeligneTheory.IrrF x × ℝ => a.2 = t) (recTateNormalised x ρ)) (Multiset.filter (fun a : WeilDeligneTheory.IrrF x × ℝ => a.2 = t) (recTateNormalised x ρ))) →
  IsDefinedOver ρ (rationalityField ρ)
def St_choices : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (A : AutomorphicTensorProduct.Isob F), A ≠ 0 → Choices A

end SectionsAndComplements.Close.RationalityOfParameters
