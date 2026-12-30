import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.InfinitesimalCharacters
import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.Defs

namespace ReciprocityAllWeights.AdmissibleFields₃
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.InfinitesimalCharacterComparison ReciprocityAllWeights.RankinSelbergTransfers

def Claim : Prop := ∀ (C : Type) [Ops C] [TopologicalSpace C] (c : Fin 2 → C), IsComplex c →
  ∀ (E T : Type) [Ops E] [Ops T] [TopologicalSpace T] (d : Nat) (b : Fin d → E) (ι : E → T) (ε : T), IsAdeles b ι ε →
  (∀ (E₀ T₀ : Type) [Ops E₀] [Ops T₀] [TopologicalSpace T₀] (d₀ : Nat) (b₀ : Fin d₀ → E₀) (ι₀ : E₀ → T₀) (ε₀ : T₀) (σ : E₀ → E), IsAdeles b₀ ι₀ ε₀ →
    (∀ z : E₀, ∃ (M : Nat) (a : Int), nat (M + 1) * z = int a) → IsHom σ → Induction C σ ι₀ ε₀ ι ε ∧ BaseChange C σ ι₀ ε₀ ι ε) →
  ∀ (f : Form C ι) (x : C), IsReal x → Unramified ε f → Algebraic ε (c 1) f x →
  ∀ (Ω : Type) [Ops Ω] (κ : E → Ω) (ℓ : Nat) (A : C → Prop), IsClosure κ → IsAdic ℓ A → HasRep κ ε f ℓ A

end ReciprocityAllWeights.AdmissibleFields₃
