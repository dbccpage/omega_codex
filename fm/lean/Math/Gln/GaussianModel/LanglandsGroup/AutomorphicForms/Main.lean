import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Defs
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers Statement
open GaussianFoundations.Ideles (Place)

variable {L L' : Lin} [World L] [Integers.Large L] [World L'] [Integers.Large L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {E : Type} [Field E]
  [NumberField E] {α : Place E → Multiset ℂ}

theorem CarriesAll.of_represents (h : ∀ (E : Type) [Field E] [NumberField E] (α : Place E → Multiset ℂ), IsObject α → Represents Θ α) : CarriesAll Θ :=
  fun _ _ a E _ _ => ⟨((h E _ (.inr (.inl ⟨1, rfl⟩))).absolute a).1, fun Λ α o => ((h E α o).absolute a).2 Λ⟩

namespace CarriesAll
variable [CountablyMany] (h : CarriesAll Θ)
include h

theorem represents (p : IsTensor α) : Represents Θ α := by
  induction p with
  | object o =>
    obtain ⟨Z, N, a⟩ := CountablyMany.exists_absolute Θ
    obtain ⟨⟨Λ⟩, k⟩ := h a E
    exact ⟨Z, N, Λ, k Λ _ o⟩
  | tensor _ _ a b => exact a.tensor b
  | symmetric m _ a => exact a.symmetric m
  | exterior m _ a => exact a.exterior m
  | sum _ _ a b => exact a.add b
  | dual _ a => exact a.dual

theorem transfer (s : SameGroup Θ' Θ) : CarriesAll Θ' := .of_represents fun _ _ _ _ o => (h.represents (.object o)).transfer s

theorem corollary : TensorProductRiemannHypothesis := fun _ _ _ _ p => (h.represents p).riemann

end CarriesAll

end LanglandsGroupTheory
