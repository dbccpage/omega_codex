import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.CommonBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.Main

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Powers FormsAsCovers.Near Prime.Yoneda
open FormsAsCovers.Cover.ClassField (sqMap)
open OpHom (ofFEmb)
open scoped Grand.Volume
namespace Main
variable {G : Given} (X : Scene G)

theorem eventually_baseHom {p : ∀ C : Choices G, C.base.counted.Atlas → Prop} (h : ∀ C : Choices G, ∃ A : C.base.counted.Atlas, ∀ atlases, p { C with atlases } A) :
    ∀ᶠ C in choices G, ∃ A, p C A ∧ Nonempty (A.model.Hom C.total C.base.pull) := by
  refine eventually_choices.2 fun X => .of_forall fun k => .of_forall fun o => .of_forall fun N => .of_forall fun ε T => .of_forall fun S => .of_forall fun η => .of_forall fun κ K B => ?_
  obtain n | ⟨⟨Z⟩⟩ := isEmpty_or_nonempty (Atlases X)
  · exact .of_forall fun _ => .of_forall fun _ a s => n.elim ⟨_, _, a, s⟩
  obtain ⟨A, h⟩ := h ⟨X, k, o, N, ε, T, η, κ, S, K, B, Z⟩
  exact (X.base.eventually_hom A).mono fun _ ⟨f, _⟩ => .of_forall fun _ a s => ⟨A, h _, ⟨f⟩⟩

theorem Choices.slant (C : Choices G) {A : C.base.counted.Atlas} (f : A.model.Hom C.total C.base.pull) {Φ z z' e} (h : Fibres.Finer.FibreRefinement.Slant A.model Φ z z' e) :
    Fibres.Finer.FibreRefinement.Slant C.top (C.base.pull Φ ∘ C.place 0) (C.base.pull z ∘ C.place 0) (C.base.pull z' ∘ C.place 0) e :=
  ((((((((h.pull f).pull (C.atlases.above.over.hom 0)).pull C.square.toLine).pull (Model.toLine _)).pull (Model.toLine _)).pull (Model.toLine _)).pull (Model.toLine _)).pull
    (Model.toLine _)).pull C.two.line.line.finalBaseChange.toModel

end Main
end FormsAsCovers.Summit
