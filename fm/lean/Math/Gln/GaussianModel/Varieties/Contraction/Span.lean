import Gln.GaussianModel.Varieties.Fibre.Composite.Span
import Gln.GaussianModel.Varieties.Contraction.CompositeProblem
import Gln.GaussianModel.Varieties.CycleClasses.Main
import Gln.GaussianModel.Varieties.Transfer.Defs
import Gln.GaussianModel.Varieties.WeilCohomology.EllipticCurve

noncomputable section
namespace GaussianVarieties.Contract
open Filter RamanujanBound GaussianCohomology GaussianFoundations.Laurent GaussianVarieties.Fibre.Generic

variable {A F R α β : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]
  [Fintype α] [Fintype β] {S S' : Blocks} (Z : Variety A) [Embedded Z (Weil.curve.blocks false)] [Jets.Base Z] (γ : Germs F R)

variable {Z γ} in
theorem Chain.isCycle_comp {tw c} (B : Chain Z 1 tw c) {ψ : Problem (S.prod _) F α} {φ : Problem (.prod _ S') F β} (h : γ.IsCycle ψ) (k : γ.IsCycle φ) :
    ∀ᶠ d : ℕ × ℕ in atTop, γ.IsCycle (B.comp d.1 d.2 (ψ.map Marked.evens) (φ.map Marked.odds)) := by
  have L {S α} (W : Problem S F α) (g) : (W.map (copyAlong g)).LiesOn (.range g) := Set.forall_mem_image.2 fun _ _ _ => lies_copyAlong ..
  exact eventually_isCycle B γ (fun _ => rfl) (Germs.IsCycle.outer (h.mono fun a => (γ.defect_along evenSites a).trans) (k.mono fun a => (γ.defect_along oddSites a).trans) apart (L _ _) (L _ _))

variable {Z γ} (S) in
theorem Chain.isCycle_free [IsHard (lin R)] [AlgClosed R] {tw c} (B : Chain Z 1 tw c) {φ : Problem (.prod _ S') F β} (k : γ.IsCycle φ) :
    ∀ᶠ d : ℕ × ℕ in atTop, γ.IsCycle (S := S') (Prod.map (fun m k => m (.inr k)) id '' B.comp d.1 d.2 (∅ : Problem (S.prod _) F Unit) φ) := by
  let P : Blocks := ⟨Empty.elim, Empty.elim⟩
  let σ : S'.Iso (P.prod S') := ⟨(Equiv.emptySum Empty _).symm, fun _ => rfl, fun _ => rfl⟩
  refine (eventually_isCycle B γ (fun _ => rfl) ((show γ.IsCycle (∅ : Problem (P.prod _) F Unit) from Set.image_empty _ ▸ (γ.cutsOut_empty (Blocks.var _ Qbar)).isCycle).outer k
    (Set.empty_disjoint .univ) nofun fun _ _ _ => OpField.lies _)).mono fun d h => ?_
  have {S : Blocks} (f : (S.prod S').Mark → S'.Mark) (W : Set ((_ × (Unit × β → F)) × Set (B.Middle d.1 d.2 → Qbar))) : Prod.map f id '' sliced W = _ := image_sliced f (.id ..) W
  convert h.reindex σ using 1
  refine (this ..).trans (.trans (congrArg sliced ?_) (this ..).symm)
  simp only [Set.image2_empty_left, Set.empty_union, Set.image_union, Set.image_image2, ← Set.range_comp]; rfl

variable [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasModels]

theorem exists_chain_span [Module.Flat A Qbar] [Nonempty S.ι] (mov : ∀ k, S.moving k) (mov' : ∀ k, S'.moving k) (X : Variety Qbar) [Embedded X S] (X' : Variety Qbar) [Embedded X' S'] :
    ∃ (J : Type) (_ : Fintype J) (tw : J → ℕ → ℤ) (c : J → ℕ) (B : ∀ j, Chain Z 1 (tw j) (c j)) (α β : J → Type) (_ : ∀ j, Fintype (α j)) (_ : ∀ j, Fintype (β j))
      (ψ : ∀ j, Problem (S.prod _) F (α j)) (φ : ∀ j, Problem (.prod _ S') F (β j)), (∀ j, γ.IsCycle (ψ j) ∧ γ.IsCycle (φ j)) ∧
      ∀ᶠ d in atTop, Submodule.span ℝ (.range fun j => γ.cl (X.prod X') ((B j).comp d d ((ψ j).map Marked.evens) ((φ j).map Marked.odds))) = ⊤ :=
  have : Weil.Obj.Moving ⟨X⟩ := ⟨mov⟩; have : Weil.Obj.Moving ⟨X'⟩ := ⟨mov'⟩
  have ⟨J, f, L, h⟩ := exists_links Z γ ⟨X⟩ ⟨X'⟩
  ⟨J, f, _, _, (L · |>.B), _, _, (L · |>.left), (L · |>.right), (L · |>.ψ), (L · |>.φ), (L · |>.cycle), h⟩

end GaussianVarieties.Contract
