import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps
import Gln.Results.Clauses.Schemes.Modifications.ChowResolutionCover
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Dimension

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Resolution MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.SchemeModifications

variable {κ : Type} [Field κ] {X Y O : Scheme.{0}}

theorem isRelProj {f : X ⟶ Spec (.of κ)} {g : Y ⟶ Spec (.of κ)} {d : ℕ} (hg : IsVariety d g) (j : O ⟶ Y) [Mono j] (π : O ⟶ X) [IsProper π] (w : j ≫ g = π ≫ f) :
    IsRelProj f π := by
  have := hg.isProper
  obtain ⟨n, e, _, he⟩ := hg.2
  have : IsProper (pullback.lift π j w.symm ≫ pullback.fst f g) := by rwa [pullback.lift_fst]
  have : IsProper (pullback.lift π j w.symm) := .of_comp _ (pullback.fst f g)
  have : Mono (pullback.lift π j w.symm) := mono_of_mono_fac (pullback.lift_snd π j w.symm)
  have : IsClosedImmersion (pullback.lift π j w.symm) := (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨‹_›, ‹_›⟩
  exact ⟨Y, g, j, w.symm, ⟨n, e, inferInstance, he⟩, inferInstance⟩

theorem isSmall_of_surjective (f : X ⟶ Spec (.of κ)) (π : O ⟶ X) [Surjective π] (T : Set X) (d : ℕ) (h : IsSmall (π ≫ f) (π ⁻¹' T) d) : IsSmall f T d := by
  intro Ω _ _ x hx pre mem
  obtain ⟨z, hz⟩ := (pullback.snd π x).surjective (IsLocalRing.closedPoint Ω)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((pullback π x).fromSpecResidueField z ≫ pullback.snd π x)
  let _ : Algebra κ ((pullback π x).residueField z) := (φ.hom.comp (algebraMap κ Ω)).toAlgebra
  refine (trdeg_le_of_injective ⟨φ.hom, fun _ => rfl⟩ φ.hom.injective).trans_lt
    (h _ ((pullback π x).fromSpecResidueField z ≫ pullback.fst π x) ?_ (inferInstanceAs (IsPreimmersion (_ ≫ _))) ?_)
  · rw [Category.assoc, pullback.condition_assoc, hx, ← Category.assoc, ← hφ]
    exact (Spec.map_comp _ _).symm
  · have e (s) : (pullback.fst π x ≫ π) ((pullback π x).fromSpecResidueField z s) ∈ T := by
      rwa [Scheme.fromSpecResidueField_apply, pullback.condition, Scheme.Hom.comp_apply, hz]
    exact e _

theorem nonempty_preimage (π : Y ⟶ X) (U : X.Opens) [IsIso (π ∣_ U)] (ne : (U : Set X).Nonempty) : ((π ⁻¹ᵁ U : Y.Opens) : Set Y).Nonempty :=
  have ⟨x, hx⟩ := ne
  ⟨_, (inv (π ∣_ U) ⟨x, hx⟩).2⟩

theorem modification (cover : St_cover) (bc : SchemeBaseChangeLaws) : St_Modification := by
  intro κ _ _ X f ⟨_, _, _⟩ hX
  obtain ⟨d, Y, O, g, j, π, W, var, hY, hO, _, w, ne, _, _, iso, last⟩ := cover κ X f
  have := var.1
  have sm : SmoothOfRelativeDimension d (π ≫ f) := by
    rw [← w]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (j ≫ g))
  have small := bc.small _ d _ hO sm (nonempty_preimage π W ne)
  refine ⟨d, Y, O, g, j, π, W, var, hY, hO, ‹_›, w, ne, ⟨isRelProj var j π w, iso, isSmall_of_surjective f π _ d small, small⟩, ?_,
    Proper.Dimension.smooth g d var.1 inferInstance, Proper.Dimension.smooth _ d sm inferInstance, last⟩
  rw [← Proper.Dimension.opens f W W.2 ne]
  refine Proper.Dimension.smooth (X := W) (inv (π ∣_ W) ≫ (π ⁻¹ᵁ W).ι ≫ π ≫ f) d ?_ ne.to_subtype
  simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + (0 + d)) (inv (π ∣_ W) ≫ (π ⁻¹ᵁ W).ι ≫ π ≫ f))

theorem modification' : FlatteningTheory.HeadChowNoeth.{0} → St_Resolution → SchemeBaseChangeLaws → St_Modification := fun chow res bc =>
  modification (st_cover chow res) bc

end MainClauses.ArithmeticGeometry.SchemeModifications
