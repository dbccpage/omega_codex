import Gln.Results.AllFields.ProperMotives.Steps
import Gln.Results.AllFields.ProperMotives.EndomorphismLifts
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Resolution
import Gln.Results.Clauses.Schemes.Modifications.OpenInSmoothProjective
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Complete

open Resolution (IsProjective)

theorem Modify.resolution {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f] (hf : IsProjective f)
    (e : X ⟶ X) [IsIso e] (he : e ≫ f = f) : ∃ (d : ℕ) (Y : Scheme.{0}) (π : Y ⟶ X) (U : X.Opens) (δ : Y ⟶ Y),
      IsIntegral Y ∧ IsVariety d (π ≫ f) ∧ (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ δ ≫ π = π ≫ e := by
  obtain ⟨R, hR, hF, -⟩ := Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds.{0}
  obtain ⟨_, -, iso, -⟩ := hR k X f
  have hx := f.genericPoint_mem_smoothLocus_of_perfectField
  obtain ⟨hY, hp⟩ := Proper.projective_topMap (R k X f) ⟨(inv ((R k X f).topMap ∣_ f.smoothLocus) ⟨_, hx⟩).1⟩ hf
  obtain ⟨d, hd⟩ := Proper.exists_dimension ((R k X f).topMap ≫ f)
  have : SmoothOfRelativeDimension 0 e := inferInstance
  obtain ⟨c⟩ := (hF k X X f f e 0 he).nonemptyPullbackComparison
  exact ⟨d, _, _, _, c.topMap, hY, ⟨hd, hp⟩, ⟨_, hx⟩, iso, c.topMap_isPullback.w⟩

theorem modify : St_Chow → St_Modify := by
  intro chow κ _ _ X f e hX hf he fin
  obtain ⟨X', ρ, U, ε, _, proj, neU, _, lift⟩ := chow κ X f e hX hf he fin
  have : IsProper (ρ ≫ f) := by
    obtain ⟨n, i, _, hi⟩ := proj
    have := Space.isProper κ n
    rw [← hi]
    infer_instance
  have : IsProper ρ := .of_comp ρ f
  have : IsIso ε := (isUnit_iff_isIso (X := X') ε).1 (Lift.isOfFinOrder ρ U neU lift fin).isUnit
  obtain ⟨d, Y, σ, V, δ, _, var, neV, _, lift'⟩ := Modify.resolution (ρ ≫ f) proj ε (Lift.base ρ lift he)
  obtain ⟨y, hU, hV⟩ := nonempty_preirreducible_inter (ρ ⁻¹ᵁ U).2 V.2 (SchemeModifications.nonempty_preimage ρ U neU) neV
  obtain ⟨W, ne, le, le'⟩ := SchemeModifications.Cover.exists_open ρ U V y hU hV
  have iso : IsIso ((σ ≫ ρ) ∣_ W) := by
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (SchemeModifications.Cover.isIso_of_le _ le') (SchemeModifications.Cover.isIso_of_le ρ le)
  have w : δ ≫ σ ≫ ρ = (σ ≫ ρ) ≫ e := Lift.trans σ lift' lift
  rw [← Category.assoc] at var
  generalize σ ≫ ρ = π at var iso w
  have := var.isProper
  have : IsProper π := .of_comp π f
  have := var.1
  refine ⟨d, Y, π, W, δ, ‹_›, var, ne, iso, ‹_›, SchemeModifications.isRelProj var (𝟙 Y) π (Category.id_comp _), ?_, w, Lift.isOfFinOrder π W ne w fin⟩
  rw [Proper.Dimension.smooth _ d var.1 inferInstance, ← Proper.Dimension.opens f W W.2 ne]
  refine (Proper.Dimension.smooth (X := W) (inv (π ∣_ W) ≫ (π ⁻¹ᵁ W).ι ≫ π ≫ f) d ?_ ne.to_subtype).symm
  simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + (0 + d)) (inv (π ∣_ W) ≫ (π ⁻¹ᵁ W).ι ≫ π ≫ f))

end MainClauses.ArithmeticGeometry.Complete
