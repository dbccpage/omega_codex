import Gln.Results.AllFields.OpenVarieties.Models
import Gln.Results.Clauses.EtaleCohomology.Mixed.LongExactSequence
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTowers

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (subs hrs longExactSequence_of_openClosedFunctorLaws extLaws towerLimitLaws_holds filt rels)

theorem words (M : St_Move) (C : Mixed.CompactSupport) (F : Type) [Field F] [NumberField F] : Words F := fun ℓ _ i => by
  obtain ⟨k, _, σ, θ, chart⟩ := Move.exists_chart F
  have along {X} (f : X ⟶ Spec (.of F)) (U) : Along θ (cohomology f U ℓ i) (Mixed.relative (Field.toModel f σ) U ℓ i) := M F k σ θ chart X f U ℓ i
  refine ⟨fun X Y γ U V N h a => ⟨fun e => ?_, fun e => e ▸ (subs _).spec γ U V N h⟩,
    fun X f U g => ⟨Move.gal_fst f g, Move.gal_snd f g, (towerLimitLaws_holds filt _ ℓ).act (Move.lawful f U ℓ i) g⟩, fun X f r ρ => ?_,
    fun U X X' f f' j j' _ _ p p' e => ?_⟩
  · exact ((subs ℤ_[ℓ]).mono V _).right_cancellation _ _ (e.trans ((subs _).spec γ U V N h).symm)
  · obtain ⟨top, top'⟩ := (rels subs (hrs subs) (longExactSequence_of_openClosedFunctorLaws subs (hrs subs)) extLaws (towerLimitLaws_holds filt) k ℓ).top (Field.toModel f σ) i
    have all : Along θ (cohomology f ⊤ ℓ i) (Mixed.cohomology (Field.toModel f σ) ℓ i) :=
      ((along f ⊤).trans (η := id) ((towerLimitLaws_holds filt _ ℓ).iso top).1).trans (η := id) top'
    obtain ⟨J, hJ, hθ⟩ := chart
    refine Iff.trans ⟨all.hasMatrix (ρ' := ρ.comp θ.toMonoidHom) fun _ => rfl, ?_⟩ (Field.Geometry.cohomology σ J hJ θ hθ f i ρ).symm
    exact (all.symm θ.apply_symm_apply).hasMatrix fun g => congrArg ρ (θ.apply_symm_apply g).symm
  · have := Field.Geometry.isIso σ
    exact (along f _).iso (along f' _) θ.surjective (C k ℓ i U X X' (Field.toModel f σ) (Field.toModel f' σ) j j' (inferInstanceAs (IsProper (f ≫ spectrumMap₂ σ.toRingHom)))
      (inferInstanceAs (IsProper (f' ≫ spectrumMap₂ σ.toRingHom))) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))))

end MainClauses.ArithmeticGeometry.FiniteType
