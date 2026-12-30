import Gln.Results.AllFields.AbelianVarieties.Steps
import Gln.Results.AllFields.AbelianVarieties.GaloisInertiaInExtensions
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.Main

set_option autoImplicit false

open NumberField Filter Topology

namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.AbelianCuspForms (AbelianVariety Tate IsInertiaAt)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)

namespace Red
variable {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety F} (T : Tate ℓ A) {v : MainClauses.AbelianCuspForms.Place F} (hv : (ℓ : 𝓞 F) ∉ v.asIdeal)
include hv

theorem good_iff : GoodReductionAt A v ↔ ∀ σ, IsInertiaAt v σ → T.ρ σ = 1 :=
  ((AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂.result F A v).tate ℓ _ _ (MainClauses.AbelianCuspForms.TateModuleCoordinates.toModule T) hv).trans (forall₂_congr fun σ _ =>
    (map_eq_one_iff _ (Matrix.toLinAlgEquiv' (R := ℚ_[ℓ]) (n := Fin T.N)).injective (x := (T.ρ σ).val)).trans Units.val_eq_one)

theorem potentiallyGood_iff : PotentiallyGoodAt A v ↔ ∀ᶠ σ in 𝓝 1, IsInertiaAt v σ → T.ρ σ = 1 := by
  have off {L : Type} [Field L] [Algebra F L] {w : Ideal (𝓞 L)} (hw : w.LiesOver v.asIdeal) : (ℓ : 𝓞 L) ∉ w := fun m =>
    hv ((w.mem_of_liesOver v.asIdeal _).2 (by rwa [map_natCast]))
  refine ⟨fun ⟨L, _, _, _, B, pr, w, hb, hw, good⟩ => ?_, fun near => ?_⟩
  · obtain ⟨J, θ, h⟩ := exists_extends (IsAlgClosed.lift : L →ₐ[F] AlgebraicClosure F)
    obtain ⟨S, e⟩ := h.exists_tate hb T
    exact h.eventually hw T.ρ fun g i => (e g).1 ((good_iff S (off hw)).1 good g i)
  · obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff F _ _).1 near
    have nf : NumberField E := .of_module_finite F E
    obtain ⟨J, θ, h⟩ := exists_extends E.val
    obtain ⟨B, pr, hb, -⟩ := MainClauses.AbelianCuspForms.base_change.1 F E (algebraMap F E) A.X
    obtain ⟨S, e⟩ := h.exists_tate hb T
    obtain ⟨w, max, hw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
    refine ⟨E, _, nf, _, B, pr, ⟨w, max.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot w⟩, hb, hw, (good_iff S (off hw)).2 fun g i => (e g).2
      (hE ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a m => ?_) (h.isInertiaAt hw i))⟩
    rw [show a = J (algebraMap E _ ⟨a, m⟩) from (h.base ⟨a, m⟩).symm, h.act, g.commutes]

end Red

theorem st_reduction : St_reduction := by
  rintro F _ _ A ℓ _ _ ρ ⟨T, rfl, eq⟩ v hv
  have one : (1 : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have eq' (σ) : (ρ σ).val = (T.ρ σ).val.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := eq σ
  have e (σ) : ρ σ = 1 ↔ T.ρ σ = 1 := ⟨fun h => Units.ext (Matrix.map_injective (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective
    ((eq' σ).symm.trans ((congrArg Units.val h).trans one.symm))), fun h => Units.ext (by rw [eq', h]; exact one)⟩
  simp only [e]
  exact ⟨Red.good_iff T hv, Red.potentiallyGood_iff T hv⟩

end MainClauses.ArithmeticGeometry.AbelGeometry
