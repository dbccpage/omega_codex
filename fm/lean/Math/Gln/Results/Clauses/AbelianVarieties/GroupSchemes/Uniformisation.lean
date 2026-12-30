import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ComplexUniformization.JacobianLatticeQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianComplexLinearLift
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ComplexUniformization.PointNeighbourhoodBall

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian

theorem exists_unit_points {R : Type} [CommRing R] (X : Over (Spec (.of R))) [GrpObj X] (t : Spec (.of R) ⟶ Spec (.of R)) (ht : t = 𝟙 _) :
    ∃ c : (Over.mk t ⟶ X) ≃ SchemeHomOver (𝟙 _) X.hom, (∀ x, (c x).1 = x.left) ∧ ∀ x y, c (x * y) = (law X).mul (𝟙 _) (c x) (c y) := by
  subst ht
  exact ⟨Equiv.ofBijective homAsPoint ⟨toPt_injective, toPt_surjective⟩, fun _ => rfl, fun x y => toPt_mul x y⟩

theorem uniformisation : ComplexUniformisation := by
  intro A g hg
  obtain ⟨hA, hc, -, hd⟩ := to_bundle.1 ℂ A
  obtain ⟨Λ, e₀, ⟨b, hb⟩, he, hAN, hCOV⟩ := hA.exists_submodule_pointEquiv_quotient_differentiableOn_appLE (law A.X) hc (hd g hg)
  obtain ⟨c, hc1, hc2⟩ : ∃ c : A.Pt ≃ SchemeHomOver (𝟙 _) A.X.hom, (∀ x, (c x).1 = x.left) ∧ ∀ x y, c (x * y) = (law A.X).mul (𝟙 _) (c x) (c y) :=
    exists_unit_points A.X _ (RiemannForm.specMap_algebraMap_self (k := ℂ))
  let e : Multiplicative (Fin g → ℂ) →* A.Pt := MonoidHom.mk' (fun v => c.symm (e₀.symm (QuotientAddGroup.mk v.toAdd))) fun v w => by
    apply c.injective
    apply e₀.injective
    rw [hc2, he]
    simp
  have hv : ∀ v, e₀ (c (e (.ofAdd v))) = QuotientAddGroup.mk v := fun v => by simp [e]
  have hl : (fun v => (e (.ofAdd v)).left) = fun v : Fin g → ℂ => (e₀.symm (QuotientAddGroup.mk v)).1 := funext fun v => by
    rw [← hc1, ← hv, Equiv.symm_apply_apply]
  refine ⟨b, e, fun y => ?_, fun v => ?_, hl ▸ hAN, fun e' φ hs ha hφ => ?_⟩
  · obtain ⟨v, h⟩ := QuotientAddGroup.mk_surjective (e₀ (c y))
    exact ⟨.ofAdd v, c.injective (e₀.injective ((hv v).trans h))⟩
  · rw [← hb, ← map_one e, ← c.injective.eq_iff, ← e₀.injective.eq_iff, hv, ← ofAdd_zero, hv]
    exact QuotientAddGroup.eq_zero_iff v
  · let a : (Fin g → ℂ) →+ Additive A.Pt := MonoidHom.toAdditiveRight e'
    let Λ' : Submodule ℤ (Fin g → ℂ) := AddSubgroup.toIntSubmodule a.ker
    let q : ((Fin g → ℂ) ⧸ Λ'.toAddSubgroup) ≃+ Additive A.Pt := QuotientAddGroup.quotientKerEquivOfSurjective a hs
    let e₁ : SchemeHomOver (𝟙 _) A.X.hom ≃ ((Fin g → ℂ) ⧸ Λ'.toAddSubgroup) := (c.symm.trans Additive.ofMul).trans q.symm.toEquiv
    have h1 : ∀ v : Fin g → ℂ, e₁.symm (QuotientAddGroup.mk v) = c (e' (.ofAdd v)) := fun v => rfl
    have hl' : (fun v => (e' (.ofAdd v)).left) = fun v : Fin g → ℂ => (e₁.symm (QuotientAddGroup.mk v)).1 := funext fun v => by rw [h1, hc1]
    have he₁ : ∀ P Q, e₁ ((law A.X).mul (𝟙 _) P Q) = e₁ P + e₁ Q := fun P Q => by
      obtain ⟨x, rfl⟩ := c.surjective P
      obtain ⟨y, rfl⟩ := c.surjective Q
      rw [← hc2]
      simp [e₁]
    have hAN₁ : Analytic fun v : Fin g → ℂ => (e₁.symm (QuotientAddGroup.mk v)).1 := hl' ▸ ha
    obtain ⟨T, ⟨-, hT⟩, -⟩ := RelativeGroupLaw.existsUnique_linearMap_forall_pointEquiv_mapPt_eq_of_differentiableOn_appLE (law A.X) (law A.X) Λ' Λ e₁ e₀ ⟨b, hb⟩ he₁ he hAN₁ hAN hCOV
      (exists_finset_forall_pointEquiv_eq_coe_mem_ball_of_differentiableOn_appLE_of_isSeparated Λ e₀ ⟨b, hb⟩ hAN) φ.left (Over.w φ)
      fun P Q => ((law_spec ℂ A.X).2.2 A.X φ).1 hφ _ P Q
    refine ⟨T, fun v => c.injective (e₀.injective ?_)⟩
    rw [hv, ← hT (c (e' (.ofAdd v))) v (by rw [← h1, Equiv.apply_symm_apply])]
    refine congrArg e₀ (Subtype.ext ?_)
    change (c _).1 ≫ φ.left = _
    rw [hc1, hc1]
    rfl

end MainClauses.AbelianCuspForms
