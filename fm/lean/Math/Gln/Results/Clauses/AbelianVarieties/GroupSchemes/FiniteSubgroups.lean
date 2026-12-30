import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.ClosedSubgroups
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfCharZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianSmoothIdentityComponentPerfectField

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian PGroups

theorem injective_closed : St_injective_closed := by
  intro K _ _ A B φ hφ h
  have hG := (subgroup_law K A).2 B φ hφ
  obtain ⟨M, -⟩ := (subgroup_law K A).1 _ _ hG
  have := hG.1
  have := RelativeGroupLaw.smooth_of_charZero K _ M
  have := isReduced_of_smooth_of_field (pullback.fst φ.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left ≫ A.X.hom)
  exact isClosedImmersion_of_isReduced A B φ hφ h

theorem finite_subgroup (hc : St_count) : St_finite_subgroup := by
  intro k _ _ A ℓ G κ hℓ hk hG hfin
  obtain ⟨M, hM⟩ := (subgroup_law k A).1 G κ hG
  have := hG.1
  obtain ⟨G₀, i, L₀, n, hi, hirr, hn, -, -, -, hdim, hadd, -, S, hS, hcov⟩ :=
    RelativeGroupLaw.exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField k M
  have hsm : Smooth (i ≫ κ ≫ A.X.hom) := SmoothOfRelativeDimension.smooth n _
  have hb : AbelianSchemePropertyBundle k (i ≫ κ ≫ A.X.hom) :=
    { smooth := hsm
      proper := inferInstance
      connectedFibres := fun s => by
        rw [Set.eq_univ_of_forall (s := (i ≫ κ ≫ A.X.hom).base ⁻¹' {s}) fun x => Subsingleton.elim (α := PrimeSpectrum k) _ _]
        exact isConnected_univ
      hasGroupLaw := ⟨L₀⟩ }
  obtain ⟨h₁, h₂, hL⟩ := of_bundle.1 k G₀ _ L₀ hb
  let C : AbelianVariety k := @AbelianVariety.mk k _ (Over.mk (i ≫ κ ≫ A.X.hom)) L₀.grpObjOverMk h₁ h₂
  let _ : GrpObj C.X := C.grp
  let j : C.X ⟶ A.X := Over.homMk (i ≫ κ) (Category.assoc _ _ _)
  have hL' : law C.X = L₀ := hL
  have hj : IsMonHom j := ((law_spec k C.X).2.2 A.X j).2 (by
    rw [hL']
    intro T t x y
    have e : ∀ z : SchemeHomOver t (i ≫ κ ≫ A.X.hom), NeronModelInfra.schemeHomOverComp z (homAsPoint j) =
        NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp z (⟨i, rfl⟩ : SchemeHomOver (i ≫ κ ≫ A.X.hom) (κ ≫ A.X.hom)))
          (⟨κ, rfl⟩ : SchemeHomOver (κ ≫ A.X.hom) A.X.hom) := fun z => Subtype.ext (Category.assoc z.1 i κ).symm
    exact (e _).trans ((congrArg (fun z => NeronModelInfra.schemeHomOverComp z (⟨κ, rfl⟩ : SchemeHomOver (κ ≫ A.X.hom) A.X.hom)) (hadd t x y)).trans
      ((hM t _ _).trans (congrArg₂ ((law A.X).mul t) (e x).symm (e y).symm))))
  have : Mono j.left := inferInstanceAs (Mono (i ≫ κ))
  have hn0 : n = 0 := dim_eq_zero hc j hj ℓ n hℓ hk hn (fun x => ∃ t, t ≫ κ = x.left) (fun y => ⟨y.left ≫ i, Category.assoc _ _ _⟩) hfin
  subst hn0
  have h0 : Finite (SchemeHomOver (𝟙 (Spec (.of k))) (i ≫ κ ≫ A.X.hom)) := finite_points_of_dim_zero _ (by exact_mod_cast hdim)
  have hS' : Finite S := hS
  refine isFinite_of_points _ (Finite.of_surjective (fun p : S × SchemeHomOver (𝟙 (Spec (.of k))) (i ≫ κ ≫ A.X.hom) =>
    M.mul (𝟙 _) p.1.1 (NeronModelInfra.schemeHomOverComp p.2 ⟨i, rfl⟩)) fun x => ?_)
  obtain ⟨s, hs, a, ha⟩ := hcov x
  exact ⟨(⟨s, hs⟩, a), ha.symm⟩

end MainClauses.AbelianCuspForms
