import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.WeilRestriction
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GaloisDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.QuasiCompactSeparatedFaithfullyFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.PullbackOfDescentDatum
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianPointedMorphismIsHomomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianAbelianSchemeFaithfullyFlatDescent

noncomputable section
namespace AbelianMotives.ClassicalResults₂.WeilRes
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj ShtukaTheory.Abelian NeronModelInfra GoodReductionJacobian

theorem smooth_hom {K : Type} [Field K] (A : AbelianVariety K) : Smooth A.X.hom :=
  @smooth_of_grpObj K _ _ A.X.hom _ A.group _

theorem bundle {K : Type} [Field K] (A : AbelianVariety K) : AbelianSchemePropertyBundle K A.X.hom :=
  have := smooth_hom A
  MainClauses.AbelianCuspForms.bundle_of A.X

theorem isMonHom_of_origin {K : Type} [Field K] (A B : AbelianVariety K) (φ : A.X ⟶ B.X)
    (h : origin A ≫ φ.left = origin B) : IsMonHom φ :=
  ((MainClauses.AbelianCuspForms.law_spec K A.X).2.2 B.X φ).2 fun t x y =>
    (bundle A).schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one (bundle B) (MainClauses.AbelianCuspForms.law A.X)
      (MainClauses.AbelianCuspForms.law B.X) (MainClauses.AbelianCuspForms.homAsPoint φ) (Subtype.ext h) t x y

theorem isAdditive_of_origin {K L : Type} [Field K] [Field L] (u : K →+* L) (Y : AbelianVariety L)
    (B : AbelianVariety K) (q : Y.X.left ⟶ B.X.left) (w : q ≫ B.X.hom = Y.X.hom ≫ spec u)
    (h : origin Y ≫ q = spec u ≫ origin B) : IsAdditive Y B q := by
  obtain ⟨G, hG⟩ := MainClauses.AbelianCuspForms.exists_baseChange u B.X
  have h₁ : IsProper (Over.mk (pullback.snd B.X.hom (spec u))).hom :=
    inferInstanceAs (IsProper (pullback.snd B.X.hom (spec u)))
  have h₂ : GeometricallyIntegral (Over.mk (pullback.snd B.X.hom (spec u))).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd B.X.hom (spec u)))
  let Z : AbelianVariety L := @AbelianVariety.mk L _ (Over.mk (pullback.snd B.X.hom (spec u))) G h₁ h₂
  obtain ⟨φ, hφ⟩ := hG.exists_up Y.X q w
  have e : (1 : Over.mk (𝟙 (Spec (.of L))) ⟶ Y.X) ≫ φ = 1 := hG.hom_ext <| by
    have := hG.one_left (Over.mk (𝟙 (Spec (.of L)))) (Over.mk (𝟙 (Spec (.of K)))) (spec u)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    refine Eq.trans ?_ this
    refine Eq.trans ?_ h
    exact (Category.assoc _ _ _).trans (congrArg (origin Y ≫ ·) hφ)
  have hm : IsMonHom φ := isMonHom_of_origin Y Z φ (congrArg (·.left) e)
  intro T t s x y x' y' hx hy
  have hs : 𝟙 T ≫ s = t ≫ spec u := by
    have a : x'.left ≫ B.X.hom = s := Over.w x'
    have b : x.left ≫ Y.X.hom = t := Over.w x
    rw [Category.id_comp, ← a, ← b, hx]
    exact (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·) w).trans (Category.assoc _ _ _).symm)
  have k : ∀ z : Over.mk t ⟶ Y.X, z.left ≫ q = (z ≫ φ).left ≫ pullback.fst B.X.hom (spec u) := fun z =>
    (congrArg (z.left ≫ ·) hφ).symm.trans (Category.assoc _ _ _).symm
  have := hG.mul_left (Over.mk t) (Over.mk s) (𝟙 T) hs (x ≫ φ) (y ≫ φ) x' y'
    ((Category.id_comp _).trans (hx.trans (k x))) ((Category.id_comp _).trans (hy.trans (k y)))
  rw [← MonObj.mul_comp] at this
  exact (Category.id_comp _).symm.trans (this.trans (k (x * y)).symm)

theorem descend : StDescend := by
  intro K L _ _ _ _ _ Y N ν q hq ho
  have hs : IsSeparated ν := (quasiCompact_and_isSeparated_of_isPullback_of_faithfullyFlat L ν Y.X.hom q hq).2
  have o : origin Y ≫ Y.X.hom = 𝟙 _ := Over.w (1 : Over.mk (𝟙 (Spec (.of L))) ⟶ Y.X)
  obtain ⟨e, he, hν⟩ := MainClauses.AbelianCuspForms.HomomorphismGaloisDescent.descend (K := K) (L := L) (a := 𝟙 _) (a' := 𝟙 _)
    (pr := spec (algebraMap K L)) (IsPullback.of_vert_isIso ⟨by simp⟩) ν (origin Y ≫ q)
    (by rw [Category.assoc, hq.w, reassoc_of% o, Category.comp_id]) fun σ s _ h => by
      rw [Category.comp_id, Category.id_comp] at h
      rw [h]
      exact ho σ
  obtain ⟨M, hM⟩ := RelativeGroupLaw.exists_one_eq_of_abelianSchemePropertyBundle_of_isPullback_of_faithfullyFlat L ν
    ⟨e, hν⟩ Y.X.hom q hq (bundle Y) (MainClauses.AbelianCuspForms.law Y.X) he.symm
  have hN := AbelianSchemePropertyBundle.of_isPullback_of_faithfullyFlat L q hq (bundle Y) M
  let B : AbelianVariety K := @AbelianVariety.mk K _ (Over.mk ν) M.grpObjOverMk hN.proper hN.geometricallyIntegral
  have hB : origin B = e :=
    (congrArg (fun G : RelativeGroupLaw K ν => (G.one (𝟙 _)).1) (MainClauses.AbelianCuspForms.law_grpObjOverMk M)).trans hM
  refine ⟨B, 𝟙 N, ?_⟩
  have : (q ≫ 𝟙 N : Y.X.left ⟶ B.X.left) = q := Category.comp_id q
  refine this.symm ▸ ⟨hq, isAdditive_of_origin (algebraMap K L) Y B q hq.w ?_⟩
  rw [hB]
  exact he.symm

end AbelianMotives.ClassicalResults₂.WeilRes
