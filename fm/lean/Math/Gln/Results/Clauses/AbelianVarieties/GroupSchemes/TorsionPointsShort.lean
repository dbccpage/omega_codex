import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullTorsionPointsCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianEqOnPrimePowerTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianTorsionPointUniqueness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianHomogeneousPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianMultiplicativeOfNeZero

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian

theorem torsion_iff {R : Type} [CommRing R] {T X : Over (Spec (.of R))} [GrpObj X] (x : T ⟶ X) (n : ℕ) : (law X).IsTorsionPoint T.hom n (homAsPoint x) ↔ x ^ n = 1 := by
  rw [RelativeGroupLaw.isTorsionPoint_def, ← toPt_pow, ← toPt_one]
  exact toPt_injective.eq_iff

theorem count : St_count := by
  intro K Ω _ _ _ f A g n hg hn
  obtain ⟨hA, hc, -, hd⟩ := to_bundle.1 K A
  let _ := f.toAlgebra
  rw [← (law A.X).natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq hc hA g (hd g hg) Ω n hn, RelativeGroupLaw.AlgPoints.natCard_torsionBy]
  exact Nat.card_congr ((Equiv.ofBijective (homAsPoint : (specAlong f ⟶ A.X) → _) ⟨toPt_injective, toPt_surjective⟩).subtypeEquiv fun y => (torsion_iff y n).symm)

theorem torsion_dense : St_torsion_dense := by
  intro k _ _ A ℓ φ ψ hℓ hk h
  obtain ⟨hA, hc, -, -⟩ := to_bundle.1 k A
  refine toPt_injective (RelativeGroupLaw.eq_of_forall_isTorsionPoint_pow_schemeHomOverComp_eq k A.X.hom (law A.X) hc hA ℓ hℓ hk _ _ fun j x hx => ?_)
  obtain ⟨y, rfl⟩ := toPt_surjective (T := Over.mk (𝟙 (Spec (.of k)))) x
  let w : specAlong (algebraMap k k) ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk (𝟙 _) ((Category.id_comp _).trans (RiemannForm.specMap_algebraMap_self (k := k)).symm)
  have h1 : (w ≫ y) ^ ℓ ^ j = 1 := by rw [← MonObj.comp_pow, (torsion_iff y _).1 hx, MonObj.comp_one]
  have h2 : (𝟙 _ ≫ y.left) ≫ φ.left = (𝟙 _ ≫ y.left) ≫ ψ.left := congrArg (fun z : A.Pt => z.left) (h _ ⟨j, h1⟩)
  rw [Category.id_comp] at h2
  exact Subtype.ext h2

theorem torsion_rigid : St_torsion_rigid := by
  intro R S U _ _ _ _ _ _ f h 𝒜 n hc hn x hx e
  have hs : Spec.map (CommRingCat.ofHom (h.comp f)) = Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom f) := Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom h)
  let w : specAlongRingHom (h.comp f) ⟶ specAlongRingHom f := Over.homMk (Spec.map (CommRingCat.ofHom h)) hs.symm
  have h1 : Spec.map (CommRingCat.ofHom h) ≫ (1 : specAlongRingHom f ⟶ 𝒜.X).left = (1 : specAlongRingHom (h.comp f) ⟶ 𝒜.X).left :=
    congrArg (fun z : specAlongRingHom (h.comp f) ⟶ 𝒜.X => z.left) (MonObj.comp_one w)
  have : PreconnectedSpace (specAlongRingHom f).left := inferInstanceAs (PreconnectedSpace (Spec (.of S)))
  exact toPt_injective ((law 𝒜.X).eq_of_isTorsionPoint_of_comp_eq ((law_spec R 𝒜.X).2.1 hc) n hn (specAlongRingHom f).hom (homAsPoint x) (homAsPoint 1) ((torsion_iff x n).2 hx)
    ((torsion_iff 1 n).2 (one_pow n)) (Z := Spec (.of U)) (Spec.map (CommRingCat.ofHom h)) (e.trans h1.symm))

theorem degree_form : St_degree_form := by
  intro k _ _ A g hg
  obtain ⟨hA, hc, hd, -⟩ := to_bundle.1 k A
  have hm := fun φ : A.X ⟶ A.X => ((law_spec k A.X).2.2 A.X φ).1
  refine ⟨(hd _).trans (law A.X).endDegree_schemeHomOverId, fun β ξ hβ hξ h1 h2 => ?_, fun d α hα => ?_⟩
  · rw [hd] at h1 h2
    rw [hd, hd, hd]
    exact RelativeGroupLaw.endDegree_schemeHomOverComp_eq_mul_of_ne_zero k A.X.hom (law A.X) hc hA g (homAsPoint β) (homAsPoint ξ) (hm β hβ) (hm ξ hξ) h1 h2
  · obtain ⟨Φ, h1, h2⟩ := RelativeGroupLaw.exists_isHomogeneous_eval_eq_endDegree_of_abelianSchemePropertyBundle k A.X.hom (law A.X) hc hA g (fun i => homAsPoint (α i)) fun i => hm _ (hα i)
    refine ⟨Φ, h1, fun c => ?_⟩
    rw [← h2 c, hd]
    let _ := (law A.X).pointCommGroup hc A.X.hom
    let e : (A.X ⟶ A.X) →* SchemeHomOver A.X.hom A.X.hom := MonoidHom.mk' homAsPoint toPt_mul
    have : e (List.ofFn fun i => α i ^ c i).prod = ∏ i, e (α i) ^ c i := by
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
      exact Finset.prod_congr rfl fun i _ => map_zpow e _ _
    exact congrArg (fun z => (((law A.X).endDegree z : ℕ) : ℚ)) this

end MainClauses.AbelianCuspForms
