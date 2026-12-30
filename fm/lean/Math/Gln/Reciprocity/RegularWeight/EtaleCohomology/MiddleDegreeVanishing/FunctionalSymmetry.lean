import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Main
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.LocalPurity
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightedFibreSums
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IsolatedPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ShriekUnit
import Gln.Reciprocity.RegularWeight.Schemes.SmoothSchemes.EtaleChart
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.PointsOfSites
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekCalculus
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StalkStatements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.TangentVectors
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.KernelRelation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.NearbyCyclesUnit
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.OperatorCalculus
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.FibreComparison
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.UniqueFactorisations
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.ExtensionByZero
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.IntegralSections
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.FiniteEtaleTrace
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.TransposeWeights
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.CartesianArrows
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.ThomClassTransfer
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.PointwiseWeights
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.ExtensionByZeroPullback
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.OpenPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.OpenRestriction
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.CuttingOverValuationRing
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ProperBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.PurityFactorisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.TowerBaseChange
import Gln.Reciprocity.RegularWeight.Schemes.SmoothSchemes.TorsionFreeChart
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DirectSystems.FiveLemma
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.EndStatementAssembly
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.AffineCharts
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.LocalRestriction
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SymmetryOfGenericFibre
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem side (hS : SpecializationOfFunctional Λ l) (k : ℕ) [Coef Λ l k] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) {ζ : O} (hζ : Prim (l ^ k) ζ) (n : ℕ) {X V : SmallScheme₂} (f : X ⟶ Sp O) (hf : IsProj f)
    (j : V ⟶ X) [IsOpenImmersion j] [SmoothOfRelativeDimension n (j ≫ f)] {J : D Λ X}
    (e : DerivedArrowOver j 0 (done Λ V) J) (he : e.IsExt0) :
    ∃ (Xe Ve : SmallScheme₂) (ie : Xe ⟶ X) (fe : Xe ⟶ Sp K) (_ : IsPullback ie fe f (specMapOfRingHom₂ (algebraMap O K)))
      (je : Ve ⟶ Xe) (jee : Ve ⟶ V) (sqw : IsPullback jee je j ie) (_ : IsOpenImmersion je)
      (Je : D Λ Xe) (ee : DerivedArrowOver je 0 (done Λ Ve) Je) (ae : DerivedArrowOver ie 0 Je J) (te : EtaleHypercohomology Je (2 * n) →ₗ[Λ] Λ),
      ee.IsExt0 ∧ ee.comp ae (je ≫ ie) 0 = (DerivedArrowOver.u jee).comp e (je ≫ ie) 0 (by rw [sqw.w]) ∧
      Norm (l ^ k) (hζ.map (algebraMap O K)) fe ee n te ∧ PerfOn (Set.range je) te ∧
      ∀ ⦃Xs Vs : SmallScheme₂⦄ (is : Xs ⟶ X) (fs : Xs ⟶ Sp (ResidueField O)) (_ : IsPullback is fs f (specMapOfRingHom₂ (residue O)))
        (js : Vs ⟶ Xs) (jse : Vs ⟶ V) (specialOpenSquare : IsPullback jse js j is) [IsOpenImmersion js] ⦃Js : D Λ Xs⦄
        (es : DerivedArrowOver js 0 (done Λ Vs) Js), es.IsExt0 → ∀ (as : DerivedArrowOver is 0 Js J),
        es.comp as (js ≫ is) 0 = (DerivedArrowOver.u jse).comp e (js ≫ is) 0 (by rw [specialOpenSquare.w]) →
        ∀ ts : EtaleHypercohomology Js (2 * n) →ₗ[Λ] Λ, Norm (l ^ k) (hζ.map (residue O)) fs es n ts →
        ∀ w : EtaleHypercohomology J (2 * n), ts (as.act w (2 * n)) = te (ae.act w (2 * n)) := by
  have : IsAlgClosed K := Trait.cl O
  have sqe := IsPullback.of_hasPullback f (specMapOfRingHom₂ (algebraMap O K))
  have sqw := IsPullback.of_hasPullback j (pullback.fst f (specMapOfRingHom₂ (algebraMap O K)))
  have hfe : IsProj (pullback.snd f (specMapOfRingHom₂ (algebraMap O K))) := hf.bc _ sqe
  have : IsProper (pullback.snd f (specMapOfRingHom₂ (algebraMap O K))) := hfe.isProper
  have hu : IsUnit (((l ^ k : ℕ)) : K) := by
    rw [Nat.cast_pow]
    have h1 : IsUnit (l : K) := by simpa using hl.map (algebraMap O K)
    exact h1.pow k
  have hpbc : UniversalPushforwardBaseChange Λ (pullback.snd f (specMapOfRingHom₂ (algebraMap O K))) := properBaseChange_of_isProj (n := l ^ k) hu hfe
  have : SmoothOfRelativeDimension n
      (pullback.snd j (pullback.fst f (specMapOfRingHom₂ (algebraMap O K))) ≫ pullback.snd f (specMapOfRingHom₂ (algebraMap O K))) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback (sqw.paste_vert sqe)
      (inferInstanceAs (SmoothOfRelativeDimension n (j ≫ f)))
  obtain ⟨Je, ee, hee, -, -⟩ := exists_isExt0 (pullback.snd j (pullback.fst f (specMapOfRingHom₂ (algebraMap O K)))) (done Λ _)
  obtain ⟨ae, hae, -⟩ := he.bij sqw.flip ee hee.1 0 (DerivedArrowOver.u (pullback.fst j (pullback.fst f (specMapOfRingHom₂ (algebraMap O K)))))
  obtain ⟨te, hP, hN⟩ := exists_perfOn_norm_of_smooth (hζ.map (algebraMap O K)) (d := n) hpbc hee
  refine ⟨_, _, _, _, sqe, _, _, sqw, inferInstance, Je, ee, ae, te, hee, hae, hN, hP, ?_⟩
  intro Xs Vs is fs sqs js jse specialOpenSquare _ Js es hes as has ts hts w
  exact hS k O K hl hζ n f hf j is fs sqs _ _ sqe js jse specialOpenSquare _ _ sqw e es ee he hes hee as ae has hae ts te hts hN hP w

variable (Λ l) in
def SymGen : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (V V' : A.M.Opens) [SmoothOfRelativeDimension n (V.ι ≫ A.f)] [SmoothOfRelativeDimension n (V'.ι ≫ A.f)],
  A.HasProperBaseChange Λ → IsAffineOpen V → IsAffineOpen V' → ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V') {ζ : O} (hζ : Prim (l ^ k) ζ)
  ⦃Xe Ve : SmallScheme₂⦄ (ie : Xe ⟶ L.X) (fe : Xe ⟶ Sp K) (_ : IsPullback ie fe L.f (specMapOfRingHom₂ (algebraMap O K)))
  (je : Ve ⟶ Xe) (jee : Ve ⟶ V.toScheme) (sqw : IsPullback jee je L.j ie) [IsOpenImmersion je]
  ⦃Xe' Ve' : SmallScheme₂⦄ (ie' : Xe' ⟶ L.X') (fe' : Xe' ⟶ Sp K) (_ : IsPullback ie' fe' L.f' (specMapOfRingHom₂ (algebraMap O K)))
  (je' : Ve' ⟶ Xe') (jee' : Ve' ⟶ V'.toScheme) (sqw' : IsPullback jee' je' L.j' ie') [IsOpenImmersion je']
  ⦃Je : D Λ Xe⦄ ⦃Je' : D Λ Xe'⦄ (ee : DerivedArrowOver je 0 (done Λ Ve) Je) (ee' : DerivedArrowOver je' 0 (done Λ Ve') Je'), ee.IsExt0 →
  ee'.IsExt0 → ∀ (ae : DerivedArrowOver ie 0 Je L.JV) (ae' : DerivedArrowOver ie' 0 Je' L.JV'),
    ee.comp ae (je ≫ ie) 0 = (DerivedArrowOver.u jee).comp L.eV (je ≫ ie) 0 (by rw [sqw.w]) →
    ee'.comp ae' (je' ≫ ie') 0 = (DerivedArrowOver.u jee').comp L.eV' (je' ≫ ie') 0 (by rw [sqw'.w]) →
  ∀ (te : EtaleHypercohomology Je (2 * n) →ₗ[Λ] Λ) (te' : EtaleHypercohomology Je' (2 * n) →ₗ[Λ] Λ),
    Norm (l ^ k) (hζ.map (algebraMap O K)) fe ee n te → Norm (l ^ k) (hζ.map (algebraMap O K)) fe' ee' n te' →
    PerfOn (Set.range je) te → PerfOn (Set.range je') te' →
  ∀ (w₂ : EtaleHypercohomology L.P (2 * n)) (w₁ : EtaleHypercohomology L.P' (2 * n)), L.φ.act w₂ (2 * n) = L.φ'.act w₁ (2 * n) →
    te (ae.act (L.u.act w₂ (2 * n)) (2 * n)) = te' (ae'.act (L.u'.act w₁ (2 * n)) (2 * n))

theorem symLc_of_gen (hS : SpecializationOfFunctional Λ l) (hG : SymGen Λ l) : SymLc Λ l := by
  intro k _ O K _ _ _ _ _ hl hLift A γ n V V' _ _ hPB hVa hV'a L ζ hζ Xs Vs is fs sqs js jse specialOpenSquare _ Xs' Vs' is' fs' sqs' js'
    specialOpenToSecondOpen secondSpecialOpenSquare _ Js Js' es es' hes hes' as as' has has' ts ts' hts hts' w₂ w₁ hw
  have : SmoothOfRelativeDimension n (L.j ≫ L.f) := by rw [L.hj]; infer_instance
  have : SmoothOfRelativeDimension n (L.j' ≫ L.f') := by rw [L.hj']; infer_instance
  obtain ⟨_, _, ie, fe, sqe, je, jee, sqw, _, _, ee, ae, te, hee, hae, hN, hP, hsp⟩ :=
    side hS k (K := K) hl hζ n L.f L.pf L.j L.eV L.hV
  obtain ⟨_, _, ie', fe', sqe', je', jee', sqw', _, _, ee', ae', te', hee', hae', hN', hP', hsp'⟩ :=
    side hS k (K := K) hl hζ n L.f' L.pf' L.j' L.eV' L.hV'
  rw [hsp is fs sqs js jse specialOpenSquare es hes as has ts hts, hsp' is' fs' sqs' js' specialOpenToSecondOpen secondSpecialOpenSquare es' hes' as' has' ts' hts']
  exact hG k O K hl hLift A γ n V V' hPB hVa hV'a L hζ ie fe sqe je jee sqw ie' fe' sqe' je' jee' sqw' ee ee' hee hee' ae ae'
    hae hae' te te' hN hN' hP hP' w₂ w₁ hw

end SymmetryOfGenericFibre
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericSymmetryCast
open IntegralModel₂ MiddleDegreeVanishing

variable {Λ : Type} [CommRing Λ] {l : ℕ}


theorem aa {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {ef : W ⟶ Y} {J : D Λ W} {K : D Λ X} {L : D Λ Y}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) {N : ℤ} (c : EtaleHypercohomology L N) (h : e ≫ f = ef) :
    α.act (φ.act c N) N = (α.comp φ ef 0 h).act c N :=
  DerivedArrowOver.act_act α φ c h (zero_add N) (zero_add N) (add_zero 0)

theorem castComp {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g₁ g₂ : W ⟶ Y} (h : g₁ = g₂) {J : D Λ W} {K : D Λ X}
    {L : D Λ Y} (a : DerivedArrowOver e 0 J K) (b : DerivedArrowOver f 0 K L) (hg : e ≫ f = g₁) :
    h ▸ (a.comp b g₁ 0 hg) = a.comp b g₂ 0 (hg.trans h) := by
  subst h; rfl

theorem isWtS_transport {X G Γ : SmallScheme₂} {p : G ⟶ X} {jΓ : Γ ⟶ G} {JG : D Λ G} {eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG} {P K : D Λ X}
    {φ : DerivedArrowOver p 0 JG P} {u : DerivedArrowOver (𝟙 X) 0 K P} {Ω : Type} [Field Ω] {x₁ x₂ : Sp Ω ⟶ X} (h : x₁ = x₂)
    {ε₁ : DerivedArrowOver x₁ 0 (done Λ (Sp Ω)) K} {ε₂ : DerivedArrowOver x₂ 0 (done Λ (Sp Ω)) K} (hε : h ▸ ε₁ = ε₂) {m : (Sp Ω ⟶ Γ) → Λ}
    (H : IsStalkWeight jΓ eG φ u x₁ ε₁ m) : IsStalkWeight jΓ eG φ u x₂ ε₂ m := by
  subst h; subst hε; exact H

theorem gen_eq (hK : GenericWeightSymmetry.FieldFunctionalSymmetry Λ l) (hL : WeightUniquenessBaseChange.WtLc Λ l) (hB : WeightUniquenessBaseChange.WeightBaseChange Λ) (hQ : WeightUniquenessBaseChange.QfK)
    (k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hLift : LiftP O K) (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
    (V V' : A.M.Opens) [SmoothOfRelativeDimension n (V.ι ≫ A.f)] [SmoothOfRelativeDimension n (V'.ι ≫ A.f)]
    (hVa : IsAffineOpen V) (hVa' : IsAffineOpen V') (hPB : A.HasProperBaseChange Λ) (L : LocalCompactificationData (Λ := Λ) A γ V V') {ζ : O}
    (hζ : Prim (l ^ k) ζ)
    ⦃Xe Ve : SmallScheme₂⦄ (ie : Xe ⟶ L.X) (fe : Xe ⟶ Sp K) (sqe : IsPullback ie fe L.f (specMapOfRingHom₂ (algebraMap O K)))
    (je : Ve ⟶ Xe) (jee : Ve ⟶ V.toScheme) (sqw : IsPullback jee je L.j ie) [IsOpenImmersion je]
    ⦃Xe' Ve' : SmallScheme₂⦄ (ie' : Xe' ⟶ L.X') (fe' : Xe' ⟶ Sp K) (sqe' : IsPullback ie' fe' L.f' (specMapOfRingHom₂ (algebraMap O K)))
    (je' : Ve' ⟶ Xe') (jee' : Ve' ⟶ V'.toScheme) (sqw' : IsPullback jee' je' L.j' ie') [IsOpenImmersion je']
    ⦃Je : D Λ Xe⦄ ⦃Je' : D Λ Xe'⦄ (ee : DerivedArrowOver je 0 (done Λ Ve) Je) (ee' : DerivedArrowOver je' 0 (done Λ Ve') Je') (hee : ee.IsExt0)
    (hee' : ee'.IsExt0) (ae : DerivedArrowOver ie 0 Je L.JV) (ae' : DerivedArrowOver ie' 0 Je' L.JV')
    (hae : ee.comp ae (je ≫ ie) 0 = (DerivedArrowOver.u jee).comp L.eV (je ≫ ie) 0 (by rw [sqw.w]))
    (hae' : ee'.comp ae' (je' ≫ ie') 0 = (DerivedArrowOver.u jee').comp L.eV' (je' ≫ ie') 0 (by rw [sqw'.w]))
    (te : EtaleHypercohomology Je (2 * n) →ₗ[Λ] Λ) (te' : EtaleHypercohomology Je' (2 * n) →ₗ[Λ] Λ)
    (hN : Norm (l ^ k) (hζ.map (algebraMap O K)) fe ee n te) (hN' : Norm (l ^ k) (hζ.map (algebraMap O K)) fe' ee' n te')
    (hP : PerfOn (Set.range je) te) (hP' : PerfOn (Set.range je') te')
    (w₂ : EtaleHypercohomology L.P (2 * n)) (w₁ : EtaleHypercohomology L.P' (2 * n)) (hw : L.φ.act w₂ (2 * n) = L.φ'.act w₁ (2 * n)) :
    te (ae.act (L.u.act w₂ (2 * n)) (2 * n)) = te' (ae'.act (L.u'.act w₁ (2 * n)) (2 * n)) := by
  have : IsAlgClosed K := Trait.cl O
  obtain ⟨Ge, Γe, gG, p₁e, p₂e, jΓe, hΓ, q₁e, q₂e, sqG, sq₁, sqΓ, _, hpf, h₁, h₂, hq₂, hq₁, rng⟩ :=
    GenericFibreRange.generic_fibre_localData L ie fe sqe je jee sqw ie' fe' sqe' je' jee' sqw'
  have hu : IsUnit (((l ^ k : ℕ)) : K) := by
    rw [Nat.cast_pow]
    have h1 : IsUnit (l : K) := by simpa using hl.map (algebraMap O K)
    exact h1.pow k
  have hfe : IsProj fe := L.pf.bc _ sqe
  have hfe' : IsProj fe' := L.pf'.bc _ sqe'
  have : IsProper fe := hfe.isProper
  have : IsProper fe' := hfe'.isProper
  have hPfe : UniversalPushforwardBaseChange Λ fe := properBaseChange_of_isProj (n := l ^ k) hu hfe
  have hPfe' : UniversalPushforwardBaseChange Λ fe' := properBaseChange_of_isProj (n := l ^ k) hu hfe'
  have : IsProper p₂e := MorphismProperty.of_isPullback (P := @IsProper) sqG inferInstance
  have : IsProper p₁e := MorphismProperty.of_isPullback (P := @IsProper) sq₁ inferInstance
  have hP₂ : UniversalPushforwardBaseChange Λ p₂e := L.pb₂.bc sqG
  have hP₁ : UniversalPushforwardBaseChange Λ p₁e := L.pb₁.bc sq₁
  have : IsAffine V.toScheme := hVa
  have : IsAffine V'.toScheme := hVa'
  have : IsAffineHom ie := MorphismProperty.of_isPullback (P := @IsAffineHom) sqe.flip inferInstance
  have : IsAffineHom ie' := MorphismProperty.of_isPullback (P := @IsAffineHom) sqe'.flip inferInstance
  have : IsAffineHom jee := MorphismProperty.of_isPullback (P := @IsAffineHom) sqw.flip inferInstance
  have : IsAffineHom jee' := MorphismProperty.of_isPullback (P := @IsAffineHom) sqw'.flip inferInstance
  have : IsAffine Ve := isAffine_of_isAffineHom jee
  have : IsAffine Ve' := isAffine_of_isAffineHom jee'
  have : SmoothOfRelativeDimension n (L.j ≫ L.f) := by rw [L.hj]; infer_instance
  have : SmoothOfRelativeDimension n (L.j' ≫ L.f') := by rw [L.hj']; infer_instance
  have : SmoothOfRelativeDimension n (je ≫ fe) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback (sqw.paste_vert sqe) inferInstance
  have : SmoothOfRelativeDimension n (je' ≫ fe') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback (sqw'.paste_vert sqe') inferInstance
  have := EtaleCoverSide.isOpenImmersion_spm_algebraMap (O := O) (K := K)
  have : IsOpenImmersion ie := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqe.flip inferInstance
  have : IsOpenImmersion gG := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqG.flip inferInstance
  have : IsOpenImmersion hΓ := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqΓ.flip inferInstance
  have := EtaleCoverSide.g_op (O := O) (K := K) γ.C
  have := EtaleCoverSide.g_op (O := O) (K := K) A
  have e1 : (γ.Γo V' V).ι ≫ γ.C.f = L.q₂ ≫ L.j ≫ L.f := by
    rw [← γ.o₂, L.hj, ← Category.assoc, ← L.hq₂, Category.assoc]
  have wC : (hΓ ≫ (γ.Γo V' V).ι) ≫ γ.C.f = (jΓe ≫ p₂e ≫ fe) ≫ specMapOfRingHom₂ (algebraMap O K) := by
    simp only [Category.assoc]
    rw [e1, ← reassoc_of% hq₂, reassoc_of% sqw.w, sqe.w, ← reassoc_of% h₂]
  set gC := γ.C.sq.lift _ _ wC
  have hgC : gC ≫ γ.C.g = hΓ ≫ (γ.Γo V' V).ι := γ.C.sq.lift_fst _ _ _
  have hgCf : gC ≫ γ.C.fG = jΓe ≫ p₂e ≫ fe := γ.C.sq.lift_snd _ _ _
  have : IsOpenImmersion gC := by
    have : IsOpenImmersion (gC ≫ γ.C.g) := by rw [hgC]; infer_instance
    exact IsOpenImmersion.of_comp gC γ.C.g
  have hdf : ∀ (d : γ.C.G ⟶ A.G) (c : γ.C.M ⟶ A.M), d ≫ A.g = γ.C.g ≫ c → c ≫ A.f = γ.C.f →
      d ≫ A.fG = γ.C.fG := by
    intro d c hd hc
    rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, ← A.sq.w, reassoc_of% hd, hc, γ.C.sq.w]
  obtain ⟨E₂, r₂, o₂, _, _, _, ho₂⟩ := EtaleCoverSide.eside A γ.C γ.e γ.c₂ γ.d₂ γ.w₂ V L.f L.j L.hj ie fe sqe je jee sqw gC q₂e
    (by rw [reassoc_of% hgC, ← L.hq₂, ← reassoc_of% hq₂]) (by rw [hgCf, reassoc_of% h₂])
    (hdf _ _ γ.w₂ γ.o₂)
  obtain ⟨E₁, r₁, o₁, _, _, _, ho₁⟩ := EtaleCoverSide.eside A γ.C γ.e γ.c₁ γ.d₁ γ.w₁ V' L.f' L.j' L.hj' ie' fe' sqe' je' jee' sqw' gC
    q₁e (by rw [reassoc_of% hgC, ← L.hq₁, ← reassoc_of% hq₁]) (by rw [hgCf, ← hpf, reassoc_of% h₁])
    (hdf _ _ γ.w₁ γ.o₁)
  have : IsSeparated γ.d₂ := by
    have : IsSeparated (γ.d₂ ≫ A.g) := by rw [γ.w₂]; infer_instance
    exact IsSeparated.of_comp γ.d₂ A.g
  have : IsFinite γ.e := IsFinite.of_comp γ.e γ.d₂
  have : Etale (pullback.snd γ.e gC ≫ q₂e) := by rw [← ho₂]; infer_instance
  have : Etale (pullback.snd γ.e gC ≫ q₁e) := by rw [← ho₁]; infer_instance
  have hcG := DerivedArrowOver.cart_isCartesianOfDegree gG L.JG
  obtain ⟨eGe, heGe⟩ := (hcG.bij jΓe (jΓe ≫ gG) rfl 0 0 rfl (done Λ Γe)).2
    ((DerivedArrowOver.u hΓ).comp L.eG (jΓe ≫ gG) 0 sqΓ.w)
  beta_reduce at heGe
  have heGe0 : eGe.IsExt0 := by
    refine ⟨?_, vanOn_derivedEtalePullback sqΓ.flip L.hG.2⟩
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := jΓe ≫ gG) (k := 0) rfl rfl ?_ hcG
    rw [heGe]
    exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cst_isCartesianOfDegree _) L.hG.1 _ _
  have : IsProper L.f := L.pf.isProper
  have : IsProper L.f' := L.pf'.isProper
  have : IsQuasiCompactSeparated L.X := IsQuasiCompactSeparated.of_hom L.f
  have : IsQuasiCompactSeparated L.X' := IsQuasiCompactSeparated.of_hom L.f'
  have : IsQuasiCompactSeparated Xe := IsQuasiCompactSeparated.of_hom fe
  have : IsQuasiCompactSeparated Xe' := IsQuasiCompactSeparated.of_hom fe'
  have hBG : Bdd L.JG := ⟨0, (isGE_and_isLE_of_isExt0 L.hG).1⟩
  have hχ := DerivedArrowOver.cart_isCartesianOfDegree ie L.P
  have hχ' := DerivedArrowOver.cart_isCartesianOfDegree ie' L.P'
  obtain ⟨φe, hbc⟩ := exists_isBC sqG L.φ (DerivedArrowOver.cartesianArrow gG L.JG) (DerivedArrowOver.cartesianArrow ie L.P) hcG hχ
  obtain ⟨φ'e, hbc'⟩ := exists_isBC sq₁ L.φ' (DerivedArrowOver.cartesianArrow gG L.JG) (DerivedArrowOver.cartesianArrow ie' L.P') hcG hχ'
  have hφe : φe.IsPush := (L.pb₂.baseChangeAlong_of_properBaseChange ie) φe L.φ _ _ hbc hBG L.hφ
  have hφ'e : φ'e.IsPush := (L.pb₁.baseChangeAlong_of_properBaseChange ie') φ'e L.φ' _ _ hbc' hBG L.hφ'
  obtain ⟨ue, hue⟩ := (hχ.bij (𝟙 Xe) ie (Category.id_comp ie) 0 0 rfl Je).2 (ae.comp L.u ie 0 (Category.comp_id _))
  obtain ⟨u'e, hu'e⟩ := (hχ'.bij (𝟙 Xe') ie' (Category.id_comp ie') 0 0 rfl Je').2
    (ae'.comp L.u' ie' 0 (Category.comp_id _))
  beta_reduce at hue hu'e
  rw [aa ae L.u w₂ (Category.comp_id ie), ← hue,
    ← aa ue (DerivedArrowOver.cartesianArrow ie L.P) w₂ (Category.id_comp ie),
    aa ae' L.u' w₁ (Category.comp_id ie'), ← hu'e,
    ← aa u'e (DerivedArrowOver.cartesianArrow ie' L.P') w₁ (Category.id_comp ie')]
  have hcls : φe.act ((DerivedArrowOver.cartesianArrow ie L.P).act w₂ (2 * n)) (2 * n) = φ'e.act ((DerivedArrowOver.cartesianArrow ie' L.P').act w₁ (2 * n)) (2 * n) := by
    rw [aa φe (DerivedArrowOver.cartesianArrow ie L.P) w₂ sqG.w.symm, hbc.w,
      aa φ'e (DerivedArrowOver.cartesianArrow ie' L.P') w₁ sq₁.w.symm, hbc'.w,
      ← aa (DerivedArrowOver.cartesianArrow gG L.JG) L.φ w₂ rfl,
      ← aa (DerivedArrowOver.cartesianArrow gG L.JG) L.φ' w₁ rfl, hw]
  let wE := γ.w.comap ⟨_, (pullback.fst γ.e gC).continuous⟩
  refine hK k K (hζ.map (algebraMap O K)) n fe fe' hPfe hPfe' je je' p₁e p₂e hpf hP₁ hP₂ jΓe q₁e q₂e h₁ h₂ rng
    ?_ ?_ (pullback.snd γ.e gC) o₂ o₁ r₂ r₁ ho₂ ho₁ wE ee ee' eGe hee hee' heGe0 φe φ'e hφe hφ'e ue u'e ?_ ?_
    te te' hN hN' hP hP' _ _ hcls
  · intro x hx
    have wx : (x ≫ jee ≫ V.ι) ≫ A.f = 𝟙 _ ≫ specMapOfRingHom₂ (algebraMap O K) := by
      rw [Category.id_comp, Category.assoc, Category.assoc, ← L.hj, reassoc_of% sqw.w, sqe.w, ← Category.assoc,
        ← Category.assoc, Category.assoc x, hx, Category.id_comp]
    set xG := A.sq.lift _ _ wx
    have hT := hQ O K A A γ xG (A.sq.lift_snd _ _ _)
    refine Set.Finite.of_finite_image (f := fun a => a ≫ hΓ ≫ (γ.Γo V' V).ι) (hT.subset ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      show (a ≫ hΓ ≫ (γ.Γo V' V).ι) ≫ γ.c₂ = xG ≫ A.g
      rw [A.sq.lift_fst, Category.assoc, Category.assoc, ← L.hq₂, ← reassoc_of% hq₂]
      rw [Set.mem_ofPred_eq] at ha
      rw [reassoc_of% ha]
    · intro a ha b hb hab
      rw [Set.mem_ofPred_eq] at ha hb
      have h1 : a ≫ hΓ = b ≫ hΓ := (cancel_mono (γ.Γo V' V).ι).1 (by simpa using hab)
      apply sqΓ.hom_ext h1
      apply sqG.hom_ext
      · rw [Category.assoc, Category.assoc, ← sqΓ.w, reassoc_of% h1]
      · rw [Category.assoc, Category.assoc, h₂, reassoc_of% ha, reassoc_of% hb]
  · intro x hx
    have wx : (x ≫ jee' ≫ V'.ι) ≫ A.f = 𝟙 _ ≫ specMapOfRingHom₂ (algebraMap O K) := by
      rw [Category.id_comp, Category.assoc, Category.assoc, ← L.hj', reassoc_of% sqw'.w, sqe'.w, ← Category.assoc,
        ← Category.assoc, Category.assoc x, hx, Category.id_comp]
    set xG := A.sq.lift _ _ wx
    have hT := hQ O K A A γ.flip xG (A.sq.lift_snd _ _ _)
    refine Set.Finite.of_finite_image (f := fun a => a ≫ hΓ ≫ (γ.Γo V' V).ι) (hT.subset ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      show (a ≫ hΓ ≫ (γ.Γo V' V).ι) ≫ γ.c₁ = xG ≫ A.g
      rw [A.sq.lift_fst, Category.assoc, Category.assoc, ← L.hq₁, ← reassoc_of% hq₁]
      rw [Set.mem_ofPred_eq] at ha
      rw [reassoc_of% ha]
    · intro a ha b hb hab
      rw [Set.mem_ofPred_eq] at ha hb
      have h1 : a ≫ hΓ = b ≫ hΓ := (cancel_mono (γ.Γo V' V).ι).1 (by simpa using hab)
      apply sqΓ.hom_ext h1
      apply sq₁.hom_ext
      · rw [Category.assoc, Category.assoc, ← sqΓ.w, reassoc_of% h1]
      · rw [Category.assoc, Category.assoc, h₁, reassoc_of% ha, reassoc_of% hb]
  · intro x hx
    have : Smooth (V.ι ≫ A.f) := SmoothOfRelativeDimension.smooth n _
    have : Smooth (V'.ι ≫ A.f) := SmoothOfRelativeDimension.smooth n _
    have wx : (x ≫ jee ≫ V.ι) ≫ A.f = 𝟙 _ ≫ specMapOfRingHom₂ (algebraMap O K) := by
      rw [Category.id_comp, Category.assoc, Category.assoc, ← L.hj, reassoc_of% sqw.w, sqe.w, ← Category.assoc,
        ← Category.assoc, Category.assoc x, hx, Category.id_comp]
    set xG := A.sq.lift _ _ wx
    have hLc := (hL O K hl hLift A γ V V' hPB L).1 (x ≫ jee) xG (A.sq.lift_snd _ _ _)
      (by rw [A.sq.lift_fst, Category.assoc])
    have hpt : (x ≫ jee) ≫ L.j = (x ≫ je) ≫ ie := by rw [Category.assoc, sqw.w, Category.assoc]
    have hfr : hpt ▸ ((DerivedArrowOver.u (x ≫ jee)).comp L.eV ((x ≫ jee) ≫ L.j) 0) =
        ((DerivedArrowOver.u x).comp ee (x ≫ je) 0).comp ae ((x ≫ je) ≫ ie) 0 := by
      rw [castComp, DerivedArrowOver.comp_assoc (DerivedArrowOver.u x) ee ae rfl rfl rfl (add_zero 0) (add_zero 0) (add_zero 0), hae,
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u x) (DerivedArrowOver.u jee) L.eV rfl sqw.w hpt (add_zero 0) (add_zero 0) (add_zero 0), u_comp_u₂]
    have h3 := hB L.p₂ p₂e ie gG sqG L.jΓ jΓe hΓ sqΓ L.eG eGe (DerivedArrowOver.cartesianArrow gG L.JG) L.hG heGe0 heGe L.φ φe
      (DerivedArrowOver.cartesianArrow ie L.P) hbc L.u ue ae hue (x ≫ je) ((DerivedArrowOver.u x).comp ee (x ≫ je) 0) _ (isWtS_transport hpt hfr hLc)
    convert h3 using 1
    funext a'
    simp only [GenericWeightSymmetry.weightedCoverWeight]
    congr 1
    let eqv : {e : Sp K ⟶ pullback γ.e gC // e ≫ pullback.snd γ.e gC = a'} ≃
        {e : Sp K ⟶ γ.E // ∃ z : Sp K ⟶ γ.C.G, e ≫ γ.e = z ∧ z ≫ γ.C.g = (a' ≫ hΓ) ≫ (γ.Γo V' V).ι} :=
      { toFun := fun e => ⟨e.1 ≫ pullback.fst _ _, a' ≫ gC,
          by rw [Category.assoc, pullback.condition, ← Category.assoc, e.2], by rw [Category.assoc, hgC, Category.assoc]⟩
        invFun := fun e => ⟨pullback.lift e.1 a' (by
            obtain ⟨z, hz, hz'⟩ := e.2
            rw [← cancel_mono γ.C.g, hz, hz']
            simp only [Category.assoc, hgC]),
          pullback.lift_snd _ _ _⟩
        left_inv := fun e => Subtype.ext (pullback.hom_ext (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd, e.2]))
        right_inv := fun e => Subtype.ext (pullback.lift_fst _ _ _) }
    rw [← finsum_comp_equiv eqv]
    rfl
  · intro x hx
    have : Smooth (V.ι ≫ A.f) := SmoothOfRelativeDimension.smooth n _
    have : Smooth (V'.ι ≫ A.f) := SmoothOfRelativeDimension.smooth n _
    have wx : (x ≫ jee' ≫ V'.ι) ≫ A.f = 𝟙 _ ≫ specMapOfRingHom₂ (algebraMap O K) := by
      rw [Category.id_comp, Category.assoc, Category.assoc, ← L.hj', reassoc_of% sqw'.w, sqe'.w, ← Category.assoc,
        ← Category.assoc, Category.assoc x, hx, Category.id_comp]
    set xG := A.sq.lift _ _ wx
    have hLc := (hL O K hl hLift A γ V V' hPB L).2 (x ≫ jee') xG (A.sq.lift_snd _ _ _)
      (by rw [A.sq.lift_fst, Category.assoc])
    have hpt : (x ≫ jee') ≫ L.j' = (x ≫ je') ≫ ie' := by rw [Category.assoc, sqw'.w, Category.assoc]
    have hfr : hpt ▸ ((DerivedArrowOver.u (x ≫ jee')).comp L.eV' ((x ≫ jee') ≫ L.j') 0) =
        ((DerivedArrowOver.u x).comp ee' (x ≫ je') 0).comp ae' ((x ≫ je') ≫ ie') 0 := by
      rw [castComp, DerivedArrowOver.comp_assoc (DerivedArrowOver.u x) ee' ae' rfl rfl rfl (add_zero 0) (add_zero 0) (add_zero 0), hae',
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u x) (DerivedArrowOver.u jee') L.eV' rfl sqw'.w hpt (add_zero 0) (add_zero 0) (add_zero 0), u_comp_u₂]
    have h3 := hB L.p₁ p₁e ie' gG sq₁ L.jΓ jΓe hΓ sqΓ L.eG eGe (DerivedArrowOver.cartesianArrow gG L.JG) L.hG heGe0 heGe L.φ' φ'e
      (DerivedArrowOver.cartesianArrow ie' L.P') hbc' L.u' u'e ae' hu'e (x ≫ je') ((DerivedArrowOver.u x).comp ee' (x ≫ je') 0) _ (isWtS_transport hpt hfr hLc)
    convert h3 using 1
    funext a'
    simp only [GenericWeightSymmetry.weightedCoverWeight]
    congr 1
    let eqv : {e : Sp K ⟶ pullback γ.e gC // e ≫ pullback.snd γ.e gC = a'} ≃
        {e : Sp K ⟶ γ.E // ∃ z : Sp K ⟶ γ.C.G, e ≫ γ.e = z ∧ z ≫ γ.C.g = (a' ≫ hΓ) ≫ (γ.Γo V' V).ι} :=
      { toFun := fun e => ⟨e.1 ≫ pullback.fst _ _, a' ≫ gC,
          by rw [Category.assoc, pullback.condition, ← Category.assoc, e.2], by rw [Category.assoc, hgC, Category.assoc]⟩
        invFun := fun e => ⟨pullback.lift e.1 a' (by
            obtain ⟨z, hz, hz'⟩ := e.2
            rw [← cancel_mono γ.C.g, hz, hz']
            simp only [Category.assoc, hgC]),
          pullback.lift_snd _ _ _⟩
        left_inv := fun e => Subtype.ext (pullback.hom_ext (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd, e.2]))
        right_inv := fun e => Subtype.ext (pullback.lift_fst _ _ _) }
    rw [← finsum_comp_equiv eqv]
    rfl

theorem symGen_of (hK : GenericWeightSymmetry.FieldFunctionalSymmetry Λ l) (hL : WeightUniquenessBaseChange.WtLc Λ l) (hB : WeightUniquenessBaseChange.WeightBaseChange Λ) (hQ : WeightUniquenessBaseChange.QfK) :
    SymmetryOfGenericFibre.SymGen Λ l := by
  intro k _ O K _ _ _ _ _ hl hLift A γ n V V' _ _ hPB hVa hVa' L ζ hζ Xe Ve ie fe sqe je jee sqw _ Xe' Ve' ie' fe' sqe'
    je' jee' sqw' _ Je Je' ee ee' hee hee' ae ae' hae hae' te te' hN hN' hP hP' w₂ w₁ hw
  exact gen_eq hK hL hB hQ k O K hl hLift A γ n V V' hVa hVa' hPB L hζ ie fe sqe je jee sqw ie' fe' sqe' je' jee' sqw'
    ee ee' hee hee' ae ae' hae hae' te te' hN hN' hP hP' w₂ w₁ hw

end GenericSymmetryCast
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
namespace GenericSymmetryDeduction

variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem symGen_of (hK : GenericWeightSymmetry.FieldFunctionalSymmetry Λ l) (hWg : GenericFibreWeightsAgree Λ l) (hU : WeightUniquenessBaseChange.WeightUniqueness Λ) (hB : WeightUniquenessBaseChange.WeightBaseChange Λ)
    (hD : OpDef Λ l) : SymmetryOfGenericFibre.SymGen Λ l :=
  GenericSymmetryCast.symGen_of hK (WeightTransport.wtLc_of hWg hU hD) hB WeightTransport.quasiFinite_of_generically_finite

end GenericSymmetryDeduction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace UnitaryCusps.WeightRestriction
open NearbyCycles
variable {Λ : Type} [CommRing Λ]
variable {V Y G G₁ Γ : SmallScheme₂} {v : V ⟶ Y} [Mono v] {p : G ⟶ Y} {jΓ : Γ ⟶ G} {JG : D Λ G}
  {e : DerivedArrowOver jΓ 0 (done Λ Γ) JG} {P : D Λ Y} {φ : DerivedArrowOver p 0 JG P} {p₁ : G₁ ⟶ V} {j₁ : Γ ⟶ G₁} {J₁ : D Λ G₁}
  {e₁ : DerivedArrowOver j₁ 0 (done Λ Γ) J₁} {P₁ : D Λ V} {φ₁ : DerivedArrowOver p₁ 0 J₁ P₁} {χv : DerivedArrowOver v 0 P₁ P}
  {K₁ : D Λ V} {K : D Λ Y} {u₁ : DerivedArrowOver (𝟙 V) 0 K₁ P₁} {u : DerivedArrowOver (𝟙 Y) 0 K P} {θ : DerivedArrowOver v 0 K₁ K}
  {Ω : Type} [Field Ω] {x : Sp Ω ⟶ V} {ε₁ : DerivedArrowOver x 0 (done Λ (Sp Ω)) K₁} {ε : DerivedArrowOver (x ≫ v) 0 (done Λ (Sp Ω)) K}

theorem set_eq (hj : j₁ ≫ p₁ ≫ v = jΓ ≫ p) :
    {a : Sp Ω ⟶ Γ | a ≫ jΓ ≫ p = x ≫ v} = {a | a ≫ j₁ ≫ p₁ = x} := by
  ext a
  show a ≫ jΓ ≫ p = x ≫ v ↔ a ≫ j₁ ≫ p₁ = x
  rw [← hj]
  constructor
  · intro h
    apply (cancel_mono v).1
    simpa only [Category.assoc] using h
  · intro h
    rw [← h]
    simp only [Category.assoc]


theorem wt_res_to (hχv : χv.IsCartesianOfDegree) (hj : j₁ ≫ p₁ ≫ v = jΓ ≫ p)
    (hE : (e₁.comp φ₁ (j₁ ≫ p₁) 0).comp χv (jΓ ≫ p) 0 (by rw [Category.assoc, hj]) = e.comp φ (jΓ ≫ p) 0)
    (hu : u₁.comp χv v 0 = θ.comp u v 0) (hε : ε₁.comp θ (x ≫ v) 0 = ε) (m : (Sp Ω ⟶ Γ) → Λ)
    (hW : IsStalkWeight j₁ e₁ φ₁ u₁ x ε₁ m) : IsStalkWeight jΓ e φ u (x ≫ v) ε m := by
  intro G' g' p' J' P' φ' ψ χ hbc τ' hτ w
  obtain ⟨χ₁, hχ₁⟩ := (hχv.bij x (x ≫ v) rfl 0 0 (by simp) P').2 χ
  replace hχ₁ : χ₁.comp χv (x ≫ v) 0 = χ := hχ₁
  have hχ₁c : χ₁.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (φ := χ₁) (ψ := χv) (fg := x ≫ v) (k := 0) rfl (by simp)
    (by rw [hχ₁]; exact hbc.c₂) hχv
  have sq := IsPullback.of_hasPullback p₁ x
  obtain ⟨φ'', hbc''⟩ := exists_isBC sq φ₁ (DerivedArrowOver.cartesianArrow (pullback.fst p₁ x) J₁) χ₁ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hχ₁c
  have hτ1 : τ'.comp χ₁ x 0 = ε₁.comp u₁ x 0 := by
    apply (hχv.bij x (x ≫ v) rfl 0 0 (by simp) (done Λ (Sp Ω))).1
    simp only
    rw [DerivedArrowOver.comp_assoc τ' χ₁ χv (ef := x) (fg := x ≫ v) (efg := x ≫ v) (a := 0) (b := 0) (c := 0) (by simp) rfl rfl
      (by simp) (by simp) (by simp), hχ₁, hτ, ← hε,
      DerivedArrowOver.comp_assoc ε₁ θ u (ef := x ≫ v) (fg := v) (efg := x ≫ v) (a := 0) (b := 0) (c := 0) rfl (by simp) (by simp)
      (by simp) (by simp) (by simp), ← hu,
      ← DerivedArrowOver.comp_assoc ε₁ u₁ χv (ef := x) (fg := v) (efg := x ≫ v) (a := 0) (b := 0) (c := 0) (by simp) (by simp) rfl
      (by simp) (by simp) (by simp)]
  have H := hW φ'' _ χ₁ hbc'' τ' hτ1 w
  have hFex : ∀ a : Sp Ω ⟶ Γ, ∃ r : DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) P', ∀ ha : a ≫ j₁ ≫ p₁ = x,
      r.comp χ₁ (a ≫ j₁ ≫ p₁) 0 (by rw [Category.id_comp, ha]) =
        (DerivedArrowOver.u a).comp (e₁.comp φ₁ (j₁ ≫ p₁) 0) (a ≫ j₁ ≫ p₁) 0 := by
    intro a
    by_cases ha : a ≫ j₁ ≫ p₁ = x
    · obtain ⟨r, hr⟩ := (hχ₁c.bij (𝟙 _) (a ≫ j₁ ≫ p₁) (by rw [Category.id_comp, ha]) 0 0 (by simp)
        (done Λ (Sp Ω))).2 ((DerivedArrowOver.u a).comp (e₁.comp φ₁ (j₁ ≫ p₁) 0) (a ≫ j₁ ≫ p₁) 0)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose F hF using hFex
  have hF2 : ∀ a (ha : a ≫ jΓ ≫ p = x ≫ v), (F a).comp χ (a ≫ jΓ ≫ p) 0 (by rw [Category.id_comp, ha]) =
      (DerivedArrowOver.u a).comp (e.comp φ (jΓ ≫ p) 0) (a ≫ jΓ ≫ p) 0 := by
    intro a ha
    have ha1 : a ≫ j₁ ≫ p₁ = x := by
      have : a ∈ {a : Sp Ω ⟶ Γ | a ≫ jΓ ≫ p = x ≫ v} := ha
      rw [set_eq hj] at this
      exact this
    rw [← hχ₁, ← hE,
      ← DerivedArrowOver.comp_assoc (F a) χ₁ χv (ef := a ≫ j₁ ≫ p₁) (fg := x ≫ v) (efg := a ≫ jΓ ≫ p) (a := 0) (b := 0) (c := 0)
        (by rw [Category.id_comp, ha1]) rfl (by rw [← hj]; simp) (by simp) (by simp) (by simp), hF a ha1,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) (e₁.comp φ₁ (j₁ ≫ p₁) 0) χv (ef := a ≫ j₁ ≫ p₁) (fg := jΓ ≫ p) (efg := a ≫ jΓ ≫ p)
        (a := 0) (b := 0) (c := 0) rfl (by rw [Category.assoc, hj]) (by rw [← hj]; simp) (by simp) (by simp) (by simp)]
  rw [FrameWeightTransfer.sum_eq e φ hbc m w F hF2, H, FrameWeightTransfer.sum_eq e₁ φ₁ hbc'' m w F hF, set_eq hj]

theorem wt_res_of (hχv : χv.IsCartesianOfDegree) (hj : j₁ ≫ p₁ ≫ v = jΓ ≫ p)
    (hE : (e₁.comp φ₁ (j₁ ≫ p₁) 0).comp χv (jΓ ≫ p) 0 (by rw [Category.assoc, hj]) = e.comp φ (jΓ ≫ p) 0)
    (hu : u₁.comp χv v 0 = θ.comp u v 0) (hε : ε₁.comp θ (x ≫ v) 0 = ε) (m : (Sp Ω ⟶ Γ) → Λ)
    (hW : IsStalkWeight jΓ e φ u (x ≫ v) ε m) : IsStalkWeight j₁ e₁ φ₁ u₁ x ε₁ m := by
  intro G' g' p' J' P' φ' ψ χ hbc τ' hτ w
  have hχ2 : (χ.comp χv (x ≫ v) 0).IsCartesianOfDegree := hbc.c₂.comp hχv rfl (by simp)
  have sq := IsPullback.of_hasPullback p (x ≫ v)
  obtain ⟨φ'', hbc''⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst p (x ≫ v)) JG) (χ.comp χv (x ≫ v) 0)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) hχ2
  have hτ2 : τ'.comp (χ.comp χv (x ≫ v) 0) (x ≫ v) 0 = ε.comp u (x ≫ v) 0 := by
    rw [← DerivedArrowOver.comp_assoc τ' χ χv (ef := x) (fg := x ≫ v) (efg := x ≫ v) (a := 0) (b := 0) (c := 0) (by simp) rfl rfl
      (by simp) (by simp) (by simp), hτ,
      DerivedArrowOver.comp_assoc ε₁ u₁ χv (ef := x) (fg := v) (efg := x ≫ v) (a := 0) (b := 0) (c := 0) (by simp) (by simp) rfl
      (by simp) (by simp) (by simp), hu, ← hε,
      ← DerivedArrowOver.comp_assoc ε₁ θ u (ef := x ≫ v) (fg := v) (efg := x ≫ v) (a := 0) (b := 0) (c := 0) rfl (by simp) (by simp)
      (by simp) (by simp) (by simp)]
  have H := hW φ'' _ _ hbc'' τ' hτ2 w
  have hFex : ∀ a : Sp Ω ⟶ Γ, ∃ r : DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) P', ∀ ha : a ≫ j₁ ≫ p₁ = x,
      r.comp χ (a ≫ j₁ ≫ p₁) 0 (by rw [Category.id_comp, ha]) =
        (DerivedArrowOver.u a).comp (e₁.comp φ₁ (j₁ ≫ p₁) 0) (a ≫ j₁ ≫ p₁) 0 := by
    intro a
    by_cases ha : a ≫ j₁ ≫ p₁ = x
    · obtain ⟨r, hr⟩ := (hbc.c₂.bij (𝟙 _) (a ≫ j₁ ≫ p₁) (by rw [Category.id_comp, ha]) 0 0 (by simp)
        (done Λ (Sp Ω))).2 ((DerivedArrowOver.u a).comp (e₁.comp φ₁ (j₁ ≫ p₁) 0) (a ≫ j₁ ≫ p₁) 0)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose F hF using hFex
  have hF2 : ∀ a (ha : a ≫ jΓ ≫ p = x ≫ v), (F a).comp (χ.comp χv (x ≫ v) 0) (a ≫ jΓ ≫ p) 0
      (by rw [Category.id_comp, ha]) = (DerivedArrowOver.u a).comp (e.comp φ (jΓ ≫ p) 0) (a ≫ jΓ ≫ p) 0 := by
    intro a ha
    have ha1 : a ≫ j₁ ≫ p₁ = x := by
      have : a ∈ {a : Sp Ω ⟶ Γ | a ≫ jΓ ≫ p = x ≫ v} := ha
      rw [set_eq hj] at this
      exact this
    rw [← hE,
      ← DerivedArrowOver.comp_assoc (F a) χ χv (ef := a ≫ j₁ ≫ p₁) (fg := x ≫ v) (efg := a ≫ jΓ ≫ p) (a := 0) (b := 0) (c := 0)
        (by rw [Category.id_comp, ha1]) rfl (by rw [← hj]; simp) (by simp) (by simp) (by simp), hF a ha1,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) (e₁.comp φ₁ (j₁ ≫ p₁) 0) χv (ef := a ≫ j₁ ≫ p₁) (fg := jΓ ≫ p) (efg := a ≫ jΓ ≫ p)
        (a := 0) (b := 0) (c := 0) rfl (by rw [Category.assoc, hj]) (by rw [← hj]; simp) (by simp) (by simp) (by simp)]
  rw [FrameWeightTransfer.sum_eq e₁ φ₁ hbc m w F hF, H, FrameWeightTransfer.sum_eq e φ hbc'' m w F hF2, set_eq hj]

end UnitaryCusps.WeightRestriction
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace UnitaryCusps
open NearbyCycles
namespace NoetherianQuasiCompact

theorem sq_mono {Γ W G : SmallScheme₂} (a : Γ ⟶ W) (b : W ⟶ G) [Mono b] (c : Γ ⟶ G) (h : a ≫ b = c) :
    IsPullback a (𝟙 Γ) b c := by
  refine IsPullback.of_isLimit' ⟨by simp [h]⟩ (PullbackCone.IsLimit.mk _ (fun s => s.snd) ?_ ?_ ?_)
  · intro s
    apply (cancel_mono b).1
    show (s.snd ≫ a) ≫ b = s.fst ≫ b
    rw [Category.assoc, h, s.condition]
  · intro s
    show s.snd ≫ 𝟙 Γ = s.snd
    simp
  · intro s m _ h2
    simpa using h2


theorem qc_of_noeth {Y W : SmallScheme₂} [TopologicalSpace.NoetherianSpace Y] (U : Y.Opens) (a : U.toScheme ⟶ W) :
    QuasiCompact a :=
  ⟨fun _ _ _ => (U.ι.isOpenEmbedding.isInducing.isCompact_iff).2 (TopologicalSpace.NoetherianSpace.isCompact _)⟩

end NoetherianQuasiCompact
open NoetherianQuasiCompact

theorem cohT_of (Λ : Type) [CommRing Λ] (l : ℕ) (hM : ModelProperties Λ l) (hD : OpDef Λ l) (hS : CompactificationIndependence Λ) : CompactifiedWeightTransport Λ l := by
  intro O K _ _ _ _ _ hl hL A' A γ n V _ Γ hPB' hPB hVa hle X f j _ pf hj G p _ pb jΓ oΓ q hq h JV eV hV JG eG hG
    P φ hφ JC eC hC κC hκC
  haveI := oΓ
  haveI : IsProper f := pf.isProper
  haveI : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : IsAffine V.toScheme := hVa
  haveI : IsQuasiCompactSeparated V.toScheme := IsQuasiCompactSeparated.of_isAffine
  have : JG.IsGE 0 := isGE_of_isExt0 hG 0
  have : JC.IsGE 0 := isGE_of_isExt0 hC 0
  have sqG := IsPullback.of_hasPullback p j
  let jG1 : Γ.toScheme ⟶ pullback p j := pullback.lift jΓ q h
  have hjG1 : jG1 ≫ pullback.fst p j = jΓ := pullback.lift_fst _ _ _
  have hjG2 : jG1 ≫ pullback.snd p j = q := pullback.lift_snd _ _ _
  haveI : IsOpenImmersion (jG1 ≫ pullback.fst p j) := by rw [hjG1]; infer_instance
  haveI : IsOpenImmersion jG1 := IsOpenImmersion.of_comp jG1 (pullback.fst p j)
  haveI : IsQuasiCompactSeparated (pullback p j) := IsQuasiCompactSeparated.of_hom (pullback.snd p j)
  have pbG : UniversalPushforwardBaseChange Λ (pullback.snd p j) := pb.bc sqG
  haveI : TopologicalSpace.NoetherianSpace γ.C.M := ((hM O K hl hL).1 γ.C).1
  haveI : QuasiCompact jG1 := qc_of_noeth Γ jG1
  obtain ⟨J1, e1, he1, -, -⟩ := exists_isExt0 (Λ := Λ) jG1 (done Λ Γ.toScheme)
  have sqΓG := sq_mono jG1 (pullback.fst p j) jΓ hjG1
  obtain ⟨ψG, hψG, -⟩ := hG.bij sqΓG e1 he1.1 0 (DerivedArrowOver.id (done Λ Γ.toScheme))
  have hψGc : ψG.IsCartesianOfDegree := isCartesianOfDegree_of_isExt0_comp_eq sqΓG (ja := jG1 ≫ pullback.fst p j) rfl (by simp [hjG1]) he1 hG
    (DerivedArrowOver.id_isCartesianOfDegree _) hψG
  obtain ⟨φ1, hbcG⟩ := exists_isBC sqG φ ψG (DerivedArrowOver.cartesianArrow j P) hψGc (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ1 : φ1.IsPush := pb.baseChangeAlong_of_properBaseChange j φ1 φ ψG _ hbcG ⟨0, inferInstance⟩ hφ
  have sqC := IsPullback.of_hasPullback γ.c₂ V.ι
  let jC1 : Γ.toScheme ⟶ pullback γ.c₂ V.ι := pullback.lift Γ.ι q hq.symm
  have hjC1 : jC1 ≫ pullback.fst γ.c₂ V.ι = Γ.ι := pullback.lift_fst _ _ _
  have hjC2 : jC1 ≫ pullback.snd γ.c₂ V.ι = q := pullback.lift_snd _ _ _
  haveI : IsOpenImmersion (jC1 ≫ pullback.fst γ.c₂ V.ι) := by rw [hjC1]; infer_instance
  haveI : IsOpenImmersion jC1 := IsOpenImmersion.of_comp jC1 (pullback.fst γ.c₂ V.ι)
  haveI : IsQuasiCompactSeparated (pullback γ.c₂ V.ι) := IsQuasiCompactSeparated.of_hom (pullback.snd γ.c₂ V.ι)
  have hc : UniversalPushforwardBaseChange Λ γ.c₂ := (hD O K hl hL A' A γ hPB').1
  have pbC : UniversalPushforwardBaseChange Λ (pullback.snd γ.c₂ V.ι) := hc.bc sqC
  obtain ⟨J2, e2, he2, -, -⟩ := exists_isExt0 (Λ := Λ) jC1 (done Λ Γ.toScheme)
  have sqΓC := sq_mono jC1 (pullback.fst γ.c₂ V.ι) Γ.ι hjC1
  obtain ⟨ψC, hψC, -⟩ := hC.bij sqΓC e2 he2.1 0 (DerivedArrowOver.id (done Λ Γ.toScheme))
  have hψCc : ψC.IsCartesianOfDegree := isCartesianOfDegree_of_isExt0_comp_eq sqΓC (ja := jC1 ≫ pullback.fst γ.c₂ V.ι) rfl (by simp [hjC1]) he2 hC
    (DerivedArrowOver.id_isCartesianOfDegree _) hψC
  have hφC : (derivedPushArrow γ.c₂ JC).IsPush := derivedPushArrow_push γ.c₂ (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero hC)
  obtain ⟨φ2, hbcC⟩ := exists_isBC sqC (derivedPushArrow γ.c₂ JC) ψC (DerivedArrowOver.cartesianArrow V.ι (chosenDerivedPush γ.c₂ JC)) hψCc (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ2 : φ2.IsPush := hc.baseChangeAlong_of_properBaseChange V.ι φ2 _ ψC _ hbcC ⟨0, inferInstance⟩ hφC
  have hjj : jG1 ≫ pullback.snd p j = jC1 ≫ pullback.snd γ.c₂ V.ι := by rw [hjG2, hjC2]
  obtain ⟨ι, -, hw⟩ := hS (pullback.snd p j) (pullback.snd γ.c₂ V.ι) pbG pbC jG1 jC1 hjj e1 e2 he1 he2 φ1 φ2 hφ1 hφ2
  have : Smooth (V.ι ≫ A.f) := SmoothOfRelativeDimension.smooth n (V.ι ≫ A.f)
  obtain ⟨θ, -, hθ⟩ := FrameComparisonEquality.frm_eq (Λ := Λ) l hM hl hL A V
  obtain ⟨uCV, huCV⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree V.ι (chosenDerivedPush γ.c₂ JC)).bij (𝟙 V.toScheme) V.ι (by simp) 0 0 (by simp)
    (done Λ V.toScheme)).2 (θ.comp ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) V.ι 0)
  replace huCV : uCV.comp (DerivedArrowOver.cartesianArrow V.ι (chosenDerivedPush γ.c₂ JC)) V.ι 0 =
      θ.comp ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) V.ι 0 := huCV
  have hEC : (e2.comp φ2 (jC1 ≫ pullback.snd γ.c₂ V.ι) 0).comp (DerivedArrowOver.cartesianArrow V.ι (chosenDerivedPush γ.c₂ JC)) (Γ.ι ≫ γ.c₂) 0
      (by rw [Category.assoc, ← sqC.w, ← Category.assoc, hjC1]) = eC.comp (derivedPushArrow γ.c₂ JC) (Γ.ι ≫ γ.c₂) 0 := by
    rw [DerivedArrowOver.comp_assoc e2 φ2 _ (ef := jC1 ≫ pullback.snd γ.c₂ V.ι) (fg := pullback.fst γ.c₂ V.ι ≫ γ.c₂)
      (efg := Γ.ι ≫ γ.c₂) (a := 0) (b := 0) (c := 0) rfl sqC.w.symm
      (by rw [Category.assoc, ← sqC.w, ← Category.assoc, hjC1]) (by simp) (by simp) (by simp), hbcC.w,
      ← DerivedArrowOver.comp_assoc e2 ψC _ (ef := jC1 ≫ pullback.fst γ.c₂ V.ι) (fg := pullback.fst γ.c₂ V.ι ≫ γ.c₂)
      (efg := Γ.ι ≫ γ.c₂) (a := 0) (b := 0) (c := 0) rfl rfl (by rw [hjC1]) (by simp) (by simp) (by simp), hψC,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.id _) eC _ (ef := jC1 ≫ pullback.fst γ.c₂ V.ι) (fg := Γ.ι ≫ γ.c₂) (efg := Γ.ι ≫ γ.c₂)
      (a := 0) (b := 0) (c := 0) (by rw [hjC1]; simp) rfl (by rw [hjC1]) (by simp) (by simp) (by simp), DerivedArrowOver.id_comp]
  have hEG : (e1.comp φ1 (jG1 ≫ pullback.snd p j) 0).comp (DerivedArrowOver.cartesianArrow j P) (jΓ ≫ p) 0
      (by rw [Category.assoc, ← sqG.w, ← Category.assoc, hjG1]) = eG.comp φ (jΓ ≫ p) 0 := by
    rw [DerivedArrowOver.comp_assoc e1 φ1 _ (ef := jG1 ≫ pullback.snd p j) (fg := pullback.fst p j ≫ p)
      (efg := jΓ ≫ p) (a := 0) (b := 0) (c := 0) rfl sqG.w.symm
      (by rw [Category.assoc, ← sqG.w, ← Category.assoc, hjG1]) (by simp) (by simp) (by simp), hbcG.w,
      ← DerivedArrowOver.comp_assoc e1 ψG _ (ef := jG1 ≫ pullback.fst p j) (fg := pullback.fst p j ≫ p)
      (efg := jΓ ≫ p) (a := 0) (b := 0) (c := 0) rfl rfl (by rw [hjG1]) (by simp) (by simp) (by simp), hψG,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.id _) eG _ (ef := jG1 ≫ pullback.fst p j) (fg := jΓ ≫ p) (efg := jΓ ≫ p)
      (a := 0) (b := 0) (c := 0) (by rw [hjG1]; simp) rfl (by rw [hjG1]) (by simp) (by simp) (by simp), DerivedArrowOver.id_comp]
  obtain ⟨u, hu, -⟩ := pushExt Λ j p pb jΓ q h eG hG φ hφ eV hV ((uCV.comp ι (𝟙 _) 0).comp (DerivedArrowOver.cartesianArrow j P) j 0)
  refine ⟨u, fun Ω _ _ x m hm => ?_⟩
  have h1 := WeightRestriction.wt_res_of (v := V.ι) (DerivedArrowOver.cart_isCartesianOfDegree V.ι (chosenDerivedPush γ.c₂ JC))
    (by rw [← Category.assoc, hjC2]; exact hq) hEC huCV (hθ Ω x) m hm
  have h2 := (hw uCV x (DerivedArrowOver.u x) m).1 h1
  exact WeightRestriction.wt_res_to (v := j) (DerivedArrowOver.cart_isCartesianOfDegree j P) (by rw [← Category.assoc, hjG2]; exact h.symm) hEG hu.symm
    rfl m h2

theorem cohU_of (Λ : Type) [CommRing Λ] (l : ℕ) (hM : ModelProperties Λ l) (hD : OpDef Λ l) (hS : CompactificationIndependence Λ) (hW : WtEx Λ) :
    CompactifiedArrowExistence Λ l :=
  NearbyCycles.compactifiedArrowExistence_of Λ l hD hW (cohT_of Λ l hM hD hS)

end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles

theorem weightUniqueness_holds (Λ : Type) [CommRing Λ] : WeightUniquenessBaseChange.WeightUniqueness Λ := by
  intro X G Γ p _ hp jΓ _ JG eG heG P K φ hφ u Ω _ _ x ε hfin m₁ m₂ h₁ h₂ a₀ ha₀
  have hJ : Bdd JG := heG.bdd_c3 (bounded_single₂ _)
  obtain ⟨G1, g1, p1, J1, P1, φ1, ψ1, χ1, hb, hp1⟩ := AffinePushBaseChange.exists_push_baseChange hp hJ hφ x
  obtain ⟨τ1, hτ1⟩ := (hb.c₂.bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) (done Λ (Sp Ω))).2 (ε.comp u x 0)
  have E1 := h₁ φ1 ψ1 χ1 hb τ1 hτ1
  have E2 := h₂ φ1 ψ1 χ1 hb τ1 hτ1
  have : IsProper p1 := MorphismProperty.of_isPullback (P := @IsProper) hb.sq inferInstance
  let O : Set G1 := (⇑g1) ⁻¹' Set.range ⇑jΓ
  have hO : IsOpen O := jΓ.isOpenEmbedding.isOpen_range.preimage g1.continuous
  let a0' := hb.sq.lift (a₀ ≫ jΓ) (𝟙 _) (by rw [Category.assoc, ha₀, Category.id_comp])
  have h0p : a0' ≫ p1 = 𝟙 _ := hb.sq.lift_snd _ _ _
  have h0g : a0' ≫ g1 = a₀ ≫ jΓ := hb.sq.lift_fst _ _ _
  have hsec : ∀ a1 : Sp Ω ⟶ G1, a1 (closedPoint Ω) ∈ O → ∃ a : Sp Ω ⟶ Γ, a ≫ jΓ = a1 ≫ g1 := by
    intro a1 hO1
    have hr : Set.range (a1 ≫ g1) ⊆ Set.range jΓ := by
      rw [PointIndicatorClass.range_fieldPoint, Set.singleton_subset_iff]
      exact hO1
    exact ⟨IsOpenImmersion.lift jΓ (a1 ≫ g1) hr, IsOpenImmersion.lift_fac _ _ _⟩
  have hfin' : {a1 : Sp Ω ⟶ G1 | a1 ≫ p1 = 𝟙 _ ∧ a1 (closedPoint Ω) ∈ O}.Finite := by
    have : Finite {a : Sp Ω ⟶ Γ | a ≫ jΓ ≫ p = x} := hfin.to_subtype
    refine (Set.finite_range (fun a : {a : Sp Ω ⟶ Γ | a ≫ jΓ ≫ p = x} =>
      hb.sq.lift (a.1 ≫ jΓ) (𝟙 _) (by rw [Category.assoc, a.2, Category.id_comp]))).subset ?_
    rintro a1 ⟨hp1', hO1⟩
    obtain ⟨a, ha⟩ := hsec a1 hO1
    have hax : a ≫ jΓ ≫ p = x := by
      rw [← Category.assoc, ha, Category.assoc, hb.sq.w, ← Category.assoc, hp1', Category.id_comp]
    refine ⟨⟨a, hax⟩, ?_⟩
    apply hb.sq.hom_ext
    · rw [hb.sq.lift_fst]; exact ha
    · rw [hb.sq.lift_snd]; exact hp1'.symm
  have hmem0 : g1 (a0' (closedPoint Ω)) ∈ Set.range jΓ := by
    show (a0' ≫ g1) (closedPoint Ω) ∈ _
    rw [h0g]
    exact ⟨a₀ (closedPoint Ω), rfl⟩
  obtain ⟨hop, hcl⟩ := IsolatedRationalPoint.isOpen_and_isClosed_singleton_rationalPoint p1 O hO hfin' a0' h0p hmem0
  let V : G1.Opens := ⟨{a0' (closedPoint Ω)}, hop⟩
  have hVr : Set.range (V.ι ≫ g1) ⊆ Set.range jΓ := by
    rintro _ ⟨z, rfl⟩
    have hz : V.ι z = a0' (closedPoint Ω) := by
      have : V.ι z ∈ Set.range V.ι := ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι] at this
      exact this
    show g1 (V.ι z) ∈ _
    rw [hz]
    exact hmem0
  let k := IsOpenImmersion.lift jΓ (V.ι ≫ g1) hVr
  have hk : k ≫ jΓ = V.ι ≫ g1 := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨v, hv1, hv0⟩ := PointIndicatorClass.exists_indicator_class_of_clopen eG heG.1 hb.c₁ V hcl k hk
  obtain ⟨w, hw⟩ := (hp1.acyc 0 0 (by simp)).2 v
  have hw' : φ1.act w 0 = v := hw
  have key : ∀ m : (Sp Ω ⟶ Γ) → Λ, (∑ᶠ a : {a : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ G1, a' ≫ p1 = 𝟙 _ ∧ a' ≫ g1 = a ≫ jΓ},
      m a.1 • (frS eG ψ1 a.1 (Classical.choose a.2) (Classical.choose_spec a.2).2).act (φ1.act w 0) 0) =
      m a₀ • DerivedArrowOver.id (done Λ (Sp Ω)) := by
    intro m
    rw [hw']
    let i0 : {a : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ G1, a' ≫ p1 = 𝟙 _ ∧ a' ≫ g1 = a ≫ jΓ} := ⟨a₀, a0', h0p, h0g⟩
    rw [finsum_eq_single _ i0]
    · have hc : Classical.choose i0.2 = a0' := hb.sq.hom_ext
        (by rw [(Classical.choose_spec i0.2).2, h0g]) (by rw [(Classical.choose_spec i0.2).1, h0p])
      have hm : (Classical.choose i0.2) (closedPoint Ω) ∈ V := by
        show (Classical.choose i0.2) (closedPoint Ω) ∈ ({a0' (closedPoint Ω)} : Set G1)
        rw [hc]
        rfl
      rw [hv1 i0.1 (Classical.choose i0.2) (Classical.choose_spec i0.2).2 hm]
    · intro b hb'
      have hnot : (Classical.choose b.2) (closedPoint Ω) ∉ V := by
        intro hmem
        apply hb'
        have hmem' : (Classical.choose b.2) (closedPoint Ω) = a0' (closedPoint Ω) := hmem
        have e := IsolatedRationalPoint.sec_inj p1 (Classical.choose_spec b.2).1 h0p hmem'
        apply Subtype.ext
        show b.1 = a₀
        rw [← cancel_mono jΓ, ← (Classical.choose_spec b.2).2, e, h0g]
      rw [hv0 b.1 (Classical.choose b.2) (Classical.choose_spec b.2).2 hnot, smul_zero]
  have e := (E1 w).symm.trans (E2 w)
  rw [key m₁, key m₂] at e
  let z : ↥(Sp Ω) := IsLocalRing.closedPoint Ω
  have e2 := congrArg (fun c : EtaleHypercohomology (done Λ (Sp Ω)) 0 => lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) c z) e
  simp only [map_smul, LocallyConstant.coe_smul] at e2
  rw [Pi.smul_apply, Pi.smul_apply, lcEquiv_id] at e2
  simpa using e2

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace EtaleClosedSection

theorem lift_fn (O : Type) [CommRing O] [IsLocalRing O] (u : Γ(Sp (ResidueField O), ⊤)) :
    ∃ s : Γ(Sp O, ⊤), fn (specMapOfRingHom₂ (residue O)) s = u := by
  obtain ⟨o, ho⟩ := IsLocalRing.residue_surjective ((Scheme.ΓSpecIso (.of (ResidueField O))).hom u)
  refine ⟨(Scheme.ΓSpecIso (.of O)).inv o, ?_⟩
  have e := congrArg (fun φ => φ.hom o) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (residue O)))
  have e2 : fn (specMapOfRingHom₂ (residue O)) ((Scheme.ΓSpecIso (.of O)).inv o) =
      (Scheme.ΓSpecIso (.of (ResidueField O))).inv (residue O o) := by
    exact e.symm

  rw [e2, ho]
  simp

theorem sec_etale {Z S : SmallScheme₂} (p : Z ⟶ S) [Etale p] (σ : S ⟶ Z) (h : σ ≫ p = 𝟙 S) : Etale σ := by
  have : Etale (σ ≫ p) := by rw [h]; infer_instance
  exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) σ p inferInstance this

theorem sec_closed {Z S : SmallScheme₂} (p : Z ⟶ S) [IsSeparated p] (σ : S ⟶ Z) (h : σ ≫ p = 𝟙 S) :
    IsClosedImmersion σ := by
  have : IsClosedImmersion (σ ≫ p) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp σ p

end EtaleClosedSection

open EtaleClosedSection in
theorem chartO : ChartO := by
  intro O _ _ n V g _ x hx
  obtain ⟨A, a, t, hA⟩ := exists_isAff (Sp O) (Fin n)
  obtain ⟨U, c, hxU, hUa, hc, hca⟩ := exists_chart g hA (x (closedPoint _))
  have hr : Set.range x ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨q, rfl⟩
    have hq := Subsingleton.elim q (IsLocalRing.closedPoint (ResidueField O))
    rw [hq]; exact hxU
  let x' := IsOpenImmersion.lift U.ι x hr
  have hx' : x' ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  have hp : (x' ≫ c) ≫ a = specMapOfRingHom₂ (residue O) := by
    rw [Category.assoc, hca, ← Category.assoc, hx', hx]
  choose s hs using fun i => lift_fn O (fn (x' ≫ c) (t i))
  obtain ⟨σ₀, ⟨hσ₀, hσ₀t⟩, -⟩ := hA (Sp O) (𝟙 _) s
  have hpσ : x' ≫ c = specMapOfRingHom₂ (residue O) ≫ σ₀ := by
    obtain ⟨q, -, hq⟩ := hA (Sp (ResidueField O)) (specMapOfRingHom₂ (residue O)) (fun i => fn (x' ≫ c) (t i))
    exact (hq (x' ≫ c) ⟨hp, fun _ => rfl⟩).trans (hq (specMapOfRingHom₂ (residue O) ≫ σ₀)
      ⟨by rw [Category.assoc, hσ₀, Category.comp_id], fun i => by rw [cpt_fn_comp, hσ₀t, hs]⟩).symm
  have : Etale c := hc
  have : Etale (pullback.snd c σ₀) := inferInstance
  obtain ⟨σ, hσ, hσz⟩ := exists_sec_res (pullback.snd c σ₀) (pullback.lift x' (specMapOfRingHom₂ (residue O)) hpσ)
    (pullback.lift_snd _ _ _)
  have : IsAffineHom a := hA.isAffineHom
  have : IsClosedImmersion σ₀ := sec_closed a σ₀ hσ₀
  have : Etale σ := sec_etale _ σ hσ
  have : IsAffine U := hUa
  have : IsAffine A := isAffine_of_isAffineHom a
  have hop : IsOpen (Set.range σ) := range_open_of_etale σ
  have hemb := (pullback.fst c σ₀).isClosedEmbedding
  let C : Set U := pullback.fst c σ₀ '' (Set.range σ)ᶜ
  have hC : IsClosed C := hemb.isClosedMap _ hop.isClosed_compl
  let W : U.toScheme.Opens := ⟨Cᶜ, hC.isOpen_compl⟩
  have hyW : Set.range (σ ≫ pullback.fst c σ₀) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨q, rfl⟩ ⟨z, hz, hze⟩
    rw [Scheme.Hom.comp_apply] at hze
    exact hz ⟨q, (hemb.injective hze).symm⟩
  let y := IsOpenImmersion.lift W.ι (σ ≫ pullback.fst c σ₀) hyW
  have hy : y ≫ W.ι = σ ≫ pullback.fst c σ₀ := IsOpenImmersion.lift_fac _ _ _
  have hy₀ : (σ ≫ pullback.fst c σ₀) ≫ U.ι ≫ g = 𝟙 _ := by
    rw [← hca, Category.assoc, pullback.condition_assoc, hσ₀, Category.comp_id, hσ]
  refine ⟨W, W.ι ≫ U.ι, inferInstance, fun i => fn (W.ι ≫ c) (t i - fn a (s i)), y, ?_, ?_, ?_, ?_⟩
  · have h1 := hy₀; rw [← hy] at h1; simpa only [Category.assoc] using h1
  · have h2 : specMapOfRingHom₂ (residue O) ≫ (σ ≫ pullback.fst c σ₀) ≫ U.ι = x := by
      rw [← Category.assoc, ← Category.assoc, hσz, pullback.lift_fst, hx']
    rw [← hy] at h2; simpa only [Category.assoc] using h2
  · exact ⟨A, a, fun i => t i - fn a (s i), W.ι ≫ c, ind_isAff_shift hA s, inferInstance,
      by rw [Category.assoc, hca, Category.assoc], fun _ => rfl⟩
  · rw [zer_fn_eq_preimage (W.ι ≫ c) (fun i => t i - fn a (s i)), zer_sub_fn_eq_range hA σ₀ hσ₀ s hσ₀t]
    ext w
    constructor
    · rintro ⟨o, ho⟩
      have hu : W.ι w ∈ Set.range (pullback.fst c σ₀) := by
        rw [Scheme.Pullback.range_fst]; exact ⟨o, by rw [ho, Scheme.Hom.comp_apply]⟩
      obtain ⟨z, hz⟩ := hu
      have hzσ : z ∈ Set.range σ := by
        by_contra hn
        have hwW : W.ι w ∈ (W : Set U) := by rw [← Scheme.Opens.range_ι]; exact ⟨w, rfl⟩
        exact hwW ⟨z, hn, hz⟩
      obtain ⟨q, rfl⟩ := hzσ
      refine ⟨q, W.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hy, Scheme.Hom.comp_apply, hz]
    · rintro ⟨q, rfl⟩
      refine ⟨(σ ≫ pullback.snd c σ₀) q, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc y, hy]
      simp only [Category.assoc, pullback.condition]
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ChartBaseChange₂
variable {Λ : Type} [CommRing Λ] {X V : SmallScheme₂}

theorem exists_data {T : SmallScheme₂} (g : V ⟶ X) [IsOpenImmersion g] (x : T ⟶ V)
    [IsClosedImmersion x] [IsClosedImmersion (x ≫ g)] :
    ∃ (P : D Λ V) (ρ : DerivedArrowOver (𝟙 V) 0 P (done Λ V)) (_ : IsRes (Set.range x) ρ) (P' : D Λ X) (e' : DerivedArrowOver g 0 P P')
      (c : EtaleHypercohomology P' 0), e'.IsCartesianOfDegree ∧ VanOn P' (Set.range (x ≫ g))ᶜ ∧ e'.act c 0 = ρ := by
  obtain ⟨P', φ', -, hφ'⟩ := DerivedArrowOver.exists_push (x ≫ g) (done Λ T) 0
  have he' := DerivedArrowOver.cart_isCartesianOfDegree g P'
  obtain ⟨φV, hφV⟩ := (he'.bij x (x ≫ g) rfl 0 0 (by simp) _).2 φ'
  have hpV : φV.IsPush := baseChangeAlong_etale (x ≫ g) g φV φ' (DerivedArrowOver.id _) (DerivedArrowOver.cartesianArrow g P')
    ⟨ind_isPullback_mono x g, DerivedArrowOver.id_isCartesianOfDegree _, he',
      ind_comp_congr _ _ _ _ (Category.id_comp _).symm rfl _ _ _ _ _ _ _ _ (hφV.trans (DerivedArrowOver.id_comp _).symm)⟩
    ⟨0, inferInstance⟩ hφ'
  obtain ⟨ρ, hρ⟩ := (hpV 0 0 (by simp) (done Λ V)).2 (DerivedArrowOver.u x)
  obtain ⟨c, hc⟩ := (hφ' 0 0 (by simp) (done Λ X)).2 (DerivedArrowOver.u (x ≫ g))
  beta_reduce at hφV hρ hc
  refine ⟨_, ρ, isRes_of_push (DerivedArrowOver.cst_isCartesianOfDegree _) hpV hρ, P', DerivedArrowOver.cartesianArrow g P', c, he', DerivedArrowOver.IsPush.vanOn_closed hφ', ?_⟩
  apply (hpV 0 0 (by simp) (done Λ V)).1
  beta_reduce
  rw [hρ]
  apply ((DerivedArrowOver.cst_isCartesianOfDegree (f := g) _).bij x (x ≫ g) rfl 0 0 (by simp) _).1
  beta_reduce
  rw [DerivedArrowOver.comp_assoc φV _ (DerivedArrowOver.u g) (ef := x) (fg := g) (efg := x ≫ g) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), DerivedArrowOver.act_comp_u _ c (by simp),
    ← DerivedArrowOver.comp_assoc φV _ c (ef := x ≫ g) (fg := g) (efg := x ≫ g) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), hφV, hc, DerivedArrowOver.cst_comp _ rfl]


theorem pullback_section_specMap {O κ : Type} [CommRing O] [CommRing κ] (φ : O →+* κ) (o : O) :
    fn (specMapOfRingHom₂ φ) ((Scheme.ΓSpecIso (.of O)).inv o) = (Scheme.ΓSpecIso (.of κ)).inv (φ o) :=
  (congrArg (fun ψ => ψ.hom o) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm

theorem isChart_baseChange {V S V₁ S₁ : SmallScheme₂} {F : V ⟶ S} {d : ℕ} {h : Fin d → Γ(V, ⊤)} (hh : IsChart F h)
    {F₁ : V₁ ⟶ S₁} {g : V₁ ⟶ V} {s : S₁ ⟶ S} (sq : IsPullback g F₁ F s) : IsChart F₁ (fun i => fn g (h i)) := by
  obtain ⟨A, a, t, c, hA, hc, hca, hch⟩ := hh
  have hc1 : (g ≫ c) ≫ a = F₁ ≫ s := by rw [Category.assoc, hca, sq.w]
  let c₁ := pullback.lift (g ≫ c) F₁ hc1
  have big : IsPullback g (c₁ ≫ pullback.snd a s) (c ≫ a) s := by
    rw [pullback.lift_snd, hca]; exact sq
  have hp : IsPullback g c₁ c (pullback.fst a s) :=
    IsPullback.of_bot big (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback a s)
  have : Etale c := hc
  have he : Etale c₁ := MorphismProperty.of_isPullback hp this
  refine ⟨pullback a s, pullback.snd a s, fun i => fn (pullback.fst a s) (t i), c₁,
    hA.bc (IsPullback.of_hasPullback a s), he, pullback.lift_snd _ _ _, fun i => ?_⟩
  show fn c₁ (fn (pullback.fst a s) (t i)) = fn g (h i)
  rw [← hch i, ← cpt_fn_comp, pullback.lift_fst, cpt_fn_comp]

end ChartBaseChange₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace VanishingFibrePoint

theorem van_mono {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {K : D Λ X} {T T' : Set X} (h : VanOn K T) (hs : T' ⊆ T) :
    VanOn K T' := fun x hx => h x (hs hx)

theorem fibPt {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] {O κ : Type} [CommRing O] [Field κ] (φ : O →+* κ)
    [IsPreimmersion (specMapOfRingHom₂ φ)] {ζ : O} (hζ : Prim (l ^ k) ζ) (n : ℕ)
    {X V Xκ Vκ V' : SmallScheme₂} (f : X ⟶ Sp O) (j : V ⟶ X) [IsOpenImmersion j]
    (iκ : Xκ ⟶ X) (fκ : Xκ ⟶ Sp κ) (sq : IsPullback iκ fκ f (specMapOfRingHom₂ φ))
    (jκ : Vκ ⟶ Xκ) (jκe : Vκ ⟶ V) (specialOpenSquare : IsPullback jκe jκ j iκ) [IsOpenImmersion jκ]
    {J : D Λ X} {Jκ : D Λ Xκ} (e : DerivedArrowOver j 0 (done Λ V) J) (eκ : DerivedArrowOver jκ 0 (done Λ Vκ) Jκ)
    (aκ : DerivedArrowOver iκ 0 Jκ J) (wa : eκ.comp aκ (jκ ≫ iκ) 0 = (DerivedArrowOver.u jκe).comp e (jκ ≫ iκ) 0 (by rw [specialOpenSquare.w]))
    (v : V' ⟶ V) [IsOpenImmersion v] (h : Fin n → Γ(V', ⊤)) (y : Sp O ⟶ V') (hy : y ≫ v ≫ j ≫ f = 𝟙 _)
    (hch : IsChart (v ≫ j ≫ f) h) (hz : Zer h = Set.range y)
    {P : D Λ V'} {ρ : DerivedArrowOver (𝟙 V') 0 P (done Λ V')} (hρ : IsRes (Zer h) ρ) {P' : D Λ X} {e' : DerivedArrowOver (v ≫ j) 0 P P'}
    (c : EtaleHypercohomology P' 0) (he' : e'.IsCartesianOfDegree) (hv' : VanOn P' (Set.range (y ≫ v ≫ j))ᶜ) (hc : e'.act c 0 = ρ)
    (b : DerivedArrowOver (𝟙 X) (2 * n) J P')
    (hb : ((DerivedArrowOver.u v).comp e (v ≫ j) 0).comp b (v ≫ j) (2 * n) =
      (thom (l ^ k) ((hζ.map (Scheme.ΓSpecIso (.of O)).inv.hom).fn (v ≫ j ≫ f)) h hρ).comp e' (v ≫ j) (2 * n))
    (x : Sp κ ⟶ Vκ) (hx : x ≫ jκe = specMapOfRingHom₂ φ ≫ y ≫ v) :
    ∃ (V₁ : SmallScheme₂) (v₁ : V₁ ⟶ Vκ) (h₁ : Fin n → Γ(V₁, ⊤)) (x₁ : Sp κ ⟶ V₁), x₁ ≫ v₁ = x ∧
      IsPtCl (l ^ k) (hζ.map φ) fκ eκ v₁ h₁ x₁ (aκ.act (b.act c (2 * n)) (2 * n)) := by
  obtain ⟨V₁, gV, v₁, hpb⟩ : ∃ (V₁ : SmallScheme₂) (gV : V₁ ⟶ V') (v₁ : V₁ ⟶ Vκ), IsPullback gV v₁ v jκe :=
    ⟨_, _, _, IsPullback.of_hasPullback v jκe⟩
  have hgv : gV ≫ v = v₁ ≫ jκe := hpb.w
  have : IsPreimmersion iκ := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsPreimmersion jκe := MorphismProperty.of_isPullback specialOpenSquare.flip inferInstance
  have : IsPreimmersion gV := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : IsOpenImmersion v₁ := MorphismProperty.of_isPullback hpb inferInstance
  have hmv : gV ≫ v ≫ j = (v₁ ≫ jκ) ≫ iκ := by
    rw [← Category.assoc, hgv, Category.assoc, specialOpenSquare.w, Category.assoc]
  have hmaps : gV ≫ v ≫ j ≫ f = (v₁ ≫ jκ ≫ fκ) ≫ specMapOfRingHom₂ φ := by
    rw [← Category.assoc v, ← Category.assoc, hmv, Category.assoc, Category.assoc, sq.w]; simp only [Category.assoc]
  have hxp : (specMapOfRingHom₂ φ ≫ y) ≫ v = x ≫ jκe := by rw [Category.assoc, hx]
  obtain ⟨x₁, hx₁, hx₁g⟩ : ∃ x₁ : Sp κ ⟶ V₁, x₁ ≫ v₁ = x ∧ x₁ ≫ gV = specMapOfRingHom₂ φ ≫ y :=
    ⟨hpb.lift _ _ hxp, hpb.lift_snd _ _ _, hpb.lift_fst _ _ _⟩
  have hsec : x₁ ≫ v₁ ≫ jκ ≫ fκ = 𝟙 _ := by
    rw [← cancel_mono (specMapOfRingHom₂ φ), Category.id_comp, Category.assoc, ← hmaps, ← Category.assoc, hx₁g, Category.assoc, hy,
      Category.comp_id]
  have norms_le_uniformBound : IsPullback gV (v₁ ≫ jκ ≫ fκ) (v ≫ j ≫ f) (specMapOfRingHom₂ φ) := by
    have := (hpb.paste_vert specialOpenSquare).paste_vert sq
    simpa only [Category.assoc] using this
  have hch₁ := ChartBaseChange₂.isChart_baseChange hch norms_le_uniformBound
  have hz₁ : Zer (fun i => fn gV (h i)) = Set.range x₁ := by
    rw [zer_fn_eq_preimage gV h, hz]
    ext z; constructor
    · rintro ⟨o, ho⟩
      have e2 : (y ≫ v ≫ j ≫ f) o = (specMapOfRingHom₂ φ) ((v₁ ≫ jκ ≫ fκ) z) := by
        calc (y ≫ v ≫ j ≫ f) o = (v ≫ j ≫ f) (y o) := by simp only [Scheme.Hom.comp_apply]
          _ = (v ≫ j ≫ f) (gV z) := by rw [ho]
          _ = (gV ≫ v ≫ j ≫ f) z := by simp only [Scheme.Hom.comp_apply]
          _ = ((v₁ ≫ jκ ≫ fκ) ≫ specMapOfRingHom₂ φ) z := by rw [hmaps]
          _ = _ := by simp only [Scheme.Hom.comp_apply]
      have e1 : (y ≫ v ≫ j ≫ f) o = o := by rw [hy]; rfl
      refine ⟨(v₁ ≫ jκ ≫ fκ) z, gV.isEmbedding.injective ?_⟩
      calc gV (x₁ ((v₁ ≫ jκ ≫ fκ) z)) = (x₁ ≫ gV) ((v₁ ≫ jκ ≫ fκ) z) := by simp only [Scheme.Hom.comp_apply]
        _ = (specMapOfRingHom₂ φ ≫ y) ((v₁ ≫ jκ ≫ fκ) z) := by rw [hx₁g]
        _ = y (specMapOfRingHom₂ φ ((v₁ ≫ jκ ≫ fκ) z)) := by simp only [Scheme.Hom.comp_apply]
        _ = y o := by rw [← e2, e1]
        _ = gV z := ho
    · rintro ⟨q, rfl⟩
      refine ⟨(specMapOfRingHom₂ φ) q, ?_⟩
      calc y (specMapOfRingHom₂ φ q) = (specMapOfRingHom₂ φ ≫ y) q := by simp only [Scheme.Hom.comp_apply]
        _ = (x₁ ≫ gV) q := by rw [hx₁g]
        _ = gV (x₁ q) := by simp only [Scheme.Hom.comp_apply]
  have hvan : iκ ⁻¹' Set.range (y ≫ v ≫ j) ⊆ Set.range (x₁ ≫ v₁ ≫ jκ) := by
    rintro z ⟨o, ho⟩
    have e1 : (y ≫ v ≫ j ≫ f) o = o := by rw [hy]; rfl
    have e2 : (y ≫ v ≫ j ≫ f) o = specMapOfRingHom₂ φ (fκ z) := by
      calc (y ≫ v ≫ j ≫ f) o = f ((y ≫ v ≫ j) o) := by simp only [Scheme.Hom.comp_apply]
        _ = f (iκ z) := by rw [ho]
        _ = (iκ ≫ f) z := by simp only [Scheme.Hom.comp_apply]
        _ = _ := by rw [sq.w, Scheme.Hom.comp_apply]
    refine ⟨fκ z, iκ.isEmbedding.injective ?_⟩
    calc iκ ((x₁ ≫ v₁ ≫ jκ) (fκ z)) = (x₁ ≫ gV ≫ v ≫ j) (fκ z) := by
          rw [← Scheme.Hom.comp_apply, hmv]; simp only [Category.assoc]
      _ = (y ≫ v ≫ j) (specMapOfRingHom₂ φ (fκ z)) := by
          rw [← Category.assoc, hx₁g]; simp only [Category.assoc, Scheme.Hom.comp_apply]
      _ = iκ z := by rw [← e2, e1, ho]
  have w₁ : (DerivedArrowOver.cartesianArrow gV P).comp ρ gV 0 = ((DerivedArrowOver.cartesianArrow gV P).act ρ 0).comp (DerivedArrowOver.u gV) gV 0 :=
    (DerivedArrowOver.act_comp_u (DerivedArrowOver.cartesianArrow gV P) ρ (by simp)).symm
  have hρ₁ : IsRes (gV ⁻¹' Zer h) ((DerivedArrowOver.cartesianArrow gV P).act ρ 0) :=
    IsRes.isRes_preimage_of_isCartesianOfDegree (φ := DerivedArrowOver.u gV) hρ (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree gV P) w₁
  have hρ₁' : IsRes (Zer (fun i => fn gV (h i))) ((DerivedArrowOver.cartesianArrow gV P).act ρ 0) := by
    rw [zer_fn_eq_preimage gV h]; exact hρ₁
  have hχ := DerivedArrowOver.cart_isCartesianOfDegree iκ P'
  obtain ⟨e'₁, he'₁⟩ := (hχ.bij (v₁ ≫ jκ) ((v₁ ≫ jκ) ≫ iκ) rfl 0 0 (by simp) _).2
    ((DerivedArrowOver.cartesianArrow gV P).comp e' ((v₁ ≫ jκ) ≫ iκ) 0 hmv (by simp))
  beta_reduce at he'₁
  have ce'₁ : e'₁.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (k := 0) rfl (by simp)
    (by rw [he'₁]; exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree gV P) he' _ _) hχ
  have hc₁ : e'₁.act ((DerivedArrowOver.cartesianArrow iκ P').act c 0) 0 = (DerivedArrowOver.cartesianArrow gV P).act ρ 0 := by
    rw [DerivedArrowOver.act_act e'₁ (DerivedArrowOver.cartesianArrow iκ P') c (a := 0) (b := 0) (d := 0) rfl (by simp) (by simp) (by simp), he'₁, ← hc,
      DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow gV P) e' c (a := 0) (b := 0) (d := 0) hmv (by simp) (by simp) (by simp)]
  obtain ⟨b₁, hb₁⟩ := (hχ.bij (𝟙 Xκ) iκ (Category.id_comp _) (2 * n) (2 * n) (by simp) Jκ).2
    (aκ.comp b iκ (2 * n) (Category.comp_id _) (by simp))
  beta_reduce at hb₁
  have hv'₁ : VanOn ((derivedEtalePullback Λ iκ).obj P') (Set.range (x₁ ≫ v₁ ≫ jκ))ᶜ := by
    have := VanOn.pull hχ hv'
    rw [Set.preimage_compl] at this
    exact van_mono this (Set.compl_subset_compl.mpr hvan)
  have hζ₁ : Prim (l ^ k) (cn (v₁ ≫ jκ ≫ fκ) (φ ζ)) := (hζ.map φ).cn _
  have hζV := (hζ.map (Scheme.ΓSpecIso (.of O)).inv.hom).fn (v ≫ j ≫ f)
  have ez : cn (v₁ ≫ jκ ≫ fκ) (φ ζ) = fn gV (fn (v ≫ j ≫ f) ((Scheme.ΓSpecIso (.of O)).inv ζ)) := by
    show _ = fn (gV ≫ v ≫ j ≫ f) _
    rw [hmaps]
    show _ = fn (v₁ ≫ jκ ≫ fκ) (fn (specMapOfRingHom₂ φ) _)
    rw [ChartBaseChange₂.pullback_section_specMap]; rfl
  have hT := indep_thom_nat hζV (DerivedArrowOver.u gV) (DerivedArrowOver.cartesianArrow gV P) w₁ hζ₁ ez (t := h) (t' := fun i => fn gV (h i))
    (fun _ => rfl) hρ₁' hρ
  refine ⟨V₁, v₁, fun i => fn gV (h i), x₁, hx₁, inferInstance, hsec, hch₁, hz₁, _, _, hρ₁', _, e'₁, b₁,
    (DerivedArrowOver.cartesianArrow iκ P').act c 0, ce'₁, hv'₁, ?_, hc₁, ?_⟩
  · apply hχ.shiftedHom_cancel
    have E1 := congrArg toSchemeWithComplexHom hb₁
    have E2 := congrArg toSchemeWithComplexHom he'₁
    have E3 := congrArg toSchemeWithComplexHom wa
    have E4 := congrArg toSchemeWithComplexHom hb
    have E5 := congrArg toSchemeWithComplexHom hT
    have E6 := congrArg toSchemeWithComplexHom (DerivedArrowOver.cst_comp (f := v₁) (g := jκe) (ModuleCat.of Λ Λ) rfl)
    have E7 := congrArg toSchemeWithComplexHom (DerivedArrowOver.cst_comp (f := gV) (g := v) (ModuleCat.of Λ Λ) hgv)
    simp only [toSchemeWithComplexHom_comp] at E1 E2 E3 E4 E5 E6 E7 ⊢
    have E8 : toSchemeWithComplexHom (DerivedArrowOver.u (Λ := Λ) v₁) ≫ toSchemeWithComplexHom (DerivedArrowOver.u (Λ := Λ) jκe) = toSchemeWithComplexHom (DerivedArrowOver.u (Λ := Λ) gV) ≫ toSchemeWithComplexHom (DerivedArrowOver.u (Λ := Λ) v) :=
      E6.trans E7.symm
    simp only [Category.assoc] at E4 ⊢
    rw [E1, ← Category.assoc (toSchemeWithComplexHom eκ), E3, Category.assoc, ← Category.assoc (toSchemeWithComplexHom (DerivedArrowOver.u v₁)), E8, Category.assoc,
      E4, E2, ← Category.assoc (toSchemeWithComplexHom (thom (l ^ k) hζ₁ _ hρ₁')), E5, Category.assoc]
  · rw [DerivedArrowOver.act_act aκ b c (a := 2 * n) (b := 2 * n) (d := 2 * n) (Category.comp_id iκ) (by simp) (by simp) (by simp),
      DerivedArrowOver.act_act b₁ (DerivedArrowOver.cartesianArrow iκ P') c (a := 0) (b := 2 * n) (d := 2 * n) (Category.id_comp iκ) (by simp) (by simp) (by simp), hb₁]

end VanishingFibrePoint
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles

theorem ptLift (Λ : Type) [CommRing Λ] (l : ℕ) : PtLift Λ l := by
  intro k _ O K _ _ _ hT hl ζ hζ n X V Xs Xe f hf j _ _ is fs sqs ie fe sqe Vs Ve js jse specialOpenSquare je jee sqw _ _
    J Js Je e es ee he hes hee as ae was wae V' v _ h y hy hch hz x hx
  have : IsProper f := hf.isProper
  have hy' : (y ≫ v ≫ j) ≫ f = 𝟙 _ := by simpa only [Category.assoc] using hy
  have : IsClosedImmersion y := EtaleClosedSection.sec_closed (v ≫ j ≫ f) y hy
  have : IsClosedImmersion (y ≫ v ≫ j) := EtaleClosedSection.sec_closed f (y ≫ v ≫ j) hy'
  obtain ⟨P, ρ, hρ, P', e', c, he', hv', hc⟩ := ChartBaseChange₂.exists_data (Λ := Λ) (v ≫ j) y
  have hρ' : IsRes (Zer h) ρ := by rw [hz]; exact hρ
  have hE : ((DerivedArrowOver.u v).comp e (v ≫ j) 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cst_isCartesianOfDegree _) he.1 rfl (by simp)
  have hT' : IsClosed (Set.range (y ≫ v ≫ j)) := (y ≫ v ≫ j).isClosedEmbedding.isClosed_range
  have hr : Set.range (y ≫ v ≫ j) ⊆ Set.range (v ≫ j) := by
    rintro _ ⟨p, rfl⟩; exact ⟨y p, by simp⟩
  have hg : ∀ z : GPt X, z.pt ∈ Set.range (y ≫ v ≫ j) → ∃! w : Sp z.Ω ⟶ V', w ≫ (v ≫ j) = z.x :=
    fun z hz' => ind_lift_open _ z (hr hz')
  obtain ⟨b, hb, -⟩ := excision hT' hg hv' (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero he) he' hE (2 * n)
    (thom (l ^ k) ((hζ.map (Scheme.ΓSpecIso (.of O)).inv.hom).fn (v ≫ j ≫ f)) h hρ')
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : IsOpenImmersion (specMapOfRingHom₂ (algebraMap O K)) := hT.op
  have hw₁ : (specMapOfRingHom₂ (algebraMap O K) ≫ y ≫ v ≫ j) ≫ f = 𝟙 _ ≫ specMapOfRingHom₂ (algebraMap O K) := by
    simp only [Category.assoc, hy, Category.comp_id, Category.id_comp]
  have hw₂ : (specMapOfRingHom₂ (algebraMap O K) ≫ y ≫ v) ≫ j = sqe.lift _ _ hw₁ ≫ ie := by
    rw [sqe.lift_fst]; simp only [Category.assoc]
  have hx₂ : sqw.lift _ _ hw₂ ≫ jee = specMapOfRingHom₂ (algebraMap O K) ≫ y ≫ v := sqw.lift_fst _ _ _
  obtain ⟨V₁, v₁, h₁, x₁, hx₁, H₁⟩ := VanishingFibrePoint.fibPt (residue O) hζ n f j is fs sqs js jse specialOpenSquare e es as was v h y hy hch
    hz hρ' c he' hv' hc b hb x hx
  obtain ⟨V₂, v₂, h₂, x₂, -, H₂⟩ := VanishingFibrePoint.fibPt (algebraMap O K) hζ n f j ie fe sqe je jee sqw e ee ae wae v h y hy
    hch hz hρ' c he' hv' hc b hb _ hx₂
  exact ⟨b.act c (2 * n), ⟨V₁, v₁, h₁, x₁, hx₁, H₁⟩, V₂, v₂, h₂, x₂, H₂⟩

theorem specializationOfFunctional_holds (Λ : Type) [CommRing Λ] (l : ℕ) : SpecializationOfFunctional Λ l := specializationOfFunctional_of_chart_of_lift Λ l chartO (ptLift Λ l)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ)
namespace StalkVanishingOfModelProperties

theorem locEqn (hM : ModelProperties Λ l) : LocEqn Λ l :=
  LocalEquationExistence.locEqn_of Λ l (SpecialFibreEquationProof.spEqn l) (LocalRelationsAssembly.relAll_of Λ l hM)

theorem partId (hM : ModelProperties Λ l) (hF : LocFin Λ l) (hI : PartIdent Λ l) : PartId Λ l :=
  PartIdentification.partId_of Λ l (LocalDataOfEquationAndFiniteness.locDat_of Λ l (locEqn Λ l hM) hF) hI

theorem stalkVanishingOfLocalData_of_modelProperties (hM : ModelProperties Λ l) (hE : LcEx Λ l) (hF : LocFin Λ l) (hI : PartIdent Λ l) : StalkVanishingOfLocalData Λ l :=
  StalkVanishingAssembly.stalkVanishingOfLocalData_of_hypotheses Λ l (divNbhd l) hE (fibSpl Λ l hM) (partId Λ l hM hF hI)

end StalkVanishingOfModelProperties
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Topology
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem locFin_ge (hF : FibFinQ Λ l) : ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
    (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
    ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' → ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V')
    ⦃Xs Gs Γs : SmallScheme₂⦄ (is : Xs ⟶ L.X) (fs : Xs ⟶ Sp (ResidueField O))
    (_ : IsPullback is fs L.f (specMapOfRingHom₂ (residue O))) (ig : Gs ⟶ L.G) (p₂s : Gs ⟶ Xs) (_ : IsPullback ig p₂s L.p₂ is)
    (jΓs : Γs ⟶ Gs) [IsOpenImmersion jΓs] (iΓ : Γs ⟶ (γ.Γo V' V).toScheme) (_ : IsPullback iΓ jΓs L.jΓ ig)
    ⦃QΓ : D Λ Γs⦄, QΓ.IsLE 0 → VanOn QΓ (iΓ.base ⁻¹' ((γ.Γo V' V).ι.base ⁻¹' (γ.c₁.base ⁻¹' Z)))ᶜ →
    ∀ ⦃QG : D Λ Gs⦄ (eQ : DerivedArrowOver jΓs 0 QΓ QG), eQ.IsExt0 → QG.IsGE 0 → ∀ ⦃PZ : D Λ Xs⦄ (φZ : DerivedArrowOver p₂s 0 QG PZ),
    φZ.IsPush → PZ.IsLE 0 := by
  intro O K _ _ _ _ _ hl hL A γ n s Z _ hY V V' hV hV' _ _ L Xs Gs Γs is fs sqs ig p₂s sq₂ jΓs _ iΓ sqΓ QΓ hQle hvan
    QG eQ heQ hQge PZ φZ hφZ
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have : IsQuasiCompactSeparated (Sp (ResidueField O)) := ⟨inferInstance, inferInstance⟩
  have : IsProper fs := (L.pf.bc (residue O) sqs).isProper
  have : IsQuasiCompactSeparated Xs := IsQuasiCompactSeparated.of_hom fs
  have := L.pr₂
  have : IsProper p₂s := MorphismProperty.of_isPullback sq₂ inferInstance
  have hpbc : UniversalPushforwardBaseChange Λ p₂s := by
    intro X₁ S₁ S' _ _ p₁ a b h g
    exact L.pb₂ p₁ (a ≫ ig) (b ≫ is) (h.paste_horiz sq₂) g
  have : QΓ.IsLE 0 := hQle
  have : QG.IsLE 0 := isLE_of_isExt0 heQ 0
  let Zp : Set Γs := iΓ.base ⁻¹' ((γ.Γo V' V).ι.base ⁻¹' (γ.c₁.base ⁻¹' Z))
  have hZp : IsClosed Zp :=
    ((hY.cl.preimage γ.c₁.continuous).preimage (γ.Γo V' V).ι.continuous).preimage iΓ.continuous
  have hE : IsLocallyClosed (jΓs.base '' Zp) :=
    hZp.isLocallyClosed.image jΓs.isOpenEmbedding.isInducing jΓs.isOpenEmbedding.isOpen_range.isLocallyClosed
  have hvE := ExtensionByZeroVanishingFinite.vanOn_extensionByZero₂ jΓs Zp hvan eQ heQ
  have hcl : ∀ x : Sp (ResidueField O) ⟶ s.Y.toScheme, x ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) →
      {t : (pullback γ.c₂ (x ≫ s.Y.ι) : SmallScheme₂) |
        γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) t) ∈ Z ∩ (s.Y : Set A.M)}.Finite := by
    intro x hx
    obtain ⟨S, -, hcov, -⟩ := (hF O K hl hL A γ s Z hY).2 x hx
    refine ((S.finite_toSet.image fun w => w.1 (closedPoint (ResidueField O)))).subset ?_
    intro t ht
    obtain ⟨w, hw, e⟩ := hcov t ht
    exact ⟨w, hw, e⟩
  exact ClosedPointDegreeBounds.isLE_of_closed fs PZ 0 fun x hx =>
    SectionsCoverFibreBound.fibre_le fs p₂s hpbc 0 φZ hφZ _ hE hvE x hx
      (ExtensionByZeroVanishingFinite.fin_E A γ s Z V V' hV hV' L is fs sqs ig p₂s sq₂ jΓs iΓ sqΓ hcl x hx)

theorem locFin_of (hF : FibFinQ Λ l) : LocFin Λ l := locFin_ge Λ l hF

theorem locFin {k : ℕ} [Coef Λ l k] : LocFin Λ l := locFin_of Λ l (fibFinQ_of Λ l (mdApi Λ l))

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k]
include k
theorem purity_normalised : ConcentratedInDegreeTwo Λ l := purN_of_smooth_purity_and_trOpen (smoothDivisorPurity_holds Λ l) (mdApi Λ l) (pcApi Λ) (trOpen l)
theorem lcExM : LcEx Λ l := lcEx Λ l (k := k) (pcApi Λ) (mdApi Λ l) (opDefM Λ l) (shrInd Λ l k) (wtEx_holds Λ)
  (UnitaryCusps.cohT_of Λ l (mdApi Λ l) (opDefM Λ l) (shrInd Λ l k))
theorem symLcM : SymLc Λ l := SymmetryOfGenericFibre.symLc_of_gen (specializationOfFunctional_holds Λ l)
  (GenericSymmetryDeduction.symGen_of (symK_holds Λ l) (genericFibreWeightsAgree_of_modelProperties Λ l (mdApi Λ l) (opDefM Λ l)) (weightUniqueness_holds Λ) (weightBaseChange_holds Λ) (opDefM Λ l))
theorem localDataVanishing_holds : LocalDataVanishing Λ l := localDataVanishing_of Λ l (smoothDivisorPurity_holds Λ l) (symLcM Λ l k)
  (transposeVanishesOnDivisor_of Λ l (resVan Λ l k) (weights_eq_lift_counts Λ l k) (weightUniqueness_holds Λ) (gcExM Λ l) (opDefM Λ l))
theorem shK_of_part (hB : PartB Λ l) (hR : PartRed Λ l) : ShK Λ l :=
  have hSG : SheafG Λ l := sheafG_of_modelProperties Λ l (purity_normalised Λ l k) (mdApi Λ l)
  have hC : SpecialFibreStalkCondition Λ l := specialFibreStalkCondition_of Λ l (StalkVanishingOfModelProperties.stalkVanishingOfLocalData_of_modelProperties (Λ := Λ) (l := l) (mdApi Λ l) (lcExM Λ l k)
    (locFin (Λ := Λ) (l := l) (k := k)) (partIdent_of Λ l hB hR)) (localDataVanishing_holds Λ l k)
  shK_of Λ l (pcApi Λ) (mdApi Λ l) (opDefM Λ l) (operatorDiagonal_holds Λ l)
    (shY_of_parts Λ l (k := k) (pcApi Λ) (mdApi Λ l) (purity_normalised Λ l k) hSG (stalkA_of Λ l (purity_normalised Λ l k) hSG hC)) (liftOfObstructionVanishing_holds Λ)
end NearbyCycles
end
end
section
open EtaleCohomologyTheory
namespace NearbyCycles
theorem operatorU_holds (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : OpU Λ l :=
  opU_of_pieceRestriction (Λ := Λ) (l := l) (k := k) (PointwiseLocalisationCartesian.pieceRestrictionNaturality_holds Λ) (SpecialFibreRestrictionProof.pwRes Λ l) (pwPull Λ l (PointwiseLocalisationCartesian.pieceRestrictionNaturality_holds Λ))
    (PieceRestrictionPushforward.pwPush Λ l (PointwiseLocalisationCartesian.pieceRestrictionNaturality_holds Λ))
end NearbyCycles
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing

theorem csVan (Λ : Type) [CommRing Λ] (l : ℕ) (hT : ThTr Λ) : CsVan Λ l := by
  intro k _ O K _ _ _ _ _ hl hLP A γ n s Z _ hY V V' hV hV' aV aV' L S hθ0 Cs g p hC jC _ hg hp J₁ e₁ he₁ ψ hψ
    P₁ φ₁ χ₁ hbc₁ ε hε u₁ hu₁ Q₁ eQ₁ heQ₁ θG₁ hθG₁ Z₁ φZ₁ hφZ₁ θ₁ hθ₁
  have : IsAlgClosed (ResidueField O) := Trait.cl' (O := O) (K := K)
  have := S.sm
  have := S.specialOpen_isOpenImmersion
  have := S.ojΓ
  have hfs : IsProj S.fs := L.pf.bc _ S.sqs
  have : IsProper S.fs := hfs.isProper
  have h0 : SmoothOfRelativeDimension S.n (L.j ≫ L.f) := by rw [L.hj]; infer_instance
  have : SmoothOfRelativeDimension S.n (S.js ≫ S.fs) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange S.n).of_isPullback (S.specialOpenSquare.paste_vert S.sqs) h0
  have : Smooth (S.js ≫ S.fs) := SmoothOfRelativeDimension.smooth S.n _
  have : LocallyOfFiniteType (S.js ≫ S.fs) := inferInstance
  have : Smooth (V.ι ≫ A.f) := SmoothOfRelativeDimension.smooth S.n _
  have : IsProper S.p₂s := MorphismProperty.of_isPullback S.sq₂ L.pr₂
  have hP₂ : UniversalPushforwardBaseChange Λ S.p₂s := L.pb₂.bc S.sq₂
  have : IsAffine V.toScheme := aV
  have : IsAffineHom S.is := MorphismProperty.of_isPullback S.sqs.flip inferInstance
  have : IsAffineHom S.jse := MorphismProperty.of_isPullback S.specialOpenSquare.flip inferInstance
  have : IsAffine S.Vs := isAffine_of_isAffineHom S.jse
  have : IsQuasiCompactSeparated S.Vs := IsQuasiCompactSeparated.of_isAffine
  have : IsProper L.f := L.pf.isProper
  have : IsQuasiCompactSeparated L.X := IsQuasiCompactSeparated.of_hom L.f
  have : IsQuasiCompactSeparated S.Xs := IsQuasiCompactSeparated.of_hom S.fs
  have hφs : S.φs.IsPush := (L.pb₂.baseChangeAlong_of_properBaseChange S.is) S.φs L.φ S.ag S.χ S.bc (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero L.hG) L.hφ
  have hpb : UniversalPushforwardBaseChange Λ γ.c₂ := γ.properBaseChange_leg₂ hY.pb
  have : IsProper p := MorphismProperty.of_isPullback hC γ.pr₂
  have hPp : UniversalPushforwardBaseChange Λ p := hpb.bc hC
  have : IsQuasiCompactSeparated Cs := IsQuasiCompactSeparated.of_hom p
  have hφ₁ : φ₁.IsPush := (hpb.baseChangeAlong_of_properBaseChange (S.jse ≫ V.ι)) φ₁ _ ψ χ₁ hbc₁ (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero L.hC)
    (derivedPushArrow_push γ.c₂ (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero L.hC))
  have hMd := mdApi Λ l O K hl hLP
  have hN : TopologicalSpace.NoetherianSpace γ.C.M := (hMd.1 γ.C).1
  have : CompactSpace (γ.Γo V' V).toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : IsAffineHom S.ig := MorphismProperty.of_isPullback S.sq₂.flip inferInstance
  have : IsAffineHom S.iΓ := MorphismProperty.of_isPullback S.sqΓ.flip inferInstance
  have : CompactSpace S.Γs := QuasiCompact.compactSpace_of_compactSpace S.iΓ
  have : QuasiCompact jC := quasiCompact_of_compactSpace jC
  have hfin : ∀ x : Sp (ResidueField O) ⟶ S.Vs, x ≫ S.js ≫ S.fs = 𝟙 _ →
      {a : Sp (ResidueField O) ⟶ S.Γs | a ≫ jC ≫ p = x}.Finite := by
    intro x hx
    simpa only [hp] using SecondSideSquares.fin_s2 hLP γ s hY.qf hV hV' L S.is S.fs S.sqs S.js S.jse S.specialOpenSquare S.ig S.p₂s S.sq₂
      S.jΓs S.iΓ S.sqΓ S.q₂s S.hq₂ S.secondProjection_comm x hx
  have sqG : IsPullback (pullback.fst S.p₂s S.js) (pullback.snd S.p₂s S.js) S.p₂s S.js :=
    IsPullback.of_hasPullback S.p₂s S.js
  set gG := pullback.fst S.p₂s S.js with hgG
  set p₂ := pullback.snd S.p₂s S.js with hp₂
  set j₂ := pullback.lift S.jΓs S.q₂s S.hq₂ with hj₂
  have hj : j₂ ≫ gG = S.jΓs := pullback.lift_fst _ _ _
  have hj2 : j₂ ≫ p₂ = S.q₂s := pullback.lift_snd _ _ _
  have : IsOpenImmersion gG := MorphismProperty.of_isPullback sqG.flip S.specialOpen_isOpenImmersion
  have : IsProper p₂ := MorphismProperty.of_isPullback sqG inferInstance
  have : IsOpenImmersion (j₂ ≫ gG) := by rw [hj]; exact S.ojΓ
  have : IsOpenImmersion j₂ := IsOpenImmersion.of_comp j₂ gG
  have hPp₂ : UniversalPushforwardBaseChange Λ p₂ := hP₂.bc sqG
  have : IsQuasiCompactSeparated (pullback S.p₂s S.js) := IsQuasiCompactSeparated.of_hom p₂
  have hbQΓ : Bdd S.QΓ := MiddleDegreeVanishing.LocalisedPushforwardBounded.bdd_res S.hρΓ ⟨0, inferInstance⟩
  have hbQ : Bdd S.QG := bdd_of_isExt0_of_bdd S.heQ hbQΓ
  obtain ⟨J₂, e₂, ψ₂, P₂, φ₂, χ₂, u₂, Q₂, eQ₂, θG₂, Z₂, φZ₂, θ₂, he₂, hψ₂, hbc₂, hφ₂, hu₂, heQ₂, hb₂, hφZ₂, hθ₂,
    h0₂⟩ := SecondSideRestriction.res_side sqG j₂ hj S.special_isExtensionByZero S.es hφs (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero S.special_isExtensionByZero) S.us S.heQ S.θG
      (kummerGysinArrow (l ^ k) S.hζΓ (fn S.q₁s S.t') S.hρΓ) S.hθG S.hφZ hbQ S.θ S.hθ hθ0
  have hpush : (A.φΨ Λ).IsPush := (hMd.1 A).2.2.2.1
  have heta := LiftedPointFrames.eta_spec hpush
  have hcart : ((DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)).comp (A.eta Λ) V.ι 0).IsCartesianOfDegree := hMd.2.2.2.2 A V.ι (A.eta Λ) heta
  have sqC : IsPullback S.iΓ jC (γ.Γo V' V).ι g :=
    SecondSideSquares.sq_c (SecondSideSquares.sq_q L.h₂ S.specialOpenSquare S.sq₂ S.sqΓ S.hq₂ S.secondProjection_comm) L.hq₂ hC hg hp
  have sqΓ2 : IsPullback (𝟙 S.Γs) j₂ S.jΓs gG := by
    have h := (SecondSideRestriction.isPullback_id_of_mono j₂ gG).flip
    rwa [hj] at h
  have hw : ∀ x : Sp (ResidueField O) ⟶ S.Vs, x ≫ S.js ≫ S.fs = 𝟙 _ → ∃ m : (Sp (ResidueField O) ⟶ S.Γs) → Λ,
      IsStalkWeight jC e₁ φ₁ u₁ x (DerivedArrowOver.u x) m ∧ IsStalkWeight j₂ e₂ φ₂ u₂ x (DerivedArrowOver.u x) m := by
    intro x _
    obtain ⟨m₀, hm1, hm2⟩ := L.wt (ResidueField O) (x ≫ S.jse)
    refine ⟨fun a => m₀ (a ≫ S.iΓ), ?_, ?_⟩
    · have e1 : (x ≫ S.jse) ≫ V.ι = x ≫ S.jse ≫ V.ι := Category.assoc _ _ _
      have h0 : ((DerivedArrowOver.u x).comp ε (x ≫ S.jse ≫ V.ι) 0).comp (A.eta Λ) (x ≫ S.jse ≫ V.ι) 0 =
          DerivedArrowOver.u (x ≫ S.jse ≫ V.ι) := by
        rw [PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u x) ε (A.eta Λ) rfl (Category.comp_id _) (Category.comp_id _) rfl, hε, DerivedArrowOver.cst_comp]
      have hs : (A.frm Λ (x ≫ S.jse ≫ V.ι)).comp (A.eta Λ) (x ≫ S.jse ≫ V.ι) 0 = DerivedArrowOver.u (x ≫ S.jse ≫ V.ι) :=
        Classical.epsilon_spec (p := fun e : DerivedArrowOver (x ≫ S.jse ≫ V.ι) 0 (done Λ (Sp (ResidueField O))) (A.Ψ Λ) =>
          e.comp (A.eta Λ) (x ≫ S.jse ≫ V.ι) 0 = DerivedArrowOver.u (x ≫ S.jse ≫ V.ι)) ⟨_, h0⟩
      have hfr : A.frm Λ (x ≫ S.jse ≫ V.ι) = (DerivedArrowOver.u x).comp ε (x ≫ S.jse ≫ V.ι) 0 :=
        FrameUniqueness.frm_uniq A V.ι hcart (x ≫ S.jse ≫ V.ι) (x ≫ S.jse) e1 _ _ (hs.trans h0.symm)
      rw [e1, hfr] at hm1
      exact weightBaseChange_holds Λ γ.c₂ p (S.jse ≫ V.ι) g hC (γ.Γo V' V).ι jC S.iΓ sqC L.eC e₁ ψ L.hC he₁ hψ
        (derivedPushArrow γ.c₂ L.JC) φ₁ χ₁ hbc₁ ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ L.κC) (𝟙 _) 0) u₁ ε hu₁ x (DerivedArrowOver.u x) m₀ hm1
    · have eF : (x ≫ S.js) ≫ S.is = (x ≫ S.jse) ≫ L.j := by
        rw [Category.assoc, Category.assoc, S.specialOpenSquare.w]
      have hfr : ((DerivedArrowOver.u x).comp S.es (x ≫ S.js) 0).comp S.as ((x ≫ S.jse) ≫ L.j) 0 (by rw [← eF]) =
          (DerivedArrowOver.u (x ≫ S.jse)).comp L.eV ((x ≫ S.jse) ≫ L.j) 0 := by
        rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u x) S.es S.as (fg := S.js ≫ S.is) (a := 0) (b := 0) (c := 0) rfl rfl
            (by rw [← eF, Category.assoc]) (by omega) (by omega) (by omega), S.has,
          ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u x) (DerivedArrowOver.u S.jse) L.eV (ef := x ≫ S.jse) (a := 0) (b := 0) (c := 0) rfl
            (by rw [S.specialOpenSquare.w]) rfl (by omega) (by omega) (by omega), DerivedArrowOver.cst_comp]
      rw [← hfr] at hm2
      have H1 := (TransposeSpecialWeights.isWtS_comp_iff L.jΓ L.eG L.φ L.u eF.symm ((DerivedArrowOver.u x).comp S.es (x ≫ S.js) 0) S.as eF rfl _).1 hm2
      have H2 := weightBaseChange_holds Λ L.p₂ S.p₂s S.is S.ig S.sq₂ L.jΓ S.jΓs S.iΓ S.sqΓ L.eG S.eGs S.ag L.hG S.special_isExtensionByZero S.hag L.φ
        S.φs S.χ S.bc L.u S.us S.as S.hus (x ≫ S.js) ((DerivedArrowOver.u x).comp S.es (x ≫ S.js) 0) m₀ H1
      have H3 := weightBaseChange_holds Λ S.p₂s p₂ S.js gG sqG S.jΓs j₂ (𝟙 _) sqΓ2 S.eGs e₂ ψ₂ S.special_isExtensionByZero he₂ hψ₂ S.φs φ₂ χ₂ hbc₂
        S.us u₂ S.es hu₂ x (DerivedArrowOver.u x) _ H2
      simpa only [Category.comp_id] using H3
  exact hT (ResidueField O) (S.js ≫ S.fs) p p₂ hPp hPp₂ jC j₂ (by rw [hp, hj2]) hfin e₁ e₂ he₁ he₂ φ₁ φ₂ hφ₁ hφ₂
    u₁ u₂ hw (kummerGysinArrow (l ^ k) S.hζΓ (fn S.q₁s S.t') S.hρΓ) hbQΓ eQ₁ eQ₂ heQ₁ heQ₂ θG₁ θG₂ hθG₁ hb₂ φZ₁ φZ₂ hφZ₁ hφZ₂
    θ₁ θ₂ hθ₁ hθ₂ h0₂

end NearbyCycles
end
end
section
noncomputable section
namespace UnitaryCusps
open NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem csPur : ThomClassFactorization Λ l := by
  intro k _
  exact SpecialFibrePurityFactorisation.csPur_of Λ l (SpecialFibrePurityFactorisation.gammaThomClassFactorisation_of Λ l
    (SpecialFibrePurity.vsPur Λ l (purN_of_smooth_purity_and_trOpen (smoothDivisorPurity_holds Λ l) (mdApi Λ l) (pcApi Λ) (trOpen l)))) k
end UnitaryCusps
end
end
section
open EtaleCohomologyTheory
namespace NearbyCycles
theorem lift_operator_of_zero_on_divisor (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : ShK Λ l :=
  shK_of_part Λ l k (partB_of_thomClassFactorization Λ l (operatorU_holds Λ l k) (csVan Λ l (thTr Λ)) (UnitaryCusps.csPur Λ l)) (partRed Λ l)
end NearbyCycles
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace ProEtaleCohomologyColimit
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}

theorem isCohomologyColimitAt_of_isProEtale (hU : SquareMapLaws Λ) (H : NearbyCycleTower.TwHyp Λ A) (tw : ModificationTower ν Δ S d μ) (s s₀ : TruncationPiece μ.B.M) {T : SmallScheme₂}
    (g : T ⟶ μ.B.M) (hg : IsProEt g) (hC : tw.IsPieceColimit (tw.P s) s₀ g) :
    IsCohomologyColimitAt Λ (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) g := by
  have hΦ : ∀ m n, Function.Bijective (cohomologyMapOfSquare (tw.φ s m) (pullback.fst (tw.os m).r g) g (pullback.snd _ _)
      pullback.condition.symm n n (zero_add n)) := fun m n =>
    hU.bij (tw.φ s m) _ _ _ (IsPullback.of_hasPullback (tw.os m).r g) (bcAlong_of_isProEt _ g hg)
      (NearbyCycleTower.bdd_piece_nearbyCycles H _ _) (NearbyCycleTower.phi_push tw s H m) n
  have hZ : ∀ m n, Function.Bijective (cohomologyMapOfSquare (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀
      (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)) (pullback.fst (tw.os m).r g) g (pullback.snd _ _)
      pullback.condition.symm n n (zero_add n)) := fun m n =>
    hU.bij _ _ _ _ (IsPullback.of_hasPullback (tw.os m).r g) (bcAlong_of_isProEt _ g hg)
      (NearbyCycleTower.bdd_piece_nearbyCycles H _ _) (NearbyCycleTower.lo_pre_psi_isPush tw s₀ H m) n
  have kb : ∀ m n (y : PullbackHypercohomologyAlong (tw.W s m) g n),
      cohomologyMapOfSquare (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd))
        (pullback.fst (tw.os m).r g) g (pullback.snd _ _) pullback.condition.symm n n (zero_add n)
        ((auxTermNine Λ (tw.β s s₀ m) g).act y n) =
      cohomologyMapOfSquare (TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id _)) (pullback.fst (tw.os m).r g)
        (pullback.fst (tw.os m).r g) (𝟙 _) (by simp) n n (zero_add n)
        (cohomologyMapOfSquare (tw.φ s m) (pullback.fst (tw.os m).r g) g (pullback.snd _ _) pullback.condition.symm n n (zero_add n) y) := by
    intro m n y
    have e1 := hU.comp (Category.comp_id (tw.os m).r) (add_zero (0 : ℤ))
      (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)) (tw.β s s₀ m)
      (pullback.fst (tw.os m).r g) g g (pullback.snd _ _) (𝟙 _) (pullback.snd _ _) pullback.condition.symm (by simp)
      pullback.condition.symm (Category.comp_id _) n n n (zero_add n) (zero_add n) (zero_add n) y
    have e2 := hU.comp (Category.id_comp (tw.os m).r) (add_zero (0 : ℤ))
      (TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id _)) (tw.φ s m)
      (pullback.fst (tw.os m).r g) (pullback.fst (tw.os m).r g) g (𝟙 _) (pullback.snd _ _) (pullback.snd _ _) (by simp)
      pullback.condition.symm pullback.condition.symm (Category.id_comp _) n n n (zero_add n) (zero_add n) (zero_add n) y
    rw [← hU.auxTermNine, e1, NearbyCycleTower.beta_spec tw s s₀ H m]
    exact e2.symm
  have kr : ∀ m m' (h : m ≤ m') n (y : PullbackHypercohomologyAlong (tw.W s m) g n),
      cohomologyMapOfSquare (tw.φ s m') (pullback.fst (tw.os m').r g) g (pullback.snd _ _) pullback.condition.symm n n (zero_add n)
        ((auxTermNine Λ (tw.ρ s m m' h) g).act y n) =
      cohomologyMapOfSquare (TruncationPiece.lo (tw.P s m') (tw.P s m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd))
        (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g) (tw.ζ g m m' h) (pullback.lift_fst _ _ _) n n
        (zero_add n)
        (cohomologyMapOfSquare (tw.φ s m) (pullback.fst (tw.os m).r g) g (pullback.snd _ _) pullback.condition.symm n n (zero_add n) y) := by
    intro m m' h n y
    have e1 := hU.comp (Category.comp_id (tw.os m').r) (add_zero (0 : ℤ)) (tw.φ s m') (tw.ρ s m m' h)
      (pullback.fst (tw.os m').r g) g g (pullback.snd _ _) (𝟙 _) (pullback.snd _ _) pullback.condition.symm (by simp)
      pullback.condition.symm (Category.comp_id _) n n n (zero_add n) (zero_add n) (zero_add n) y
    have e2 := hU.comp (tw.st_r m m' h) (add_zero (0 : ℤ))
      (TruncationPiece.lo (tw.P s m') (tw.P s m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)) (tw.φ s m)
      (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g) g (tw.ζ g m m' h) (pullback.snd _ _) (pullback.snd _ _)
      (pullback.lift_fst _ _ _) pullback.condition.symm pullback.condition.symm (pullback.lift_snd _ _ _)
      n n n (zero_add n) (zero_add n) (zero_add n) y
    rw [← hU.auxTermNine, e1, NearbyCycleTower.rho_spec tw s H m m' h]
    exact e2.symm
  intro n
  refine ⟨fun z => ?_, fun m y hy => ?_⟩
  · obtain ⟨m, y', hy'⟩ := (hC n).1 z
    obtain ⟨y, rfl⟩ := (hΦ m n).2 y'
    exact ⟨m, y, (hZ m n).1 (by rw [kb]; exact hy')⟩
  · have h0 := kb m n y
    rw [hy, map_zero] at h0
    obtain ⟨m', h, hm'⟩ := (hC n).2 m _ h0.symm
    refine ⟨m', h, (hΦ m' n).1 ?_⟩
    rw [kr m m' h n y, hm', map_zero]
end ProEtaleCohomologyColimit
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem kzA (hU : SquareMapLaws Λ) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) : KzA Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw T _ g hg hC
  exact ProEtaleCohomologyColimit.isCohomologyColimitAt_of_isProEtale hU (NearbyCycleTower.twHyp_of_properties hP hM hO hl hL Δ) tw s s₀ g hg hC
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace OpenRangePullback
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem qs_opens {X : SmallScheme₂} [IsQuasiCompactSeparated X] [TopologicalSpace.NoetherianSpace X] (U : X.Opens) : IsQuasiCompactSeparated (U : SmallScheme₂) where
  qc := by
    have := U.ι.isOpenEmbedding.isInducing.noetherianSpace
    infer_instance
  sep := ⟨by rw [← terminal.comp_from U.ι]; have := (IsQuasiCompactSeparated.sep (X := X)).isSeparated_terminal_from; infer_instance⟩
theorem range_comp_subset_range_opens {P U X : SmallScheme₂} (a : P ⟶ X) (Y : X.Opens) (u : U ⟶ P) (hu : Set.range u = a ⁻¹' (Y : Set X)) :
    Set.range (u ≫ a) ⊆ Set.range Y.ι := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
  exact hu.le ⟨z, rfl⟩
theorem sqOf {P U X : SmallScheme₂} (a : P ⟶ X) (Y : X.Opens) (u : U ⟶ P) [IsOpenImmersion u] (hu : Set.range u = a ⁻¹' (Y : Set X)) :
    IsPullback (IsOpenImmersion.lift Y.ι (u ≫ a) (range_comp_subset_range_opens a Y u hu)) u Y.ι a :=
  IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac _ _ _).symm (by
    ext z
    rw [Scheme.Opens.opensRange_ι]
    exact (Set.ext_iff.1 hu z).symm)
theorem range_eq_preimage_of_isPullback₂ {P U V W : SmallScheme₂} {i : U ⟶ P} {q : U ⟶ V} {c : P ⟶ W} {u : V ⟶ W} (sq : IsPullback i q c u) :
    Set.range i = c ⁻¹' Set.range u := by
  rw [← Scheme.Pullback.range_fst c u]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨sq.isoPullback.hom z, by rw [← Scheme.Hom.comp_apply, sq.isoPullback_hom_fst]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨sq.isoPullback.inv z, by rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst]⟩
abbrev mkD {B : IntegralModel₂ O K} {T : SmallScheme₂} {g : T ⟶ B.M} (B' : IntegralModel₂ O K) [TopologicalSpace.NoetherianSpace B'.M] (r : B'.M ⟶ B.M)
    (d : B'.G ⟶ B.G) [IsIso d] (w : d ≫ B.g = B'.g ≫ r) (hsp : ∀ x, r x ∈ B.sp ↔ x ∈ B'.sp) (p : TruncationPiece B'.M)
    (hT : p.t.T = Set.univ) (hT' : p.t.T' = B'.sp) {P : SmallScheme₂} (a : P ⟶ B'.M) (ha : IsProEt a) (hF : ∀ t, a t ∉ p.F) {U : SmallScheme₂}
    (u : U ⟶ P) [IsOpenImmersion u] (hu : Set.range u = a ⁻¹' (p.Y : Set B'.M)) (b : U ⟶ T) (hb : b ≫ g = u ≫ a ≫ r) :
    PieceWithProEtaleTest B g where
  B' := B'
  r := r
  d := d
  w := w
  hsp := hsp
  p := p
  qs := qs_opens _
  hT := hT
  hT' := hT'
  P := P
  a := a
  ha := ha
  hF := hF
  U := U
  u := u
  v := IsOpenImmersion.lift p.Y.ι (u ≫ a) (range_comp_subset_range_opens a p.Y u hu)
  sq := sqOf a p.Y u hu
  b := b
  hb := by rw [← Category.assoc, (sqOf a p.Y u hu).w, hb, Category.assoc]
theorem exW {X' X : SmallScheme₂} (s : X' ⟶ X) (Y' : X'.Opens) (Y : X.Opens) (h : ∀ y ∈ Y', s y ∈ Y) :
    ∃ w : (Y' : SmallScheme₂) ⟶ Y, w ≫ Y.ι = Y'.ι ≫ s :=
  ⟨IsOpenImmersion.lift Y.ι (Y'.ι ≫ s) (by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
    exact h _ z.2), IsOpenImmersion.lift_fac _ _ _⟩
def rsL {X T T' : SmallScheme₂} (L : D Λ X) (ξ : T' ⟶ T) (a : T ⟶ X) (a' : T' ⟶ X) (h : ξ ≫ a = a') (n : ℤ) :
    PullbackHypercohomologyAlong L a n →ₗ[Λ] PullbackHypercohomologyAlong L a' n := (DerivedArrowOver.tr L ξ a a' h).actLinearMap n n
end OpenRangePullback
open OpenRangePullback NearbyCycleTower
theorem kzG (Λ : Type) [CommRing Λ] {l : ℕ} (hU : SquareMapLaws Λ) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) : KzG Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ _ _ hF hYY _ _ tw N hN T _ g hg hr hsy
  refine ⟨TorsionFreeChart.nonempty_schemes_over_piece_opens tw hN s s₀ hF hYY hsy g, fun x hx n => ?_⟩
  have H := twHyp_of_properties hP hM hO hl hL Δ
  have hB := bddPsi H
  have hA := H.ps
  have hno : ∀ B : IntegralModel₂ O K, TopologicalSpace.NoetherianSpace B.M := fun B => ((hM O K hl hL).1 B).1
  have hiso : ∀ m, IsIso (tw.os m).d := fun m => H.iso _ _ _
  have hsp : ∀ {μ' μ'' : ModelModification Λ A} (o : μ'.Over μ'') z, o.r z ∈ μ''.B.sp ↔ z ∈ μ'.B.sp := fun o z =>
    Set.ext_iff.1 (((hM O K hl hL).2.2.2.1 _ _ o.r o.d o.wd).2 (over_r_comp_f o)).2 z
  have hnF : ∀ z : μ.B.M, z ∈ s.Y → z ∉ s.F := fun z hz hzF => Set.disjoint_left.1 s.dj hzF hz
  have e : ∀ m (z : ↥(pullback (tw.os m).r g)), (tw.os m).r (pullback.fst (tw.os m).r g z) = g (pullback.snd (tw.os m).r g z) :=
    fun m z => by rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  have hpe : ∀ m, IsProEt (pullback.fst (tw.os m).r g) := fun m => hg.bc (IsPullback.of_hasPullback (tw.os m).r g).flip
  have hF1 : ∀ m z, (tw.os m).r (pullback.fst (tw.os m).r g z) ∉ s.F := fun m z => by
    rw [e]; exact hnF _ (hr ⟨_, rfl⟩)
  have op1 : ∀ m, IsOpenImmersion (x.i m ≫ x.u m) := fun m =>
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (x.sq m).flip inferInstance
  have rg1 : ∀ m, Set.range (x.i m ≫ x.u m) =
      pullback.fst (tw.os m).r g ⁻¹' (((s₀.wt (genericFibrePair _)).pre (tw.os m).r).Y : Set (tw.μs m).B.M) := fun m => by
    rw [range_eq_preimage_of_isPullback₂ (x.sq m), x.rg₀]
    ext z
    show g (pullback.snd (tw.os m).r g z) ∈ s₀.Y ↔ (tw.os m).r _ ∈ s₀.Y
    rw [e]
  have i1 : ∀ m, 𝟙 _ ≫ pullback.fst (tw.os m).r g = pullback.fst (tw.os m).r g ≫ 𝟙 _ := fun m => by simp
  have w0 : 𝟙 μ.B.G ≫ μ.B.g = μ.B.g ≫ 𝟙 μ.B.M := by simp
  have p2 : ∀ m, (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd).comp (psi Λ (𝟙 _) (𝟙 _) w0) (tw.os m).r 0 (Category.comp_id _) =
      psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd := fun m =>
    (psi_comp hA _ _ _ _ _ _ _ _ (by rw [Category.comp_id, (tw.os m).wd])).trans (psi_congr _ (Category.comp_id _) _ _)
  have p3 : ∀ m m' (h : m ≤ m'), (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd).comp
      (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd) (tw.os m').r 0 (tw.st_r m m' h) =
      psi Λ (tw.os m').r (tw.os m').d (tw.os m').wd := fun m m' h =>
    (psi_comp hA _ _ _ _ _ _ _ _ (by rw [d_comp, (tw.os m').wd])).trans (psi_congr _ (d_comp tw h) _ _)
  let X : ℕ → PieceWithProEtaleTest μ.B g := fun m => mkD (tw.μs m).B (tw.os m).r (tw.os m).d (tw.os m).wd (hsp _) (tw.Q hN s genericFibrePair m) rfl rfl
    _ (hpe m) (hF1 m) (x.u m) (x.rg m) (x.a m) (by rw [Category.assoc, pullback.condition])
  let X₁ : ℕ → PieceWithProEtaleTest μ.B g := fun m => mkD (tw.μs m).B (tw.os m).r (tw.os m).d (tw.os m).wd (hsp _)
    ((s₀.wt (genericFibrePair _)).pre (tw.os m).r) rfl (Set.ext (hsp _)) _ (hpe m) (fun z h => hF1 m z (hF ▸ h)) (x.i m ≫ x.u m) (rg1 m)
    (x.q m ≫ x.u₀) (by rw [← x.wi, pullback.condition]; simp only [Category.assoc])
  let X₀ : PieceWithProEtaleTest μ.B g := mkD μ.B (𝟙 _) (𝟙 _) w0 (fun _ => Iff.rfl) (s₀.wt (genericFibrePair _)) rfl rfl g hg
    (fun z h => hnF _ (hr ⟨z, rfl⟩) (hF ▸ h)) x.u₀ x.rg₀ x.u₀ (by simp)
  refine ColimitPropertyTransport.colimit_conditions_transfer (Λ := Λ) _ _ (fun m m' h => cohomologyMapOfSquare (TruncationPiece.lo (tw.Q hN s genericFibrePair m') (tw.Q hN s genericFibrePair m)
      (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)) (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g)
      (tw.ζ g m m' h) (pullback.lift_fst _ _ _) n n (zero_add n))
    (fun m => rsL _ (x.i m) (x.a m) (x.q m ≫ x.u₀) (x.wi m) n) (fun m => rsL _ (x.q m) x.u₀ (x.q m ≫ x.u₀) rfl n)
    (fun m m' h => rsL _ (x.ξ m m' h) (x.a m) (x.a m') (x.wa m m' h) n)
    (fun m => (X m).e hU hP hA hB n) (X₀.e hU hP hA hB n).toLinearMap (fun m => ((X₁ m).e hU hP hA hB n).toLinearMap)
    (fun m => ((X₁ m).e hU hP hA hB n).injective) (fun m y => ?_) (fun m z => ?_) (fun m m' h y => ?_) (hx n).1 (hx n).2
  · obtain ⟨w, hw⟩ := exW (𝟙 _) (X₁ m).p.Y (X m).p.Y fun y hy =>
      ((hsy.2 m y).2 hy (hnF _ (hYY hy))).1
    exact PieceWithProEtaleTest.nat (X m) hU hP hA hB (X₁ m) (𝟙 _) (Category.id_comp _) (DerivedArrowOver.id _) (DerivedArrowOver.id_comp _) (hsy.2 m)
      ⟨fun _ _ => trivial, fun y hy => (hsp _ y).1 hy⟩ w hw (𝟙 _) (i1 m) (x.i m) (Category.comp_id _).symm (x.wi m) n y
  · obtain ⟨w, hw⟩ := exW (tw.os m).r (X₁ m).p.Y X₀.p.Y fun y hy => hy
    exact PieceWithProEtaleTest.nat X₀ hU hP hA hB (X₁ m) (tw.os m).r (Category.comp_id _) (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)
      (p2 m)
      (le_pre _ _) ⟨fun _ _ => trivial, fun y hy => hy⟩ w hw (pullback.snd _ _) pullback.condition.symm (x.q m)
      (x.sq m).w.symm rfl n z
  · obtain ⟨w, hw⟩ := exW (tw.st m m' h).r (X m').p.Y (X m).p.Y fun y hy =>
      ((hsy.1 m m' h y).2 hy (by
        show (tw.os m).r ((tw.st m m' h).r y) ∉ s.F
        rw [st_pt]; exact hnF _ hy.1)).1
    exact PieceWithProEtaleTest.nat (X m) hU hP hA hB (X m') (tw.st m m' h).r (tw.st_r m m' h)
      (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)
      (p3 m m' h)
      (hsy.1 m m' h) ⟨fun _ _ => trivial, fun y hy => (hsp _ y).2 hy⟩ w hw (tw.ζ g m m' h) (pullback.lift_fst _ _ _)
      (x.ξ m m' h) (x.wξ m m' h) (x.wa m m' h) n y
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ) {k : ℕ} [Coef Λ l k]
include k
theorem modificationLimitVanishing_holds : ModificationLimitVanishing Λ l := by
  have hU := upApi Λ
  have hP := pcApi Λ
  have hM := mdApi Λ l
  have hD := opDefM Λ l
  have hG := operatorDiagonal_holds Λ l
  have hO : ModificationOverProperties Λ l := modificationOverProperties_holds Λ l k hP hM hD hG
  have hK : NaiveChartFamilyLocalProperty Λ l := by apply locKm
  have a : KzA Λ l := by apply kzA <;> assumption
  have b : KzB Λ l := by apply kzB <;> assumption
  have c : KzC Λ l := by apply kzC <;> assumption
  have e : KzD Λ l := by apply kzD <;> assumption
  have h : KzH Λ l := by apply kzH <;> assumption
  have f : KzE Λ l := kzEof Λ hM (kzG Λ hU hP hM hO) (kzL Λ) h hK
  exact modificationLimitVanishing_main Λ l (k := k) hP hM hD hG (chartV_of_modelProperties Λ l hM) (strictStalkColimitOfCharts_of Λ l a b c e f)
theorem abstract_vanishing : UniformAbstractVanishing Λ l := uniformAbstractVanishing_of_modificationLimitVanishing Λ l (k := k) (modificationLimitVanishing_holds Λ l (k := k)) (limit_piece_operator_reduced_count Λ l k) (lift_operator_of_zero_on_divisor Λ l k)
omit Λ l k in
theorem uniformAbstractVanishing_zmod_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : UniformAbstractVanishing (ZMod (p ^ k)) p :=
  have := coef_zmod_prime_pow₂ p k hp hk
  abstract_vanishing (ZMod (p ^ k)) p (k := k)
end NearbyCycles
end
end
