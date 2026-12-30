import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.NormalSections
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.TransitionInvariants
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.ActionOnSections
import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.IntermediateStatements
import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.QuotientStep
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace QuotientEtale
open UnitarySimilitudeShimura CharactersWithLocalConditions NumberField IsDedekindDomain

lemma etRestr {Y Q : SmallScheme₃} (q : Y ⟶ Q) [IsAffineHom q] (V : Q.Opens) (hV : IsAffineOpen V)
    (h : ∀ V' : Q.Opens, IsAffineOpen V' → V' = V → (q.app V').hom.Etale) : Etale (q ∣_ V) := by
  have : IsAffine V := hV
  have : IsAffine (q ⁻¹ᵁ V) := hV.preimage q
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale), morphismRestrict_appTop]
  have e : V.ι ''ᵁ ⊤ = V := V.ι_image_top
  exact RingHom.Etale.respectsIso.1 _
    (asIso (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage q V ⊤)).op)).commRingCatIsoToRingEquiv
    (h _ (by rw [e]; exact hV) e)

variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)}

theorem etGen (Y Q : SmallScheme₃) (g : Q ⟶ Sp (LocalizedIntegers w)) (q : Y ⟶ Q) (G : Type) [Group G] (σ : G → (Y ⟶ Y))
    (hA : Act q G σ) (hI : IsQuotientOnSections q σ) [IsFinite q] [LocallyOfFiniteType g]
    (free : ∀ (x : Pts (q ≫ g) (LocalizedIntegers.toQ w)) a, x.1 ≫ σ a = x.1 → σ a = 𝟙 Y) (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ)
    (V : Q.Opens) (hV : IsAffineOpen V)
    (hle : V ≤ Q.basicOpen (g.appTop ((Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).inv ϖ))) :
    (q.app V).hom.Etale := by
  letI := EichlerShimuraIwahori.DominantMapLocalisationInjective.localRingFractionAlgebra w
  haveI := EichlerShimuraIwahori.DominantMapLocalisationInjective.away w ϖ hϖ
  have hW : IsAffineOpen (q ⁻¹ᵁ V) := hV.preimage q
  let s := g.appTop ((Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).inv ϖ)
  let ψ : LocalizedIntegers w →+* Γ(Q, V) := ((Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).inv ≫ g.appLE ⊤ V le_top).hom
  have hu : IsUnit (ψ ϖ) := by
    have h0 : g.appLE ⊤ V le_top = g.appTop ≫ Q.presheaf.map (homOfLE (Q.basicOpen_le s)).op ≫
        Q.presheaf.map (homOfLE hle).op := by
      rw [← Functor.map_comp]; rfl
    have h1 : ψ ϖ = Q.presheaf.map (homOfLE hle).op (Q.presheaf.map (homOfLE (Q.basicOpen_le s)).op s) := by
      simp only [ψ, CommRingCat.hom_comp, RingHom.comp_apply, h0]; rfl
    rw [h1]; exact (Q.toRingedSpace.isUnit_res_basicOpen s).map _
  let φQ : k →+* Γ(Q, V) := IsLocalization.Away.lift ϖ hu
  have hφQ : φQ.comp (LocalizedIntegers.toK w) = ψ := IsLocalization.lift_comp _
  let φ : k →+* Γ(Y, q ⁻¹ᵁ V) := (q.app V).hom.comp φQ
  have hψ' : ((Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).inv ≫ (q ≫ g).appLE ⊤ (q ⁻¹ᵁ V) le_top).hom =
      φ.comp (LocalizedIntegers.toK w) := by
    have hc : (q ≫ g).appLE ⊤ (q ⁻¹ᵁ V) le_top = g.appLE ⊤ V le_top ≫ q.app V := by
      rw [Scheme.Hom.app_eq_appLE]; exact (Scheme.Hom.appLE_comp_appLE q g ⊤ V (q ⁻¹ᵁ V) _ _).symm
    rw [hc, RingHom.comp_assoc, hφQ]; rfl
  have hft : φ.FiniteType := by
    have h0 := (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (q ≫ g) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨_, hW⟩ le_top).comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).commRingCatIsoToRingEquiv.symm.surjective)
    have h3 : (φ.comp (LocalizedIntegers.toK w)).FiniteType := by rw [← hψ']; exact h0
    exact RingHom.FiniteType.of_comp_finiteType h3
  refine keyR k Qb q G σ hA hI V hW φ hft ?_
  intro x a hx hfix
  refine free ⟨Spec.map (CommRingCat.ofHom x) ≫ hW.fromSpec, ?_⟩ a ?_
  · rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec (q ≫ g) (isAffineOpen_top _) hW le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext c
    have h4 := congrArg (fun m : LocalizedIntegers w →+* Γ(Y, q ⁻¹ᵁ V) => x (m c)) hψ'
    refine h4.trans ?_
    show x (φ (LocalizedIntegers.toK w c)) = _
    rw [← RingHom.comp_apply x φ, hx]; rfl
  · simpa only [Category.assoc] using hfix

end QuotientEtale
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace QuotientEtale
open UnitarySimilitudeShimura CharactersWithLocalConditions NumberField IsDedekindDomain

variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)}

lemma etIso {X Y X' Y' : SmallScheme₃} (f : X ⟶ Y) (f' : X' ⟶ Y') (e : Arrow.mk f ≅ Arrow.mk f') [Etale f] :
    Etale f' := by
  have h := Arrow.inv_left_hom_right e.hom
  simp only [Arrow.mk_hom] at h
  rw [← h]; infer_instance

theorem etale_baseChange_of_free (Y Q : SmallScheme₃) (g : Q ⟶ Sp (LocalizedIntegers w)) (q : Y ⟶ Q) (G : Type) [Group G] (σ : G → (Y ⟶ Y))
    (hA : Act q G σ) (hI : IsQuotientOnSections q σ) [IsFinite q] [LocallyOfFiniteType g]
    (free : ∀ (x : Pts (q ≫ g) (LocalizedIntegers.toQ w)) a, x.1 ≫ σ a = x.1 → σ a = 𝟙 Y) :
    Etale (bcMap (f := q ≫ g) (f' := g) (LocalizedIntegers.toK w) q rfl) := by
  haveI := EichlerShimuraIwahori.DominantMapLocalisationInjective.isOpenImmersion_genericPoint w
  haveI := EichlerShimuraIwahori.DominantMapLocalisationInjective.isDiscreteValuationRing_integers w
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
  let fQ := pullback.fst g (spectrumMap₂ (LocalizedIntegers.toK w))
  have hU : fQ.opensRange = Q.basicOpen (g.appTop ((Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).inv ϖ)) := by
    rw [Scheme.Hom.opensRange_pullbackFst, ← Scheme.preimage_basicOpen_top, UnitaryCusps.LocalBijectionIso.rangeK ϖ hϖ]
  have hZ : IsZariskiLocalAtTarget @Etale.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Etale.{0} (Q := RingHom.Etale)
  have h1 : Etale (q ∣_ fQ.opensRange) := by
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Etale.{0}) _ (iSup_affineOpens_eq_top _)]
    intro V'
    refine @etIso _ _ _ _ _ _ (morphismRestrictRestrict q fQ.opensRange V'.1).symm ?_
    have hV'' : IsAffineOpen (fQ.opensRange.ι ''ᵁ V'.1) := V'.2.image_of_isOpenImmersion (fQ.opensRange).ι
    refine etRestr q _ hV'' fun V₀ hV₀ e => etGen Y Q g q G σ hA hI free ϖ hϖ V₀ hV₀ ?_
    rw [e, ← hU]
    exact Scheme.Opens.ι_image_le ..
  have h2 : Etale (pullback.snd q fQ) := etIso _ _ (morphismRestrictOpensRange q fQ)
  have hpb : IsPullback (bcMap (f := q ≫ g) (f' := g) (LocalizedIntegers.toK w) q rfl) (pullback.fst (q ≫ g) (spectrumMap₂ (LocalizedIntegers.toK w)))
      fQ q := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback g (spectrumMap₂ (LocalizedIntegers.toK w))).flip
    · have e : bcMap (f := q ≫ g) (f' := g) (LocalizedIntegers.toK w) q rfl ≫ pullback.snd g (spectrumMap₂ (LocalizedIntegers.toK w)) =
          pullback.snd (q ≫ g) (spectrumMap₂ (LocalizedIntegers.toK w)) := by
        unfold bcMap pullback.map; erw [pullback.lift_snd]; exact Category.comp_id _
      rw [e]; exact (IsPullback.of_hasPullback (q ≫ g) (spectrumMap₂ (LocalizedIntegers.toK w))).flip
    · unfold bcMap pullback.map; erw [pullback.lift_fst]
  rw [← hpb.flip.isoPullback_hom_snd]
  infer_instance

end QuotientEtale

theorem quotEt : QuotEt := by
  intro k _ w Y Q g q G _ σ hA hI hq hg free
  exact QuotientEtale.etale_baseChange_of_free Y Q g q G σ hA hI free

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace FiniteSurjectivePoints

theorem finPre {X Y Z : Scheme.{0}} (u : X ⟶ Y) (t : Y ⟶ Z) [Surjective u] [IsFinite (u ≫ t)] (y : Z) :
    (t.base ⁻¹' {y}).Finite := by
  refine (((u ≫ t).finite_preimage_singleton y).image u.base).subset fun x hx => ?_
  obtain ⟨z, rfl⟩ := u.surjective x
  refine ⟨z, ?_, rfl⟩
  simpa [Scheme.Hom.comp_apply] using hx

theorem finSurj {X Y Z W : Scheme.{0}} (u : X ⟶ Y) (t : Y ⟶ Z) (b : Z ⟶ W) [Surjective u] [IsFinite (u ≫ t)]
    [IsProper (t ≫ b)] [IsSeparated b] : IsFinite t := by
  have : IsProper t := IsProper.of_comp t b
  have : LocallyQuasiFinite t := LocallyQuasiFinite.of_finite_preimage_singleton t (finPre u t)
  exact IsFinite.of_isProper_of_locallyQuasiFinite t

end FiniteSurjectivePoints
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura
namespace FiniteSurjectivePoints

theorem sepPts {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) {Z : SmallScheme₃}
    (f : Z ⟶ Sp (LocalizedIntegers w)) (hf : IsProj f) (y y' : Pts f v.toO)
    (e : spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 = spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y'.1) : y = y' := by
  have hpr : IsProper f := UnitaryShimuraModels.GenericFibreUniqueness.isProper_of_isProj hf
  exact Subtype.ext (ext_of_isDominant_of_isSeparated f (y.2.trans y'.2.symm) (spectrumMap₂ (ClosureValuationRing.toQ v.P)) e)

end FiniteSurjectivePoints
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}

def eK (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) : (dat S sK H.E K).Q ≅ M.X := (smallLevelIsoQuotient H S sK K sK (lvK sK)).symm ≪≫ S.e

def jS (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (s : T.sm J) (h : IsOpenCompactConjugateInto K J) : T.S J ⟶ (dat S sK H.E J).Q := S.j J ≫ iota H S sK J s h

theorem iota_comp_structureMap (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (s : T.sm J) (h : IsOpenCompactConjugateInto K J) (r : ConjugatesIntoSubgroup K J (dat S sK H.E J).g) :
    iota H S sK J s h ≫ (dat S sK H.E J).p ≫ M.f = S.p J _ s r ≫ M.f := by
  have G := good_quotient_datum S sK H.E J h
  apply (small_transition_universal H S sK _ J G.sL s G.le G.nm _ G.rt (fun b hb => by simpa using G.le hb)).2
  have r2 : ConjugatesIntoSubgroup K (dat S sK H.E J).L (1 * (dat S sK H.E J).g) := fun b hb => by simpa using G.rt b (G.le hb)
  rw [← Category.assoc, transition_comp_iota, ← Category.assoc, G.compEqTransitionOfLe, ← Category.assoc, S.τ_p _ _ _ _ _ _ _ _ r2]
  exact congrArg (· ≫ M.f) (pCg S _ _ _ _ _ _ (one_mul _)).symm

theorem eOver (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) : (eK H S sK).hom ≫ M.f = (dat S sK H.E K).p ≫ M.f := by
  have e1 : (smallLevelIsoQuotient H S sK K sK (lvK sK)).hom ≫ (eK H S sK).hom = S.e.hom := by simp [eK]
  have e2 : (eK H S sK).hom = (smallLevelIsoQuotient H S sK K sK (lvK sK)).inv ≫ S.e.hom := by simp [eK]
  rw [e2, Category.assoc, ← cancel_epi (smallLevelIsoQuotient H S sK K sK (lvK sK)).hom, Iso.hom_inv_id_assoc]
  have := iota_comp_structureMap H S sK K sK (lvK sK) (good_quotient_datum S sK H.E K (lvK sK)).rt
  rw [← S.e_p sK (fun a ha => by simpa using ha)]
  exact (structureMap_independent_of_route H.U S sK K sK _ _ _ _).trans this.symm

theorem jPb (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (s : T.sm J) (h : IsOpenCompactConjugateInto K J) :
    IsPullback (jS H S sK J s h) (T.f J) ((dat S sK H.E J).p ≫ M.f) (spectrumMap₂ (LocalizedIntegers.toK w)) := by
  have G := good_quotient_datum S sK H.E J h
  have r : ConjugatesIntoSubgroup K J (dat S sK H.E J).g := G.rt
  have hb := S.pb J _ s r
  refine IsPullback.of_iso hb (Iso.refl _) (smallLevelIsoQuotient H S sK J s h) (Iso.refl _) (Iso.refl _) (by simp [jS, smallLevelIsoQuotient]) (by simp)
    (by simp [smallLevelIsoQuotient, iota_comp_structureMap H S sK J s h r]) (by simp)

theorem jK (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (s : T.sm K) (h : IsOpenCompactConjugateInto K K) : jS H S sK K s h ≫ (eK H S sK).hom = M.j := by
  have : iota H S sK K s h ≫ kap H S sK K sK (lvK sK) = 𝟙 _ := (smallLevelIsoQuotient H S sK K sK (lvK sK)).hom_inv_id
  simp [jS, eK, smallLevelIsoQuotient, reassoc_of% this, S.e_j]

theorem generic_inclusion_comp_transition (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' g) (s₁ : T.sm J') (s₂ : T.sm J) :
    jS H S sK J' s₁ h₁ ≫ tau H S sK g J' J h₁ h₂ h₃ = T.t g J' J s₁ s₂ h₃ ≫ jS H S sK J s₂ h₂ := by
  have G' := good_quotient_datum S sK H.E J' h₁
  have G := good_quotient_datum S sK H.E J h₂
  obtain ⟨L, sL, le, -, nm, hg⟩ := exists_admissible_small_level H S sK g J' J h₁ h₂ ⊤ isOpen_univ
  have t1 : ConjugatesIntoSubgroup (dat S sK H.E J').L L 1 := fun b hb => by simpa using le hb
  have leJ : L ≤ J' := le.trans G'.le
  have u : ConjugatesIntoSubgroup J' L 1 := fun b hb => by simpa using leJ hb
  have w : ConjugatesIntoSubgroup J' L (1 * 1) := fun b hb => by simpa using leJ hb
  have w2 : ConjugatesIntoSubgroup J L (g * 1) := fun b hb => by simpa using G.le (hg b hb)
  have w3 : ConjugatesIntoSubgroup J L (1 * g) := fun b hb => by simpa using G.le (hg b hb)
  have v1 : ConjugatesIntoSubgroup J' (dat S sK H.E J').L 1 := fun b hb => by simpa using G'.le hb
  have v2 : ConjugatesIntoSubgroup J (dat S sK H.E J).L 1 := fun b hb => by simpa using G.le hb
  simp only [jS, Category.assoc]
  rw [← Category.assoc (T.t g J' J s₁ s₂ h₃), ← S.τ_j, Category.assoc]
  congr 1
  apply (small_transition_universal H S sK L J' sL s₁ leJ nm _ G'.rt u).2
  calc S.τ 1 L J' sL s₁ u ≫ iota H S sK J' s₁ h₁ ≫ tau H S sK g J' J h₁ h₂ h₃
      = S.τ (1 * 1) L J' sL s₁ w ≫ iota H S sK J' s₁ h₁ ≫ tau H S sK g J' J h₁ h₂ h₃ := by
        rw [τCg S 1 (1 * 1) L J' sL s₁ u w (mul_one 1).symm]
    _ = S.τ 1 L _ sL G'.sL t1 ≫ (S.τ 1 _ J' G'.sL s₁ v1 ≫ iota H S sK J' s₁ h₁) ≫ tau H S sK g J' J h₁ h₂ h₃ := by
        rw [← S.τ_comp 1 1 L _ J' sL G'.sL s₁ t1 v1 w]; simp only [Category.assoc]
    _ = S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q ≫ tau H S sK g J' J h₁ h₂ h₃ := by rw [transition_comp_iota]
    _ = S.τ g L _ sL G.sL hg ≫ (dat S sK H.E J).q := tau_spec₂ H S sK g J' J h₁ h₂ h₃ L sL le nm hg t1
    _ = S.τ g L _ sL G.sL hg ≫ S.τ 1 _ J G.sL s₂ v2 ≫ iota H S sK J s₂ h₂ := by rw [transition_comp_iota]
    _ = S.τ (g * 1) L J sL s₂ w2 ≫ iota H S sK J s₂ h₂ := by
        rw [← Category.assoc, S.τ_comp _ _ _ _ _ _ _ _ _ _ w2]
    _ = S.τ (1 * g) L J sL s₂ w3 ≫ iota H S sK J s₂ h₂ := by rw [τCg S _ _ L J sL s₂ w2 w3 (by group)]
    _ = S.τ 1 L J' sL s₁ u ≫ S.τ g J' J s₁ s₂ h₃ ≫ iota H S sK J s₂ h₂ := by
        rw [← Category.assoc, S.τ_comp _ _ _ _ _ _ _ _ _ _ w3]

theorem ptJ (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (s : T.sm J) (h : IsOpenCompactConjugateInto K J) (v : Over k w) (p : T.Pt) :
    spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (pt H S sK J v p).1 = (T.pt J p).1 ≫ jS H S sK J s h := by
  have hy := Classical.choose_spec (ptEx H S sK J v p)
  simp only [pt, jS]
  rw [← Category.assoc, hy, Category.assoc, ← transition_comp_iota H S sK J s h, ← Category.assoc (S.j _), S.τ_j,
    ← Category.assoc, ← Category.assoc, T.pt_t, T.act_one, Category.assoc]

theorem ptU (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (L : Subgroup (UnitarySimilitudeGroupType B C)) (sL : T.sm L) (g g' : UnitarySimilitudeGroupType B C) (r : ConjugatesIntoSubgroup K L g)
    (r' : ConjugatesIntoSubgroup K L g') (v : Over k w) (p : T.Pt) (y y' : Sp (ClosureValuationRing v.P) ⟶ S.Z L) (hy : y ≫ S.p L g sL r ≫ M.f = spectrumMap₂ v.toO)
    (hy' : y' ≫ S.p L g' sL r' ≫ M.f = spectrumMap₂ v.toO) (e : spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y = (T.pt L p).1 ≫ S.j L)
    (e' : spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y' = (T.pt L p).1 ≫ S.j L) : y = y' := by
  have hy'' : y' ≫ S.p L g sL r ≫ M.f = spectrumMap₂ v.toO := by rw [structureMap_independent_of_route H.U S sK L sL g g' r r']; exact hy'
  exact congrArg Subtype.val (((H.V k w v _ _ _ _ _ (isProj_small_level S L g sL r) (S.pb L g sL r)).1 (T.pt L p)).unique
    (y₁ := ⟨y, hy⟩) (y₂ := ⟨y', hy''⟩) e e')

theorem exists_act_eq_of_pt_eq (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (p p' : T.Pt) (h : IsOpenCompactConjugateInto K J)
    (e : pt H S sK J v p = pt H S sK J v p') : ∃ a ∈ J, p' = T.act p a := by
  have G := good_quotient_datum S sK H.E J h
  have r := conj_le_of_le G.rt G.le
  have := S.fin _ _ G.sL r
  obtain ⟨hO, -, -⟩ := H.O M.X (S.Z _) _ _ _ _ J _ (act_level_action S sK _ J G.sL G.nm G.le _ G.rt) G.aff G.compEqTransitionOfLe G.inv
    inferInstance Qb
  have e1 := congrArg (fun y => spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1) e
  simp only [pt] at e1
  rw [← Category.assoc, ← Category.assoc, Classical.choose_spec (ptEx H S sK J v p),
    Classical.choose_spec (ptEx H S sK J v p')] at e1
  obtain ⟨a, ha⟩ := hO _ _ e1
  have e2 : (T.pt (dat S sK H.E J).L p').1 = (T.pt (dat S sK H.E J).L (T.act p a)).1 := by
    apply (S.pb _ _ G.sL r).hom_ext
    · rw [ha, sg, Category.assoc, S.τ_j, ← Category.assoc, T.pt_t]
    · rw [(T.pt _ p').2, (T.pt _ (T.act p a)).2]
  obtain ⟨b, hb, hb'⟩ := (T.pt_eq _ _ _ G.sL).1 (Subtype.ext e2.symm)
  exact ⟨a * b, J.mul_mem a.2 (G.le hb), by rw [hb', T.act_mul]⟩

theorem ptT (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' g) (v : Over k w) (p : T.Pt) :
    (pt H S sK J' v p).1 ≫ tau H S sK g J' J h₁ h₂ h₃ = (pt H S sK J v (T.act p g)).1 := by
  have G' := good_quotient_datum S sK H.E J' h₁
  have G := good_quotient_datum S sK H.E J h₂
  obtain ⟨L, sL, le, -, nm, hg⟩ := exists_admissible_small_level H S sK g J' J h₁ h₂ ⊤ isOpen_univ
  have t1 : ConjugatesIntoSubgroup (dat S sK H.E J').L L 1 := fun b hb => by simpa using le hb
  have rL : ConjugatesIntoSubgroup K L (dat S sK H.E J').g := conj_le_of_le G'.rt (le.trans G'.le)
  obtain ⟨yL, eL⟩ := ((H.V k w v _ _ _ _ _ (isProj_small_level S L _ sL rL) (S.pb L _ sL rL)).1 (T.pt L p)).exists
  have r1 : ConjugatesIntoSubgroup K L (1 * (dat S sK H.E J').g) := fun b hb => by simpa using rL b hb
  have r2 : ConjugatesIntoSubgroup K L (g * (dat S sK H.E J).g) := fun b hb => by
    have := G.rt _ (G.le (hg b hb)); simpa [_root_.mul_inv_rev, mul_assoc] using this
  have a1 : (Classical.choose (ptEx H S sK J' v p)).1 = yL.1 ≫ S.τ 1 L _ sL G'.sL t1 := by
    refine ptU H S sK _ G'.sL _ _ (base_quotient_datum S sK H.E J').rL (base_quotient_datum S sK H.E J').rL v p _ _
      (Classical.choose (ptEx H S sK J' v p)).2 ?_ (Classical.choose_spec (ptEx H S sK J' v p)) ?_
    · rw [Category.assoc, reassoc_of% (S.τ_p _ _ _ _ _ _ _ _ r1), pCg S L _ _ sL r1 rL (one_mul _)]; exact yL.2
    · rw [← Category.assoc, eL, Category.assoc, S.τ_j, ← Category.assoc, T.pt_t, T.act_one]
  have a2 : (Classical.choose (ptEx H S sK J v (T.act p g))).1 = yL.1 ≫ S.τ g L _ sL G.sL hg := by
    refine ptU H S sK _ G.sL _ _ (base_quotient_datum S sK H.E J).rL (base_quotient_datum S sK H.E J).rL v _ _ _
      (Classical.choose (ptEx H S sK J v (T.act p g))).2 ?_ (Classical.choose_spec (ptEx H S sK J v (T.act p g))) ?_
    · rw [Category.assoc, reassoc_of% (S.τ_p _ _ _ _ _ _ _ _ r2), structureMap_independent_of_route H.U S sK L sL _ _ r2 rL]; exact yL.2
    · rw [← Category.assoc, eL, Category.assoc, S.τ_j, ← Category.assoc, T.pt_t]
  simp only [pt]
  rw [a1, a2, Category.assoc, Category.assoc, tau_spec₂ H S sK g J' J h₁ h₂ h₃ L sL le nm hg t1, Category.assoc]

theorem integral_point_ext_of_generic (v : Over k w) {Z : SmallScheme₃} (f : Z ⟶ Sp (LocalizedIntegers w)) (hf : IsProj f) (y y' : Pts f v.toO)
    (e : spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 = spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y'.1) : y = y' :=
  FiniteSurjectivePoints.sepPts v f hf y y' e

theorem ringId (v : Over k w) : (ClosureValuationRing.toQ v.P).comp v.toO = (algebraMap k Qb).comp (LocalizedIntegers.toK w) := by
  refine IsLocalization.ringHom_ext w.asIdeal.primeCompl (RingHom.ext fun x => ?_)
  simp [Over.toO, ClosureValuationRing.toQ, LocalizedIntegers.toK, Localization.localRingHom_to_map, IsLocalization.lift_eq]
  rfl

theorem ptSurj (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (h : IsOpenCompactConjugateInto K J) : Function.Surjective (pt H S sK J v) := by
  intro z
  have G := good_quotient_datum S sK H.E J h
  have r := conj_le_of_le G.rt G.le
  have := S.fin _ _ G.sL r
  obtain ⟨-, hO, -⟩ := H.O M.X (S.Z _) _ _ _ _ J _ (act_level_action S sK _ J G.sL G.nm G.le _ G.rt) G.aff G.compEqTransitionOfLe G.inv
    inferInstance Qb
  obtain ⟨yη, hη⟩ := hO (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ z.1)
  have hw : yη ≫ S.p _ _ G.sL r ≫ M.f = spectrumMap₂ (algebraMap k Qb) ≫ spectrumMap₂ (LocalizedIntegers.toK w) := by
    rw [← G.compEqTransitionOfLe, ← Category.assoc, ← Category.assoc, hη, Category.assoc, Category.assoc, z.2, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ringId]
  obtain ⟨p, hp⟩ := T.pt_surj _ G.sL ⟨(S.pb _ _ G.sL r).lift yη _ hw, (S.pb _ _ G.sL r).lift_snd _ _ hw⟩
  refine ⟨p, integral_point_ext_of_generic v _ (isProj_quotient_level H S sK J h) _ _ ?_⟩
  simp only [pt]
  rw [← Category.assoc, Classical.choose_spec (ptEx H S sK J v p), hp, Category.assoc,
    (S.pb _ _ G.sL r).lift_fst_assoc, hη]

theorem ptEq (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (p p' : T.Pt) (h : IsOpenCompactConjugateInto K J) :
    pt H S sK J v p = pt H S sK J v p' ↔ ∃ a ∈ J, p' = T.act p a := by
  refine ⟨exists_act_eq_of_pt_eq H S sK J v p p' h, ?_⟩
  rintro ⟨a, ha, rfl⟩
  have G := good_quotient_datum S sK H.E J h
  have r0 := (base_quotient_datum S sK H.E J).rL
  have r2 : ConjugatesIntoSubgroup K (dat S sK H.E J).L (a * (dat S sK H.E J).g) := fun b hb => by
    have := G.rt _ (G.le (nmC G.nm a ha b hb)); simpa [_root_.mul_inv_rev, mul_assoc] using this
  have a1 : (Classical.choose (ptEx H S sK J v (T.act p a))).1 =
      (Classical.choose (ptEx H S sK J v p)).1 ≫ S.τ a _ _ G.sL G.sL (nmC G.nm a ha) := by
    refine ptU H S sK _ G.sL _ _ r0 r0 v _ _ _ (Classical.choose (ptEx H S sK J v (T.act p a))).2 ?_
      (Classical.choose_spec (ptEx H S sK J v (T.act p a))) ?_
    · rw [Category.assoc, reassoc_of% (S.τ_p _ _ _ _ _ _ _ _ r2), structureMap_independent_of_route H.U S sK _ G.sL _ _ r2 r0]
      exact (Classical.choose (ptEx H S sK J v p)).2
    · rw [← Category.assoc, Classical.choose_spec (ptEx H S sK J v p), Category.assoc, S.τ_j, ← Category.assoc,
        T.pt_t]
  apply Subtype.ext
  simp only [pt]
  rw [a1, Category.assoc]
  congr 1
  exact (G.inv.inv ⟨a, ha⟩).symm

theorem exists_lift_residue_point (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (h : IsOpenCompactConjugateInto K J) (z : Pts ((dat S sK H.E J).p ≫ M.f) v.toRes) :
    ∃ p, spectrumMap₂ (IsLocalRing.residue _) ≫ (pt H S sK J v p).1 = z.1 := by
  have G := good_quotient_datum S sK H.E J h
  have r := conj_le_of_le G.rt G.le
  have := S.fin _ _ G.sL r
  obtain ⟨hp, -, -⟩ := H.F M.X (S.Z _) _ _ _ _ J _ (act_level_action S sK _ J G.sL G.nm G.le _ G.rt) G.aff G.compEqTransitionOfLe G.inv
    inferInstance (xNoeth M)
  have : Smooth M.f := M.sp.1.smooth
  obtain ⟨y, hy⟩ := H.PointLifting₂ k w v _ _ (flat_isReduced_normW_quotient_level H S sK J h).1 inferInstance z
  obtain ⟨p, rfl⟩ := ptSurj H S sK J v h y
  exact ⟨p, hy⟩

end SmallLevelTower
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}
theorem tauFin (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' g) : IsFinite (tau H S sK g J' J h₁ h₂ h₃) := by
  have G' := good_quotient_datum S sK H.E J' h₁
  have G := good_quotient_datum S sK H.E J h₂
  obtain ⟨L, sL, le, -, nm, hg⟩ := exists_admissible_small_level H S sK g J' J h₁ h₂ ⊤ isOpen_univ
  have t1 : ConjugatesIntoSubgroup (dat S sK H.E J').L L 1 := fun b hb => by simpa using le hb
  have e := tau_spec₂ H S sK g J' J h₁ h₂ h₃ L sL le nm hg t1
  have hN := xNoeth M
  have r' := conj_le_of_le G'.rt G'.le
  have r := conj_le_of_le G.rt G.le
  have f' := S.fin _ _ G'.sL r'
  have f := S.fin _ _ G.sL r
  obtain ⟨-, -, qs'⟩ := H.F M.X (S.Z _) _ _ _ _ J' _ (act_level_action S sK _ J' G'.sL G'.nm G'.le _ G'.rt) G'.aff G'.compEqTransitionOfLe G'.inv
    f' hN
  have qf : IsFinite (dat S sK H.E J).q := by
    have : IsFinite ((dat S sK H.E J).q ≫ (dat S sK H.E J).p) := by rw [G.compEqTransitionOfLe]; exact f
    have := G.aff
    exact IsFinite.of_comp _ (dat S sK H.E J).p
  have nmL : NormalisesSubgroup₄ (dat S sK H.E J').L L := fun a ha b hb => nm a (G'.le ha) b hb
  have rL : ConjugatesIntoSubgroup K L (dat S sK H.E J').g := conj_le_of_le r' le
  have rL1 : ConjugatesIntoSubgroup K L (1 * (dat S sK H.E J').g) := fun b hb => by simpa using rL b hb
  obtain ⟨-, -, ts⟩ := H.F M.X (S.Z L) (S.Z (dat S sK H.E J').L) (S.p L _ sL rL) (S.τ 1 L _ sL G'.sL t1)
    (S.p _ _ G'.sL r') (dat S sK H.E J').L (sg S L _ sL nmL) (act_level_action S sK L _ sL nmL le _ r') inferInstance
    ((S.τ_p _ _ _ _ _ _ _ r' rL1).trans (pCg S L _ _ sL rL1 rL (one_mul _)))
    (S.inv L _ sL G'.sL le nmL ⟨_, r'⟩) (S.fin _ _ sL rL) hN
  have hc : IsFinite ((S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) ≫ tau H S sK g J' J h₁ h₂ h₃) := by
    rw [Category.assoc, e]
    have := S.τ_fin g L _ sL G.sL hg ⟨_, r⟩
    infer_instance
  have hX : IsProper M.f := UnitaryShimuraModels.GenericFibreUniqueness.isProper_of_isProj M.sp.2
  have hp : IsProper (tau H S sK g J' J h₁ h₂ h₃ ≫ (dat S sK H.E J).p ≫ M.f) := by
    rw [tauOver H S sK g J' J h₁ h₂ h₃]
    have := G'.aff
    have : IsFinite (dat S sK H.E J').p := by
      obtain ⟨pf, -, -⟩ := H.F M.X (S.Z _) _ _ _ _ J' _ (act_level_action S sK _ J' G'.sL G'.nm G'.le _ G'.rt) G'.aff G'.compEqTransitionOfLe
        G'.inv f' hN
      exact pf
    infer_instance
  have : IsSeparated ((dat S sK H.E J).p ≫ M.f) := by
    have := G.aff
    infer_instance
  exact FiniteSurjectivePoints.finSurj (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) _ ((dat S sK H.E J).p ≫ M.f)

end SmallLevelTower
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂ SmallLevelTower
namespace TransitionFiniteEtale

section gen
variable {R A : Type} [CommRing R] [CommRing A] {X Y : SmallScheme₃} {f : X ⟶ Sp R} {f' : Y ⟶ Sp R}

theorem baseChangeMap_congr (φ : R →+* A) (c c' : X ⟶ Y) (e : c = c') (h : c ≫ f' = f) (h' : c' ≫ f' = f) :
    bcMap φ c h = bcMap φ c' h' := by subst e; rfl

theorem etale_baseChange_of_etale (φ : R →+* A) (c : X ⟶ Y) (h : c ≫ f' = f) {S₁ S₂ : SmallScheme₃} {j₁ : S₁ ⟶ X} {f₁ : S₁ ⟶ Sp A}
    {j₂ : S₂ ⟶ Y} {f₂ : S₂ ⟶ Sp A} (p₁ : IsPullback j₁ f₁ f (spectrumMap₂ φ)) (p₂ : IsPullback j₂ f₂ f' (spectrumMap₂ φ))
    (t : S₁ ⟶ S₂) (ht : t ≫ j₂ = j₁ ≫ c) (hf : t ≫ f₂ = f₁) [Etale t] : Etale (bcMap φ c h) := by
  have e : p₁.isoPullback.hom ≫ bcMap φ c h = t ≫ p₂.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, ShimuraTowerCohomology.bcMap_fst, ← Category.assoc, p₁.isoPullback_hom_fst, Category.assoc,
        p₂.isoPullback_hom_fst, ht]
    · rw [Category.assoc, ShimuraTowerCohomology.bcMap_snd, p₁.isoPullback_hom_snd, Category.assoc, p₂.isoPullback_hom_snd, hf]
  have e' : bcMap φ c h = p₁.isoPullback.inv ≫ t ≫ p₂.isoPullback.hom := by
    rw [← e, Iso.inv_hom_id_assoc]
  rw [e']; infer_instance
end gen

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem quotient_map_over_base (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) (L : Subgroup (UnitarySimilitudeGroupType B C))
    (sL : T.sm L) (le : L ≤ (dat S sK H.E J).L) (t1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L 1) :
    (S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q) ≫ (dat S sK H.E J).p =
      S.p L _ sL (conj_le_of_le (good_quotient_datum S sK H.E J hJ).rt (le.trans (good_quotient_datum S sK H.E J hJ).le)) := by
  have G := good_quotient_datum S sK H.E J hJ
  rw [Category.assoc, G.compEqTransitionOfLe, S.τ_p _ _ _ _ _ _ _ _ (by simpa using conj_le_of_le G.rt (le.trans G.le))]
  exact pCg S L _ _ sL _ _ (one_mul _)

theorem pFin (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) :
    IsFinite (dat S sK H.E J).p := by
  have G := good_quotient_datum S sK H.E J hJ
  have r := conj_le_of_le G.rt G.le
  have := S.fin _ _ G.sL r
  exact (H.F M.X (S.Z _) _ _ _ _ J _ (act_level_action S sK _ J G.sL G.nm G.le _ G.rt) G.aff G.compEqTransitionOfLe G.inv
    inferInstance (xNoeth M)).1

theorem qAll (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) (L : Subgroup (UnitarySimilitudeGroupType B C))
    (sL : T.sm L) (le : L ≤ (dat S sK H.E J).L) (nm : NormalisesSubgroup₄ J L) (t1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L 1) :
    Etale (bcMap (f := (S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q) ≫ (dat S sK H.E J).p ≫ M.f)
      (LocalizedIntegers.toK w) (S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q) rfl) ∧
    Surjective (S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q) := by
  have G := good_quotient_datum S sK H.E J hJ
  have le' : L ≤ J := le.trans G.le
  have r := conj_le_of_le G.rt le'
  have hq := quotient_map_over_base H S sK J hJ L sL le t1
  have inv1 : IsQuotientOnSections (S.τ 1 L _ sL G.sL t1) (fun a : (dat S sK H.E J).L.subgroupOf J => sg S L J sL nm a) := by
    refine invRe (S.inv L _ sL G.sL le (fun a ha b hb => nm a (G.le ha) b hb) ⟨_, conj_le_of_le G.rt G.le⟩) ?_ ?_
    · intro a; exact ⟨⟨a.1.1, a.2⟩, rfl⟩
    · intro b; exact ⟨⟨⟨b.1, G.le b.2⟩, b.2⟩, rfl⟩
  have comm : ∀ a, sg S L J sL nm a ≫ S.τ 1 L _ sL G.sL t1 = S.τ 1 L _ sL G.sL t1 ≫ sg S _ J G.sL G.nm a := by
    intro a
    have p1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L (a.1 * 1) := fun b hb => by simpa using le (nmC nm a a.2 b hb)
    have p2 : ConjugatesIntoSubgroup (dat S sK H.E J).L L (1 * a.1) := fun b hb => by simpa using le (nmC nm a a.2 b hb)
    exact (S.τ_comp _ _ _ _ _ _ _ _ _ _ p1).trans ((τCg S _ _ _ _ _ _ _ _ (by group)).trans
      (S.τ_comp _ _ _ _ _ _ _ _ _ _ p2).symm)
  have act := act_level_action S sK L J sL nm le' _ G.rt
  have hi := H.St (S.Z L) (S.Z _) _ (S.τ 1 L _ sL G.sL t1) (dat S sK H.E J).q J ((dat S sK H.E J).L.subgroupOf J)
    (sg S L J sL nm) (sg S _ J G.sL G.nm) inv1 comm G.inv
  have := S.fin L _ sL r
  obtain ⟨hp, hint, hsurj⟩ := H.F M.X (S.Z L) _ _ _ _ J _ act G.aff hq hi inferInstance (xNoeth M)
  have : LocallyOfFiniteType ((S.τ 1 L _ sL G.sL t1 ≫ (dat S sK H.E J).q) ≫ (dat S sK H.E J).p) := by
    rw [hq]; infer_instance
  have hlq := locallyOfFiniteType_of_comp (S.τ 1 L _ sL G.sL t1 ≫ (dat S sK H.E J).q) (dat S sK H.E J).p
  have hfq := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).2 ⟨hint, hlq⟩
  have : Smooth M.f := M.sp.1.smooth
  refine ⟨H.Et k w (S.Z L) _ ((dat S sK H.E J).p ≫ M.f) _ J (sg S L J sL nm) ⟨hi.inv, act.one, act.mul, act.fin⟩
    hi hfq inferInstance ?_, hsurj⟩
  rintro ⟨x1, hx1⟩ a hx
  simp only at hx
  have eQ : spectrumMap₂ (LocalizedIntegers.toQ w) = spectrumMap₂ (algebraMap k Qb) ≫ spectrumMap₂ (LocalizedIntegers.toK w) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  have hx2 : x1 ≫ S.p L _ sL r ≫ M.f = spectrumMap₂ (algebraMap k Qb) ≫ spectrumMap₂ (LocalizedIntegers.toK w) := by
    rw [← hq, ← eQ, ← hx1]; simp only [Category.assoc]
  have pb := S.pb L _ sL r
  obtain ⟨p0, hp0⟩ := T.pt_surj L sL ⟨pb.lift x1 _ hx2, pb.lift_snd _ _ hx2⟩
  have hy : (T.pt L p0).1 ≫ S.j L = x1 := by rw [hp0]; exact pb.lift_fst _ _ hx2
  have e2 : (T.pt L (T.act p0 a)).1 = (T.pt L p0).1 := by
    apply pb.hom_ext
    · rw [← T.pt_t a L L sL sL (nmC nm a a.2), Category.assoc, ← S.τ_j, ← Category.assoc, hy]; exact hx
    · rw [(T.pt L _).2, (T.pt L _).2]
  obtain ⟨c, hc, hc'⟩ := (T.pt_eq L p0 (T.act p0 a) sL).1 (Subtype.ext e2.symm)
  have mem : ∀ b ∈ J, b ∈ K.map (MulAut.conj (dat S sK H.E J).g).toMonoidHom := fun b hb =>
    ⟨_, G.rt b hb, by simp [MulAut.conj_apply, mul_assoc]⟩
  have h1 : T.act (T.act p0 c) (c⁻¹ * (a : UnitarySimilitudeGroupType B C)) = T.act p0 c := by
    rw [← T.act_mul, show c * (c⁻¹ * (a : UnitarySimilitudeGroupType B C)) = a by group, hc']
  have h2 := T.pt_free _ (T.act p0 c) (c⁻¹ * (a : UnitarySimilitudeGroupType B C)) (T.sm_conj K _ sK)
    (mem _ (J.mul_mem (J.inv_mem (le' hc)) a.2)) h1
  have haL : (a : UnitarySimilitudeGroupType B C) ∈ L := by rw [← inv_mul_eq_one.1 h2]; exact hc
  exact S.τ_mem a L sL _ haL

theorem sideEt (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) (L : Subgroup (UnitarySimilitudeGroupType B C))
    (sL : T.sm L) (g : UnitarySimilitudeGroupType B C) (hg : ConjugatesIntoSubgroup (dat S sK H.E J).L L g) (g₀ : UnitarySimilitudeGroupType B C) (r : ConjugatesIntoSubgroup K L g₀)
    {F : S.Z L ⟶ Sp (LocalizedIntegers w)} (hF : F = S.p L g₀ sL r ≫ M.f)
    (h : (S.τ g L _ sL (good_quotient_datum S sK H.E J hJ).sL hg ≫ (dat S sK H.E J).q) ≫ (dat S sK H.E J).p ≫ M.f = F) :
    Etale (bcMap (LocalizedIntegers.toK w) _ h) := by
  have G := good_quotient_datum S sK H.E J hJ
  have t11 : ConjugatesIntoSubgroup (dat S sK H.E J).L (dat S sK H.E J).L 1 := fun b hb => by simpa using hb
  have qa := (qAll H S sK J hJ _ G.sL le_rfl G.nm t11).1
  have e1 : S.τ g L _ sL G.sL hg ≫ (dat S sK H.E J).q =
      S.τ g L _ sL G.sL hg ≫ (S.τ 1 _ _ G.sL G.sL t11 ≫ (dat S sK H.E J).q) := by
    rw [S.τ_mem 1 _ G.sL t11 (Subgroup.one_mem _), Category.id_comp]
  have hA : S.τ g L _ sL G.sL hg ≫ ((S.τ 1 _ _ G.sL G.sL t11 ≫ (dat S sK H.E J).q) ≫ (dat S sK H.E J).p ≫ M.f) = F := by
    rw [← h, e1]; simp only [Category.assoc]
  have hB : (S.τ g L _ sL G.sL hg ≫ (S.τ 1 _ _ G.sL G.sL t11 ≫ (dat S sK H.E J).q)) ≫ (dat S sK H.E J).p ≫ M.f = F := by
    rw [← hA]; simp only [Category.assoc]
  rw [baseChangeMap_congr _ _ _ e1 h hB, ← ShimuraTowerCohomology.bcMap_comp _ _ hA rfl hB]
  have p₁ : IsPullback (S.j L) (T.f L) F (spectrumMap₂ (LocalizedIntegers.toK w)) := by rw [hF]; exact S.pb L g₀ sL r
  have hP : (S.τ 1 _ _ G.sL G.sL t11 ≫ (dat S sK H.E J).q) ≫ (dat S sK H.E J).p ≫ M.f =
      S.p _ _ G.sL (conj_le_of_le G.rt G.le) ≫ M.f := by
    rw [← Category.assoc, quotient_map_over_base H S sK J hJ _ G.sL le_rfl t11]
  have p₂ : IsPullback (S.j _) (T.f _) ((S.τ 1 _ _ G.sL G.sL t11 ≫ (dat S sK H.E J).q) ≫ (dat S sK H.E J).p ≫ M.f)
      (spectrumMap₂ (LocalizedIntegers.toK w)) := by rw [hP]; exact S.pb _ _ G.sL _
  have : Etale (T.t g L _ sL G.sL hg) := (T.transition_finiteEtale₂ g L _ sL G.sL hg).2
  have : Etale (bcMap (LocalizedIntegers.toK w) (S.τ g L _ sL G.sL hg) hA) :=
    etale_baseChange_of_etale _ _ hA p₁ p₂ (T.t g L _ sL G.sL hg) (S.τ_j _ _ _ _ _ _).symm (T.t_over _ _ _ _ _ _)
  infer_instance

theorem finiteEtale_baseChange_tau_of_finite (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J')
    (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' g) (hfin : IsFinite (tau H S sK g J' J h₁ h₂ h₃)) :
    IsFiniteEtale (bcMap (LocalizedIntegers.toK w) (tau H S sK g J' J h₁ h₂ h₃) (tauOver H S sK g J' J h₁ h₂ h₃)) := by
  have G' := good_quotient_datum S sK H.E J' h₁
  have G := good_quotient_datum S sK H.E J h₂
  obtain ⟨L, sL, le, -, nm, hg⟩ := exists_admissible_small_level H S sK g J' J h₁ h₂ ⊤ isOpen_univ
  have t1 : ConjugatesIntoSubgroup (dat S sK H.E J').L L 1 := fun b hb => by simpa using le hb
  obtain ⟨hu, hs⟩ := qAll H S sK J' h₁ L sL le nm t1
  have hfb : IsFinite (bcMap (LocalizedIntegers.toK w) (tau H S sK g J' J h₁ h₂ h₃) (tauOver H S sK g J' J h₁ h₂ h₃)) :=
    EtaleCohomologyTheory.Van.bcMap_fin _ _ _
  refine ⟨hfb, ?_⟩
  have e : (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) ≫ tau H S sK g J' J h₁ h₂ h₃ =
      S.τ g L _ sL G.sL hg ≫ (dat S sK H.E J).q := by
    rw [Category.assoc]; exact tau_spec₂ H S sK g J' J h₁ h₂ h₃ L sL le nm hg t1
  have h'' : ((S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) ≫ tau H S sK g J' J h₁ h₂ h₃) ≫
      (dat S sK H.E J).p ≫ M.f = (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) ≫ (dat S sK H.E J').p ≫ M.f := by
    rw [Category.assoc, tauOver]
  have h3 : (S.τ g L _ sL G.sL hg ≫ (dat S sK H.E J).q) ≫ (dat S sK H.E J).p ≫ M.f =
      (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) ≫ (dat S sK H.E J').p ≫ M.f := by rw [← e]; exact h''
  have hF : (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) ≫ (dat S sK H.E J').p ≫ M.f =
      S.p L _ sL (conj_le_of_le G'.rt (le.trans G'.le)) ≫ M.f := by
    rw [← Category.assoc, quotient_map_over_base H S sK J' h₁ L sL le t1]
  have hc : Etale (bcMap (LocalizedIntegers.toK w) (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) rfl ≫ bcMap (LocalizedIntegers.toK w) (tau H S sK g J' J h₁ h₂ h₃)
      (tauOver H S sK g J' J h₁ h₂ h₃)) := by
    rw [ShimuraTowerCohomology.bcMap_comp _ _ _ _ h'', baseChangeMap_congr _ _ _ e h'' h3]
    exact sideEt H S sK J h₂ L sL g hg _ _ hF h3
  have := pFin H S sK J h₂
  have := pFin H S sK J' h₁
  have : Smooth M.f := M.sp.1.smooth
  have : IsLocallyNoetherian (bc ((dat S sK H.E J).p ≫ M.f) (LocalizedIntegers.toK w)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd ((dat S sK H.E J).p ≫ M.f) (spectrumMap₂ (LocalizedIntegers.toK w)))
  have : IsLocallyNoetherian (bc ((dat S sK H.E J').p ≫ M.f) (LocalizedIntegers.toK w)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd ((dat S sK H.E J').p ≫ M.f) (spectrumMap₂ (LocalizedIntegers.toK w)))
  have : LocallyOfFiniteType (pullback.diagonal
      (bcMap (LocalizedIntegers.toK w) (tau H S sK g J' J h₁ h₂ h₃) (tauOver H S sK g J' J h₁ h₂ h₃))) :=
    locallyOfFiniteType_of_comp _ (pullback.fst _ _)
  have : Surjective (bcMap (LocalizedIntegers.toK w) (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q)
      (f' := (dat S sK H.E J').p ≫ M.f) rfl) :=
    MorphismProperty.of_isPullback (ShimuraTowerCohomology.bcMap_isPullback _ _) hs
  exact UnitaryShimuraModels.ValuativeTestSquares.etale_of_comp_of_etale_surj
    (bcMap (LocalizedIntegers.toK w) (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) rfl) _ inferInstance
end TransitionFiniteEtale
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}
theorem finiteEtale_baseChange_tau (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (g : UnitarySimilitudeGroupType B C) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' g) : IsFiniteEtale (bcMap (LocalizedIntegers.toK w) (tau H S sK g J' J h₁ h₂ h₃) (tauOver H S sK g J' J h₁ h₂ h₃)) :=
  TransitionFiniteEtale.finiteEtale_baseChange_tau_of_finite H S sK g J' J h₁ h₂ h₃ (tauFin H S sK g J' J h₁ h₂ h₃)

end SmallLevelTower
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace InvariantSectionDescent
open SmallLevelTower

theorem kPClosed (P : Ideal Zb) [P.IsMaximal] : IsAlgClosed (primeResidueField P) := by
  refine IsAlgClosed.of_exists_root _ fun f hm hirr => ?_
  have hs : Function.Surjective (algebraMap Zb (primeResidueField P)) := Ideal.algebraMap_residueField_surjective P
  obtain ⟨F, hF, hdeg, hFm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective _ hs f)) hm
  have hd : (F.map (algebraMap Zb Qb)).degree ≠ 0 := by
    rw [hFm.degree_map, hdeg]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hd
  have i1 : IsIntegral Zb α := ⟨F, hFm, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hα⟩
  have i2 : IsIntegral ℤ α := isIntegral_trans α i1
  let a : Zb := ⟨α, i2⟩
  have e0 : Polynomial.eval a F = 0 := by
    apply RingOfIntegers.coe_injective
    have : Polynomial.eval₂ (algebraMap Zb Qb) (algebraMap Zb Qb a) F = algebraMap Zb Qb (Polynomial.eval a F) :=
      Polynomial.eval₂_at_apply _ _
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hα
    exact this.symm.trans hα |>.trans (by simp)
  refine ⟨algebraMap Zb (primeResidueField P) a, ?_⟩
  rw [← hF, Polynomial.eval_map, Polynomial.eval₂_at_apply, e0, map_zero]

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}

theorem isQuotientOnSections_small_level (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) (L : Subgroup (UnitarySimilitudeGroupType B C))
    (sL : T.sm L) (le : L ≤ (dat S sK H.E J).L) (nm : NormalisesSubgroup₄ J L) (t1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L 1) :
    IsQuotientOnSections (S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q) (sg S L J sL nm) := by
  have G := good_quotient_datum S sK H.E J hJ
  have inv1 : IsQuotientOnSections (S.τ 1 L _ sL G.sL t1) (fun a : (dat S sK H.E J).L.subgroupOf J => sg S L J sL nm a) := by
    refine invRe (S.inv L _ sL G.sL le (fun a ha b hb => nm a (G.le ha) b hb) ⟨_, conj_le_of_le G.rt G.le⟩) ?_ ?_
    · intro a; exact ⟨⟨a.1.1, a.2⟩, rfl⟩
    · intro b; exact ⟨⟨⟨b.1, G.le b.2⟩, b.2⟩, rfl⟩
  have comm : ∀ a, sg S L J sL nm a ≫ S.τ 1 L _ sL G.sL t1 = S.τ 1 L _ sL G.sL t1 ≫ sg S _ J G.sL G.nm a := by
    intro a
    have p1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L (a.1 * 1) := fun b hb => by simpa using le (nmC nm a a.2 b hb)
    have p2 : ConjugatesIntoSubgroup (dat S sK H.E J).L L (1 * a.1) := fun b hb => by simpa using le (nmC nm a a.2 b hb)
    exact (S.τ_comp _ _ _ _ _ _ _ _ _ _ p1).trans ((τCg S _ _ _ _ _ _ _ _ (by group)).trans
      (S.τ_comp _ _ _ _ _ _ _ _ _ _ p2).symm)
  exact H.St (S.Z L) (S.Z _) _ (S.τ 1 L _ sL G.sL t1) (dat S sK H.E J).q J ((dat S sK H.E J).L.subgroupOf J)
    (sg S L J sL nm) (sg S _ J G.sL G.nm) inv1 comm G.inv

theorem geometric_points_lift_and_orbit (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) (L : Subgroup (UnitarySimilitudeGroupType B C))
    (sL : T.sm L) (le : L ≤ (dat S sK H.E J).L) (nm : NormalisesSubgroup₄ J L) (t1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L 1) (Ω : Type) [Field Ω]
    [IsAlgClosed Ω] :
    (∀ y y' : Sp Ω ⟶ S.Z L, y ≫ S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q =
      y' ≫ S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q → ∃ a, y' = y ≫ sg S L J sL nm a) ∧
    ∀ z : Sp Ω ⟶ (dat S sK H.E J).Q, ∃ y : Sp Ω ⟶ S.Z L, y ≫ S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q = z := by
  have G := good_quotient_datum S sK H.E J hJ
  have le' : L ≤ J := le.trans G.le
  have hq : (S.τ 1 L _ sL G.sL t1 ≫ (dat S sK H.E J).q) ≫ (dat S sK H.E J).p = S.p L _ sL (conj_le_of_le G.rt le') := by
    rw [Category.assoc, G.compEqTransitionOfLe, S.τ_p _ _ _ _ _ _ _ _ (by simpa using conj_le_of_le G.rt le')]
    exact pCg S L _ _ sL _ _ (one_mul _)
  have := S.fin L _ sL (conj_le_of_le G.rt le')
  obtain ⟨h1, h2, -⟩ := H.O _ _ _ _ _ _ J _ (act_level_action S sK L J sL nm le' _ G.rt) G.aff hq (isQuotientOnSections_small_level H S sK J hJ L sL le nm t1)
    inferInstance Ω
  exact ⟨fun y y' e => h1 y y' (by simpa only [Category.assoc] using e), fun z => by
    obtain ⟨y, hy⟩ := h2 z; exact ⟨y, by simpa only [Category.assoc] using hy⟩⟩

end InvariantSectionDescent
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace InvariantSectionDescent
open SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}

theorem ptY (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) (L : Subgroup (UnitarySimilitudeGroupType B C))
    (sL : T.sm L) (le : L ≤ (dat S sK H.E J).L) (t1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L 1) (g : UnitarySimilitudeGroupType B C) (r : ConjugatesIntoSubgroup K L g)
    (v : Over k w) (p : T.Pt) (y : Sp (ClosureValuationRing v.P) ⟶ S.Z L) (hy : y ≫ S.p L g sL r ≫ M.f = spectrumMap₂ v.toO)
    (e : spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y = (T.pt L p).1 ≫ S.j L) :
    y ≫ S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q = (SmallLevelTower.pt H S sK J v p).1 := by
  have G := good_quotient_datum S sK H.E J hJ
  have r1 : ConjugatesIntoSubgroup K L (1 * (dat S sK H.E J).g) := fun b hb => by simpa using G.rt b (G.le (le hb))
  have a1 : (Classical.choose (ptEx H S sK J v p)).1 = y ≫ S.τ 1 L _ sL G.sL t1 := by
    refine ptU H S sK _ G.sL _ _ (base_quotient_datum S sK H.E J).rL (base_quotient_datum S sK H.E J).rL v p _ _
      (Classical.choose (ptEx H S sK J v p)).2 ?_ (Classical.choose_spec (ptEx H S sK J v p)) ?_
    · rw [Category.assoc, reassoc_of% (S.τ_p _ _ _ _ _ _ _ _ r1), structureMap_independent_of_route H.U S sK L sL _ _ r1 r]; exact hy
    · rw [← Category.assoc, e, Category.assoc, S.τ_j, ← Category.assoc, T.pt_t, T.act_one]
  simp only [SmallLevelTower.pt]
  rw [a1, Category.assoc]

theorem tower_residue_points_orbit (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' 1) (v : Over k w)
    (nm : ∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J') (z : Pts ((dat S sK H.E J').p ≫ M.f) v.toRes) (p : T.Pt)
    (hz : z.1 ≫ tau H S sK 1 J' J h₁ h₂ h₃ = spectrumMap₂ (IsLocalRing.residue _) ≫ (SmallLevelTower.pt H S sK J v p).1) :
    ∃ a ∈ J, z.1 = spectrumMap₂ (IsLocalRing.residue _) ≫ (SmallLevelTower.pt H S sK J' v (T.act p a)).1 := by
  have G' := good_quotient_datum S sK H.E J' h₁
  have G := good_quotient_datum S sK H.E J h₂
  have hJJ : J' ≤ J := fun a ha => by simpa using h₃ a ha
  obtain ⟨L, sL, le, lU, nmL⟩ := admEx S sK H.E J h₂ _ (T.small_isOpen_isCompact _ G'.sL).1
  have nm' : NormalisesSubgroup₄ J' L := fun a ha => nmL a (hJJ ha)
  have t1 : ConjugatesIntoSubgroup (dat S sK H.E J').L L 1 := fun b hb => by simpa using lU hb
  have t1J : ConjugatesIntoSubgroup (dat S sK H.E J).L L 1 := fun b hb => by simpa using le hb
  have hT := tau_spec₂ H S sK 1 J' J h₁ h₂ h₃ L sL lU nm' t1J t1
  have := kPClosed v.P
  obtain ⟨y, hy⟩ := (geometric_points_lift_and_orbit H S sK J' h₁ L sL lU nm' t1 (primeResidueField v.P)).2 z.1
  have r : ConjugatesIntoSubgroup K L (dat S sK H.E J).g := conj_le_of_le G.rt (le.trans G.le)
  obtain ⟨yL, eL⟩ := ((H.V k w v _ _ _ _ _ (isProj_small_level S L _ sL r) (S.pb L _ sL r)).1 (T.pt L p)).exists
  have e1 := ptY H S sK J h₂ L sL le t1J _ r v p yL.1 yL.2 eL
  have e2 : y ≫ S.τ 1 L _ sL G.sL t1J ≫ (dat S sK H.E J).q =
      (spectrumMap₂ (IsLocalRing.residue _) ≫ yL.1) ≫ S.τ 1 L _ sL G.sL t1J ≫ (dat S sK H.E J).q := by
    calc y ≫ S.τ 1 L _ sL G.sL t1J ≫ (dat S sK H.E J).q
        = (y ≫ S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) ≫ tau H S sK 1 J' J h₁ h₂ h₃ := by
          rw [← hT]; simp only [Category.assoc]
      _ = _ := by rw [hy, hz, Category.assoc, e1]
  obtain ⟨a, ha⟩ := (geometric_points_lift_and_orbit H S sK J h₂ L sL le nmL t1J (primeResidueField v.P)).1 _ _ e2.symm
  refine ⟨a, a.2, ?_⟩
  have ra : ConjugatesIntoSubgroup K L (a.1 * (dat S sK H.E J).g) := fun b hb => by
    have := G.rt _ (G.le (le (nmC nmL a a.2 b hb))); simpa [_root_.mul_inv_rev, mul_assoc] using this
  have e3 := ptY H S sK J' h₁ L sL lU t1 _ r v (T.act p a) (yL.1 ≫ sg S L J sL nmL a) (by
      rw [Category.assoc, sg, reassoc_of% (S.τ_p _ _ _ _ _ _ _ _ ra), structureMap_independent_of_route H.U S sK L sL _ _ ra r]; exact yL.2)
    (by rw [← Category.assoc, eL, Category.assoc, sg, S.τ_j, ← Category.assoc, T.pt_t])
  rw [← hy, ha, ← e3]
  simp only [Category.assoc]

end InvariantSectionDescent
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace InvariantSectionDescent
open SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}

theorem appLE_apply_congr_hom {X Y : SmallScheme₃} {x y : X ⟶ Y} (e : x = y) (U : Y.Opens) (V : X.Opens) (h₁ : V ≤ x ⁻¹ᵁ U)
    (h₂ : V ≤ y ⁻¹ᵁ U) (s : Γ(Y, U)) : x.appLE U V h₁ s = y.appLE U V h₂ s := by subst e; rfl

theorem appLE_appLE_eq_comp {X Y Z : SmallScheme₃} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (V : Y.Opens) (W : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U)
    (e₂ : W ≤ f ⁻¹ᵁ V) (s : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ s) =
      (f ≫ g).appLE U W (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s := by
  rw [← Scheme.Hom.appLE_comp_appLE]; rfl

theorem ptG (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C)) (hJ : IsOpenCompactConjugateInto K J) (L : Subgroup (UnitarySimilitudeGroupType B C))
    (sL : T.sm L) (le : L ≤ (dat S sK H.E J).L) (t1 : ConjugatesIntoSubgroup (dat S sK H.E J).L L 1) (v : Over k w) (p : T.Pt) :
    spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (SmallLevelTower.pt H S sK J v p).1 =
      (T.pt L p).1 ≫ S.j L ≫ S.τ 1 L _ sL (good_quotient_datum S sK H.E J hJ).sL t1 ≫ (dat S sK H.E J).q := by
  have G := good_quotient_datum S sK H.E J hJ
  have r : ConjugatesIntoSubgroup K L (dat S sK H.E J).g := conj_le_of_le G.rt (le.trans G.le)
  obtain ⟨yL, eL⟩ := ((H.V k w v _ _ _ _ _ (isProj_small_level S L _ sL r) (S.pb L _ sL r)).1 (T.pt L p)).exists
  rw [← ptY H S sK J hJ L sL le t1 _ r v p yL.1 yL.2 eL, ← Category.assoc, eL, Category.assoc]

theorem appLE_congr_hom_subst {X Y : SmallScheme₃} {x y : X ⟶ Y} (e : x = y) (U : Y.Opens) (V : X.Opens) (h : V ≤ x ⁻¹ᵁ U) (s : Γ(Y, U)) :
    x.appLE U V h s = y.appLE U V (e ▸ h) s := by subst e; rfl

theorem descGen {Y Q' Q : SmallScheme₃} (φ' : Y ⟶ Q') (τ : Q' ⟶ Q) {G G' : Type} (σ : G → (Y ⟶ Y)) (σ' : G' → (Y ⟶ Y))
    (iJ : IsQuotientOnSections (φ' ≫ τ) σ) (iJ' : IsQuotientOnSections φ' σ') (U : Q.Opens) (s : Γ(Q', τ ⁻¹ᵁ U))
    (hinv : ∀ a, (σ a).appLE ((φ' ≫ τ) ⁻¹ᵁ U) ((φ' ≫ τ) ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, iJ.inv a])
      (φ'.app (τ ⁻¹ᵁ U) s) = φ'.app (τ ⁻¹ᵁ U) s) : ∃ s₀, τ.app U s₀ = s := by
  obtain ⟨t, ht⟩ := iJ.desc U (φ'.app (τ ⁻¹ᵁ U) s) hinv
  exact ⟨t, iJ'.inj _ (by rw [← ht, Scheme.Hom.comp_app]; exact (ConcreteCategory.comp_apply _ _ t).symm)⟩

theorem appTwo {X Y Q' : SmallScheme₃} (f : X ⟶ Y) (h : Y ⟶ Q') (V : Q'.Opens) (W : Y.Opens) (hW : W = h ⁻¹ᵁ V)
    (e1 : ⊤ ≤ f ⁻¹ᵁ W) (s : Γ(Q', V)) :
    ∃ e3, f.appLE W ⊤ e1 (h.appLE V W hW.le s) = (f ≫ h).appLE V ⊤ e3 s := by
  subst hW; exact ⟨_, appLE_appLE_eq_comp f h V _ ⊤ le_rfl e1 s⟩

theorem appThree {X Y Q' : SmallScheme₃} (f : X ⟶ Y) (g : Y ⟶ Y) (h : Y ⟶ Q') (V : Q'.Opens) (W : Y.Opens)
    (hW : W = h ⁻¹ᵁ V) (e1 : ⊤ ≤ f ⁻¹ᵁ W) (e2 : W ≤ g ⁻¹ᵁ W) (s : Γ(Q', V)) :
    ∃ e3, f.appLE W ⊤ e1 (g.appLE W W e2 (h.appLE V W hW.le s)) = (f ≫ g ≫ h).appLE V ⊤ e3 s := by
  subst hW
  exact ⟨_, (congrArg _ (appLE_appLE_eq_comp g h V _ _ le_rfl e2 s)).trans (appLE_appLE_eq_comp f (g ≫ h) V _ ⊤ _ e1 s)⟩

theorem tower_section_descent (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' 1) (v : Over k w)
    (U : (dat S sK H.E J).Q.Opens) (s : Γ((dat S sK H.E J').Q, tau H S sK 1 J' J h₁ h₂ h₃ ⁻¹ᵁ U))
    (nm : ∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J')
    (hs : ∀ p, ∀ a ∈ J, ∀ h h', (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (SmallLevelTower.pt H S sK J' v p).1).appLE _ ⊤ h s =
      (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (SmallLevelTower.pt H S sK J' v (T.act p a)).1).appLE _ ⊤ h' s) :
    ∃ s₀ : Γ((dat S sK H.E J).Q, U), (tau H S sK 1 J' J h₁ h₂ h₃).app U s₀ = s := by
  have G' := good_quotient_datum S sK H.E J' h₁
  have G := good_quotient_datum S sK H.E J h₂
  have hJJ : J' ≤ J := fun a ha => by simpa using h₃ a ha
  obtain ⟨L, sL, le, lU, nmL⟩ := admEx S sK H.E J h₂ _ (T.small_isOpen_isCompact _ G'.sL).1
  have nm' : NormalisesSubgroup₄ J' L := fun a ha => nmL a (hJJ ha)
  have t1 : ConjugatesIntoSubgroup (dat S sK H.E J').L L 1 := fun b hb => by simpa using lU hb
  have t1J : ConjugatesIntoSubgroup (dat S sK H.E J).L L 1 := fun b hb => by simpa using le hb
  have hT : (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) ≫ tau H S sK 1 J' J h₁ h₂ h₃ =
      S.τ 1 L _ sL G.sL t1J ≫ (dat S sK H.E J).q := by
    rw [Category.assoc]; exact tau_spec₂ H S sK 1 J' J h₁ h₂ h₃ L sL lU nm' t1J t1
  have iJ : IsQuotientOnSections ((S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) ≫ tau H S sK 1 J' J h₁ h₂ h₃) (sg S L J sL nmL) := by
    rw [hT]; exact isQuotientOnSections_small_level H S sK J h₂ L sL le nmL t1J
  refine descGen _ _ _ _ iJ (isQuotientOnSections_small_level H S sK J' h₁ L sL lU nm' t1) U s fun a => ?_
  have r : ConjugatesIntoSubgroup K L (dat S sK H.E J).g := conj_le_of_le G.rt (le.trans G.le)
  have := S.fin L _ sL r
  have : Smooth M.f := M.sp.1.smooth
  refine H.D k w (S.Z L) (T.S L) (S.p L _ sL r ≫ M.f) (T.f L) (S.j L) _ _ _ (S.flat L _ sL r) (S.red L sL ⟨_, r⟩)
    inferInstance (S.pb L _ sL r) fun x hx => ?_
  obtain ⟨p, rfl⟩ := T.pt_surj L sL x
  have g1 : (T.pt L p).1 ≫ S.j L ≫ S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q =
      spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (SmallLevelTower.pt H S sK J' v p).1 := (ptG H S sK J' h₁ L sL lU t1 v p).symm
  have g2 : ((T.pt L p).1 ≫ S.j L) ≫ sg S L J sL nmL a ≫ S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q =
      spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (SmallLevelTower.pt H S sK J' v (T.act p a)).1 := by
    rw [ptG H S sK J' h₁ L sL lU t1 v, sg]
    simp only [Category.assoc]
    rw [← Category.assoc (S.j L), S.τ_j]
    simp only [← Category.assoc]
    rw [T.pt_t]
  simp only [Scheme.Hom.app_eq_appLE]
  obtain ⟨e3, k3⟩ := appThree ((T.pt L p).1 ≫ S.j L) (sg S L J sL nmL a) (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q)
    (tau H S sK 1 J' J h₁ h₂ h₃ ⁻¹ᵁ U) _ rfl hx (by
      show _ ≤ (sg S L J sL nmL a ≫ ((S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q) ≫ tau H S sK 1 J' J h₁ h₂ h₃)) ⁻¹ᵁ U
      rw [iJ.inv a]; simp only [Scheme.Hom.comp_preimage, le_refl]) s
  obtain ⟨e4, k4⟩ := appTwo ((T.pt L p).1 ≫ S.j L) (S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q)
    (tau H S sK 1 J' J h₁ h₂ h₃ ⁻¹ᵁ U) _ rfl hx s
  have g1' : ((T.pt L p).1 ≫ S.j L) ≫ S.τ 1 L _ sL G'.sL t1 ≫ (dat S sK H.E J').q =
      spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (SmallLevelTower.pt H S sK J' v p).1 := by rw [Category.assoc]; exact g1
  exact k3.trans ((appLE_congr_hom_subst g2 _ _ _ s).trans ((hs p a a.2 _ _).symm.trans ((appLE_congr_hom_subst g1' _ _ e4 s).symm.trans k4.symm)))

end InvariantSectionDescent
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

namespace GenericPointOpen

theorem away_frac (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L] [Algebra R L]
    [IsFractionRing R L] : ∃ ϖ : R, IsLocalization.Away ϖ L := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  refine ⟨ϖ, ?_⟩
  have h0 : ϖ ≠ 0 := hϖ.ne_zero
  have : IsLocalization (nonZeroDivisors R) (Localization.Away ϖ) :=
    IsLocalization.of_le_of_exists_dvd (M := Submonoid.powers ϖ) (nonZeroDivisors R)
      (powers_le_nonZeroDivisors_of_noZeroDivisors h0) fun n hn => by
        obtain ⟨m, u, rfl⟩ :=
          IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hn) hϖ
        exact ⟨ϖ ^ m, ⟨m, rfl⟩, ⟨↑u⁻¹, by rw [mul_right_comm, Units.mul_inv, one_mul]⟩⟩
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers ϖ)
    (IsLocalization.algEquiv (nonZeroDivisors R) (Localization.Away ϖ) L)

theorem isOpenImmersion_generic_point (k : Fld) [NumberField k] (w : Pl k) : IsOpenImmersion (spectrumMap₂ (LocalizedIntegers.toK w)) := by
  let _ := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w
  have := UnitaryShimuraModels.GenericFibreUniqueness.localRing_frac w
  obtain ⟨ϖ, _⟩ := away_frac (LocalizedIntegers w) k
  exact IsOpenImmersion.of_isLocalization (S := k) ϖ

theorem appTop_ι {W Y : Scheme} {U : Y.Opens} (φ : W ⟶ (U : Scheme)) (ψ : W ⟶ Y) (e : φ ≫ U.ι = ψ)
    (hU : ⊤ ≤ U.ι ⁻¹ᵁ U) (h : ⊤ ≤ ψ ⁻¹ᵁ U) (s : Γ(Y, U)) :
    φ.appTop (U.ι.appLE U ⊤ hU s) = ψ.appLE U ⊤ h s := by
  subst e
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  have := Scheme.Hom.appLE_comp_appLE φ U.ι U ⊤ (φ ⁻¹ᵁ ⊤) hU le_rfl
  exact congrArg (fun g => g.hom s) this

theorem appLE_ι_inj {Y : Scheme} (U : Y.Opens) (hU : ⊤ ≤ U.ι ⁻¹ᵁ U) :
    Function.Injective (U.ι.appLE U ⊤ hU) := by
  have e : U.ι.appLE U ⊤ hU = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  intro a b hab
  rw [e] at hab
  have h2 := congrArg U.topIso.hom hab
  rwa [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at h2

end GenericPointOpen

theorem ptDense : PtDense := by
  intro k _ w Z S f fS j U s s' hf hred hlft hpb hpt
  have hj : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip (GenericPointOpen.isOpenImmersion_generic_point k w)
  have hS : IsReduced S := isReduced_of_isOpenImmersion j
  have hfS : LocallyOfFiniteType fS := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hpb hlft
  have hU : ⊤ ≤ U.ι ⁻¹ᵁ U := by simp
  have hpbU : IsPullback (j ∣_ U) ((j ⁻¹ᵁ U).ι ≫ fS) (U.ι ≫ f) (spectrumMap₂ (LocalizedIntegers.toK w)) :=
    (isPullback_morphismRestrict j U).paste_vert hpb
  have hgen : (j ∣_ U).appTop (U.ι.appLE U ⊤ hU s) = (j ∣_ U).appTop (U.ι.appLE U ⊤ hU s') := by
    have hab := (UnitaryShimuraModels.glue_holds₂ k Qb (algebraMap k Qb) (j ⁻¹ᵁ U) 𝔸(Unit; Sp k) ((j ⁻¹ᵁ U).ι ≫ fS)
      (𝔸(Unit; Sp k) ↘ Sp k)).1 inferInstance
      (AffineSpace.homOfVector ((j ⁻¹ᵁ U).ι ≫ fS) (fun _ : Unit => (j ∣_ U).appTop (U.ι.appLE U ⊤ hU s)))
      (AffineSpace.homOfVector ((j ⁻¹ᵁ U).ι ≫ fS) (fun _ : Unit => (j ∣_ U).appTop (U.ι.appLE U ⊤ hU s')))
      (AffineSpace.homOfVector_over ..) (AffineSpace.homOfVector_over ..) (fun x hx => by
        have e1 : (x ≫ j ∣_ U) ≫ U.ι = (x ≫ (j ⁻¹ᵁ U).ι) ≫ j := by simp [morphismRestrict_ι]
        have h1 : ⊤ ≤ ((x ≫ (j ⁻¹ᵁ U).ι) ≫ j) ⁻¹ᵁ U := by rw [← e1]; simp
        have key : ∀ t, x.appTop ((j ∣_ U).appTop (U.ι.appLE U ⊤ hU t)) =
            ((x ≫ (j ⁻¹ᵁ U).ι) ≫ j).appLE U ⊤ h1 t := fun t =>
          GenericPointOpen.appTop_ι (x ≫ j ∣_ U) _ e1 hU h1 t
        have hpx := hpt ⟨x ≫ (j ⁻¹ᵁ U).ι, by simpa using hx⟩ h1
        apply AffineSpace.hom_ext
        · simp only [Category.assoc, AffineSpace.homOfVector_over]
        · intro i
          rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
            AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord, key, key]
          exact hpx)
    have := congrArg (fun m => m.appTop (AffineSpace.coord (Sp k) ())) hab
    simpa only [AffineSpace.homOfVector_appTop_coord] using this
  have hAff := genericFibreExtensionUnique_holds k w (U : SmallScheme₃) 𝔸(Unit; Sp (LocalizedIntegers w)) (j ⁻¹ᵁ U) (U.ι ≫ f) (𝔸(Unit; Sp (LocalizedIntegers w)) ↘ Sp (LocalizedIntegers w))
    ((j ⁻¹ᵁ U).ι ≫ fS) (j ∣_ U)
    (AffineSpace.homOfVector (U.ι ≫ f) (fun _ : Unit => U.ι.appLE U ⊤ hU s))
    (AffineSpace.homOfVector (U.ι ≫ f) (fun _ : Unit => U.ι.appLE U ⊤ hU s'))
    inferInstance inferInstance inferInstance hpbU (AffineSpace.homOfVector_over ..)
    (AffineSpace.homOfVector_over ..) (by
      rw [AffineSpace.comp_homOfVector, AffineSpace.comp_homOfVector]
      congr 1
      funext _
      exact hgen)
  have hst : U.ι.appLE U ⊤ hU s = U.ι.appLE U ⊤ hU s' := by
    have := congrArg (fun m => m.appTop (AffineSpace.coord (Sp (LocalizedIntegers w)) ())) hAff
    simpa only [AffineSpace.homOfVector_appTop_coord] using this
  exact GenericPointOpen.appLE_ι_inj U hU hst

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}
theorem residue_points_orbit_level (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' 1) (v : Over k w)
    (nm : ∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J') (z : Pts ((dat S sK H.E J').p ≫ M.f) v.toRes) (p : T.Pt)
    (hz : z.1 ≫ tau H S sK 1 J' J h₁ h₂ h₃ = spectrumMap₂ (IsLocalRing.residue _) ≫ (pt H S sK J v p).1) :
    ∃ a ∈ J, z.1 = spectrumMap₂ (IsLocalRing.residue _) ≫ (pt H S sK J' v (T.act p a)).1 := by
  exact InvariantSectionDescent.tower_residue_points_orbit H S sK J' J h₁ h₂ h₃ v nm z p hz

theorem exists_section_descent_level (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J) (h₃ : ConjugatesIntoSubgroup J J' 1) (v : Over k w)
    (U : (dat S sK H.E J).Q.Opens) (s : Γ((dat S sK H.E J').Q, tau H S sK 1 J' J h₁ h₂ h₃ ⁻¹ᵁ U))
    (nm : ∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J')
    (hs : ∀ p, ∀ a ∈ J, ∀ h h', (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (pt H S sK J' v p).1).appLE _ ⊤ h s =
      (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (pt H S sK J' v (T.act p a)).1).appLE _ ⊤ h' s) :
    ∃ s₀ : Γ((dat S sK H.E J).Q, U), (tau H S sK 1 J' J h₁ h₂ h₃).app U s₀ = s := by
  exact InvariantSectionDescent.tower_section_descent H S sK J' J h₁ h₂ h₃ v U s nm hs

end SmallLevelTower
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace SmallLevelTower
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {M : Model T E₀ K ψ}

def tower (H : QuotientStepHypotheses) (S : SmallT M) (sK : T.sm K) : ITower M where
  Z J := (dat S sK H.E J).Q
  f J := (dat S sK H.E J).p ≫ M.f
  flat J h := (flat_isReduced_normW_quotient_level H S sK J h).1
  proj J h := isProj_quotient_level H S sK J h
  red J h := (flat_isReduced_normW_quotient_level H S sK J h).2.1
  norm J h := (flat_isReduced_normW_quotient_level H S sK J h).2.2
  τ g J' J h₁ h₂ h₃ := tau H S sK g J' J h₁ h₂ h₃
  τ_over g J' J h₁ h₂ h₃ := tauOver H S sK g J' J h₁ h₂ h₃
  τ_fin g J' J h₁ h₂ h₃ := tauFin H S sK g J' J h₁ h₂ h₃
  transition_finiteEtale g J' J h₁ h₂ h₃ := finiteEtale_baseChange_tau H S sK g J' J h₁ h₂ h₃
  τ_comp g h J'' J' J h₀ h₁ h₂ h₃ h₄ h₅ := tauComp H S sK g h J'' J' J h₀ h₁ h₂ h₃ h₄ h₅
  τ_mem g J h₁ h₃ hg := tauMem H S sK g J h₁ h₃ hg
  e := eK H S sK
  e_over := eOver H S sK
  j J s h := jS H S sK J s h
  j_isPullback J s h := jPb H S sK J s h
  j_t g J' J s₁ s₂ h₁ h₂ h₃ := generic_inclusion_comp_transition H S sK g J' J h₁ h₂ h₃ s₁ s₂
  j_K s h := jK H S sK s h
  pt J v p := pt H S sK J v p
  pt_j J s h v p := ptJ H S sK J s h v p
  pt_τ g J' J h₁ h₂ h₃ v p := ptT H S sK g J' J h₁ h₂ h₃ v p
  pt_surj J v h := ptSurj H S sK J v h
  pt_eq J v p p' h := ptEq H S sK J v p p' h
  lift J v h z := exists_lift_residue_point H S sK J v h z
  orb J' J h₁ h₂ h₃ v nm z p hz := residue_points_orbit_level H S sK J' J h₁ h₂ h₃ v nm z p hz
  desc J' J h₁ h₂ h₃ v U s nm hs := exists_section_descent_level H S sK J' J h₁ h₂ h₃ v U s nm hs

end SmallLevelTower

theorem quotStep : QuotStep := by
  intro hE hC hF hO hFl hSt hV hLi hU hD hEt k E₀ _ _ B _ _ _ _ N _ C I T K w ψ M sK S
  exact ⟨SmallLevelTower.tower ⟨hE, hC, hF, hO, hFl, hSt, hV, hLi, hU, hD, hEt⟩ S sK⟩

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower

theorem integralTower_exists : IwahoriModel.IwahoriLevelModel₂.IntegralTowerExists := by
  intro k E₀ _ _ B _ _ _ _ N _ C I T K w ψ M sK
  obtain ⟨S⟩ := smallEx nSwap conjugatorCorrespondence_holds qcR nFin nGen nFlat nSelf genericFibreExtensionUnique_holds normInv galGen k E₀ B N C I T K w ψ M sK
  exact quotStep quotEx quotCat quotFin quotOrb quotFlat qStage ptV ptLift genericFibreExtensionUnique_holds ptDense quotEt k E₀ B N C I T K w ψ M sK S

end UnitaryCusps.NormalisationTower
end
end
