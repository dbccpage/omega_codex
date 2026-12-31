import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Matching
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusLattice
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

def NormalisationSwap : Prop := ∀ (S X Bs Cs Cs' : SmallScheme₃) (s : X ⟶ Bs) (a b : S ⟶ X) [QuasiCompact a] [QuasiSeparated a]
  [QuasiCompact b] [QuasiSeparated b] (j₁ : S ⟶ Cs) (c₁ c₂ : Cs ⟶ X) (j₂ : S ⟶ Cs') (c₁' c₂' : Cs' ⟶ X),
  IsSeparated s → IsIntegralHom c₂ → IsIntegralHom c₂' → c₁ ≫ s = c₂ ≫ s → c₁' ≫ s = c₂' ≫ s → j₁ ≫ c₂ = a → j₁ ≫ c₁ = b → j₂ ≫ c₂' = b →
  j₂ ≫ c₁' = a → ∃ φ : a.normalization ⟶ b.normalization, IsIso φ ∧ a.toNormalization ≫ φ = b.toNormalization

def ConjugatorCorrespondence : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N) (T : Tower C I)
  (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ : Spl B N w) (M : Model T E₀ K ψ) (sK : T.sm K) (J : Subgroup (UnitarySimilitudeGroupType B C))
  (sJ : T.sm J) (h₁ h₂ : UnitarySimilitudeGroupType B C) (e₁ : ∀ a ∈ J, h₁⁻¹ * a * h₁ ∈ K) (e₂ : ∀ a ∈ J, h₂⁻¹ * a * h₂ ∈ K),
  ∃ (Cs : SmallScheme₃) (j' : T.S J ⟶ Cs) (c₁ c₂ : Cs ⟶ M.X), IsFinite c₂ ∧ c₁ ≫ M.f = c₂ ≫ M.f ∧ j' ≫ c₂ = T.t h₁ J K sJ sK e₁ ≫ M.j ∧
    j' ≫ c₁ = T.t h₂ J K sJ sK e₂ ≫ M.j

def QcR : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (X S₀ S : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w)) (f₀ : S₀ ⟶ Sp k)
  (j₀ : S₀ ⟶ X) (c : S ⟶ S₀), IsPullback j₀ f₀ f (spectrumMap₂ (LocalizedIntegers.toK w)) → IsFinite c →
  QuasiCompact (c ≫ j₀) ∧ QuasiSeparated (c ≫ j₀)

def NormalisationInCoverFinite : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (X S₀ S : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w)) (f₀ : S₀ ⟶ Sp k)
  (j₀ : S₀ ⟶ X) (c : S ⟶ S₀) [QuasiCompact (c ≫ j₀)] [QuasiSeparated (c ≫ j₀)], Smooth f → IsProj f →
  IsPullback j₀ f₀ f (spectrumMap₂ (LocalizedIntegers.toK w)) → IsFiniteEtale c → IsFinite (c ≫ j₀).fromNormalization

def NormalisationGenericFibre : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (X S₀ S : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w)) (f₀ : S₀ ⟶ Sp k)
  (j₀ : S₀ ⟶ X) (c : S ⟶ S₀) [QuasiCompact (c ≫ j₀)] [QuasiSeparated (c ≫ j₀)], Smooth f → IsProj f →
  IsPullback j₀ f₀ f (spectrumMap₂ (LocalizedIntegers.toK w)) → IsFiniteEtale c →
  IsPullback (c ≫ j₀).toNormalization (c ≫ f₀) ((c ≫ j₀).fromNormalization ≫ f) (spectrumMap₂ (LocalizedIntegers.toK w))

def NormalisationFlatNormal : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (X S₀ S : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w)) (f₀ : S₀ ⟶ Sp k)
  (j₀ : S₀ ⟶ X) (c : S ⟶ S₀) [QuasiCompact (c ≫ j₀)] [QuasiSeparated (c ≫ j₀)], Smooth f → IsProj f →
  IsPullback j₀ f₀ f (spectrumMap₂ (LocalizedIntegers.toK w)) → IsFiniteEtale c →
  Flat ((c ≫ j₀).fromNormalization ≫ f) ∧ IsReduced (c ≫ j₀).normalization ∧ IsIntegrallyClosedInGenericFibre ((c ≫ j₀).fromNormalization ≫ f)

def NormalisationInGenericFibreSelf : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (X S₀ : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w)) (f₀ : S₀ ⟶ Sp k)
  (j₀ : S₀ ⟶ X) [QuasiCompact j₀] [QuasiSeparated j₀], Smooth f → IsProj f →
  IsPullback j₀ f₀ f (spectrumMap₂ (LocalizedIntegers.toK w)) → IsIso j₀.fromNormalization

def GenericFibreExtensionUnique : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (Z Y S : SmallScheme₃) (f : Z ⟶ Sp (LocalizedIntegers w)) (g : Y ⟶ Sp (LocalizedIntegers w))
  (fS : S ⟶ Sp k) (j : S ⟶ Z) (u u' : Z ⟶ Y), Flat f → IsReduced Z → IsSeparated g →
  IsPullback j fS f (spectrumMap₂ (LocalizedIntegers.toK w)) → u ≫ g = f → u' ≫ g = f → j ≫ u = j ≫ u' → u = u'

def PtV : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (v : Over k w) (Z S : SmallScheme₃) (f : Z ⟶ Sp (LocalizedIntegers w))
  (fS : S ⟶ Sp k) (j : S ⟶ Z), IsProj f → IsPullback j fS f (spectrumMap₂ (LocalizedIntegers.toK w)) →
  (∀ x : Pts fS (algebraMap k Qb), ∃! y : Pts f v.toO, spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 = x.1 ≫ j) ∧
  ∀ y : Pts f v.toO, ∃ x : Pts fS (algebraMap k Qb), spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 = x.1 ≫ j

def PtLift : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (v : Over k w) (Z : SmallScheme₃) (f : Z ⟶ Sp (LocalizedIntegers w)),
  Flat f → LocallyOfFiniteType f → ∀ z : Pts f v.toRes, ∃ y : Pts f v.toO, spectrumMap₂ (IsLocalRing.residue _) ≫ y.1 = z.1

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura
namespace LocalRingMapComposition

theorem specMap_comp₆ {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : T →+* R) :
    spectrumMap₂ φ ≫ spectrumMap₂ ψ = spectrumMap₂ (φ.comp ψ) := by
  rw [spectrumMap₂, spectrumMap₂, spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem toQ_eq {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) :
    (ClosureValuationRing.toQ v.P).comp v.toO = (algebraMap k Qb).comp (LocalizedIntegers.toK w) :=
  UnitaryShimuraModels.GenericFibreUniqueness.toQ_comp_toO₂ v

theorem sqQ {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) :
    spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ spectrumMap₂ v.toO = spectrumMap₂ (algebraMap k Qb) ≫ spectrumMap₂ (LocalizedIntegers.toK w) := by
  rw [specMap_comp₆, specMap_comp₆, toQ_eq]

theorem symm_comp {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) :
    (UnitaryShimuraModels.GenericFibreUniqueness.opE v.P).symm.toRingHom.comp ((UnitaryShimuraModels.GenericFibreUniqueness.opE v.P).toRingHom.comp v.toO) = v.toO := by
  ext a; simp

theorem toQ_symm {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) :
    (ClosureValuationRing.toQ v.P).comp (UnitaryShimuraModels.GenericFibreUniqueness.opE v.P).symm.toRingHom = algebraMap (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P) Qb := by
  ext z
  have := UnitaryShimuraModels.GenericFibreUniqueness.coe_valuationSubringEquiv v.P ((UnitaryShimuraModels.GenericFibreUniqueness.opE v.P).symm z)
  simp only [RingEquiv.apply_symm_apply] at this
  simpa using this.symm

end LocalRingMapComposition
open LocalRingMapComposition

theorem ptV : PtV := by
  intro k _ w v Z S f fS j hf hpb
  have hpr : IsProper f := UnitaryShimuraModels.GenericFibreUniqueness.isProper_of_isProj hf
  have uniq : ∀ y y' : Pts f v.toO, spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 = spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y'.1 → y = y' := by
    intro y y' h
    apply Subtype.ext
    exact ext_of_isDominant_of_isSeparated f (y.2.trans y'.2.symm) (spectrumMap₂ (ClosureValuationRing.toQ v.P)) h
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have hsq : (x.1 ≫ j) ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P) Qb)) ≫
        spectrumMap₂ ((UnitaryShimuraModels.GenericFibreUniqueness.opE v.P).toRingHom.comp v.toO) := by
      change (x.1 ≫ j) ≫ f = spectrumMap₂ (algebraMap (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P) Qb) ≫ _
      rw [Category.assoc, hpb.w, ← Category.assoc, x.2, ← sqQ v, ← toQ_symm, ← specMap_comp₆, Category.assoc,
        specMap_comp₆ (UnitaryShimuraModels.GenericFibreUniqueness.opE v.P).symm.toRingHom, symm_comp]
    let Sq : ValuativeCommSq f := ⟨UnitaryShimuraModels.GenericFibreUniqueness.opV v.P, Qb, x.1 ≫ j,
      spectrumMap₂ ((UnitaryShimuraModels.GenericFibreUniqueness.opE v.P).toRingHom.comp v.toO), ⟨hsq⟩⟩
    have hl : Sq.commSq.HasLift :=
      (IsProper.eq_valuativeCriterion ▸ hpr : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓
        @LocallyOfFiniteType) f).1.1.1.existence Sq
    obtain ⟨l, hl1, hl2⟩ := hl.exists_lift
    have e1 : (spectrumMap₂ (UnitaryShimuraModels.GenericFibreUniqueness.opE v.P).symm.toRingHom ≫ l) ≫ f = spectrumMap₂ v.toO := by
      rw [Category.assoc]
      change _ ≫ (l ≫ f) = _
      rw [hl2]
      change spectrumMap₂ _ ≫ spectrumMap₂ ((UnitaryShimuraModels.GenericFibreUniqueness.opE v.P).toRingHom.comp v.toO) = _
      rw [specMap_comp₆, symm_comp]
    have e2 : spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ spectrumMap₂ (UnitaryShimuraModels.GenericFibreUniqueness.opE v.P).symm.toRingHom ≫ l = x.1 ≫ j := by
      rw [← Category.assoc, specMap_comp₆, toQ_symm]
      exact hl1
    exact ⟨⟨_, e1⟩, e2, fun y' hy' => uniq _ _ (hy'.trans e2.symm)⟩
  · have h : (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1) ≫ f = spectrumMap₂ (algebraMap k Qb) ≫ spectrumMap₂ (LocalizedIntegers.toK w) := by
      rw [Category.assoc, y.2, sqQ]
    exact ⟨⟨hpb.lift _ _ h, hpb.lift_snd _ _ h⟩, (hpb.lift_fst _ _ h).symm⟩

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace SeparatedExtension

lemma sepExt {W Z P X : Scheme.{0}} (t : W ⟶ Z) (q : P ⟶ X) [IsSeparated q] (v w : Z ⟶ P)
    (ht : t.ker = ⊥) (hq : v ≫ q = w ≫ q) (h : t ≫ v = t ≫ w) : v = w := by
  let l : Z ⟶ pullback q q := pullback.lift v w hq
  let i := pullback.snd (pullback.diagonal q) l
  let t' : W ⟶ pullback (pullback.diagonal q) l :=
    pullback.lift (t ≫ v) t (by
      apply pullback.hom_ext <;>
        simp only [l, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
          pullback.lift_fst, pullback.lift_snd, Category.comp_id, h])
  have hti : t' ≫ i = t := pullback.lift_snd _ _ _
  have : IsIso i := by
    rw [IsClosedImmersion.isIso_iff_ker_eq_bot]
    exact le_bot_iff.mp ((t'.le_ker_comp i).trans (by rw [hti, ht]))
  have hl : l = inv i ≫ pullback.fst _ l ≫ pullback.diagonal q := by
    rw [pullback.condition, IsIso.inv_hom_id_assoc]
  have hv : v = l ≫ pullback.fst q q := (pullback.lift_fst _ _ _).symm
  have hw : w = l ≫ pullback.snd q q := (pullback.lift_snd _ _ _).symm
  rw [hv, hw, hl]
  simp

lemma side {S X Bs Cs P : Scheme.{0}} (s : X ⟶ Bs) (p r : P ⟶ X) (hP : IsPullback p r s s)
    [IsSeparated p] (a : S ⟶ X) [QuasiCompact a] [QuasiSeparated a] (Φ : S ⟶ P)
    [QuasiCompact Φ] [QuasiSeparated Φ] (j : S ⟶ Cs) (c₁ c₂ : Cs ⟶ X) [IsIntegralHom c₂]
    (hc : c₂ ≫ s = c₁ ≫ s) (hΦa : Φ ≫ p = a) (hΦb : Φ ≫ r = j ≫ c₁) (e₁ : j ≫ c₂ = a) :
    ∃ ψ : Φ.normalization ⟶ a.normalization, IsIso ψ ∧
      Φ.toNormalization ≫ ψ = a.toNormalization := by
  let d := a.normalizationDesc j c₂ e₁.symm
  have hd₁ : a.toNormalization ≫ d = j := a.toNormalization_normalizationDesc _ _ _
  have hd₂ : d ≫ c₂ = a.fromNormalization := a.normalizationDesc_comp _ _ _
  let u : a.normalization ⟶ P := hP.lift (d ≫ c₂) (d ≫ c₁) (by simp only [Category.assoc, hc])
  have hu₁ : u ≫ p = a.fromNormalization := (hP.lift_fst _ _ _).trans hd₂
  have hu₂ : u ≫ r = d ≫ c₁ := hP.lift_snd _ _ _
  have : IsIntegralHom u := by
    have : IsIntegralHom (u ≫ p) := hu₁ ▸ inferInstance
    exact .of_comp u p
  have hΦu : Φ = a.toNormalization ≫ u := hP.hom_ext
    (by rw [hΦa, Category.assoc, hu₁, a.toNormalization_fromNormalization])
    (by rw [hΦb, Category.assoc, hu₂, ← Category.assoc, hd₁])
  let m := Φ.normalizationDesc a.toNormalization u hΦu
  have hm₁ : Φ.toNormalization ≫ m = a.toNormalization := Φ.toNormalization_normalizationDesc _ _ _
  have hm₂ : m ≫ u = Φ.fromNormalization := Φ.normalizationDesc_comp _ _ _
  have hk : Φ.fromNormalization ≫ p = m ≫ a.fromNormalization := by
    rw [← hm₂, Category.assoc, hu₁]
  have : IsIntegralHom (Φ.fromNormalization ≫ p) := hk ▸ inferInstance
  let n := a.normalizationDesc Φ.toNormalization (Φ.fromNormalization ≫ p)
    (by rw [Φ.toNormalization_fromNormalization_assoc, hΦa])
  have hn₁ : a.toNormalization ≫ n = Φ.toNormalization := a.toNormalization_normalizationDesc _ _ _
  have hn₂ : n ≫ Φ.fromNormalization ≫ p = a.fromNormalization := a.normalizationDesc_comp _ _ _
  have key : n ≫ Φ.fromNormalization = u := by
    refine sepExt a.toNormalization p _ _ a.ker_toNormalization ?_ ?_
    · rw [Category.assoc, hn₂, hu₁]
    · rw [reassoc_of% hn₁, Φ.toNormalization_fromNormalization, hΦu]
  have hnm : n ≫ m = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext (f := a) _ _ a.fromNormalization ?_ ?_ (by simp)
    · rw [reassoc_of% hn₁, hm₁, Category.comp_id]
    · rw [Category.assoc, ← hk, hn₂]
  have hmn : m ≫ n = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext (f := Φ) _ _ Φ.fromNormalization ?_ ?_ (by simp)
    · rw [reassoc_of% hm₁, hn₁, Category.comp_id]
    · rw [Category.assoc, key, hm₂]
  exact ⟨m, ⟨⟨n, hmn, hnm⟩⟩, hm₁⟩

end SeparatedExtension

theorem nSwap : NormalisationSwap := by
  intro S X Bs Cs Cs' s a b _ _ _ _ j₁ c₁ c₂ j₂ c₁' c₂' hs hc₂ hc₂' h₁ h₂ e₁ e₂ e₃ e₄
  have hab : a ≫ s = b ≫ s := by rw [← e₁, ← e₂, Category.assoc, Category.assoc, h₁]
  let Φ : S ⟶ pullback s s := pullback.lift a b hab
  have : QuasiCompact (Φ ≫ pullback.fst s s) := by rw [pullback.lift_fst]; infer_instance
  have : QuasiCompact Φ := .of_comp Φ (pullback.fst s s)
  have : QuasiSeparated (Φ ≫ pullback.fst s s) := by rw [pullback.lift_fst]; infer_instance
  have : QuasiSeparated Φ := .of_comp Φ (pullback.fst s s)
  obtain ⟨ψa, _, hψa⟩ := SeparatedExtension.side s _ _ (IsPullback.of_hasPullback s s) a Φ j₁ c₁ c₂ h₁.symm
    (pullback.lift_fst _ _ _) (by rw [pullback.lift_snd, e₂]) e₁
  obtain ⟨ψb, _, hψb⟩ := SeparatedExtension.side s _ _ (IsPullback.of_hasPullback s s).flip b Φ j₂ c₁' c₂'
    h₂.symm (pullback.lift_snd _ _ _) (by rw [pullback.lift_fst, e₄]) e₃
  refine ⟨inv ψa ≫ ψb, inferInstance, ?_⟩
  rw [← hψa, Category.assoc, IsIso.hom_inv_id_assoc, hψb]
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

namespace TransitionCongruence

theorem t_congr {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} (T : Tower C I)
    (g g' : UnitarySimilitudeGroupType B C) (K' K : Subgroup (UnitarySimilitudeGroupType B C)) (a : T.sm K') (b : T.sm K)
    (e : ∀ x ∈ K', g⁻¹ * x * g ∈ K) (e' : ∀ x ∈ K', g'⁻¹ * x * g' ∈ K) (hg : g = g') :
    T.t g K' K a b e = T.t g' K' K a b e' := by
  subst hg; rfl

end TransitionCongruence

open TransitionCongruence in
theorem conjugatorCorrespondence_holds : ConjugatorCorrespondence := by
  intro k E₀ _ _ B _ _ _ _ N _ C I T K w ψ M sK J sJ h₁ h₂ e₁ e₂
  set K' : Subgroup (UnitarySimilitudeGroupType B C) := J.map (MulAut.conj h₁⁻¹).toMonoidHom with hK'
  have sK' : T.sm K' := T.sm_conj J h₁⁻¹ sJ
  have mem : ∀ x ∈ K', ∃ a ∈ J, x = h₁⁻¹ * a * h₁ := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨a, ha, by simp⟩
  have eJ : ∀ a ∈ J, h₁⁻¹ * a * h₁ ∈ K' := by
    intro a ha
    exact Subgroup.mem_map.mpr ⟨a, ha, by simp⟩
  have e1 : ∀ x ∈ K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * x * 1 ∈ K := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem x hx
    simpa using e₁ a ha
  have eγ : ∀ x ∈ K', (h₁⁻¹ * h₂)⁻¹ * x * (h₁⁻¹ * h₂) ∈ K := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem x hx
    have : (h₁⁻¹ * h₂)⁻¹ * (h₁⁻¹ * a * h₁) * (h₁⁻¹ * h₂) = h₂⁻¹ * a * h₂ := by group
    rw [this]; exact e₂ a ha
  obtain ⟨c, j'', -, hc₂, hc₁⟩ := M.corr (h₁⁻¹ * h₂) K' sK' sK e1 eγ
  refine ⟨c.C, T.t h₁ J K' sJ sK' eJ ≫ j'', c.c₁, c.c₂, c.fin, by rw [c.h₁, c.h₂], ?_, ?_⟩
  · have e3 : ∀ a ∈ J, (h₁ * 1)⁻¹ * a * (h₁ * 1) ∈ K := by simpa using e₁
    rw [Category.assoc, hc₂, ← Category.assoc, T.t_comp h₁ 1 J K' K sJ sK' sK eJ e1 e3]
    rw [t_congr T (h₁ * 1) h₁ J K sJ sK e3 e₁ (mul_one h₁)]
  · have e3 : ∀ a ∈ J, (h₁ * (h₁⁻¹ * h₂))⁻¹ * a * (h₁ * (h₁⁻¹ * h₂)) ∈ K := by
      simpa using e₂
    rw [Category.assoc, hc₁, ← Category.assoc, T.t_comp h₁ (h₁⁻¹ * h₂) J K' K sJ sK' sK eJ eγ e3]
    rw [t_congr T (h₁ * (h₁⁻¹ * h₂)) h₂ J K sJ sK e3 e₂ (by group)]

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

theorem qcR : QcR := by
  intro k _ w X S₀ S f f₀ j₀ c h hc
  have hj : IsAffineHom j₀ :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip (by dsimp only [spectrumMap₂]; infer_instance)
  have : IsAffineHom (c ≫ j₀) := inferInstance
  exact ⟨inferInstance, inferInstance⟩

namespace DenseExtensionality

theorem ext_dense {Z Y B W : Scheme} (g : Y ⟶ B) [IsSeparated g] (u u' : Z ⟶ Y) (e : u ≫ g = u' ≫ g)
    (j : W ⟶ Z) (hj : j ≫ u = j ≫ u')
    (hd : ∀ (V : Scheme) (c : V ⟶ Z) [IsClosedImmersion c], (∃ s, s ≫ c = j) → IsIso c) : u = u' := by
  let l : Z ⟶ pullback g g := pullback.lift u u' e
  let c : pullback (pullback.diagonal g) l ⟶ Z := pullback.snd _ _
  have hci : IsClosedImmersion c := by dsimp only [c]; infer_instance
  have hs : ∃ s, s ≫ c = j := ⟨pullback.lift (j ≫ u) j (by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, l, pullback.lift_fst]
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, l, pullback.lift_snd, hj]),
    pullback.lift_snd _ _ _⟩
  have hiso := hd _ c hs
  have hc := pullback.condition (f := pullback.diagonal g) (g := l)
  have h1 : c ≫ u = pullback.fst _ _ := by
    have := congrArg (· ≫ pullback.fst g g) hc
    simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, l, pullback.lift_fst] at this
    exact this.symm
  have h2 : c ≫ u' = pullback.fst _ _ := by
    have := congrArg (· ≫ pullback.snd g g) hc
    simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, l, pullback.lift_snd] at this
    exact this.symm
  rw [← cancel_epi c, h1, h2]

end DenseExtensionality

theorem genericFibreExtensionUnique_holds : GenericFibreExtensionUnique := by
  intro k _ w Z Y S f g fS j u u' hf _ hg h hu hu' hj
  let _ := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w
  have := UnitaryShimuraModels.GenericFibreUniqueness.localRing_frac w
  have hcl := (UnitaryShimuraModels.clos_holds (LocalizedIntegers w) k).2 Z S f fS j h
  exact DenseExtensionality.ext_dense g u u' (by rw [hu, hu']) j hj hcl.1

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace TowerSquare

theorem sq {S X Y : SmallScheme₃} (c : S ⟶ Y) (j : Y ⟶ X) [Smooth j] [Mono j] [IsIntegralHom c]
    [QuasiCompact (c ≫ j)] [QuasiSeparated (c ≫ j)] :
    IsPullback (c ≫ j).toNormalization c (c ≫ j).fromNormalization j := by
  have hfs : pullback.fst (c ≫ j) j ≫ c = pullback.snd (c ≫ j) j := by
    rw [← cancel_mono j, Category.assoc, pullback.condition]
  let l : S ⟶ pullback (c ≫ j) j := pullback.lift (𝟙 S) c (by simp)
  have hl1 : l ≫ pullback.fst (c ≫ j) j = 𝟙 S := pullback.lift_fst _ _ _
  have hl2 : l ≫ pullback.snd (c ≫ j) j = c := pullback.lift_snd _ _ _
  have hl3 : pullback.fst (c ≫ j) j ≫ l = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hl1, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hl2, Category.id_comp, hfs]
  haveI : IsIso (pullback.fst (c ≫ j) j) := ⟨⟨l, hl3, hl1⟩⟩
  haveI : IsIntegralHom (pullback.snd (c ≫ j) j) := by rw [← hfs]; infer_instance
  let ψ : S ⟶ pullback (c ≫ j).fromNormalization j :=
    l ≫ (pullback.snd (c ≫ j) j).toNormalization ≫ (c ≫ j).normalizationPullback j
  haveI : IsIso l := ⟨⟨pullback.fst (c ≫ j) j, hl1, hl3⟩⟩
  haveI : IsIso ψ := by dsimp [ψ]; infer_instance
  refine IsPullback.of_iso_pullback ⟨by simp⟩ (asIso ψ) ?_ ?_
  · simp only [asIso_hom, ψ, Category.assoc]
    rw [Scheme.Hom.toNormalization_normalizationPullback_fst, ← Category.assoc, hl1, Category.id_comp]
  · simp only [asIso_hom, ψ, Category.assoc]
    rw [Scheme.Hom.normalizationPullback_snd, Scheme.Hom.toNormalization_fromNormalization, hl2]

end TowerSquare

theorem nGen : NormalisationGenericFibre := by
  intro k _ w X S₀ S f f₀ j₀ c _ _ _ _ hpb hc
  haveI := EichlerShimuraIwahori.DominantMapLocalisationInjective.isOpenImmersion_genericPoint w
  haveI : Smooth j₀ := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance
  haveI : Mono j₀ := hpb.mono_fst_of_mono
  haveI : IsFinite c := hc.1
  exact (TowerSquare.sq c j₀).paste_vert hpb

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace NormalisationFlatness
open UnitarySimilitudeShimura

section general
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

lemma from_iso : IsIso f.toNormalization.fromNormalization := by
  set j := f.toNormalization
  have H : f = j.toNormalization ≫ (j.fromNormalization ≫ f.fromNormalization) := by
    rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, Scheme.Hom.toNormalization_fromNormalization]
  let ψ := f.normalizationDesc j.toNormalization (j.fromNormalization ≫ f.fromNormalization) H
  have h1 : ψ ≫ j.fromNormalization = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_ ?_ (by simp)
    · rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc,
        Scheme.Hom.toNormalization_fromNormalization, Category.comp_id]
    · rw [Category.assoc]; exact Scheme.Hom.normalizationDesc_comp _ _ _ _
  have h2 : j.fromNormalization ≫ ψ = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext j _ _ j.fromNormalization ?_ ?_ (by simp)
    · rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization,
        Scheme.Hom.toNormalization_normalizationDesc, Category.comp_id]
    · rw [Category.assoc, h1, Category.comp_id]
  exact ⟨ψ, h2, h1⟩

lemma sec_cl {U : f.normalization.Opens} (hU : IsAffineOpen U) :
    Function.Injective (f.toNormalization.app U).hom ∧ ∀ x : Γ(X, f.toNormalization ⁻¹ᵁ U),
      (letI := (f.toNormalization.app U).hom.toAlgebra; IsIntegral Γ(f.normalization, U) x) →
        ∃ y, (f.toNormalization.app U).hom y = x := by
  set j := f.toNormalization
  have := from_iso f
  let _ := (j.app U).hom.toAlgebra
  have h1 := j.fromNormalization_app hU
  have h2 : IsIso (CommRingCat.ofHom (algebraMap Γ(f.normalization, U)
      (integralClosure Γ(f.normalization, U) Γ(X, j ⁻¹ᵁ U)))) := by
    have e : CommRingCat.ofHom (algebraMap Γ(f.normalization, U)
      (integralClosure Γ(f.normalization, U) Γ(X, j ⁻¹ᵁ U))) =
        j.fromNormalization.app U ≫ (j.normalizationObjIso hU).hom := by
      rw [h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [e]; infer_instance
  have hb := ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (algebraMap Γ(f.normalization, U)
      (integralClosure Γ(f.normalization, U) Γ(X, j ⁻¹ᵁ U))))
  refine ⟨fun a b h => hb.1 (Subtype.ext ?_), fun x hx => ?_⟩
  · exact h
  · obtain ⟨y, hy⟩ := hb.2 ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

end general

section units
lemma unit_of {R K : Type} [CommRing R] [Field K] (φ : R →+* K) (hφ : Function.Injective φ) {W : SmallScheme₃}
    (h' : W ⟶ Sp R) (h : W ⟶ Sp K) (hh : h' = h ≫ spectrumMap₂ φ) (V : W.Opens) (e : V ≤ h' ⁻¹ᵁ ⊤) (a : R)
    (ha : a ≠ 0) : IsUnit ((h'.appLE ⊤ V e).hom ((Scheme.ΓSpecIso (.of R)).inv.hom a)) := by
  subst hh
  rw [Scheme.Hom.comp_appLE]
  have h1 := congrArg (fun t => t.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1
  rw [CommRingCat.hom_comp, RingHom.comp_apply]
  change IsUnit ((h.appLE _ V _).hom ((Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom φ))).hom _))
  rw [← h1]
  exact ((isUnit_iff_ne_zero.mpr fun h0 => ha (hφ (by rw [h0, map_zero]))).map _).map _
end units

section loc
variable {Z S : SmallScheme₃} (j : S ⟶ Z)

lemma flat_of {R : Type} [CommRing R] [IsDedekindDomain R] (F : Z ⟶ Sp R)
    (hinj : ∀ U : Z.affineOpens, Function.Injective (j.app U).hom)
    (hu : ∀ U : Z.affineOpens, ∀ a : R, a ≠ 0 →
      IsUnit ((j.app U).hom ((F.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of R)).inv.hom a)))) : Flat F := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat) (fun U : Z.affineOpens => U)
    (iSup_affineOpens_eq_top Z) fun U => ?_
  let ψ := (F.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  have hψ : RingHom.Flat ψ := by
    letI := ψ.toAlgebra
    change Module.Flat R Γ(Z, U)
    rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).mp hx
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    rw [Submonoid.smul_def, Algebra.smul_def] at hax
    have h1 := congrArg (j.app U).hom hax
    rw [map_mul, map_zero] at h1
    exact (Submodule.mem_bot R).mpr (hinj U (by rw [map_zero]; exact (hu U a ha0).mul_right_eq_zero.mp h1))
  have := RingHom.Flat.respectsIso.right ψ (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv hψ
  convert this using 1
  ext t
  simp only [ψ, RingHom.comp_apply]
  congr 1
  change t = ((Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv).hom t
  simp
end loc

section norm
variable {k : CharactersWithLocalConditions.Fld} {w : AutomorphyLiftingStatement.Pl k} {Z S : SmallScheme₃} (j : S ⟶ Z)

lemma normal_of_injective_of_integrallyClosed (F : Z ⟶ Sp (LocalizedIntegers w))
    (hcl : ∀ U : Z.Opens, IsAffineOpen U → Function.Injective (j.app U).hom ∧ ∀ x : Γ(S, j ⁻¹ᵁ U),
      (letI := (j.app U).hom.toAlgebra; IsIntegral Γ(Z, U) x) → ∃ y, (j.app U).hom y = x)
    (hu : ∀ U : Z.Opens, IsAffineOpen U → ∀ a : LocalizedIntegers w, a ≠ 0 →
      IsUnit ((j.app U).hom ((F.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom a)))) :
    IwahoriModel.IwahoriLevelModel₂.IsIntegrallyClosedInGenericFibre F := by
  intro U hU a ha R _ _ _
  obtain ⟨hinj, hc⟩ := hcl U hU
  set a' := (F.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom a)
  have hua := hu U hU a ha
  let φ : R →+* Γ(S, j ⁻¹ᵁ U) := IsLocalization.Away.lift a' hua
  have hφ : ∀ y, φ (algebraMap Γ(Z, U) R y) = (j.app U).hom y := IsLocalization.Away.lift_eq a' hua
  have φinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun r hr => ?_
    obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj a' r
    have h1 := congrArg φ hz
    rw [map_mul, hr, zero_mul, hφ] at h1
    have hz0 : z = 0 := hinj (by rw [← h1, map_zero])
    rw [hz0, map_zero] at hz
    have hun : IsUnit (algebraMap Γ(Z, U) R a' ^ n) := (IsLocalization.Away.algebraMap_isUnit a').pow n
    exact hun.mul_left_eq_zero.mp hz
  rw [isIntegrallyClosedIn_iff]
  refine ⟨fun x y hxy => hinj (by rw [← hφ, ← hφ, hxy]), fun {r} hr => ?_⟩
  letI := (j.app U).hom.toAlgebra
  have hr' : IsIntegral Γ(Z, U) (φ r) :=
    IsIntegral.map_of_comp_eq (RingHom.id _) φ (by ext y; exact (hφ y).symm) hr
  obtain ⟨y, hy⟩ := hc (φ r) hr'
  exact ⟨y, φinj (by rw [hφ, hy])⟩
end norm
end NormalisationFlatness
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura NormalisationFlatness

theorem nFlat : NormalisationFlatNormal := by
  intro k _ w X S₀ S f f₀ j₀ c _ _ hsm _ hpb hfe
  have hs₀ : Smooth f₀ := MorphismProperty.of_isPullback hpb hsm
  have : Etale c := hfe.2
  have hsS : Smooth (c ≫ f₀) := inferInstance
  have : IsReduced S := DerivedPatching.FrobeniusClosedPointReduction.red_smooth (c ≫ f₀) hsS
  set g := c ≫ j₀ with hg
  set j := g.toNormalization
  set F := g.fromNormalization ≫ f
  have hu : ∀ U : g.normalization.Opens, IsAffineOpen U → ∀ a : LocalizedIntegers w, a ≠ 0 →
      IsUnit ((j.app U).hom ((F.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom a))) := by
    intro U _ a ha
    have e : F.appLE ⊤ U le_top ≫ j.app U = (j ≫ F).appLE ⊤ (j ⁻¹ᵁ U) (by simp) := by
      rw [Scheme.Hom.app_eq_appLE]; exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
    have h2 := unit_of (LocalizedIntegers.toK w) (UnitaryShimuraModels.GenericFibreUniqueness.toK_injective₃ w) (j ≫ F) (c ≫ f₀)
      (by simp only [j, F, Scheme.Hom.toNormalization_fromNormalization_assoc, g, Category.assoc, hpb.w])
      (j ⁻¹ᵁ U) (by simp) a ha
    rw [← e] at h2
    simpa using h2
  refine ⟨flat_of j F (fun U => (sec_cl g U.2).1) fun U => hu U U.2, inferInstance,
    normal_of_injective_of_integrallyClosed j F (fun U hU => sec_cl g hU) hu⟩

end UnitaryCusps.NormalisationTower
end
end
