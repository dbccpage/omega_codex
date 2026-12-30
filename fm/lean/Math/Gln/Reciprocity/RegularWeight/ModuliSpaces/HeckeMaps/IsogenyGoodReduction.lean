import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ProductPairingsIsogenyAdjoint
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace IwahoriModel.SG
open _root_.MiddleDegreeVanishing.SG.ZeroSectionKernelQuotient (baseChangePoint baseChangePoint_inj paste quot)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.GoodReductionCriterion₂
namespace GoodReductionOfIsogeny

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {g : ℕ}

theorem comp_assoc' {R : Type} [CommRing R] {A B C D : AbS R g} (a : Hom C D) (b : Hom B C) (c : Hom A B) :
    Hom.comp (Hom.comp a b) c = Hom.comp a (Hom.comp b c) := Hom.ext' (Category.assoc _ _ _).symm

theorem goodRedIsog (X : AbS O g) (XK : AbS K g) (gX : XK.A ⟶ X.A) (hX : IsBC (algebraMap O K) X XK gX) (Z : AbS K g)
    (φ : Hom XK Z) (ψ : Hom Z XK) (m : ℕ) (hm : 0 < m) (hψφ : Hom.comp ψ φ = m • Hom.id XK) :
    ∃ (Y : AbS O g) (gZ : Z.A ⟶ Y.A), IsBC (algebraMap O K) Y Z gZ := by
  obtain ⟨Y, p, hp, hker⟩ := MiddleDegreeVanishing.SG.ZeroSectionKernelQuotient.quot X XK gX hX Z φ ψ m hm hψφ
  obtain ⟨YK, gYK, hYK⟩ := bcEx_holds O K (algebraMap O K) g Y
  obtain ⟨b, hb⟩ := bcHom_holds O K (algebraMap O K) g g X XK gX Y YK gYK hX hYK
  have hπ : Hom.m (b p) ≫ gYK = gX ≫ Hom.m p := (hb p).1
  have hsq := paste hX.pb hYK.pb (Hom.over p) (Hom.over (b p)) hπ
  have hisog : IsIsog (b p) := ⟨MorphismProperty.of_isPullback hsq hp.1,
    MorphismProperty.of_isPullback hsq hp.2.1, MorphismProperty.of_isPullback hsq hp.2.2⟩
  have hk : ∀ {T : SmallScheme₄} (t : T ⟶ Sp K) (x : XK.Pt t), Hom.app (b p) t x = 0 ↔ Hom.app φ t x = 0 := by
    intro T t x
    rw [← hker t x]
    have e : baseChangePoint hYK t (Hom.app (b p) t x) = Hom.app p _ (baseChangePoint hX t x) := Subtype.ext (by
      show (x.1 ≫ Hom.m (b p)) ≫ gYK = (x.1 ≫ gX) ≫ Hom.m p
      rw [Category.assoc, hπ, Category.assoc])
    rw [← e]
    exact ⟨fun h => by rw [h, map_zero], fun h => baseChangePoint_inj hYK t (h.trans (map_zero _).symm)⟩
  obtain ⟨χ, hχ, -⟩ := factor_holds K g g g XK YK Z (b p) φ hisog fun T _ _ x h => (hk _ x).1 h
  have hφi := (isogOf_holds K g XK Z φ ψ m hm hψφ).1
  obtain ⟨χ', hχ', -⟩ := factor_holds K g g g XK Z YK φ (b p) hφi fun T _ _ x h => (hk _ x).2 h
  have h1 : Hom.comp χ' χ = Hom.id YK := by
    obtain ⟨_, -, hu⟩ := factor_holds K g g g XK YK YK (b p) (b p) hisog fun _ _ _ _ h => h
    exact (hu _ (by show Hom.comp (Hom.comp χ' χ) (b p) = b p; rw [comp_assoc', hχ, hχ'])).trans (hu _ (Hom.ext' (Category.comp_id _))).symm
  have h2 : Hom.comp χ χ' = Hom.id Z := by
    obtain ⟨_, -, hu⟩ := factor_holds K g g g XK Z Z φ φ hφi fun _ _ _ _ h => h
    exact (hu _ (by show Hom.comp (Hom.comp χ χ') φ = φ; rw [comp_assoc', hχ', hχ])).trans (hu _ (Hom.ext' (Category.comp_id _))).symm
  have : IsIso (Hom.m χ') := ⟨⟨Hom.m χ, congrArg Hom.m h2, congrArg Hom.m h1⟩⟩
  have hpb := (IsPullback.of_horiz_isIso (fst := Hom.m χ') (snd := Z.f) (f := YK.f) (g := 𝟙 _)
    ⟨(Hom.over χ').trans (Category.comp_id _).symm⟩).paste_horiz hYK.pb
  rw [Category.id_comp] at hpb
  refine ⟨Y, Hom.m χ' ≫ gYK, isBaseChange_of_isAdditiveOnPoints hpb fun {T} t' t x' y' x y hx hy => ?_⟩
  have e := isAdditiveOnPoints_of_isBaseChange hYK t' t (Hom.app χ' t' x') (Hom.app χ' t' y') x y
    (by rw [hx, Hom.app_val, Category.assoc]) (by rw [hy, Hom.app_val, Category.assoc])
  rw [← e, ← Category.assoc]
  show (Hom.app χ' t' (@HAdd.hAdd (Z.Pt t') (Z.Pt t') (Z.Pt t') _ x' y')).1 ≫ gYK = _
  rw [map_add]
  rfl

end GoodReductionOfIsogeny

theorem good_reduction_of_isogenous (hEO : ExtObj) : GoodIso := by
  intro k _ _ D i j O _ _ _ _ _ K _ _ _ u uK gu v φ ψ m hu hm hψφ hn ht hkeq
  obtain ⟨Y, gZ, hY⟩ := GoodReductionOfIsogeny.goodRedIsog u.X uK.X gu hu.1 v.X φ ψ m hm hψφ
  exact hEO k D j O K v Y gZ hn ht hY hkeq

end IwahoriModel.SG
