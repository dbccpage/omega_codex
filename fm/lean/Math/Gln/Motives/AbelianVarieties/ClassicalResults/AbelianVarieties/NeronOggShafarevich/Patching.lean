import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.ValuativeCriterion

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Patch

def IntClosed {W Y : Scheme.{0}} (p : W ⟶ Y) : Prop :=
  ∀ (T : Scheme.{0}) (t : W ⟶ T) (m : T ⟶ Y) [IsIntegralHom m], p = t ≫ m → ∃ ψ : Y ⟶ T, p ≫ ψ = t ∧ ψ ≫ m = 𝟙 Y

theorem IntClosed.id (Y : Scheme.{0}) : IntClosed (𝟙 Y) := fun _ t _ _ H => ⟨t, Category.id_comp t, H.symm⟩

theorem IntClosed.iso_comp {V W Y : Scheme.{0}} (e : V ≅ W) {p : W ⟶ Y} (hp : IntClosed p) : IntClosed (e.hom ≫ p) := by
  intro T t m _ H
  obtain ⟨ψ, h₁, h₂⟩ := hp T (e.inv ≫ t) m (by rw [Category.assoc, ← H, e.inv_hom_id_assoc])
  exact ⟨ψ, by rw [Category.assoc, h₁, e.hom_inv_id_assoc], h₂⟩

theorem IntClosed.of_isIso {W Y : Scheme.{0}} (p : W ⟶ Y) [QuasiCompact p] [QuasiSeparated p] [IsIso p.fromNormalization] : IntClosed p := by
  intro T t m _ H
  refine ⟨inv p.fromNormalization ≫ p.normalizationDesc t m H, ?_, ?_⟩
  · have e : p ≫ inv p.fromNormalization = p.toNormalization := by
      rw [IsIso.comp_inv_eq, Scheme.Hom.toNormalization_fromNormalization]
    rw [← Category.assoc, e, Scheme.Hom.toNormalization_normalizationDesc]
  · rw [Category.assoc, Scheme.Hom.normalizationDesc_comp, IsIso.inv_hom_id]

theorem IntClosed.isIso_desc {W Y P : Scheme.{0}} {p : W ⟶ Y} (hp : IntClosed p) (j : Y ⟶ P) [IsIntegralHom j] (g : W ⟶ P) [QuasiCompact g]
    [QuasiSeparated g] (H : g = p ≫ j) : IsIso (g.normalizationDesc p j H) := by
  obtain ⟨ψ, h₁, h₂⟩ := hp _ g.toNormalization (g.normalizationDesc p j H) (g.toNormalization_normalizationDesc p j H).symm
  refine ⟨ψ, Scheme.Hom.normalization.hom_ext g _ _ g.fromNormalization ?_ ?_ (Category.id_comp _), h₂⟩
  · rw [Scheme.Hom.toNormalization_normalizationDesc_assoc, h₁, Category.comp_id]
  · have e : ψ ≫ g.fromNormalization = j := by
      rw [← g.normalizationDesc_comp p j H, ← Category.assoc, h₂, Category.id_comp]
    rw [Category.assoc, e, Scheme.Hom.normalizationDesc_comp]

theorem IntClosed.isIso {W Y : Scheme.{0}} {p : W ⟶ Y} (hp : IntClosed p) [QuasiCompact p] [QuasiSeparated p] : IsIso p.fromNormalization := by
  have := hp.isIso_desc (𝟙 Y) p (Category.comp_id p).symm
  rw [← p.normalizationDesc_comp p (𝟙 Y) (Category.comp_id p).symm]
  infer_instance

theorem IntClosed.smooth {W Y S₀ S : Scheme.{0}} {p : W ⟶ Y} {f : W ⟶ S₀} {h : Y ⟶ S} {i : S₀ ⟶ S} [QuasiCompact i] [QuasiSeparated i]
    [Smooth h] (sq : IsPullback p f h i) (hi : IntClosed i) : IntClosed p := by
  have := hi.isIso
  have : IsIso (pullback.snd i h).fromNormalization := by
    rw [← Scheme.Hom.normalizationPullback_snd]
    infer_instance
  rw [← sq.flip.isoPullback_hom_snd]
  exact (IntClosed.of_isIso _).iso_comp _

theorem IntClosed.valuation (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    IntClosed (spA R K) := by
  intro T t m _ H
  have hm : UniversallyClosed m := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hm
  obtain ⟨⟨l⟩⟩ := hm.1 { R := R, K := K, i₁ := t, i₂ := 𝟙 _, commSq := ⟨by rw [Category.comp_id, ← H]⟩ }
  exact ⟨l.l, l.fac_left, l.fac_right⟩

theorem exists_isPullback {X X' Y P P' : Scheme.{0}} (f : X ⟶ P) [QuasiCompact f] [QuasiSeparated f] (b : P' ⟶ P)
    [IsIso (f.normalizationPullback b)] (q : X' ⟶ X) {p : X' ⟶ Y} (hp : IntClosed p) (j : Y ⟶ P') [IsIntegralHom j]
    (sq : IsPullback q (p ≫ j) f b) : ∃ w : Y ⟶ f.normalization, IsPullback w j f.fromNormalization b ∧ q ≫ f.toNormalization = p ≫ w := by
  have H : pullback.snd f b = (sq.isoPullback.symm.hom ≫ p) ≫ j := by
    rw [Category.assoc, Iso.symm_hom, sq.isoPullback_inv_snd]
  have := (hp.iso_comp sq.isoPullback.symm).isIso_desc j _ H
  let φ := (pullback.snd f b).normalizationDesc _ j H
  have h₁ : φ ≫ j = (pullback.snd f b).fromNormalization := Scheme.Hom.normalizationDesc_comp ..
  have h₂ : (pullback.snd f b).toNormalization ≫ φ = sq.isoPullback.inv ≫ p := Scheme.Hom.toNormalization_normalizationDesc ..
  have h₃ : (inv φ ≫ f.normalizationPullback b) ≫ pullback.snd _ _ = j := by
    rw [Category.assoc, Scheme.Hom.normalizationPullback_snd, ← h₁, IsIso.inv_hom_id_assoc]
  refine ⟨(inv φ ≫ f.normalizationPullback b) ≫ pullback.fst _ _, ?_, ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (inv φ ≫ f.normalizationPullback b)) rfl h₃
    rw [Category.assoc, pullback.condition, ← Category.assoc, h₃]
  · rw [← cancel_epi sq.isoPullback.inv, sq.isoPullback_inv_fst_assoc, ← reassoc_of% h₂, Category.assoc, IsIso.hom_inv_id_assoc,
      Scheme.Hom.toNormalization_normalizationPullback_fst]

theorem isOpenImmersion_spA (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    IsOpenImmersion (spA R K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have inj := IsFractionRing.injective R K
  have : IsLocalization.Away ϖ K := by
    refine IsLocalization.Away.mk ϖ (IsUnit.mk0 _ ((map_ne_zero_iff _ inj).2 hϖ.ne_zero)) (fun s => ?_) fun a b h => ⟨0, by rw [inj h]⟩
    obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) s
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero y.2) hϖ
    exact ⟨n, x * u, by rw [← map_pow, ← hu, map_mul, map_mul, ← mul_assoc, h]⟩
  exact IsOpenImmersion.of_isLocalization ϖ

end Patch

open Patch in
theorem patch (h : LNormal) : LPatch := by
  intro R K _ _ _ _ _ _ D P P₀ P' X X' Y π π₀ π' a b j j' _ _ _ f' q p sa sb sq sp H
  have := isOpenImmersion_spA R K
  have : IsOpenImmersion a := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sa.flip inferInstance
  have : IsAffineHom a := MorphismProperty.of_isPullback (P := @IsAffineHom) sa.flip inferInstance
  have := h R K D P P₀ P' X π π₀ π' a b j sa sb
  have s₀ : IsPullback (spA K D.K') (spA D.R' D.K') (spA R K) (spA R D.R') :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R D.R' K D.K')).flip
  have s₁ : IsPullback q (p ≫ j') (j ≫ a) b := by
    refine IsPullback.of_bot ?_ (by rw [H, Category.assoc]) sb
    rw [Category.assoc, sp.w, Category.assoc, sa.w, ← Category.assoc]
    exact sq.paste_vert s₀
  have s₂ : IsPullback (𝟙 X) (𝟙 X ≫ j) (j ≫ a) a := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun s => by simp) (fun s => ?_) fun s m h₁ _ => by simpa using h₁⟩⟩
    rw [← cancel_mono a, ← s.condition]
    simp
  obtain ⟨u, su, hu⟩ := exists_isPullback (j ≫ a) a (𝟙 X) (IntClosed.id X) j s₂
  obtain ⟨w, sw, hw⟩ := exists_isPullback (j ≫ a) b q (IntClosed.smooth sp (IntClosed.valuation D.R' D.K')) j' s₁
  rw [Category.id_comp, Category.id_comp] at hu
  exact ⟨_, _, u, w, su.paste_vert sa, sw.paste_vert sb, by rw [← hu, hw]⟩

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
