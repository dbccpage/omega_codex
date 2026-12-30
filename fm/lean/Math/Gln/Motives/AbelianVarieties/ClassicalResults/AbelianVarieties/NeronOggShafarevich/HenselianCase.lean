import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.NeronOggShafarevich
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.TorsionCount
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentGeometricallyConnected
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MonObj MainClauses.AbelianCuspForms AbelianMotives.ClassicalResults₂.CanonicalLifts₂

namespace Hensel

theorem isProper_component_of_isAlgClosed (k : Type) [Field k] [IsAlgClosed k] {G : Scheme.{0}} {f : G ⟶ Spec (.of k)} [IsSeparated f]
    [QuasiCompact f] (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f] (hc : L.IsCommutative)
    (h : ∀ c : ℕ, ∃ n : ℕ, c < n ∧ (n : k) ≠ 0 ∧ ((n ^ (2 * g) : ℕ) : ℕ∞) ≤ {x | L.nsmul (𝟙 _) n x = L.one (𝟙 _)}.encard)
    (G₀ : Scheme.{0}) (i : G₀ ⟶ G) [IsOpenImmersion i]
    (hi : Set.range i = connectedComponent ((L.one (𝟙 (Spec (.of k)))).1 (IsLocalRing.closedPoint k))) : IsProper (i ≫ f) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth g f
  obtain ⟨G₁, i₁, L₁, _, _, _, hr, hm, hc₁, S, hS, hcos⟩ := L.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex k
  have : IsProper (i₁ ≫ f) := by
    by_contra np
    have : SmoothOfRelativeDimension g (i₁ ≫ f) := by
      have : SmoothOfRelativeDimension (0 + g) (i₁ ≫ f) := inferInstance
      rwa [zero_add] at this
    obtain ⟨m, hm'⟩ := hS.exists_encard_eq_coe
    obtain ⟨n, hmn, hn, e3⟩ := h m
    have e1 := sCount k G₁ (i₁ ≫ f) L₁ g n (hc₁ hc) hn np
    letI := L.pointGroup (𝟙 _)
    letI := L₁.pointGroup (𝟙 _)
    have e2 := NeronOggShafarevich₃.encard_torsion_le
      (MonoidHom.mk' (fun a => NeronModelInfra.schemeHomOverComp a (⟨i₁, rfl⟩ : SchemeHomOver (i₁ ≫ f) f)) (hm (𝟙 _)))
      (fun a b e => Subtype.ext ((cancel_mono i₁).1 (congrArg Subtype.val e))) (hc (𝟙 _)) S hcos n
    simp only [NeronOggShafarevich₃.nsmul_eq_pow] at e1 e3
    rw [hm'] at e2
    have e4 := ((mul_le_mul_left (e3.trans e2) (n : ℕ∞)).trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_right e1 _)
    have e5 : n ^ (2 * g) * n ≤ m * n ^ (2 * g) := by exact_mod_cast e4
    rw [mul_comm] at e5
    exact hmn.not_ge (Nat.le_of_mul_le_mul_right e5 (pow_pos (Nat.zero_lt_of_lt hmn) _))
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac i i₁ (hi.trans hr.symm), Category.assoc]
  infer_instance

theorem encard_le_baseChange {R R' : Type} [CommRing R] [CommRing R'] {A T : Scheme.{0}} {f : A ⟶ Spec (.of R)} (L : RelativeGroupLaw R f)
    (u : Spec (.of R') ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R')) (s : T ⟶ Spec (.of R)) (e : s = t ≫ u) (n : ℕ) :
    {x | L.nsmul s n x = L.one s}.encard ≤ {x | (L.baseChange u).nsmul t n x = (L.baseChange u).one t}.encard := by
  subst e
  refine Set.encard_le_encard_of_injOn (f := RelativeGroupLaw.baseChangePointOfBase u)
    (fun x hx => (NeronOggShafarevich₃.torsion_map L (L.baseChange u) (RelativeGroupLaw.baseChangePointOfBase u) (fun x y => ?_) n x).1 hx)
    fun x _ y _ E => (RelativeGroupLaw.baseChangePointEquiv u t).symm.injective E
  rw [RelativeGroupLaw.baseChange_mul, RelativeGroupLaw.baseChangePointToBase_ofBase, RelativeGroupLaw.baseChangePointToBase_ofBase]

theorem isProper_component (k : Type) [Field k] {G : Scheme.{0}} {f : G ⟶ Spec (.of k)} [IsSeparated f]
    [QuasiCompact f] (L : RelativeGroupLaw k f) (g : ℕ) [hg : SmoothOfRelativeDimension g f] (hc : L.IsCommutative)
    (h : ∀ c : ℕ, ∃ n : ℕ, c < n ∧ (n : k) ≠ 0 ∧
      ((n ^ (2 * g) : ℕ) : ℕ∞) ≤ {x | L.nsmul (spA k (AlgebraicClosure k)) n x = L.one (spA k (AlgebraicClosure k))}.encard)
    (G₀ : Scheme.{0}) (i : G₀ ⟶ G) [IsOpenImmersion i]
    (hi : Set.range i = connectedComponent ((L.one (𝟙 (Spec (.of k)))).1 (IsLocalRing.closedPoint k))) : IsProper (i ≫ f) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth g f
  obtain ⟨G₁, i₁, -, -, -, -, -, -, hr, hp, -⟩ := L.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k
  let t := spA k (AlgebraicClosure k)
  have : SmoothOfRelativeDimension g (pullback.snd f t) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (IsPullback.of_hasPullback _ _) hg
  have pr : IsProper (pullback.snd i (pullback.fst f t) ≫ pullback.snd f t) := by
    refine isProper_component_of_isAlgClosed _ (L.baseChange t) g (hc.baseChange t) (fun c => ?_) _ _ ?_
    · obtain ⟨n, h1, h2, h3⟩ := h c
      refine ⟨n, h1, ?_, h3.trans (encard_le_baseChange L t _ _ (Category.id_comp _).symm n)⟩
      rw [← map_natCast (algebraMap k (AlgebraicClosure k))]
      exact (map_ne_zero _).2 h2
    · rw [Scheme.Pullback.range_snd, hi, ← hr]
      exact hp _ t
  have : UniversallyClosed (i ≫ f) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      ((IsPullback.of_hasPullback i (pullback.fst f t)).paste_vert (IsPullback.of_hasPullback f t)).flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ pr.toUniversallyClosed
  exact {}

end Hensel

theorem hensel (h : LInject) : LHensel := by
  intro R K _ _ _ _ _ _ D A A' q g hq hg hn
  obtain ⟨X, _, pr, hb, hN, hc⟩ := NeronOggShafarevich₃.exists_model (R := D.R') D.K' A'
  have := hN.smooth
  have := hN.separated
  have := hN.quasiCompact
  have hg' : SmoothOfRelativeDimension g A'.X.hom := (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback hq.isPullback hg
  have hp : IsPullback pr A'.X.hom X.hom (specGenericFibreInclusion D.R' D.K') := hb.isPullback
  have sq : IsPullback hp.isoPullback.inv (pullback.snd X.hom (specGenericFibreInclusion D.R' D.K')) A'.X.hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hp.isoPullback_inv_snd, Category.comp_id]⟩
  have : SmoothOfRelativeDimension g (pullback.snd X.hom (specGenericFibreInclusion D.R' D.K')) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback sq hg'
  have hX := smoothOfRelativeDimension_of_smooth_of_genericFibre D.K' X.hom g
  have hK : AbelianSchemePropertyBundle D.K' (pullback.snd X.hom (specGenericFibreInclusion D.R' D.K')) :=
    @bundle_of D.K' _ (Over.mk _) ((law X).genericFibre D.K').grpObjOverMk (MorphismProperty.of_isPullback (P := @IsProper) sq A'.isProper)
      (MorphismProperty.of_isPullback (P := @Smooth) sq A'.smooth) (MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sq inferInstance)
  have hB := (law X).abelianSchemePropertyBundle_of_neronModelPropertyBundle_of_forall_isProper D.K' hN hK fun G₀ i _ hi => by
    have : SmoothOfRelativeDimension g (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue D.R')))) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (IsPullback.of_hasPullback _ _) hX
    refine Hensel.isProper_component _ ((law X).baseChange _) g (hc.baseChange _) (fun c => ?_) G₀ i hi
    obtain ⟨n, h1, h2, h3⟩ := hn c
    refine ⟨n, h1, ?_, (h R K D A A' q X pr n _ hq hb hN hc h2 h3).trans (le_trans ?_ (Hensel.encard_le_baseChange (law X) _ _ _
      (Spec.map_comp (CommRingCat.ofHom (IsLocalRing.residue D.R')) (CommRingCat.ofHom (algebraMap _ _))) n))⟩
    · simpa using ((h2.map (algebraMap R D.R')).map (IsLocalRing.residue D.R')).ne_zero
    · exact Set.encard_le_encard_of_injOn (f := homAsPoint) (fun x hx => (toPt_pow x n).symm.trans (congrArg homAsPoint hx)) toPt_injective.injOn
  exact ⟨@AbelianScheme.mk D.R' _ X _ hB.proper hB.smooth hB.geometricallyIntegral_of_commRing, pr, hb⟩

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
