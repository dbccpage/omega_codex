import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianAbelianSchemeOfProperIdentityComponent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentFiniteIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianExistenceHenselian
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianTorsionPointUniqueness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.OfGenericFibre

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MonObj
open MainClauses.AbelianCuspForms
open VersalFamily (AV)

namespace NeronOggShafarevich₃

theorem encard_torsion_le {H G : Type} [Group H] [Group G] (φ : H →* G) (hφ : Function.Injective φ) (hc : ∀ a b : G, Commute a b)
    (S : Set G) (hS : ∀ x, ∃ s ∈ S, ∃ a, x = s * φ a) (n : ℕ) :
    {x : G | x ^ n = 1}.encard ≤ S.encard * {a : H | a ^ n = 1}.encard := by
  choose σ hσ a ha using hS
  have : ∀ s : G, ∃ r : G, ∀ x, x ^ n = 1 → σ x = s → r ^ n = 1 ∧ σ r = s := fun s => by
    by_cases h : ∃ r, r ^ n = 1 ∧ σ r = s
    · exact ⟨h.choose, fun _ _ _ => h.choose_spec⟩
    · exact ⟨1, fun x h1 h2 => (h ⟨x, h1, h2⟩).elim⟩
  choose r hr using this
  rw [← Set.encard_prod]
  refine Set.encard_le_encard_of_injOn (f := fun x => (σ x, (a (r (σ x)))⁻¹ * a x)) (fun x hx => ⟨hσ x, hφ ?_⟩) fun x _ y _ h => ?_
  · obtain ⟨h1, h2⟩ := hr _ x hx rfl
    have e : φ ((a (r (σ x)))⁻¹ * a x) = (r (σ x))⁻¹ * x := by
      have e1 := ha x
      have e2 := ha (r (σ x))
      rw [h2] at e2
      rw [map_mul, map_inv, ← inv_mul_eq_iff_eq_mul.2 e1, ← inv_mul_eq_iff_eq_mul.2 e2]
      group
    have hx' : x ^ n = 1 := hx
    rw [map_pow, map_one, e, (hc _ _).mul_pow, inv_pow, h1, hx', inv_one, _root_.mul_one]
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1] at h2
    rw [ha x, ha y, h1, mul_left_cancel h2]

theorem nsmul_eq_pow {R : Type} [CommRing R] {A T : Scheme.{0}} {f : A ⟶ Spec (.of R)} (L : RelativeGroupLaw R f) (t : T ⟶ Spec (.of R))
    (n : ℕ) (x : SchemeHomOver t f) : letI := L.pointGroup t; L.nsmul t n x = x ^ n := by
  letI := L.pointGroup t
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem torsion_map {R R' : Type} [CommRing R] [CommRing R'] {A T A' T' : Scheme.{0}} {f : A ⟶ Spec (.of R)} {f' : A' ⟶ Spec (.of R')}
    (L : RelativeGroupLaw R f) (L' : RelativeGroupLaw R' f') {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R')}
    (F : SchemeHomOver t f → SchemeHomOver t' f') (hF : ∀ x y, F (L.mul t x y) = L'.mul t' (F x) (F y)) (n : ℕ) (x : SchemeHomOver t f) :
    (L.nsmul t n x = L.one t → L'.nsmul t' n (F x) = L'.one t') ∧
      (Function.Injective F → L'.nsmul t' n (F x) = L'.one t' → L.nsmul t n x = L.one t) := by
  letI := L.pointGroup t
  letI := L'.pointGroup t'
  have h1 : F (L.one t) = L'.one t' := (MonoidHom.mk' F hF).map_one
  have h2 : F (L.nsmul t n x) = L'.nsmul t' n (F x) := by
    rw [nsmul_eq_pow, nsmul_eq_pow]
    exact (MonoidHom.mk' F hF).map_pow x n
  rw [← h1, ← h2]
  exact ⟨congrArg F, fun h e => h e⟩

theorem isProper_component (c : SCount) (k : Type) [Field k] [IsAlgClosed k] {G : Scheme.{0}} {f : G ⟶ Spec (.of k)} [IsSeparated f]
    [QuasiCompact f] (L : RelativeGroupLaw k f) (g ℓ : ℕ) [SmoothOfRelativeDimension g f] (hc : L.IsCommutative) (h1 : 1 < ℓ)
    (hℓ : (ℓ : k) ≠ 0) (h : ∀ j : ℕ, (((ℓ ^ j) ^ (2 * g) : ℕ) : ℕ∞) ≤ {x | L.nsmul (𝟙 _) (ℓ ^ j) x = L.one (𝟙 _)}.encard)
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
    have e1 := c k G₁ (i₁ ≫ f) L₁ g (ℓ ^ m) (hc₁ hc) (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ) np
    letI := L.pointGroup (𝟙 _)
    letI := L₁.pointGroup (𝟙 _)
    have e2 := encard_torsion_le (MonoidHom.mk' (fun a => NeronModelInfra.schemeHomOverComp a (⟨i₁, rfl⟩ : SchemeHomOver (i₁ ≫ f) f)) (hm (𝟙 _)))
      (fun a b e => Subtype.ext ((cancel_mono i₁).1 (congrArg Subtype.val e))) (hc (𝟙 _)) S hcos (ℓ ^ m)
    have e3 := h m
    simp only [nsmul_eq_pow] at e1 e3
    rw [hm'] at e2
    have e4 := ((mul_le_mul_left (e3.trans e2) ((ℓ ^ m : ℕ) : ℕ∞)).trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_right e1 _)
    have e5 : (ℓ ^ m) ^ (2 * g) * ℓ ^ m ≤ m * (ℓ ^ m) ^ (2 * g) := by exact_mod_cast e4
    rw [mul_comm] at e5
    exact (Nat.lt_pow_self h1).not_ge (Nat.le_of_mul_le_mul_right e5 (by positivity))
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac i i₁ (hi.trans hr.symm), Category.assoc]
  infer_instance

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

theorem restrict_bijective {B : Scheme.{0}} {g : B ⟶ Spec (.of R)} (hN : NeronModelPropertyBundle R K g) :
    Function.Bijective (GoodReductionJacobian.schemeHomOverComp (f := g) (specGenericFibreInclusion R K) (Category.comp_id _)) := by
  have hb := hN.neronMapping _ (𝟙 _) inferInstance
  have hc : pullback.fst (𝟙 _) (specGenericFibreInclusion R K) = pullback.snd _ _ ≫ specGenericFibreInclusion R K :=
    (Category.comp_id _).symm.trans pullback.condition
  refine ⟨fun a b e => hb.1 (Subtype.ext (pullback.hom_ext ?_ ?_)), fun y => ?_⟩
  · have e' : specGenericFibreInclusion R K ≫ a.1 = specGenericFibreInclusion R K ≫ b.1 := congrArg Subtype.val e
    rw [genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst, hc, Category.assoc, Category.assoc, e']
  · rw [genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]
  · obtain ⟨x, hx⟩ := hb.2 ⟨pullback.lift (pullback.snd _ _ ≫ y.1) (pullback.snd _ _) (by rw [Category.assoc, y.2]), pullback.lift_snd _ _ _⟩
    have e := genericFibreRestrict_coe_comp_fst g (𝟙 _) (K := K) x
    rw [hx, pullback.lift_fst, hc, Category.assoc] at e
    exact ⟨x, Subtype.ext ((cancel_epi _).1 e).symm⟩

theorem exists_model [HenselianLocalRing R] (A : AV K) : ∃ (X : Over (Spec (.of R))) (_ : GrpObj X) (pr : A.X.left ⟶ X.left),
    IsBaseChange (algebraMap R K) X A.X pr ∧ NeronModelPropertyBundle R K X.hom ∧ (law X).IsCommutative := by
  obtain ⟨B, g, L, e, hN, hc, _, hm⟩ :=
    (law A.X).exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing (R := R) K (to_bundle.1 K A).1
  letI := L.grpObjOverMk
  have he : inv e.1 ≫ pullback.snd g (specGenericFibreInclusion R K) = A.X.hom := by rw [IsIso.inv_comp_eq, e.2]
  refine ⟨Over.mk g, inferInstance, inv e.1 ≫ pullback.fst g (specGenericFibreInclusion R K), ⟨?_, fun T x y x' y' hx hy => ?_⟩, hN, ?_⟩
  · exact IsPullback.of_iso_pullback ⟨by
      change (inv e.1 ≫ pullback.fst g _) ≫ g = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, he]; rfl⟩ (asIso e.1).symm rfl he
  · let up (z : T ⟶ A.X) : SchemeHomOver T.hom (pullback.snd g (specGenericFibreInclusion R K)) :=
      ⟨z.left ≫ inv e.1, by rw [Category.assoc, he, Over.w]⟩
    have hu (z : T ⟶ A.X) : NeronModelInfra.schemeHomOverComp (up z) e = homAsPoint z := Subtype.ext (by
      change (z.left ≫ inv e.1) ≫ e.1 = z.left
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
    have h1 := hm T.hom (up x) (up y)
    rw [hu, hu, ← toPt_mul] at h1
    have h2 : ((L.genericFibre K).mul T.hom (up x) (up y)).1 ≫ e.1 = (x * y).left := congrArg Subtype.val h1
    have h3 := L.baseChangePointToBase_mul (specGenericFibreInclusion R K) T.hom (up x) (up y)
    have ex : RelativeGroupLaw.baseChangePointToBase _ (up x) = overHomToSchemeHomOver x' := Subtype.ext ((Category.assoc _ _ _).trans hx.symm)
    have ey : RelativeGroupLaw.baseChangePointToBase _ (up y) = overHomToSchemeHomOver y' := Subtype.ext ((Category.assoc _ _ _).trans hy.symm)
    rw [ex, ey] at h3
    have h4 := congrArg Subtype.val ((L.overHomToSchemeHomOver_mul _ x' y').trans h3.symm)
    rw [← h2, Category.assoc, IsIso.hom_inv_id_assoc]
    exact h4
  · rw [law_grpObjOverMk]
    exact hc

theorem encard_le_special (A : AV K) (X : Over (Spec (.of R))) [GrpObj X] (pr : A.X.left ⟶ X.left) (h : IsBaseChange (algebraMap R K) X A.X pr)
    (hN : NeronModelPropertyBundle R K X.hom) (hc : (law X).IsCommutative) (n : ℕ) (hn : IsUnit (n : R)) {k : Type} [Field k]
    (u : Spec (.of k) ⟶ Spec (.of R)) :
    {y : A.Pt | y ^ n = 1}.encard ≤ {x | ((law X).baseChange u).nsmul (𝟙 _) n x = ((law X).baseChange u).one (𝟙 _)}.encard := by
  have := hN.separated
  have := hN.locallyOfFiniteType
  obtain ⟨e, -⟩ := h.points (specAlong (algebraMap K K)) (specGenericFibreInclusion R K) (by
    change _ = Spec.map (𝟙 (CommRingCat.of K)) ≫ _
    rw [Spec.map_id, Category.id_comp]; rfl)
  obtain ⟨hi, hs⟩ := restrict_bijective K hN
  choose ext hext using hs
  have tors (y : A.Pt) (hy : y ^ n = 1) : (law X).nsmul (𝟙 _) n (ext (homAsPoint (e y))) = (law X).one (𝟙 _) := by
    refine (torsion_map (law X) (law X) _ ((law X).mul_natural _ _ _ _) n _).2 hi ?_
    rw [hext]
    refine (toPt_pow (e y) n).symm.trans ?_
    rw [← map_pow, hy, map_one]
    rfl
  have hu : u ≫ 𝟙 _ = 𝟙 _ ≫ u := by rw [Category.comp_id, Category.id_comp]
  let F (x : SchemeHomOver (𝟙 _) X.hom) := RelativeGroupLaw.baseChangePointOfBase u (GoodReductionJacobian.schemeHomOverComp u hu x)
  have hF (x y) : F ((law X).mul _ x y) = ((law X).baseChange u).mul _ (F x) (F y) := by
    simp only [F, RelativeGroupLaw.baseChange_mul, RelativeGroupLaw.baseChangePointToBase_ofBase, (law X).mul_natural]
  refine Set.encard_le_encard_of_injOn (f := fun y => F (ext (homAsPoint (e y)))) (fun y hy => (torsion_map _ _ F hF n _).1 (tors y hy))
    fun y hy z hz E => ?_
  have E1 := (RelativeGroupLaw.baseChangePointEquiv u (𝟙 _)).symm.injective E
  have E2 := (law X).eq_of_isTorsionPoint_of_comp_eq hc n hn (𝟙 _) _ _ (tors y hy) (tors z hz) u (congrArg Subtype.val E1)
  have E3 := ((hext _).symm.trans (congrArg _ E2)).trans (hext _)
  exact e.injective (toPt_injective E3)

end NeronOggShafarevich₃

theorem neronOggShafarevichCriterion_of_count (c : SCount) : NeronOggShafarevichCriterion := by
  intro R K _ _ _ _ _ _ _ _ A g ℓ h1 hℓ hg hcard
  obtain ⟨X, _, pr, h, hN, hc⟩ := NeronOggShafarevich₃.exists_model (R := R) K A
  have := hN.smooth
  have := hN.separated
  have := hN.quasiCompact
  have hp : IsPullback pr A.X.hom X.hom (specGenericFibreInclusion R K) := h.isPullback
  have sq : IsPullback hp.isoPullback.inv (pullback.snd X.hom (specGenericFibreInclusion R K)) A.X.hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hp.isoPullback_inv_snd, Category.comp_id]⟩
  have : SmoothOfRelativeDimension g (pullback.snd X.hom (specGenericFibreInclusion R K)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback sq hg
  have hX := smoothOfRelativeDimension_of_smooth_of_genericFibre K X.hom g
  have hK : AbelianSchemePropertyBundle K (pullback.snd X.hom (specGenericFibreInclusion R K)) :=
    @bundle_of K _ (Over.mk _) ((law X).genericFibre K).grpObjOverMk (MorphismProperty.of_isPullback (P := @IsProper) sq A.isProper)
      (MorphismProperty.of_isPullback (P := @Smooth) sq A.smooth) (MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sq inferInstance)
  have hB := (law X).abelianSchemePropertyBundle_of_neronModelPropertyBundle_of_forall_isProper K hN hK fun G₀ i _ hi => by
    have : SmoothOfRelativeDimension g (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (IsPullback.of_hasPullback _ _) hX
    refine NeronOggShafarevich₃.isProper_component c _ ((law X).baseChange _) g ℓ (hc.baseChange _) h1 ?_ (fun j => ?_) G₀ i hi
    · simpa using (hℓ.map (IsLocalRing.residue R)).ne_zero
    · refine le_trans ?_ (NeronOggShafarevich₃.encard_le_special K A X pr h hN hc (ℓ ^ j) (by rw [Nat.cast_pow]; exact hℓ.pow j) _)
      rw [← hcard j]
      exact Set.ncard_le_encard {y : A.Pt | y ^ ℓ ^ j = 1}
  exact ⟨@AbelianScheme.mk R _ X _ hB.proper hB.smooth hB.geometricallyIntegral_of_commRing, pr, h, hX⟩

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
