import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.SpreadingOut
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ForgetLevel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.MorphismExtGeometricPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.FactorOfGeometricPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.HomomorphismLifts
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.DedekindStatement
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.Composition
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CocycleData
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.AmbientScheme
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.TowerProductStructure
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.IsogenyPairs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.HasseMatrixIsogeny
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.GraphClosureQuasiFinite
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace GaloisActionHeckeMaps
open _root_.MiddleDegreeVanishing.SG.GaloisActionHeckeMaps (tors_of_gen)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

theorem exists_infiniteLevelPoint_of_point (S : Sh i s₀) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω)
    (hi : Function.Injective s) (hd : IsUnit (s₀ D.dis)) (y : Sp Ω ⟶ S.X) (hy : y ≫ S.f = spm s) :
    ∃ (p : InfiniteLevelPoint D (s.comp s₀)) (u : NaiveModuliObject i Ω), IsImageAtLevel i p u ∧ y ≫ S.c = S.pt s u := by
  obtain ⟨u, hu⟩ := S.pt_surj s (y ≫ S.c) (by simpa [Sh.f] using hy)
  have hA := (S.adm s u hi).1 ⟨y, hu.symm⟩
  obtain ⟨p, hp⟩ := ((Done.levelStructureCalculus_holds k D Ω (s.comp s₀) i (hd.map s)).1 u).1 hA
  exact ⟨p, u, hp, hu.symm⟩

theorem heckePointDescription_id_of_isUnit (S : Sh i s₀) (hd : IsUnit (s₀ D.dis)) : HeckePointDescription S S 1 (𝟙 S.X) := by
  refine ⟨Category.id_comp _, fun Ω _ _ _ s p p' u u' x _ hr hl hl' hx => ?_⟩
  rw [Category.id_comp, hx, S.pt_iff]
  exact ((Done.levelStructureCalculus_holds k D Ω (s.comp s₀) i (hd.map s)).2.2 p p' u u' hl hl').2 ⟨1, i.K.one_mem, hr⟩

theorem heckeMap_apply_point {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G} {a : S'.X ⟶ S.X} (h : HeckePointDescription S S' δ a) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (hi : Function.Injective s) {p p' : InfiniteLevelPoint D (s.comp s₀)} {u : NaiveModuliObject i' Ω}
    {u' : NaiveModuliObject i Ω} {x : Sp Ω ⟶ S'.X} (hr : Rel δ p p') (hl : IsImageAtLevel i' p u) (hl' : IsImageAtLevel i p' u') (hx : x ≫ S'.c = S'.pt s u) :
    (x ≫ a) ≫ S.c = S.pt s u' := by
  rw [Category.assoc]; exact h.2 Ω s p p' u u' x hi hr hl hl' hx

theorem lat_one {a : D.G} (ha : a ∈ i.K) :
    ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • a • y ∈ D.Λ ∧ M • a⁻¹ • y ∈ D.Λ :=
  ⟨1, one_pos, by simp, fun y hy => ⟨by simpa using (ha.1 y).2 hy, by simpa using ((i.K.inv_mem ha).1 y).2 hy⟩⟩

theorem galois_action_free_charZero (S' : Sh i' s₀) (hd : IsUnit (s₀ D.dis)) (hle : i'.K ≤ i.K) {a : D.G} (ha : a ∈ i.K)
    {m : S'.X ⟶ S'.X} (hm : HeckePointDescription S' S' a⁻¹ m) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω)
    (hi : Function.Injective s) (y : Sp Ω ⟶ S'.X) (hy : y ≫ S'.f = spm s) (hf : y ≫ m = y) : a ∈ i'.K := by
  obtain ⟨p, u, hl, hu⟩ := exists_infiniteLevelPoint_of_point S' s hi hd y hy
  have hd' := hd.map s
  obtain ⟨p', hr⟩ := Done.act k D Ω (s.comp s₀) p a⁻¹ hd'
  obtain ⟨u', hl'⟩ := Done.entry k D Ω (s.comp s₀) i' p'
  have h1 := heckeMap_apply_point hm s hi hr hl hl' hu
  rw [hf, hu, S'.pt_iff] at h1
  obtain ⟨b, hb, hb'⟩ := ((Done.levelStructureCalculus_holds k D Ω (s.comp s₀) i' hd').2.2 p p' u u' hl hl').1 h1
  have rc := Done.relCalc k D Ω (s.comp s₀)
  have h2 := rc.2.1 _ _ p p' p hb' (rc.2.2.1 _ p p' hr)
  have h3 := rc.2.2.2.2.2 i _ p (i.K.mul_mem (hle hb) (by simpa using ha)) h2
  have : a = b⁻¹ := by simpa using (eq_inv_of_mul_eq_one_right h3)
  rw [this]; exact i'.K.inv_mem hb

theorem trans0 (S : Sh i s₀) (S' : Sh i' s₀) (hd : IsUnit (s₀ D.dis)) {P : S'.X ⟶ S.X} (hP : HeckePointDescription S S' 1 P)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (hi : Function.Injective s)
    (y y' : Sp Ω ⟶ S'.X) (hy : y ≫ S'.f = spm s) (hy' : y' ≫ S'.f = spm s) (he : y' ≫ P = y ≫ P) :
    ∃ a ∈ i.K, ∀ m : S'.X ⟶ S'.X, HeckePointDescription S' S' a m → y ≫ m = y' := by
  obtain ⟨p, u, hl, hu⟩ := exists_infiniteLevelPoint_of_point S' s hi hd y hy
  obtain ⟨p', u', hl', hu'⟩ := exists_infiniteLevelPoint_of_point S' s hi hd y' hy'
  have hd' := hd.map s
  have rc := Done.relCalc k D Ω (s.comp s₀)
  obtain ⟨v, hv⟩ := Done.entry k D Ω (s.comp s₀) i p
  obtain ⟨v', hv'⟩ := Done.entry k D Ω (s.comp s₀) i p'
  have h1 := heckeMap_apply_point hP s hi (rc.1 p) hl hv hu
  have h2 := heckeMap_apply_point hP s hi (rc.1 p') hl' hv' hu'
  rw [he, h1, S.pt_iff] at h2
  obtain ⟨a, ha, hr⟩ := ((Done.levelStructureCalculus_holds k D Ω (s.comp s₀) i hd').2.2 p p' v v' hv hv').1 h2
  refine ⟨a, ha, fun m hm => ?_⟩
  have h3 := heckeMap_apply_point hm s hi hr hl hl' hu
  have := S'.cl
  exact (cancel_mono S'.c).1 (by rw [h3, hu'])
end GaloisActionHeckeMaps
open _root_.MiddleDegreeVanishing.SG.GaloisActionHeckeMaps (tors_of_gen)
open GaloisActionHeckeMaps

theorem galoisAction_of_heckeMaps (hHR : HeckeR) (hHC : HeckeCompR) : GalAct := by
  intro k _ _ D i i' R _ _ _ s₀ S S' P hinj hok hok' hu hu' hsS hsm hle hnorm hP
  have hd : IsUnit (s₀ D.dis) := hok.2.2
  let N := i'.K.subgroupOf i.K
  have hN : N.Normal := ⟨fun b hb a => by
    rw [Subgroup.mem_subgroupOf] at hb ⊢; exact hnorm a.1 a.2 b.1 hb⟩
  have hex : ∀ a : i.K, ∃ m, HeckePointDescription S' S' a.1⁻¹ m := fun a => by
    obtain ⟨m, h1, -, -, h2, -⟩ := hHR k D i' i' a.1⁻¹ R s₀ S' S' hinj hok' hok'
      (fun b hb => by simpa using hnorm a.1 a.2 b hb) (Or.inl inferInstance) hu' hu' hsm hsm
      (lat_one (i.K.inv_mem a.2))
    exact ⟨m, h1, h2⟩
  choose m hm using hex
  let π := QuotientGroup.mk' N
  let σ : (i.K ⧸ N) → (S'.X ⟶ S'.X) := fun d => m (Quotient.out d)
  have hid := heckePointDescription_id_of_isUnit S' hd
  have hσ : ∀ a : i.K, HeckePointDescription S' S' a.1⁻¹ (σ (π a)) := fun a => by
    have hmem : (Quotient.out (π a))⁻¹ * a ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' (π a))
    have hmem' := hnorm _ (Quotient.out (π a)).2 _ (Subgroup.mem_subgroupOf.1 hmem)
    have e := hHC k D R s₀ i' i' i' S' S' S' (Quotient.out (π a)).1⁻¹ 1 a.1⁻¹ _ _ _ hinj hok' hok' hok'
      (hm (Quotient.out (π a))) hid (hm a) (by simpa [mul_assoc] using hmem')
    rw [Category.comp_id] at e
    show HeckePointDescription S' S' a.1⁻¹ (m _)
    rw [e]; exact hm a
  have hmul : ∀ a b : i.K, σ (π a * π b) = σ (π b) ≫ σ (π a) := fun a b => by
    rw [← map_mul]
    exact (hHC k D R s₀ i' i' i' S' S' S' b.1⁻¹ a.1⁻¹ (a * b).1⁻¹ _ _ _ hinj hok' hok' hok' (hσ b) (hσ a)
      (hσ (a * b)) (by simp [mul_assoc, i'.K.one_mem])).symm
  have hone : σ 1 = 𝟙 _ := by
    have e := hHC k D R s₀ i' i' i' S' S' S' (1 : i.K).1⁻¹ 1 1 _ _ _ hinj hok' hok' hok' (hσ 1) hid hid
      (by simp [i'.K.one_mem])
    rwa [Category.comp_id, map_one] at e
  have hsur : Function.Surjective π := QuotientGroup.mk'_surjective N
  have ovr : ∀ d, σ d ≫ P = P := fun d => by
    obtain ⟨a, rfl⟩ := hsur d
    exact hHC k D R s₀ i' i' i S' S' S a.1⁻¹ 1 1 _ _ _ hinj hok' hok' hok (hσ a) hP hP
      (by simp)
  obtain ⟨P₀, h1, hfin, het, h2, -⟩ := hHR k D i i' 1 R s₀ S S' hinj hok hok'
    (fun b hb => by simpa using hle hb) (Or.inl inferInstance) hu hu' hsS hsm (lat_one i.K.one_mem)
  obtain rfl : P = P₀ := by
    simpa using hHC k D R s₀ i' i' i S' S' S 1 1 1 _ _ P₀ hinj hok' hok' hok hid hP ⟨h1, h2⟩
      (by simp [i.K.one_mem])
  have := S'.flat
  have hfix : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : R →+* Ω) (y : Sp Ω ⟶ S'.X), Function.Injective s →
      y ≫ S'.f = spm s → ∀ d₁ d₂, y ≫ σ d₁ = y ≫ σ d₂ → d₁ = d₂ := fun Ω _ _ s y hi hy d₁ d₂ he => by
    have : CharZero Ω := charZero_of_injective_ringHom hi
    obtain ⟨b, rfl⟩ := hsur d₁
    obtain ⟨c, rfl⟩ := hsur d₂
    have e1 : σ (π b⁻¹ * π b) = 𝟙 _ := by rw [← map_mul, inv_mul_cancel, map_one, hone]
    have e2 : y ≫ σ (π (b⁻¹ * c)) = y := by
      rw [map_mul, hmul, ← Category.assoc, ← he, Category.assoc, ← hmul, e1, Category.comp_id]
    have e3 := galois_action_free_charZero S' hd hle (b⁻¹ * c).2 (hσ _) s hi y hy e2
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 e3)
  refine ⟨i.K ⧸ N, inferInstance, π, σ, hsur, fun a => ?_, ⟨ovr, hone, fun d d' => ?_, fun y y' hy => ?_⟩, hσ⟩
  · exact (QuotientGroup.eq_one_iff a).trans Subgroup.mem_subgroupOf
  · obtain ⟨a, rfl⟩ := hsur d
    obtain ⟨b, rfl⟩ := hsur d'
    exact hmul a b
  · refine tors_of_gen P σ ovr S'.f (fun Ω _ _ s y y' hi hy he => ?_) y y' hy
    have : CharZero Ω := charZero_of_injective_ringHom hi
    have hy' : y' ≫ S'.f = spm s := by rw [← h1, ← Category.assoc, he, Category.assoc, h1, hy]
    obtain ⟨a, ha, hr⟩ := trans0 S S' hd ⟨h1, h2⟩ s hi y y' hy hy' he
    have h3 : HeckePointDescription S' S' a (σ (π (⟨a, ha⟩ : i.K)⁻¹)) := by
      have := hσ (⟨a, ha⟩ : i.K)⁻¹
      simpa using this
    exact ⟨_, hr _ h3, fun d hd' => hfix Ω s y hi hy _ _ (hd'.trans (hr _ h3).symm)⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.ModuliPoints.HeckeImageGenericPoint
open _root_.IwahoriModel.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem hit (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (rc : RelCalc) {i i' : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} (hs₀ : Function.Injective s₀) {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G} {a : S'.X ⟶ S.X}
    (ha : HeckePointDescription S S' δ a) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω)
    (hs : Function.Injective s) (y : Sp Ω ⟶ S.X) (hy : y ≫ S.f = spm s) : ∃ x : Sp Ω ⟶ S'.X, x ≫ a = y := by
  have hd : IsUnit ((s.comp s₀) D.dis) := isUnit_iff_ne_zero.mpr fun h =>
    HeckeLevelMaps.discriminant_ne_zero₂ D (hs.comp hs₀ (by simpa using h))
  obtain ⟨u, hu⟩ := S.pt_surj s (y ≫ S.c) (by rw [Category.assoc]; exact hy)
  obtain ⟨p, hp⟩ := ((lc k D Ω _ i hd).1 u).1 ((S.adm s u hs).1 ⟨y, hu.symm⟩)
  obtain ⟨q, hq⟩ := ac k D Ω _ p δ⁻¹ hd
  have hr : Rel δ q p := by simpa using (rc k D Ω (s.comp s₀)).2.2.1 _ _ _ hq
  obtain ⟨v, hv⟩ := en k D Ω _ i' q
  obtain ⟨x, hx⟩ := (S'.adm s v hs).2 (((lc k D Ω _ i' hd).1 v).2 ⟨q, hv⟩)
  have : Mono S.c := by have := S.cl; infer_instance
  refine ⟨x, ?_⟩
  rw [← cancel_mono S.c, Category.assoc, ha.2 Ω s q p v u x hs hr hv hp hx, hu]

theorem mem_range_heckeMap_of_generic (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (rc : RelCalc) {i i' : Lev D} {R : Type} [CommRing R]
    [CharZero R] {s₀ : 𝓞 k →+* R} (hs₀ : Function.Injective s₀) {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G}
    {a : S'.X ⟶ S.X} (ha : HeckePointDescription S S' δ a) (x : S.X) (hx : (S.f x).asIdeal = ⊥) : x ∈ Set.range a := by
  let Ω := AlgebraicClosure (S.X.residueField x)
  let y : Sp Ω ⟶ S.X := Spec.map (CommRingCat.ofHom (algebraMap (S.X.residueField x) Ω)) ≫
    S.X.fromSpecResidueField x
  let s : R →+* Ω := (Spec.preimage (y ≫ S.f)).hom
  have hy : y ≫ S.f = spm s := (Spec.map_preimage _).symm
  let o : Sp Ω := ⟨⊥, Ideal.isPrime_bot⟩
  have hyo : y o = x := by
    simp only [y, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply x _
  have hs : Function.Injective s := by
    have h1 : (spm s o).asIdeal = ⊥ := by rw [← hy, Scheme.Hom.comp_apply, hyo]; exact hx
    refine (injective_iff_map_eq_zero s).2 fun r hr => ?_
    have h2 : r ∈ (spm s o).asIdeal := by show s r ∈ (⊥ : Ideal Ω); simpa using hr
    simpa [h1] using h2
  have : CharZero Ω := charZero_of_injective_ringHom hs
  obtain ⟨z, hz⟩ := hit lc en ac rc hs₀ ha Ω s hs y hy
  exact ⟨z o, by rw [← Scheme.Hom.comp_apply, hz, hyo]⟩

end IwahoriModel.ModuliPoints.HeckeImageGenericPoint
namespace IwahoriModel.SG

theorem heckeMapSurjective_of (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (rc : RelCalc) : HeckeMapSurjective := by
  intro k _ _ D i i' δ R _ _ _ s₀ S S' a hs₀ _ _ _ _ _ _ _ ha
  refine ⟨fun x => ?_⟩
  have : Flat S.f := S.flat
  let g : Sp R := ⟨⊥, Ideal.isPrime_bot⟩
  have hg : g ⤳ S.f x := (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  obtain ⟨x', hx', he⟩ := Flat.generalizingMap S.f hg
  have h := IwahoriModel.ModuliPoints.HeckeImageGenericPoint.mem_range_heckeMap_of_generic lc en ac rc hs₀ ha x' (by rw [he])
  exact hx'.mem_closed a.isClosedMap.isClosed_range h

theorem heckeMapSurjective_holds : HeckeMapSurjective := heckeMapSurjective_of Done.levelStructureCalculus_holds Done.entry Done.act Done.relCalc

end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG.HeckeLevelMaps.HeckeMapGenericPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {R : Type} [CommRing R]

theorem gen_of_flat [IsDedekindDomain R] {X : SmallScheme₄} (f : X ⟶ Sp R) [Flat f] (x : X) :
    ∃ y : X, y ⤳ x ∧ (f.base y).asIdeal = ⊥ :=
  ((clos_holds R (FractionRing R)).2 X (pullback f (spm (algebraMap R (FractionRing R)))) f (pullback.snd _ _)
    (pullback.fst _ _) (IsPullback.of_hasPullback _ _)).2.1 x

variable (R) in
abbrev GeometricGenericField [IsDomain R] : Type := AlgebraicClosure (FractionRing R)
variable (R) in
def gp [IsDomain R] : R →+* GeometricGenericField R := (algebraMap (FractionRing R) (GeometricGenericField R)).comp (algebraMap R (FractionRing R))

theorem gp_injective [IsDomain R] : Function.Injective (gp R) :=
  (algebraMap (FractionRing R) (GeometricGenericField R)).injective.comp (IsFractionRing.injective R _)

instance [IsDomain R] [CharZero R] : CharZero (GeometricGenericField R) := charZero_of_injective_ringHom (gp_injective (R := R))

theorem locallyOfFinitePresentation_of_dedekind [IsDedekindDomain R] {X : SmallScheme₄} (f : X ⟶ Sp R) [LocallyOfFiniteType f] :
    LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance

theorem ext_gen [IsDedekindDomain R] {X Y : SmallScheme₄} (f : X ⟶ Sp R) [Flat f] [LocallyOfFiniteType f] [IsReduced X]
    (g : Y ⟶ Sp R) [IsSeparated g] {a b : X ⟶ Y} (ha : a ≫ g = f) (hb : b ≫ g = f)
    (h : ∀ x : Sp (GeometricGenericField R) ⟶ X, x ≫ f = spm (gp R) → x ≫ a = x ≫ b) : a = b :=
  have := locallyOfFinitePresentation_of_dedekind f
  ext_of_forall_geometricPoint_comp_eq_of_flat (gp R) gp_injective f g ha hb h

theorem lift_gen [IsDedekindDomain R] {X Y Z : SmallScheme₄} (f : X ⟶ Sp R) [Flat f] [LocallyOfFiniteType f] [IsReduced X]
    (c : Z ⟶ Y) [IsClosedImmersion c] (φ : X ⟶ Y)
    (h : ∀ x : Sp (GeometricGenericField R) ⟶ X, x ≫ f = spm (gp R) → ∃ z : Sp (GeometricGenericField R) ⟶ Z, z ≫ c = x ≫ φ) :
    ∃ ψ : X ⟶ Z, ψ ≫ c = φ :=
  have := locallyOfFinitePresentation_of_dedekind f
  (IsClosedImmersion.existsUnique_comp_eq_of_forall_geometricPoint_exists_comp_eq_of_flat
    (gp R) gp_injective f c φ h).exists

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* R} {i : Lev D} {M : ℕ} {hM : 0 < M}

theorem isUnit_dis_of_ok {l : Lev D} (ok : l.Ok s₀) {Ω : Type} [Field Ω] (s : R →+* Ω) : IsUnit ((s.comp s₀) D.dis) :=
  ok.2.2.map s

theorem locallyOfFiniteType_and_isSeparated {l : Lev D} (S : Sh l s₀) : LocallyOfFiniteType S.f ∧ IsSeparated S.f := by
  obtain ⟨h1, h2⟩ := locallyOfFiniteType_and_isSeparated_of_qProj S.qp
  have := S.cl
  exact ⟨inferInstance, inferInstance⟩

theorem mono_c' {l : Lev D} (S : Sh l s₀) : Mono S.c := by
  have := S.cl; infer_instance

theorem pts' {l : Lev D} (S : Sh l s₀) (ok : l.Ok s₀) (lc : LevelStructureCalculus) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (hs : Function.Injective s) (x : Sp Ω ⟶ S.X) (hx : x ≫ S.f = spm s) :
    ∃ (u : NaiveModuliObject l Ω) (p : InfiniteLevelPoint D (s.comp s₀)), S.pt s u = x ≫ S.c ∧ IsImageAtLevel l p u := by
  obtain ⟨u, hu⟩ := S.pt_surj s (x ≫ S.c) (by rw [Category.assoc]; exact hx)
  have had : u.Adm (s.comp s₀) := (S.adm s u hs).1 ⟨x, hu.symm⟩
  obtain ⟨p, hp⟩ := ((lc k D Ω (s.comp s₀) l (isUnit_dis_of_ok ok s)).1 u).1 had
  exact ⟨u, p, hu, hp⟩

theorem lift' {l : Lev D} (S : Sh l s₀) (ok : l.Ok s₀) (lc : LevelStructureCalculus) (en : Entry) {Ω : Type}
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (hs : Function.Injective s) (p : InfiniteLevelPoint D (s.comp s₀)) :
    ∃ (u : NaiveModuliObject l Ω) (x : Sp Ω ⟶ S.X), IsImageAtLevel l p u ∧ x ≫ S.c = S.pt s u := by
  obtain ⟨u, hu⟩ := en k D Ω (s.comp s₀) l p
  have had := ((lc k D Ω (s.comp s₀) l (isUnit_dis_of_ok ok s)).1 u).2 ⟨p, hu⟩
  obtain ⟨x, hx⟩ := (S.adm s u hs).2 had
  exact ⟨u, x, hu, hx⟩

theorem spc {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) :
    spm (b.comp a) = spm b ≫ spm a := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem specMap_injective₁₄ {A B : Type} [CommRing A] [CommRing B] {a b : A →+* B} (h : spm a = spm b) : a = b :=
  Hf.specMap_injective₇ h

theorem comp_structureMap_eq_of_pt_eq {l : Lev D} (S : Sh l s₀) {T : Type} [CommRing T] {s : R →+* T} {u : NaiveModuliObject l T} {x : Sp T ⟶ S.X}
    (h : S.pt s u = x ≫ S.c) : x ≫ S.f = spm s := by
  show x ≫ S.c ≫ S.π = _
  rw [← Category.assoc, ← h, S.pt_over]

theorem tors_pt (ob : ObjectBaseChange₂) (lc : LevelStructureCalculus) {S' : Sh (i.full M hM) s₀} (ok : i.Ok s₀) {T Ω : Type} [CommRing T]
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : R →+* T} {u : NaiveModuliObject (i.full M hM) T} {x : Sp T ⟶ S'.X}
    (hu : S'.pt s u = x ≫ S'.c) (ψ : T →+* Ω) (hψ : Function.Injective (ψ.comp s)) :
    ∃ (u₁ u₂ : NaiveModuliObject (i.full M hM) Ω) (g₁ : u₁.X.A ⟶ u.X.A) (p : InfiniteLevelPoint D ((ψ.comp s).comp s₀)), u.IsNaiveObjectBaseChange ψ u₁ g₁ ∧
      IsImageAtLevel (i.full M hM) p u₂ ∧ u₁.Iso u₂ ∧ u₂.Iso u₁ ∧ S'.pt (ψ.comp s) u₂ = spm ψ ≫ x ≫ S'.c := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D T Ω ψ).1 _ u
  have e1 := S'.pt_bc s ψ u u₁ g₁ b₁
  have hx : (spm ψ ≫ x) ≫ S'.f = spm (ψ.comp s) := by
    rw [Category.assoc, comp_structureMap_eq_of_pt_eq S' hu, spc]
  obtain ⟨u₂, p, hu₂, hp⟩ := pts' S' ok lc (ψ.comp s) hψ (spm ψ ≫ x) hx
  have e2 : S'.pt (ψ.comp s) u₂ = spm ψ ≫ x ≫ S'.c := by rw [hu₂, Category.assoc]
  have e3 : S'.pt (ψ.comp s) u₁ = spm ψ ≫ x ≫ S'.c := by rw [e1, hu]
  exact ⟨u₁, u₂, g₁, p, b₁, hp, (S'.pt_iff _ _ _).1 (e3.trans e2.symm), (S'.pt_iff _ _ _).1 (e2.trans e3.symm), e2⟩

theorem chart [IsDedekindDomain R] [CharZero R] (ob : ObjectBaseChange₂) (lc : LevelStructureCalculus) {S : Sh i s₀} {S' : Sh (i.full M hM) s₀}
    (ok : i.Ok s₀) {T : Type} [CommRing T] (w : Sp T ⟶ S'.X) (hw : IsOpenImmersion w) :
    ∃ aw : Sp T ⟶ S.X, aw ≫ S.f = w ≫ S'.f ∧ ∀ (E : Type) [CommRing E] (e : T →+* E) (sE : R →+* E)
      (u₁ : NaiveModuliObject (i.full M hM) E) (h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0),
      S'.pt sE u₁ = spm e ≫ w ≫ S'.c → spm e ≫ aw ≫ S.c = S.pt sE (forget u₁ h₁) := by
  obtain ⟨l1, -⟩ := locallyOfFiniteType_and_isSeparated S'
  have := S'.red
  have : Flat S'.f := S'.flat
  have : IsClosedImmersion S.c := S.cl
  obtain ⟨s, hs⟩ := Hf.exists_ringHom_spm_eq (w ≫ S'.f)
  obtain ⟨u, hu⟩ := S'.pt_surj s (w ≫ S'.c) (by rw [Category.assoc]; exact hs.symm)
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have : Flat (spm s) := by rw [hs]; infer_instance
  have : LocallyOfFiniteType (spm s) := by rw [hs]; infer_instance
  have hgen : ∀ x : Sp (GeometricGenericField R) ⟶ Sp T, x ≫ spm s = spm (gp R) →
      ∃ ψ : T →+* GeometricGenericField R, spm ψ = x ∧ ψ.comp s = gp R := fun x hx => by
    obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq x
    exact ⟨ψ, rfl, specMap_injective₁₄ (by rw [spc, hx])⟩
  have ht : ∀ r, i.m • u.Q (Fin.castAdd (2 * D.g) r) = 0 := fun r => by
    have := u.X.bundle.proper
    let q := Fin.castAdd (2 * D.g) r
    apply Subtype.ext
    refine ext_gen (spm s) (u.X.f ≫ spm s) ?_ ?_ fun x hx => ?_
    · rw [← Category.assoc, (i.m • u.Q q).2, Category.id_comp]
    · rw [← Category.assoc, (0 : u.X.Pt (𝟙 _)).2, Category.id_comp]
    · obtain ⟨ψ, rfl, hψ⟩ := hgen x hx
      obtain ⟨u₁, u₂, g₁, p, b₁, hp, i1, -, -⟩ := tors_pt ob lc ok hu ψ (by rw [hψ]; exact gp_injective)
      have hm : i.m • u₁.Q q = 0 := tors_iso i1 _ (torsion_smul_levelPoint_eq_zero_of_levelImage hp r)
      have hh : spm ψ ≫ 𝟙 (Sp T) = spm ψ := Category.comp_id _
      have e2 : Obj.pu b₁.1 (𝟙 _) (spm ψ) (Category.id_comp _) (u₁.Q q) = Pt.res u.X (spm ψ) hh (u.Q q) :=
        Subtype.ext (by rw [Obj.pushforwardPoint_val, Pt.res_val]; exact b₁.2.2.2.2 q)
      have e3 : Pt.res u.X (spm ψ) hh (i.m • u.Q q) = Pt.res u.X (spm ψ) hh 0 := by
        rw [map_nsmul, ← e2, ← map_nsmul, hm, map_zero, map_zero]
      have := congrArg Subtype.val e3
      simpa only [Pt.res_val] using this
  let v := forget u ht
  obtain ⟨aw, haw⟩ := lift_gen (spm s) S.c (S.pt s v) fun x hx => by
    obtain ⟨ψ, rfl, hψ⟩ := hgen x hx
    have hi : Function.Injective (ψ.comp s) := by rw [hψ]; exact gp_injective
    obtain ⟨u₁, u₂, g₁, p, b₁, hp, i1, i2, -⟩ := tors_pt ob lc ok hu ψ hi
    have h₂ := torsion_smul_levelPoint_eq_zero_of_levelImage hp
    have h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0 := fun r => tors_iso i1 _ (h₂ r)
    have ad := ((lc k D _ ((ψ.comp s).comp s₀) i (isUnit_dis_of_ok ok _)).1 (forget u₂ h₂)).2 ⟨p, levelImage_forget h₂ hp⟩
    obtain ⟨z, hz⟩ := (S.adm (ψ.comp s) _ hi).2 ad
    refine ⟨z, hz.trans ?_⟩
    rw [← S.pt_bc s ψ v (forget u₁ h₁) g₁ (baseChange_forget₂ ht h₁ b₁)]
    exact (S.pt_iff _ _ _).2 (iso_forget h₂ h₁ i2)
  refine ⟨aw, ?_, fun E _ e sE u₁ h₁ he => ?_⟩
  · show aw ≫ S.c ≫ S.π = _
    rw [← Category.assoc, haw, S.pt_over, hs]
  · have hsE : sE = e.comp s := specMap_injective₁₄ (by
      rw [spc, hs, ← comp_structureMap_eq_of_pt_eq S' (x := spm e ≫ w) (he.trans (by rw [Category.assoc])), Category.assoc])
    subst hsE
    obtain ⟨u₂, g, b⟩ := (ob k D T E e).1 _ u
    have e1 := S'.pt_bc s e u u₂ g b
    have i1 : u₂.Iso u₁ := (S'.pt_iff _ _ _).1 (e1.trans (by rw [hu, he]))
    have h₂ : ∀ r, i.m • u₂.Q (Fin.castAdd _ r) = 0 := fun r => tors_iso i1 _ (h₁ r)
    have e3 := S.pt_bc s e v (forget u₂ h₂) g (baseChange_forget₂ ht h₂ b)
    rw [haw, ← e3]
    exact (S.pt_iff _ _ _).2 (iso_forget h₂ h₁ i1)

end IwahoriModel.SG.HeckeLevelMaps.HeckeMapGenericPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG.HeckeLevelMaps.HeckeMapGenericPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {R : Type} [CommRing R] {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* R} {i : Lev D}
  {M : ℕ} {hM : 0 < M} {T C E : Type} [CommRing T] [CommRing C] [CommRing E]

theorem forget_ex [IsDedekindDomain R] [CharZero R] (ob : ObjectBaseChange₂) (lc : LevelStructureCalculus) (S : Sh i s₀)
    (S' : Sh (i.full M hM) s₀) (ok : i.Ok s₀) :
    ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ ∀ (Ω : Type) [Field Ω] (x : Sp Ω ⟶ S'.X) (s : R →+* Ω)
      (u : NaiveModuliObject (i.full M hM) Ω) (h : ∀ r, i.m • u.Q (Fin.castAdd _ r) = 0),
      S'.pt s u = x ≫ S'.c → x ≫ a ≫ S.c = S.pt s (forget u h) := by
  have hc : ∀ j, ∃ aw : S'.X.affineCover.X j ⟶ S.X, aw ≫ S.f = S'.X.affineCover.f j ≫ S'.f ∧
      ∀ (Ω : Type) [Field Ω] (z : Sp Ω ⟶ S'.X.affineCover.X j) (s : R →+* Ω) (u : NaiveModuliObject (i.full M hM) Ω)
        (h : ∀ r, i.m • u.Q (Fin.castAdd _ r) = 0), S'.pt s u = (z ≫ S'.X.affineCover.f j) ≫ S'.c →
        z ≫ aw ≫ S.c = S.pt s (forget u h) := fun j => by
    obtain ⟨aw, h1, h2⟩ := chart (S := S) ob lc ok (S'.X.affineCover.f j) (S'.X.affineCover.map_prop j)
    refine ⟨aw, h1, fun Ω _ z s u h hu => ?_⟩
    obtain ⟨e, rfl⟩ := Hf.exists_ringHom_spm_eq z
    exact h2 Ω e s u h (hu.trans (Category.assoc _ _ _))
  choose aw h1 P using hc
  obtain ⟨l1, -⟩ := locallyOfFiniteType_and_isSeparated S'
  obtain ⟨-, l2⟩ := locallyOfFiniteType_and_isSeparated S
  have := S'.red
  have : Flat S'.f := S'.flat
  have := mono_c' S
  have compat : ∀ x y, pullback.fst (S'.X.affineCover.f x) (S'.X.affineCover.f y) ≫ aw x =
      pullback.snd _ _ ≫ aw y := by
    intro x y
    have : IsReduced (pullback (S'.X.affineCover.f x) (S'.X.affineCover.f y)) :=
      isReduced_of_isOpenImmersion (pullback.fst _ _ ≫ S'.X.affineCover.f x)
    refine ext_gen (pullback.fst _ _ ≫ S'.X.affineCover.f x ≫ S'.f) S.f ?_ ?_ fun z hz => ?_
    · rw [Category.assoc, h1]
    · rw [Category.assoc, h1, ← Category.assoc, ← pullback.condition, Category.assoc]
    · obtain ⟨u, p, hu, hp⟩ := pts' S' ok lc (gp R) gp_injective (z ≫ pullback.fst _ _ ≫ S'.X.affineCover.f x)
        (by simpa only [Category.assoc] using hz)
      have h₀ := torsion_smul_levelPoint_eq_zero_of_levelImage hp
      rw [← cancel_mono S.c, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      rw [← Category.assoc z, ← Category.assoc z (pullback.snd _ _)]
      rw [P x _ _ (gp R) u h₀ (by rw [hu]; simp only [Category.assoc]),
        P y _ _ (gp R) u h₀ (by rw [hu]; simp only [Category.assoc, pullback.condition])]
  refine ⟨S'.X.affineCover.glueMorphisms aw compat, ?_, fun Ω _ x s u h hu => ?_⟩
  · refine S'.X.affineCover.hom_ext _ _ fun j => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc, h1]
  · obtain ⟨j, y, hy⟩ := S'.X.affineCover.exists_eq (x.base (IsLocalRing.closedPoint Ω))
    have hr : Set.range x.base ⊆ Set.range (S'.X.affineCover.f j).base := by
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum Ω) t (IsLocalRing.closedPoint Ω)]
      exact ⟨y, hy⟩
    let x' := IsOpenImmersion.lift (S'.X.affineCover.f j) x hr
    have hx' : x' ≫ S'.X.affineCover.f j = x := IsOpenImmersion.lift_fac _ _ _
    have := P j Ω x' s u h (by rw [hx']; exact hu)
    rw [← this, ← hx', Category.assoc, Scheme.Cover.ι_glueMorphisms_assoc]

theorem pt_forget_eq_comp₂ (S : Sh i s₀) {s : R →+* T} {φ : T →+* C} {v : NaiveModuliObject i T} {vC : NaiveModuliObject i C}
    {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange φ vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) {ψ : C →+* E} {u₁ : NaiveModuliObject (i.full M hM) E}
    {g₁ : u₁.X.A ⟶ (add M hM vC q hq).X.A} (b₁ : (add M hM vC q hq).IsNaiveObjectBaseChange ψ u₁ g₁) (h) :
    S.pt (ψ.comp (φ.comp s)) (forget u₁ h) = spm ψ ≫ spm φ ≫ S.pt s v := by
  have b' := baseChange_forget₂ (torsion_nsmul_add_point_castAdd_eq_zero hq) h b₁
  exact (S.pt_bc (φ.comp s) ψ (forget (add M hM vC q hq) (torsion_nsmul_add_point_castAdd_eq_zero hq)) _ g₁ b').trans
    (congrArg (spm ψ ≫ ·) (((S.pt_iff _ _ _).2 (forget_add_iso hq _)).trans (S.pt_bc s φ v vC gC bC)))

theorem pt_of_nb' (ob : ObjectBaseChange₂) (S : Sh (i.full M hM) s₀) {s : R →+* C} {ζ : C →+* E}
    {uC : NaiveModuliObject (i.full M hM) C} {u : NaiveModuliObject (i.full M hM) E} {b : u.X.A ⟶ uC.X.A} (h : NaiveObjectBaseChange ζ uC u b) :
    S.pt (ζ.comp s) u = spm ζ ≫ S.pt s uC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C E ζ).1 _ uC
  obtain ⟨θ, -, hθ⟩ := levelBaseChange_cancel (ψ := RingHom.id _) h (levelBaseChange_of_baseChange b₁) (RingHom.id_comp _)
  rw [← S.pt_bc s ζ uC u₁ g₁ b₁]
  exact ((S.pt_iff _ u₁ u).2 (NaiveObjectBaseChange.iso_iff.2 ⟨θ, hθ⟩)).symm

theorem inj_pt' (ob : ObjectBaseChange₂) (S : Sh (i.full M hM) s₀) {φ : T →+* C} {v : NaiveModuliObject i T} {vC : NaiveModuliObject i C}
    {gC : vC.X.A ⟶ v.X.A} (hC : NaiveObjectBaseChange φ v vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) (s : R →+* C) (hn : IsUnit (i.n : E)) (ζ₁ ζ₂ : C →+* E)
    (e₁ : ζ₁.comp φ = ζ₂.comp φ) (es : ζ₂.comp s = ζ₁.comp s)
    (hp : spm ζ₁ ≫ S.pt s (add M hM vC q hq) = spm ζ₂ ≫ S.pt s (add M hM vC q hq)) (j) :
    spm ζ₁ ≫ (q j).1 ≫ gC = spm ζ₂ ≫ (q j).1 ≫ gC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C E ζ₁).1 _ (add M hM vC q hq)
  obtain ⟨u₂, g₂, b₂⟩ := (ob k D C E ζ₂).1 _ (add M hM vC q hq)
  have n₁ := levelBaseChange_of_baseChange b₁
  have n₂ := levelBaseChange_of_baseChange b₂
  have p₁ := S.pt_bc s ζ₁ _ u₁ g₁ b₁
  have p₂ := S.pt_bc s ζ₂ _ u₂ g₂ b₂
  rw [es] at p₂
  have iso : u₁.Iso u₂ := (S.pt_iff _ u₁ u₂).1 (p₁.trans (hp.trans p₂.symm))
  obtain ⟨θ, nθ⟩ := NaiveObjectBaseChange.iso_iff.1 iso
  have A₁ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₁.u (g₁ ≫ gC) := hC.b.comp n₁.b rfl
  have A₂ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₂.u (g₂ ≫ gC) := hC.b.comp n₂.b e₁.symm
  have A₃ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₁.u (θ ≫ g₂ ≫ gC) := A₂.comp nθ.b (RingHom.id_comp _)
  have heq := PolarisedLocalBaseChange.uniq i.hn hn A₁ A₃
  have c₁ := n₁.Q (Fin.natAdd i.r j)
  have c₂ := n₂.Q (Fin.natAdd i.r j)
  have c₃ := nθ.Q (Fin.natAdd i.r j)
  have c₁' : (u₁.Q (Fin.natAdd i.r j)).1 ≫ g₁ = spm ζ₁ ≫ (q j).1 :=
    c₁.trans (congrArg (spm ζ₁ ≫ ·) (add_new vC q hq j))
  have c₂' : (u₂.Q (Fin.natAdd i.r j)).1 ≫ g₂ = spm ζ₂ ≫ (q j).1 :=
    c₂.trans (congrArg (spm ζ₂ ≫ ·) (add_new vC q hq j))
  rw [specMap_ringHom_id₆, Category.id_comp] at c₃
  let x₁ : Sp E ⟶ u₁.X.A := (u₁.Q (Fin.natAdd i.r j)).1
  let x₂ : Sp E ⟶ u₂.X.A := (u₂.Q (Fin.natAdd i.r j)).1
  let g₁' : u₁.X.A ⟶ vC.X.A := g₁
  let g₂' : u₂.X.A ⟶ vC.X.A := g₂
  let qq : Sp E ⟶ vC.X.A := spm ζ₁ ≫ (q j).1
  calc spm ζ₁ ≫ (q j).1 ≫ gC = (x₁ ≫ g₁') ≫ gC := by
        rw [← Category.assoc]; exact congrArg (· ≫ gC) c₁'.symm
    _ = x₁ ≫ g₁' ≫ gC := Category.assoc _ _ _
    _ = x₁ ≫ θ ≫ g₂' ≫ gC := congrArg (x₁ ≫ ·) heq
    _ = (x₁ ≫ θ) ≫ g₂' ≫ gC := (Category.assoc _ _ _).symm
    _ = x₂ ≫ g₂' ≫ gC := congrArg (· ≫ g₂' ≫ gC) c₃
    _ = (x₂ ≫ g₂') ≫ gC := (Category.assoc _ _ _).symm
    _ = spm ζ₂ ≫ (q j).1 ≫ gC := by
        rw [← Category.assoc (spm ζ₂)]; exact congrArg (· ≫ gC) c₂'

theorem pt_mono' (ok : i.Ok s₀) (ob : ObjectBaseChange₂) (S : Sh (i.full M hM) s₀) {s : R →+* T} {φ : T →+* C} {v : NaiveModuliObject i T}
    {vC : NaiveModuliObject i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange φ vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0)
    (hun : ∀ (W : SmallScheme₄) (z z' : W ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ →
      (∀ j, z ≫ (q j).1 ≫ gC = z' ≫ (q j).1 ≫ gC) → z = z')
    {W : SmallScheme₄} (z₁ z₂ : W ⟶ Sp C) (h₁ : z₁ ≫ spm φ = z₂ ≫ spm φ)
    (h₂ : z₁ ≫ S.pt (φ.comp s) (add M hM vC q hq) = z₂ ≫ S.pt (φ.comp s) (add M hM vC q hq)) : z₁ = z₂ := by
  refine GenericFibreUniqueness.ext_aff fun B _ r => ?_
  obtain ⟨ζ₁, hζ₁⟩ := Hf.exists_ringHom_spm_eq (r ≫ z₁)
  obtain ⟨ζ₂, hζ₂⟩ := Hf.exists_ringHom_spm_eq (r ≫ z₂)
  have e₁ : ζ₁.comp φ = ζ₂.comp φ := specMap_injective₁₄ (by
    rw [spc, spc, hζ₁, hζ₂, Category.assoc, Category.assoc, h₁])
  have es : ζ₂.comp (φ.comp s) = ζ₁.comp (φ.comp s) := by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, e₁]
  have hn : IsUnit (i.n : B) := by
    simpa using ok.1.map (ζ₁.comp (φ.comp s))
  have := inj_pt' ob S (levelBaseChange_of_baseChange bC) q hq (φ.comp s) hn ζ₁ ζ₂ e₁ es (by
    rw [hζ₁, hζ₂, Category.assoc, Category.assoc, h₂])
  rw [← hζ₁, ← hζ₂]
  exact hun _ _ _ (by rw [hζ₁, hζ₂, Category.assoc, Category.assoc, h₁]) this


theorem dom_of_smooth [IsDedekindDomain R] (c : R →+* C) (h : Smooth (spm c)) (x : PrimeSpectrum C) :
    IsDomain (Localization.AtPrime x.asIdeal) := by
  have hc : c.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h
  algebraize [c]
  exact (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
    R C x.asIdeal _).1

theorem min_uniq (x : PrimeSpectrum C) [IsDomain (Localization.AtPrime x.asIdeal)] {q q' : Ideal C}
    (hq : q ∈ minimalPrimes C) (hq' : q' ∈ minimalPrimes C) (h : q ≤ x.asIdeal) (h' : q' ≤ x.asIdeal) : q = q' := by
  let I := RingHom.ker (algebraMap C (Localization.AtPrime x.asIdeal))
  have hI : I.IsPrime := RingHom.ker_isPrime _
  have key : ∀ {b : Ideal C}, b ∈ minimalPrimes C → b ≤ x.asIdeal → b = I := fun {b} hb hx => by
    have hp : b.IsPrime := hb.1.1
    have hIb : I ≤ b := fun a ha => by
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff x.asIdeal.primeCompl _ a).1 ha
      exact (hp.mem_or_mem (hm ▸ b.zero_mem)).resolve_left fun h' => m.2 (hx h')
    exact le_antisymm (hb.2 ⟨hI, bot_le⟩ hIb) hIb
  rw [key hq h, key hq' h']

theorem clopen_part [IsNoetherianRing C] (hd : ∀ x : PrimeSpectrum C, IsDomain (Localization.AtPrime x.asIdeal))
    (B : Set (Ideal C)) : IsClopen {x : PrimeSpectrum C | ∃ q ∈ minimalPrimes C, q ∈ B ∧ q ≤ x.asIdeal} := by
  have cl : ∀ P : Set (Ideal C), P ⊆ minimalPrimes C → IsClosed {x : PrimeSpectrum C | ∃ q ∈ P, q ≤ x.asIdeal} := by
    intro P hP
    have : {x : PrimeSpectrum C | ∃ q ∈ P, q ≤ x.asIdeal} = ⋃ q ∈ P, PrimeSpectrum.zeroLocus (q : Set C) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, exists_prop]
    rw [this]
    exact ((minimalPrimes.finite_of_isNoetherianRing C).subset hP).isClosed_biUnion
      fun q _ => PrimeSpectrum.isClosed_zeroLocus _
  have h1 := cl (minimalPrimes C ∩ B) Set.inter_subset_left
  have h2 := cl (minimalPrimes C \ B) Set.diff_subset
  refine ⟨?_, ?_⟩
  · convert h1 using 3
    simp only [Set.mem_inter_iff, and_assoc]
  · rw [← isClosed_compl_iff]
    convert h2 using 1
    ext x
    have := hd x
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_diff, not_exists, not_and]
    constructor
    · intro h
      obtain ⟨q, hq, hx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) (bot_le : (⊥ : Ideal C) ≤ _)
      exact ⟨q, ⟨hq, fun hb => h q hq hb hx⟩, hx⟩
    · rintro ⟨q, ⟨hq, hb⟩, hx⟩ q' hq' hb' hx'
      exact hb (min_uniq x hq hq' hx hx' ▸ hb')

end IwahoriModel.SG.HeckeLevelMaps.HeckeMapGenericPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG.HeckeLevelMaps.HeckeMapGenericPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {R : Type} [CommRing R] {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* R} {i : Lev D}
  {M : ℕ} {hM : 0 < M} {T : Type} [CommRing T]

def HasForgetPointDescription {S : Sh i s₀} {S' : Sh (i.full M hM) s₀} (a : S'.X ⟶ S.X) : Prop :=
  ∀ (Ω : Type) [Field Ω] (x : Sp Ω ⟶ S'.X) (s : R →+* Ω) (u : NaiveModuliObject (i.full M hM) Ω)
    (h : ∀ r, i.m • u.Q (Fin.castAdd _ r) = 0), S'.pt s u = x ≫ S'.c → x ≫ a ≫ S.c = S.pt s (forget u h)

theorem lift_set {l : Lev D} (S : Sh l s₀) {Z : SmallScheme₄} [IsReduced Z] (f : Z ⟶ S.M)
    (h : Set.range f.base ⊆ Set.range S.c.base) : ∃ g : Z ⟶ S.X, g ≫ S.c = f := by
  have := S.cl
  have : Surjective (pullback.snd S.c f) := ⟨fun z => by
    have hz : z ∈ Set.range (pullback.snd S.c f).base := by
      rw [Scheme.Pullback.range_snd]
      exact h ⟨z, rfl⟩
    exact hz⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd S.c f)
  exact ⟨inv (pullback.snd S.c f) ≫ pullback.fst S.c f, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem specMap_base_asIdeal_eq_bot {Ω : Type} [Field Ω] {σ : R →+* Ω} (hσ : Function.Injective σ) (t : Sp Ω) :
    ((spm σ).base t).asIdeal = ⊥ := by
  have e : ((spm σ).base t).asIdeal = (PrimeSpectrum.asIdeal t).comap σ := rfl
  have e2 : PrimeSpectrum.asIdeal t = ⊥ := Ideal.eq_bot_of_prime _
  rw [e, e2]
  exact Ideal.comap_bot_of_injective σ hσ

theorem finite_etale_pullback_openImmersion [IsDedekindDomain R] [CharZero R] (ob : ObjectBaseChange₂) (lc : LevelStructureCalculus) (rc : RelCalc) {S : Sh i s₀}
    {S' : Sh (i.full M hM) s₀} (ok : i.Ok s₀) (hmu : IsUnit (i.m : R)) (hMu : IsUnit (M : R)) (hsm : Smooth S.f)
    {a : S'.X ⟶ S.X} (ha : a ≫ S.f = S'.f) (hD : HasForgetPointDescription a) (w : Sp T ⟶ S.X) (hw : IsOpenImmersion w) :
    IsFinite (pullback.snd a w) ∧ Etale (pullback.snd a w) := by
  obtain ⟨h1, h1'⟩ := locallyOfFiniteType_and_isSeparated S'
  obtain ⟨h2, h3⟩ := locallyOfFiniteType_and_isSeparated S
  have := S.red
  have := S'.red
  have := S.cl
  have := S'.cl
  have := mono_c' S
  have := mono_c' S'
  have : Flat S'.f := S'.flat
  have : Flat S.f := S.flat
  have : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  obtain ⟨s, hs⟩ := Hf.exists_ringHom_spm_eq (w ≫ S.f)
  obtain ⟨v, hv⟩ := S.pt_surj s (w ≫ S.c) (by rw [Category.assoc]; exact hs.symm)
  have hN : 0 < i.m * M := Nat.mul_pos i.hm hM
  have hNu : IsUnit ((i.m * M : ℕ) : T) := by
    have hK : IsUnit ((i.m * M : ℕ) : R) := by rw [Nat.cast_mul]; exact hmu.mul hMu
    simpa using hK.map s
  obtain ⟨C, _, φ, qt, hfin, het, htq, hex, hun⟩ := exists_affine_representing_tuples v.X hN hNu (2 * D.g)
  obtain ⟨vC, gC, bC⟩ := (ob k D T C φ).1 i v
  have nC := levelBaseChange_of_baseChange bC
  choose q hq0 using fun j => Obj.exists_pu_eq nC.b.bc (𝟙 _) (spm φ) (Category.id_comp _) (qt j)
  have hq : ∀ j, (i.m * M) • q j = 0 := fun j => Obj.pushforwardPoint_injective nC.b.bc _ _ (Category.id_comp _) (by
    rw [map_nsmul, hq0, htq, map_zero])
  have hqv : ∀ j, (q j).1 ≫ gC = (qt j).1 := fun j => congrArg Subtype.val (hq0 j)
  have EX : ∀ {E : Type} [CommRing E] (e : T →+* E) (y : Fin (2 * D.g) → v.X.Pt (spm e)),
      (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1 := fun {E} _ e y hy => by
    obtain ⟨z, hz1, hz2⟩ := hex (Sp E) (spm e) y hy
    obtain ⟨ζ, rfl⟩ := Hf.exists_ringHom_spm_eq z
    refine ⟨ζ, specMap_injective₁₄ (by rw [spc, hz1]), fun j => ?_⟩
    rw [hqv, hz2]
  have UN : ∀ (W : SmallScheme₄) (z z' : W ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ →
      (∀ j, z ≫ (q j).1 ≫ gC = z' ≫ (q j).1 ≫ gC) → z = z' := fun W z z' h h' =>
    hun W z z' h fun j => by simpa only [hqv] using h' j
  let uC := add M hM vC q hq
  let cC := S'.pt (φ.comp s) uC
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have : IsLocallyNoetherian (Sp T) := isLocallyNoetherian_of_isOpenImmersion w
  have : IsReduced (Sp C) := isReduced_of_etale (spm φ)
  have hfc : spm φ ≫ w ≫ S.f = spm (φ.comp s) := by rw [← hs, spc]
  have : Smooth (w ≫ S.f) := inferInstance
  have hsm' : Smooth (spm (φ.comp s)) := by rw [← hfc]; infer_instance
  have : Flat (spm (φ.comp s)) := by rw [← hfc]; infer_instance
  have : LocallyOfFiniteType (spm (φ.comp s)) := by rw [← hfc]; infer_instance
  have : IsLocallyNoetherian (Sp C) := LocallyOfFiniteType.isLocallyNoetherian (spm (φ.comp s))
  have : IsNoetherianRing C := isLocallyNoetherian_Spec.1 ‹IsLocallyNoetherian (Sp C)›
  obtain ⟨U, hU⟩ := S'.opn
  let fC := spm (φ.comp s)
  have hov : cC ≫ S'.π = fC := S'.pt_over _ _
  have hπ : ∀ y, S'.π.base (cC.base y) = fC.base y := fun y => by rw [← Scheme.Hom.comp_apply, hov]
  let P : Set (PrimeSpectrum C) := fun x => cC.base x ∈ Set.range S'.c.base
  have hPc : IsClosed P := S'.c.isClosedEmbedding.isClosed_range.preimage cC.continuous
  let Bi : Set (Ideal C) := fun y => ∃ h : y.IsPrime, cC.base (⟨y, h⟩ : PrimeSpectrum C) ∈ U
  let Zs : Set (PrimeSpectrum C) := {x | ∃ q ∈ minimalPrimes C, q ∈ Bi ∧ q ≤ x.asIdeal}
  have hZ : IsClopen Zs := clopen_part (dom_of_smooth (φ.comp s) hsm') Bi
  have hmin : ∀ (q : Ideal C) (hp : q.IsPrime), q ∈ minimalPrimes C →
      (fC.base (⟨q, hp⟩ : PrimeSpectrum C)).asIdeal = ⊥ := fun q hp hq => by
    obtain ⟨y, hy, hy0⟩ := gen_of_flat fC (⟨q, hp⟩ : PrimeSpectrum C)
    have hle : PrimeSpectrum.asIdeal y ≤ q := (PrimeSpectrum.le_iff_specializes _ _).2 hy
    have : y = (⟨q, hp⟩ : PrimeSpectrum C) :=
      PrimeSpectrum.ext (le_antisymm hle (hq.2 ⟨y.isPrime, bot_le⟩ hle))
    rw [← this]; exact hy0
  have F1 : ∀ z ∈ Zs, z ∈ P := by
    rintro z ⟨q, hq, ⟨hp, hU'⟩, hqz⟩
    have h0 : (⟨q, hp⟩ : PrimeSpectrum C) ∈ P :=
      (hU _ (by rw [hπ]; exact hmin q hp hq)).1 hU'
    exact ((PrimeSpectrum.le_iff_specializes (⟨q, hp⟩ : PrimeSpectrum C) z).1 hqz).mem_closed hPc h0
  have F2 : ∀ x : PrimeSpectrum C, (fC.base x).asIdeal = ⊥ → x ∈ P → x ∈ Zs := fun x hx hxP => by
    have hxU := (hU _ (by rw [hπ]; exact hx)).2 hxP
    obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) (bot_le : (⊥ : Ideal C) ≤ _)
    have hp : q.IsPrime := hq.1.1
    have hs' := (PrimeSpectrum.le_iff_specializes (⟨q, hp⟩ : PrimeSpectrum C) x).1 hqx
    exact ⟨q, hq, ⟨hp, hs'.mem_open (U.2.preimage cC.continuous) hxU⟩, hqx⟩
  let Z : (Sp C).Opens := ⟨Zs, hZ.isOpen⟩
  have hZc : IsClosed (Set.range Z.ι.base) := by
    rw [Scheme.Opens.range_ι]
    exact hZ.isClosed
  have : IsClosedImmersion Z.ι := IsClosedImmersion.of_isPreimmersion _ hZc
  have : IsReduced (Z : SmallScheme₄) := isReduced_of_isOpenImmersion Z.ι
  let p : (Z : SmallScheme₄) ⟶ Sp T := Z.ι ≫ spm φ
  obtain ⟨g, hg⟩ := lift_set S' (Z.ι ≫ cC) (by
    rintro _ ⟨z, rfl⟩
    exact F1 _ z.2)
  have hZf : p ≫ w ≫ S.f = Z.ι ≫ fC := by simp only [p, Category.assoc, hfc, fC]
  have hf : p ≫ w ≫ S.f = g ≫ S'.f := by
    show _ = g ≫ S'.c ≫ S'.π
    rw [hZf, ← Category.assoc g, hg, Category.assoc, hov]
  have : Flat (p ≫ w ≫ S.f) := by rw [hZf]; infer_instance
  have : LocallyOfFiniteType (p ≫ w ≫ S.f) := by rw [hZf]; infer_instance
  have hW : g ≫ a = p ≫ w := by
    refine ext_gen (p ≫ w ≫ S.f) S.f (by rw [Category.assoc, ha, hf]) (Category.assoc _ _ _) fun x hx => ?_
    obtain ⟨ψ, hψ⟩ := Hf.exists_ringHom_spm_eq (x ≫ Z.ι)
    have hσ : ψ.comp (φ.comp s) = gp R := specMap_injective₁₄ (by
      rw [spc, hψ, Category.assoc, ← hx, hZf]; first | done | rfl)
    obtain ⟨u₁, g₁, b₁⟩ := (ob k D C _ ψ).1 _ uC
    have p₁ := S'.pt_bc (φ.comp s) ψ uC u₁ g₁ b₁
    have hxg : (x ≫ g) ≫ S'.c = spm ψ ≫ cC := by rw [Category.assoc, hg, ← Category.assoc, ← hψ]
    have e₁ := p₁.trans hxg.symm
    obtain ⟨u₂, pp, hu₂, hp⟩ := pts' S' ok lc (ψ.comp (φ.comp s)) (hσ ▸ gp_injective) (x ≫ g) (comp_structureMap_eq_of_pt_eq S' e₁)
    have i1 : u₁.Iso u₂ := (S'.pt_iff _ _ _).1 (e₁.trans hu₂.symm)
    have h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0 := fun r => tors_iso i1 _ (torsion_smul_levelPoint_eq_zero_of_levelImage hp r)
    have E := (hD _ (x ≫ g) _ u₁ h₁ e₁).trans (pt_forget_eq_comp₂ S bC q hq b₁ h₁)
    rw [← cancel_mono S.c]
    simp only [Category.assoc] at E ⊢
    rw [E, hv, ← Category.assoc, hψ]
    simp only [p, Category.assoc]
  let β : (Z : SmallScheme₄) ⟶ pullback a w := pullback.lift g p hW
  have hβ1 : β ≫ pullback.fst a w = g := pullback.lift_fst _ _ _
  have hβ2 : β ≫ pullback.snd a w = p := pullback.lift_snd _ _ _
  have : IsReduced (pullback a w) := isReduced_of_isOpenImmersion (pullback.fst a w)
  have : IsSeparated a := by
    have : IsSeparated (a ≫ S.f) := by rw [ha]; exact h1'
    exact IsSeparated.of_comp a S.f
  have hm : Mono β := ⟨fun b₁ b₂ h => by
    rw [← cancel_mono Z.ι]
    refine pt_mono' ok ob S' (s := s) bC q hq UN _ _ ?_ ?_
    · have := congrArg (· ≫ pullback.snd a w) h
      simpa only [Category.assoc, hβ2, p] using this
    · have := congrArg (· ≫ pullback.fst a w ≫ S'.c) h
      simpa only [Category.assoc, hβ1, reassoc_of% hβ1, hg] using this⟩
  have : IsFinite (β ≫ pullback.snd a w) := by rw [hβ2]; infer_instance
  have hfb : IsFinite β := IsFinite.of_comp β (pullback.snd a w)
  have : IsClosedImmersion β := (IsClosedImmersion.iff_isFinite_and_mono β).mpr ⟨hfb, hm⟩
  have : Flat (pullback.fst a w ≫ S'.f) := inferInstance
  have : LocallyOfFiniteType (pullback.fst a w ≫ S'.f) := inferInstance
  obtain ⟨ρ, hρ⟩ := lift_gen (pullback.fst a w ≫ S'.f) β (𝟙 _) fun y hy => by
    obtain ⟨e, he⟩ := Hf.exists_ringHom_spm_eq (y ≫ pullback.snd a w)
    have hes : e.comp s = gp R := specMap_injective₁₄ (by
      rw [spc, he, hs, Category.assoc, ← pullback.condition_assoc, ha, ← hy])
    have hxf : (y ≫ pullback.fst a w) ≫ S'.f = spm (gp R) := by rw [Category.assoc]; exact hy
    obtain ⟨u, pp, hu, hp⟩ := pts' S' ok lc (gp R) gp_injective _ hxf
    have h := torsion_smul_levelPoint_eq_zero_of_levelImage hp
    have E1 := hD _ _ _ u h hu
    obtain ⟨vΩ, gΩ, bΩ⟩ := (ob k D T _ e).1 i v
    have E2 := S.pt_bc s e v vΩ gΩ bΩ
    rw [hes] at E2
    have iso : (forget u h).Iso vΩ := (S.pt_iff _ _ _).1 (by
      rw [← E1, E2, hv, ← Category.assoc (spm e), he]
      simp only [Category.assoc, pullback.condition_assoc])
    obtain ⟨θ, nθ⟩ := NaiveObjectBaseChange.iso_iff.1 iso
    have hκ := (levelBaseChange_of_baseChange bΩ).comp nθ (RingHom.id_comp _)
    obtain ⟨ζ, h1, b, hb⟩ := levelBaseChange_add_lift (levelBaseChange_of_baseChange bC) q hq (EX e) u h hκ
    have e3 := pt_of_nb' ob S' (s := φ.comp s) hb
    have hζs : ζ.comp (φ.comp s) = gp R := by rw [← RingHom.comp_assoc, h1, hes]
    rw [hζs, hu] at e3
    have hz : Set.range (spm ζ).base ⊆ Set.range Z.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      refine F2 _ ?_ ?_
      · have : (spm ζ ≫ fC) = spm (gp R) := by rw [← spc, hζs]
        rw [← Scheme.Hom.comp_apply, this]
        exact specMap_base_asIdeal_eq_bot gp_injective t
      · refine ⟨(y ≫ pullback.fst a w).base t, ?_⟩
        rw [← Scheme.Hom.comp_apply, e3, Scheme.Hom.comp_apply]
    let z' := IsOpenImmersion.lift Z.ι (spm ζ) hz
    have hz' : z' ≫ Z.ι = spm ζ := IsOpenImmersion.lift_fac _ _ _
    refine ⟨z', ?_⟩
    rw [Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, hβ1, ← cancel_mono S'.c, Category.assoc, Category.assoc, hg, ← Category.assoc, hz',
        ← e3, Category.assoc]
    · rw [Category.assoc, hβ2]
      show z' ≫ Z.ι ≫ spm φ = _
      rw [← Category.assoc, hz', ← he, ← h1, spc]
  have : IsSplitEpi β := IsSplitEpi.mk' ⟨ρ, hρ⟩
  have : IsIso β := isIso_of_mono_of_isSplitEpi β
  have e : pullback.snd a w = inv β ≫ p := by rw [IsIso.eq_inv_comp, hβ2]
  rw [e]
  exact ⟨inferInstance, inferInstance⟩

end IwahoriModel.SG.HeckeLevelMaps.HeckeMapGenericPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG.HeckeLevelMaps.HeckeMapGenericPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {R : Type} [CommRing R] {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* R} {i : Lev D}
  {M : ℕ} {hM : 0 < M}

theorem surj_gen [IsDedekindDomain R] [CharZero R] (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) {S : Sh i s₀}
    {S' : Sh (i.full M hM) s₀} (ok : i.Ok s₀) {a : S'.X ⟶ S.X} (hD : HasForgetPointDescription a) (y : S.X)
    (hy : (S.f.base y).asIdeal = ⊥) : y ∈ Set.range a.base := by
  have := mono_c' S
  let κ := S.X.residueField y
  let Ω := AlgebraicClosure κ
  obtain ⟨σ, hσ⟩ := Hf.exists_ringHom_spm_eq (spm (algebraMap κ Ω) ≫ S.X.fromSpecResidueField y ≫ S.f)
  have hpt : (spm (algebraMap κ Ω) ≫ S.X.fromSpecResidueField y).base (IsLocalRing.closedPoint Ω) = y := by
    rw [Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _
  have hinj : Function.Injective σ := by
    have e : (σ.comp (RingHom.id R)) = σ := rfl
    have h0 : ((spm σ).base (IsLocalRing.closedPoint Ω)).asIdeal = ⊥ := by
      rw [hσ, ← Category.assoc, Scheme.Hom.comp_apply, hpt]; exact hy
    have h1 : ((spm σ).base (IsLocalRing.closedPoint Ω)).asIdeal = (⊥ : Ideal Ω).comap σ := by
      have e2 : IsLocalRing.maximalIdeal Ω = ⊥ := IsLocalRing.maximalIdeal_eq_bot
      show (IsLocalRing.maximalIdeal Ω).comap σ = _
      rw [e2]
    rw [h1] at h0
    exact (RingHom.injective_iff_ker_eq_bot σ).2 h0
  have : CharZero Ω := charZero_of_injective_ringHom hinj
  let z : Sp Ω ⟶ S.X := spm (algebraMap κ Ω) ≫ S.X.fromSpecResidueField y
  have hz : z ≫ S.f = spm σ := by rw [hσ, Category.assoc]
  obtain ⟨v, p, hv, hp⟩ := pts' S ok lc σ hinj z hz
  obtain ⟨u, x, hu, hx⟩ := lift' S' ok lc en σ hinj p
  have h := torsion_smul_levelPoint_eq_zero_of_levelImage hu
  have E := hD Ω x σ u h hx.symm
  have iso : (forget u h).Iso v := ((lc k D Ω (σ.comp s₀) i (isUnit_dis_of_ok ok σ)).2.2 p p _ v (levelImage_forget h hu) hp).2
    ⟨1, i.K.one_mem, (rc k D Ω _).1 p⟩
  have e3 : x ≫ a = z := by
    rw [← cancel_mono S.c, Category.assoc]
    exact E.trans (((S.pt_iff _ _ _).2 iso).trans hv)
  refine ⟨x.base (IsLocalRing.closedPoint Ω), ?_⟩
  rw [← Scheme.Hom.comp_apply, e3]
  exact hpt
end IwahoriModel.SG.HeckeLevelMaps.HeckeMapGenericPoints

namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels HeckeLevelMaps.HeckeMapGenericPoints

theorem etale_forget_level_holds : EtForR := by
  intro k _ _ D i M hM R _ _ _ s₀ S S' hs₀ ok hmu hMu hsm
  have ob := Done.object_baseChange_holds
  have lc := Done.levelStructureCalculus_holds
  have rc := Done.relCalc
  have en := Done.entry
  obtain ⟨a, ha, hD⟩ := forget_ex ob lc S S' ok
  have hfe : ∀ {T : Type} [CommRing T] (w : Sp T ⟶ S.X) (hw : IsOpenImmersion w),
      IsFinite (pullback.snd a w) ∧ Etale (pullback.snd a w) := fun {T} _ w hw =>
    finite_etale_pullback_openImmersion ob lc rc ok hmu hMu hsm ha hD w hw
  have hfin : IsFinite a := IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) S.X.affineCover fun j =>
    (hfe (S.X.affineCover.f j) (S.X.affineCover.map_prop j)).1
  have het : Etale a := IsZariskiLocalAtTarget.of_openCover (P := @Etale) S.X.affineCover fun j =>
    (hfe (S.X.affineCover.f j) (S.X.affineCover.map_prop j)).2
  have : Flat S.f := S.flat
  refine ⟨a, hfin, het, ⟨fun y => ?_⟩, ha, fun Ω _ _ _ s p p' u u' x _ e0 e1 e2 e3 => ?_⟩
  · obtain ⟨y', hy', h0⟩ := gen_of_flat S.f y
    exact hy'.mem_closed a.isClosedMap.isClosed_range (surj_gen lc en rc ok hD y' h0)
  · have h := HeckeLevelMaps.torsion_smul_levelPoint_eq_zero_of_levelImage e1
    rw [hD Ω x s u h e3.symm]
    exact (S.pt_iff _ _ _).2 (((lc k D Ω (s.comp s₀) i (isUnit_dis_of_ok ok s)).2.2 p p' _ u' (HeckeLevelMaps.levelImage_forget h e1) e2).2
      ⟨1, i.K.one_mem, e0⟩)
end IwahoriModel.SG

end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HeckeMapEquality
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

theorem pt_eq {i i' : Lev D} {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G} {a b : S'.X ⟶ S.X} (o : i'.Ok s₀)
    (ha : HeckePointDescription S S' δ a) (hb : HeckePointDescription S S' δ b) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω)
    (hs : Function.Injective s) (x : Sp Ω ⟶ S'.X) (hx : x ≫ S'.f = spm s) : x ≫ a = x ≫ b := by
  have hd : IsUnit ((s.comp s₀) D.dis) := o.2.2.map s
  obtain ⟨u, hu⟩ := S'.pt_surj s (x ≫ S'.c) (by rw [Category.assoc]; exact hx)
  obtain ⟨p, hp⟩ := ((Done.levelStructureCalculus_holds k D Ω (s.comp s₀) i' hd).1 u).1 ((S'.adm s u hs).1 ⟨x, hu.symm⟩)
  obtain ⟨q, r⟩ := action_holds k D Ω (s.comp s₀) p δ hd
  obtain ⟨v, l⟩ := Done.entry k D Ω (s.comp s₀) i q
  have := S.cl
  rw [← cancel_mono S.c]
  simp only [Category.assoc]
  rw [ha.2 Ω s p q u v x hs r hp l hu.symm, hb.2 Ω s p q u v x hs r hp l hu.symm]

theorem hk_eq [IsDedekindDomain R] [CharZero R] {i i' : Lev D} {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G}
    {a b : S'.X ⟶ S.X} (o : i'.Ok s₀) (ha : HeckePointDescription S S' δ a) (hb : HeckePointDescription S S' δ b) : a = b := by
  have := S'.red
  have := S.cl
  have : Flat S'.f := S'.flat
  have : IsSeparated S.f := (_root_.UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (_root_.UnitaryShimuraModels.ShimuraModelExistence.qproj_closedImmersion_comp S.c S.π S.qp)).2
  have dn := ((clos_holds R (FractionRing R)).2 S'.X _ S'.f _ _
    (IsPullback.of_hasPullback S'.f (spm (algebraMap R (FractionRing R))))).2.1
  suffices IsDominant (equalizer.ι a b) from
    ext_of_isDominant_of_isSeparated S.f (ha.1.trans hb.1.symm) (equalizer.ι _ _) (equalizer.condition _ _)
  refine ⟨fun z => ?_⟩
  obtain ⟨y, hy, hy₀⟩ := dn z
  refine closure_mono (Set.singleton_subset_iff.2 ?_) (specializes_iff_mem_closure.1 hy)
  obtain ⟨Ω, _, _, s, w, t, hs, hw, ht⟩ := HeckeCompositionPoints.geo S'.f y hy₀
  have : CharZero Ω := charZero_of_injective_ringHom hs
  exact ⟨(equalizer.lift w (pt_eq o ha hb s hs w hw)).base t, by
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]; exact ht⟩
end HeckeMapEquality

open HomBaseChangeLift HeckeMapEquality in
theorem heckeMapAffineIsogeny_of_dedekind (hD : HeckeMapsOverDedekind) : HeckeMapAffineIsogeny := by
  intro k _ _ D i i' δ R _ _ _ s₀ S S' a hs hi hi' hm hm' sm sm' hK hA h
  obtain ⟨b, f, _, -, p, c⟩ := hD k D i i' δ R s₀ S S' hs hi hi' hK hm hm' sm sm' hA
  obtain rfl : a = b := hk_eq hi' h ⟨f, p⟩
  exact ⟨inferInstance, c⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem thetaLoc_of_locU (h : HomBaseChangeLift.ThetaLocU) : ThetaLoc :=
  fun k _ _ D i i' δ R _ _ _ s₀ S S' ω o p₁ p₂ h1 h2 h3 h4 h5 hs hs' h6 h7 hp₁ hp₂ hM =>
    h k D i i' δ R s₀ S S' ω o p₁ p₂ h1 h2 h3 h4 h5 hs hs' h6 h7 hM hp₁ hp₂

theorem universal_isogeny_det_glues (ob : ObjectBaseChange₂) (hD : HeckeMapsOverDedekind) (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (rc : RelCalc) :
    ThetaGlob :=
  thetaGlob_of (thetaLoc_of_locU (theta_local_of_heckeMapAffineIsogeny ob (heckeMapAffineIsogeny_of_dedekind hD))) sections_eq_of_geometric_points hom_determined_on_marked_points ob lc en ac rc

end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG.HeckeLevelMaps.TorsionChartForget
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.HeckeMaps AbS Md
open IwahoriModel.SG.HeckeLevelMaps.HeckeMapGenericPoints
variable {R : Type} [CommRing R] {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* R} {i : Lev D}
  {M : ℕ} {hM : 0 < M}

theorem forgetfulMap_finite_etale_surjective [IsDedekindDomain R] [CharZero R] (S : Sh i s₀) (S' : Sh (i.full M hM) s₀) (ok : i.Ok s₀)
    (hmu : IsUnit (i.m : R)) (hMu : IsUnit (M : R)) (hsm : Smooth S.f) :
    ∃ a : S'.X ⟶ S.X, IsFinite a ∧ Etale a ∧ Surjective a ∧ HeckePointDescription S S' 1 a ∧ HasForgetPointDescription a := by
  have ob := Done.object_baseChange_holds
  have lc := Done.levelStructureCalculus_holds
  have rc := Done.relCalc
  have en := Done.entry
  obtain ⟨a, ha, hD⟩ := forget_ex ob lc S S' ok
  have hfe : ∀ {T : Type} [CommRing T] (w : Sp T ⟶ S.X) (hw : IsOpenImmersion w),
      IsFinite (pullback.snd a w) ∧ Etale (pullback.snd a w) := fun {T} _ w hw =>
    finite_etale_pullback_openImmersion ob lc rc ok hmu hMu hsm ha hD w hw
  have hfin : IsFinite a := IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) S.X.affineCover fun j =>
    (hfe (S.X.affineCover.f j) (S.X.affineCover.map_prop j)).1
  have het : Etale a := IsZariskiLocalAtTarget.of_openCover (P := @Etale) S.X.affineCover fun j =>
    (hfe (S.X.affineCover.f j) (S.X.affineCover.map_prop j)).2
  have : Flat S.f := S.flat
  refine ⟨a, hfin, het, ⟨fun y => ?_⟩, ⟨ha, fun Ω _ _ _ s p p' u u' x _ e0 e1 e2 e3 => ?_⟩, hD⟩
  · obtain ⟨y', hy', h0⟩ := gen_of_flat S.f y
    exact hy'.mem_closed a.isClosedMap.isClosed_range (surj_gen lc en rc ok hD y' h0)
  · have h := HeckeLevelMaps.torsion_smul_levelPoint_eq_zero_of_levelImage e1
    rw [hD Ω x s u h e3.symm]
    exact (S.pt_iff _ _ _).2 (((lc k D Ω (s.comp s₀) i (isUnit_dis_of_ok ok s)).2.2 p p' _ u' (HeckeLevelMaps.levelImage_forget h e1) e2).2
      ⟨1, i.K.one_mem, e0⟩)

theorem tors_chart [IsDedekindDomain R] [CharZero R] {S' : Sh (i.full M hM) s₀} (ok : i.Ok s₀) {T : Type}
    [CommRing T] (w : Sp T ⟶ S'.X) (hw : IsOpenImmersion w) {s : R →+* T} (hs : spm s = w ≫ S'.f)
    {u : NaiveModuliObject (i.full M hM) T} (hu : S'.pt s u = w ≫ S'.c) : ∀ r, i.m • u.Q (Fin.castAdd (2 * D.g) r) = 0 := by
  have ob := Done.object_baseChange_holds
  have lc := Done.levelStructureCalculus_holds
  obtain ⟨l1, -⟩ := locallyOfFiniteType_and_isSeparated S'
  have := S'.red
  have : Flat S'.f := S'.flat
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have : Flat (spm s) := by rw [hs]; infer_instance
  have : LocallyOfFiniteType (spm s) := by rw [hs]; infer_instance
  have hgen : ∀ x : Sp (GeometricGenericField R) ⟶ Sp T, x ≫ spm s = spm (gp R) →
      ∃ ψ : T →+* GeometricGenericField R, spm ψ = x ∧ ψ.comp s = gp R := fun x hx => by
    obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq x
    exact ⟨ψ, rfl, specMap_injective₁₄ (by rw [spc, hx])⟩
  intro r
  have := u.X.bundle.proper
  let q := Fin.castAdd (2 * D.g) r
  apply Subtype.ext
  refine ext_gen (spm s) (u.X.f ≫ spm s) ?_ ?_ fun x hx => ?_
  · rw [← Category.assoc, (i.m • u.Q q).2, Category.id_comp]
  · rw [← Category.assoc, (0 : u.X.Pt (𝟙 _)).2, Category.id_comp]
  · obtain ⟨ψ, rfl, hψ⟩ := hgen x hx
    obtain ⟨u₁, u₂, g₁, p, b₁, hp, i1, -, -⟩ := tors_pt ob lc ok hu ψ (by rw [hψ]; exact gp_injective)
    have hm : i.m • u₁.Q q = 0 := tors_iso i1 _ (torsion_smul_levelPoint_eq_zero_of_levelImage hp r)
    have hh : spm ψ ≫ 𝟙 (Sp T) = spm ψ := Category.comp_id _
    have e2 : Obj.pu b₁.1 (𝟙 _) (spm ψ) (Category.id_comp _) (u₁.Q q) = Pt.res u.X (spm ψ) hh (u.Q q) :=
      Subtype.ext (by rw [Obj.pushforwardPoint_val, Pt.res_val]; exact b₁.2.2.2.2 q)
    have e3 : Pt.res u.X (spm ψ) hh (i.m • u.Q q) = Pt.res u.X (spm ψ) hh 0 := by
      rw [map_nsmul, ← e2, ← map_nsmul, hm, map_zero, map_zero]
    have := congrArg Subtype.val e3
    simpa only [Pt.res_val] using this

theorem forgetfulMap_pt_localRing [IsDedekindDomain R] [CharZero R] {S : Sh i s₀} {S' : Sh (i.full M hM) s₀} (ok : i.Ok s₀)
    {a : S'.X ⟶ S.X} (ha : a ≫ S.f = S'.f) (hD : HasForgetPointDescription a) {T : Type} [CommRing T] [IsLocalRing T]
    (s : R →+* T) (x : Sp T ⟶ S'.X) (u : NaiveModuliObject (i.full M hM) T) (hu : x ≫ S'.c = S'.pt s u) :
    ∃ h, x ≫ a ≫ S.c = S.pt s (forget u h) := by
  have ob := Done.object_baseChange_holds
  have lc := Done.levelStructureCalculus_holds
  obtain ⟨l1, -⟩ := locallyOfFiniteType_and_isSeparated S'
  obtain ⟨-, l2⟩ := locallyOfFiniteType_and_isSeparated S
  have := S'.red
  have : Flat S'.f := S'.flat
  have := mono_c' S
  obtain ⟨j, y, hy⟩ := S'.X.affineCover.exists_eq (x.base (IsLocalRing.closedPoint T))
  have hw : IsOpenImmersion (S'.X.affineCover.f j) := S'.X.affineCover.map_prop j
  obtain ⟨x', hx'⟩ : ∃ x', x' ≫ S'.X.affineCover.f j = x := by
    refine ⟨IsOpenImmersion.lift (S'.X.affineCover.f j) x ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨t, rfl⟩
    have hm : x.base (IsLocalRing.closedPoint T) ∈ (S'.X.affineCover.f j).opensRange := ⟨y, hy⟩
    have : t ∈ x ⁻¹ᵁ (S'.X.affineCover.f j).opensRange := by
      rw [Scheme.preimage_eq_top_of_closedPoint_mem x hm]; trivial
    exact this
  obtain ⟨aw, haw1, haw2⟩ := chart (S := S) ob lc ok (S'.X.affineCover.f j) hw
  have : IsReduced (S'.X.affineCover.X j) := isReduced_of_isOpenImmersion (S'.X.affineCover.f j)
  have e : aw = S'.X.affineCover.f j ≫ a := by
    refine ext_gen (S'.X.affineCover.f j ≫ S'.f) S.f haw1 (by rw [Category.assoc, ha]) fun z hz => ?_
    obtain ⟨u', p, hu', hp⟩ := pts' S' ok lc (gp R) gp_injective (z ≫ S'.X.affineCover.f j)
      (by simpa only [Category.assoc] using hz)
    have h₀ := torsion_smul_levelPoint_eq_zero_of_levelImage hp
    obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq z
    have A := haw2 _ ψ (gp R) u' h₀ (by rw [hu', Category.assoc]; rfl)
    have B := hD _ _ (gp R) u' h₀ hu'
    rw [← cancel_mono S.c]
    simp only [Category.assoc] at A B ⊢
    exact A.trans B.symm
  obtain ⟨e', rfl⟩ := Hf.exists_ringHom_spm_eq x'
  obtain ⟨sj, hsj⟩ := Hf.exists_ringHom_spm_eq (S'.X.affineCover.f j ≫ S'.f)
  obtain ⟨uj, huj⟩ := S'.pt_surj sj (S'.X.affineCover.f j ≫ S'.c) (by rw [Category.assoc]; exact hsj.symm)
  have ht := tors_chart ok (S'.X.affineCover.f j) hw hsj huj
  have hs : s = e'.comp sj := specMap_injective₁₄ (by
    rw [spc, hsj, ← comp_structureMap_eq_of_pt_eq S' hu.symm, ← hx', Category.assoc]; rfl)
  subst hs
  obtain ⟨u₂, g, b⟩ := (ob k D _ T e').1 _ uj
  have e1 := S'.pt_bc sj e' uj u₂ g b
  have i1 : u.Iso u₂ := (S'.pt_iff _ _ _).1 (by rw [e1, huj, ← hu, ← hx', Category.assoc]; rfl)
  have h₂ : ∀ r, i.m • u₂.Q (Fin.castAdd (2 * D.g) r) = 0 := fun r => by
    let q := Fin.castAdd (2 * D.g) r
    have hh : spm e' ≫ 𝟙 _ = spm e' := Category.comp_id _
    have e2 : Obj.pu b.1 (𝟙 _) (spm e') (Category.id_comp _) (u₂.Q q) = Pt.res uj.X (spm e') hh (uj.Q q) :=
      Subtype.ext (by rw [Obj.pushforwardPoint_val, Pt.res_val]; exact b.2.2.2.2 q)
    have e3 : Obj.pu b.1 (𝟙 _) (spm e') (Category.id_comp _) (i.m • u₂.Q q) = 0 := by
      rw [map_nsmul, e2, ← map_nsmul, ht r, map_zero]
    exact (map_eq_zero_iff _ (Obj.pushforwardPoint_injective b.1 _ _ _)).1 e3
  have h : ∀ r, i.m • u.Q (Fin.castAdd (2 * D.g) r) = 0 := fun r => tors_iso i1 _ (h₂ r)
  refine ⟨h, ?_⟩
  rw [← hx', Category.assoc, ← Category.assoc (S'.X.affineCover.f j), ← e]
  exact haw2 T e' _ u h (by rw [← hu, ← hx', Category.assoc]; rfl)

end IwahoriModel.SG.HeckeLevelMaps.TorsionChartForget
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject HeckePointDescription)

theorem twUp (hSh : SG.ShEx) (hC : _root_.UniformisedCompactification.Cmp) (hA : IsogenyCorrespondence.AmbientSchemeExists) (hO : IsogenyCorrespondence.ObjAt) (cp : _root_.MiddleDegreeVanishing.HeckeCorrespondence.ClosedPointsClosure) :
    TwUp := by
  intro b i₀ dm M hM X₀ hlM
  have hlp := b.L.prime
  have hL : (b.L.l : b.O₀) ∈ maximalIdeal b.O₀ := b.ov.1
  have hmu : IsUnit (i₀.m : b.O₀) := TorsionChartForget.isUnit_natCast_of_not_dvd hlp hL X₀.hm
  have hMu : IsUnit (M : b.O₀) := TorsionChartForget.isUnit_natCast_of_not_dvd hlp hL hlM
  have hm' : ¬ b.L.l ∣ (i₀.full M hM).m := fun h => ((Nat.Prime.dvd_mul hlp).1 h).elim X₀.hm hlM
  have ok' : (i₀.full M hM).Ok b.s₀ := X₀.ok
  obtain ⟨S'⟩ := (hSh b.k b.D (i₀.full M hM) b.O₀ b.s₀ b.inj X₀.ok).1
  have hsm : Smooth X₀.S.f := SmoothOfRelativeDimension.smooth dm _
  obtain ⟨π, hfin, het, hsur, hk, hD⟩ := SG.HeckeLevelMaps.TorsionChartForget.forgetfulMap_finite_etale_surjective X₀.S S' X₀.ok hmu hMu hsm
  have hπf : π ≫ X₀.S.f = S'.f := hk.1
  have hsm' : SmoothOfRelativeDimension dm S'.f := by
    have h0 : SmoothOfRelativeDimension (0 + dm) (π ≫ X₀.S.f) := inferInstance
    rw [zero_add, hπf] at h0
    exact h0
  obtain ⟨l1, -⟩ := SG.HeckeLevelMaps.HeckeMapGenericPoints.locallyOfFiniteType_and_isSeparated S'
  have hqp : _root_.UnitaryShimuraModels.IsFiniteOverQuasiProjective S'.f := by
    obtain ⟨m, Mm, h, j, hf, hi, hq, e⟩ := S'.qp
    have := S'.cl
    have := hf
    exact ⟨m, Mm, S'.c ≫ h, j, inferInstance, hi, hq, by rw [Category.assoc, e]⟩
  obtain ⟨Xb, fb, j, hj, hproj, hjf⟩ := hC b.O₀ S'.X S'.f hqp l1
  let cx : IsogenyCorrespondence.Cx := ⟨b.k, b.D, i₀.full M hM, b.L, b.O₀, b.s₀, b.inj, ok', b.ov, X₀.hn, X₀.ht, hm', S', dm, Xb, fb,
    hproj, j, hjf⟩
  obtain ⟨A, a, sq⟩ := hA cx (AlgebraicClosure ℚ) b.𝒪 b.r b.rinj b.alg inferInstance b.nf
  obtain ⟨πA, sqA, ovA⟩ := TorsionChartForget.exists_isPullback_lift_base X₀.sq (by rw [hπf]; exact sq)
  obtain ⟨πs, sqs, ovs⟩ := TorsionChartForget.exists_isPullback_lift_base X₀.A.sqs (by rw [ovA]; exact A.sqs)
  have : IsFinite πA := MorphismProperty.of_isPullback (P := @IsFinite) sqA hfin
  have : Etale πA := MorphismProperty.of_isPullback (P := @Etale) sqA het
  have : IsFinite πs := MorphismProperty.of_isPullback (P := @IsFinite) sqs inferInstance
  have : Etale πs := MorphismProperty.of_isPullback (P := @Etale) sqs inferInstance
  have hobj : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (s : b.O₀ →+* T) (x : Sp T ⟶ S'.X)
      (u : NaiveModuliObject (i₀.full M hM) T) (u₀ : NaiveModuliObject i₀ T), x ≫ S'.c = S'.pt s u → (x ≫ π) ≫ X₀.S.c = X₀.S.pt s u₀ →
      ∃ θ : _root_.UnitaryShimuraModels.AbS.Hom u.X u₀.X, IsIso (_root_.UnitaryShimuraModels.AbS.Hom.m θ) ∧ _root_.UnitaryShimuraModels.IsOrderLinearHom u.ι u₀.ι θ ∧
        Mult (IsogenyCorrespondence.pcl u) (IsogenyCorrespondence.pcl u₀) θ 1 := by
    intro T _ _ _ s x u u₀ hx hx₀
    obtain ⟨h, hh⟩ := SG.HeckeLevelMaps.TorsionChartForget.forgetfulMap_pt_localRing X₀.ok hk.1 hD s x u hx
    have hid : specMapOfRingHom₂ (RingHom.id T) = 𝟙 _ := by
      show Spec.map (CommRingCat.ofHom (RingHom.id T)) = _
      rw [CommRingCat.ofHom_id, Spec.map_id]
    have e1 : X₀.cx.IsObjectAtPoint ((RingHom.id T).comp s) (specMapOfRingHom₂ (RingHom.id T) ≫ x ≫ π) (SG.HeckeLevelMaps.forget u h) := by
      show (specMapOfRingHom₂ (RingHom.id T) ≫ x ≫ π) ≫ X₀.S.c = _
      rw [hid, Category.id_comp, Category.assoc, RingHom.id_comp]
      exact hh
    obtain ⟨g, hg⟩ := ((hO X₀.cx).2.2.1 T T s (RingHom.id T) (x ≫ π) u₀ (SG.HeckeLevelMaps.forget u h) hx₀).1 e1
    obtain ⟨θ, hθ, hi, hl, hmt, -⟩ := (hO X₀.cx).2.2.2.2.2.1 T u₀ (SG.HeckeLevelMaps.forget u h) s g hg
    exact ⟨θ, hθ ▸ hi, hl, hmt⟩
  refine ⟨⟨ok', X₀.hn, X₀.ht, hm', S', Xb, fb, hproj, j, hjf, A, a, sq⟩, π, πA, πs, hk, hfin, het, hsur,
    fun T _ _ _ s x u u₀ hx hx₀ => hobj T s x u u₀ hx hx₀, sqA, ovA, sqs, ovs, fun U₀ hU₀ => ⟨?_, ?_⟩⟩
  · intro x u hxu
    let x' : X₀.A.Pts := ⟨x.1 ≫ πs, by rw [Category.assoc, ovs]; exact x.2⟩
    have hy : ((x.1 ≫ πs) ≫ X₀.A.i ≫ X₀.a) ≫ X₀.S.f = specMapOfRingHom₂ ((residue b.𝒪).comp b.r) := by
      have hx2 : x.1 ≫ πs ≫ X₀.A.fs = 𝟙 _ := by rw [ovs]; exact x.2
      simp only [Category.assoc]
      rw [X₀.sq.w, ← Category.assoc X₀.A.i, X₀.A.sqs.w]
      simp only [Category.assoc]
      rw [← Category.assoc πs, ← Category.assoc x.1, hx2, Category.id_comp]
      exact (SG.HeckeLevelMaps.HeckeMapGenericPoints.spc _ _).symm
    obtain ⟨u₀, hu₀⟩ := (hO X₀.cx).1 _ ((residue b.𝒪).comp b.r) ((x.1 ≫ πs) ≫ X₀.A.i ≫ X₀.a) hy
    have hx₀ : ((x.1 ≫ A.i ≫ a) ≫ π) ≫ X₀.S.c = X₀.S.pt ((residue b.𝒪).comp b.r) u₀ := by
      have e : (x.1 ≫ A.i ≫ a) ≫ π = (x.1 ≫ πs) ≫ X₀.A.i ≫ X₀.a := by
        simp only [Category.assoc]
        rw [sqA.w, ← Category.assoc A.i, sqs.w, Category.assoc]
      rw [e]
      exact hu₀
    obtain ⟨θ, hi, -, -⟩ := hobj _ _ (x.1 ≫ A.i ≫ a) u u₀ hxu hx₀
    rw [TorsionChartForget.card_iso θ hi]
    exact hU₀ x' u₀ hu₀
  · intro H U hU hne
    have : IsAlgClosed (ResidueField b.𝒪) := b.tr.cl'
    obtain ⟨x₀, ⟨y, hyU, hy⟩, hx₀⟩ := H (πs.base '' U) (TorsionChartForget.clopen_im πs U hU) (hne.image _)
    have := SmoothOfRelativeDimension.smooth dm A.f
    have : LocallyOfFiniteType A.fs :=
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) A.sqs inferInstance
    obtain ⟨z, hz⟩ := TorsionChartForget.ex_pt cp A.fs (U ∩ (πs ⁻¹ᵁ U₀ : Set A.Xs)) (hU.2.inter (πs ⁻¹ᵁ U₀).isOpen)
      ⟨y, hyU, by show πs.base y ∈ U₀; rw [hy]; exact hx₀⟩
    exact ⟨z, hz.1, hz.2⟩

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel
namespace IsogenyChartGluing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HomBaseChange)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence

theorem isUnit_natCast_of_not_dvd₄ {O : Type} [CommRing O] [IsLocalRing O] {l M : ℕ} (hl : l.Prime) (hm : (l : O) ∈ maximalIdeal O)
    (h : ¬ l ∣ M) : IsUnit (M : O) := by
  have hc : IsCoprime (l : ℤ) (M : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_or_dvd_of_prime hl M).resolve_right h)
  obtain ⟨u, v, e⟩ := hc.map (Int.castRingHom O)
  by_contra hu
  apply (maximalIdeal.isMaximal O).ne_top
  rw [Ideal.eq_top_iff_one, ← e]
  simp only [eq_intCast, Int.cast_natCast]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).2 hu))

theorem not_dvd_of_isUnit_natCast {O : Type} [CommRing O] [IsLocalRing O] {l n : ℕ} (hm : (l : O) ∈ maximalIdeal O)
    (h : IsUnit (n : O)) : ¬ l ∣ n := by
  rintro ⟨c, rfl⟩
  rw [Nat.cast_mul] at h
  exact (mem_maximalIdeal _).1 (Ideal.mul_mem_right _ _ hm) h

section bc
variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B} {g₁ g₂ g₃ : ℕ} {X : AbS A g₁} {Y : AbS A g₂}
  {Z : AbS A g₃} {X' : AbS B g₁} {Y' : AbS B g₂} {Z' : AbS B g₃} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A}
  {gZ : Z'.A ⟶ Z.A}

theorem baseChange_hom_unique₃ (bh : HomBaseChange) (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) {f : Hom X Y} {f₁ f₂ : Hom X' Y'}
    (h₁ : Hom.m f₁ ≫ gY = gX ≫ Hom.m f) (h₂ : Hom.m f₂ ≫ gY = gX ≫ Hom.m f) : f₁ = f₂ := by
  obtain ⟨β, hβ⟩ := bh A B σ g₁ g₂ X X' gX Y Y' gY hX hY
  exact ((hβ f).2 f₁ h₁).trans ((hβ f).2 f₂ h₂).symm

theorem exists_baseChange_hom₂ (bh : HomBaseChange) (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) (f : Hom X Y) :
    ∃ f' : Hom X' Y', Hom.m f' ≫ gY = gX ≫ Hom.m f := by
  obtain ⟨β, hβ⟩ := bh A B σ g₁ g₂ X X' gX Y Y' gY hX hY
  exact ⟨β f, (hβ f).1⟩

theorem baseChange_hom_comp₂ {f : Hom X Y} {h : Hom Y Z} {f' : Hom X' Y'} {h' : Hom Y' Z'} (e₁ : Hom.m f' ≫ gY = gX ≫ Hom.m f)
    (e₂ : Hom.m h' ≫ gZ = gY ≫ Hom.m h) : Hom.m (Hom.comp h' f') ≫ gZ = gX ≫ Hom.m (Hom.comp h f) := by
  simp only [Hom.comp_m, Category.assoc, e₂, reassoc_of% e₁]

theorem baseChange_hom_trans {C : Type} [CommRing C] {X'' : AbS C g₁} {Y'' : AbS C g₂} {hX : X''.A ⟶ X'.A}
    {hY : Y''.A ⟶ Y'.A} {f : Hom X Y} {f' : Hom X' Y'} {f'' : Hom X'' Y''} (e₁ : Hom.m f' ≫ gY = gX ≫ Hom.m f)
    (e₂ : Hom.m f'' ≫ hY = hX ≫ Hom.m f') : Hom.m f'' ≫ hY ≫ gY = (hX ≫ gX) ≫ Hom.m f := by
  rw [reassoc_of% e₂, e₁, Category.assoc]
end bc

variable {k : Type} [Field k] [NumberField k] {D : Dat k}

section nbc
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {σ : A →+* B} {i₁ i₂ : Lev D}

theorem oLin_baseChange (bh : HomBaseChange) {u : NaiveModuliObject i₁ A} {u' : NaiveModuliObject i₂ A} {v : NaiveModuliObject i₁ B} {v' : NaiveModuliObject i₂ B} {g g'}
    (hg : IsBaseChangeUpToLocallyTrivial σ u v g) (hg' : IsBaseChangeUpToLocallyTrivial σ u' v' g') {f : Hom u.X u'.X} {f' : Hom v.X v'.X}
    (e : Hom.m f' ≫ g' = g ≫ Hom.m f) (h : IsOrderLinearHom u.ι u'.ι f) : IsOrderLinearHom v.ι v'.ι f' := fun c =>
  baseChange_hom_unique₃ bh hg.1 hg'.1 (baseChange_hom_comp₂ (hg.2.1 c) e) ((baseChange_hom_comp₂ e (hg'.2.1 c)).trans (by rw [h c]))

theorem comp_eq_nsmul_id_baseChange (bh : HomBaseChange) {u : NaiveModuliObject i₁ A} {u' : NaiveModuliObject i₂ A} {v : NaiveModuliObject i₁ B} {v' : NaiveModuliObject i₂ B} {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A}
    (hg : IsBaseChangeUpToLocallyTrivial σ u v g) {f : Hom u.X u'.X} {f' : Hom v.X v'.X} {h : Hom u'.X u.X}
    {h' : Hom v'.X v.X} (e : Hom.m f' ≫ g' = g ≫ Hom.m f) (e' : Hom.m h' ≫ g = g' ≫ Hom.m h) {n : ℕ}
    (c : Hom.comp h f = n • Hom.id _) : Hom.comp h' f' = n • Hom.id _ :=
  baseChange_hom_unique₃ bh hg.1 hg.1 (baseChange_hom_comp₂ e e') ((ClosedIsogenyConditions.baseChange_nsmul_id hg.1 n).trans (by rw [c]))

theorem exists_nbc_factor (ob : ObjectBaseChange₂) {τ : B →+* C} {u : NaiveModuliObject i₁ A} {v : NaiveModuliObject i₁ B} {x : NaiveModuliObject i₁ C} {gβ g}
    (hβ : IsBaseChangeUpToLocallyTrivial σ u v gβ) (h : IsBaseChangeUpToLocallyTrivial (τ.comp σ) u x g) : ∃ h', IsBaseChangeUpToLocallyTrivial τ v x h' ∧ h' ≫ gβ = g := by
  obtain ⟨y, h₀, b₀⟩ := (ob k D B C τ).1 i₁ v
  have n₀ := LevelIsoBaseChangeTransport.objBaseChange_of_baseChange b₀
  obtain ⟨c, hc, ec⟩ := LevelIsoBaseChangeTransport.objBaseChange_unique h (LevelIsoBaseChangeTransport.objBaseChange_comp hβ n₀)
  have := LevelIsoBaseChangeTransport.objBaseChange_comp n₀ hc
  rw [RingHom.id_comp] at this
  exact ⟨_, this, by rw [Category.assoc]; exact ec⟩
end nbc

def IsogenyClauseCharZero {R : Type} [CommRing R] (s₀ : 𝓞 k →+* R) {i₁ i₂ : Lev D} {A : Type} [CommRing A] (s : R →+* A) (δ : D.G)
    (m : ℕ) (u : NaiveModuliObject i₁ A) (u' : NaiveModuliObject i₂ A) (φ : Hom u.X u'.X) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : A →+* Ω) (v : NaiveModuliObject i₁ Ω) (v' : NaiveModuliObject i₂ Ω)
    (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φΩ : Hom v.X v'.X) (p p' : InfiniteLevelPoint D ((σ.comp s).comp s₀))
    (θ : Hom p.X v.X) (θ' : Hom p'.X v'.X), Function.Injective (σ.comp s) → u.IsNaiveObjectBaseChange σ v g → u'.IsNaiveObjectBaseChange σ v' g' →
    Hom.m φΩ ≫ g' = g ≫ Hom.m φ →
    Rel δ p p' → IwahoriModel.SG.IsLevelImageBy i₁ p v θ → IwahoriModel.SG.IsLevelImageBy i₂ p' v' θ' →
    ∀ y, Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y))

section
variable {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm} {w : b.D.I} {j : ℕ}

structure ChartA (J' : HeckeCorrespondenceScheme X'.cx w j) (a : X'.S.X ⟶ X.S.X) (δ : b.D.G) (A : Type) [CommRing A] (w₀ : Sp A ⟶ J'.C) :
    Type 1 where
  s : b.O₀ →+* A
  hs : spm s = w₀ ≫ J'.c₂ ≫ X'.S.f
  u' : NaiveModuliObject i' A
  u₁' : NaiveModuliObject i' A
  u : NaiveModuliObject i A
  u₁ : NaiveModuliObject i A
  a' : X'.cx.IsObjectAtPoint s (w₀ ≫ J'.c₂) u'
  a₁' : X'.cx.IsObjectAtPoint s (w₀ ≫ J'.c₁) u₁'
  au : X.cx.IsObjectAtPoint s (w₀ ≫ J'.c₂ ≫ a) u
  au₁ : X.cx.IsObjectAtPoint s (w₀ ≫ J'.c₁ ≫ a) u₁
  φ' : Hom u'.X u₁'.X
  rep : J'.Rep s w₀ u' u₁' φ'
  n : ℕ
  m : ℕ
  hn : ¬ b.L.l ∣ n
  pos : 0 < n
  ψ : Hom u'.X u.X
  χ : Hom u.X u'.X
  ψ₁ : Hom u₁'.X u₁.X
  χ₁ : Hom u₁.X u₁'.X
  lψ : IsOrderLinearHom u'.ι u.ι ψ
  lψ₁ : IsOrderLinearHom u₁'.ι u₁.ι ψ₁
  cψ : Hom.comp χ ψ = n • Hom.id _
  cψ₁ : Hom.comp χ₁ ψ₁ = n • Hom.id _
  gψ : IsogenyClauseCharZero b.s₀ s δ m u' u ψ
  gψ₁ : IsogenyClauseCharZero b.s₀ s δ m u₁' u₁ ψ₁

end

end IsogenyChartGluing
namespace IsogenyChartGluing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HomBaseChange)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence

section
variable {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm} {w : b.D.I} {j : ℕ}
  {J' : HeckeCorrespondenceScheme X'.cx w j} {J : HeckeCorrespondenceScheme X.cx w j} {a : X'.S.X ⟶ X.S.X} {δ : b.D.G} {A : Type} [CommRing A] {w₀ : Sp A ⟶ J'.C}

theorem specMap_comp_three_rings {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] (f : R₁ →+* R₂) (g : R₂ →+* R₃) :
    spm (g.comp f) = spm g ≫ spm f := DvrValuativeLifting.specMap_comp_eq₃ f g

theorem obj_B (hO : ObjAt) (ob : ObjectBaseChange₂) {B : Type} [CommRing B] (β : A →+* B) {c : Cx} {s : c.O₀ →+* A}
    {x : Sp A ⟶ c.S.X} {u : NaiveModuliObject c.i A} (hu : c.IsObjectAtPoint s x u) :
    ∃ (v : NaiveModuliObject c.i B) (g : v.X.A ⟶ u.X.A), IsBaseChangeUpToLocallyTrivial β u v g ∧ c.IsObjectAtPoint (β.comp s) (spm β ≫ x) v := by
  obtain ⟨v, g, hg⟩ := (ob _ c.D A B β).1 c.i u
  have h := LevelIsoBaseChangeTransport.objBaseChange_of_baseChange hg
  exact ⟨v, g, h, ((hO c).2.2.1 A B s β x u v hu).2 ⟨g, h⟩⟩

def Crit (C : ChartA J' a δ A w₀) {B : Type} [CommRing B] (β : A →+* B) (y₀ : Sp B ⟶ J.C) (I : Ideal B) : Prop :=
  y₀ ≫ J.c₂ = spm β ≫ w₀ ≫ J'.c₂ ≫ a ∧ y₀ ≫ J.c₁ = spm β ≫ w₀ ≫ J'.c₁ ≫ a ∧ ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (σ : B →+* T) (v' v₁' : NaiveModuliObject i' T) (v v₁ : NaiveModuliObject i T)
      (g' : v'.X.A ⟶ C.u'.X.A) (g₁' : v₁'.X.A ⟶ C.u₁'.X.A) (g : v.X.A ⟶ C.u.X.A) (g₁ : v₁.X.A ⟶ C.u₁.X.A)
      (ψ'' : Hom v'.X v.X) (ψ₁'' : Hom v₁'.X v₁.X) (φ'' : Hom v'.X v₁'.X) (φs : Hom v.X v₁.X),
      IsBaseChangeUpToLocallyTrivial (σ.comp β) C.u' v' g' → IsBaseChangeUpToLocallyTrivial (σ.comp β) C.u₁' v₁' g₁' → IsBaseChangeUpToLocallyTrivial (σ.comp β) C.u v g →
      IsBaseChangeUpToLocallyTrivial (σ.comp β) C.u₁ v₁ g₁ → Hom.m ψ'' ≫ g = g' ≫ Hom.m C.ψ → Hom.m ψ₁'' ≫ g₁ = g₁' ≫ Hom.m C.ψ₁ →
      Hom.m φ'' ≫ g₁' = g' ≫ Hom.m C.φ' → J.Rep ((σ.comp β).comp C.s) (spm σ ≫ y₀) v v₁ φs →
      (Hom.comp ψ₁'' φ'' = Hom.comp φs ψ'' ↔ I ≤ RingHom.ker σ)

theorem ideal_ex (hK : KillsKernelIsClosed) (hO : ObjAt) (bh : HomBaseChange) (ob : ObjectBaseChange₂) (C : ChartA J' a δ A w₀) {B : Type} [CommRing B]
    [IsNoetherianRing B] (β : A →+* B) (y₀ : Sp B ⟶ J.C) (l₂ : y₀ ≫ J.c₂ = spm β ≫ w₀ ≫ J'.c₂ ≫ a)
    (l₁ : y₀ ≫ J.c₁ = spm β ≫ w₀ ≫ J'.c₁ ≫ a) : ∃ I : Ideal B, Crit C β y₀ I := by
  obtain ⟨u'B, e', n', -⟩ := obj_B hO ob β C.a'
  obtain ⟨u₁'B, e₁', n₁', -⟩ := obj_B hO ob β C.a₁'
  obtain ⟨uB, e, n, A₂⟩ := obj_B hO ob β C.au
  obtain ⟨u₁B, e₁, n₁, A₁⟩ := obj_B hO ob β C.au₁
  obtain ⟨ψB, hψB⟩ := exists_baseChange_hom₂ bh n'.1 n.1 C.ψ
  obtain ⟨ψ₁B, hψ₁B⟩ := exists_baseChange_hom₂ bh n₁'.1 n₁.1 C.ψ₁
  obtain ⟨φ'B, hφ'B⟩ := exists_baseChange_hom₂ bh n'.1 n₁'.1 C.φ'
  obtain ⟨φB, rB⟩ := J.ex (β.comp C.s) y₀ uB u₁B (by have := A₂; simp only [Cx.IsObjectAtPoint, Category.assoc] at this ⊢; rw [reassoc_of% l₂]; exact this)
    (by have := A₁; simp only [Cx.IsObjectAtPoint, Category.assoc] at this ⊢; rw [reassoc_of% l₁]; exact this)
  obtain ⟨I, hI⟩ := (hK B b.D.g u'B.X u'B.X u₁B.X 0 (Hom.comp ψ₁B φ'B - Hom.comp φB ψB)).2.1 u'B.u.pol u₁B.u.pol
    u'B.u.pol_isInvertible u₁B.u.pol_isInvertible u'B.u.pol_veryAmple u₁B.u.pol_veryAmple
  refine ⟨I, l₂, l₁, fun T _ _ σ v' v₁' v v₁ g' g₁' g g₁ ψ'' ψ₁'' φ'' φs h' h₁' h h₁ eψ eψ₁ eφ' rs => ?_⟩
  obtain ⟨k', m', f'⟩ := exists_nbc_factor ob n' h'
  obtain ⟨k₁', m₁', f₁'⟩ := exists_nbc_factor ob n₁' h₁'
  obtain ⟨k, m, f⟩ := exists_nbc_factor ob n h
  obtain ⟨k₁, m₁, f₁⟩ := exists_nbc_factor ob n₁ h₁
  obtain ⟨ψT, hψT⟩ := exists_baseChange_hom₂ bh m'.1 m.1 ψB
  obtain ⟨ψ₁T, hψ₁T⟩ := exists_baseChange_hom₂ bh m₁'.1 m₁.1 ψ₁B
  obtain ⟨φ'T, hφ'T⟩ := exists_baseChange_hom₂ bh m'.1 m₁'.1 φ'B
  obtain ⟨φT, hφT⟩ := exists_baseChange_hom₂ bh m.1 m₁.1 φB
  have r₁ : ψ'' = ψT := baseChange_hom_unique₃ bh h'.1 h.1 eψ (by rw [← f, ← f', baseChange_hom_trans hψB hψT])
  have r₂ : ψ₁'' = ψ₁T := baseChange_hom_unique₃ bh h₁'.1 h₁.1 eψ₁ (by rw [← f₁, ← f₁', baseChange_hom_trans hψ₁B hψ₁T])
  have r₃ : φ'' = φ'T := baseChange_hom_unique₃ bh h'.1 h₁'.1 eφ' (by rw [← f₁', ← f', baseChange_hom_trans hφ'B hφ'T])
  have rT := J.bc σ v v₁ φT k k₁ rB m m₁ hφT
  rw [← RingHom.comp_assoc] at rT
  have r₄ : φs = φT := (J.eq_iff rs rT).1 rfl
  subst r₁ r₂ r₃ r₄
  rw [← sub_eq_zero]
  exact hI T σ v'.X v₁.X k' k₁ _ m'.1 m₁.1
    (ClosedIsogenyConditions.baseChange_hom_sub m'.1 m₁.1 (baseChange_hom_comp₂ hφ'T hψ₁T) (baseChange_hom_comp₂ hψT hφT))
end

end IsogenyChartGluing
end IwahoriModel
end
end
