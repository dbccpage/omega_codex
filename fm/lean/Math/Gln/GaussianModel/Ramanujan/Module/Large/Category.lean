import Gln.GaussianModel.Ramanujan.Module.Large.Hypercohomology

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Pairing
open Serre (Within IsoMod)

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r) (R : Type) [Ring R] [BigLength R]

def null : ObjectProperty (GradedHomotopyCategory 𝒜 R) := fun E => ∀ a j, elen ((𝔸.H R a j).obj E) = 0

instance : (𝔸.null R).IsClosedUnderIsomorphisms := ⟨fun e h a j => (objectLength_congr (Functor.mapIso _ e.symm)).trans (h a j)⟩

instance : (𝔸.null R).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, fun _ _ => elength_zero (Functor.map_isZero _ (isZero_zero _))⟩
  isStableUnderShiftBy n := ⟨fun E h a j => (objectLength_congr ((𝔸.HShift R a n j).app E)).trans (h a _)⟩
  toIsTriangulatedClosed₂ := .mk' fun _ t h h' a j => (BigLength.null R).prop_X₂_of_exact ((𝔸.H R a j).map_distinguished_exact _ t) (h a j) (h' a j)

def Large : Type 1 := (𝔸.null R).trW.Localization

instance : Category.{1} (𝔸.Large R) := inferInstanceAs (Category (𝔸.null R).trW.Localization)
instance : Preadditive (𝔸.Large R) := inferInstanceAs (Preadditive (𝔸.null R).trW.Localization)
instance : HasZeroObject (𝔸.Large R) := inferInstanceAs (HasZeroObject (𝔸.null R).trW.Localization)
instance : HasShift (𝔸.Large R) ℤ := inferInstanceAs (HasShift (𝔸.null R).trW.Localization ℤ)
instance (n : ℤ) : (shiftFunctor (𝔸.Large R) n).Additive := inferInstanceAs (shiftFunctor (𝔸.null R).trW.Localization n).Additive
instance : Pretriangulated (𝔸.Large R) := inferInstanceAs (Pretriangulated (𝔸.null R).trW.Localization)
instance : IsTriangulated (𝔸.Large R) := inferInstanceAs (IsTriangulated (𝔸.null R).trW.Localization)

def LargeLocalisation : GradedHomotopyCategory 𝒜 R ⥤ 𝔸.Large R := (𝔸.null R).trW.Q

instance : (𝔸.LargeLocalisation R).IsLocalization (𝔸.null R).trW := inferInstanceAs ((𝔸.null R).trW.Q.IsLocalization _)
instance : (𝔸.LargeLocalisation R).CommShift ℤ := inferInstanceAs ((𝔸.null R).trW.Q.CommShift ℤ)
instance : (𝔸.LargeLocalisation R).IsTriangulated := inferInstanceAs (𝔸.null R).trW.Q.IsTriangulated
instance : (𝔸.LargeLocalisation R).EssSurj := Localization.essSurj _ (𝔸.null R).trW
instance : (𝔸.LargeLocalisation R).mapArrow.EssSurj := Localization.essSurj_mapArrow _ (𝔸.null R).trW

abbrev Q : GradedComplex 𝒜 R ⥤ 𝔸.Large R := HomotopyCategory.quotient _ _ ⋙ 𝔸.LargeLocalisation R

abbrev of : GrMod 𝒜 (ModuleCat.{0} R) ⥤ 𝔸.Large R := HomologicalComplex.single _ (.up ℤ) 0 ⋙ 𝔸.Q R

variable (𝒜) in
def nullParts : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R)) := fun M => ∀ a, elen (M.obj a) = 0

instance : (nullParts 𝒜 R).IsSerreClass := isSerreClass_of_exact (fun a => elength_zero (GrMod.isZero_iff.1 (isZero_zero _) a))
  fun e h h' a => (BigLength.null R).prop_X₂_of_exact ((GrMod.exact_iff _).1 e a) (h a) (h' a)

def negligible : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R)) := fun M => ∀ i, faint 𝒜 R (𝔸.x i) M

instance : (𝔸.negligible R).IsSerreClass :=
  isSerreClass_of_exact (fun _ => ObjectProperty.prop_zero _) fun e h h' i => ObjectProperty.prop_X₂_of_exact _ e (h i) (h' i)

variable {𝔸 R} {K L : GradedComplex 𝒜 R} {M N : GrMod 𝒜 (ModuleCat.{0} R)}

namespace Form
variable (y : Form 𝒜)

theorem faint_iff : faint 𝒜 R y.x M ↔ ∀ a, moduleLength R (M.obj a ⧸ ⨆ n : ℕ, (M.act a (n • y.g + a) (y.x ^ n)).hom.ker) = 0 := by
  let f a := (tors R (Tot M) y.x).mkQ ∘ₗ Tot.of M a
  have k a m : m ∈ (f a).ker ↔ ∃ n : ℕ, m ∈ (M.act a (n • y.g + a) (y.x ^ n)).hom.ker :=
    (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun n => by rw [Tot.smul_of M (y.pow_mem n rfl) rfl]; simp)
  have e a : ⨆ n : ℕ, (M.act a (n • y.g + a) (y.x ^ n)).hom.ker = (f a).ker :=
    le_antisymm (iSup_le fun n m h => (k a m).2 ⟨n, h⟩) fun m h => ((k a m).1 h).elim fun n e => by apply Submodule.mem_iSup_of_mem n; exact e
  refine .trans ?_ (forall_congr' fun a => by rw [e, moduleLength_congr (f a).quotKerEquivRange])
  refine ⟨fun h a => nonpos_iff_eq_zero.1 ((moduleLength_submodule_le _).trans h.le), fun h => nonpos_iff_eq_zero.1 ?_⟩
  refine moduleLength_top.ge.trans ((moduleLength_mono ?_).trans ((moduleLength_iSup_le _).trans (ENNReal.tsum_eq_zero.2 h).le))
  refine (Submodule.mkQ_surjective _).forall.2 fun t _ => ?_
  induction t using Tot.induction with
  | of a m => exact Submodule.mem_iSup_of_mem a ⟨m, rfl⟩
  | add _ _ a b => exact add_mem (a trivial) (b trivial)

theorem faint_of_null (h : nullParts 𝒜 R M) : faint 𝒜 R y.x M := y.faint_iff.2 fun a => nonpos_iff_eq_zero.1 ((moduleLength_quotient_le _).trans (h a).le)

theorem null_away (h : faint 𝒜 R y.x M) : nullParts 𝒜 R ((y.away R).obj M) := fun a =>
  have : faint 𝒜 R y.x ((y.away R).obj M) := ObjectProperty.prop_X₂_of_exact _ (ShortComplex.exact_cokernel (y.toAway M)) h
    (.of_torsion (nilp_iff.1 (y.isoModSerre_toAway M).2))
  nonpos_iff_eq_zero.1 <| this.le.trans' <| moduleLength_le_of_injective ((tors R _ y.x).mkQ ∘ₗ Tot.of _ a) <| (injective_iff_map_eq_zero _).2 fun _ e =>
    have ⟨n, e⟩ := (Submodule.Quotient.mk_eq_zero (tors R _ y.x)).1 e
    (Tot.of_eq_zero _).1 ((y.inverts_away M).eq_zero y.mem n e)

end Form

theorem negligible_iff : 𝔸.negligible R M ↔ ∀ i a, moduleLength R (M.obj a ⧸ ⨆ n : ℕ, (M.act a (n • 𝔸.h + a) (𝔸.x i ^ n)).hom.ker) = 0 :=
  forall_congr' fun i => (𝔸.form i).faint_iff

theorem negligible_of_torsion (h : 𝔸.torsion R M) : 𝔸.negligible R M := fun i => .of_torsion (nilp_iff.1 (h i))

theorem negligible_of_null (h : ∀ a, elen (M.obj a) = 0) : 𝔸.negligible R M := fun i => (𝔸.form i).faint_of_null h

theorem Form.faint_of_imageLength (y : Form 𝒜) (h : ∀ a, ∃ n : ℕ, erank (M.act a (n • y.g + a) (y.x ^ n)) = 0) : faint 𝒜 R y.x M := y.faint_iff.2 fun a =>
  have ⟨n, e⟩ := h a
  nonpos_iff_eq_zero.1 <| e.le.trans' <| moduleLength_quotient_le_of_ker (LinearMap.rangeRestrict _) fun _ z => Submodule.mem_iSup_of_mem n congr($z.1)

theorem negligible_of_imageLength (h : ∀ i a, ∃ n : ℕ, erank (M.act a (n • 𝔸.h + a) (𝔸.x i ^ n)) = 0) : 𝔸.negligible R M :=
  fun i => (𝔸.form i).faint_of_imageLength (h i)

theorem Large.exists_Q (E : 𝔸.Large R) : ∃ K, (𝔸.Q R).obj K = E := ⟨E.as.obj.as, rfl⟩

theorem isZero_Qh_iff {E : GradedHomotopyCategory 𝒜 R} : IsZero ((𝔸.LargeLocalisation R).obj E) ↔ 𝔸.null R E := by
  refine ⟨fun h a j => ?_, fun h => ?_⟩
  · obtain ⟨F, s, ⟨Z, g, _, t, z⟩, e⟩ := (MorphismProperty.map_eq_iff_precomp (𝔸.LargeLocalisation R) (𝔸.null R).trW (𝟙 E) 0).1 (h.eq_of_src ..)
    obtain rfl : s = 0 := by simpa using e
    have : Mono ((𝔸.H R a j).map g) := ((𝔸.H R a j).map_distinguished_exact _ t).mono_g ((𝔸.H R a j).map_zero ..)
    exact (BigLength.null R).prop_of_mono ((𝔸.H R a j).map g) (z a j)
  · have t := IsTri.zero_id (isZero_zero _) E
    exact (t.map (𝔸.LargeLocalisation R)).isIso_left.1 (Localization.inverts _ _ _ ((t.trW_iff (𝔸.null R)).2 h))

theorem objectLength_HC_eq_zero_of_negligible (a) {j : ℤ} (h : ∀ k, j - r ≤ k → k ≤ j → 𝔸.negligible R (K.homology k)) : elen ((𝔸.ComplexHypercohomology R a j).obj K) = 0 :=
  (objectLength_congr (𝔸.cechIso ..)).trans <|
    𝔸.prop_cech (nullParts 𝒜 R) (fun y _ h => y.null_away (y.faint_of_null h)) (fun i m l l' => Form.null_away _ (h m l l' i)) a

theorem negligible_cech {j} : 𝔸.negligible R (((𝔸.cech R).obj K).homology j) ↔ 𝔸.negligible R (K.homology j) := by
  have := (Serre.isIso_q (𝔸.negligible R) _).2 ((𝔸.isoMod_toCech K j).imp negligible_of_torsion negligible_of_torsion)
  simp only [← Serre.isZero_q (𝔸.negligible R)]
  exact (@asIso _ _ _ _ _ this).symm.isZero_iff

theorem isZero_Q_iff : IsZero ((𝔸.Q R).obj K) ↔ ∀ j, 𝔸.negligible R (K.homology j) := isZero_Qh_iff.trans
  ⟨fun h j => negligible_cech.1 (negligible_of_null fun a => (objectLength_congr (𝔸.cechIso K a j).symm).trans (h a j)),
    fun h a _ => objectLength_HC_eq_zero_of_negligible a fun _ _ _ => h _⟩

theorem isZero_Q (h : ∀ n, 𝔸.negligible R (K.X n)) : IsZero ((𝔸.Q R).obj K) := isZero_Q_iff.2 (Serre.within_of_terms h)

theorem isZero_of_iff : IsZero ((𝔸.of R).obj M) ↔ 𝔸.negligible R M := by
  rw [← (𝔸.negligible R).prop_iff_of_iso (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M)]
  refine isZero_Q_iff.trans ⟨(· 0), fun h j => ?_⟩
  obtain rfl | n := eq_or_ne j 0
  exacts [h, ObjectProperty.prop_of_isZero _ (HomologicalComplex.isZero_single_obj_homology _ _ M j n)]

variable (𝔸) in
theorem isTri_cone (f : K ⟶ L) : IsTri ((𝔸.Q R).map f) ((𝔸.Q R).map (CochainComplex.mappingCone.inr f)) :=
  (isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished f)).map (𝔸.LargeLocalisation R)

theorem isIso_Q_iff (f : K ⟶ L) : IsIso ((𝔸.Q R).map f) ↔ ∀ j, (𝔸.negligible R).isoModSerre (HomologicalComplex.homologyMap f j) :=
  (𝔸.isTri_cone f).isIso_left.trans (isZero_Q_iff.trans (Serre.isoMod_iff_cone f).symm)

theorem isIso_Q (f : K ⟶ L) (h : ∀ n, (𝔸.negligible R).isoModSerre (f.f n)) : IsIso ((𝔸.Q R).map f) := (isIso_Q_iff f).2 (Serre.isoMod_of_terms h)

theorem isIso_of_iff (f : M ⟶ N) : IsIso ((𝔸.of R).map f) ↔ (𝔸.negligible R).isoModSerre f := by
  refine ((isIso_Q_iff _).trans ⟨(· 0), fun h j => ?_⟩).trans
    ((𝔸.negligible R).isoModSerre.arrow_mk_iso_iff (Arrow.isoOfNatIso (HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0) (.mk f)))
  obtain rfl | n := eq_or_ne j 0
  · exact h
  · have z (M : GrMod 𝒜 (ModuleCat.{0} R)) := HomologicalComplex.isZero_single_obj_homology (.up ℤ) _ M j n
    exact ObjectProperty.isomorphisms_le_isoModSerre _ _ ((z M).isIso (z N) _)

instance (f : K ⟶ L) [h : QuasiIso f] : IsIso ((𝔸.Q R).map f) := 
  (isIso_Q_iff f).2 fun j => ObjectProperty.isomorphisms_le_isoModSerre _ _ ((quasiIsoAt_iff_isIso_homologyMap f j).1 (h.quasiIsoAt j))

instance : IsIso ((𝔸.Q R).map ((𝔸.toCech R).app K)) :=
  (isIso_Q_iff _).2 fun j => (𝔸.isoMod_toCech K j).imp negligible_of_torsion negligible_of_torsion

theorem exists_left_fraction (f : (𝔸.Q R).obj K ⟶ (𝔸.Q R).obj L) :
    ∃ (P : GradedComplex 𝒜 R) (u : K ⟶ P) (s : L ⟶ P), IsIso ((𝔸.Q R).map s) ∧ f ≫ (𝔸.Q R).map s = (𝔸.Q R).map u ∧ ∀ a, 𝔸.Saturated P a := by
  obtain ⟨@⟨⟨P⟩, ⟨u : K ⟶ P⟩, ⟨s : L ⟶ P⟩, h⟩, e⟩ := Localization.exists_leftFraction (𝔸.LargeLocalisation R) (𝔸.null R).trW f
  have i : IsIso ((𝔸.Q R).map s) := Localization.inverts (𝔸.LargeLocalisation R) _ _ h
  replace e : f ≫ (𝔸.Q R).map s = (𝔸.Q R).map u := (IsIso.eq_comp_inv _).1 e
  exact ⟨_, u ≫ (𝔸.toCech R).app P, s ≫ (𝔸.toCech R).app P, by rw [Functor.map_comp]; infer_instance,
    by rw [Functor.map_comp, Functor.map_comp, ← e, Category.assoc], 𝔸.saturated_cech P⟩

theorem exists_right_fraction (f : (𝔸.Q R).obj K ⟶ (𝔸.Q R).obj L) :
    ∃ (P : GradedComplex 𝒜 R) (u : P ⟶ L) (s : P ⟶ K), IsIso ((𝔸.Q R).map s) ∧ (𝔸.Q R).map s ≫ f = (𝔸.Q R).map u := by
  obtain ⟨@⟨⟨P⟩, ⟨s : P ⟶ K⟩, h, ⟨u : P ⟶ L⟩⟩, e⟩ := Localization.exists_rightFraction (𝔸.LargeLocalisation R) (𝔸.null R).trW f
  have i : IsIso ((𝔸.Q R).map s) := Localization.inverts (𝔸.LargeLocalisation R) _ _ h
  exact ⟨P, u, s, i, (IsIso.eq_inv_comp _).1 e⟩

variable (𝔸)
open CochainComplex.mappingCone

theorem isTri_of_desc {S : ShortComplex (GradedComplex 𝒜 R)} (h : IsIso ((𝔸.Q R).map (descShortComplex S))) : IsTri ((𝔸.Q R).map S.f) ((𝔸.Q R).map S.g) := by
  rw [← inr_descShortComplex S, Functor.map_comp]; exact (𝔸.isTri_cone S.f).comp_iso _

theorem isTri_Q {S : ShortComplex (GradedComplex 𝒜 R)} (h : S.ShortExact) : IsTri ((𝔸.Q R).map S.f) ((𝔸.Q R).map S.g) :=
  have := quasiIso_descShortComplex h; 𝔸.isTri_of_desc inferInstance

theorem isTri_of {S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : S.ShortExact) : IsTri ((𝔸.of R).map S.f) ((𝔸.of R).map S.g) :=
  𝔸.isTri_Q (h.map_of_exact (HomologicalComplex.single _ (.up ℤ) 0))

structure Short (S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))) : Prop where
  left : 𝔸.negligible R (kernel S.f)
  middle : 𝔸.negligible R S.homology
  right : 𝔸.negligible R (cokernel S.g)

variable {𝔸} in
theorem Short.shortExact {S} (h : 𝔸.Short S) : (S.map (Serre.q (𝔸.negligible R))).ShortExact :=
  .mk' ((ShortComplex.exact_iff_isZero_homology _).2 (((Serre.isZero_q _).2 h.middle).of_iso (S.mapHomologyIso _)))
    ((ObjectProperty.SerreClassLocalization.mono_map_iff (Serre.q (𝔸.negligible R)) (𝔸.negligible R) S.f).2 h.left)
    ((ObjectProperty.SerreClassLocalization.epi_map_iff (Serre.q (𝔸.negligible R)) (𝔸.negligible R) S.g).2 h.right)

theorem isTri_of_quot {S : ShortComplex (GradedComplex 𝒜 R)} (h : ∀ n, ((S.map (HomologicalComplex.eval _ _ n)).map (Serre.q (𝔸.negligible R))).ShortExact) :
    IsTri ((𝔸.Q R).map S.f) ((𝔸.Q R).map S.g) := 𝔸.isTri_of_desc <| (isIso_Q_iff _).2 fun j => by
  have := quasiIso_descShortComplex (HomologicalComplex.shortExact_of_degreewise_shortExact (S.map ((Serre.q (𝔸.negligible R)).mapHomologicalComplex _)) h)
  refine (Serre.isIso_q ..).1 ((NatIso.isIso_map_iff (Serre.homologyIso (Serre.q (𝔸.negligible R)) j) _).1 ?_)
  rw [Functor.comp_map, ← mapHomologicalComplexIso_hom_descShortComplex]
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ j))

theorem isTri_Q_of_short {S : ShortComplex (GradedComplex 𝒜 R)} (h : ∀ n, 𝔸.Short (S.map (HomologicalComplex.eval _ _ n))) :
    IsTri ((𝔸.Q R).map S.f) ((𝔸.Q R).map S.g) := 𝔸.isTri_of_quot fun n => (h n).shortExact

theorem isTri_of_short {S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : 𝔸.Short S) : IsTri ((𝔸.of R).map S.f) ((𝔸.of R).map S.g) := by
  refine 𝔸.isTri_of_quot (S := S.map (HomologicalComplex.single _ (.up ℤ) 0)) fun n => ?_
  obtain rfl | k := eq_or_ne n 0
  · exact ShortComplex.shortExact_of_iso ((Serre.q _).mapShortComplex.mapIso (S.mapNatIso (HomologicalComplex.singleCompEvalIsoSelf _ (.up ℤ) 0).symm)) h.shortExact
  · have z (M : GrMod 𝒜 (ModuleCat.{0} R)) := (Serre.q (𝔸.negligible R)).map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) _ M n k)
    exact .mk' (ShortComplex.exact_of_isZero_X₂ _ (z _)) ((z _).mono _) ((z _).epi _)

end RamanujanBound.Axes
