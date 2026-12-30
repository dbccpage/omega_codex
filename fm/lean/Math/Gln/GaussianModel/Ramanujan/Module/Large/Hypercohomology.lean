import Gln.GaussianModel.Ramanujan.Module.Large.Cech
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Orthogonal

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Serre DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r) (R : Type) [Ring R]

variable (𝒜) in
abbrev GrD := DerivedCategory (GrMod 𝒜 (ModuleCat.{0} R))

abbrev loc : ObjectProperty (GrD 𝒜 R) := (derived (𝔸.torsion R)).rightOrthogonal

def cech : GradedComplex 𝒜 R ⥤ GradedComplex 𝒜 R := (Cech.on R (.ofFn 𝔸.form)).F

def toCech : 𝟭 _ ⟶ 𝔸.cech R := ⟨(Cech.on R (.ofFn 𝔸.form)).η, fun _ _ f => (Cech.Pointed.nat _ f).symm⟩

section
variable {R} {K L : GradedComplex 𝒜 R}

theorem isoMod_toCech (K : GradedComplex 𝒜 R) : IsoMod (𝔸.torsion R) ((𝔸.toCech R).app K) := fun j =>
  have h i := Cech.isoMod_on K (List.mem_ofFn (f := 𝔸.form).2 ⟨i, rfl⟩) j
  ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem cech_induction (P : ObjectProperty (GrD 𝒜 R)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h : ∀ i (K : GradedComplex 𝒜 R), (∀ n, Inverts 𝔸.h (𝔸.x i) (K.X n)) → P (Q.obj K)) (K) : P (Q.obj ((𝔸.cech R).obj K)) :=
  Cech.induction K P (List.forall_mem_ofFn_iff.2 h)

theorem prop_cech (P : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R))) [P.IsSerreClass] (k : ∀ (y : Form 𝒜) M, P M → P ((y.away R).obj M)) {j : ℤ}
    (h : ∀ i m, j - r ≤ m → m ≤ j → P (((𝔸.form i).away R).obj (K.homology m))) : P (((𝔸.cech R).obj K).homology j) :=
  Cech.prop_homology K P k j (List.forall_mem_ofFn_iff.2 fun i m l => h i m (by rw [List.length_ofFn] at l; omega))

theorem exists_charts (K : GradedComplex 𝒜 R) (n : ℤ) : ∃ (ι : Type) (_ : Fintype ι) (N : ι → GrMod 𝒜 (ModuleCat.{0} R))
    (p : ∀ k, ((𝔸.cech R).obj K).X n ⟶ N k) (s : ∀ k, N k ⟶ ((𝔸.cech R).obj K).X n),
    ∑ k, p k ≫ s k = 𝟙 _ ∧ ∀ k, ∃ i, Inverts 𝔸.h (𝔸.x i) (N k) :=
  have ⟨ι, _, N, p, s, e, h⟩ := Cech.charts K (List.Subset.refl (.ofFn 𝔸.form)) n
  ⟨ι, ‹_›, N, p, s, e, fun k => by simpa only [List.mem_ofFn, exists_exists_eq_and] using h k⟩

attribute [irreducible] cech toCech

theorem loc_of_inverts (y : Form 𝒜) (l : 𝔸.torsion R ≤ nilp R y.x) (h : ∀ n, Inverts y.g y.x (K.X n)) : 𝔸.loc R (Q.obj K) := fun X f t => by
  obtain ⟨T, s, _, g, e⟩ := right_fac ((Q.objObjPreimageIso X).hom ≫ f)
  have i n : IsIso (((y.awayComplex R).η K).f n) := y.isIso_toAway (h n)
  have := HomologicalComplex.Hom.isIso_of_components ((y.awayComplex R).η K)
  have z : Within IsZero ((y.awayComplex R).F.obj T) := (derived_Q.1 (ObjectProperty.prop_of_iso _ (asIso (Q.map s) ≪≫ Q.objObjPreimageIso X).symm t)).map
    (y.away R) fun M t => y.isZero_away.2 (l M t)
  replace z := isZero_Q_of_within z
  have : Q.map g = 0 := by
    rw [← cancel_mono (Q.map ((y.awayComplex R).η K)), ← Q.map_comp, ← Cech.Pointed.nat, Q.map_comp, z.eq_of_tgt (Q.map _) 0, zero_comp, zero_comp]
  simpa [this] using e

theorem loc_cech (K : GradedComplex 𝒜 R) : 𝔸.loc R (Q.obj ((𝔸.cech R).obj K)) := 𝔸.cech_induction _ (fun i _ => 𝔸.loc_of_inverts (𝔸.form i) fun _ h => h i) K

theorem isLocal_of_trW {X Y : GrD 𝒜 R} {f : X ⟶ Y} (h : (derived (𝔸.torsion R)).trW f) : (𝔸.loc R).isLocal f :=
  fun Z z => (ObjectProperty.isLocal_trW _).ge Z z f h
end

structure Sat where
  F : GrD 𝒜 R ⥤ GrD 𝒜 R
  [shift : F.CommShift ℤ]
  [tri : F.IsTriangulated]
  η : 𝟭 _ ⟶ F
  [comm : NatTrans.CommShift η ℤ]
  loc (X) : 𝔸.loc R (F.obj X)
  trW (X) : (derived (𝔸.torsion R)).trW (η.app X)

attribute [instance] Sat.shift Sat.tri Sat.comm

instance : Nonempty (𝔸.Sat R) := by
  have ex (X : GrD 𝒜 R) : ∃ (Y : (𝔸.loc R).FullSubcategory) (u : X ⟶ Y.obj), (derived (𝔸.torsion R)).trW u :=
    ⟨⟨_, 𝔸.loc_cech _⟩, _, MorphismProperty.RespectsIso.precomp _ (Q.objObjPreimageIso X).inv _ ((trW_Q _).2 (𝔸.isoMod_toCech _))⟩
  choose Y u h using ex
  let a := Adjunction.adjunctionOfEquivLeft (G := (𝔸.loc R).ι) (F_obj := Y)
    (fun X Z => InducedCategory.homEquiv.trans (.ofBijective _ (𝔸.isLocal_of_trW (h X) _ Z.2))) fun X _ _ g h => (Category.assoc (u X) h.hom g.hom).symm
  let := a.leftAdjointCommShift ℤ
  have := a.commShift_of_rightAdjoint ℤ
  have := a.isTriangulated_leftAdjoint
  exact ⟨⟨_, a.unit, fun X => (Y X).2, fun X => MorphismProperty.RespectsIso.postcomp _ (𝟙 _) _ (h X)⟩⟩

@[irreducible] def sat : 𝔸.Sat R := Classical.arbitrary _

variable (𝒜) in
abbrev derivedGradedPart (a : G) : GrD 𝒜 R ⥤ DerivedCategory (ModuleCat.{0} R) := (GrMod.eval 𝒜 _ a).mapDerivedCategory

variable (𝒜) in
abbrev DerivedPartHomology (a : G) (j : ℤ) : GrD 𝒜 R ⥤ ModuleCat.{0} R := derivedGradedPart 𝒜 R a ⋙ homologyFunctor _ j

def H (a : G) (j : ℤ) : GradedHomotopyCategory 𝒜 R ⥤ ModuleCat.{0} R := (Qh ⋙ (𝔸.sat R).F ⋙ derivedGradedPart 𝒜 R a) ⋙ homologyFunctor _ j

instance (a j) : (𝔸.H R a j).IsHomological := by unfold H; infer_instance

abbrev ComplexHypercohomology (a : G) (j : ℤ) : GradedComplex 𝒜 R ⥤ ModuleCat.{0} R := HomotopyCategory.quotient _ _ ⋙ 𝔸.H R a j

def HShift (a : G) (n j : ℤ) : shiftFunctor _ n ⋙ 𝔸.H R a j ≅ 𝔸.H R a (j + n) :=
  Functor.isoWhiskerRight ((Qh ⋙ (𝔸.sat R).F ⋙ derivedGradedPart 𝒜 R a).commShiftIso n) (homologyFunctor _ j) ≪≫
    Functor.isoWhiskerLeft (Qh ⋙ (𝔸.sat R).F ⋙ derivedGradedPart 𝒜 R a) ((homologyFunctor _ 0).shiftIso n j _ (add_comm ..))

def HypercohomologyIso (a : G) (j : ℤ) : 𝔸.ComplexHypercohomology R a j ≅ Q ⋙ (𝔸.sat R).F ⋙ DerivedPartHomology 𝒜 R a j := Functor.isoWhiskerRight (quotientCompQhIso _) ((𝔸.sat R).F ⋙ DerivedPartHomology 𝒜 R a j)

attribute [irreducible] H

variable (𝒜) in
def PartHomologyIso (a : G) (j : ℤ) : PartCohomology 𝒜 R a j ≅ Q ⋙ 𝟭 _ ⋙ DerivedPartHomology 𝒜 R a j :=
  (Functor.isoWhiskerRight (GrMod.eval 𝒜 _ a).mapDerivedCategoryFactors (homologyFunctor _ j) ≪≫
    Functor.isoWhiskerLeft (part 𝒜 R a) (homologyFunctorFactors _ j)).symm

def toH (a : G) (j : ℤ) : PartCohomology 𝒜 R a j ⟶ 𝔸.ComplexHypercohomology R a j :=
  (PartHomologyIso 𝒜 R a j).hom ≫ Functor.whiskerLeft Q (Functor.whiskerRight (𝔸.sat R).η _) ≫ (𝔸.HypercohomologyIso R a j).inv

variable {R} {K L : GradedComplex 𝒜 R} {S : ShortComplex (GradedComplex 𝒜 R)} {a g : G} {X : GrD 𝒜 R}

def Saturated (K : GradedComplex 𝒜 R) (a : G) : Prop := ∀ j, IsIso ((𝔸.toH R a j).app K)

theorem saturated_iff : 𝔸.Saturated K a ↔ IsIso ((derivedGradedPart 𝒜 R a).map ((𝔸.sat R).η.app (Q.obj K))) :=
  (forall_congr' fun j => by simp only [toH, NatTrans.comp_app, isIso_comp_left_iff, isIso_comp_right_iff]; rfl).trans (isIso_iff _ _).symm

attribute [irreducible] toH

theorem saturated_of_loc (h : 𝔸.loc R (Q.obj K)) (a) : 𝔸.Saturated K a :=
  have := ((𝔸.loc R).isLocal_iff_isIso _ h ((𝔸.sat R).loc _)).1 (𝔸.isLocal_of_trW ((𝔸.sat R).trW _))
  𝔸.saturated_iff.2 (@Functor.map_isIso _ _ _ _ _ _ _ _ this)

theorem isIso_HC {f : K ⟶ L} (h : IsoMod (𝔸.torsion R) f) (a j) : IsIso ((𝔸.ComplexHypercohomology R a j).map f) :=
  have t X := 𝔸.isLocal_of_trW ((𝔸.sat R).trW X)
  have : IsIso ((𝔸.sat R).F.map (Q.map f)) := ((𝔸.loc R).isLocal_iff_isIso _ ((𝔸.sat R).loc _) ((𝔸.sat R).loc _)).1 <|
    MorphismProperty.of_precomp _ _ _ (t _) ((𝔸.sat R).η.naturality _ ▸ MorphismProperty.comp_mem _ _ _ (𝔸.isLocal_of_trW ((trW_Q f).2 h)) (t _))
  (NatIso.isIso_map_iff (𝔸.HypercohomologyIso R a j) f).2 ((DerivedPartHomology 𝒜 R a j).map_isIso ((𝔸.sat R).F.map (Q.map f)))

theorem saturated_cech (K : GradedComplex 𝒜 R) (a) : 𝔸.Saturated ((𝔸.cech R).obj K) a := 𝔸.saturated_of_loc (𝔸.loc_cech K) a

instance (K : GradedComplex 𝒜 R) (a j) : IsIso ((𝔸.ComplexHypercohomology R a j).map ((𝔸.toCech R).app K)) := 𝔸.isIso_HC (𝔸.isoMod_toCech K) a j

instance (K : GradedComplex 𝒜 R) (a j) : IsIso ((𝔸.toH R a j).app ((𝔸.cech R).obj K)) := 𝔸.saturated_cech K a j

def cechIso (K : GradedComplex 𝒜 R) (a j) : (𝔸.ComplexHypercohomology R a j).obj K ≅ (((𝔸.cech R).obj K).homology j).obj a :=
  asIso ((𝔸.ComplexHypercohomology R a j).map ((𝔸.toCech R).app K)) ≪≫ (asIso ((𝔸.toH R a j).app _)).symm ≪≫ (homologyIso (GrMod.eval 𝒜 _ a) j).app _

theorem isZero_H_of_degrees (a) {j : ℤ} (h : ∀ k, j - r ≤ k → k ≤ j → 𝔸.torsion R (K.homology k)) : IsZero ((𝔸.ComplexHypercohomology R a j).obj K) :=
  (GrMod.isZero_iff.1 (𝔸.prop_cech IsZero (fun _ _ => Functor.map_isZero _) fun i m l l' => (Form.isZero_away _).2 (h m l l' i)) a).of_iso (𝔸.cechIso ..)

theorem isZero_H_of_homology (h : ∀ j, 𝔸.torsion R (K.homology j)) (a j) : IsZero ((𝔸.ComplexHypercohomology R a j).obj K) := 𝔸.isZero_H_of_degrees a fun _ _ _ => h _

theorem isZero_H (h : ∀ n, 𝔸.torsion R (K.X n)) (a j) : IsZero ((𝔸.ComplexHypercohomology R a j).obj K) := 𝔸.isZero_H_of_homology (within_of_terms h) a j

theorem saturated_of_inverts (y : Subring.center B) (hy : y.1 ∈ 𝒜 g) (irr : ∃ n : ℕ, y.1 ^ n ∈ Ideal.span (.range 𝔸.x))
    (h : ∀ n, Inverts g y.1 (K.X n)) (a) : 𝔸.Saturated K a :=
  𝔸.saturated_of_loc (𝔸.loc_of_inverts ⟨g, y, hy, fun z => (Subring.mem_center_iff.1 y.2 z).symm⟩ (fun _ t =>
    nilp_of_mem (Set.forall_mem_range.2 𝔸.central) (Set.forall_mem_range.2 t) irr.choose_spec) h) a

variable {𝔸}

theorem saturated_iff_of_quasiIso (f : K ⟶ L) (h : ∀ j, IsIso ((PartCohomology 𝒜 R a j).map f)) (h' : ∀ j, IsIso ((𝔸.ComplexHypercohomology R a j).map f)) :
    𝔸.Saturated K a ↔ 𝔸.Saturated L a := forall_congr' fun j => by
  rw [← isIso_comp_right_iff _ ((𝔸.ComplexHypercohomology R a j).map f), ← NatTrans.naturality, isIso_comp_left_iff]

theorem Saturated.of_iso (h : 𝔸.Saturated K a) (e : K ≅ L) : 𝔸.Saturated L a := (saturated_iff_of_quasiIso e.hom inferInstance inferInstance).1 h

theorem Saturated.isIso_HP (h : 𝔸.Saturated K a) (h' : 𝔸.Saturated L a) (f : K ⟶ L) (j) [IsIso ((𝔸.ComplexHypercohomology R a j).map f)] : IsIso ((PartCohomology 𝒜 R a j).map f) :=
  have := h j; have := h' j; .of_isIso_fac_right ((𝔸.toH R a j).naturality f)

theorem loc_of_saturated (h : ∀ a, 𝔸.Saturated K a) : 𝔸.loc R (Q.obj K) :=
  have : QuasiIso ((𝔸.toCech R).app K) := ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap ..).2 <| (GrMod.isIso_iff _).2 fun a =>
    (NatIso.isIso_map_iff (homologyIso (GrMod.eval 𝒜 _ a) j) _).1 (Saturated.isIso_HP (by exact h a) (𝔸.saturated_cech K a) _ j)⟩
  ObjectProperty.prop_of_iso _ (asIso (Q.map ((𝔸.toCech R).app K))).symm (𝔸.loc_cech K)

open Pretriangulated in
theorem saturated_three {M} {f : Q.obj K ⟶ Q.obj L} {g : _ ⟶ Q.obj M} (t : IsTri f g) :
    (𝔸.Saturated L a → 𝔸.Saturated M a → 𝔸.Saturated K a) ∧ (𝔸.Saturated K a → 𝔸.Saturated M a → 𝔸.Saturated L a) ∧
      (𝔸.Saturated K a → 𝔸.Saturated L a → 𝔸.Saturated M a) := by
  obtain ⟨w, t⟩ := t
  let φ := (derivedGradedPart 𝒜 R a).mapTriangle.map (Triangle.homMk (.mk f g w) ((𝔸.sat R).F.mapTriangle.obj (.mk f g w)) _ _ _ ((𝔸.sat R).η.naturality f)
    ((𝔸.sat R).η.naturality g) (by
      refine .trans (congrArg (w ≫ ·) ?_) ((𝔸.sat R).η.naturality_assoc w _)
      simpa using NatTrans.shift_app_comm (𝔸.sat R).η (1 : ℤ) (Q.obj K)))
  have u := (derivedGradedPart 𝒜 R a).map_distinguished _ t
  have v := (derivedGradedPart 𝒜 R a).map_distinguished _ ((𝔸.sat R).F.map_distinguished _ t)
  simp only [saturated_iff]
  exact ⟨isIso₁_of_isIso₂₃ φ u v, isIso₂_of_isIso₁₃ φ u v, isIso₃_of_isIso₁₂ φ u v⟩

theorem saturated₁ (e : S.ShortExact) (h : 𝔸.Saturated S.X₂ a) (h' : 𝔸.Saturated S.X₃ a) : 𝔸.Saturated S.X₁ a := (saturated_three (isTri_Q e)).1 h h'
theorem saturated₂ (e : S.ShortExact) (h : 𝔸.Saturated S.X₁ a) (h' : 𝔸.Saturated S.X₃ a) : 𝔸.Saturated S.X₂ a := (saturated_three (isTri_Q e)).2.1 h h'
theorem saturated₃ (e : S.ShortExact) (h : 𝔸.Saturated S.X₁ a) (h' : 𝔸.Saturated S.X₂ a) : 𝔸.Saturated S.X₃ a := (saturated_three (isTri_Q e)).2.2 h h'

open HomologicalComplex (single)
variable (𝔸) {M : GrMod 𝒜 (ModuleCat.{0} R)} {j : ℤ}

variable (𝒜 R) in
def singleIso (a : G) : single _ (.up ℤ) 0 ⋙ PartCohomology 𝒜 R a 0 ≅ GrMod.eval 𝒜 _ a :=
  Functor.isoWhiskerLeft _ (homologyIso (GrMod.eval 𝒜 _ a) 0) ≪≫ Functor.isoWhiskerRight (HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0) (GrMod.eval 𝒜 _ a)

variable (R) in
def toH₀ (a : G) : GrMod.eval 𝒜 (ModuleCat.{0} R) a ⟶ single _ (.up ℤ) 0 ⋙ 𝔸.ComplexHypercohomology R a 0 := (singleIso 𝒜 R a).inv ≫ Functor.whiskerLeft _ (𝔸.toH R a 0)

omit [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] in
theorem isZero_HP_single (h : j ≠ 0) : IsZero ((PartCohomology 𝒜 R a j).obj ((single _ _ 0).obj M)) :=
  (GrMod.isZero_iff.1 (HomologicalComplex.isZero_single_obj_homology _ _ M j h) a).of_iso ((homologyIso (GrMod.eval 𝒜 _ a) j).app _)

theorem isZero_H_single (h : j < 0 ∨ r < j) : IsZero ((𝔸.ComplexHypercohomology R a j).obj ((single _ _ 0).obj M)) :=
  𝔸.isZero_H_of_degrees a fun k _ _ => ObjectProperty.prop_of_isZero _ (HomologicalComplex.isZero_single_obj_homology _ _ M k (by omega))

abbrev Good (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) : Prop := 𝔸.Saturated ((single _ (.up ℤ) 0).obj M) a

variable {𝔸} in
theorem good_iff : 𝔸.Good M a ↔
    IsIso ((𝔸.toH₀ R a).app M) ∧ ∀ j > 0, IsZero ((𝔸.ComplexHypercohomology R a j).obj ((single _ (.up ℤ) 0).obj M)) := by
  rw [toH₀, NatTrans.comp_app, isIso_comp_left_iff]
  refine ⟨fun h => ⟨h 0, fun j l => (isZero_HP_single l.ne').of_iso (@asIso _ _ _ _ _ (h j)).symm⟩, fun h j => ?_⟩
  obtain l | rfl | l := lt_trichotomy j 0
  exacts [(isZero_HP_single l.ne).isIso (𝔸.isZero_H_single (.inl l)) _, h.1, (isZero_HP_single l.ne').isIso (h.2 j l) _]

end RamanujanBound.Axes
