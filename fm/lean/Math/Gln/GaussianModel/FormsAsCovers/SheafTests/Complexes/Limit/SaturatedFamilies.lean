import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.ModuleFamilyLimits
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.FormTorsion

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open HomotopyCategory (quotient)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {I S' : Type} {R : I → Type} [∀ i, Ring (R i)] [Ring S'] (F : Fam R ⥤ ModuleCat.{0} S') [F.Additive]

variable (𝒜 R) in
abbrev FamCochainComplex := CochainComplex (GrMod 𝒜 (Fam R)) ℤ
variable (𝒜 R) in
abbrev FamHomotopyCategory := HomotopyCategory (GrMod 𝒜 (Fam R)) (.up ℤ)

abbrev mapFamCochainComplex : FamCochainComplex 𝒜 R ⥤ GradedComplex 𝒜 S' := (GrMod.mapCoefficientsFunctor 𝒜 F).mapHomologicalComplex _
abbrev mapFamHomotopyCategory : FamHomotopyCategory 𝒜 R ⥤ GradedHomotopyCategory 𝒜 S' := (GrMod.mapCoefficientsFunctor 𝒜 F).mapHomotopyCategory _

variable (𝔸) in
abbrev value [BigLength S'] : FamHomotopyCategory 𝒜 R ⥤ 𝔸.Large S' := mapFamHomotopyCategory F ⋙ 𝔸.LargeLocalisation S'

def piMod (M : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))) : GrMod 𝒜 (Fam R) where
  obj a i := (M i).obj a
  act a b := ⟨⟨fun x i => (M i).act a b x, funext fun _ => map_zero _⟩, fun _ _ => funext fun _ => map_add ..⟩
  act_of_ne h n := funext fun i => (M i).act_of_ne h n
  act_one a := funext fun i => (M i).act_one a
  act_mul c y h e := funext fun i => (M i).act_mul c y h e

def piMap {M N : GrMod 𝒜 (Fam R)} (f : ∀ i, M.map (ev R i) ⟶ N.map (ev R i)) : M ⟶ N := ⟨fun a i => (f i).app a, fun a b x => funext fun i => (f i).comm a b x⟩

theorem pi_ext {M N : GrMod 𝒜 (Fam R)} {f g : M ⟶ N} (h : ∀ i, (GrMod.mapCoefficientsFunctor 𝒜 (ev R i)).map f = (GrMod.mapCoefficientsFunctor 𝒜 (ev R i)).map g) : f = g :=
  GrMod.hom_ext fun a => funext fun i => congrArg (·.app a) (h i)

def piComplex (K : ∀ i, GradedComplex 𝒜 (R i)) : FamCochainComplex 𝒜 R where
  X n := piMod fun i => (K i).X n
  d n m := piMap fun i => (K i).d n m
  shape n m h := pi_ext fun i => (K i).shape n m h
  d_comp_d' n m k _ _ := pi_ext fun i => (K i).d_comp_d n m k

def toPi {X : FamCochainComplex 𝒜 R} {K : ∀ i, GradedComplex 𝒜 (R i)} (f : ∀ i, (mapFamCochainComplex (ev R i)).obj X ⟶ K i) : X ⟶ piComplex K :=
  ⟨fun n => piMap fun i => (f i).f n, fun n m _ => pi_ext fun i => (f i).comm n m⟩

def piHomotopy {X Y : FamCochainComplex 𝒜 R} {f : X ⟶ Y} (h : ∀ i, Homotopy ((mapFamCochainComplex (ev R i)).map f) 0) : Homotopy f 0 where
  hom n m := piMap fun i => (h i).hom n m
  zero n m e := pi_ext fun i => (h i).zero n m e
  comm n := by
    have a : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    have b : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
    rw [dNext_eq _ a, prevD_eq _ b]
    exact pi_ext fun i => by have := (h i).comm n; rwa [dNext_eq _ a, prevD_eq _ b] at this

variable (𝔸) in
def IsLocal (X : FamHomotopyCategory 𝒜 R) : Prop := ∀ {S : Type} [Ring S] (F : Fam R ⥤ ModuleCat.{0} S) [F.Additive] (a : G), 𝔸.Saturated ((mapFamCochainComplex F).obj X.as) a

theorem triClass {D D' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] (F : D ⥤ D') [F.CommShift ℤ]
    [F.IsTriangulated] (Q : ObjectProperty D') [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms] : IsTriClass fun X => Q (F.obj X) :=
  ⟨(Q.inverseImage F).prop_of_isZero, fun n => (Q.inverseImage F).le_shift n _, fun ⟨_, _, _, t⟩ => (Q.inverseImage F).ext_of_isTriangulatedClosed₂ _ t⟩

attribute [local instance] HasDerivedCategory.standard in
theorem localClass : IsTriClass (IsLocal (R := R) 𝔸) := by
  have h {S : Type} [Ring S] (F : Fam R ⥤ ModuleCat.{0} S) [F.Additive] : IsTriClass fun X : FamHomotopyCategory 𝒜 R => ∀ a, 𝔸.Saturated ((mapFamCochainComplex F).obj X.as) a := by
    convert triClass (mapFamHomotopyCategory F ⋙ DerivedCategory.Qh) (𝔸.loc S) with X
    exact ⟨𝔸.loc_of_saturated, 𝔸.saturated_of_loc⟩
  exact ⟨fun z _ _ F _ => (h F).zero z, fun n a _ _ F _ => (h F).shift n (a F), fun t a c _ _ F _ => (h F).ext₂ t (a F) (c F)⟩

def IsTorsion (y : Form 𝒜) (X : FamHomotopyCategory 𝒜 R) : Prop := ∀ i j, nilp (R i) y.x (((mapFamCochainComplex (ev R i)).obj X.as).homology j)

abbrev awayAt (y : Form 𝒜) (i : I) : FamHomotopyCategory 𝒜 R ⥤ GradedHomotopyCategory 𝒜 (R i) := mapFamHomotopyCategory (ev R i) ⋙ (y.away (R i)).mapHomotopyCategory _

theorem isTorsion_iff {y : Form 𝒜} {X : FamHomotopyCategory 𝒜 R} : IsTorsion y X ↔ ∀ i, HomotopyCategory.subcategoryAcyclic _ ((awayAt y i).obj X) :=
  forall_congr' fun i => .trans (forall_congr' fun j => by
    rw [← y.isZero_away, HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((((mapFamCochainComplex (ev R i)).obj X.as).sc j).mapHomologyIso (y.away (R i))).isZero_iff.symm)
    (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt (((y.away (R i)).mapHomologicalComplex _).obj ((mapFamCochainComplex (ev R i)).obj X.as))).symm

variable [∀ i, BigLength (R i)] (𝔸)

theorem exists_isLocal (X : FamHomotopyCategory 𝒜 R) : ∃ (P : _) (u : X ⟶ P), IsLocal 𝔸 P ∧ ∀ i, IsIso ((value 𝔸 (ev R i)).map u) := by
  suffices ∀ s : Finset (Fin (r + 1)), ∃ (T : _) (f : T ⟶ X), IsLocal 𝔸 (cone f) ∧ ∀ k ∈ s, IsTorsion (𝔸.form k) T by
    obtain ⟨T, f, l, t⟩ := this .univ
    exact ⟨_, toCone f, l, fun i => ((tri_cone f).map _).isIso_right.2 ((isZero_Q_iff (K := (mapFamCochainComplex (ev R i)).obj T.as)).2 fun j =>
      negligible_of_torsion fun k => t k (by simp) i j)⟩
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ⟨X, 𝟙 X, localClass.zero ((tri_cone _).isIso_left.1 inferInstance), by simp⟩
  | cons k s _ ih =>
    obtain ⟨T, f, l, t⟩ := ih
    let y := 𝔸.form k
    let η : T ⟶ (quotient ..).obj _ := (quotient ..).map (toPi (X := T.as) fun i => (y.awayComplex (R i)).η _)
    obtain ⟨T', g, e⟩ := IsTri.cocone η
    have cl (y : Form 𝒜) (i) := triClass (awayAt (R := R) y i) (HomotopyCategory.subcategoryAcyclic _)
    refine ⟨T', g ≫ f, localClass.ext₂ ((ext_comp rfl).iso₁ e.coneIso) (fun F _ => 𝔸.saturated_of_inverts y.cen y.mem ⟨1, Ideal.subset_span ⟨k, (pow_one _).symm⟩⟩
      fun n a b e => ?_) l, (Finset.forall_mem_cons ..).2 ⟨isTorsion_iff.2 fun i => ?_, fun j m => isTorsion_iff.2 fun i => ?_⟩⟩
    · choose u a b using fun i => (y.inverts_away ((T.as.X n).map (ev R i)) a b e).out
      exact @Functor.map_isIso _ _ _ _ _ _ F _ ⟨u, funext a, funext b⟩
    · have _ (M : GrMod 𝒜 (ModuleCat.{0} (R i))) : IsIso ((y.away _).map (y.toAway M)) :=
        y.away_hom_ext (y.inverts_away _) (y.toAway_map (y.toAway M)) ▸ y.isIso_toAway (y.inverts_away M)
      have := @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ (((y.away _).mapHomologicalComplex _).map ((y.awayComplex (R i)).η ((mapFamCochainComplex (ev R i)).obj T.as)))
        fun n => ‹∀ M, IsIso ((y.away _).map (y.toAway M))› _
      exact ObjectProperty.prop_of_isZero _ ((e.map (awayAt y i)).isIso_right.1 (@Functor.map_isIso _ _ _ _ _ _ (quotient ..) _ this))
    · exact (cl _ i).ext₁ e.isExt (isTorsion_iff.1 (t j m) i) (isTorsion_iff.1 (fun i n => ObjectProperty.prop_of_iso _
        ((((mapFamCochainComplex (ev R i)).obj T.as).sc n).mapHomologyIso (y.away (R i))).symm (y.nilp_away (t j m i n))) i)

theorem exists_strict (X : FamHomotopyCategory 𝒜 R) {K : ∀ i, GradedComplex 𝒜 (R i)} (f : ∀ i, (mapFamCochainComplex (ev R i)).obj X.as ⟶ K i) : ∃ (P : _) (u : (quotient ..).obj (piComplex K) ⟶ P),
    IsLocal 𝔸 P ∧ ∀ i, ∃ e : (𝔸.Q _).obj (K i) ≅ (value 𝔸 (ev R i)).obj P, (value 𝔸 (ev R i)).map ((quotient ..).map (toPi f) ≫ u) = (𝔸.Q _).map (f i) ≫ e.hom :=
  let ⟨P, u, l, h⟩ := exists_isLocal 𝔸 ((quotient ..).obj (piComplex K)); ⟨P, u, l, fun i => ⟨@asIso _ _ _ _ _ (h i), Functor.map_comp ..⟩⟩

end FormsAsCovers.Tests.Limit
