import Gln.GaussianModel.Ramanujan.Module.Large.Defs

noncomputable section

namespace FormsAsCovers.Near.Inverse

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Serre Functor

set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

theorem exists_descent {C D E : Type*} [Category C] [Category D] [Category E] [Preadditive C] [Preadditive D] [Preadditive E]
    [HasZeroObject C] [HasZeroObject D] [HasZeroObject E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated C] [Pretriangulated D] [Pretriangulated E]
    (P : ObjectProperty C) (L : C ⥤ D) [L.IsLocalization P.trW] [L.CommShift ℤ] [L.IsTriangulated] [L.mapArrow.EssSurj]
    (F : C ⥤ E) [F.CommShift ℤ] [F.IsTriangulated] (h : ∀ X, P X → IsZero (F.obj X)) :
    ∃ (Φ : D ⥤ E) (_ : Φ.CommShift ℤ), Φ.IsTriangulated ∧ Nonempty (L ⋙ Φ ≅ F) := by
  have i : P.trW.IsInvertedBy F := fun _ _ _ ⟨_, _, w, t, z⟩ => (IsTri.map ⟨w, t⟩ F).isIso_left.2 (h _ z)
  let s := commShiftOfLocalization L P.trW ℤ F (Localization.lift F i L)
  let e := Localization.Lifting.iso L P.trW F (Localization.lift F i L)
  have : NatTrans.CommShift e.hom ℤ := NatTrans.commShift_iso_hom_of_localization ..
  exact ⟨_, s, isTriangulated_of_precomp_iso e, ⟨e⟩⟩

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {r r' : ℕ} (𝔸 : Axes 𝒜 r) (𝔸' : Axes 𝒜' r') {R R' : Type} [Ring R] [BigLength R] [Ring R'] [BigLength R']
  (T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R')) [T.Additive]

structure Derived where
  F : 𝔸.Large R ⥤ 𝔸'.Large R'
  [shift : F.CommShift ℤ]
  [tri : F.IsTriangulated]
  η : T.mapHomologicalComplex _ ⋙ 𝔸'.Q R' ⟶ 𝔸.Q R ⋙ F
  isIso {K : GradedComplex 𝒜 R} : (∀ a, 𝔸.Saturated K a) → IsIso (η.app K)

attribute [instance] Derived.shift Derived.tri

omit [BigLength R] in
theorem isIso_sat {X : GrD 𝒜 R} (h : 𝔸.loc R X) : IsIso ((𝔸.sat R).η.app X) :=
  (ObjectProperty.isLocal_iff_isIso _ _ h ((𝔸.sat R).loc X)).1 (𝔸.isLocal_of_trW ((𝔸.sat R).trW X))

theorem nonempty_derived [T.PreservesHomology] (h : ∀ N, nullParts 𝒜 R N → nullParts 𝒜' R' (T.obj N)) : Nonempty (Derived 𝔸 𝔸' T) := by
  have z (K : GradedComplex 𝒜 R) (k : ∀ j, nullParts 𝒜 R (K.homology j)) : IsZero ((𝔸'.Q R').obj ((T.mapHomologicalComplex _).obj K)) :=
    isZero_Q_iff.2 fun j => (𝔸'.negligible R').prop_of_iso ((K.sc j).mapHomologyIso T).symm (negligible_of_null (h _ (k j)))
  obtain ⟨Ψ, _, _, ⟨e⟩⟩ := exists_descent (HomotopyCategory.subcategoryAcyclic _) (DerivedCategory.Qh : GradedHomotopyCategory 𝒜 R ⥤ GrD 𝒜 R) (T.mapHomotopyCategory (.up ℤ) ⋙ 𝔸'.LargeLocalisation R')
    fun X a => z X.as fun j => (nullParts 𝒜 R).prop_of_isZero
      ((HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt X.as).1 a j).isZero_homology
  let q : T.mapHomologicalComplex _ ⋙ 𝔸'.Q R' ≅ DerivedCategory.Q ⋙ Ψ :=
    isoWhiskerRight (T.mapHomotopyCategoryFactors _).symm (𝔸'.LargeLocalisation R') ≪≫ isoWhiskerLeft (HomotopyCategory.quotient _ _) e.symm ≪≫
      isoWhiskerRight (DerivedCategory.quotientCompQhIso _) Ψ
  obtain ⟨F, _, _, ⟨f⟩⟩ := exists_descent (𝔸.null R) (𝔸.LargeLocalisation R) (DerivedCategory.Qh ⋙ (𝔸.sat R).F ⋙ Ψ) fun X n => by
    have i := DerivedCategory.Q.objObjPreimageIso ((𝔸.sat R).F.obj (DerivedCategory.Qh.obj X))
    refine (z _ fun j a => (objectLength_congr ?_).trans (n a j)).of_iso (q.app _ ≪≫ Ψ.mapIso i).symm
    exact ((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app _).symm ≪≫ (PartHomologyIso 𝒜 R a j).app _ ≪≫ 
      (DerivedPartHomology 𝒜 R a j).mapIso (i ≪≫ (𝔸.sat R).F.mapIso ((DerivedCategory.quotientCompQhIso _).app X.as)) ≪≫ ((𝔸.HypercohomologyIso R a j).app X.as).symm
  let p : DerivedCategory.Q ⋙ (𝔸.sat R).F ⋙ Ψ ≅ 𝔸.Q R ⋙ F :=
    isoWhiskerRight (DerivedCategory.quotientCompQhIso _).symm ((𝔸.sat R).F ⋙ Ψ) ≪≫ isoWhiskerLeft (HomotopyCategory.quotient _ _) f.symm
  refine ⟨⟨F, q.hom ≫ whiskerLeft DerivedCategory.Q (whiskerRight (𝔸.sat R).η Ψ) ≫ p.hom, fun {K} s => ?_⟩⟩
  have := isIso_sat 𝔸 (loc_of_saturated s)
  exact (q.app K ≪≫ Ψ.mapIso (asIso ((𝔸.sat R).η.app (DerivedCategory.Q.obj K))) ≪≫ p.app K).isIso_hom

namespace Derived

variable {𝔸 𝔸' T} (D : Derived 𝔸 𝔸' T) {E E' : 𝔸.Large R} {K L : GradedComplex 𝒜 R}

def on (s : ∀ a, 𝔸.Saturated K a) (i : E ≅ (𝔸.Q R).obj K) : D.F.obj E ≅ (𝔸'.Q R').obj ((T.mapHomologicalComplex _).obj K) :=
  D.F.mapIso i ≪≫ (@asIso _ _ _ _ _ (D.isIso s)).symm

theorem strict (s : ∀ a, 𝔸.Saturated K a) (t : ∀ a, 𝔸.Saturated L a) {i : E ≅ (𝔸.Q R).obj K} {j : E' ≅ (𝔸.Q R).obj L} {α : E ⟶ E'} {f : K ⟶ L}
    (h : Strict i j α f) : Strict (D.on s i) (D.on t j) (D.F.map α) ((T.mapHomologicalComplex _).map f) := by
  have := D.isIso s
  have := D.isIso t
  have n : (𝔸.Q R ⋙ D.F).map f ≫ CategoryTheory.inv (D.η.app L) = CategoryTheory.inv (D.η.app K) ≫ (T.mapHomologicalComplex _ ⋙ 𝔸'.Q R').map f := by
    rw [IsIso.eq_inv_comp, ← D.η.naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
  change D.F.map α ≫ D.F.map j.hom ≫ CategoryTheory.inv (D.η.app L) = (D.F.map i.hom ≫ CategoryTheory.inv (D.η.app K)) ≫ _
  rw [← D.F.map_comp_assoc, show α ≫ j.hom = _ from h, D.F.map_comp_assoc, Category.assoc]
  exact congrArg _ n

theorem exists_twist {g : G} {g' : G'} (e : GrMod.twistF 𝒜 _ g ⋙ T ≅ T ⋙ GrMod.twistF 𝒜' _ g') (E : 𝔸.Large R) :
    ∃ k : D.F.obj ((𝔸.twist R g).obj E) ≅ (𝔸'.twist R' g').obj (D.F.obj E), ∀ x x',
      (∀ N, T.map ((toTwistF 𝒜 _ x g).app N) ≫ e.hom.app N = (toTwistF 𝒜' _ x' g').app (T.obj N)) →
      D.F.map (E.times x g) ≫ k.hom = (D.F.obj E).times x' g' := by
  obtain ⟨K, s, ⟨i⟩⟩ := E.exists_saturated
  have t a : 𝔸.Saturated ((twistComplex 𝒜 R g).obj K) a := 𝔸.saturated_twist.2 (s _)
  let u : (T.mapHomologicalComplex _).obj ((twistComplex 𝒜 R g).obj K) ≅ (twistComplex 𝒜' R' g').obj ((T.mapHomologicalComplex _).obj K) :=
    (NatIso.mapHomologicalComplex e (.up ℤ)).app K
  refine ⟨D.on t ((Model.twist g).on i) ≪≫ (𝔸'.Q R').mapIso u ≪≫ ((Model.twist g').on (D.on s i)).symm, fun x x' h => ?_⟩
  exact ((D.strict s t (Strict.toTwist (i := i))).comp (Strict.of _ ((Model.twist g').on (D.on s i)) u.hom)).eq (Strict.toTwist (i := D.on s i))
    (HomologicalComplex.hom_ext _ _ fun n => h (K.X n))

end Derived

end FormsAsCovers.Near.Inverse
