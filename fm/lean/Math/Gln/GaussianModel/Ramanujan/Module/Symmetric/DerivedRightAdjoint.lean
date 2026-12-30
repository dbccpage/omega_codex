import Gln.GaussianModel.Ramanujan.Module.Symmetric.Components
import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Beilinson.Koszul
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits

noncomputable section
namespace RamanujanBound.Symmetric
open CategoryTheory Limits Axes Axes.Large

section
variable {C D E : Type*} [Category C] [Category D] [Category E] [Preadditive D] [Preadditive E] [HasFiniteBiproducts E] {ι : Type} [Fintype ι]

abbrev functorBiproduct (F : ι → C ⥤ E) : C ⥤ E where
  obj X := ⨁ fun i => (F i).obj X
  map f := biproduct.map fun i => (F i).map f

def sumIso {F F' : ι → C ⥤ E} (e : ∀ i, F i ≅ F' i) : functorBiproduct F ≅ functorBiproduct F' := NatIso.ofComponents fun X => biproduct.mapIso fun i => (e i).app X

instance (F : ι → C ⥤ E) (J : Type) [SmallCategory J] [∀ i, PreservesColimitsOfShape J (F i)] : PreservesColimitsOfShape J (functorBiproduct F) := by
  refine ⟨fun {K} => ⟨fun {c} h => ⟨.ofExistsUnique fun s => ?_⟩⟩⟩
  choose u p q using fun i => (isColimitOfPreserves (F i) h).existsUnique
    ⟨s.pt, fun j => biproduct.ι (fun i => (F i).obj (K.obj j)) i ≫ s.ι.app j, fun _ _ f => by simp [← s.w f]⟩
  exact ⟨biproduct.desc u, fun j => biproduct.hom_ext' _ _ fun i => by simpa using p i j, fun v e => biproduct.hom_ext' _ _ fun i =>
    (q i _ fun j => by simp [← e j]).trans (biproduct.ι_desc u i).symm⟩

def sumIsoOfLimit [Preadditive C] {T : C ⥤ D} {F : ι → C ⥤ D} [T.Additive] [∀ i, (F i).Additive] (τ : ∀ i, T ⟶ F i)
    (h : ∀ X, IsLimit (Fan.mk _ fun i => (τ i).app X)) (Q : CochainComplex D ℤ ⥤ E) [Q.Additive] :
    T.mapHomologicalComplex _ ⋙ Q ≅ functorBiproduct fun i => (F i).mapHomologicalComplex _ ⋙ Q :=
  have l (K : CochainComplex C ℤ) : IsLimit (Fan.mk _ fun i => Q.map (((τ i).mapHomologicalComplex _).app K)) :=
    isLimitFanMkObjOfIsLimit Q _ _ (HomologicalComplex.isLimitOfEval _ _ fun n => (isLimitMapConeFanMkEquiv _ _ _).symm (h (K.X n)))
  NatIso.ofComponents (fun K => (l K).conePointUniqueUpToIso (biproduct.isLimit _)) fun {K L} f => biproduct.hom_ext _ _ fun i => by
    change (Q.map _ ≫ biproduct.lift fun i => Q.map (((τ i).mapHomologicalComplex _).app L)) ≫ _ =
      (biproduct.lift (fun i => Q.map (((τ i).mapHomologicalComplex _).app K)) ≫ biproduct.map fun i => Q.map (((F i).mapHomologicalComplex _).map f)) ≫ _
    dsimp only [Functor.comp_obj]
    simp only [Category.assoc, biproduct.lift_π, biproduct.map_π, biproduct.lift_π_assoc, ← Q.map_comp, NatTrans.naturality]
end

variable {r : ℕ} [NeZero r] (R : Type) [Ring R] [BigLength R] {e : Fin r → ℤ}

def twistAdj {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
    (𝔸 : Axes 𝒜 r) (R : Type) [Ring R] [BigLength R] (g : G) : 𝔸.twist R (-g) ⊣ 𝔸.twist R g :=
  (CategoryTheory.Equivalence.mk _ _ (𝔸.twistAdd R _ _ _ (neg_add_cancel g) ≪≫ 𝔸.twistZero R).symm
    (𝔸.twistAdd R _ _ _ (add_neg_cancel g) ≪≫ 𝔸.twistZero R)).toAdjunction

variable (e) in
abbrev down : (lines r).Large R ⥤ (space r).Large R := (lines r).twist R e ⋙ (lines r).toSpace.push R

def strictIso (he : e ∈ Lines.box r 0) : ((lines r).toSpace.coind R).mapHomologicalComplex _ ⋙ (lines r).Q R ⋙ down R e ≅
    (space r).Q R ⋙ functorBiproduct fun b : Descent e => (space r).twist R b.deg :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight ((lines r).twistQ R e) ((lines r).toSpace.push R) ≪≫
    Functor.isoWhiskerLeft (twistComplex _ R e) ((lines r).toSpace.localisationCompPushIso R)) ≪≫
  sumIsoOfLimit (component R) (fun E => componentsLimit E (Lines.mem_box.1 he)) ((space r).Q R) ≪≫
    sumIso fun b : Descent e => ((space r).twistQ R b.deg).symm

omit [NeZero r] in
theorem isZero_of_down {X : (lines r).Large R} (h : ∀ e ∈ Lines.box r 0, IsZero ((down R e).obj X)) : IsZero X :=
  Lines.Box.isZero (c := 0) fun e he n => by simpa using Large.isZero_iff.1 (h e he) 0 n

instance : Derives (space r) (lines r) ((lines r).toSpace.coind R) := (derives_iff ..).2 fun K z => isZero_of_down R fun _ he =>
  ((strictIso R he).app K).isZero_iff.2 ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun b => (((space r).twist R b.deg).map_isZero z).eq_of_tgt _ _))

def componentsIso (he : e ∈ Lines.box r 0) :
    derive (space r) (lines r) ((lines r).toSpace.coind R) ⋙ down R e ≅ functorBiproduct fun b : Descent e => (space r).twist R b.deg :=
  (Localization.fullyFaithfulWhiskeringLeft ((space r).LargeLocalisation R) ((space r).null R).trW _).preimageIso <| CategoryTheory.Quotient.natIsoLift _ <|
    Functor.isoWhiskerRight (deriveQ (space r) (lines r) ((lines r).toSpace.coind R)) (down R e) ≪≫ strictIso R he

theorem preservesSums (ι : Type) : PreservesColimitsOfShape (Discrete ι) (derive (space r) (lines r) ((lines r).toSpace.coind R)) := by
  have j : JointlyReflectIsomorphisms fun e : Lines.box r 0 => down R e.1 := ⟨fun f h => by
    obtain ⟨C, g, t⟩ := IsTri.cone f
    exact t.isIso_left.2 (isZero_of_down R fun e he => (t.map (down R e)).isIso_left.1 (h ⟨e, he⟩))⟩
  refine ⟨⟨fun h => ⟨j.jointlyReflectsColimit fun e => ?_⟩⟩⟩
  have := preservesColimitsOfShape_of_natIso (J := Discrete ι) (componentsIso R e.2).symm
  exact isColimitOfPreserves (derive (space r) (lines r) ((lines r).toSpace.coind R) ⋙ down R e.1) h

end RamanujanBound.Symmetric
