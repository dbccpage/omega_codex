import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.SmallValues
import Gln.GaussianModel.Ramanujan.LengthCategory.Product
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.Realisation
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.LengthRules
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

universe u v

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound
open SteinbergRankThree.Bundles.Curves (Rank HasSums Short rlen)
open scoped RamanujanBound.Freyd

attribute [local instance] Abelian.hasFiniteBiproducts

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℚ P] [EssentiallySmall.{0} P] {C : Type*} [Category* C] [Abelian C] [SemiLength C]

variable (P) in
theorem exists_hull : ∃ (Q : Type) (_ : SmallCategory Q) (_ : Preadditive Q) (_ : Linear ℚ Q) (_ : HasFiniteBiproducts Q) (I : Q ⥤ Mat_ P),
    I.Additive ∧ I.IsEquivalence := by
  have := Freyd.essentiallySmall_mat (P := P)
  let e := (equivSmallModel.{0} (Mat_ P)).symm
  let : Preadditive (SmallModel.{0} (Mat_ P)) := .ofFullyFaithful e.fullyFaithfulFunctor
  have : e.functor.Additive := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  have : HasFiniteProducts (SmallModel.{0} (Mat_ P)) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let (X Y : SmallModel.{0} (Mat_ P)) : SMul ℚ (X ⟶ Y) := ⟨fun c f => e.functor.preimage (c • e.functor.map f)⟩
  let (X Y : SmallModel.{0} (Mat_ P)) : Module ℚ (X ⟶ Y) :=
    Function.Injective.module ℚ e.functor.mapAddHom e.functor.map_injective fun _ _ => e.functor.map_preimage _
  exact ⟨_, _, inferInstance, ⟨inferInstance, fun X _ _ c f g => map_rat_smul (Preadditive.rightComp X g) c f,
    fun _ _ Z f c g => map_rat_smul (Preadditive.leftComp Z f) c g⟩, .of_hasFiniteProducts, e.functor, inferInstance, inferInstance⟩

omit [Linear ℚ P] [EssentiallySmall.{0} P] [SemiLength C] in
instance instAdditiveMat_MatLift_gaussianModel (F : P ⥤ C) [F.Additive] : (Freyd.matLift F).Additive := ⟨biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ fun _ => by simp⟩

@[simps] def sumUnit (X : C) : (⨁ fun _ : Unit => X) ≅ X := ⟨biproduct.π _ (), biproduct.ι (fun _ => X) (), by ext ⟨⟩ ⟨⟩; simp, by simp⟩

def matLiftIso (F : P ⥤ C) [F.Additive] : Mat_.embedding P ⋙ Freyd.matLift F ≅ F := NatIso.ofComponents (fun X => sumUnit (F.obj X)) fun f =>
  show (biproduct.matrix fun _ _ : Unit => F.map f) ≫ (sumUnit _).hom = (sumUnit _).hom ≫ F.map f by ext ⟨⟩; simp

theorem exists_copy (F : P ⥤ C) [F.Additive] : ∃ (D : LenCat ℚ) (G : P ⥤ D), G.Additive ∧ SameRanks G F := by
  obtain ⟨Q, _, _, _, _, I, _, _⟩ := exists_hull P
  let L := I ⋙ Freyd.matLift F
  let := SemiLength.comap (Formula.lift L)
  have h : SameRanks (NullSerreQuotient.Q (Formula Q)) (Formula.lift L) := fun _ _ f => (NullSerreQuotient.rank_map f).trans (rank_map_eq_len (Formula.lift L) f).symm
  have : I.asEquivalence.functor.Additive := ‹I.Additive›
  have : I.inv.Additive := I.asEquivalence.inverse_additive
  refine ⟨.of (NullSerreQuotient (Formula Q)), Mat_.embedding P ⋙ I.inv ⋙ Formula.of Q ⋙ NullSerreQuotient.Q _, inferInstance, fun X Y f => ?_⟩
  refine ((h.comp _ (Formula.liftIso L)).comp I.inv (F' := Freyd.matLift F) (Functor.isoWhiskerRight I.asEquivalence.counitIso (Freyd.matLift F)) _).trans ?_
  exact rank_congr ((matLiftIso F).app X) ((matLiftIso F).app Y) ((matLiftIso F).hom.naturality f).symm

section
variable (R : Type u) [Ring R] [SteinbergRankThree.Bundles.Curves.Length R]

def isShort : ObjectProperty (ModuleCat.{u} R) := fun V => Short R V

variable {R} in
theorem len_top_add {S : ShortComplex (ModuleCat.{u} R)} (h : S.ShortExact) : SteinbergRankThree.Bundles.Curves.Length.len (⊤ : Submodule R S.X₂) =
    SteinbergRankThree.Bundles.Curves.Length.len (⊤ : Submodule R S.X₁) + SteinbergRankThree.Bundles.Curves.Length.len (⊤ : Submodule R S.X₃) := by
  rw [← SteinbergRankThree.Bundles.Curves.len_ker_add_range S.g.hom, ← h.exact.moduleCat_range_eq_ker, LinearMap.range_eq_top.2 h.moduleCat_surjective_g,
    ← Submodule.map_top, SteinbergRankThree.Bundles.Curves.len_map h.moduleCat_injective_f]

instance : (isShort R).IsSerreClass where
  exists_zero := ⟨.of R PUnit, ModuleCat.isZero_of_subsingleton _, ⟨by simp [Subsingleton.elim (⊤ : Submodule R PUnit.{u + 1}) ⊥]⟩⟩
  prop_of_mono f _ h := ⟨fun e => h.1 (by rw [len_top_add (shortExact_cokernel f), e, top_add])⟩
  prop_of_epi f _ h := ⟨fun e => h.1 (by rw [len_top_add (shortExact_kernel f), e, add_top])⟩
  prop_X₂_of_shortExact h a b := ⟨len_top_add h ▸ ENNReal.add_ne_top.2 ⟨a.1, b.1⟩⟩

abbrev ShortMod := (isShort R).FullSubcategory

instance (V : ShortMod R) : Short R V.obj := V.2

instance : SemiLength (ShortMod R) where
  len V := rlen (⊤ : Submodule R V.obj)
  len_nonneg _ := ENNReal.toReal_nonneg
  len_add S h := (congrArg _ (len_top_add (h.map_of_exact (isShort R).ι))).trans (ENNReal.toReal_add S.X₁.2.1 S.X₃.2.1)

variable {R}

theorem ShortMod.len_eq (V : ShortMod R) : len V = rlen (⊤ : Submodule R V.obj) := rfl

theorem ShortMod.rank_eq {U V : ShortMod R} (f : U ⟶ V) : rank f = rlen (LinearMap.range f.hom.hom) := by
  have a := (ModuleCat.mono_iff_injective _).1 ((isShort R).ι.map_mono (image.ι f))
  have b := (ModuleCat.epi_iff_range_eq_top _).1 ((isShort R).ι.map_epi (factorThruImage f))
  conv_rhs => rw [← image.fac f]
  exact ((congrArg rlen (LinearMap.range_comp_of_range_eq_top _ b |>.trans (Submodule.map_top _).symm)).trans (SteinbergRankThree.Bundles.Curves.realLength_map a ⊤)).symm

end

theorem _root_.SteinbergRankThree.Bundles.Curves.Rank.realise {P : Type} [SmallCategory P] [Preadditive P] [Linear ℚ P] {good : ObjectProperty P} [HasSums good]
    (ρ : Rank good) : ∃ (D : LenCat ℚ) (Φ : good.FullSubcategory ⥤ D), Φ.Additive ∧ ∀ {X Y} (f : X ⟶ Y), rank (Φ.map f) = ρ.rk f.hom := by
  obtain ⟨R, Φ, h⟩ := ρ.model
  let F : good.FullSubcategory ⥤ ShortMod R := (isShort R).lift (good.ι ⋙ Φ) fun X => ⟨by
    have := h X.2 X.2 (𝟙 _)
    rw [Φ.map_id, ModuleCat.hom_id, LinearMap.range_id] at this
    exact this.trans_ne ENNReal.ofReal_ne_top⟩
  have : F.Additive := ⟨ObjectProperty.hom_ext _ Φ.map_add⟩
  obtain ⟨D, G, a, e⟩ := exists_copy F
  exact ⟨D, G, a, fun {X Y} f => (e f).trans <| (ShortMod.rank_eq _).trans <|
    (congrArg ENNReal.toReal (h X.2 Y.2 f.hom)).trans (ENNReal.toReal_ofReal (ρ.rk_nonneg X.2 Y.2 _))⟩

end SteinbergForms.Lifting
