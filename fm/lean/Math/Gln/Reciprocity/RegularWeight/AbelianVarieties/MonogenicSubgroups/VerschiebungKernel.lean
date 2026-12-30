import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.EtaleOrMonogenic
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.AdjointComputation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.LocalTheorem
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace FrobeniusOntoTwistedKernel
def EtSurj : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X), IsLinearQuasiInvertible ρ → L.HasKernelDegreeAtPlace w ρ 1 →
  ∀ (Y₀ Z₀ Z₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g) (a : Y₀.X.A ⟶ Y.X.A) (b : Z₀.X.A ⟶ Z.X.A) (ρ₀ : Hom Y₀.X Z₀.X)
    (τ : L.FrobeniusTwistData₃ 1 Z₀ Z₀'), IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a → IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b → Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ →
    ∀ (Y₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g) (τY : L.FrobeniusTwistData₃ 1 Y₀ Y₀') (ρ₀' : Hom Y₀'.X Z₀'.X), τY.Map τ ρ₀ ρ₀' →
    (∃ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0) →
    ∀ (A : Type) [CommRing A] [Algebra (T ⧸ Ideal.span {(L.l : T)}) A] (y' : Y₀'.X.P A), L.KernelAtPlace w ρ₀' A y' →
      ∃ y : Y₀.X.P A, L.KernelAtPlace w ρ₀ A y ∧ Hom.app τY.F _ y = y'
theorem verschiebungKillsTwistedKernel_of (K : LocalIsogenyCalculus) (hM : StepKernelEtaleOrMonogenic) (hE : EtSurj) : VerschiebungTwistedKernel.VerschiebungKillsTwistedKernel := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm Y₀' τY ρ₀' hmap hx
  have h0 : (L.l : T ⧸ Ideal.span {(L.l : T)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(L.l : T)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have bcT := (K.bc O W L g T (T ⧸ Ideal.span {(L.l : T)}) (Ideal.Quotient.mk _)).2 Y Z Y Y₀ Z₀ Y₀ a b a oY oZ oY
  have hρ := bcT.2.2 ρ ρ₀ hm
  have hq₀ : IsLinearQuasiInvertible ρ₀ := hρ.2.1 hq
  have hdv₀ : L.DividesAtPlace w ρ₀ (L.mul Y₀ 1) :=
    (hρ.2.2.2.2.2 w (L.mul Y 1) (L.mul Y₀ 1) (IwahoriModel.DivisibilityAtPlaceDescent.mul_primePow_commute_baseChange L oY 1)).1 (hM O W L g Ω 𝒪 T E w hl Y Z ρ hq hd).1
  have oYt : IsActionBaseChange τY.σ Y₀ Y₀' τY.gA := ⟨τY.bc, τY.lin⟩
  have hs : τ.σ = τY.σ := RingHom.ext fun y => by rw [τ.hσ, τY.hσ]
  have oZt : IsActionBaseChange τY.σ Z₀ Z₀' τ.gA := by rw [← hs]; exact ⟨τ.bc, τ.lin⟩
  have bcS := (K.bc O W L g _ _ τY.σ).2 Y₀ Z₀ Y₀ Y₀' Z₀' Y₀' τY.gA τ.gA τY.gA oYt oZt oYt
  have hq' : IsLinearQuasiInvertible ρ₀' := (bcS.2.2 ρ₀ ρ₀' hmap).2.1 hq₀
  have dvR := K.dv O W L g (T ⧸ Ideal.span {(L.l : T)})
  have linV : IsOrderLinearHom Y₀'.i Y₀.i τY.V := ((K.tw O W L g _ h0).2.2 1 Y₀ Y₀' τY).2.1.1
  refine ((dvR.2.2.2.2.2 w Y₀' Z₀' Y₀ ρ₀' τY.V hq' linV).1).2 ?_
  have le₀ := ((dvR.2.2.2.2.2 w Y₀ Z₀ Y₀ ρ₀ (L.mul Y₀ 1) hq₀ (IwahoriModel.IsogenyAtPlaceCancellation.mul_lin L Y₀ 1)).1).1 hdv₀
  intro A _ _ y' hy'
  obtain ⟨y, hy, rfl⟩ := hE O W L g Ω 𝒪 T E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm Y₀' τY ρ₀' hmap hx A y' hy'
  refine ⟨?_, hy'.2⟩
  rw [← Hom.comp_app, τY.VF]
  exact (le₀ A y hy).1
end FrobeniusOntoTwistedKernel
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace TwistedAlgebraPoints
def TwAlg {R : Type} [CommRing R] (_σ : R →+* R) (A : Type) : Type := A
instance twistAlgebra_commRing {R : Type} [CommRing R] (σ : R →+* R) (A : Type) [CommRing A] : CommRing (TwAlg σ A) := ‹CommRing A›
instance twistAlgebra_algebra {R : Type} [CommRing R] (σ : R →+* R) (A : Type) [CommRing A] [Algebra R A] :
    Algebra R (TwAlg σ A) := ((algebraMap R A).comp σ).toAlgebra
theorem specMap_comp_specMap₇ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spm g ≫ spm f = spm (g.comp f) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
theorem baseChange_point_map_app {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {φ : R →+* R'} {X Y : AbS R g}
    {X' Y' : AbS R' g} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A} {S : SmallScheme₄} {t' : S ⟶ Sp R'}
    (eX : X'.Pt t' ≃+ X.Pt (t' ≫ spm φ)) (heX : ∀ x, (eX x).1 = x.1 ≫ gX)
    (eY : Y'.Pt t' ≃+ Y.Pt (t' ≫ spm φ)) (heY : ∀ y, (eY y).1 = y.1 ≫ gY)
    (f : Hom X Y) (f' : Hom X' Y') (hf : Hom.m f' ≫ gY = gX ≫ Hom.m f) (x : X'.Pt t') :
    eY (Hom.app f' _ x) = Hom.app f _ (eX x) :=
  Subtype.ext (by rw [heY, Hom.app_val, Hom.app_val, heX, Category.assoc, hf, Category.assoc])
theorem pr_baseChange_iff (L : SplitPlaceIdempotents O W) (w : W) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {φ : R →+* R'}
    {X : AbelianSchemeWithAction O R g} {X' : AbelianSchemeWithAction O R' g} {a : X'.X.A ⟶ X.X.A} {S : SmallScheme₄} {t' : S ⟶ Sp R'}
    (lin : ∀ b, Hom.m (End.h (X'.i b)) ≫ a = a ≫ Hom.m (End.h (X.i b)))
    (e : X'.X.Pt t' ≃+ X.X.Pt (t' ≫ spm φ)) (he : ∀ x, (e x).1 = x.1 ≫ a) (x : X'.X.Pt t') :
    L.IsPrimaryPoint X' w x ↔ L.IsPrimaryPoint X w (e x) := by
  have hact : ∀ b y, orderActionOnPoints X.i b (e y) = e (orderActionOnPoints X'.i b y) := fun b y => (baseChange_point_map_app e he e he _ _ (lin b) y).symm
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨n, by rw [← map_nsmul, h1, map_zero], by rw [hact, h2, map_zero]⟩
  · rintro ⟨n, h1, h2⟩
    refine ⟨n, e.injective ?_, e.injective ?_⟩
    · rw [map_nsmul, h1, map_zero]
    · rw [← hact, h2, map_zero]
theorem primary_restrict (L : SplitPlaceIdempotents O W) (w : W) {R : Type} [CommRing R] {g : ℕ} {X : AbelianSchemeWithAction O R g} {S S' : SmallScheme₄}
    {t : S ⟶ Sp R} {t' : S' ⟶ Sp R} (ψ : S' ⟶ S) (h : ψ ≫ t = t') {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) :
    L.IsPrimaryPoint X w (Pt.res X.X ψ h x) := by
  obtain ⟨n, h1, h2⟩ := hx
  refine ⟨n, by rw [← map_nsmul, h1, map_zero], ?_⟩
  rw [orderActionOnPoints, Hom.app_res, ← orderActionOnPoints, h2, map_zero]
theorem primary_nsmul₂ (L : SplitPlaceIdempotents O W) (w : W) {R : Type} [CommRing R] {g : ℕ} {X : AbelianSchemeWithAction O R g} {S : SmallScheme₄}
    {t : S ⟶ Sp R} {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) (k : ℕ) : L.IsPrimaryPoint X w (k • x) := by
  obtain ⟨n, h1, h2⟩ := hx
  refine ⟨n, by rw [smul_comm, h1, smul_zero], ?_⟩
  rw [orderActionOnPoints, map_nsmul, ← orderActionOnPoints, h2, smul_zero]
end TwistedAlgebraPoints
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace EtaleFrobeniusSurjective
open TwistedAlgebraPoints
theorem etSurj (K : LocalIsogenyCalculus) (hM : StepKernelEtaleOrMonogenic) : FrobeniusOntoTwistedKernel.EtSurj := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm Y₀' τY ρ₀'
    hmap hx A _ _ y' hy'
  have h0 : (L.l : T ⧸ Ideal.span {(L.l : T)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(L.l : T)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hle : Ideal.span {(L.l : T)} ≤ maximalIdeal T := (Ideal.span_singleton_le_iff_mem _).2 hl
  have : Nontrivial (T ⧸ Ideal.span {(L.l : T)}) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top hle)
  haveI : IsLocalRing (T ⧸ Ideal.span {(L.l : T)}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have bcT := (K.bc O W L g T (T ⧸ Ideal.span {(L.l : T)}) (Ideal.Quotient.mk _)).2 Y Z Y Y₀ Z₀ Y₀ a b a oY oZ oY
  have hρ := bcT.2.2 ρ ρ₀ hm
  have hq₀ : IsLinearQuasiInvertible ρ₀ := hρ.2.1 hq
  have hdv₀ : L.DividesAtPlace w ρ₀ (L.mul Y₀ 1) :=
    (hρ.2.2.2.2.2 w (L.mul Y 1) (L.mul Y₀ 1) (IwahoriModel.DivisibilityAtPlaceDescent.mul_primePow_commute_baseChange L oY 1)).1 (hM O W L g Ω 𝒪 T E w hl Y Z ρ hq hd).1
  have dvR := K.dv O W L g (T ⧸ Ideal.span {(L.l : T)})
  have le₀ := ((dvR.2.2.2.2.2 w Y₀ Z₀ Y₀ ρ₀ (L.mul Y₀ 1) hq₀ (IwahoriModel.IsogenyAtPlaceCancellation.mul_lin L Y₀ 1)).1).1 hdv₀
  have hdg₀ : L.HasKernelDegreeAtPlace w ρ₀ 1 := hρ.2.2.2.1 w 1 inferInstance hd
  obtain ⟨B, _, _, x₀, hfin, hfree, hrk, hrep⟩ := hdg₀
  have hs : τ.σ = τY.σ := RingHom.ext fun y => by rw [τ.hσ, τY.hσ]
  have oZt : IsActionBaseChange τY.σ Z₀ Z₀' τ.gA := by rw [← hs]; exact ⟨τ.bc, τ.lin⟩
  obtain ⟨eY, heY⟩ := bcPt_holds _ _ τY.σ g Y₀.X Y₀'.X τY.gA τY.bc (Sp A)
    (spm (algebraMap (T ⧸ Ideal.span {(L.l : T)}) A))
  obtain ⟨eZ, heZ⟩ := bcPt_holds _ _ τY.σ g Z₀.X Z₀'.X τ.gA oZt.bc (Sp A)
    (spm (algebraMap (T ⧸ Ideal.span {(L.l : T)}) A))
  have hTw : 𝟙 _ ≫ (spm (algebraMap (T ⧸ Ideal.span {(L.l : T)}) A) ≫ spm τY.σ) =
      spm (algebraMap (T ⧸ Ideal.span {(L.l : T)}) (TwAlg τY.σ A)) := by
    rw [Category.id_comp, specMap_comp_specMap₇]; rfl
  have hzK : L.KernelAtPlace w ρ₀ (TwAlg τY.σ A) (Pt.res Y₀.X (𝟙 _) hTw (eY y')) := by
    refine ⟨?_, primary_restrict L w _ _ ((pr_baseChange_iff L w τY.lin eY heY y').1 hy'.2)⟩
    erw [Hom.app_res ρ₀ (𝟙 _) hTw (eY y')]
    rw [← baseChange_point_map_app eY heY eZ heZ ρ₀ ρ₀' hmap, hy'.1, map_zero]
    exact map_zero _
  have hker : ∀ t ∈ Ideal.span {(L.l : T)}, algebraMap T (ResidueField 𝒪) t = 0 := fun t ht => by
    rw [IsScalarTower.algebraMap_apply T 𝒪 (ResidueField 𝒪)]
    exact (residue_eq_zero_iff _).2 (map_nonunit (algebraMap T 𝒪) t (hle ht))
  letI : Algebra (T ⧸ Ideal.span {(L.l : T)}) (ResidueField 𝒪) :=
    (Ideal.Quotient.lift _ (algebraMap T (ResidueField 𝒪)) hker).toAlgebra
  have hK : ∀ r ∈ maximalIdeal (T ⧸ Ideal.span {(L.l : T)}), algebraMap _ (ResidueField 𝒪) r = 0 := by
    intro r hr
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
    have ht : t ∈ maximalIdeal T := (mem_maximalIdeal t).2 fun hu => (mem_maximalIdeal _).1 hr (hu.map _)
    show Ideal.Quotient.lift _ (algebraMap T (ResidueField 𝒪)) hker (Ideal.Quotient.mk _ t) = 0
    rw [Ideal.Quotient.lift_mk, IsScalarTower.algebraMap_apply T 𝒪 (ResidueField 𝒪)]
    exact (residue_eq_zero_iff _).2 (map_nonunit (algebraMap T 𝒪) t ht)
  obtain ⟨x, hxK, hx0⟩ := hx
  obtain ⟨e₁, he₁⟩ := bcPt_holds _ _ (Ideal.Quotient.mk (Ideal.span {(L.l : T)})) g Y.X Y₀.X a oY.bc
    (Sp (ResidueField 𝒪)) (spm (algebraMap (T ⧸ Ideal.span {(L.l : T)}) (ResidueField 𝒪)))
  obtain ⟨f₁, hf₁⟩ := bcPt_holds _ _ (Ideal.Quotient.mk (Ideal.span {(L.l : T)})) g Z.X Z₀.X b oZ.bc
    (Sp (ResidueField 𝒪)) (spm (algebraMap (T ⧸ Ideal.span {(L.l : T)}) (ResidueField 𝒪)))
  have hT1 : 𝟙 _ ≫ spm (algebraMap T (ResidueField 𝒪)) =
      spm (algebraMap (T ⧸ Ideal.span {(L.l : T)}) (ResidueField 𝒪)) ≫ spm (Ideal.Quotient.mk _) := by
    rw [Category.id_comp, specMap_comp_specMap₇]; exact congrArg spm (RingHom.ext fun t => rfl)
  obtain ⟨x₁, hex⟩ := e₁.surjective (Pt.res Y.X (𝟙 _) hT1 x)
  have hx₁K : L.KernelAtPlace w ρ₀ (ResidueField 𝒪) x₁ := by
    refine ⟨f₁.injective ?_, (pr_baseChange_iff L w oY.lin e₁ he₁ x₁).2 (by rw [hex]; exact primary_restrict L w _ _ hxK.2)⟩
    rw [baseChange_point_map_app e₁ he₁ f₁ hf₁ ρ ρ₀ hm, hex]
    erw [Hom.app_res ρ (𝟙 _) hT1 x]
    rw [hxK.1, map_zero]
    exact (map_zero _).symm
  have hx₁0 : x₁ ≠ 0 := fun h => hx0 (by
    have h3 : Pt.res Y.X (𝟙 _) hT1 x = Pt.res Y.X (𝟙 _) hT1 0 := by
      rw [← hex, h, map_zero]; exact (map_zero _).symm
    have h4 := congrArg Subtype.val h3
    rw [Pt.res_val, Pt.res_val, Category.id_comp, Category.id_comp] at h4
    exact Subtype.ext h4)
  have hlx : L.l • x₁ = 0 := by
    have h1 := (le₀ _ x₁ hx₁K).1
    have hid : Hom.app (Hom.id Y₀.X) _ x₁ = x₁ := Subtype.ext (Category.comp_id _)
    rwa [SplitPlaceIdempotents.mul, Hom.app_nsmul, hid, pow_one] at h1
  haveI := Fact.mk L.prime
  have hord : addOrderOf x₁ = L.l := addOrderOf_eq_prime hlx hx₁0
  have hkw : ∀ k : ℕ, L.KernelAtPlace w ρ₀ (ResidueField 𝒪) (k • x₁) := fun k =>
    ⟨by rw [map_nsmul, hx₁K.1, smul_zero], primary_nsmul₂ L w hx₁K.2 k⟩
  choose χ hχ using fun i : Fin (Module.finrank (T ⧸ Ideal.span {(L.l : T)}) B) => (hrep (ResidueField 𝒪) ((i : ℕ) • x₁)).1.1 (hkw i)
  have hlt : ∀ i : Fin (Module.finrank (T ⧸ Ideal.span {(L.l : T)}) B), (i : ℕ) ∈ Set.Iio (addOrderOf x₁) := fun i => by
    rw [hord]; exact lt_of_lt_of_eq i.isLt (hrk.trans (pow_one _))
  have hχi : Function.Injective χ := fun i j hij => by
    have e1 : (i : ℕ) • x₁ = (j : ℕ) • x₁ := by rw [← hχ i, ← hχ j, hij]
    exact Fin.ext (nsmul_injOn_Iio_addOrderOf (hlt i) (hlt j) e1)
  obtain ⟨hA, hhA⟩ := (hrep (TwAlg τY.σ A) _).1.1 hzK
  obtain ⟨yA, hyA⟩ := FrobeniusLift₂.frobLift L.prime h0 τY.σ (fun y => by rw [τY.hσ, pow_one]) B (ResidueField 𝒪) hK χ hχi
    A (hA.toRingHom : B →+* A) (fun r => hA.commutes r)
  obtain ⟨σ', hσ'⟩ : ∃ σ' : A →+* A, ∀ u, σ' u = u ^ L.l ^ 1 := by
    rcases subsingleton_or_nontrivial A with hA1 | hA1
    · exact ⟨RingHom.id A, fun _ => Subsingleton.elim _ _⟩
    · have hlA : (L.l : A) = 0 := by
        rw [← map_natCast (algebraMap (T ⧸ Ideal.span {(L.l : T)}) A), h0, map_zero]
      haveI : CharP A L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 hlA
      exact ⟨frobenius A L.l, fun u => by rw [pow_one]; rfl⟩
  refine ⟨P.map Y₀.X yA x₀, (hrep A _).1.2 ⟨yA, rfl⟩, Subtype.ext (τY.bc.pb.hom_ext ?_ ?_)⟩
  · rw [τY.frob A σ' _ hσ']
    have e1 : (P.map Y₀.X hA x₀).1 = y'.1 ≫ τY.gA := by
      rw [hhA]; exact (Category.id_comp _).trans (heY y')
    rw [← e1]
    have e2 : σ'.comp yA.toRingHom = (hA.toRingHom : B →+* A) :=
      RingHom.ext fun u => by rw [RingHom.comp_apply, hσ', pow_one]; exact hyA u
    show spm σ' ≫ spm yA.toRingHom ≫ x₀.1 = spm hA.toRingHom ≫ x₀.1
    rw [← Category.assoc, specMap_comp_specMap₇, e2]
    rfl
  · rw [(Hom.app τY.F _ _).2, y'.2]
end EtaleFrobeniusSurjective
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open IwahoriModel
namespace VerschiebungStepImplications
theorem frobenius_kernel_surjective_of_etale (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hM : StepKernelEtaleOrMonogenic) : FrobeniusOntoTwistedKernel.EtSurj :=
  EtaleFrobeniusSurjective.etSurj K hM
theorem fwdCore_of_monogenic (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hM : StepKernelEtaleOrMonogenic) : VerschiebungTwistedKernel.FwdCore :=
  VerschiebungForwardImplication.fwdCore K hM
end VerschiebungStepImplications
theorem verschiebung_step_holds (K : IwahoriModel.LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hM : StepKernelEtaleOrMonogenic) : StepHasNonzeroResiduePoint :=
  VerschiebungStepEquivalence.verschiebung_step_of_both_directions (VerschiebungTwistedKernel.fwd_of hM (VerschiebungStepImplications.fwdCore_of_monogenic K hF hG hS hM))
    (VerschiebungTwistedKernel.verschiebung_step_of_kills_twisted_kernel K (FrobeniusOntoTwistedKernel.verschiebungKillsTwistedKernel_of K hM (VerschiebungStepImplications.frobenius_kernel_surjective_of_etale K hF hG hS hM)))
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace TangentKernelTwoVectors
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel
def TangentKernelAtPlace : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (u : W) (M : ℕ) (X X' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ M X X') (d : X'.X.Lie), 1 ≤ M → L.HasHeightAndDimension X →
  ∀ (c : Cl.Pic X.X.A) (t : ℕ), ¬ L.l ∣ t → IsPol X c t →
  L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c u) X κ → Module.finrank κ (L.TangentKernelAt u X' d τ.V) ≤ 1
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem grp_ker {g' : ℕ} {X : AbS κ g} {Y : AbS κ g'} {S : PointSubfunctor X} (hS : S.IsGrp) (h : Hom X Y) : (S.ker h).IsGrp :=
  fun T _ _ => ⟨⟨(hS T).1, map_zero _⟩, fun x y hx hy => ⟨(hS T).2 x y hx.1 hy.1, by rw [map_sub, hx.2, hy.2, sub_zero]⟩⟩
theorem two_vec {V : Type} [AddCommGroup V] [Module κ V] {U : Submodule κ V} (h : 2 ≤ Module.finrank κ U) :
    ∃ b : Fin 2 → V, LinearIndependent κ b ∧ ∀ i, b i ∈ U := by
  haveI : Module.Finite κ U := Module.finite_of_finrank_pos (by omega)
  let B := Module.finBasis κ U
  refine ⟨fun i => (B (Fin.castLE h i) : V), ?_, fun i => (B _).2⟩
  exact (B.linearIndependent.comp _ (Fin.castLE_injective h)).map' U.subtype (Submodule.ker_subtype U)
end TangentKernelTwoVectors
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace TangentKernelCodimension
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem le_one_of_inf {V : Type} [AddCommGroup V] [Module κ V] {P T U : Submodule κ V} (hP : 0 < Module.finrank κ P)
    (hT : T ≤ P) (hU : U ≤ P) (hr : Module.finrank κ P ≤ Module.finrank κ T + 1) (hi : T ⊓ U = ⊥) :
    Module.finrank κ U ≤ 1 := by
  have : Module.Finite κ P := Module.finite_of_finrank_pos hP
  have : FiniteDimensional κ T := Submodule.finiteDimensional_of_le hT
  have : FiniteDimensional κ U := Submodule.finiteDimensional_of_le hU
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq T U
  have h2 : Module.finrank κ (T ⊔ U : Submodule κ V) ≤ Module.finrank κ P :=
    Submodule.finrank_mono (sup_le hT hU)
  rw [hi, finrank_bot] at h1
  omega
theorem finrank_tangentKernel_le_one (hl : (L.l : κ) = 0) {Z Y : AbelianSchemeWithAction O κ g} {w : W} (dZ : Z.X.Lie) (ρ : Hom Z.X Y.X)
    (hdg : L.HasKernelDegreeAtPlace w ρ 1) : Module.finrank κ (L.TangentKernelAt w Z dZ ρ) ≤ 1 := by
  by_contra hlt
  obtain ⟨b, hb, hbU⟩ := UnitaryVanishing.TangentKernelTwoVectors.two_vec (U := L.TangentKernelAt w Z dZ ρ) (by omega)
  have hT : ∀ i, TanIn dZ (L.KernelAtPlace w ρ) (b i) := fun i =>
    (IwahoriModel.DifferentialTangentAction.mem_tangentKernelAt_iff L hl Z dZ ρ w (b i)).1 (hbU i)
  have hlow := IwahoriModel.ModuliPoints.tangent_lower_bound_holds κ L.l g (L.l ^ 1) 2 Z.X dZ _ b L.prime hl (IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp (L := L) Z w ρ) hdg hb hT
  have h2 := L.prime.two_le
  rw [pow_one, pow_two] at hlow
  nlinarith
theorem finrank_lie_le_finrank_tangentKernel_add_one (hl : (L.l : κ) = 0) {X Z Y : AbelianSchemeWithAction O κ g} {w : W} (d : X.X.Lie) (φ : Hom X.X Z.X)
    (hφ : IsOrderLinearHom X.i Z.i φ) (ρ : Hom Z.X Y.X) (hdg : L.HasKernelDegreeAtPlace w ρ 1)
    (hT : L.TangentKernelAt w X d (Hom.comp ρ φ) = L.LieAlgebraPart w X d) :
    Module.finrank κ (L.LieAlgebraPart w X d) ≤ Module.finrank κ (L.TangentKernelAt w X d φ) + 1 := by
  obtain ⟨dZ⟩ := (lieEx_holds κ g Z.X).1
  obtain ⟨dY⟩ := (lieEx_holds κ g Y.X).1
  have := d.fin
  have := dZ.fin
  let f : L.LieAlgebraPart w X d →ₗ[κ] dZ.V := (IsogenyCorrespondence.HomDifferentials.dif d dZ φ).domRestrict (L.LieAlgebraPart w X d)
  have hrange : LinearMap.range f ≤ L.TangentKernelAt w Z dZ ρ := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w Z dZ dY ρ]
    refine ⟨IwahoriModel.KernelTangentVectors.lie_map L hl hφ (IsogenyCorrespondence.HomDifferentials.dif_spec d dZ φ) hv, ?_⟩
    have hv' : v ∈ L.TangentKernelAt w X d (Hom.comp ρ φ) := hT ▸ hv
    rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w X d dY (Hom.comp ρ φ), IsogenyCorrespondence.HomDifferentials.dif_comp d dZ dY φ ρ] at hv'
    exact hv'.2
  have hsub : (LinearMap.ker f).map (L.LieAlgebraPart w X d).subtype ≤ L.TangentKernelAt w X d φ := by
    rintro _ ⟨⟨v, hv⟩, hk, rfl⟩
    rw [IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w X d dZ φ]
    exact ⟨hv, hk⟩
  have hker : Module.finrank κ (LinearMap.ker f) ≤ Module.finrank κ (L.TangentKernelAt w X d φ) := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) (LinearMap.ker f))]
    exact Submodule.finrank_mono hsub
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank κ (LinearMap.range f) ≤ 1 :=
    (Submodule.finrank_mono hrange).trans (finrank_tangentKernel_le_one hl dZ ρ hdg)
  omega
end TangentKernelCodimension
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace MultiplicativeTangentKernel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
def TanAt0 (L : SplitPlaceIdempotents O W) (u : W) (X₀ : AbelianSchemeWithAction O κ g) : Prop := ∀ (M : ℕ) (X₀' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ M X₀ X₀')
  (d : X₀'.X.Lie), 1 ≤ M → Module.finrank κ (L.TangentKernelAt u X₀' d τ.V) ≤ 1
def HasMultiplicativePartAt (L : SplitPlaceIdempotents O W) (u : W) {M : ℕ} {X₀ X₀' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ M X₀ X₀') (d : X₀'.X.Lie) : Prop :=
  ∃ (Z Y : AbelianSchemeWithAction O κ g) (φ : Hom X₀'.X Z.X) (ρ : Hom Z.X Y.X), IsOrderLinearHom X₀'.i Z.i φ ∧ L.HasKernelDegreeAtPlace u ρ 1 ∧
    L.TangentKernelAt u X₀' d (Hom.comp ρ φ) = L.LieAlgebraPart u X₀' d ∧ L.TangentKernelAt u X₀' d φ ⊓ L.TangentKernelAt u X₀' d τ.V = ⊥
theorem tan_of_mult (hl : (L.l : κ) = 0) {u : W} {M : ℕ} {X₀ X₀' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ M X₀ X₀')
    (d : X₀'.X.Lie) (h : HasMultiplicativePartAt L u τ d) : Module.finrank κ (L.TangentKernelAt u X₀' d τ.V) ≤ 1 := by
  obtain ⟨Z, Y, φ, ρ, hφ, hdg, hT, hi⟩ := h
  rcases Nat.eq_zero_or_pos (Module.finrank κ (L.LieAlgebraPart u X₀' d)) with h0 | h0
  · have := d.fin
    exact (Submodule.finrank_mono (inf_le_left : L.TangentKernelAt u X₀' d τ.V ≤ L.LieAlgebraPart u X₀' d)).trans (by omega)
  · exact TangentKernelCodimension.le_one_of_inf h0 inf_le_left inf_le_left (TangentKernelCodimension.finrank_lie_le_finrank_tangentKernel_add_one hl d φ hφ ρ hdg hT) hi
theorem hasMultiplicativePartAt_of_dvd (hl : (L.l : κ) = 0) {u : W} {M : ℕ} {X₀ X₀' X'' Z Y : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ M X₀ X₀')
    (d : X₀'.X.Lie) (τ₁ : L.FrobeniusTwistData₃ 1 X₀' X'') (φ : Hom X₀'.X Z.X) (hφ : IsOrderLinearHom X₀'.i Z.i φ) (ρ : Hom Z.X Y.X)
    (hdg : L.HasKernelDegreeAtPlace u ρ 1) (hdv : L.DividesAtPlace u τ₁.F (Hom.comp ρ φ)) (hi : L.TangentKernelAt u X₀' d φ ⊓ L.TangentKernelAt u X₀' d τ.V = ⊥) :
    HasMultiplicativePartAt L u τ d :=
  ⟨Z, Y, φ, ρ, hφ, hdg, IwahoriModel.FrobeniusKernelOrder.tangentKernel_eq_lie_of_frobenius_dvdAt L hl τ₁ d u (Hom.comp ρ φ) hdv, hi⟩
end MultiplicativeTangentKernel
end UnitaryVanishing
end
end
