import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ReducedPerfectField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.ExtRationalPointsAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfGeometricallyReduced

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveGroupVariety

variable {Z : Scheme.{0}} {f : Z ⟶ Spec (.of ℂ)}

abbrev TernaryPointOperation (f : Z ⟶ Spec (.of ℂ)) : Type 1 := ∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of ℂ)),
  SchemeHomOver t f → SchemeHomOver t f → SchemeHomOver t f → SchemeHomOver t f

def Natural (F : TernaryPointOperation f) : Prop := ∀ (T T' : Scheme.{0}) (t : T ⟶ Spec (.of ℂ)) (t' : T' ⟶ Spec (.of ℂ)) (ψ : T' ⟶ T)
  (hψ : ψ ≫ t = t') (x y z : SchemeHomOver t f), schemeHomOverComp ψ hψ (F T t x y z) =
    F T' t' (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y) (schemeHomOverComp ψ hψ z)

theorem op_ext [IsReduced Z] [LocallyOfFiniteType f] [IsSeparated f] {F G : TernaryPointOperation f} (hF : Natural F) (hG : Natural G)
    (h : ∀ x y z, F _ (𝟙 _) x y z = G _ (𝟙 _) x y z) (T : Scheme.{0}) (t : T ⟶ Spec (.of ℂ)) (x y z : SchemeHomOver t f) :
    F T t x y z = G T t x y z := by
  have : GeometricallyReduced f := GeometricallyReduced.of_isReduced_of_perfectField f
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian (pullback f f) := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f)
  have : IsReduced (pullback f f) := inferInstance
  have : IsReduced (pullback (pullback.fst f f ≫ f) f) := inferInstance
  let t₃ : pullback (pullback.fst f f ≫ f) f ⟶ Spec (.of ℂ) := pullback.snd _ _ ≫ f
  have : LocallyOfFiniteType t₃ := inferInstanceAs (LocallyOfFiniteType (pullback.snd (pullback.fst f f ≫ f) f ≫ f))
  let u₁ : SchemeHomOver t₃ f := ⟨pullback.fst _ _ ≫ pullback.fst f f, by rw [Category.assoc]; exact pullback.condition⟩
  let u₂ : SchemeHomOver t₃ f := ⟨pullback.fst _ _ ≫ pullback.snd f f, by
    rw [Category.assoc, ← pullback.condition (f := f) (g := f)]; exact pullback.condition⟩
  let u₃ : SchemeHomOver t₃ f := ⟨pullback.snd _ _, rfl⟩
  have key : F _ t₃ u₁ u₂ u₃ = G _ t₃ u₁ u₂ u₃ := by
    refine SchemeHomOver.ext_of_forall_point_of_isReduced_of_isAlgClosed ℂ _ _ fun p => ?_
    have := ((hF _ _ t₃ _ p.1 p.2 u₁ u₂ u₃).trans (h _ _ _)).trans (hG _ _ t₃ _ p.1 p.2 u₁ u₂ u₃).symm
    exact congrArg Subtype.val this
  let ψ : T ⟶ pullback (pullback.fst f f ≫ f) f :=
    pullback.lift (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) z.1 (by rw [pullback.lift_fst_assoc, x.2, z.2])
  have hψ : ψ ≫ t₃ = t := (pullback.lift_snd_assoc _ _ _ _).trans z.2
  have e₁ : schemeHomOverComp ψ hψ u₁ = x :=
    Subtype.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _))
  have e₂ : schemeHomOverComp ψ hψ u₂ = y :=
    Subtype.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _))
  have e₃ : schemeHomOverComp ψ hψ u₃ = z := Subtype.ext (pullback.lift_snd _ _ _)
  have := ((hF _ _ t₃ _ ψ hψ u₁ u₂ u₃).symm.trans (congrArg _ key)).trans (hG _ _ t₃ _ ψ hψ u₁ u₂ u₃)
  rwa [e₁, e₂, e₃] at this

def sub (δ : SchemeHomOver (pullback.fst f f ≫ f) f) {T : Scheme.{0}} {t : T ⟶ Spec (.of ℂ)} (x y : SchemeHomOver t f) :
    SchemeHomOver t f :=
  ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ δ.1, by rw [Category.assoc, δ.2, pullback.lift_fst_assoc, x.2]⟩

def const (o : SchemeHomOver (𝟙 _) f) {T : Scheme.{0}} (t : T ⟶ Spec (.of ℂ)) : SchemeHomOver t f :=
  ⟨t ≫ o.1, by rw [Category.assoc, o.2, Category.comp_id]⟩

theorem sub_natural (δ : SchemeHomOver (pullback.fst f f ≫ f) f) {T T' : Scheme.{0}} {t : T ⟶ Spec (.of ℂ)}
    {t' : T' ⟶ Spec (.of ℂ)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x y : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (sub δ x y) = sub δ (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y) := by
  refine Subtype.ext ?_
  change ψ ≫ pullback.lift x.1 y.1 _ ≫ δ.1 = pullback.lift (ψ ≫ x.1) (ψ ≫ y.1) _ ≫ δ.1
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]; exact (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, pullback.lift_snd]; exact (pullback.lift_snd _ _ _).symm

theorem const_natural (o : SchemeHomOver (𝟙 _) f) {T T' : Scheme.{0}} {t : T ⟶ Spec (.of ℂ)}
    {t' : T' ⟶ Spec (.of ℂ)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') : schemeHomOverComp ψ hψ (const o t) = const o t' := by
  refine Subtype.ext ?_
  change ψ ≫ t ≫ o.1 = t' ≫ o.1
  rw [← Category.assoc, hψ]

theorem const_id (o : SchemeHomOver (𝟙 _) f) : const o (𝟙 _) = o := Subtype.ext (Category.id_comp _)

theorem exists_law [IsReduced Z] [LocallyOfFiniteType f] [IsSeparated f] {V : Type} [AddCommGroup V]
    (pt : V → SchemeHomOver (𝟙 _) f) (hs : Function.Surjective pt) (δ : SchemeHomOver (pullback.fst f f ≫ f) f)
    (hδ : ∀ z w, sub δ (pt z) (pt w) = pt (z - w)) :
    ∃ L : RelativeGroupLaw ℂ f, L.IsCommutative ∧ ∀ z w, pt (z + w) = L.mul _ (pt z) (pt w) := by
  have ext : ∀ F G : TernaryPointOperation f, Natural F → Natural G →
      (∀ a b c, F _ (𝟙 _) (pt a) (pt b) (pt c) = G _ (𝟙 _) (pt a) (pt b) (pt c)) →
      ∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of ℂ)) (x y z : SchemeHomOver t f), F T t x y z = G T t x y z := by
    intro F G hF hG h
    refine op_ext hF hG fun x y z => ?_
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    obtain ⟨c, rfl⟩ := hs z
    exact h a b c
  refine ⟨{ mul := fun t x y => sub δ x (sub δ (const (pt 0) t) y)
            one := fun t => const (pt 0) t
            inv := fun t x => sub δ (const (pt 0) t) x
            mul_assoc := fun t x y z => ?_
            one_mul := fun t x => ?_
            mul_one := fun t x => ?_
            inv_mul_cancel := fun t x => ?_
            mul_natural := fun t t' ψ hψ x y => ?_ }, fun t x y => ?_, fun z w => ?_⟩
  · refine ext (fun _ t x y z => sub δ (sub δ x (sub δ (const (pt 0) t) y)) (sub δ (const (pt 0) t) z))
      (fun _ t x y z => sub δ x (sub δ (const (pt 0) t) (sub δ y (sub δ (const (pt 0) t) z)))) ?_ ?_ ?_ _ t x y z
    · intro _ _ _ _ _ _ _ _ _; simp only [sub_natural, const_natural]
    · intro _ _ _ _ _ _ _ _ _; simp only [sub_natural, const_natural]
    · intro a b c; simp only [const_id, hδ]; congr 1; abel
  · refine ext (fun _ t x _ _ => sub δ (const (pt 0) t) (sub δ (const (pt 0) t) x)) (fun _ _ x _ _ => x) ?_ ?_ ?_ _ t x x x
    · intro _ _ _ _ _ _ _ _ _; simp only [sub_natural, const_natural]
    · intro _ _ _ _ _ _ _ _ _; rfl
    · intro a b c; simp only [const_id, hδ]; congr 1; abel
  · refine ext (fun _ t x _ _ => sub δ x (sub δ (const (pt 0) t) (const (pt 0) t))) (fun _ _ x _ _ => x) ?_ ?_ ?_ _ t x x x
    · intro _ _ _ _ _ _ _ _ _; simp only [sub_natural, const_natural]
    · intro _ _ _ _ _ _ _ _ _; rfl
    · intro a b c; simp only [const_id, hδ]; congr 1; abel
  · refine ext (fun _ t x _ _ => sub δ (sub δ (const (pt 0) t) x) (sub δ (const (pt 0) t) x))
      (fun _ t _ _ _ => const (pt 0) t) ?_ ?_ ?_ _ t x x x
    · intro _ _ _ _ _ _ _ _ _; simp only [sub_natural, const_natural]
    · intro _ _ _ _ _ _ _ _ _; simp only [const_natural]
    · intro a b c; simp only [const_id, hδ]; congr 1; abel
  · simp only [sub_natural, const_natural]
  · refine ext (fun _ t x y _ => sub δ x (sub δ (const (pt 0) t) y))
      (fun _ t x y _ => sub δ y (sub δ (const (pt 0) t) x)) ?_ ?_ ?_ _ t x y x
    · intro _ _ _ _ _ _ _ _ _; simp only [sub_natural, const_natural]
    · intro _ _ _ _ _ _ _ _ _; simp only [sub_natural, const_natural]
    · intro a b c; simp only [const_id, hδ]; congr 1; abel
  · change pt (z + w) = sub δ (pt z) (sub δ (const (pt 0) (𝟙 _)) (pt w))
    rw [const_id, hδ, hδ]; congr 1; abel

end ProjectiveGroupVariety

theorem sGroup : DifferenceIsMorphism → SGroup := by
  intro h V _ n P I hP
  obtain ⟨δ, hδ, hpt⟩ := h V n P I hP
  have := I.closed
  have := I.integral
  have : IsProper (I.ι ≫ ProjSpace.π ℂ n) := inferInstance
  have : GeometricallyReduced (I.ι ≫ ProjSpace.π ℂ n) := GeometricallyReduced.of_isReduced_of_perfectField _
  obtain ⟨L, hc, hL⟩ := ProjectiveGroupVariety.exists_law I.pt I.surj ⟨δ, hδ⟩ fun z w => Subtype.ext (hpt z w)
  refine ⟨L, hc, ⟨L.smooth_of_geometricallyReduced_of_locallyOfFiniteType, inferInstance, fun s => ?_, ⟨L⟩⟩, hL⟩
  have : (I.ι ≫ ProjSpace.π ℂ n).base ⁻¹' {s} = Set.univ :=
    Set.eq_univ_of_forall fun x => Subsingleton.elim _ _
  rw [this]
  exact isConnected_univ

end AbelianMotives.ClassicalResults₂.SiegelFamily
