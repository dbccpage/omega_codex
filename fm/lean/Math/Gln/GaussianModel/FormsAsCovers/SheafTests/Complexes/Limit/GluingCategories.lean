import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.CompactFunctor
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.ExactFunctorExtension
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.SmallCategories
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits RamanujanBound RamanujanBound.Enlarge
variable {G : Type} {P : Type 1} [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P] {A : Bool → Type 1} [∀ k, Category.{0} (A k)] [∀ k, Abelian (A k)]
  [∀ k, Linear ℚ (A k)] [∀ k, ELength (A k)] (F : ∀ k, P ⥤ A k) [∀ k, (F k).Additive] (X : G → P) (Q : ∀ k, ObjectProperty (A k)) [∀ k, (Q k).IsSerreClass]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts preservesBinaryBiproducts_of_preservesBiproducts

theorem ℓ_congr {B : Type*} [Category.{0} B] [Abelian B] [ELength B] {X Y : B} (e : X ≅ Y) : ℓ X = ℓ Y := (le_of_epi e.inv).antisymm (le_of_epi e.hom)

structure IsBounded {A : Type 1} [Category.{0} A] [Abelian A] [ELength A] (Q : ObjectProperty A) : Prop where
  finite {Y : A} : Q Y → ℓ Y ≠ ⊤
  small : ∃ (κ : Type) (X : κ → A), ∀ Y, Q Y → ∃ k, Nonempty (X k ≅ Y)
  copresent : ∃ N : A, Injective N ∧ ∀ Y, Q Y → ∃ (i : Y ⟶ N) (l : End N) (w : i ≫ l = 0), Mono i ∧ (ShortComplex.mk i l w).Exact

theorem exists_common (b : ∀ k, IsBounded (Q k)) (q : ∀ k a, Q k ((F k).obj (X a)))
    (same : ∀ {U V} (f : U ⟶ V), ℓ (Abelian.image ((F true).map f)) = ℓ (Abelian.image ((F false).map f))) :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (Φ : ∀ k, A k ⥤ ModuleCat.{0} R) (_ : ∀ k, (Φ k).Additive), (∀ k, (Φ k).PreservesHomology) ∧
      (∀ k Y, Q k Y → elen ((Φ k).obj Y) = ℓ Y) ∧ ∃ e : ∀ a, (Φ true).obj ((F true).obj (X a)) ≅ (Φ false).obj ((F false).obj (X a)),
        ∀ a b (f : X a ⟶ X b), (Φ true).map ((F true).map f) ≫ (e b).hom = (e a).hom ≫ (Φ false).map ((F false).map f) := by
  choose C _ _ _ ι _ _ _ _ _ im using fun k => let ⟨_, X, h⟩ := (b k).small; exists_small (Q k) X h
  choose N _ pres using fun k => (b k).copresent
  have mem k c : Q k ((ι k).obj c) := im k ▸ (ι k).obj_mem_essImage c
  have _ k : (ι k).essImage.IsSerreClass := by rw [im]; infer_instance
  let _ k : SemiLength (C k) := ⟨fun c => (ℓ ((ι k).obj c)).toReal, by simp, fun T t =>
    (congrArg _ (ℓ_add (t.map_of_exact (ι k)))).trans (ENNReal.toReal_add ((b k).finite (mem ..)) ((b k).finite (mem ..)))⟩
  have lift k : ∃ L : Sums F X ⥤ C k, Nonempty (L ⋙ ι k ≅ Sums.proj F X k) := ⟨_, ⟨Functor.essImage.liftFunctorCompIso _ _ fun ⟨x⟩ => by
    rw [im]
    induction x with
    | zero => exact (Q k).prop_of_isZero ((F k).map_isZero (isZero_zero P))
    | leaf a => exact q k a
    | node x y a b => exact (Q k).prop_of_iso ((F k).mapBiprod ..).symm ((Q k).prop_biprod a b)⟩⟩
  choose L i using lift
  replace i k := (i k).some
  have _ k : (L k).Additive := have := Functor.additive_of_iso (i k).symm; Functor.additive_of_comp_faithful _ (ι k)
  have rk k {x y} (f : x ⟶ y) : rank ((L k).map f) = (ℓ (Abelian.image (f.1 k))).toReal := congrArg ENNReal.toReal <| ℓ_congr <|
    (PreservesImage.iso (ι k) _).symm ≪≫ (Abelian.imageIsoImage _).symm ≪≫
      Abelian.im.mapIso (Arrow.isoMk' _ (f.1 k) ((i k).app x) ((i k).app y) ((i k).hom.naturality f).symm)
  obtain ⟨g, h⟩ := Hall.exists_generic ℚ (L true) (L false)
  have : ∀ x, IsIso (g.app x) := h.isIso fun {x y} f => by
    obtain ⟨n, z, u, e⟩ := f.2
    have k : (n : ℚ) • f = Sums.of u := Subtype.ext (funext fun k => (e k).symm)
    have s j : rank ((L j).map f) = rank ((L j).map (Sums.of (x := x) (y := y) u)) := by rw [← k, Functor.map_smul, rank_smul]; simpa
    rw [s, s, rk, rk]; exact congrArg _ (same u)
  obtain ⟨J, ⟨iso⟩⟩ : ∃ J : ∀ k, LenFunctor ℚ (C k) g.D 1, Nonempty (L true ⋙ (J true).toFunctor ≅ L false ⋙ (J false).toFunctor) :=
    ⟨fun | true => g.J | false => g.J', ⟨NatIso.ofComponents (fun x => asIso (g.app x)) g.naturality⟩⟩
  obtain ⟨R, _, _, _, E, _, _, compact, l⟩ := exists_compact g.D
  have := E.preservesFiniteLimits_of_preservesHomology
  have := E.preservesFiniteColimits_of_preservesHomology
  have left (k : Bool) : PreservesFiniteLimits ((J k).toFunctor ⋙ E) := @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ (J k).leftExact _
  have right (k : Bool) : PreservesFiniteColimits ((J k).toFunctor ⋙ E) := @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ (J k).rightExact _
  obtain ⟨S, _, _, ρ, t, ex⟩ := exists_extension ι N (fun k => (J k).toFunctor ⋙ E) (fun k c => pres k _ (mem k c)) fun k _ _ _ f => compact fun a => (J k).map (f a)
  choose Φ _ _ j using ex
  replace j k := (j k).some
  obtain ⟨_, l'⟩ := t.exists_length
  have : Nonempty g.D := HasZeroObject.zero.nonempty
  obtain ⟨T, ring, alg, big, H, _, _, l''⟩ := exists_complete fun d => (ModuleCat.restrictScalars ρ).obj (E.obj d)
  let e k : Sums.proj F X k ⋙ Φ k ≅ (L k ⋙ (J k).toFunctor) ⋙ E ⋙ ModuleCat.restrictScalars ρ :=
    Functor.isoWhiskerRight (i k).symm _ ≪≫ Functor.isoWhiskerLeft (L k) (j k).symm
  let e := Functor.isoWhiskerRight (e true ≪≫ Functor.isoWhiskerRight iso _ ≪≫ (e false).symm) H
  refine ⟨T, ring, alg, big, fun k => Φ k ⋙ H, fun _ => inferInstance, fun k => ?_, fun k Y m => ?_, ?_⟩
  · exact Functor.preservesHomology_of_map_exact _ fun _ t => (t.map (Φ k)).map H
  swap; · exact ⟨fun a => e.app ⟨.leaf a⟩, fun a b f => e.hom.naturality (Sums.of (x := ⟨.leaf a⟩) (y := ⟨.leaf b⟩) f)⟩
  obtain ⟨c, ⟨u⟩⟩ := (im k).ge _ m
  refine (objectLength_congr (H.mapIso ((j k).app c ≪≫ (Φ k).mapIso u).symm)).trans ((l'' _).trans ?_)
  rw [l', l, len_obj (J k).toFunctor, one_mul, ← ℓ_congr u]
  exact ENNReal.ofReal_toReal ((b k).finite (mem k c))

end FormsAsCovers.Tests.Limit
