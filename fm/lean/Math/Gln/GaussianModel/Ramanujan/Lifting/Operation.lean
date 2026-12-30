import Gln.GaussianModel.Ramanujan.Lifting.TorsionSpaces
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.LinearAlgebra.Multilinear.Curry

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits

variable {Λ : Type} [CommRing Λ] {T T' C C' : Cat Λ} {a b c ν ν' : ℝ}

structure IsLen (F : T ⥤ C) (c : ℝ) : Prop where
  additive : F.Additive
  linear : F.Linear Λ
  short {X Y Z : T} {f : X ⟶ Y} {g : Y ⟶ Z} : Short f g → Short (F.map f) (F.map g)
  len_obj (X : T) : len (F.obj X) = c * len X

theorem IsLen.preserves {F : T ⥤ C} (h : IsLen F c) : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  have := h.additive
  (F.exact_tfae.out 1 4).1 fun (S : ShortComplex T) (s : S.ShortExact) => (h.short (short_of s)).shortExact

theorem IsLen.id (T : Cat Λ) : IsLen (𝟭 T) 1 := ⟨inferInstance, inferInstance, fun h => h, by simp⟩

theorem IsLen.quot {F G H : T ⥤ C} {α : F ⟶ G} {β : G ⟶ H} (s : ∀ X, Short (α.app X) (β.app X)) (hF : IsLen F a) (hG : IsLen G b) :
    IsLen H (b - a) := by
  have := hG.additive
  have := hG.linear
  have := fun X => (s X).epi
  refine ⟨⟨fun {X _ _ _} => ?_⟩, ⟨fun {X _} _ _ => ?_⟩, fun h => nine₃ s (hF.short h) (hG.short h), fun X => ?_⟩
  · simp only [← cancel_epi (β.app X), Preadditive.comp_add, ← β.naturality, G.map_add, Preadditive.add_comp]
  · simp only [← cancel_epi (β.app X), Linear.comp_smul, ← β.naturality, G.map_smul, Linear.smul_comp]
  · linarith [(s X).len, hF.len_obj X, hG.len_obj X]

variable (T C) in
def isLen : ObjectProperty (T ⥤ C) := fun F => ∃ c, IsLen F c

variable (T C) in
abbrev ExactLengthFunctor := (isLen T C).FullSubcategory

structure IsOp (o : ExactLengthFunctor T' C ⥤ T ⥤ C') (ν : ℝ) : Prop where
  additive : o.Additive
  linear : o.Linear Λ
  isLen {F : ExactLengthFunctor T' C} {c : ℝ} : IsLen F.obj c → IsLen (o.obj F) (ν * c)
  short {F G H : ExactLengthFunctor T' C} {f : F ⟶ G} {g : G ⟶ H} : (∀ U, Short (f.hom.app U) (g.hom.app U)) →
    ∀ U, Short ((o.map f).app U) ((o.map g).app U)

theorem IsOp.quot {o p q : ExactLengthFunctor T' C ⥤ T ⥤ C'} {α : o ⟶ p} {β : p ⟶ q} (s : ∀ F U, Short ((α.app F).app U) ((β.app F).app U))
    (ho : IsOp o ν) (hp : IsOp p ν') : IsOp q (ν' - ν) := by
  have := hp.additive
  have := hp.linear
  have := fun F U => (s F U).epi
  have (F : ExactLengthFunctor T' C) : Epi (β.app F) := NatTrans.epi_of_epi_app _
  refine ⟨⟨fun {X _ _ _} => ?_⟩, ⟨fun {X _} _ _ => ?_⟩, fun h => sub_mul ν' ν _ ▸ (ho.isLen h).quot (s _) (hp.isLen h), fun h U =>
    nine₃ (α := Functor.whiskerRight α ((evaluation _ _).obj U)) (β := Functor.whiskerRight β ((evaluation _ _).obj U))
      (s · U) (ho.short h U) (hp.short h U)⟩
  · simp only [← cancel_epi (β.app X), Preadditive.comp_add, ← β.naturality, p.map_add, Preadditive.add_comp]
  · simp only [← cancel_epi (β.app X), Linear.comp_smul, ← β.naturality, p.map_smul, Linear.smul_comp]

variable {L : Type} [SmallCategory L] [Preadditive L] [Linear Λ L] {r : ℕ} (ν : L → ℝ) (S : Set (ShortComplex L))

structure IsBracket (B : (Fin r → L) ⥤ T ⥤ C) : Prop where
  isLen (E) : IsLen (B.obj E) (∏ i, ν (E i))
  multilinear (E E' : Fin r → L) : ∃ m : MultilinearMap Λ (fun i => E i ⟶ E' i) (B.obj E ⟶ B.obj E'), ∀ f : E ⟶ E', m f = B.map f
  short {E₁ E₂ E₃ : Fin r → L} (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃) (i : Fin r) (w) : ShortComplex.mk (f i) (g i) w ∈ S →
    (∀ j ≠ i, IsIso (f j) ∧ IsIso (g j)) → ∀ U, Short ((B.map f).app U) ((B.map g).app U)

theorem IsBracket.nil (T : Cat Λ) : IsBracket ν S ((Functor.const (Fin 0 → L)).obj (𝟭 T)) :=
  ⟨fun _ => .id T, fun _ _ => ⟨.constOfIsEmpty _ _ (𝟙 _), fun _ => rfl⟩, fun _ _ i => i.elim0⟩

variable (L r) in
@[reducible] def tail : (Fin (r + 1) → L) ⥤ (Fin r → L) where
  obj E i := E i.succ
  map f i := f i.succ

@[reducible] def cons {X Y : Type} [SmallCategory X] [SmallCategory Y] (o : L ⥤ X ⥤ Y) (B : (Fin r → L) ⥤ X) : (Fin (r + 1) → L) ⥤ Y where
  obj E := (o.obj (E 0)).obj (B.obj ((tail L r).obj E))
  map f := (o.map (f 0)).app _ ≫ (o.obj _).map (B.map ((tail L r).map f))
  map_id E := by rw [(tail L r).map_id]; simp
  map_comp f g := by rw [(tail L r).map_comp]; simp

variable {ν S}

theorem IsBracket.cons {B : (Fin r → L) ⥤ T' ⥤ C} (h : IsBracket ν S B) (o : L ⥤ ExactLengthFunctor T' C ⥤ T ⥤ C') [o.Additive] [o.Linear Λ]
    (op : ∀ E, IsOp (o.obj E) (ν E)) (s : ∀ K ∈ S, ∀ F U, Short (((o.map K.f).app F).app U) (((o.map K.g).app F).app U)) :
    ∃ B' : (Fin (r + 1) → L) ⥤ T ⥤ C', IsBracket ν S B' := by
  let B₁ := (Lift.isLen T' C).lift B fun E => ⟨_, h.isLen E⟩
  refine ⟨Lift.cons o B₁, fun E => ?_, fun E E' => ?_, fun {E₁ E₂ E₃} f g i w hS iso U => ?_⟩
  · rw [Fin.prod_univ_succ]; exact (op _).isLen (h.isLen _)
  · obtain ⟨m, hm⟩ := h.multilinear ((tail L r).obj E) ((tail L r).obj E')
    have := (op (E' 0)).additive
    have := (op (E' 0)).linear
    let j : (B.obj ((tail L r).obj E) ⟶ B.obj ((tail L r).obj E')) →ₗ[Λ] (B₁.obj ((tail L r).obj E) ⟶ B₁.obj ((tail L r).obj E')) :=
      ⟨⟨fun f => ObjectProperty.homMk f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let m' := ((o.obj (E' 0)).mapLinearMap Λ ∘ₗ j).compMultilinearMap m
    refine ⟨LinearMap.uncurryLeft (M := fun i => E i ⟶ E' i)
      ⟨⟨fun f => (Linear.leftComp Λ _ ((o.map f).app _)).compMultilinearMap m', fun f g => ?_⟩, fun a f => ?_⟩, fun f => ?_⟩
    · exact MultilinearMap.ext fun x => by simp
    · exact MultilinearMap.ext fun x => by simp
    · exact congrArg (fun x => (o.map (f 0)).app _ ≫ (o.obj (E' 0)).map (j x)) (hm ((tail L r).map f))
  · induction i using Fin.cases with
    | zero =>
      have : IsIso ((tail L r).map f) := (isIso_pi_iff _).2 fun j => (iso _ j.succ_ne_zero).1
      have : IsIso ((tail L r).map g) := (isIso_pi_iff _).2 fun j => (iso _ j.succ_ne_zero).2
      refine (s _ hS (B₁.obj ((tail L r).obj E₁)) U).of_iso (𝟙 _) (((o.obj (E₂ 0)).map (B₁.map ((tail L r).map f))).app U)
        (((o.obj (E₃ 0)).map (B₁.map ((tail L r).map f) ≫ B₁.map ((tail L r).map g))).app U) (by simp) ?_
      simp only [← NatTrans.comp_app, Functor.map_comp, NatTrans.naturality_assoc]
    | succ i =>
      obtain ⟨_, _⟩ := iso 0 i.succ_ne_zero.symm
      refine ((op (E₁ 0)).short (f := B₁.map ((tail L r).map f)) (g := B₁.map ((tail L r).map g))
        (h.short _ _ i w hS fun j n => iso _ (by simpa)) U).of_iso (𝟙 _) (((o.map (f 0)).app _).app U)
        (((o.map (f 0 ≫ g 0)).app _).app U) ?_ ?_
      · simp only [Category.id_comp, ← NatTrans.comp_app, NatTrans.naturality]
      · rw [← NatTrans.comp_app, ← NatTrans.comp_app, (o.map (f 0 ≫ g 0)).naturality]; simp

end RamanujanBound.Lift
