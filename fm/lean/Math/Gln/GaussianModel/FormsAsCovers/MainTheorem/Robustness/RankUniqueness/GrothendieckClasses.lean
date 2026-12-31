import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.IsomorphismClasses

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Unique
open CategoryTheory Limits ZeroObject

variable (C : Type*) {D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]

def Cls := Quotient (isIsomorphicSetoid C)

variable {C}

def cls (X : C) : Cls C := Quotient.mk _ X

omit [Abelian C] in
theorem cls_eq {X Y : C} : cls X = cls Y ↔ Nonempty (X ≅ Y) := Quotient.eq

omit [Abelian C] in
theorem cls_surjective : Function.Surjective (cls (C := C)) := Quotient.mk_surjective

instance : Zero (Cls C) := ⟨cls 0⟩

instance : Add (Cls C) := ⟨Quotient.map₂ (· ⊞ ·) fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨biprod.mapIso e f⟩⟩

instance : AddCommMonoid (Cls C) where
  add_assoc := cls_surjective.forall₃.2 fun _ _ _ => cls_eq.2 ⟨biprod.associator ..⟩
  zero_add := cls_surjective.forall.2 fun _ => cls_eq.2 ⟨(isoZeroBiprod (isZero_zero C)).symm⟩
  add_zero := cls_surjective.forall.2 fun _ => cls_eq.2 ⟨(isoBiprodZero (isZero_zero C)).symm⟩
  add_comm := cls_surjective.forall₂.2 fun _ _ => cls_eq.2 ⟨biprod.braiding ..⟩
  nsmul := nsmulRec

theorem cls_sum (X Y : C) : cls (X ⊞ Y) = cls X + cls Y := rfl

theorem cls_zero {X : C} (z : IsZero X) : cls X = 0 := cls_eq.2 ⟨z.isoZero⟩

def IsExt (a b c : Cls C) : Prop := ∃ S : ShortComplex C, S.ShortExact ∧ cls S.X₁ = a ∧ cls S.X₂ = b ∧ cls S.X₃ = c

theorem isExt_mono {X Y : C} (f : X ⟶ Y) [Mono f] : IsExt (cls X) (cls Y) (cls (cokernel f)) :=
  ⟨_, .mk' (ShortComplex.exact_cokernel f) ‹_› inferInstance, rfl, rfl, rfl⟩

theorem isExt_epi {X Y : C} (f : X ⟶ Y) [Epi f] : IsExt (cls (kernel f)) (cls X) (cls Y) :=
  ⟨_, .mk' (ShortComplex.exact_kernel f) inferInstance ‹_›, rfl, rfl, rfl⟩

theorem IsExt.refl : ∀ a : Cls C, IsExt 0 a a := cls_surjective.forall.2 fun X => cls_zero (isZero_kernel_of_mono (𝟙 X)) ▸ isExt_epi (𝟙 X)

theorem IsExt.add {a b c a' b' c' : Cls C} : IsExt a b c → IsExt a' b' c' → IsExt (a + a') (b + b') (c + c') := by
  rintro ⟨S, s, rfl, rfl, rfl⟩ ⟨T, t, rfl, rfl, rfl⟩
  have := s.mono_f; have := t.mono_f; have := s.epi_g; have := t.epi_g
  refine ⟨⟨biprod.map S.f T.f, biprod.map S.g T.g, by ext <;> simp⟩, .mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun k z =>
    ⟨biprod.lift (s.exact.lift (k ≫ biprod.fst) (by simpa using z =≫ biprod.fst)) (t.exact.lift (k ≫ biprod.snd) (by simpa using z =≫ biprod.snd)), by ext <;> simp⟩))
      inferInstance inferInstance, rfl, rfl, rfl⟩

def Cls.lift {A : Type*} [AddCommMonoid A] (ν : C → A) (iso : ∀ ⦃X Y⦄, (X ≅ Y) → ν X = ν Y) (zero : ν 0 = 0) (sum : ∀ X Y, ν (X ⊞ Y) = ν X + ν Y) : Cls C →+ A :=
  ⟨⟨Quotient.lift ν fun _ _ ⟨e⟩ => iso e, zero⟩, cls_surjective.forall₂.2 sum⟩

def Cls.map (F : C ⥤ D) [F.Additive] : Cls C →+ Cls D :=
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  Cls.lift (cls <| F.obj ·) (fun _ _ e => cls_eq.2 ⟨F.mapIso e⟩) (cls_zero (F.map_isZero (isZero_zero C))) fun _ _ => cls_eq.2 ⟨F.mapBiprod ..⟩

theorem cls_of_total {X Y : C} {n : ℕ} (i : Fin n → (Y ⟶ X)) (p : Fin n → (X ⟶ Y)) (e : ∀ a b, i a ≫ p b = if a = b then 𝟙 Y else 0) (total : ∑ a, p a ≫ i a = 𝟙 X) :
    n • cls Y = cls X := by
  induction n generalizing X with
  | zero => rw [zero_nsmul, cls_zero ((IsZero.iff_id_eq_zero X).2 (by simpa using total.symm))]
  | succ n ih =>
    have s : (ShortComplex.mk (kernel.ι (p 0)) (p 0) (by simp)).Splitting := .ofExactOfSection _ (ShortComplex.exact_kernel _) (i 0) (by simp [e]) inferInstance
    rw [succ_nsmul, ih (fun a => kernel.lift (p 0) (i a.succ) (by simp [e])) (kernel.ι _ ≫ p ·.succ) (by simp [e])
      (by ext; simpa [Fin.sum_univ_succ, Preadditive.sum_comp, Preadditive.comp_sum] using kernel.ι (p 0) ≫= total)]
    exact cls_eq.2 ⟨s.isoBinaryBiproduct.symm⟩

theorem exists_part (R : C ⥤ D) [R.Additive] (exact : ∀ {S : ShortComplex C}, S.ShortExact → (S.map R).ShortExact) {n : ℕ} [NeZero n] (E : Fin n → Fin n → (R ⟶ R))
    (mul : ∀ a b c d, E a b ≫ E c d = if b = c then E a d else 0) (total : ∑ a, E a a = 𝟙 R) :
    ∃ T : Cls C →+ Cls D, (∀ a, n • T a = Cls.map R a) ∧ ∀ {a b c}, IsExt a b c → IsExt (T a) (T b) (T c) := by
  obtain ⟨T, i, p, one, e⟩ := IsIdempotentComplete.idempotents_split R (E 0 0) (by simp [mul])
  have back (X) : i.app X ≫ p.app X = 𝟙 _ := NatTrans.congr_app one X
  have _ (X) : IsSplitMono (i.app X) := .mk' ⟨_, back X⟩
  have _ (X) : IsSplitEpi (p.app X) := .mk' ⟨_, back X⟩
  have _ : T.Additive := ⟨fun {_ Y _ _} => (cancel_mono (i.app Y)).1 (by simp)⟩
  have first (a b) : (i ≫ E 0 a) ≫ E b 0 ≫ p = if a = b then 𝟙 T else 0 := by
    rw [Category.assoc, reassoc_of% mul]; split <;> simp [← e, reassoc_of% one, one]
  have second : ∑ a, (E a 0 ≫ p) ≫ i ≫ E 0 a = 𝟙 R := by simp [reassoc_of% e, mul, total]
  refine ⟨Cls.map T, cls_surjective.forall.2 fun X => cls_of_total (fun a => (i ≫ E 0 a).app X) (fun a => (E a 0 ≫ p).app X)
    (fun a b => (NatTrans.congr_app (first a b) X).trans (by split <;> rfl)) ((NatTrans.app_sum ..).symm.trans (NatTrans.congr_app second X)), ?_⟩
  rintro _ _ _ ⟨S, s, rfl, rfl, rfl⟩
  have := (exact s).mono_f; have := (exact s).epi_g
  dsimp at *
  refine ⟨S.map T, .mk' ?_ (mono_of_mono_fac (i.naturality S.f)) (epi_of_epi_fac (p.naturality S.g).symm), rfl, rfl, rfl⟩
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero, ← ShortComplex.homologyMap_id, ← show S.mapNatTrans i ≫ S.mapNatTrans p = 𝟙 _ by ext <;> exact back _,
    ShortComplex.homologyMap_comp, ((ShortComplex.exact_iff_isZero_homology _).1 (exact s).exact).eq_zero_of_tgt (ShortComplex.homologyMap _), zero_comp]

end FormsAsCovers.Summit.Robustness.Unique
