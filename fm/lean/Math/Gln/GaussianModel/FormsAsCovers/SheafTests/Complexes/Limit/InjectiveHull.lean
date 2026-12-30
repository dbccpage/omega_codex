import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits

section
variable {Λ E X Y : Type} [Ring Λ] [AddCommGroup E] [Module Λ E] [AddCommGroup X] [Module Λ X] [AddCommGroup Y] [Module Λ Y]

theorem extend (h : Module.Injective Λ E) (f : X →ₗ[Λ] Y) (g : X →ₗ[Λ] E) (l : ∀ x, f x = 0 → g x = 0) : ∃ u : Y →ₗ[Λ] E, ∀ x, u (f x) = g x :=
  (h.out (f.ker.liftQ f le_rfl) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl)) (f.ker.liftQ g l)).imp fun _ e x => e (f.ker.mkQ x)

theorem exists_rep {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ ModuleCat.{0} Λ) (x : (colimit D : ModuleCat.{0} Λ)) :
    ∃ (j : J) (y : D.obj j), (colimit.ι D j).hom y = x := Concrete.colimit_exists_rep D x

variable (Λ X) in
theorem exists_hull : ∃ (E : ModuleCat.{0} Λ) (i : X →ₗ[Λ] E), Module.Injective Λ E ∧ Function.Injective i ∧ ∀ z ≠ 0, ∃ (a : Λ) (x : X), x ≠ 0 ∧ a • z = i x := by
  obtain ⟨I, i, inj, m⟩ : ∃ (I : ModuleCat.{0} Λ) (i : X →ₗ[Λ] I), Module.Injective Λ I ∧ Function.Injective i :=
    ⟨_, (Injective.ι (ModuleCat.of Λ X)).hom, Module.injective_module_of_injective_object (inj := Injective.injective_under _) _ _,
      (ModuleCat.mono_iff_injective _).1 inferInstance⟩
  obtain ⟨H, l, h⟩ := zorn_le_nonempty₀ {H : Submodule Λ I | ∀ z ∈ H, z ≠ 0 → ∃ (a : Λ) (x : X), x ≠ 0 ∧ a • z = i x}
    (fun c s d H m => ⟨sSup c, fun z e => let ⟨_, a, b⟩ := (Submodule.mem_sSup_of_directed ⟨H, m⟩ d.directedOn).1 e; s a z b, fun _ => le_sSup⟩) i.range
    (by rintro _ ⟨x, rfl⟩ n; exact ⟨1, x, by aesop, one_smul ..⟩)
  obtain ⟨K, k⟩ := zorn_le₀ {K | Disjoint H K} fun c s d => ⟨sSup c, d.directedOn.disjoint_sSup_right.2 s, fun _ => le_sSup⟩
  obtain ⟨g, e⟩ := extend inj (K.mkQ ∘ₗ H.subtype) H.subtype fun x e => Submodule.disjoint_def.1 k.1 _ x.2 (by simpa using e)
  have r : g.range ≤ H := h.2 (by
    rintro _ ⟨w, rfl⟩ n
    obtain ⟨w, rfl⟩ := K.mkQ_surjective w
    have : ¬Disjoint H (K ⊔ Λ ∙ w) := fun d =>
      n (by simp [(Submodule.Quotient.mk_eq_zero K).2 (k.2 d le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)))])
    simp only [Submodule.disjoint_def, Submodule.mem_sup, Submodule.mem_span_singleton, not_forall] at this
    obtain ⟨_, m, ⟨u, q, _, ⟨a, rfl⟩, rfl⟩, n⟩ := this
    obtain ⟨b, x, n, t⟩ := h.1 _ m n
    have : a • g (K.mkQ w) = u + a • w := by simpa [(Submodule.Quotient.mk_eq_zero K).2 q] using e ⟨_, m⟩
    exact ⟨b * a, x, n, by rwa [mul_smul, this]⟩) fun x m => ⟨_, e ⟨x, m⟩⟩
  refine ⟨.of Λ H, i.codRestrict H fun x => l ⟨x, rfl⟩, ⟨fun _ _ _ _ _ _ f n u => ?_⟩, fun _ _ e => m congr(($e).1), fun z n => ?_⟩
  · obtain ⟨v, t⟩ := inj.out f n (H.subtype ∘ₗ u)
    exact ⟨(g ∘ₗ K.mkQ ∘ₗ v).codRestrict H fun _ => r ⟨_, rfl⟩, fun x => Subtype.ext (by simpa [t] using e (u x))⟩
  · obtain ⟨a, x, n, e⟩ := h.1 z.1 z.2 (by simpa)
    exact ⟨a, x, n, Subtype.ext e⟩

end

variable {A : Type 1} [Category.{0} A] [Abelian A] {C R : Type} [SmallCategory C] [Ring R] (ι : C ⥤ A) (N : A) (F : C ⥤ ModuleCat.{0} R)

def IsCompactFunctor : Prop := ∀ ⦃κ : Type⦄ ⦃X : C⦄ ⦃Y : κ → C⦄ (h : ∀ a, X ⟶ Y a) (y : ∀ a, F.obj (Y a)),
  (∀ s : Finset κ, ∃ x, ∀ a ∈ s, F.map (h a) x = y a) → ∃ x, ∀ a, F.map (h a) x = y a

def Copresents : Prop := ∀ c, ∃ (i : ι.obj c ⟶ N) (l : End N) (w : i ≫ l = 0), Mono i ∧ (ShortComplex.mk i l w).Exact

structure Symbols where
  E : ModuleCat.{0} (End N)
  injective : Module.Injective (End N) E
  sym {c : C} : F.obj c → (ι.obj c ⟶ N) →ₗ[End N] E
  natural {c d : C} (h : c ⟶ d) (x f) : sym (F.map h x) f = sym x (ι.map h ≫ f)
  lift (a : R) : ∃ j : Module.End (End N) E, ∀ c (x : F.obj c) f, j (sym x f) = sym (a • x) f

structure Hull extends Symbols ι N F where
  zero {c x f} : sym x f = 0 → ∃ (d : C) (h : d ⟶ c) (y : F.obj d), F.map h y = x ∧ ι.map h ≫ f = 0
  essential (z : E) : z ≠ 0 → ∃ a : End N, a • z ≠ 0 ∧ ∃ (c : C) (x : F.obj c) (f : _), sym x f = a • z

variable [Abelian C] [PreservesFiniteLimits F]

set_option maxHeartbeats 800000 in
theorem nonempty_hull : Nonempty (Hull ι N F) := by
  let J := (F ⋙ forget _).Elements
  have : IsCofiltered J := Functor.isCofiltered_elements _
  let D : Jᵒᵖ ⥤ ModuleCat.{0} (End N) := (CategoryOfElements.π _).op ⋙ ι.op ⋙ preadditiveYonedaObj N
  obtain ⟨E, i, inj, m, ess⟩ := exists_hull (End N) (colimit D : ModuleCat.{0} (End N)).carrier
  let el {c} (x : F.obj c) : J := (F ⋙ forget _).elementsMk c x
  let s {c} (x : F.obj c) : (ι.obj c ⟶ N) →ₗ[End N] E := i ∘ₗ (colimit.ι D (.op (el x))).hom
  have nat {c d : C} (h : c ⟶ d) (x : F.obj c) (y) (e : F.map h x = y) (f : ι.obj d ⟶ N) : s y f = s x (ι.map h ≫ f) :=
    congrArg i (ConcreteCategory.congr_hom (colimit.w D (CategoryOfElements.homMk (x := el x) (y := el y) h e).op) f).symm
  refine ⟨⟨E, inj, s, fun h x => nat h x _ rfl, fun a => ?_⟩, fun {c x f} z => ?_, fun z n => ?_⟩
  · let t : Cocone D := ⟨E, fun p => ModuleCat.ofHom (s (a • show F.obj p.1.1 from p.1.2)), fun p q h => ModuleCat.hom_ext <| LinearMap.ext fun f =>
      (nat h.1.1 _ _ (((F.map h.1.1).hom.map_smul ..).trans (congrArg (a • show F.obj p.1.1 from ·) h.1.2)) f).symm⟩
    exact (inj.out i m (colimit.desc D t).hom).imp fun j e c x f => (e _).trans (ConcreteCategory.congr_hom (colimit.ι_desc t (.op (el x))) f)
  · obtain ⟨p, h, e⟩ := Concrete.colimit_rep_eq_zero (End N) D (.op (el x)) f (m (z.trans i.map_zero.symm))
    exact ⟨_, h.1.1, p.1.2, h.1.2, e⟩
  · obtain ⟨a, x, n, e⟩ := ess z n
    obtain ⟨p, f, t⟩ := exists_rep D x
    exact ⟨a, e.trans_ne ((map_ne_zero_iff i m).2 n), p.1.1, p.1.2, f, (congrArg i t).trans e.symm⟩

variable {ι N F}

theorem comp_smul {X : A} {E : Type} [AddCommGroup E] [Module (End N) E] (φ : (X ⟶ N) →ₗ[End N] E) (f : X ⟶ N) (a : End N) : a • φ f = φ (f ≫ a) :=
  (φ.map_smul a f).symm

theorem exists_image [ι.Full] [ι.essImage.IsSerreClass] {c} (m : ι.obj c ⟶ N) : ∃ (d : C) (h : c ⟶ d) (i : ι.obj d ⟶ N), Mono i ∧ ι.map h ≫ i = m :=
  let ⟨d, ⟨e⟩⟩ := ι.essImage.prop_of_epi (factorThruImage m) (ι.obj_mem_essImage c)
  ⟨d, ι.preimage (factorThruImage m ≫ e.inv), e.hom ≫ image.ι m, inferInstance, by simp⟩

namespace Hull
variable [F.Additive] [ι.Additive] (H : Hull ι N F) {c d : C}

theorem sym_pair (x : F.obj c) (y : F.obj d) : ∃ w : F.obj (c ⊞ d), F.map biprod.fst w = x ∧ F.map biprod.snd w = y :=
  ⟨F.map biprod.inl x + F.map biprod.inr y, by simp [← ConcreteCategory.comp_apply, ← F.map_comp, -ModuleCat.hom_comp]⟩

theorem sym_add (x y : F.obj c) : H.sym (x + y) = H.sym x + H.sym y := by
  obtain ⟨w, rfl, rfl⟩ := sym_pair x y
  ext f
  have := H.natural (biprod.fst + biprod.snd) w f
  rw [F.map_add] at this
  exact this.trans (by simp [H.natural])

@[simp] theorem sym_zero : H.sym (0 : F.obj c) = 0 := (AddMonoidHom.mk' _ H.sym_add).map_zero

theorem sym_sub (x y : F.obj c) : H.sym (x - y) = H.sym x - H.sym y := (AddMonoidHom.mk' _ H.sym_add).map_sub x y

open scoped ZeroObject in
def torsion : Submodule (End N) H.E where
  carrier := {z | ∃ (c : C) (x : F.obj c) (f : _), H.sym x f = z}
  zero_mem' := ⟨0, 0, 0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨c, x, f, rfl⟩ ⟨d, y, g, rfl⟩
    obtain ⟨w, rfl, rfl⟩ := sym_pair x y
    exact ⟨_, w, ι.map biprod.fst ≫ f + ι.map biprod.snd ≫ g, by simp [H.natural]⟩
  smul_mem' a := by rintro _ ⟨c, x, f, rfl⟩; exact ⟨c, x, _, map_smul ..⟩

variable (pres : Copresents ι N)
include pres

theorem sym_injective [ι.Faithful] : Function.Injective (H.sym (c := c)) := (injective_iff_map_eq_zero (AddMonoidHom.mk' _ H.sym_add)).2 fun x z => by
  obtain ⟨i, _, _, _, -⟩ := pres c
  obtain ⟨d, h, y, rfl, e⟩ := H.zero congr($z i)
  simp [ι.map_eq_zero_iff.1 (zero_of_comp_mono i e)]

variable [Injective N] [ι.Full]

theorem exists_of_torsion (φ : (ι.obj c ⟶ N) →ₗ[End N] H.E) (m) [Mono m] (t : φ m ∈ H.torsion) : ∃ x, H.sym x = φ := by
  obtain ⟨i, l, w, _, ex⟩ := pres c
  obtain ⟨d, y, f, e⟩ := H.torsion.smul_mem (Injective.factorThru i m) t
  rw [comp_smul, Injective.comp_factorThru] at e
  obtain ⟨d, h, y, rfl, z⟩ := H.zero (x := y) (f := f ≫ l) (by rw [← comp_smul, e, comp_smul, w, map_zero])
  obtain ⟨u, t⟩ := ex.lift' (ι.map h ≫ f) (by simpa)
  refine ⟨F.map (ι.preimage u) y, LinearMap.ext fun g => ?_⟩
  rw [← Injective.comp_factorThru g i, ← comp_smul, ← comp_smul, ← e, H.natural, H.natural, ι.map_preimage, ← t]

variable [ι.Faithful] [ι.essImage.IsSerreClass] [PreservesFiniteColimits F] (compact : IsCompactFunctor F)
include compact

open scoped ZeroObject in
theorem sym_surjective : Function.Surjective (H.sym (c := c)) := fun φ => by
  let κ := {p : Σ d, (c ⟶ d) × F.obj d // ∀ f, H.sym p.2.2 f = φ (ι.map p.2.1 ≫ f)}
  have dir (s : Finset κ) : ∃ b : κ, ∀ a ∈ s, ∃ k, b.1.2.1 ≫ k = a.1.2.1 := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨⟨⟨0, 0, 0⟩, by simp⟩, by simp⟩
    | cons a s _ ih =>
      obtain ⟨b, h⟩ := ih
      refine ⟨⟨⟨_, biprod.lift a.1.2.1 b.1.2.1, F.map biprod.inl a.1.2.2 + F.map biprod.inr b.1.2.2⟩, fun f => ?_⟩,
        (Finset.forall_mem_cons ..).2 ⟨⟨_, biprod.lift_fst ..⟩, fun a m => let ⟨k, e⟩ := h a m; ⟨biprod.snd ≫ k, by simpa⟩⟩⟩
      simp [sym_add, H.natural, a.2, b.2, biprod.lift_eq]
  obtain ⟨x, e⟩ := compact (fun a : κ => a.1.2.1) (·.1.2.2) fun s => by
    obtain ⟨b, h⟩ := dir s
    obtain ⟨x, e⟩ := (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.exact_cokernel b.1.2.1).map F) b.1.2.2 <|
      H.sym_injective pres <| show H.sym (F.map (cokernel.π b.1.2.1) _) = H.sym 0 by ext; simp [H.natural, b.2, ← ι.map_comp_assoc]
    refine ⟨x, fun a m => let ⟨k, t⟩ := h a m; H.sym_injective pres (LinearMap.ext fun f => ?_)⟩
    rw [H.natural, a.2, ← t, ι.map_comp_assoc, ← b.2, ← H.natural, ← e]; rfl
  refine ⟨x, LinearMap.ext fun m => by_contra fun n => ?_⟩
  obtain ⟨a, n, t⟩ := H.essential ((H.sym x - φ) m) (sub_ne_zero.2 n)
  obtain ⟨d, h, i, _, w⟩ := exists_image (ι := ι) (m ≫ a)
  rw [comp_smul, ← w] at n t
  obtain ⟨y, k⟩ := H.exists_of_torsion pres ((H.sym x - φ) ∘ₗ ((preadditiveYonedaObj N).map (ι.map h).op).hom) i t
  replace k f : H.sym y f = (H.sym x - φ) (ι.map h ≫ f) := congr($k f)
  obtain rfl : y = 0 := sub_eq_self.1 (e ⟨⟨d, h, F.map h x - y⟩, by simp [sym_sub, k, H.natural]⟩).symm
  exact n (by rw [← k]; simp)

theorem mem_torsion {i : ι.obj c ⟶ N} [Mono i] {l : End N} {w} (ex : (ShortComplex.mk i l w).Exact) {z} (h : l • z ∈ H.torsion) : z ∈ H.torsion := by
  obtain ⟨d, y, f, h⟩ := h
  let k := kernel.ι (biprod.desc l f)
  have k0 : k ≫ biprod.fst ≫ l = -((k ≫ biprod.snd) ≫ f) := by
    rw [eq_neg_iff_add_eq_zero, Category.assoc, ← Preadditive.comp_add, ← biprod.desc_eq, kernel.condition]
  obtain ⟨u, t⟩ := ex.lift' (kernel.ι (k ≫ biprod.snd) ≫ k ≫ biprod.fst) (by simp only [Category.assoc]; rw [k0, Preadditive.comp_neg, kernel.condition_assoc]; simp)
  have : Mono u := mono_of_mono_fac (show u ≫ i ≫ biprod.inl = kernel.ι _ ≫ k by apply biprod.hom_ext <;> simp [← t])
  obtain ⟨q, ⟨e⟩⟩ := ι.essImage.prop_X₂_of_exact (ShortComplex.exact_kernel (k ≫ biprod.snd)) (ι.essImage.prop_of_mono u (ι.obj_mem_essImage c)) (ι.obj_mem_essImage d)
  obtain ⟨φ, s⟩ := extend H.injective (.toSpanSingleton (End N) (ι.obj q ⟶ N) (e.hom ≫ k ≫ biprod.fst)) (.toSpanSingleton _ _ z) fun a z => by
    replace z : (e.hom ≫ k ≫ biprod.fst) ≫ a = 0 := z
    obtain ⟨b, t⟩ : ∃ b : End N, biprod.desc l f ≫ b = biprod.fst ≫ a :=
      ⟨_, (ShortComplex.exact_kernel (biprod.desc l f)).comp_descToInjective _ (by simpa using z)⟩
    rw [show a = b * l by simpa using (biprod.inl ≫= t).symm, LinearMap.toSpanSingleton_apply, mul_smul, ← h, comp_smul,
      show f ≫ b = 0 by simpa using biprod.inr ≫= t, map_zero]
  obtain ⟨x, rfl⟩ := H.sym_surjective pres compact φ
  exact ⟨q, x, _, (s 1).trans (one_smul ..)⟩

include H in
theorem exists_symbols : ∃ S : Symbols ι N F, (∀ c, Function.Bijective (S.sym (c := c))) ∧ (∀ c (x y : F.obj c), S.sym (x + y) = S.sym x + S.sym y) ∧
    ∀ j : Module.End (End N) S.E, (∀ c (x : F.obj c) f, j (S.sym x f) = 0) →
      ∃ a : Fin 4 → Module.End (End N) S.E, (∀ n c (x : F.obj c) f, a n (S.sym x f) = 0) ∧ a 0 * a 1 + a 2 * a 3 = j := by
  obtain ⟨E, q, inj, mono, ess⟩ := exists_hull (End N) (H.E ⧸ H.torsion)
  have free {c} (φ : (ι.obj c ⟶ N) →ₗ[End N] E) (m) : φ m = 0 := by_contra fun n => by
    obtain ⟨a, z, n, e⟩ := ess _ n
    obtain ⟨z, rfl⟩ := H.torsion.mkQ_surjective z
    obtain ⟨d, h, j, _, t⟩ := exists_image (ι := ι) (m ≫ a)
    obtain ⟨i, l, w, _, ex⟩ := pres d
    obtain ⟨b, u⟩ : ∃ b : End N, j ≫ b = i := Injective.factors i j
    obtain ⟨b', v⟩ : ∃ b : End N, i ≫ b = j := Injective.factors j i
    rw [comp_smul, ← t] at e
    have s : q (H.torsion.mkQ (b • z)) = φ (ι.map h ≫ i) := by rw [map_smul, map_smul, ← e, comp_smul, Category.assoc, u]
    have := H.mem_torsion pres compact ex (z := b • z) <| (Submodule.Quotient.mk_eq_zero _).1 <| mono <| by
      rw [← Submodule.mkQ_apply, map_smul, map_smul, s, comp_smul, Category.assoc, w]; simp
    refine n (mono ?_)
    rw [← e, ← v, ← Category.assoc, ← comp_smul, ← s, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 this]; simp
  have both : Module.Injective (End N) (H.E × E) := ⟨fun _ _ _ _ _ _ f m g =>
    let ⟨u, a⟩ := H.injective.out f m (.fst _ _ _ ∘ₗ g); let ⟨v, b⟩ := inj.out f m (.snd _ _ _ ∘ₗ g); ⟨u.prod v, fun x => Prod.ext (a x) (b x)⟩⟩
  let s {c} (x : F.obj c) : (ι.obj c ⟶ N) →ₗ[End N] H.E × E := (H.sym x).prod 0
  have nat {c d : C} (h : c ⟶ d) (x : F.obj c) (f : _) : s (F.map h x) f = s x (ι.map h ≫ f) := Prod.ext (H.natural ..) rfl
  have lift (a : R) : ∃ j : Module.End (End N) (H.E × E), ∀ c (x : F.obj c) f, j (s x f) = s (a • x) f :=
    let ⟨j, e⟩ := H.lift a; ⟨j.prodMap 0, fun c x f => Prod.ext (e c x f) rfl⟩
  have bij c : Function.Bijective (s (c := c)) := ⟨fun x y e => H.sym_injective pres (LinearMap.ext fun f => congrArg Prod.fst (LinearMap.congr_fun e f)),
    fun φ => (H.sym_surjective pres compact (.fst _ _ _ ∘ₗ φ)).imp fun x e => LinearMap.ext fun f => Prod.ext (LinearMap.congr_fun e f) (free (.snd _ _ _ ∘ₗ φ) f).symm⟩
  have add c (x y : F.obj c) : s (x + y) = s x + s y := LinearMap.ext (by simp [s, sym_add])
  suffices ∀ j : Module.End (End N) (H.E × E), (∀ c (x : F.obj c) f, j (H.sym x f, 0) = 0) →
      ∃ a : Fin 4 → Module.End (End N) (H.E × E), (∀ n c (x : F.obj c) f, a n (H.sym x f, 0) = 0) ∧ a 0 * a 1 + a 2 * a 3 = j from
    ⟨⟨.of _ (H.E × E), both, s, nat, lift⟩, bij, add, this⟩
  intro j z
  obtain ⟨u, e⟩ := extend both (q ∘ₗ H.torsion.mkQ) (j ∘ₗ .inl _ _ _) fun x e => by
    obtain ⟨c, x, f, rfl⟩ := (Submodule.Quotient.mk_eq_zero H.torsion).1 (mono (e.trans q.map_zero.symm))
    exact z c x f
  refine ⟨![u ∘ₗ .snd _ _ _, .inr _ _ _ ∘ₗ q ∘ₗ H.torsion.mkQ ∘ₗ .fst _ _ _, j, .inr _ _ _ ∘ₗ .snd _ _ _], fun n c x f => ?_, LinearMap.ext fun x => ?_⟩
  · have : Submodule.Quotient.mk (p := H.torsion) (H.sym x f) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨c, x, f, rfl⟩
    fin_cases n
    exacts [by simp, by simp [this], z c x f, by simp]
  · simp at e; simp [e, ← map_add]

end Hull
end FormsAsCovers.Tests.Limit
