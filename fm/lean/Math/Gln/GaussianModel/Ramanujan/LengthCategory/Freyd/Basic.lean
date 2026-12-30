import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.GroupTheory.QuotientGroup.Defs

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits ZeroObject
universe v u

structure Freyd (P : Type u) [Category.{v} P] : Type max u v where
  {R G : P}
  rel : R ⟶ G

namespace Freyd
variable {P : Type u} [Category.{v} P] [Preadditive P] {X Y Z : Freyd P} {T : P}

def maps (X Y : Freyd P) : AddSubgroup (X.G ⟶ Y.G) :=
  (Preadditive.rightComp X.R Y.rel).range.comap (Preadditive.leftComp Y.G X.rel)

def Hom (X Y : Freyd P) : Type v := maps X Y ⧸ (Preadditive.rightComp X.G Y.rel).range.addSubgroupOf (maps X Y)

instance : AddCommGroup (Hom X Y) := inferInstanceAs (AddCommGroup (_ ⧸ _))

def Hom.mk (g : X.G ⟶ Y.G) (h : ∃ r, r ≫ Y.rel = X.rel ≫ g) : Hom X Y := QuotientAddGroup.mk ⟨g, h⟩
def Hom.out (f : Hom X Y) : X.G ⟶ Y.G := (Quotient.out f).1
theorem Hom.out_rel (f : Hom X Y) : ∃ r, r ≫ Y.rel = X.rel ≫ f.out := (Quotient.out f).2
theorem Hom.mk_out (f : Hom X Y) : Hom.mk f.out f.out_rel = f := Quotient.out_eq f

theorem Hom.mk_eq {f g : X.G ⟶ Y.G} {a b} : Hom.mk f a = Hom.mk g b ↔ ∃ h, f = g + h ≫ Y.rel :=
  QuotientAddGroup.eq_iff_sub_mem.trans (exists_congr fun _ => eq_comm.trans sub_eq_iff_eq_add')

omit [Preadditive P] in
theorem comp_rel {f : X.G ⟶ Y.G} {g : Y.G ⟶ Z.G} : (∃ r, r ≫ Y.rel = X.rel ≫ f) → (∃ r, r ≫ Z.rel = Y.rel ≫ g) →
    ∃ r, r ≫ Z.rel = X.rel ≫ f ≫ g := fun ⟨r, a⟩ ⟨s, b⟩ => ⟨r ≫ s, by simp [b, reassoc_of% a]⟩

instance : CategoryStruct.{v} (Freyd P) where
  Hom := Hom
  id _ := Hom.mk (𝟙 _) ⟨𝟙 _, by simp⟩
  comp f g := Hom.mk (f.out ≫ g.out) (comp_rel f.out_rel g.out_rel)

def homMk (g : X.G ⟶ Y.G) (h : ∃ r, r ≫ Y.rel = X.rel ≫ g) : X ⟶ Y := Hom.mk g h

theorem exists_homMk (f : X ⟶ Y) : ∃ g h, homMk g h = f := ⟨_, _, Hom.mk_out f⟩
theorem homMk_eq {f g : X.G ⟶ Y.G} {a b} : homMk f a = homMk g b ↔ ∃ h, f = g + h ≫ Y.rel := Hom.mk_eq
theorem id_def (X : Freyd P) : 𝟙 X = homMk (𝟙 _) ⟨𝟙 _, by simp⟩ := rfl

theorem homMk_comp (f : X.G ⟶ Y.G) (g : Y.G ⟶ Z.G) (a b) : homMk f a ≫ homMk g b = homMk (f ≫ g) (comp_rel a b) := by
  obtain ⟨h, p⟩ := Hom.mk_eq.1 (Hom.mk_out (Hom.mk f a))
  obtain ⟨k, q⟩ := Hom.mk_eq.1 (Hom.mk_out (Hom.mk g b))
  have ⟨r, e⟩ := b
  refine Hom.mk_eq.2 ⟨h ≫ r + (f + h ≫ Y.rel) ≫ k, (congrArg₂ (· ≫ ·) p q).trans ?_⟩
  simp [e, add_assoc]

instance instCategory : Category.{v} (Freyd P) where
  id_comp f := by obtain ⟨f, _, rfl⟩ := exists_homMk f; simp [id_def, homMk_comp]
  comp_id f := by obtain ⟨f, _, rfl⟩ := exists_homMk f; simp [id_def, homMk_comp]
  assoc f g h := by
    obtain ⟨⟨f, _, rfl⟩, ⟨g, _, rfl⟩, h, _, rfl⟩ := And.intro (exists_homMk f) (And.intro (exists_homMk g) (exists_homMk h))
    simp [homMk_comp]

theorem Hom.mk_add (f g : X.G ⟶ Y.G) (a b) : Hom.mk f a + Hom.mk g b = Hom.mk (f + g) ((maps X Y).add_mem a b) := rfl

instance instPreadditive : Preadditive (Freyd P) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp X Y Z f g h := by
    obtain ⟨⟨f, a, rfl⟩, ⟨g, b, rfl⟩, h, c, rfl⟩ := And.intro (exists_homMk f) (And.intro (exists_homMk g) (exists_homMk h))
    rw [homMk_comp, homMk_comp]
    exact (homMk_comp (f + g) h ((maps X Y).add_mem a b) c).trans
      ((Hom.mk_eq.2 ⟨0, by simp⟩).trans (Hom.mk_add (f ≫ h) (g ≫ h) _ _).symm)
  comp_add X Y Z h f g := by
    obtain ⟨⟨f, a, rfl⟩, ⟨g, b, rfl⟩, h, c, rfl⟩ := And.intro (exists_homMk f) (And.intro (exists_homMk g) (exists_homMk h))
    rw [homMk_comp, homMk_comp]
    exact (homMk_comp h (f + g) c ((maps Y Z).add_mem a b)).trans
      ((Hom.mk_eq.2 ⟨0, by simp⟩).trans (Hom.mk_add (h ≫ f) (h ≫ g) _ _).symm)

theorem homMk_add (f g : X.G ⟶ Y.G) (a b) : homMk f a + homMk g b = homMk (f + g) ((maps X Y).add_mem a b) := rfl

theorem homMk_eq_zero {g : X.G ⟶ Y.G} {a} : homMk g a = 0 ↔ ∃ h, h ≫ Y.rel = g :=
  (homMk_eq (g := 0) (b := ⟨0, by simp⟩)).trans (by simp [eq_comm])

section
variable {K : Type*} [Semiring K] [Linear K P]

theorem smul_rel (c : K) {f : X.G ⟶ Y.G} : (∃ r, r ≫ Y.rel = X.rel ≫ f) → ∃ r, r ≫ Y.rel = X.rel ≫ (c • f) :=
  fun ⟨r, a⟩ => ⟨c • r, by simp [a]⟩

local instance hasSMul : SMul K (X ⟶ Y) := ⟨fun c f => homMk (c • Hom.out f) (smul_rel c (Hom.out_rel f))⟩

theorem smul_homMk' (c : K) (f : X.G ⟶ Y.G) (a) : c • homMk f a = homMk (c • f) (smul_rel c a) := by
  obtain ⟨h, p⟩ := Hom.mk_eq.1 (Hom.mk_out (Hom.mk f a))
  exact Hom.mk_eq.2 ⟨c • h, (congrArg (c • ·) p).trans (by simp)⟩

theorem forall_hom {p : (X ⟶ Y) → Prop} : (∀ f, p f) ↔ ∀ g h, p (homMk g h) :=
  ⟨fun h _ _ => h _, fun h f => by obtain ⟨f, _, rfl⟩ := exists_homMk f; exact h ..⟩

instance instLinear : Linear K (Freyd P) where
  homModule X Y :=
    { one_smul := forall_hom.2 fun _ _ => by simp [smul_homMk']
      mul_smul := fun _ _ => forall_hom.2 fun _ _ => by simp [smul_homMk', mul_smul]
      smul_zero := fun c => (smul_homMk' c 0 ⟨0, by simp⟩).trans (homMk_eq_zero.2 ⟨0, by simp⟩)
      smul_add := fun _ => forall_hom.2 fun _ _ => forall_hom.2 fun _ _ => by
        rw [homMk_add, smul_homMk' _ (_ + _) ((maps X Y).add_mem ‹_› ‹_›)]; simp [smul_homMk', homMk_add]
      add_smul := fun _ _ => forall_hom.2 fun _ _ => by simp [smul_homMk', homMk_add, add_smul]
      zero_smul := forall_hom.2 fun _ _ => (smul_homMk' ..).trans (homMk_eq_zero.2 ⟨0, by simp⟩) }
  smul_comp _ _ _ _ := forall_hom.2 fun _ _ => forall_hom.2 fun _ _ => by simp [smul_homMk', homMk_comp]
  comp_smul _ _ _ := forall_hom.2 fun _ _ _ => forall_hom.2 fun _ _ => by simp [smul_homMk', homMk_comp]

end

theorem smul_homMk {K : Type*} [Semiring K] [Linear K P] (c : K) (f : X.G ⟶ Y.G) (a) :
    c • homMk f a = homMk (c • f) (smul_rel c a) := smul_homMk' ..

variable [HasFiniteBiproducts P]
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (P) in
def of : P ⥤ Freyd P where
  obj T := ⟨(0 : 0 ⟶ T)⟩
  map f := homMk f ⟨0, by simp⟩
  map_id _ := rfl
  map_comp _ _ := by rw [homMk_comp]

instance : (of P).Additive := ⟨rfl⟩
instance {K : Type*} [Semiring K] [Linear K P] : (of P).Linear K := 
  ⟨fun {S T} f c => (smul_homMk (X := ⟨(0 : 0 ⟶ S)⟩) (Y := ⟨(0 : 0 ⟶ T)⟩) c f _).symm⟩
instance : (of P).Full := ⟨fun f => have ⟨g, _, h⟩ := exists_homMk f; ⟨g, h⟩⟩

instance : (of P).Faithful := ⟨fun {_ T f g} h => by
  obtain ⟨k, h⟩ : ∃ k : _ ⟶ (0 : P), f = g + k ≫ (0 : 0 ⟶ T) := homMk_eq.1 h
  simpa using h⟩

def π (X : Freyd P) : (of P).obj X.G ⟶ X := homMk (X := ⟨(0 : 0 ⟶ X.G)⟩) (𝟙 X.G) ⟨0, by simp⟩

theorem of_π (g : T ⟶ X.G) : (of P).map g ≫ X.π = homMk (X := ⟨(0 : 0 ⟶ T)⟩) g ⟨0, by simp⟩ :=
  (homMk_comp (X := ⟨(0 : 0 ⟶ T)⟩) (Y := ⟨(0 : 0 ⟶ X.G)⟩) (Z := X) g (𝟙 _) _ _).trans (by simp)

@[reassoc] theorem π_homMk (g : X.G ⟶ Y.G) (h) : X.π ≫ homMk g h = (of P).map g ≫ Y.π :=
  ((homMk_comp (X := ⟨(0 : 0 ⟶ X.G)⟩) ..).trans (by simp)).trans (of_π g).symm

theorem exists_gen (x : (of P).obj T ⟶ X) : ∃ g, (of P).map g ≫ X.π = x :=
  have ⟨g, _, h⟩ := exists_homMk x; ⟨g, (of_π _).trans h⟩

theorem of_π_eq_zero {g : T ⟶ X.G} : (of P).map g ≫ X.π = 0 ↔ ∃ h, h ≫ X.rel = g := by
  rw [of_π]; exact homMk_eq_zero (X := ⟨(0 : 0 ⟶ T)⟩)

@[reassoc (attr := simp)] theorem rel_π (X : Freyd P) : (of P).map X.rel ≫ X.π = 0 := of_π_eq_zero.2 ⟨𝟙 _, by simp⟩

instance (X : Freyd P) : Epi X.π := Preadditive.epi_of_cancel_zero _ fun f h => by
  obtain ⟨f, _, rfl⟩ := exists_homMk f
  rw [π_homMk, of_π_eq_zero] at h
  exact homMk_eq_zero.2 h

theorem exists_desc (y : (of P).obj X.G ⟶ Y) (h : (of P).map X.rel ≫ y = 0) : ∃ f, X.π ≫ f = y := by
  obtain ⟨g, rfl⟩ := exists_gen y
  exact ⟨homMk g (of_π_eq_zero.1 (by simpa using h)), π_homMk ..⟩

def isColimitπ (X : Freyd P) : IsColimit (CokernelCofork.ofπ X.π X.rel_π) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun y h => Classical.indefiniteDescription _ (exists_desc y h)

theorem descend (p : X ⟶ Y) (onto : ∃ s, s ≫ p = Y.π) (g : X ⟶ Z)
    (h : ∀ T (x : (of P).obj T ⟶ X), x ≫ p = 0 → x ≫ g = 0) : ∃ d, p ≫ d = g := by
  obtain ⟨s, hs⟩ := onto
  obtain ⟨d, hd⟩ := exists_desc (s ≫ g) (by simpa using h _ ((of P).map Y.rel ≫ s) (by simp [hs]))
  obtain ⟨t, ht⟩ := exists_gen (X.π ≫ p)
  refine ⟨d, (cancel_epi X.π).1 ?_⟩
  rw [← reassoc_of% ht, hd]
  simpa [sub_eq_zero] using h _ ((of P).map t ≫ s - X.π) (by simp [hs, ht])

theorem factor (i : X ⟶ Y) [Mono i] (g : Z ⟶ Y) (h : ∃ x, x ≫ i = Z.π ≫ g) : ∃ l, l ≫ i = g := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨l, rfl⟩ := exists_desc x (by simp [← cancel_mono i, hx])
  exact ⟨l, by simpa [cancel_epi] using hx⟩

abbrev formalCokernel (Y : Freyd P) (g : T ⟶ Y.G) : Freyd P := ⟨biprod.desc Y.rel g⟩
def cokernelProj (Y : Freyd P) (g : T ⟶ Y.G) : Y ⟶ Y.formalCokernel g := homMk (𝟙 Y.G) ⟨biprod.inl, by simp⟩

@[reassoc (attr := simp)] theorem π_cokernelProj (g : T ⟶ Y.G) : Y.π ≫ Y.cokernelProj g = (Y.formalCokernel g).π := by simp [cokernelProj, π_homMk]
instance (g : T ⟶ Y.G) : Epi (Y.cokernelProj g) := epi_of_epi_fac (π_cokernelProj g)

theorem homMk_cokernelProj (g : X.G ⟶ Y.G) (h) : homMk g h ≫ Y.cokernelProj g = 0 := by
  rw [cokernelProj, homMk_comp, homMk_eq_zero]; exact ⟨biprod.inr, by simp⟩

theorem exact_cokernelProj (g : X.G ⟶ Y.G) (h) (y : (of P).obj T ⟶ Y) (hy : y ≫ Y.cokernelProj g = 0) : ∃ x, x ≫ homMk g h = y := by
  obtain ⟨t, rfl⟩ := exists_gen y
  obtain ⟨k, rfl⟩ := (of_π_eq_zero (X := Y.formalCokernel g) (g := t)).1 (by simpa using hy)
  exact ⟨(of P).map (k ≫ biprod.snd) ≫ X.π, by simp [π_homMk, biprod.desc_eq]⟩

def isColimitCokernel (g : X.G ⟶ Y.G) (h) : IsColimit (CokernelCofork.ofπ _ (homMk_cokernelProj g h)) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun k hk => Classical.indefiniteDescription _ <|
    descend _ ⟨_, π_cokernelProj g⟩ k fun _ y hy => by obtain ⟨x, rfl⟩ := exact_cokernelProj g h y hy; simp [hk]

instance : HasCokernels (Freyd P) := ⟨forall_hom.2 fun g h => ⟨_, isColimitCokernel g h⟩⟩
instance : HasZeroObject (Freyd P) := ⟨_, (of P).map_isZero (isZero_zero P)⟩

instance : HasBinaryBiproducts (Freyd P) := ⟨fun X Y => hasBinaryBiproduct_of_total
  { pt := ⟨biprod.map X.rel Y.rel⟩
    fst := homMk biprod.fst ⟨biprod.fst, by simp⟩
    snd := homMk biprod.snd ⟨biprod.snd, by simp⟩
    inl := homMk biprod.inl ⟨biprod.inl, by simp⟩
    inr := homMk biprod.inr ⟨biprod.inr, by simp⟩
    inl_fst := by simp [homMk_comp, id_def]
    inr_snd := by simp [homMk_comp, id_def]
    inl_snd := by rw [homMk_comp, homMk_eq_zero]; exact ⟨0, by simp⟩
    inr_fst := by rw [homMk_comp, homMk_eq_zero]; exact ⟨0, by simp⟩ } (by simp [homMk_comp, homMk_add, id_def])⟩

instance : HasFiniteBiproducts (Freyd P) :=
  have : HasFiniteProducts (Freyd P) := hasFiniteProducts_of_has_binary_and_terminal
  .of_hasFiniteProducts

theorem mono_of_elements (i : X ⟶ Y) (h : ∀ T (x : (of P).obj T ⟶ X), x ≫ i = 0 → x = 0) : Mono i :=
  Preadditive.mono_of_cancel_zero _ fun {Z} g hg => zero_of_epi_comp Z.π (h _ _ (by simp [hg]))

instance {T T' : P} (f : T ⟶ T') : PreservesLimit (parallelPair f 0) (of P) := ⟨fun {c} hc => by
  have := mono_of_isLimit_fork hc
  have : Mono ((of P).map (Fork.ι c)) := mono_of_elements _ fun _ x hx => by
    obtain ⟨x, rfl⟩ := (of P).map_surjective x
    rw [← Functor.map_comp, Functor.map_eq_zero_iff] at hx
    rw [zero_of_comp_mono _ hx, Functor.map_zero]
  refine ⟨(KernelFork.isLimitMapConeEquiv c _).symm <| KernelFork.IsLimit.ofι' _ (by simp [← Functor.map_comp])
    fun {Z} k hk => Classical.indefiniteDescription _ (factor _ _ ?_)⟩
  obtain ⟨x, hx⟩ := (of P).map_surjective (Z.π ≫ k)
  obtain ⟨l, rfl⟩ := KernelFork.IsLimit.lift' hc x ((of P).map_injective (by simp [hx, hk]))
  exact ⟨(of P).map l, by rw [← hx, Functor.map_comp]⟩⟩

variable [HasKernels P]

theorem coherent (y : (of P).obj T ⟶ Y) : ∃ (W : P) (w : W ⟶ T), (of P).map w ≫ y = 0 ∧
    ∀ S (t : S ⟶ T), (of P).map t ≫ y = 0 → ∃ s, s ≫ w = t := by
  obtain ⟨g, rfl⟩ := exists_gen y
  simp only [← Functor.map_comp_assoc, of_π_eq_zero]
  refine ⟨_, kernel.ι (biprod.fst ≫ Y.rel - biprod.snd ≫ g) ≫ biprod.snd, ⟨kernel.ι _ ≫ biprod.fst, ?_⟩,
    fun S t ⟨h, e⟩ => ⟨kernel.lift _ (biprod.lift h t) (by simp [e]), by simp⟩⟩
  rw [← sub_eq_zero, Category.assoc, Category.assoc, ← Preadditive.comp_sub, kernel.condition]

instance : HasKernels (Freyd P) := ⟨fun {X Y} f => by
  obtain ⟨W, w, w0, hw⟩ := coherent (X.π ≫ f)
  obtain ⟨V, v, v0, hv⟩ := coherent ((of P).map w ≫ X.π)
  obtain ⟨k, hk⟩ := exists_desc (X := ⟨v⟩) _ v0
  have : Mono k := mono_of_elements _ fun _ x hx => by
    obtain ⟨x, rfl⟩ := exists_gen x
    exact of_π_eq_zero.2 (hv _ _ (by rwa [Category.assoc, hk] at hx))
  refine ⟨_, KernelFork.IsLimit.ofι' k (zero_of_epi_comp (π _) (by rw [reassoc_of% hk, w0])) fun {Z} g hg =>
    Classical.indefiniteDescription _ (factor _ _ ?_)⟩
  obtain ⟨t, ht⟩ := exists_gen (Z.π ≫ g)
  obtain ⟨s, rfl⟩ := hw _ t (by simp [reassoc_of% ht, hg])
  exact ⟨(of P).map s ≫ π ⟨v⟩, by rw [Category.assoc, hk, ← ht, Functor.map_comp_assoc]⟩⟩

omit [HasKernels P] in
theorem exists_lift (f : X ⟶ Y) [Epi f] (y : (of P).obj T ⟶ Y) : ∃ x, x ≫ f = y := by
  obtain ⟨g, h, rfl⟩ := exists_homMk f
  exact exact_cokernelProj g h y (by rw [zero_of_epi_comp _ (homMk_cokernelProj g h), comp_zero])

instance : Abelian (Freyd P) where
  normalMonoOfMono f _ := by
    obtain ⟨g, h, rfl⟩ := exists_homMk f
    exact ⟨_, _, homMk_cokernelProj g h, KernelFork.IsLimit.ofι' _ _ fun k hk =>
      Classical.indefiniteDescription _ (factor _ _ (exact_cokernelProj g h _ (by simp [hk])))⟩
  normalEpiOfEpi f _ := ⟨_, _, kernel.condition f, CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
    Classical.indefiniteDescription _ <| descend f (exists_lift f _) k fun _ x hx => by
      rw [← kernel.lift_ι_assoc f x hx, hk, comp_zero]⟩

instance : PreservesFiniteLimits (of P) :=
  have : HasEqualizers P := Preadditive.hasEqualizers_of_hasKernels
  (of P).preservesFiniteLimits_of_preservesKernels

theorem exact_π (X : Freyd P) : (ShortComplex.mk _ _ X.rel_π).Exact := ShortComplex.exact_of_g_is_cokernel _ X.isColimitπ

theorem exact_kernel {T T' : P} (f : T ⟶ T') : ((ShortComplex.mk _ _ (kernel.condition f)).map (of P)).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (isLimitOfHasKernelOfPreservesLimit (of P) f)

end Freyd
end RamanujanBound
