import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.CategoryTheory.Center.Preadditive

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits ZeroObject

variable {C : Type*} [Category C] [Abelian C] {A B X X' X₀ X₁ : C}

def IsSES (A X B : C) : Prop := ∃ (f : A ⟶ X) (g : X ⟶ B) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact

theorem isSES_of_shortExact {S : ShortComplex C} (h : S.ShortExact) : IsSES S.X₁ S.X₂ S.X₃ := ⟨_, _, _, h⟩

theorem IsSES.congr {A' B' : C} (h : IsSES A X B) (a : A ≅ A') (x : X ≅ X') (b : B ≅ B') : IsSES A' X' B' := by
  obtain ⟨f, g, w, h⟩ := h
  exact ⟨a.inv ≫ f ≫ x.hom, x.inv ≫ g ≫ b.hom, by simp [reassoc_of% w], ShortComplex.shortExact_of_iso (by exact ShortComplex.isoMk a x b) h⟩

theorem isSES_kernel (f : A ⟶ B) : IsSES (kernel f) A (image f) :=
  (isSES_of_shortExact (shortExact_kernel (factorThruImage f))).congr (kernelFactorThruImage f) (.refl _) (.refl _)

theorem isSES_cokernel (f : A ⟶ B) : IsSES (image f) B (cokernel f) :=
  (isSES_of_shortExact (shortExact_cokernel (image.ι f))).congr (.refl _) (.refl _) (cokernelImageι f)

theorem IsSES.refine (h : IsSES A X B) (h' : IsSES X₀ X X₁) :
    ∃ A₀ B₀ A₁ B₁, IsSES A₀ X₀ B₀ ∧ IsSES A₁ X₁ B₁ ∧ IsSES A₀ A A₁ ∧ IsSES B₀ B B₁ := by
  obtain ⟨f, g, w, h⟩ := h
  obtain ⟨i, p, w', h'⟩ := h'
  have := h.mono_f; have := h.epi_g; have := h'.mono_f; have := h'.epi_g
  dsimp at *
  obtain ⟨a, ha⟩ := h'.exact.lift' (kernel.ι (f ≫ p) ≫ f) (by simp)
  obtain ⟨a', ha'⟩ := h.exact.lift' (kernel.ι (i ≫ g) ≫ i) (by simp)
  obtain ⟨b, hb⟩ := h'.exact.desc' (g ≫ cokernel.π (i ≫ g)) (by simpa only [Category.assoc] using cokernel.condition (i ≫ g))
  obtain ⟨b', hb'⟩ := h.exact.desc' (p ≫ cokernel.π (f ≫ p)) (by simpa only [Category.assoc] using cokernel.condition (f ≫ p))
  dsimp at *
  refine ⟨_, _, _, _, isSES_kernel (i ≫ g), (isSES_cokernel (f ≫ p)).congr (.refl _) (.refl _) ?_,
    (isSES_kernel (f ≫ p)).congr ?_ (.refl _) (.refl _), isSES_cokernel (i ≫ g)⟩
  · exact ⟨cokernel.desc _ b (by simp [hb, reassoc_of% w]), cokernel.desc _ b' (by simp [hb', reassoc_of% w']),
      by ext; simp [← cancel_epi p, reassoc_of% hb, hb'], by ext; simp [← cancel_epi g, reassoc_of% hb', hb]⟩
  · exact ⟨kernel.lift _ a (by simp [reassoc_of% ha, w]), kernel.lift _ a' (by simp [reassoc_of% ha', w']),
      by ext; simp [← cancel_mono f, ha, ha'], by ext; simp [← cancel_mono i, ha, ha']⟩

variable {M : Type*} [AddCommGroup M] {P : C → Prop} {β : C → M} {r s : M}

structure AdditiveOn (P : C → Prop) (β : C → M) : Prop where
  out {A X B : C} : IsSES A X B → P X → P A ∧ P B ∧ β X = β A + β B

inductive Filt (P : C → Prop) (β : C → M) : C → M → Prop
  | of {X : C} : P X → Filt P β X (β X)
  | ext {A X B : C} {r s : M} : IsSES A X B → Filt P β A r → Filt P β B s → Filt P β X (r + s)

theorem Filt.split (h : AdditiveOn P β) (x : Filt P β X r) (e : IsSES A X B) : ∃ a b, Filt P β A a ∧ Filt P β B b ∧ r = a + b := by
  induction x generalizing A B with
  | of p => exact ⟨_, _, .of (h.out e p).1, .of (h.out e p).2.1, (h.out e p).2.2⟩
  | ext e' _ _ i j =>
    obtain ⟨_, _, _, _, e₀, e₁, a, b⟩ := e.refine e'
    obtain ⟨_, _, a₀, b₀, rfl⟩ := i e₀
    obtain ⟨_, _, a₁, b₁, rfl⟩ := j e₁
    exact ⟨_, _, .ext a a₀ a₁, .ext b b₀ b₁, by abel⟩

theorem Filt.unique (h : AdditiveOn P β) (x : Filt P β X r) (y : Filt P β X s) : r = s := by
  induction x generalizing s with
  | of p =>
    induction y with
    | of => rfl
    | ext e _ _ i j => rw [(h.out e p).2.2, i (h.out e p).1, j (h.out e p).2.1]
  | ext e _ _ i j =>
    obtain ⟨_, _, a, b, rfl⟩ := y.split h e
    rw [i a, j b]

def extend (P : C → Prop) (β : C → M) (X : C) : M := Classical.epsilon (Filt P β X)

theorem Filt.extend_eq (h : AdditiveOn P β) (x : Filt P β X r) : extend P β X = r :=
  (Classical.epsilon_spec ⟨r, x⟩).unique h x

section
variable {D : Type*} [Category D] [Preadditive D] {ι : Type*} (τ : ι → CatCenter D) {Y Z : D}

def Killed (Y : D) : Prop := ∀ i, (τ i).app Y = 0

def Nilp (Y : D) : Prop := ∀ i, ∃ n : ℕ, (τ i ^ n).app Y = 0

variable {τ} {z : CatCenter D}

theorem app_of_mono (f : Y ⟶ Z) [Mono f] (h : z.app Z = 0) : z.app Y = 0 := by
  rw [← cancel_mono f, ← z.naturality, h]; simp

theorem app_of_epi (f : Y ⟶ Z) [Epi f] (h : z.app Y = 0) : z.app Z = 0 := by
  rw [← cancel_epi f, z.naturality, h]; simp

theorem Killed.of_mono (h : Killed τ Z) (f : Y ⟶ Z) [Mono f] : Killed τ Y := fun i => app_of_mono f (h i)
theorem Killed.of_epi (h : Killed τ Y) (f : Y ⟶ Z) [Epi f] : Killed τ Z := fun i => app_of_epi f (h i)
theorem Nilp.of_mono (h : Nilp τ Z) (f : Y ⟶ Z) [Mono f] : Nilp τ Y := fun i => (h i).imp fun _ => app_of_mono f
theorem Nilp.of_epi (h : Nilp τ Y) (f : Y ⟶ Z) [Epi f] : Nilp τ Z := fun i => (h i).imp fun _ => app_of_epi f
theorem Killed.nilp (h : Killed τ Y) : Nilp τ Y := fun i => ⟨1, by simpa using h i⟩

end

variable {ι : Type*} {τ : ι → CatCenter C}

theorem IsSES.nilp_iff (e : IsSES A X B) : Nilp τ X ↔ Nilp τ A ∧ Nilp τ B := by
  obtain ⟨f, g, w, e⟩ := e
  have := e.mono_f; have := e.epi_g
  refine ⟨fun h => ⟨h.of_mono f, h.of_epi g⟩, fun ⟨a, b⟩ i => ?_⟩
  obtain ⟨m, a⟩ := a i
  obtain ⟨n, b⟩ := b i
  obtain ⟨u, hu⟩ := e.exact.lift' ((τ i ^ n).app X) (by dsimp; rw [← CatCenter.naturality, b, comp_zero])
  dsimp at u hu
  exact ⟨n + m, by rw [pow_add, CatCenter.mul_app, ← hu, Category.assoc, CatCenter.naturality, a]; simp⟩

variable [Finite ι]

theorem Nilp.induction {motive : C → Prop} (killed : ∀ X, Killed τ X → motive X)
    (step : ∀ X i, Nilp τ X → motive (kernel ((τ i).app X)) → motive (image ((τ i).app X)) → motive (cokernel ((τ i).app X)) → motive X)
    (h : Nilp τ X) : motive X := by
  classical
  choose n h using h
  induction n using WellFoundedLT.induction generalizing X with | _ n ih
  by_cases! l : ∀ i, n i ≤ 1
  · exact killed _ fun i => by rw [← pow_one (τ i), ← pow_mul_pow_sub _ (l i), CatCenter.mul_app, h, zero_comp]
  obtain ⟨i, l⟩ := l
  have next {Y : C} (m : ℕ) (lt : m < n i) (a : (τ i ^ m).app Y = 0) (b : ∀ j, (τ j ^ n j).app Y = 0) : motive Y :=
    ih (Function.update n i m) (by simpa) fun j => by obtain rfl | e := eq_or_ne j i <;> simp [*]
  refine step X i (fun j => ⟨_, h j⟩) (next 1 l ?_ fun j => app_of_mono (kernel.ι _) (h j))
    (next (n i - 1) (by omega) ?_ fun j => app_of_mono (image.ι _) (h j)) (next 1 l ?_ fun j => app_of_epi (cokernel.π _) (h j))
  · rw [pow_one, ← cancel_mono (kernel.ι _), ← CatCenter.naturality]; simp
  · rw [← cancel_mono (image.ι _), ← CatCenter.naturality, ← cancel_epi (factorThruImage _), image.fac_assoc, ← CatCenter.mul_app,
      mul_pow_sub_one (by omega), h]; simp
  · rw [pow_one, ← cancel_epi (cokernel.π _), CatCenter.naturality]; simp

theorem Nilp.filt (h : Nilp τ X) (β : C → M) : ∃ r, Filt (Killed τ) β X r :=
  h.induction (motive := fun X => ∃ r, Filt (Killed τ) β X r) (fun _ k => ⟨_, .of k⟩) fun _ _ _ ⟨_, a⟩ ⟨_, b⟩ _ => ⟨_, .ext (isSES_kernel _) a b⟩

theorem Nilp.extend_add (h : AdditiveOn (Killed τ) β) (x : Nilp τ X) (e : IsSES A X B) :
    extend (Killed τ) β X = extend (Killed τ) β A + extend (Killed τ) β B := by
  obtain ⟨_, a⟩ := (e.nilp_iff.1 x).1.filt β
  obtain ⟨_, b⟩ := (e.nilp_iff.1 x).2.filt β
  rw [a.extend_eq h, b.extend_eq h, (Filt.ext e a b).extend_eq h]

variable {β ρ : C → ℝ}

theorem Nilp.le_of_quotients (h : AdditiveOn (Killed τ) β) (a : IsAdditive ρ) (x : Nilp τ X) :
    (∀ (Q : C) (p : X ⟶ Q), Epi p → Killed τ Q → |β Q| ≤ ρ Q) → |extend (Killed τ) β X| ≤ ρ X := by
  refine x.induction (motive := fun X => (∀ (Q : C) (p : X ⟶ Q), Epi p → Killed τ Q → |β Q| ≤ ρ Q) → |extend (Killed τ) β X| ≤ ρ X)
    (fun X k b => ?_) fun X i x _ u v b => ?_
  · rw [(Filt.of k).extend_eq h]; exact b _ (𝟙 _) inferInstance k
  · rw [x.extend_add h (isSES_cokernel ((τ i).app X))]
    grw [abs_add_le, u fun _ p _ => b _ (factorThruImage _ ≫ p) inferInstance, v fun _ p _ => b _ (cokernel.π _ ≫ p) inferInstance]
    simp [a.cokernel]

theorem Nilp.le_of_subobjects (h : AdditiveOn (Killed τ) β) (a : IsAdditive ρ) (x : Nilp τ X) :
    (∀ (A : C) (i : A ⟶ X), Mono i → Killed τ A → |β A| ≤ ρ A) → |extend (Killed τ) β X| ≤ ρ X := by
  refine x.induction (motive := fun X => (∀ (A : C) (i : A ⟶ X), Mono i → Killed τ A → |β A| ≤ ρ A) → |extend (Killed τ) β X| ≤ ρ X)
    (fun X k b => ?_) fun X i x u v _ b => ?_
  · rw [(Filt.of k).extend_eq h]; exact b _ (𝟙 _) inferInstance k
  · rw [x.extend_add h (isSES_kernel ((τ i).app X))]
    grw [abs_add_le, u fun _ p _ => b _ (p ≫ kernel.ι _) inferInstance, v fun _ p _ => b _ (p ≫ image.ι _) inferInstance]
    simp [a.kernel]

end RamanujanBound.Pairing
