import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.StabilityCondition
import Gln.GaussianModel.SteinbergForms.Lifting.Statements

noncomputable section

namespace SteinbergForms.Lifting.Sector
open CategoryTheory Limits RamanujanBound Slicing Preadditive

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {J : Type} (S : Sector D r) (A : Levels J r)

def Fits (K Q : J → D) : Prop := ∃ k, ∀ γ, S.σ.below k (K γ) ∧ S.σ.above (k - 3) (Q γ)

structure Obj where
  obj : J → D
  narrow : S.Fits obj obj
  act (α β) : A.B → (obj α ⟶ obj β)
  up (α β) : A.B → (obj α ⟶ S.τ.obj (obj β))
  up_x (γ i) : up γ γ (A.x i) = S.x i _
  act_x {α β f} (i) : f ∈ A.sec α β 0 → act α β f ≫ S.x i _ = up α β (A.x i * f)
  rel {α β β' γ f g} {ι : Type} [Fintype ι] {f' g' : ι → A.B} : f ∈ A.sec β γ 1 → g ∈ A.sec α β 1 → (∀ k, f' k ∈ A.sec β' γ 1) →
    (∀ k, g' k ∈ A.sec α β' 1) → f * g = ∑ k, f' k * g' k → up α β g ≫ S.τ.map (up β γ f) = ∑ k, up α β' (g' k) ≫ S.τ.map (up β' γ (f' k))

variable {S A} {α β β' γ : J} {f g f' g' : A.B} {a b a' b' : ℝ}

namespace Fits

variable {K Q : J → D} {X Y : D}

theorem of (k : ∀ γ, S.σ.below a (K γ)) (q : ∀ γ, S.σ.above b (Q γ)) (l : a ≤ b + 3 := by angles) : S.Fits K Q := ⟨a, fun γ => ⟨k γ, (q γ).mono⟩⟩

def Near (S : Sector D r) (Q : J → D) (Z : D) : Prop := ∀ a, (∀ γ, S.σ.above a (Q γ)) → S.σ.above (a - 1 / 10) Z

theorem near₀ : Near S Q (Q β) := fun _ h => (h β).mono
theorem near₁ : Near S Q (S.τ.obj (Q β)) := fun _ h => S.above (h β)
theorem near₂ : Near S Q (S.τ.obj (S.τ.obj (Q β))) := fun _ h => S.above (S.turns.above (h β))

theorem left (h : S.Fits K Q) {Z} {j : X ⟶ Y} {p : Y ⟶ Z} (t : IsTri j p) (n : Near S Q Z) {u v : K α ⟶ X} : u ≫ j = v ≫ j → u = v :=
  have ⟨k, h⟩ := h; t.cancel_left ((h α).1.perp ((n _ fun γ => (h γ).2).shift (θ := k) (-1)))

theorem right (h : S.Fits K Q) {Z} {j : K α ⟶ X} {p : X ⟶ Y} (t : IsTri j p) (n : Near S Q Z) {u v : Y ⟶ Z} : p ≫ u = p ≫ v → u = v :=
  have ⟨k, h⟩ := h; t.cancel_right (((h α).1.shift (θ := k - 3 - 1 / 10) 1).perp (n _ fun γ => (h γ).2))

theorem ext [IsTriangulated D] (h : S.Fits K Q) {Z} (n : Near S Q Z) {u v : K α ⟶ Z} (e : ∀ i, u ≫ S.x i _ = v ≫ S.x i _) : u = v :=
  have ⟨_, h⟩ := h; S.ext (h α).1 (n _ fun γ => (h γ).2) e

end Fits

namespace Obj

structure Within (E : S.Obj A) (a b : ℝ) : Prop where
  above (γ : J) : S.σ.above a (E.obj γ)
  below (γ : J) : S.σ.below b (E.obj γ)

theorem Within.mono {E : S.Obj A} (h : E.Within a b) (l : a' ≤ a := by angles) (l' : b ≤ b' := by angles) : E.Within a' b' :=
  ⟨fun γ => (h.1 γ).mono, fun γ => (h.2 γ).mono⟩

theorem Within.fits {E F : S.Obj A} (h : E.Within a b) (k : F.Within a' b') (l : b ≤ a' + 3 := by angles) : S.Fits E.obj F.obj := .of h.2 k.1

section
variable (E : S.Obj A)

theorem up_comm (p : f ∈ A.sec β γ 1) (q : g ∈ A.sec α β 1) (p' : f' ∈ A.sec β' γ 1) (q' : g' ∈ A.sec α β' 1) (e : f * g = f' * g') :
    E.up α β g ≫ S.τ.map (E.up β γ f) = E.up α β' g' ≫ S.τ.map (E.up β' γ f') := by
  simpa using E.rel p q (fun _ : Unit => p') (fun _ => q') (by simpa)

theorem x_eq (i γ) : S.x i (S.τ.obj (E.obj γ)) = S.τ.map (E.up γ γ (A.x i)) := by rw [E.up_x, S.x_twist]

theorem up_up (p : f ∈ A.sec β γ 1) (q : g ∈ A.sec α β 1) :
    ∃ t : Fin r → A.B, (∀ i, t i ∈ A.sec α γ 1) ∧ E.up α β g ≫ S.τ.map (E.up β γ f) = ∑ i, E.up α γ (t i) ≫ S.x i _ :=
  (A.generates one_pos _ (A.mul_mem p q)).imp fun _ h => ⟨h.1, by simpa only [E.x_eq] using E.rel p q (A.x_mem γ) h.1 h.2⟩

variable [IsTriangulated D]

theorem up_add (p : f ∈ A.sec α β 1) (q : g ∈ A.sec α β 1) : E.up α β (f + g) = E.up α β f + E.up α β g := E.narrow.ext Fits.near₁ fun i => by
  simpa [E.x_eq] using E.rel (g' := ![f, g]) (A.x_mem β i) (add_mem p q) (fun _ => A.x_mem β i) (by simp [p, q]) (by simp [mul_add])

theorem up_act (p : f ∈ A.sec β γ 0) (q : g ∈ A.sec α β 1) : E.up α β g ≫ S.τ.map (E.act β γ f) = E.up α γ (f * g) :=
  E.narrow.ext Fits.near₁ fun i => by
    rw [E.x_eq, E.up_comm (A.x_mem γ i) (A.mul_mem p q) (A.mul_mem (A.x_mem γ i) p) q (mul_assoc ..).symm]
    simp [← E.act_x i p, E.up_x]

theorem act_up (p : f ∈ A.sec β γ 1) (q : g ∈ A.sec α β 0) : E.act α β g ≫ E.up β γ f = E.up α γ (f * g) := E.narrow.ext Fits.near₁ fun i => by
  rw [Category.assoc, S.comp_x i (E.up β γ f), reassoc_of% E.act_x i q, E.x_eq]
  exact E.up_comm p (A.mul_mem (A.x_mem β i) q) (A.x_mem γ i) (A.mul_mem p q) ((A.x_comm i f).left_comm g).symm

theorem act_one (γ) : E.act γ γ 1 = 𝟙 _ := E.narrow.ext Fits.near₀ fun i => by simp [E.act_x i (A.one_mem γ), E.up_x]

theorem act_mul (p : f ∈ A.sec β γ 0) (q : g ∈ A.sec α β 0) : E.act α γ (f * g) = E.act α β g ≫ E.act β γ f := E.narrow.ext Fits.near₀ fun i => by
  rw [Category.assoc, E.act_x i p, E.act_x i (A.mul_mem p q), E.act_up (A.mul_mem (A.x_mem γ i) p) q, mul_assoc]

abbrev toMod : A.base.Mod D where
  obj := E.obj
  act := E.act
  act_one := E.act_one
  act_mul := E.act_mul
  act_add p q := E.narrow.ext Fits.near₀ fun i => by
    rw [add_comp, E.act_x i p, E.act_x i q, E.act_x i (add_mem p q), mul_add, E.up_add (A.mul_mem (A.x_mem _ i) p) (A.mul_mem (A.x_mem _ i) q)]

end

@[ext] structure Hom (E F : S.Obj A) where
  app (γ : J) : E.obj γ ⟶ F.obj γ
  act {α β : J} {f : A.B} : f ∈ A.sec α β 0 → E.act α β f ≫ app β = app α ≫ F.act α β f
  up {α β : J} {f : A.B} : f ∈ A.sec α β 1 → E.up α β f ≫ S.τ.map (app β) = app α ≫ F.up α β f

attribute [reassoc] Hom.act Hom.up

instance instCategory : Category (S.Obj A) where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, by simp, by simp⟩
  comp u v := ⟨fun γ => u.app γ ≫ v.app γ, fun h => by simp [u.act_assoc h, v.act h], fun h => by simp [u.up_assoc h, v.up h]⟩

variable {E F G : S.Obj A}

@[ext] theorem hom_ext {u v : E ⟶ F} (h : ∀ γ, u.app γ = v.app γ) : u = v := Hom.ext (funext h)
@[simp] theorem id_app (γ) : Hom.app (𝟙 E) γ = 𝟙 _ := rfl
@[simp] theorem comp_app (u : E ⟶ F) (v : F ⟶ G) (γ) : (u ≫ v).app γ = u.app γ ≫ v.app γ := rfl

instance : Zero (E ⟶ F) := ⟨⟨fun _ => 0, by simp, by simp⟩⟩
instance : Add (E ⟶ F) := ⟨fun u v => ⟨fun γ => u.app γ + v.app γ, fun h => by simp [u.act h, v.act h], fun h => by simp [u.up h, v.up h]⟩⟩
instance : SMul ℤ (E ⟶ F) := ⟨fun n u => ⟨fun γ => n • u.app γ, fun h => by simp [u.act h], fun h => by simp [u.up h]⟩⟩
instance : SMul ℕ (E ⟶ F) := ⟨fun n u => (n : ℤ) • u⟩
instance : Neg (E ⟶ F) := ⟨fun u => (-1 : ℤ) • u⟩
instance : Sub (E ⟶ F) := ⟨fun u v => u + -v⟩

@[simp] theorem zero_app (γ) : Hom.app (0 : E ⟶ F) γ = 0 := rfl
@[simp] theorem add_app (u v : E ⟶ F) (γ) : (u + v).app γ = u.app γ + v.app γ := rfl
@[simp] theorem neg_app (u : E ⟶ F) (γ) : (-u).app γ = -u.app γ := neg_one_zsmul _
@[simp] theorem sub_app (u v : E ⟶ F) (γ) : (u - v).app γ = u.app γ - v.app γ := by rw [sub_eq_add_neg (u.app γ), ← neg_app]; rfl

instance : AddCommGroup (E ⟶ F) := Function.Injective.addCommGroup (fun u : E ⟶ F => u.app) (fun _ _ => Hom.ext) rfl
  (fun _ _ => rfl) (fun _ => funext (neg_app _)) (fun _ _ => funext (sub_app _ _)) (fun u n => natCast_zsmul u.app n) fun _ _ => rfl

instance instPreadditive : Preadditive (S.Obj A) where

def IsShort (u : E ⟶ F) (v : F ⟶ G) : Prop := ∀ γ, IsTri (u.app γ) (v.app γ)

@[reassoc] theorem IsShort.zero {u : E ⟶ F} {v : F ⟶ G} (h : IsShort u v) : u ≫ v = 0 := hom_ext fun γ => (h γ).zero

namespace IsShort

variable {P : S.Obj A} {j : E ⟶ F} {p : F ⟶ G} (t : IsShort j p)
include t

theorem exists_left (h : S.Fits P.obj G.obj) (u : P ⟶ F) {v : ∀ γ, P.obj γ ⟶ E.obj γ} (e : ∀ γ, v γ ≫ j.app γ = u.app γ) : ∃ w : P ⟶ E, w.app = v :=
  ⟨⟨v, fun m => h.left (t _) Fits.near₀ (by simp [e, j.act m, u.act m, reassoc_of% e]),
    fun m => h.left ((t _).map S.τ) Fits.near₁ (by simp [← Functor.map_comp, e, j.up m, u.up m, reassoc_of% e])⟩, rfl⟩

theorem exists_right (h : S.Fits E.obj P.obj) (u : F ⟶ P) {v : ∀ γ, G.obj γ ⟶ P.obj γ} (e : ∀ γ, p.app γ ≫ v γ = u.app γ) : ∃ w : G ⟶ P, w.app = v :=
  ⟨⟨v, fun m => h.right (t _) Fits.near₀ (by simp [e, ← p.act_assoc m, u.act m, reassoc_of% e]),
    fun m => h.right (t _) Fits.near₁ (by simp [← Functor.map_comp, e, ← p.up_assoc m, u.up m, reassoc_of% e])⟩, rfl⟩

theorem lift (h : S.Fits P.obj G.obj) (u : P ⟶ F) (z : u ≫ p = 0) : ∃ w, w ≫ j = u := by
  choose v e using fun γ => (t γ).lift (u.app γ) congr(($z).app γ)
  obtain ⟨w, rfl⟩ := t.exists_left h u e
  exact ⟨w, hom_ext e⟩

theorem desc (h : S.Fits E.obj P.obj) (u : F ⟶ P) (z : j ≫ u = 0) : ∃ w, p ≫ w = u := by
  choose v e using fun γ => (t γ).desc (u.app γ) congr(($z).app γ)
  obtain ⟨w, rfl⟩ := t.exists_right h u e
  exact ⟨w, hom_ext e⟩

theorem left (h : S.Fits P.obj G.obj) {u v : P ⟶ E} (e : u ≫ j = v ≫ j) : u = v := hom_ext fun γ => h.left (t γ) Fits.near₀ congr(($e).app γ)

theorem right (h : S.Fits E.obj P.obj) {u v : G ⟶ P} (e : p ≫ u = p ≫ v) : u = v := hom_ext fun γ => h.right (t γ) Fits.near₀ congr(($e).app γ)

end IsShort

variable [IsTriangulated D] (E) {K Q : J → D} {j : ∀ γ, K γ ⟶ E.obj γ} {p : ∀ γ, E.obj γ ⟶ Q γ} (t : ∀ γ, IsTri (j γ) (p γ)) (h : S.Fits K Q)
  (z : ∀ {α β f}, f ∈ A.sec α β 1 → j α ≫ E.up α β f ≫ S.τ.map (p β) = 0)
include h z

theorem stable_act (m : f ∈ A.sec α β 0) : j α ≫ E.act α β f ≫ p β = 0 :=
  h.ext Fits.near₀ fun i => by simp [S.comp_x i (p β), reassoc_of% E.act_x i m, z (A.mul_mem (A.x_mem β i) m)]

include t

theorem exists_sub (n : S.Fits K K) {P : ∀ K : J → D, (∀ γ, K γ ⟶ E.obj γ) → Prop} (c : P K j) : ∃ (F : S.Obj A) (u : F ⟶ E), P F.obj u.app := by
  choose! a ea using fun α β f m => (t β).lift (j α ≫ E.act α β f) (by simpa using E.stable_act h z m)
  choose! b eb using fun α β f m => ((t β).map S.τ).lift (j α ≫ E.up α β f) (by simpa using z m)
  have two {α β γ f g} (m : f ∈ A.sec β γ 1) (m' : g ∈ A.sec α β 1) :
      b α β g ≫ S.τ.map (b β γ f) ≫ S.τ.map (S.τ.map (j γ)) = j α ≫ E.up α β g ≫ S.τ.map (E.up β γ f) := by
    rw [← Functor.map_comp, eb _ _ _ m, Functor.map_comp, reassoc_of% eb _ _ _ m']
  refine ⟨⟨K, n, a, b, fun γ i => h.left ((t γ).map S.τ) Fits.near₁ ?_, fun i m => h.left ((t _).map S.τ) Fits.near₁ ?_,
    fun x y x' y' e => h.left (((t _).map S.τ).map S.τ) Fits.near₂ ?_⟩, ⟨j, ea _ _ _, eb _ _ _⟩, c⟩
  · rw [eb _ _ _ (A.x_mem γ i), E.up_x, S.comp_x]
  · rw [eb _ _ _ (A.mul_mem (A.x_mem _ i) m), Category.assoc, ← S.comp_x, reassoc_of% ea _ _ _ m, E.act_x i m]
  · simp [sum_comp, two, x, y, x', y', E.rel x y x' y' e, comp_sum]

theorem exists_quot (n : S.Fits Q Q) {P : ∀ Q : J → D, (∀ γ, E.obj γ ⟶ Q γ) → Prop} (c : P Q p) : ∃ (F : S.Obj A) (u : E ⟶ F), P F.obj u.app := by
  choose! a ea using fun α β f m => (t α).desc (E.act α β f ≫ p β) (E.stable_act h z m)
  choose! b eb using fun α β f m => (t α).desc (E.up α β f ≫ S.τ.map (p β)) (z m)
  have two {α β γ f g} (m : f ∈ A.sec β γ 1) (m' : g ∈ A.sec α β 1) :
      p α ≫ b α β g ≫ S.τ.map (b β γ f) = (E.up α β g ≫ S.τ.map (E.up β γ f)) ≫ S.τ.map (S.τ.map (p γ)) := by
    rw [reassoc_of% eb _ _ _ m', ← Functor.map_comp, eb _ _ _ m]; simp
  refine ⟨⟨Q, n, a, b, fun γ i => h.right (t γ) Fits.near₁ ?_, fun i m => h.right (t _) Fits.near₁ ?_,
    fun x y x' y' e => h.right (t _) Fits.near₂ ?_⟩, ⟨p, fun m => (ea _ _ _ m).symm, fun m => (eb _ _ _ m).symm⟩, c⟩
  · rw [eb _ _ _ (A.x_mem γ i), E.up_x, S.comp_x]
  · rw [eb _ _ _ (A.mul_mem (A.x_mem _ i) m), reassoc_of% ea _ _ _ m, S.comp_x, reassoc_of% E.act_x i m]
  · simp only [comp_sum, two, x, y, x', y', ← sum_comp, ← E.rel x y x' y' e]

end Obj
end SteinbergForms.Lifting.Sector
