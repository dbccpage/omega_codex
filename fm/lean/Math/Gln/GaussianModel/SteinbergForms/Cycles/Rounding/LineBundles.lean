import Gln.GaussianModel.Foundations.Sites.Supports

noncomputable section

namespace SteinbergForms.Round
open GaussianFoundations Function Filter

@[ext] structure Move where
  app : Site → Site
  inj : Injective app

namespace Move

instance instMonoid : Monoid Move where
  mul f g := ⟨f.app ∘ g.app, f.inj.comp g.inj⟩
  one := ⟨id, injective_id⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem mul_app (f g : Move) (s) : (f * g).app s = f.app (g.app s) := rfl
@[simp] theorem app_inj (f : Move) {s t} : f.app s = f.app t ↔ s = t := f.inj.eq_iff

def halves : Site ⊕ Site ≃ Site := (Cardinal.eq.1 (by simp)).some

def left : Move := ⟨fun s => halves (.inl s), halves.injective.comp Sum.inl_injective⟩
def right : Move := ⟨fun s => halves (.inr s), halves.injective.comp Sum.inr_injective⟩

@[simp] theorem left_ne (s t) : left.app s ≠ right.app t := by simp [left, right]

theorem exists_join (f g : Move) (h : ∀ s t, f.app s ≠ g.app t) :
    ∃ k : Move, k * left = f ∧ k * right = g ∧ ∀ s, ∃ t, k.app s = f.app t ∨ k.app s = g.app t :=
  ⟨⟨fun s => Sum.elim f.app g.app (halves.symm s), (f.inj.sumElim g.inj h).comp halves.symm.injective⟩, by ext; simp [left], by ext; simp [right],
    fun s => by dsimp only; rcases halves.symm s with t | t <;> exact ⟨t, by simp⟩⟩

theorem exists_swap : ∃ k : Move, k * left = right ∧ k * right = left :=
  (exists_join right left fun _ _ => (left_ne _ _).symm).imp fun _ h => ⟨h.1, h.2.1⟩

theorem exists_assoc : ∃ k : Move, k * (left * left) = left ∧ k * (left * right) = right * left ∧ k * right = right * right := by
  obtain ⟨j, a, b, c⟩ := exists_join left (right * left) (by simp)
  obtain ⟨k, d, e, -⟩ := exists_join j (right * right) fun s t => by obtain ⟨u, e | e⟩ := c s <;> simp [e]
  exact ⟨k, by simp [← mul_assoc, *]⟩

def Fixed {α : Type*} [MulAction Move α] (x : α) : Prop := ∃ U : Set Site, U.Countable ∧ ∀ g : Move, (∀ s ∈ U, g.app s = s) → g • x = x

def back : Filter Move := ⨅ U : {U : Set Site // U.Countable}, 𝓟 {g | ∀ s ∈ U.1, g.app (left.app s) = s}

instance : back.NeBot := by
  have : Nonempty Move := ⟨1⟩
  refine iInf_neBot_of_directed (fun U V => ⟨⟨_, U.2.union V.2⟩, principal_mono.2 fun g h s m => h s (.inl m),
    principal_mono.2 fun g h s m => h s (.inr m)⟩) fun U => principal_neBot_iff.2 ?_
  obtain ⟨g, h⟩ := Site.exists_extend U.2 left.inj.injOn
  exact ⟨⟨g.symm, g.symm.injective⟩, fun s m => by simp [← h s m]⟩

theorem Fixed.back {α : Type*} [MulAction Move α] {x : α} (h : Fixed x) : ∀ᶠ g in back, g • left • x = x :=
  have ⟨U, c, e⟩ := h
  mem_iInf_of_mem ⟨U, c⟩ fun g k => (mul_smul ..).symm.trans (e (g * left) k)

end Move

open Move

structure Bundles (σ : Type) where
  R : Type
  [ring : Ring R]
  [act : MulSemiringAction Move R]
  Line : Type
  [monoid : CommMonoid Line]
  [action : MulDistribMulAction Move Line]
  width : Line → σ → ℝ
  Hom : Line → Line → AddSubgroup R
  commute (x y : R) : Commute (left • x) (right • y)
  fixed (x : R) : Fixed x
  fixed_line (L : Line) : Fixed L
  width_mul (L E) : width (L * E) = width L + width E
  width_smul (g : Move) (L) : width (g • L) = width L
  one_mem : 1 ∈ Hom 1 1
  comp_mem {L L' L'' f g} : g ∈ Hom L' L'' → f ∈ Hom L L' → g * f ∈ Hom L L''
  smul_mem {L L' f} (g : Move) : f ∈ Hom L L' → g • f ∈ Hom (g • L) (g • L')
  tensor_mem {L L' E E' f g} : f ∈ Hom L L' → g ∈ Hom E E' → left • f * right • g ∈ Hom (left • L * right • E) (left • L' * right • E')
  exists_line (w) : ∃ L, 1 ∈ Hom L L ∧ width L = w
  exists_iso {L L'} : 1 ∈ Hom L L → 1 ∈ Hom L' L' → width L = width L' → ∃ f ∈ Hom L L', ∃ g ∈ Hom L' L, g * f = 1 ∧ f * g = 1

attribute [instance] Bundles.ring Bundles.act Bundles.monoid Bundles.action
attribute [simp] Bundles.width_mul Bundles.width_smul

namespace Bundles
variable {σ : Type} (𝔅 : Bundles σ)

@[simp] theorem width_one : 𝔅.width 1 = 0 := by simpa [-width_mul] using 𝔅.width_mul 1 1

def When (p : Prop) (L L' : 𝔅.Line) : AddSubgroup 𝔅.R where
  carrier := {x | x ∈ 𝔅.Hom L L' ∧ (x ≠ 0 → p)}
  zero_mem' := by simp
  add_mem' {x y} h k := ⟨add_mem h.1 k.1, fun n => by by_cases e : x = 0; exacts [k.2 (by simpa [e] using n), h.2 e]⟩
  neg_mem' h := by simpa using h

variable {𝔅} in
theorem When.mono {p q : Prop} {L L' x} (h : x ∈ 𝔅.When p L L') (l : p → q) : x ∈ 𝔅.When q L L' := ⟨h.1, l ∘ h.2⟩

end Bundles
end SteinbergForms.Round
