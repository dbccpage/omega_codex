import Gln.GaussianModel.Ramanujan.Descent.Cone
import Gln.GaussianModel.Ramanujan.Stability.Defs

namespace FormsAsCovers.Tests
open CategoryTheory Limits RamanujanBound
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open scoped ZeroObject
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {Q Q' : D → Prop} {A A' B C M X : D}

structure IsTriClass (Q : D → Prop) : Prop where
  zero {A : D} : IsZero A → Q A
  shift {A : D} (n : ℤ) : Q A → Q (A⟦n⟧)
  ext₂ {A B C : D} : IsExt A B C → Q A → Q C → Q B

namespace IsTriClass
variable (h : IsTriClass Q)
include h

theorem ext₁ (t : IsExt A B C) (b : Q B) (c : Q C) : Q A := h.ext₂ t.inv (h.shift _ c) b
theorem ext₃ (t : IsExt A B C) (a : Q A) (b : Q B) : Q C := h.ext₂ t.rot b (h.shift _ a)
theorem iso (e : A ≅ B) (a : Q A) : Q B := h.ext₂ ((IsExt.id_zero A (isZero_zero D)).iso₂ e) a (h.zero (isZero_zero D))

end IsTriClass

structure Overlap (Q Q' : D → Prop) : Prop where
  left : IsTriClass Q
  right : IsTriClass Q'
  factor {X Y} (u : X ⟶ Y) : Q X → Q' Y → ∃ (O : D) (a : X ⟶ O) (b : O ⟶ Y), Q O ∧ Q' O ∧ a ≫ b = u

def Splits (Q Q' : D → Prop) (M : D) : Prop := ∃ A C, IsExt A M C ∧ Q A ∧ Q' C

namespace Overlap
variable [IsTriangulated D] (h : Overlap Q Q')
include h

theorem enlarge (f : A ⟶ M) (u : X ⟶ M) (a : Q A) (c : Q' (cone f)) (x : Q X) :
    ∃ (A' : D) (f' : A' ⟶ M), Q A' ∧ Q' (cone f') ∧ (∃ v, v ≫ f' = f) ∧ ∃ v, v ≫ f' = u := by
  obtain ⟨O, i, j, o, o', e⟩ := h.factor (u ≫ toCone f) x c
  obtain ⟨A', f', t⟩ := IsTri.cocone (toCone f ≫ toCone j)
  obtain ⟨v, w, s, k, -⟩ := (tri_cone f).octahedral_cocone (tri_cone j) t
  refine ⟨A', f', h.left.ext₂ s.isExt a o, h.right.iso t.coneIso.symm (h.right.ext₃ (ext_cone j) o' c), ⟨v, k⟩, t.lift u ?_⟩
  rw [← reassoc_of% e, (tri_cone j).zero, comp_zero]

theorem exists_nine (t : IsExt A B C) (a : Splits Q Q' A) (b : Splits Q Q' B) : ∃ A₁ A₂ B₁ B₂ C₁ C₂, (IsExt A₁ A A₂ ∧ Q A₁ ∧ Q' A₂) ∧
    (IsExt B₁ B B₂ ∧ Q B₁ ∧ Q' B₂) ∧ (IsExt C₁ C C₂ ∧ Q C₁ ∧ Q' C₂) ∧ IsExt A₁ B₁ C₁ ∧ IsExt A₂ B₂ C₂ := by
  obtain ⟨i, p, t⟩ := t
  obtain ⟨A₁, _, ⟨f, _, s⟩, a, a'⟩ := a
  obtain ⟨_, _, ⟨g, _, s'⟩, b, b'⟩ := b
  replace a' := h.right.iso s.coneIso.symm a'
  obtain ⟨B₁, g, b, b', -, v, e⟩ := h.enlarge g (f ≫ i) b (h.right.iso s'.coneIso.symm b') a
  obtain ⟨c, -, n⟩ := nine (tri_cone v) t e
  exact ⟨_, _, _, _, _, _, ⟨ext_cone f, a, a'⟩, ⟨ext_cone g, b, b'⟩, ⟨ext_cone c, h.left.ext₃ (ext_cone v) a b, h.right.ext₃ n a' b'⟩, ext_cone v, n⟩

theorem splits_ext (t : IsExt A B C) (a : Splits Q Q' A) (c : Splits Q Q' C) : Splits Q Q' B := by
  obtain ⟨_, _, s, c, c'⟩ := c
  obtain ⟨_, _, _, _, _, _, -, -, k, -⟩ := h.exists_nine t.inv ⟨_, _, s.shift _, h.left.shift _ c, h.right.shift _ c'⟩ a
  exact ⟨_, _, k⟩

theorem glue {t t' : D → ℝ} (ht : ∀ ⦃A B C⦄, IsExt A B C → Q A → Q B → Q C → t B = t A + t C)
    (ht' : ∀ ⦃A B C⦄, IsExt A B C → Q' A → Q' B → Q' C → t' B = t' A + t' C) (same : ∀ M, Q M → Q' M → t M = t' M) :
    ∃ s : D → ℝ, (∀ ⦃A B C⦄, IsExt A B C → Splits Q Q' A → Splits Q Q' B → s B = s A + s C) ∧ (∀ M, Q M → s M = t M) ∧ ∀ M, Q' M → s M = t' M := by
  have step {A A' M : D} {f : A ⟶ M} {f' : A' ⟶ M} {v} (e : v ≫ f' = f) (a : Q A) (c : Q' (cone f)) (a' : Q A') (c' : Q' (cone f')) :
      t A + t' (cone f) = t A' + t' (cone f') := by
    have o := h.left.ext₃ (ext_cone v) a a'
    have o' := h.right.ext₁ (ext_comp e) c c'
    rw [ht (ext_cone v) a a' o, ht' (ext_comp e) o' c c', same _ o o', add_assoc]
  have ex (M : D) : ∃ x, ∀ ⦃A C⦄, IsExt A M C ∧ Q A ∧ Q' C → x = t A + t' C := by
    by_cases k : Splits Q Q' M
    swap; · exact ⟨0, fun _ _ s => (k ⟨_, _, s⟩).elim⟩
    obtain ⟨A, _, ⟨f, _, s⟩, a, c⟩ := k
    replace c := h.right.iso s.coneIso.symm c
    refine ⟨t A + t' (cone f), fun X C ⟨⟨u, _, s⟩, x, d⟩ => ?_⟩
    obtain ⟨_, _, a', c', ⟨_, e⟩, _, e'⟩ := h.enlarge f u a c x
    have d' := h.right.iso s.coneIso.symm d
    have z := h.right.zero (isZero_zero D)
    linarith [step e a c a' c', step e' x d' a' c', ht' (.id_zero C (isZero_zero D)) d d z, ht' ((IsExt.id_zero _ (isZero_zero D)).iso₂ s.coneIso) d' d z]
  choose s hs using ex
  have o := isZero_zero D
  have z := h.left.zero o
  have z' := h.right.zero o
  refine ⟨s, fun A B C e a b => ?_, fun M m => ?_, fun M m => ?_⟩
  · obtain ⟨_, _, _, _, _, _, a, b, c, u, v⟩ := h.exists_nine e a b
    linarith [hs _ a, hs _ b, hs _ c, ht u a.2.1 b.2.1 c.2.1, ht' v a.2.2 b.2.2 c.2.2]
  · linarith [hs M ⟨.id_zero M o, m, z'⟩, ht' (.id_zero 0 o) z' z' z']
  · linarith [hs M ⟨.zero_id o M, z, m⟩, ht (.id_zero 0 o) z z z]

end Overlap
end FormsAsCovers.Tests
