import Mathlib

namespace Weil
attribute [local simp] funext_iff

abbrev Mult (G : Type) := G → ℕ∞

variable {G : Type} {a b c : Mult G} {M M' : Multiset G}

namespace Mult

open Classical in
@[simps] noncomputable def of : Multiset G →+ Mult G where
  toFun M x := M.count x
  map_zero' := rfl
  map_add' := by simp

@[simp] theorem of_inj : of M = of M' ↔ M = M' := by simp [← Multiset.ext]

theorem of_map (e : G ≃ G) : of (M.map e) = of M ∘ e.symm := funext <| e.surjective.forall.2 <| by
  classical simp [Multiset.count_map_eq_count' e _ e.injective]

theorem exists_eq_of_le (le : a ≤ of M) : ∃ M', a = of M' := by
  lift a to G → ℕ using fun x ↦ ne_top_of_le_ne_top (ENat.natCast_ne_top _) (le x)
  lift a to G →₀ ℕ using M.finite_toSet.subset fun x ↦ by simpa using mt (eq_bot_mono (le x))
  exact ⟨a.toMultiset, by simp⟩

end Mult

variable [CommGroup G] {t : G}

instance : DistribMulAction G (Mult G) where
  __ := arrowAction
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

@[simp] theorem Mult.smul_apply (x : G) : (t • a) x = a (t⁻¹ * x) := rfl

@[simp] theorem Mult.of_map_mul : of (M.map (t * ·)) = t • of M := of_map (.mulLeft t)

def Triangle (t : G) (a b c : Mult G) : Prop :=
  ∃ f g h : Mult G, a = t • h + f ∧ b = f + g ∧ c = g + h

namespace Triangle
variable (T : Triangle t a b c)
include T

theorem rotate : Triangle t (t • c) a b :=
  have ⟨f, g, h, eq⟩ := T
  ⟨t • h, f, g, by simp [eq]⟩

theorem comp {s : G} (e : G → G) (he : ∀ x, e (s⁻¹ * x) = t⁻¹ * e x) :
    Triangle s (a ∘ e) (b ∘ e) (c ∘ e) :=
  have ⟨f, g, h, eq⟩ := T
  ⟨f ∘ e, g ∘ e, h ∘ e, by simp [eq, he]⟩

theorem smul (s : G) : Triangle t (s • a) (s • b) (s • c) := T.comp _ (mul_left_comm _ _)

theorem symm : Triangle t⁻¹ c b a :=
  have ⟨f, g, h, eq⟩ := T
  ⟨g, f, t • h, by simp [eq, add_comm]⟩

theorem exists_add_eq : ∃ h, a + c = b + (h + t • h) :=
  have ⟨f, g, h, eq⟩ := T
  ⟨h, by simp [eq, add_comm, add_left_comm, add_assoc]⟩

theorem le : b ≤ a + c := T.exists_add_eq.elim fun _ eq ↦ eq ▸ le_self_add

theorem eq_right (zero : a = 0) : b = c :=
  le_antisymm (by simpa [zero] using T.le) (by simpa [zero] using T.symm.rotate.le)

omit T in
open Classical in
theorem ite {p q r : Prop} (first : q → r → p) (second : p → r → q) (third : p → q → r)
    (T : p → q → r → Triangle t a b c) :
    Triangle t (if p then a else ⊤) (if q then b else ⊤) (if r then c else ⊤) := by
  have top (a : Mult G) : Triangle t a ⊤ ⊤ := ⟨a, ⊤, 0, by simp⟩
  split_ifs
  any_goals tauto
  ·
    exact (top b).rotate
  ·
    exact (top c).rotate.rotate

end Triangle

end Weil
