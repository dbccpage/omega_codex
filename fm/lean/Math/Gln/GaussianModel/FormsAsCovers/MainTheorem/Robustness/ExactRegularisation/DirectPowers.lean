import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.WongNarrowSections

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Preadditive ZeroObject FormsAsCovers.Hall.Angles.Regular

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] {α β : Type} [Fintype α] [Fintype β] {O O' A A' : C} {m n : ℕ}

variable (α O A) in
structure IsSum where
  ι : α → (O ⟶ A)
  π : α → (A ⟶ O)
  total : ∑ i, π i ≫ ι i = 𝟙 _
  same (i) : ι i ≫ π i = 𝟙 _
  ne {i j} : i ≠ j → ι i ≫ π j = 0

namespace IsSum
attribute [reassoc] same ne
variable (s : IsSum α O A)

@[simps] def map (F : C ⥤ D) [F.Additive] : IsSum α (F.obj O) (F.obj A) := ⟨fun i => F.map (s.ι i), fun i => F.map (s.π i),
  by simpa using congrArg F.map s.total, by simp [← F.map_comp, s.same], fun n => by simp [← F.map_comp, s.ne n]⟩

@[simps] def left (e : O ≅ O') : IsSum α O' A := ⟨(e.inv ≫ s.ι ·), (s.π · ≫ e.hom), by simpa using s.total, by simp [s.same_assoc], fun n => by simp [s.ne_assoc n]⟩

def right (e : A ≅ A') : IsSum α O A' :=
  ⟨(s.ι · ≫ e.hom), (e.inv ≫ s.π ·), by simpa [sum_comp, comp_sum] using e.inv ≫= s.total =≫ e.hom, by simp [s.same], fun n => by simp [s.ne n]⟩

def iso (t : IsSum β O A') (e : α ≃ β) : A ≅ A' := by
  have key {A A' : C} {α β : Type} [Fintype α] [Fintype β] (s : IsSum α O A) (t : IsSum β O A') (e : α ≃ β) : (∑ i, s.π i ≫ t.ι (e i)) ≫ ∑ j, t.π j ≫ s.ι (e.symm j) = 𝟙 _ := by
    rw [sum_comp, ← s.total]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comp_sum, Fintype.sum_eq_single (e i) fun j n => by simp [t.ne_assoc n.symm]]; simp [t.same_assoc]
  exact ⟨_, _, key s t e, key t s e.symm⟩
end IsSum

variable (O m A) in
def HasCopies : Prop := ∃ (α : Type) (_ : Fintype α) (_ : IsSum α O A), Fintype.card α = m

namespace HasCopies

theorem zero (z : IsZero A) : HasCopies O A 0 := ⟨Empty, inferInstance, ⟨nofun, nofun, z.eq_of_src .., nofun, nofun⟩, rfl⟩
theorem self : HasCopies O O 1 := ⟨Unit, inferInstance, ⟨fun _ => 𝟙 _, fun _ => 𝟙 _, by simp, by simp, by simp⟩, rfl⟩
theorem iso (e : A ≅ A') : HasCopies O A m → HasCopies O A' m | ⟨_, _, s, c⟩ => ⟨_, _, s.right e, c⟩

theorem add [HasBinaryBiproducts C] : HasCopies O A m → HasCopies O A' n → HasCopies O (A ⊞ A') (m + n)
  | ⟨α, _, s, c⟩, ⟨β, _, t, d⟩ => ⟨α ⊕ β, inferInstance, ⟨Sum.elim (s.ι · ≫ biprod.inl) (t.ι · ≫ biprod.inr), Sum.elim (biprod.fst ≫ s.π ·) (biprod.snd ≫ t.π ·),
    by ext <;> simp [sum_comp, comp_sum, s.total, t.total], by simp [s.same, t.same], by rintro (i | i) (j | j) <;> simp +contextual [s.ne, t.ne]⟩, by simp [c, d]⟩

theorem pow {C : Type 1} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] {O A : C} (h : HasCopies O A m) : ∀ n, HasCopies O (pow A n) (m * n)
  | 0 => .zero (isZero_zero C)
  | n + 1 => (h.pow n).add h
end HasCopies

theorem IsSum.nonempty_pow {C : Type 1} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] {O A : C} (s : IsSum (Fin n) O A) : Nonempty (A ≅ pow O n) :=
  let ⟨_, _, t, c⟩ := (HasCopies.self (O := O)).pow n; ⟨s.iso t (Fintype.equivOfCardEq (by simp [c]))⟩

end FormsAsCovers.Summit.Robustness.Exact
