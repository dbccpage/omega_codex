import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField

noncomputable section
namespace RamanujanBound
open GaussianFoundations Filter Function
open GaussianFoundations.Laurent (OpField Op Sym)

def listSup {N : Lin} {α : Type*} (s : List α) (X : α → N.Sub Unit) : N.Sub Unit := s.foldr (X · ⊔ ·) ⊥

section
variable {N : Lin} {α β : Type*} {s : List α} {X : α → N.Sub Unit}

@[simp] theorem listSup_nil : listSup [] X = ⊥ := rfl
@[simp] theorem listSup_cons {a} : listSup (a :: s) X = X a ⊔ listSup s X := rfl
@[simp] theorem listSup_le_iff {Y} : listSup s X ≤ Y ↔ ∀ a ∈ s, X a ≤ Y := by induction s <;> simp [*]
theorem le_listSup {a} (h : a ∈ s) : X a ≤ listSup s X := listSup_le_iff.1 le_rfl a h
@[simp] theorem listSup_map {s : List β} {f : β → α} : listSup (s.map f) X = listSup s fun b => X (f b) := by induction s <;> simp [*]
end

structure Registers (R G : Type) [OpField R] [MulAction Sym G] {J : Type} (l : Filter J) (N : J → Lin) [∀ i, Ranked (N i)] where
  supp : G → Finset Site
  supp_smul (g : Sym) (x : G) : supp (g • x) = (supp x).image g
  smul_eq {g : Sym} {x : G} : (∀ s ∈ supp x, g s = s) → g • x = x
  ρ (i : J) : R →+* Op (N i)
  op (i : J) : G → Op (N i)
  commute_ρ (a : R) (x : G) : ∀ᶠ i in l, Commute (ρ i a) (op i x)
  commute {x y : G} : Disjoint (supp x) (supp y) → ∀ᶠ i in l, Commute (op i x) (op i y)
  Test : G → ℝ → Prop
  test_smul (g : Sym) {x : G} {r : ℝ} : Test x r → Test (g • x) r
  exists_prev {x : G} {r : ℝ} : Test x r → ∃ y, Test y (1 - r) ∧ supp y ⊆ supp x ∧ ∀ g : Sym, ∀ᶠ i in l, op i (g • x) * op i (g • y) = 0
  indep {s : List (G × ℝ)} : (∀ t ∈ s, Test t.1 t.2) → s.Pairwise (fun t u => Disjoint (supp t.1) (supp u.1)) →
    ∀ ε > 0, ∀ᶠ i in l, 1 - rk (listSup s fun t => (op i t.1).range) ≤ (s.map (1 - ·.2)).prod + ε

end RamanujanBound
