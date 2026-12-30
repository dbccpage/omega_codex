import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Length
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P Q ι κ : Type} [Finite ι] [Finite κ] {M J X Y Z : K.Mod ι} {B C : P → K.Mod ι} {t : ℝ}

theorem ValuedField.WithinAll.self (h : Y ≲ᵤ B) : Y ≲ᵤ B := h

macro_rules | `(tactic| gcongr_discharger) => `(tactic| ((with_reducible apply WithinAll.self); within_all))

theorem ValuedField.bdd_len (Y : K.Mod ι) (B : P → K.Mod ι) (u : Y ≲ᵤ B := by within_all) : Bdd fun z => len Y (B z) :=
  u.exists_pos.elim fun _ h => .of_mem fun z => ⟨len_nonneg .., len_le_mul_card h.1.le (h.2 z)⟩

theorem ValuedField.bdd_len_of_le {Y : P → K.Mod ι} (l : ∀ z, Y z ≤ M) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) :
    Bdd fun z => len (Y z) (B z) := .of_le (fun _ => len_nonneg ..) (fun z => len_mono_left (l z) _ (u.within z)) (bdd_len M B)

namespace Weight

variable (w : Weight P)

theorem lenShare_def (B : P → K.Mod ι) (Y) : w.lenShare B Y = w fun z => len Y (B z) := rfl

theorem lenShare_nonneg (B : P → K.Mod ι) (Y) (u : Y ≲ᵤ B := by within_all) : 0 ≤ w.lenShare B Y := w.nonneg (fun _ => len_nonneg ..) (bdd_len Y B)

@[gcongr] theorem lenShare_mono (b : ∀ z, C z ≤ B z) (l : X ≤ Y) (u : Y ≲ᵤ C := by within_all) : w.lenShare B X ≤ w.lenShare C Y :=
  w.mono (fun z => len_mono l (b z) (u.within z)) (bdd_len _ _ ((u.mono b).of_within l.within)) (bdd_len Y C)

theorem lenShare_le_lenShare (B : P → K.Mod ι) (l : X ≤ Y) (u : Y ≲ᵤ B := by within_all) : w.lenShare B X ≤ w.lenShare B Y :=
  w.lenShare_mono (fun _ => le_rfl) l

theorem lenShare_eq_zero (h : ∀ z, Y ≤ B z) : w.lenShare B Y = 0 := by simp [lenShare, len_of_le (h _)]

@[simp] theorem lenShare_bot (B : P → K.Mod ι) : w.lenShare B ⊥ = 0 := w.lenShare_eq_zero (by simp)

@[simp] theorem lenShare_quot_self (B : P → K.Mod ι) (Y) : w.lenShare (fun z => B z ⊔ Y) Y = 0 := w.lenShare_eq_zero (by simp)

@[simp] theorem lenShare_const (Z Y : K.Mod ι) : w.lenShare (fun _ => Z) Y = w.mass * len Y Z := w.const _

@[simp] theorem lenShare_map (e : P → Q) (B : Q → K.Mod ι) (Y) : (w.map e).lenShare B Y = w.lenShare (fun z => B (e z)) Y := rfl

@[simp] theorem lenShare_move (g) (B : P → K.Mod ι) (Y) : w.lenShare (fun z => move g (B z)) (move g Y) = w.lenShare B Y := by
  simp only [lenShare, len_move]

theorem lenShare_twist (t) (B : P → K.Mod ι) (Y) (u : Y ≲ᵤ B := by within_all) : w.lenShare (fun z => twist t (B z)) (twist t Y) = w.lenShare B Y :=
  w.congr fun z => len_twist _ _ _ (u.within z)

theorem lenShare_congr (h : ∀ z, Y ⊓ B z = Y ⊓ C z) : w.lenShare B Y = w.lenShare C Y := w.congr fun z => len_congr_right (h z)

theorem lenShare_inf_kernel (l : Y ≤ M) (B : P → K.Mod ι) : w.lenShare (fun z => M ⊓ B z) Y = w.lenShare B Y :=
  w.lenShare_congr fun z => by rw [← inf_assoc, inf_of_le_left l]

theorem lenShare_sup_of_le (h : ∀ z, Z ≤ B z) (Y) : w.lenShare B (Y ⊔ Z) = w.lenShare B Y := w.congr fun z => len_sup_of_le (h z)

theorem lenShare_le_add_len (B : P → K.Mod ι) (X Y) (v : X ≲ Y := by within) (u : Y ≲ᵤ B := by within_all) :
    w.lenShare B X ≤ w.lenShare B Y + w.mass * len X Y := by
  have := bdd_len X B; have := bdd_len Y B
  simpa [lenShare, add_comm] using w.mono fun z => len_triangle X Y (B z) v (u.within z)

theorem lenShare_le_len (h : ∀ z, Z ≤ B z) (Y) (v : Y ≲ Z := by within) : w.lenShare B Y ≤ w.mass * len Y Z := by
  simpa using w.lenShare_mono h (le_refl Y)

theorem lenShare_le_add_kernel (B C : P → K.Mod ι) (Y) (u : Y ≲ᵤ B := by within_all) (v : Y ≲ᵤ C := by within_all) :
    w.lenShare B Y ≤ w.lenShare C Y + w fun z => len (Y ⊓ C z) (B z) := by
  have := bdd_len Y B; have := bdd_len Y C; have := bdd_len_of_le (fun z => inf_le_left (a := Y) (b := C z)) B
  rw [lenShare, lenShare, ← map_add]
  exact w.mono fun z => by simpa only [len_inf] using len_triangle Y (Y ⊓ C z) (B z) (by within [v.within z]) (by within [u.within z])

theorem lenShare_submodular (B : P → K.Mod ι) (X Y) (u : X ⊔ Y ≲ᵤ B := by within_all) :
    w.lenShare B (X ⊔ Y) + w.lenShare B (X ⊓ Y) ≤ w.lenShare B X + w.lenShare B Y := by
  simp only [lenShare, ← map_add]
  exact w.mono (fun z => len_submodular_left _ _ _ (u.within z)) ((bdd_len _ B).add (bdd_len _ B)) ((bdd_len _ B).add (bdd_len _ B))

theorem lenShare_sup_le (B : P → K.Mod ι) (X Y) (u : X ⊔ Y ≲ᵤ B := by within_all) : w.lenShare B (X ⊔ Y) ≤ w.lenShare B X + w.lenShare B Y := by
  linarith [w.lenShare_submodular B X Y, w.lenShare_nonneg B (X ⊓ Y)]

theorem lenShare_finsetSup_le {α : Type*} (B : P → K.Mod ι) (s : Finset α) (Y : α → K.Mod ι) (u : s.sup Y ≲ᵤ B := by within_all) :
    w.lenShare B (s.sup Y) ≤ ∑ a ∈ s, w.lenShare B (Y a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n h => rw [Finset.sup_cons] at u ⊢; grw [Finset.sum_cons, w.lenShare_sup_le B _ _, h (by within_all)]

theorem lenShare_sup (B : P → K.Mod ι) (Y X) (u : Y ⊔ X ≲ᵤ B := by within_all) :
    w.lenShare B (Y ⊔ X) = w.lenShare B X + w.lenShare (fun z => B z ⊔ X) Y := by
  simp only [lenShare, ← map_add]
  exact w.congr fun z => by rw [len_sup_eq _ _ _ (u.within z), add_comm, sup_comm]

theorem lenShare_quot (l : X ≤ Y) (B : P → K.Mod ι) (u : Y ≲ᵤ B := by within_all) :
    w.lenShare (fun z => B z ⊔ X) Y = w.lenShare B Y - w.lenShare B X := by
  have := w.lenShare_sup B Y X
  rw [sup_of_le_left l] at this; linarith

theorem lenShare_quot_le (B : P → K.Mod ι) (Y X) (u : Y ≲ᵤ B := by within_all) : w.lenShare (fun z => B z ⊔ X) Y ≤ w.lenShare B Y :=
  w.lenShare_mono (fun _ => le_sup_left) le_rfl

theorem lenShare_inf_le (B C : P → K.Mod ι) (Y) (u : Y ≲ᵤ B := by within_all) (v : Y ≲ᵤ C := by within_all) :
    w.lenShare (fun z => B z ⊓ C z) Y ≤ w.lenShare B Y + w.lenShare C Y := by
  simp only [lenShare, ← map_add]
  exact w.mono (fun z => len_inf_le _ _ _ ((u.inf v).within z)) (bdd_len _ _ (u.inf v)) ((bdd_len _ B).add (bdd_len _ C))

theorem lenShare_prod (B : P → K.Mod ι) (C : P → K.Mod κ) (Y Z) (u : Y ≲ᵤ B := by within_all) (v : Z ≲ᵤ C := by within_all) :
    w.lenShare (fun z => (B z).prod (C z)) (Y.prod Z) = w.lenShare B Y + w.lenShare C Z := by
  simp only [lenShare, ← map_add]
  exact w.congr fun z => len_prod _ _ _ _ (u.within z) (v.within z)

theorem lenShare_image (f : Mat κ ι) (B : P → K.Mod ι) (Y : K.Mod κ) (u : Y.map f ≲ᵤ B := by within_all) :
    w.lenShare B (Y.map f) = w.lenShare (fun z => (B z).comap f) Y := w.congr fun z => len_map _ _ _ (u.within z)

theorem lenShare_restrict_add (s : Set P) (B : P → K.Mod ι) (Y) : (w.restrict s).lenShare B Y + (w.restrict sᶜ).lenShare B Y = w.lenShare B Y := by
  simp only [lenShare, restrict_apply, ← map_add, Set.indicator_self_add_compl_apply]

theorem lenShare_restrict_le (s : Set P) (B : P → K.Mod ι) (Y) (u : Y ≲ᵤ B := by within_all) : (w.restrict s).lenShare B Y ≤ w.lenShare B Y := by
  linarith [w.lenShare_restrict_add s B Y, (w.restrict sᶜ).lenShare_nonneg B Y]

example (l : X ≤ Y) (_ : Y ≤ M) (_ : M ≲ᵤ B) : w.lenShare B X ≤ w.lenShare B Y := by gcongr

end Weight
end RankTwoForms
