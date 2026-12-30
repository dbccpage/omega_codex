import Gln.GaussianModel.SteinbergForms.Lifting.GradedModules
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Preadditive
open Finset hiding sum_comp

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {X Y Y' Z : C}

def kron (M : Matrix α β ℤ) (f : X ⟶ Y) : (⨁ fun _ : α => X) ⟶ ⨁ fun _ : β => Y := biproduct.matrix fun i j => M i j • f

@[reassoc] theorem kron_comp (M : Matrix α β ℤ) (N : Matrix β γ ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) : kron M f ≫ kron N g = kron (M * N) (f ≫ g) := by
  ext; simp [kron, Matrix.mul_apply, sum_smul, smul_smul, biproduct.lift_desc, mul_comm]

theorem kron_add (M : Matrix α β ℤ) (f g : X ⟶ Y) : kron M (f + g) = kron M f + kron M g := by ext; simp [kron]

theorem add_kron (M N : Matrix α β ℤ) (f : X ⟶ Y) : kron (M + N) f = kron M f + kron N f := by ext; simp [kron, add_smul]

@[simp] theorem kron_zero (M : Matrix α β ℤ) : kron M (0 : X ⟶ Y) = 0 := by ext; simp [kron]

@[simp] theorem zero_kron (f : X ⟶ Y) : kron (0 : Matrix α β ℤ) f = 0 := by ext; simp [kron]

theorem kron_sum {ι : Type*} (S : Finset ι) (M : Matrix α β ℤ) (f : ι → (X ⟶ Y)) : kron M (∑ i ∈ S, f i) = ∑ i ∈ S, kron M (f i) :=
  map_sum (AddMonoidHom.mk' (kron M) (kron_add (X := X) (Y := Y) M)) f S

theorem sum_kron {ι : Type*} (S : Finset ι) (M : ι → Matrix α β ℤ) (f : X ⟶ Y) : kron (∑ i ∈ S, M i) f = ∑ i ∈ S, kron (M i) f :=
  map_sum (AddMonoidHom.mk' (kron · f) (add_kron · · f)) M S

theorem one_kron [DecidableEq α] (f : X ⟶ Y) : kron (1 : Matrix α α ℤ) f = biproduct.map fun _ => f := by
  ext i j; by_cases h : j = i <;> simp [kron, h]

variable (C α) in
@[reducible] def copies : C ⥤ C where
  obj X := ⨁ fun _ : α => X
  map f := biproduct.map fun _ => f

instance : (copies C α).Additive where

theorem copies_kron (M : Matrix α β ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) : (biproduct.map fun _ => f) ≫ kron M g = kron M (f ≫ g) := by
  classical rw [← one_kron, kron_comp, Matrix.one_mul]

theorem kron_copies (M : Matrix α β ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) : kron M f ≫ (biproduct.map fun _ => g) = kron M (f ≫ g) := by
  classical rw [← one_kron, kron_comp, Matrix.mul_one]

theorem rank_matrix_map [SemiLength D] {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] (F : C ⥤ D) [F.Additive] {X : α → C} {Y : β → C}
    (m : ∀ i j, X i ⟶ Y j) : rank (biproduct.matrix fun i j => F.map (m i j)) = rank (F.map (biproduct.matrix m)) := by
  classical
  have k {α : Type} [Fintype α] (X : α → C) : (biproduct.lift fun i => F.map (biproduct.π X i)) ≫ (biproduct.desc fun i => F.map (biproduct.ι X i)) = 𝟙 _ := by
    simp only [biproduct.lift_desc, ← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]
  have e : (biproduct.matrix fun i j => F.map (m i j)) =
      (biproduct.desc fun i => F.map (biproduct.ι X i)) ≫ F.map (biproduct.matrix m) ≫ biproduct.lift fun i => F.map (biproduct.π Y i) := by
    ext; simp [← F.map_comp]
  rw [e]
  refine (rank_comp_comp_le ..).antisymm (le_of_eq_of_le ?_ (rank_comp_comp_le (biproduct.lift fun i => F.map (biproduct.π X i)) _
    (biproduct.desc fun i => F.map (biproduct.ι Y i))))
  simp only [Category.assoc, k, reassoc_of% k X, Category.comp_id]

theorem rank_blocks [SemiLength C] {X : α → C} {Y : β → C} (m : ∀ i j, X i ⟶ Y j) (p : γ → α → Prop) (q : γ → β → Prop) [∀ c, DecidablePred (p c)]
    [∀ c, DecidablePred (q c)] (h : ∀ i j, m i j = 0 ∨ ∃ c, ∀ d, (p d i ↔ d = c) ∧ (q d j ↔ d = c)) :
    rank (biproduct.matrix m) = ∑ c, rank (biproduct.matrix fun (i : {i // p c i}) (j : {j // q c j}) => m i j) := by
  classical
  rw [← rank_biproduct_map]
  have a := rank_comp_comp_le (biproduct.lift fun c => biproduct.lift fun i : {i // p c i} => biproduct.π X i.1)
    (biproduct.map fun c => biproduct.matrix fun (i : {i // p c i}) (j : {j // q c j}) => m i j)
    (biproduct.desc fun c => biproduct.desc fun j : {j // q c j} => biproduct.ι Y j.1)
  have b := rank_comp_comp_le (biproduct.desc fun c => biproduct.desc fun i : {i // p c i} => biproduct.ι X i.1) (biproduct.matrix m)
    (biproduct.lift fun c => biproduct.lift fun j : {j // q c j} => biproduct.π Y j.1)
  refine le_antisymm (le_of_eq_of_le (congrArg rank ?_) a) (le_of_eq_of_le (congrArg rank ?_) b) <;> clear a b
  · have : biproduct.matrix m = ∑ j, ∑ i, biproduct.π X i ≫ m i j ≫ biproduct.ι Y j := by
      ext; simp [sum_comp, comp_sum, biproduct.ι_π, biproduct.ι_π_assoc, comp_dite, dite_comp]
    simp only [biproduct.map_desc, biproduct.lift_desc, biproduct.lift_matrix_assoc, sum_comp, Category.assoc]
    have e (c) := fun j => (sum_subtype (p := p c) (F := inferInstance) {i | p c i} (by simp) fun i => biproduct.π X i ≫ m i j ≫ biproduct.ι Y j).symm
    simp only [e]
    have e (c) := (sum_subtype (p := q c) (F := inferInstance) {j | q c j} (by simp) fun j => ∑ i with p c i, biproduct.π X i ≫ m i j ≫ biproduct.ι Y j).symm
    simp only [e]
    simp only [sum_filter, ite_sum_zero]
    rw [this, sum_comm (γ := γ)]
    refine sum_congr rfl fun j _ => (sum_congr rfl fun i _ => ?_).trans sum_comm
    obtain z | ⟨c, z⟩ := h i j <;> simp +contextual [z]
  · ext c ⟨j, b⟩ d ⟨i, a⟩
    by_cases e : d = c; · subst e; simp
    obtain z | ⟨_, z⟩ := h i j
    exacts [by simp [e, z], (e (((z d).1.1 a).trans ((z c).2.1 b).symm)).elim]

namespace Koszul
open Matrix
variable {n : ℕ} (i k : Fin n)

def sign (K : Finset (Fin n)) : ℤ := (-1) ^ #(K.filter (· < i))

theorem sign_mul_self (K) : sign i K * sign i K = 1 := by simp [sign, ← mul_pow]

theorem sign_insert {k K} (h : k ∉ K) : sign i (insert k K) = if k < i then -sign i K else sign i K := by
  split_ifs with l <;> simp [sign, filter_insert, l, h, pow_succ]

abbrev Face (n j : ℕ) := {I : Finset (Fin n) // #I = j}

def wedge (j : ℕ) : Matrix (Face n j) (Face n (j + 1)) ℤ := .of fun I K => if K.1 = insert i I.1 then sign i I else 0

variable {j : ℕ}

theorem Face.eq_insert {i} {I : Face n j} {K : Face n (j + 1)} : K.1 = insert i I.1 ↔ i ∈ K.1 ∧ I.1 = K.1.erase i := by
  refine ⟨fun h => ?_, fun h => by rw [h.2, insert_erase h.1]⟩
  have : i ∉ I.1 := fun m => by simpa [m, I.2, K.2] using congr(#$h)
  simp [h, this]

theorem sum_face (I : Finset (Fin n)) (f : Finset (Fin n) → ℤ) : ∑ K : Face n j, (if K.1 = I then f K else 0) = if #I = j then f I else 0 := by
  rw [← sum_subtype {K | #K = j} (by simp) fun K => if K = I then f K else 0]; simp

theorem wedge_mul (I : Face n j) (f : Finset (Fin n) → ℤ) : ∑ K, wedge i j I K * f K = if i ∈ I.1 then 0 else sign i I * f (insert i I) := by
  simp only [wedge, of_apply, ite_mul, zero_mul]
  rw [sum_face _ (sign i I * f ·)]
  by_cases h : i ∈ I.1 <;> simp [h, I.2]

theorem mul_wedge (K : Face n (j + 1)) (f : Finset (Fin n) → ℤ) :
    ∑ I, wedge i j I K * f I = if i ∈ K.1 then sign i (K.1.erase i) * f (K.1.erase i) else 0 := by
  by_cases h : i ∈ K.1 <;> simp only [wedge, of_apply, ite_mul, zero_mul, Face.eq_insert, h, true_and]
  · rw [sum_face _ fun I => sign i I * f I]; simp [h, K.2]
  · simp

theorem wedge_wedge (I : Face n j) (K) : (wedge i j * wedge k (j + 1)) I K =
    if i ∈ I.1 then 0 else sign i I * if K.1 = insert k (insert i I.1) then sign k (insert i I) else 0 :=
  wedge_mul i I fun L => if K.1 = insert k L then sign k L else 0

theorem wedge_comm : wedge i j * wedge k (j + 1) + wedge k j * wedge i (j + 1) = 0 := by
  ext I K
  rw [Matrix.add_apply, wedge_wedge, wedge_wedge, insert_comm i k]
  by_cases h : K.1 = insert k (insert i I.1)
  swap; · simp [h]
  have e : #(insert k (insert i I.1)) = #I.1 + 2 := by rw [← h, I.2, K.2]
  obtain ⟨a, b, c⟩ : i ∉ I.1 ∧ k ∉ I.1 ∧ i ≠ k := by
    simp only [card_insert_eq_ite, mem_insert] at e
    split_ifs at e <;> first | omega | tauto
  obtain l | l := c.lt_or_gt <;> simp [h, a, b, sign_insert, l, l.not_gt, mul_comm]

theorem wedge_self : wedge i j * wedge i (j + 1) = 0 := by ext I K; simpa using congr($(wedge_comm i i) I K)

theorem wedge_transpose (I K : Face n j) : (wedge i j * (wedge k j)ᵀ) I K =
    if i ∈ I.1 then 0 else sign i I * if insert i I.1 = insert k K.1 then sign k K else 0 :=
  wedge_mul i I fun L => if L = insert k K.1 then sign k K else 0

theorem wedge_transpose_self : wedge i j * (wedge i j)ᵀ = diagonal fun I => if i ∈ I.1 then 0 else 1 := by
  ext I K
  rw [wedge_transpose]
  by_cases e : I = K; · simp [e, sign_mul_self]
  suffices i ∉ I.1 → insert i I.1 ≠ insert i K.1 by simp +contextual [e, this]
  exact fun a h => e (Subtype.ext (eq_of_subset_of_card_le ((subset_insert_iff_of_notMem a).1 (h ▸ subset_insert ..)) (by rw [I.2, K.2])))

theorem clifford : wedge i (j + 1) * (wedge k (j + 1))ᵀ + (wedge k j)ᵀ * wedge i j = if i = k then 1 else 0 := by
  ext I K
  have : ((wedge k j)ᵀ * wedge i j) I K = _ := mul_wedge k I fun L => if K.1 = insert i L then sign i L else 0
  rw [Matrix.add_apply, this]
  obtain rfl | c := eq_or_ne i k
  · rw [wedge_transpose_self]
    by_cases a : i ∈ I.1 <;> simp [a, diagonal_apply, one_apply, sign_mul_self, Subtype.ext_iff, eq_comm]
  rw [wedge_transpose]
  by_cases b : k ∈ I.1
  swap; · have : insert i I.1 ≠ insert k K.1 := fun h => by simpa [b, c.symm] using congr(k ∈ $h)
          simp [b, c, this]
  obtain ⟨I, p⟩ := I; obtain ⟨K, q⟩ := K
  replace b : ∃ L, k ∉ L ∧ insert k L = I := ⟨_, notMem_erase k I, insert_erase b⟩
  clear this
  obtain ⟨L, b, rfl⟩ := b
  simp only [mem_insert, c, false_or, true_or, erase_insert b, ite_true, ite_false, Matrix.zero_apply]
  rw [card_insert_of_notMem b] at p
  by_cases a : i ∈ L
  · simp [a, show K ≠ L by grind]
  by_cases e : K = insert i L
  · obtain l | l := c.lt_or_gt <;> simp [e, a, b, sign_insert, l, l.not_gt, mul_comm, insert_comm]
  suffices insert i (insert k L) ≠ insert k K by simp [e, this]
  exact fun h => e (eq_of_subset_of_card_le ((subset_insert_iff_of_notMem (a := k) (by grind)).1 (by grind)) (by grind)).symm

def up (x : Fin n → (X ⟶ Y)) (j : ℕ) : (⨁ fun _ : Face n j => X) ⟶ ⨁ fun _ : Face n (j + 1) => Y := ∑ i, kron (wedge i j) (x i)

def down (x : Fin n → (X ⟶ Y)) (j : ℕ) : (⨁ fun _ : Face n (j + 1) => X) ⟶ ⨁ fun _ : Face n j => Y := ∑ i, kron (wedge i j)ᵀ (x i)

theorem up_up {x : Fin n → (X ⟶ Y)} {y : Fin n → (Y ⟶ Z)} (h : ∀ i k, x i ≫ y k = x k ≫ y i) (j) : up x j ≫ up y (j + 1) = 0 := by
  simp only [up, sum_comp, comp_sum, kron_comp, ← Fintype.sum_prod_type']
  refine sum_ninvolution Prod.swap (fun p => ?_) (fun p z e => z ?_) (by simp) (by simp)
  · rw [Prod.fst_swap, Prod.snd_swap, h, ← add_kron, wedge_comm, zero_kron]
  · rw [show p.2 = p.1 from congr(($e).1), wedge_self, zero_kron]

theorem up_comm {x : Fin n → (X ⟶ Y)} {y : Fin n → (Y' ⟶ Z)} {f : X ⟶ Y'} {g : Y ⟶ Z} (h : ∀ i, x i ≫ g = f ≫ y i) (j) :
    up x j ≫ (biproduct.map fun _ => g) = (biproduct.map fun _ => f) ≫ up y j := by
  simp only [up, sum_comp, comp_sum, kron_copies, copies_kron, h]

theorem up_down_zero (x : Fin n → (X ⟶ Y)) (c : Fin n → (Y ⟶ Z)) : up x 0 ≫ down c 0 = biproduct.map fun _ => ∑ i, x i ≫ c i := by
  have (i k : Fin n) : wedge i 0 * (wedge k 0)ᵀ = if i = k then 1 else 0 := by
    ext ⟨I, p⟩ ⟨K, q⟩
    obtain ⟨rfl, rfl⟩ := And.intro (card_eq_zero.1 p) (card_eq_zero.1 q)
    by_cases h : i = k <;> simp [wedge_transpose, h, sign]
  simp [up, down, sum_comp, comp_sum, kron_comp, this, apply_ite kron, ite_apply, ← one_kron, kron_sum]

theorem up_down {x : Fin n → (X ⟶ Y)} {c : Fin n → (Y ⟶ Z)} {c' : Fin n → (X ⟶ Y')} {x' : Fin n → (Y' ⟶ Z)} (e : X ⟶ Z)
    (h : ∀ i k, x i ≫ c k = c' k ≫ x' i + if i = k then e else 0) (j) :
    up x (j + 1) ≫ down c (j + 1) + down c' j ≫ up x' j = biproduct.map fun _ => ∑ i, c' i ≫ x' i + (n - (j + 1)) • e := by
  have z : ∑ i : Fin n, kron (wedge i (j + 1) * (wedge i (j + 1))ᵀ) e = kron 1 ((n - (j + 1)) • e) := by
    rw [← sum_kron]
    refine congrArg biproduct.matrix (funext₂ fun I K => ?_)
    by_cases h : I = K
    swap; · simp [Matrix.sum_apply, wedge_transpose_self, h]
    simp [Matrix.sum_apply, wedge_transpose_self, h, sum_ite, filter_not, card_sdiff, K.2, one_apply]
  simp only [up, down, sum_comp, comp_sum, kron_comp, ← one_kron, kron_add, kron_sum, ← z]
  rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [h, kron_add, add_right_comm _ (kron _ (ite ..)), ← add_kron, clifford]
  rw [sum_eq_single i (fun k _ c => by simp [c.symm]) (by simp)]; simp

end SteinbergForms.Lifting.Koszul
