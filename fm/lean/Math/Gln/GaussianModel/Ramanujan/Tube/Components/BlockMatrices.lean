import Gln.GaussianModel.Ramanujan.Tube.Components.Frame

noncomputable section
namespace RamanujanBound.Tube
open Matrix
variable {N S T : Type} [Fintype N] [DecidableEq N] [CommRing S] [CommRing T] {K : Finset N} {M M' D D' : Matrix N N S} {A B : GL N S} {i j : N}

variable (K) in
def blocks (M : Matrix N N S) : Matrix N N S := .of fun i j => if i ∈ K ↔ j ∈ K then M i j else 0

@[simp] theorem blocks_compl : blocks Kᶜ M = blocks K M := by ext; simp [blocks, not_iff_not]
@[simp] theorem blocks_one : blocks K (1 : Matrix N N S) = 1 := by ext i j; obtain rfl | h := eq_or_ne i j <;> simp [blocks, *]

theorem blocks_mul (h : Keeps K M) (h' : Keeps K M') : blocks K (M * M') = blocks K M * blocks K M' := by
  ext i j
  simp only [blocks, of_apply, mul_apply, Finset.ite_sum_zero]
  exact Finset.sum_congr rfl fun l _ => by have := (h i · l); have := (h' l · j); grind

variable (K M D) in
structure Opp : Prop where
  left : Keeps Kᶜ M
  right : Keeps K D
  eq : blocks K M = blocks K D

namespace Opp

theorem apply (h : Opp K M D) (e : i ∈ K ↔ j ∈ K) : M i j = D i j := by simpa [blocks, e] using congr($h.eq i j)
theorem zero (h : Opp K M D) (a : i ∈ K) (b : j ∉ K) : M i j = 0 := h.left i (by simpa) j (by simpa)

theorem mul (h : Opp K M D) (h' : Opp K M' D') : Opp K (M * M') (D * D') :=
  ⟨h.left.mul h'.left, h.right.mul h'.right, by simpa [h.eq, h'.eq, blocks_mul h.right h'.right] using blocks_mul h.left h'.left⟩

theorem inv (h : Opp K A.1 B.1) : Opp K A⁻¹.1 B⁻¹.1 := by
  refine ⟨h.left.inv, h.right.inv, left_inv_eq_right_inv (a := blocks K A.1) ?_ ?_⟩
  · rw [← blocks_compl, ← blocks_compl (K := K), ← blocks_mul h.left.inv h.left, A.inv_mul, blocks_one]
  · rw [h.eq, ← blocks_mul h.right h.right.inv, B.mul_inv, blocks_one]

theorem det (h : Opp K M D) : M.det = D.det := by
  rw [twoBlockTriangular_det' M (· ∈ K) fun _ a _ => h.zero a, twoBlockTriangular_det D (· ∈ K) h.right]
  congr 2 <;> ext i j <;> exact h.apply (by simp [i.2, j.2])

end Opp

variable (S) in
def splitting (t : N) : Subgroup (GL N S) where
  carrier := {A | Keeps {t} A.1 ∧ Keeps {t}ᶜ A.1}
  one_mem' := ⟨.one, .one⟩
  mul_mem' h h' := ⟨h.1.mul h'.1, h.2.mul h'.2⟩
  inv_mem' h := ⟨h.1.inv, h.2.inv⟩

theorem mem_splitting {t : N} : A ∈ splitting S t ↔ ∀ i ≠ t, A.1 i t = 0 ∧ A.1 t i = 0 := by simp [splitting, Keeps, forall_and]

theorem map_mem_splitting {t : N} (f : S →+* T) (h : A ∈ splitting S t) : GeneralLinearGroup.map f A ∈ splitting T t :=
  ⟨h.1.map f.map_zero, h.2.map f.map_zero⟩

theorem entry_cases {K' : Finset N} (h : ∀ t, (t ∈ K ↔ t ∈ K') ∨ A ∈ splitting S t) (i j : N) :
    i = j ∨ A.1 i j = 0 ∨ (i ∈ K ↔ i ∈ K') ∧ (j ∈ K ↔ j ∈ K') := by
  simp only [mem_splitting] at h
  have := h i; have := h j; grind

variable {k : Type} [Field k] {A B : GL N k} {v : N → k}

def cols (A : GL N k) (K : Finset N) : Submodule k (N → k) := .span k (A.1.col '' K)

theorem mem_cols : v ∈ cols A K ↔ ∀ i ∉ K, (A⁻¹.1 *ᵥ v) i = 0 := by
  let b := (Pi.basisFun k N).map (GeneralLinearGroup.toLin A).toLinearEquiv
  have : A.1.col = b := funext fun i => by simp [b]
  rw [cols, this, b.mem_span_image, Finsupp.support_subset_iff]; rfl

theorem cols_le : cols B K ≤ cols A K ↔ Keeps K (A⁻¹ * B).1 := by
  rw [cols, Submodule.span_le, Set.image_subset_iff]
  exact (forall₂_congr fun _ _ => mem_cols).trans ⟨fun h i a j b => h j b i a, fun h j b i a => h i a j b⟩

theorem finrank_cols : Module.finrank k (cols A K) = K.card := by
  rw [cols, Set.image_eq_range]
  exact (finrank_span_eq_card ((linearIndependent_cols_iff_isUnit.2 A.isUnit).comp _ Subtype.val_injective)).trans (by simp)

theorem cols_eq : cols B K = cols A K ↔ Keeps K (A⁻¹ * B).1 :=
  ⟨fun h => cols_le.1 h.le, fun h => Submodule.eq_of_le_of_finrank_eq (cols_le.2 h) (by simp only [finrank_cols])⟩

theorem comp_mem_cols (f : k →+* k) : f ∘ v ∈ cols (.map f A) K ↔ v ∈ cols A K := by
  simp only [mem_cols]
  exact forall₂_congr fun i _ => by rw [← map_eq_zero f (a := (A⁻¹.1 *ᵥ v) i), f.map_mulVec]; rfl

theorem exists_cols {U V : Submodule k (N → k)} (l : U ≤ V) (n : i ∉ K) (u : Module.finrank k U = K.card)
    (v : Module.finrank k V = K.card + 1) : ∃ A : GL N k, cols A K = U ∧ cols A (insert i K) = V := by
  have key (J : Finset N) (V : Submodule k (N → k)) (a : N → N → k) (K : Finset N) (li : LinearIndepOn k a K) (m : ∀ j ∈ K, a j ∈ V)
      (c : (J ∪ K).card ≤ Module.finrank k V) : ∃ b : N → N → k, LinearIndepOn k b ↑(J ∪ K) ∧ (∀ j ∈ J ∪ K, b j ∈ V) ∧ ∀ j ∈ K, b j = a j := by
    induction J using Finset.induction with
    | empty => exact ⟨a, by simpa [li]⟩
    | insert j J _ ih =>
      rw [Finset.insert_union] at c ⊢
      by_cases h : j ∈ J ∪ K
      · rw [Finset.insert_eq_of_mem h] at c ⊢; exact ih c
      rw [Finset.card_insert_of_notMem h] at c
      obtain ⟨b, li, m, e⟩ := ih (by omega)
      obtain ⟨v, p, q⟩ : ∃ v ∈ V, v ∉ Submodule.span k (b '' ↑(J ∪ K)) := SetLike.not_le_iff_exists.1 fun le => by
        have := Submodule.finrank_mono le
        rw [Set.image_eq_range, finrank_span_eq_card li] at this
        simp only [Finset.coe_sort_coe, Fintype.card_coe] at this; omega
      have eq : Set.EqOn b (Function.update b j v) ↑(J ∪ K) := fun l m => (Function.update_of_ne (ne_of_mem_of_not_mem (s := J ∪ K) m h) ..).symm
      refine ⟨Function.update b j v, ?_, Finset.forall_mem_insert .. |>.2 ⟨by simpa, fun l x => eq x ▸ m l x⟩, fun l x => eq (Finset.mem_union_right _ x) ▸ e l x⟩
      rw [Finset.coe_insert]; exact (li.congr eq).insert (by rwa [← eq.image_eq, Function.update_self])
  obtain ⟨a, li, m, -⟩ := key K U 0 ∅ (by simp) (by simp) (by simp [u])
  rw [Finset.union_empty] at li m
  obtain ⟨b, li, m', e⟩ := key {i} V a K li (fun j h => l (m j h)) (by simp [v, n])
  obtain ⟨c, li, -, e'⟩ := key .univ ⊤ b _ li (by simp) (by simp [Finset.card_le_univ])
  let A := ((linearIndependent_cols_iff_isUnit (A := (of c)ᵀ)).1 (by simpa using li)).unit
  have le {K : Finset N} {U : Submodule k (N → k)} (h : ∀ j ∈ K, c j ∈ U) : cols A K ≤ U := Submodule.span_le.2 (Set.image_subset_iff.2 h)
  refine ⟨A, ?_, ?_⟩ <;> refine Submodule.eq_of_le_of_finrank_eq (le fun j h => ?_) (by simp [finrank_cols, u, v, n])
  · rw [e' j (Finset.mem_union_right _ h), e j h]; exact m j h
  · rw [e' j h]; exact m' j h

end RamanujanBound.Tube
