import Gln.GaussianModel.SteinbergForms.Canonical.Forms.ToricMonomials
import Gln.GaussianModel.SteinbergForms.Canonical.Langton.FibreAxioms

noncomputable section
namespace SteinbergForms.Canonical.Forms.Len.Monomials
open Matrix Finset
open Lifting.Koszul (Face wedge sign)

variable {m : ℕ} {A : Type} [Ring A] [Sited A] [Filtered A] {L : Len m A} (M : L.Monomials)

def expected (m : ℕ) (u : Width) : ℕ → ℕ → Width → ℝ
  | n + 1, k + 1 => if k = n then vol m - drop m (.replicate (n + 1) u) else expected m u n (k + 1) + expected m u n k
  | _, _ => 0

theorem expected_add (u n k v) : expected m u n k v + expected m u n (k + 1) (v + u) + (if k = n then drop m (.replicate n u) v else 0) = n.choose k * vol m v := by
  have zero n : expected m u n 0 = 0 := by cases n <;> rfl
  have top n : expected m u n n = vol m - drop m (.replicate n u) := by cases n <;> simp [expected, drop]
  have past n : ∀ k > n, expected m u n k = 0 := by induction n <;> rintro (_ | k) l <;> simp [expected] <;> grind
  have step n v : drop m (.replicate (n + 1) u) (v + u) = drop m (.replicate n u) (v + u) - drop m (.replicate n u) v := by simp [drop, List.replicate_succ]
  induction n generalizing k with
  | zero => cases k <;> simp [expected, drop]
  | succ n h =>
    obtain _ | k := k
    · have := h 0
      by_cases e : 0 = n
      · subst e; simp [expected, drop]
      · simpa [expected, zero, e] using this
    have i := h k; have j := h (k + 1)
    obtain rfl | a := eq_or_ne k n; simp [expected, past]
    obtain rfl | b := eq_or_ne (k + 1) n
    · rw [top, expected.eq_1 m u (k + 1)]; simp [top, step, -Nat.choose_succ_self_right, Nat.choose_succ_succ (k + 1)] at i ⊢; linarith
    · simp [expected, a, b, Nat.choose_succ_succ] at i j ⊢; linarith

theorem koszul {s t} {y : Fin (m + 1) → A} (h : ∀ i, M.Is i (Pi.single s t) (y i)) {w : Width} (p : 0 ≤ w) :
    ∑ j ∈ range (m + 2), (m + 1).choose j * vol m (w + j • Pi.single s t) ≤
      2 * ∑ j ∈ range (m + 2), L.len (fun _ => w + j • Pi.single s t) (of fun K I => ∑ i, wedge i j I K • y i) := by
  set u : Width := Pi.single s t
  have row {k} (e : Fin k ↪ _) : L.rest (fun _ => u) (y ∘ e) = drop m (.replicate k u) := (M.rest (h <| e ·) fun _ _ n k => (n (e.injective k)).elim).trans (by simp)
  let D (S : Finset (Fin (m + 1))) (k : ℕ) : Matrix {K // K ⊆ S ∧ #K = k} {I // I ⊆ S ∧ #I + 1 = k} A := of fun K I => ∑ i, if K.1 = insert i I.1 then sign i I • y i else 0
  have top S v : vol m v - drop m (.replicate #S u) v ≤ L.len (fun _ => v - u) (D S #S) := by
    let e := S.orderEmbOfFin rfl
    have mem i : e i ∈ S := by simp [e]
    rw [← row e.toEmbedding, Len.rest, sub_sub_cancel]
    refine (L.le (v := fun _ => v - u) (f := of fun (_ : Unit) i => sign (e i) (S.erase (e i)) • y (e i)) 1 (.diagonal fun i => sign (e i) (S.erase (e i)) • 1)
      (fun _ _ => by rw [diagonal_apply]; split; exacts [zsmul_mem (by exact one_form) _, zero_mem _]) (by
        rw [Matrix.one_mul]; ext; rw [mul_diagonal, of_apply, smul_mul_smul_comm]; simp [Lifting.Koszul.sign, ← mul_pow])).trans
      (L.sub (fun _ => ⟨S, le_rfl, rfl⟩) (fun i => ⟨S.erase (e i), erase_subset .., card_erase_add_one (mem i)⟩) fun _ i => ?_)
    exact (Fintype.sum_eq_single (e i) fun j n => ite_eq_right fun k => by have := mem i; grind).trans (by simp [mem])
  have low S : ∀ k v, expected m u #S k v ≤ L.len (fun _ => v - u) (D S k) := by
    induction S using Finset.induction_on_max with
    | empty => exact fun _ _ => L.nonneg ..
    | insert a S l ih =>
      have n {I} (h : I ⊆ S) : a ∉ I := fun k => (l a (h k)).false
      have t := top (insert a S)
      rw [card_insert_of_notMem (n le_rfl)] at t ⊢
      rintro (_ | k) v; exact L.nonneg ..
      rw [expected]; split_ifs with e; exact e ▸ t v
      grw [Pi.add_apply, add_comm, ih, ih]
      refine L.two (fun K => ⟨insert a K, by grind, by simp [n K.2.1, K.2.2]⟩) _ (fun K => ⟨K, by grind⟩) (fun I => ⟨I, by grind⟩)
        (.sub (e := fun I => ⟨insert a I, by grind, by simp [n I.2.1, I.2.2]⟩) fun _ => le_rfl) (fun K I => ?_) (fun K I => ?_) fun _ _ => rfl <;>
        simp only [mul_apply, submatrix_apply, one_apply, id, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      · dsimp only [D, of_apply]; refine sum_congr rfl fun i _ => ?_
        have x := n K.2.1; have z := n I.2.1
        refine ite_congr (propext ⟨fun e => ?_, by grind⟩) (fun e => by simp [Lifting.Koszul.sign, filter_insert, (l i (K.2.1 (by simp [e]))).not_gt]) fun _ => rfl
        obtain rfl | b := eq_or_ne i a
        · have := congr(#$e); simp [x, z, K.2.2, I.2.2] at this
        · simpa [x, z, erase_insert_of_ne b] using congr(Finset.erase $e a)
      · dsimp only [D, of_apply]; exact sum_eq_zero fun i _ => ite_eq_right fun e => n K.2.1 (by simp [e])
  have z : drop m (.replicate (m + 1) u) (w + (m + 1) • u) ≤ 0 := row (.refl _) ▸ M.full h (by simpa [u] using p s)
  grw [← sum_le_sum fun j _ => (low univ (j + 1) (w + (j + 1) • u)).trans <| L.sub (v := fun _ => w + j • u) (f := of fun K I => ∑ i, wedge i j I K • y i)
    (fun K => ⟨K, K.2.2⟩) (fun I => ⟨I, by simpa using I.2.2⟩) (by simp [D, wedge]) fun _ => by rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]]
  simp only [← expected_add u, sum_add_distrib, add_assoc w, ← succ_nsmul, sum_ite_eq', mem_range, Nat.lt_add_one, ite_true, card_fin]
  have := expected_add (m := m) u (m + 1) (m + 1) (w + (m + 1) • u)
  rw [expected.eq_1 m u m m, add_assoc w, ← succ_nsmul] at this; simp only [ite_true, Pi.sub_apply, Nat.choose_self, Nat.cast_one] at this
  rw [sum_range_succ' _ (m + 1), sum_range_succ _ (m + 1), show expected m u (m + 1) 0 = 0 from rfl, Pi.zero_apply]; linarith

end SteinbergForms.Canonical.Forms.Len.Monomials
