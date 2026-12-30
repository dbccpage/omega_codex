import Mathlib

namespace Maass.HardSubspace₂.Copies
open Finset Function

theorem exists_free {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [Nonempty G] (f : I → (I → G) → G → ℝ)
    (e : ∀ s v x, f s (update v s x) = f s v) {c : ℝ} (h : ∀ s v, ∑ x, f s v x ≤ c) :
    ∃ v, Fintype.card G * ∑ s, f s v (v s) ≤ Fintype.card I * c := by
  have k s : ∑ v, Fintype.card G * f s v (v s) = ∑ v, ∑ x, f s v x := by
    have : Involutive fun p : (I → G) × G => (update p.1 s p.2, p.1 s) := fun p => by simp
    simpa [e, Fintype.sum_prod_type] using this.bijective.sum_comp fun p => f s p.1 p.2
  refine (exists_le_of_sum_le univ_nonempty ?_).imp fun _ => And.right
  simp only [mul_sum]; rw [sum_comm]; simp only [k]
  exact (sum_le_sum fun s _ => sum_le_sum fun v _ => h s v).trans (by simp [mul_left_comm])

theorem exists_word_small_decrease {S : Type} (E : List S → ℝ) (p : ∀ w, 0 ≤ E w) (n J : ℕ) {e : ℝ} (h : E [] < J * e) :
    ∃ w : List S, w.length ≤ J * n ∧ ∀ u : List S, u.length ≤ n → E w - E (u ++ w) ≤ e := by
  by_contra! H
  suffices ∀ j ≤ J, ∃ w : List S, w.length ≤ j * n ∧ E w ≤ E [] - j * e by obtain ⟨w, -, l⟩ := this J le_rfl; linarith [p w]
  intro j l
  induction j with
  | zero => exact ⟨[], by simp⟩
  | succ j ih =>
    obtain ⟨w, a, b⟩ := ih (by omega)
    obtain ⟨u, c, d⟩ := H w (by nlinarith)
    exact ⟨u ++ w, by simp; linarith, by push_cast; linarith⟩

theorem exists_window (n : ℕ) {c C ε : ℝ} (pc : 0 < c) (pC : 0 < C) (pε : 0 < ε) : ∃ J : ℕ, ∀ (S : Type) [Fintype S] [Nonempty S]
    (δ : List S → S → ℝ), (∀ w s, δ w s ∈ Set.Icc 0 C) → (∀ u w s, δ (u ++ w) s ≤ δ w s) →
    (∀ w, w.length ≤ J → 2 * c * Fintype.card S ≤ ∑ s, δ w s) → ∃ (w : List S) (v : Fin n → S), ∀ s,
      c ≤ δ w (v s) ∧ ∀ u : List (Fin n), u.length ≤ n → s ∉ u → δ w (v s) - ε ≤ δ (u.map v ++ w) (v s) := by
  classical
  let U := (List.finite_length_le (Fin n) n).toFinset
  obtain ⟨e, pe, le⟩ := exists_pos_mul_lt (mul_pos pc pε) (C * n * #U)
  obtain ⟨J, lJ⟩ := exists_nat_gt (C / e)
  rw [div_lt_iff₀ pe] at lJ
  refine ⟨J * n, fun S _ _ δ b anti far => ?_⟩
  have pN : (0 : ℝ) < Fintype.card S := by positivity
  obtain ⟨w, l, h⟩ := exists_word_small_decrease (∑ s, δ · s) (fun w => sum_nonneg fun s _ => (b w s).1) n J (e := e * Fintype.card S)
    ((sum_le_sum fun s _ => (b _ s).2).trans_lt (by simp; nlinarith))
  let G : Finset S := {s | c ≤ δ w s}
  have big : c * Fintype.card S ≤ #G * C := by
    have := (far w l).trans (sum_le_sum (g := fun s => c + if s ∈ G then C else 0) fun s _ => by have := (b w s).2; grind)
    simp [sum_add_distrib] at this; linarith
  have pG : (0 : ℝ) < #G := by by_contra!; nlinarith [mul_pos pc pN]
  have : Nonempty G := (card_pos.1 (mod_cast pG)).coe_sort
  obtain ⟨v, k⟩ := exists_free (fun s (v : Fin n → G) x => ∑ u ∈ U with s ∉ u, (δ w x - δ (u.map (fun i => (v i).1) ++ w) x))
    (fun s v x => funext fun y => sum_congr rfl fun u m => by congr 3; exact List.map_congr_left (by grind))
    (c := #U * (e * Fintype.card S)) fun s v => by
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ (e * Fintype.card S) fun u m => le_trans ?_ (h (u.map fun i => (v i).1) (by simp_all [U]))).trans ?_
      · rw [← sum_sub_distrib]; exact (G.sum_coe_sort fun x => δ w x - δ _ x).trans_le (sum_le_univ_sum_of_nonneg fun _ => sub_nonneg.2 (anti ..))
      · rw [nsmul_eq_mul]; gcongr; exact filter_subset ..
  refine ⟨w, (v ·), fun s => ⟨(mem_filter.1 (v s).2).2, fun u l m => sub_le_comm.1 (le_of_mul_le_mul_left (le_trans ?_ (k.trans ?_)) (by simpa using pG :
    (0 : ℝ) < Fintype.card G))⟩⟩
  · gcongr
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sub_nonneg.2 (anti ..)) (mem_univ s))
    exact le_trans le_rfl (single_le_sum (f := fun u : List _ => δ w (v s) - δ (u.map (fun i => (v i).1) ++ w) (v s)) (a := u)
      (fun _ _ => sub_nonneg.2 (anti ..)) (by simp [U, l, m]))
  · simp only [Fintype.card_fin, Fintype.card_coe]
    exact le_of_mul_le_mul_left (by linear_combination (Fintype.card S : ℝ) * le.le + ε * big) pC

end Maass.HardSubspace₂.Copies
