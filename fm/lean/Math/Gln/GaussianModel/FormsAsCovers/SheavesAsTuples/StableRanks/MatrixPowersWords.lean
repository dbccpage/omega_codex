import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ImageRanks

noncomputable section

namespace FormsAsCovers.Tuples.Stable
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

def word {R : Type*} [Monoid R] (γ : ℕ → R) (f : R) : ℕ → R
  | 0 => 1
  | n + 1 => γ n * f * word γ f n

section
variable {R : Type} [OpField R] {γ : ℕ → R} {f : R} {S : Set Site}

theorem word_mem {A : Subring R} (g : ∀ i, γ i ∈ A) (m : f ∈ A) : ∀ n, word γ f n ∈ A
  | 0 => one_mem _
  | n + 1 => mul_mem (mul_mem (g n) m) (word_mem g m n)

theorem antitone_word : Antitone fun n => ‖word γ f n‖ := antitone_nat_of_succ_le fun _ => rank_mul_le_right ..

variable (R) in
theorem exists_units (s : S.Countable) (m : ℕ) : ∃ E : ℕ → ℕ → R, (∀ i j, Lies Sᶜ (E i j)) ∧ (∀ i j, ‖E i j‖ = ((m : ℝ) + 1)⁻¹) ∧
    ∀ i j k l, j ≤ m → k ≤ m → E i j * E k l = if j = k then E i l else 0 := by
  obtain ⟨E, h, -, r⟩ := exists_matrix_units R (Fin (m + 1))
  obtain ⟨g, -, l⟩ := exists_copy Set.countable_empty s E
  rw [Set.empty_union] at l
  refine ⟨fun i j => g • E (.ofNat _ i) (.ofNat _ j), fun _ _ => (l.apply _).apply _, by simp [r], fun i j k l a b => ?_⟩
  simp [← smul_mul', h, Fin.ext_iff, Nat.mod_eq_of_lt, Nat.lt_succ_iff, a, b]

theorem exists_shift {A : Subring R} (s : S.Countable) (off : ∀ a, Lies Sᶜ a → a ∈ A) (g : ∀ i, γ i ∈ A) (l : ∀ i, Lies S (γ i)) (o : Lies S f)
    (n m : ℕ) : ∃ Γ ∈ A, m / (m + n + 1) * ‖word γ f (m + n)‖ ≤ ‖(Γ * f) ^ n‖ := by
  obtain ⟨E, e, r, h⟩ := exists_units R s (m + n)
  have ap {x : R} (o : Lies S x) i j : x ⫫ E i j := ⟨S, o, e i j⟩
  have w := word_mem (A := lying R S) l o
  have mul {x y : R} (o : Lies S y) {i j k l} (a : j ≤ m + n) (b : k ≤ m + n) :
      x * E i j * (y * E k l) = if j = k then x * y * E i l else 0 := by
    rw [(ap o i j).commute.symm.mul_mul_mul_comm, h _ _ _ _ a b, mul_ite, mul_zero]
  let Γ := ∑ i ∈ range (m + n), γ i * E (i + 1) i
  refine ⟨Γ, sum_mem fun i _ => mul_mem (g i) (off _ (e ..)), ?_⟩
  have pow {i} t (b : i + t ≤ m + n) : (Γ * f) ^ t * (word γ f i * E i i) = word γ f (i + t) * E (i + t) i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', mul_assoc, ih (by omega), mul_assoc, ← mul_assoc f, sum_mul,
        sum_congr rfl fun j k => mul ((lying R S).mul_mem o (w _)) (mem_range.1 k).le (by omega)]
      simp [show i + t < m + n by omega, ← add_assoc, word, mul_assoc]
  refine le_trans ?_ (rank_mul_le_left _ (∑ i ∈ range m, word γ f i * E i i))
  rw [mul_sum, sum_congr rfl fun i k => pow n (by grind)]
  suffices ∀ t ≤ m, t / (m + n + 1) * ‖word γ f (m + n)‖ ≤ ‖∑ i ∈ range t, word γ f (i + n) * E (i + n) i‖ from this m le_rfl
  intro t b
  induction t with
  | zero => simp
  | succ t ih =>
    have left {i} (k : i ≤ t) := mul (x := 1) (w (i + n)) (i := t + n) (j := t + n) (k := i + n) (l := i) (by omega) (by omega)
    simp only [one_mul] at left
    rw [sum_range_succ_comm, rank_add_of_blocks (e := E (t + n) (t + n)) (f := E t t) (by simp [left])
      (by rw [mul_sum]; exact sum_eq_zero fun i k => by rw [left (by grind), ite_eq_right (by grind)])
      (by rw [mul_assoc, h _ _ _ _ (by omega) (by omega), ite_eq_left rfl])
      (by rw [sum_mul]; exact sum_eq_zero fun i k => by rw [mul_assoc, h _ _ _ _ (by grind) (by omega), ite_eq_right (by grind), mul_zero]),
      (ap (w _) ..).rank_mul, r]
    have := antitone_word (γ := γ) (f := f) (show t + n ≤ m + n by omega)
    push_cast; linear_combination ih (by omega) + this * ((m : ℝ) + n + 1)⁻¹

end

theorem exists_word_le {k : Lin} [Tensor k] [Complete k] [Products k] {M : Mod k} {f : Op k} {n : ℕ} {r ε : ℝ}
    (h : ∀ γ ∈ M.ring, ‖(γ * f) ^ n‖ ≤ r) (pos : 0 < ε) : ∃ N, ∀ γ : ℕ → Op k, (∀ i, γ i ∈ M.ring) → ‖word γ f (N + 1)‖ ≤ r + ε := by
  obtain ⟨m, b⟩ := ((tendsto_natCast_div_add_atTop ((n : ℝ) + 1)).eventually_const_lt (sub_lt_self _ pos)).exists
  refine ⟨m + n, fun γ g => (antitone_word (Nat.le_succ _)).trans ?_⟩
  obtain ⟨S, s, l⟩ := exists_lies (γ, f)
  obtain ⟨l, o⟩ := lies_prod.1 (l.mono (Set.subset_union_right (s := M.sites)))
  obtain ⟨Γ, a, le⟩ := exists_shift (M.countable.union s) (fun _ h => M.mem_of_lies (h.mono (by simp))) g l.apply o n m
  rw [add_assoc] at le; nlinarith [h Γ a, rank_le_one (word γ f (m + n)), norm_nonneg (word γ f (m + n))]

end FormsAsCovers.Tuples.Stable
