import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Vertex.Volume

namespace SteinbergForms.Lam.Vertex
open SteinbergRankThree.Half.Vertex Submodule Module
open Set (range)
open scoped Pointwise

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {U V W X : Submodule K A} {r : ℕ}

theorem sup_pow_le_mul (a : U ≤ W) (b : V ≤ W) {n c d : ℕ} (p : U ^ (n + c) ≤ X * W ^ c) (q : V ^ (n + d) ≤ X * W ^ d) :
    (U ⊔ V) ^ (n + (n + c + d)) ≤ X * W ^ (n + c + d) := by
  have k {U V : Submodule K A} (a : U ≤ W) (b : V ≤ W) {i j c s : ℕ} (p : U ^ (n + c) ≤ X * W ^ c) (e : i + j = n + s) (l : n + c ≤ i) :
      U ^ i * V ^ j ≤ X * W ^ s := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
    obtain rfl : s = c + i + j := by omega
    rw [pow_add]; exact (mul_le_mul' (mul_le_mul' p (pow_le_pow_left' a _)) (pow_le_pow_left' b _)).trans_eq (by ring)
  rw [← Submodule.add_eq_sup, (Commute.all U V).add_pow']
  refine Finset.sum_induction _ (· ≤ _) (fun _ _ => sup_le) bot_le fun i m => ?_
  rw [Finset.mem_antidiagonal] at m
  rw [nsmul_eq_self (Nat.choose_pos (by omega)).ne']
  obtain l | l := le_total (n + c) i.1
  · exact k a b p m l
  · rw [mul_comm (U ^ i.1)]; exact k b a q (by omega) (by omega)

theorem span_range_succ (u : Fin (r + 1) → A) : span K (range u) = K ∙ u 0 ⊔ span K (range (Fin.tail u)) := by
  rw [Fin.range_fin_succ, span_insert]

theorem exists_span_pow_le {s : Fin r → A} (w : ∀ i, s i ∈ W) {n : ℕ} (h : ∀ i, s i ^ n ∈ X) : ∃ c : ℕ, span K (range s) ^ (n + c) ≤ X * W ^ c := by
  induction r with
  | zero => exact ⟨1, by simp [pow_succ]⟩
  | succ r i =>
    obtain ⟨c, k⟩ := i (s := Fin.tail s) (fun _ => w _) fun _ => h _
    rw [span_range_succ]
    exact ⟨_, sup_pow_le_mul (c := 0) (by simpa using w 0) (span_le.2 (Set.range_subset_iff.2 fun _ => w _)) (by simpa [span_pow] using h 0) k⟩

theorem reduces_power {s u : Fin r → A} (h : Reduces (lin K s) W) {q : ℕ} (k : ∀ i, u i - s i ^ (q + 1) ∈ W ^ q) :
    Reduces (lin K u) (W ^ (q + 1)) := by
  have o := (one_le_lin s).trans h.1
  have m {a b : ℕ} (l : a ≤ b) := pow_le_pow_right' o l
  have w (i) := h.1 (mem_lin s i)
  refine ⟨lin_le (m (Nat.zero_le _)) fun i => by simpa using add_mem (m q.le_succ (k i)) (pow_mem_pow _ (w i) (q + 1)), ?_⟩
  obtain ⟨d, e⟩ := h.pow
  obtain ⟨M, a⟩ := exists_span_pow_le w (n := q + 1) (X := lin K u ⊔ W ^ q) fun i => by simpa using sub_mem_sup (mem_lin (K := K) u i) (k i)
  have b : lin K s ^ (q + M + 1) ≤ W ^ (q + M) ⊔ lin K u * W ^ M := by
    refine (sup_pow_le ..).trans (sup_le ?_ ?_)
    · rw [one_mul]; exact le_sup_of_le_left (pow_le_pow_left' h.1 _)
    · rw [add_right_comm]; exact a.trans_eq (by simp only [← Submodule.add_eq_sup]; ring)
  replace b (j) : W ^ (d + q + M + j + 1) ≤ W ^ (d + q + M + j) ⊔ lin K u * W ^ (d + M + j) := calc
    _ = W ^ (d + (q + M + 1)) * W ^ j := by ring
    _ ≤ _ := (mul_le_mul' ((e _).trans (mul_le_mul' b le_rfl)) le_rfl).trans_eq (by simp only [← Submodule.add_eq_sup]; ring)
  have c (j) : W ^ (d + q + M + j + 1) ≤ W ^ (d + q + M) ⊔ lin K u * W ^ (d + M + j) := by
    induction j with
    | zero => exact b 0
    | succ j i => exact (b _).trans (sup_le (i.trans (sup_le_sup_left (mul_le_mul' le_rfl (m (by omega))) _)) le_sup_right)
  refine ⟨d + M + 1, ?_⟩
  rw [← pow_mul, ← pow_mul]
  refine (m (by nlinarith)).trans ((c (q * (d + M + 1) + 1)).trans (sup_le ?_ (mul_le_mul' le_rfl (m (by nlinarith)))))
  exact le_mul_of_one_le_of_le (one_le_lin u) (m (by nlinarith))

theorem exists_reduces [Infinite K] {m : ℕ} (h : ∀ r (u : Fin r → A), AlgebraicIndependent K u → r ≤ m) (f : W.FG) (o : 1 ≤ W) :
    ∃ s : Fin m → A, Reduces (lin K s) W := by
  obtain ⟨r, l, u, rfl⟩ : ∃ r, m ≤ r ∧ ∃ u : Fin r → A, lin K u = W := by
    clear h
    induction m with
    | zero =>
      obtain ⟨r, u, e⟩ := fg_iff_exists_fin_generating_family.1 f
      exact ⟨r, r.zero_le, u, by simpa only [lin, e, sup_eq_right]⟩
    | succ m i =>
      obtain ⟨r, l, u, e⟩ := i
      exact ⟨r + 1, by omega, Fin.cons 0 u, by simpa only [lin, Fin.range_cons, span_insert_zero] using e⟩
  clear f o
  induction r, l using Nat.le_induction with
  | base => exact ⟨u, le_rfl, 0, by simp⟩
  | succ r l i =>
    obtain ⟨v, k⟩ := exists_reduces_succ (K := K) (u := u) fun k => by have := h _ _ k; omega
    exact (i v).imp fun _ h => h.trans k

scoped instance instFiniteSubtypeMemSubmoduleLin_gaussianModel (u : Fin r → A) : Module.Finite K (lin K u) := .of_fg (.sup .of_finite (fg_span (Set.finite_range u)))

theorem finrank_lin_pow (u : Fin r → A) (n : ℕ) : r.factorial * finrank K ↥(lin K u ^ n) ≤ (n + r) ^ r := by
  refine le_trans ?_ (Nat.descFactorial_le_pow ..)
  rw [Nat.descFactorial_eq_factorial_mul_choose]; refine Nat.mul_le_mul_left _ ?_
  have o (a : A) : finrank K (K ∙ a) ≤ 1 := (finrank_span_le_card {a}).trans (by simp)
  have z : finrank K (1 : Submodule K A) ≤ 1 := by rw [one_eq_span]; exact o _
  induction r generalizing n with
  | zero => rw [show lin K u ^ n = 1 by simp [lin]]; simpa
  | succ r i =>
    induction n with
    | zero => rw [pow_zero]; simpa
    | succ n j =>
      have k := sup_pow_le (K ∙ u 0) (lin K (Fin.tail u)) n
      rw [show K ∙ u 0 ⊔ lin K (Fin.tail u) = lin K u by rw [lin, lin, span_range_succ u, sup_left_comm]] at k
      refine (finrank_mono k).trans <| (finrank_add_le_finrank_add_finrank ..).trans <|
        (add_le_add ((finrank_mul_le ..).trans (mul_le_of_le_one_of_le (o _) j)) (i ..)).trans_eq ?_
      rw [← add_assoc (n + 1), Nat.choose_succ_succ' (n + 1 + r), add_comm, add_right_comm n 1 r, add_assoc]

end SteinbergForms.Lam.Vertex
