import Gln.GaussianModel.Ramanujan.Labels.Mixtures.ConcaveDeficiency

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Real Finset

variable {U E : Type} [Fintype U] [Fintype E] {p q : U → ℝ} {A B : Finset U}

def affinity (A B : Finset U) (p : U → ℝ) : ℝ := √(∑ u ∈ A, p u) * √(∑ u ∈ B, p u)

omit [Fintype U] in
theorem affinity_le (l : 0 ≤ p) (lo : 0 ≤ q) (hi : q ≤ 1) {c θ : ℝ} (pos : 0 < c) (t : 0 ≤ θ) (a : ∀ u ∈ A, c⁻¹ * q u + c * (1 - q u) ≤ θ)
    (b : ∀ u ∈ B, c * q u + c⁻¹ * (1 - q u) ≤ θ) : affinity A B (q * p) + affinity A B ((1 - q) * p) ≤ θ * affinity A B p := by
  have key {A : Finset U} {c d : ℝ} (h : ∀ u ∈ A, c * q u + d * (1 - q u) ≤ θ) :
      c * √(∑ u ∈ A, (q * p) u) ^ 2 + d * √(∑ u ∈ A, ((1 - q) * p) u) ^ 2 ≤ θ * √(∑ u ∈ A, p u) ^ 2 := by
    rw [sq_sqrt (sum_nonneg fun u _ => mul_nonneg lo l u), sq_sqrt (sum_nonneg fun u _ => mul_nonneg (sub_nonneg.2 hi) l u), sq_sqrt (sum_nonneg fun u _ => l u)]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun u m => by simpa [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right (h u m) (l u)
  have := mul_le_mul (key a) (key b) (by positivity) (by positivity)
  have cs (x y x' y' : ℝ) : (x * y + x' * y') ^ 2 ≤ (c⁻¹ * x ^ 2 + c * x' ^ 2) * (c * y ^ 2 + c⁻¹ * y' ^ 2) :=
    (le_add_of_nonneg_right (sq_nonneg (c⁻¹ * x * y' - c * x' * y))).trans_eq (by field_simp; ring)
  unfold affinity
  exact le_of_sq_le_sq ((cs ..).trans (this.trans_eq (by ring))) (by positivity)

def Rounds (δ : ℕ → (U → ℝ) → ℝ) (A B : E → Finset U) (K : ℕ) : Prop := ∀ k < K, ∀ e, ∃ q : U → ℝ, 0 ≤ q ∧ q ≤ 1 ∧
  (∀ u ∈ A e, 2 / 3 ≤ q u) ∧ (∀ u ∈ B e, q u ≤ 1 / 3) ∧ ∀ p ≥ 0, δ (k + 1) p ≤ δ k (q * p) + δ k ((1 - q) * p)

theorem Rounds.le [Nonempty E] {δ : ℕ → (U → ℝ) → ℝ} {D : (U → ℝ) → ℝ} {A B : E → Finset U} {K : ℕ} {C : ℝ} (h : Rounds δ A B K) (pos : 0 ≤ C)
    (add : ∀ p ≥ 0, ∀ p' ≥ 0, D p + D p' ≤ D (p + p')) (start : ∀ p ≥ 0, δ 0 p ≤ D p + C * ∑ e, affinity (A e) (B e) p) (l : 0 ≤ p) (one : ∑ u, p u ≤ 1) :
    δ K p ≤ D p + Fintype.card E * C * (1 - 1 / (18 * Fintype.card E)) ^ K := by
  classical
  have N : (1 : ℝ) ≤ Fintype.card E := by simp [Nat.one_le_iff_ne_zero]
  obtain ⟨c, p0, s, k⟩ : ∃ c : E → ℝ, 0 ≤ c ∧ ∑ e, c e ≤ Fintype.card E * C * (1 - 1 / (18 * Fintype.card E)) ^ K ∧
      ∀ p ≥ 0, δ K p ≤ D p + ∑ e, c e * affinity (A e) (B e) p := by
    induction K with
    | zero => exact ⟨fun _ => C, fun _ => pos, by simp, by simpa only [mul_sum] using start⟩
    | succ K ih =>
      obtain ⟨c, p0, s, k⟩ := ih fun k l => h k (by omega)
      obtain ⟨e, big⟩ := Finite.exists_max c
      obtain ⟨q, lo, hi, a, b, step⟩ := h K K.lt_succ_self e
      refine ⟨fun i => c i - if i = e then c i / 18 else 0, fun i => by have := p0 i; simp at *; split_ifs <;> linarith, ?_, fun p l => ?_⟩
      · have : ∑ i, c i ≤ Fintype.card E * c e := by simpa using sum_le_sum (s := univ) fun i _ => big i
        rw [pow_succ, ← mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right s (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by linarith))))
        simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]; field_simp; linarith
      have x := mul_nonneg lo l; have y := mul_nonneg (sub_nonneg.2 hi) l
      have this (i) : c i * affinity (A i) (B i) (q * p) + c i * affinity (A i) (B i) ((1 - q) * p) ≤ (c i - if i = e then c i / 18 else 0) * affinity (A i) (B i) p := by
        split_ifs with z
        · linarith [mul_le_mul_of_nonneg_left (affinity_le (A := A i) (B := B i) (c := 3 / 2) (θ := 17 / 18) l lo hi (by norm_num) (by norm_num)
            (fun u m => by linarith [a u (z ▸ m)]) fun u m => by linarith [b u (z ▸ m)]) (p0 i)]
        · linarith [mul_le_mul_of_nonneg_left (affinity_le (A := A i) (B := B i) l lo hi one_pos zero_le_one (by simp) (by simp)) (p0 i)]
      have sum := sum_le_sum (s := univ) fun i _ => this i
      have := add _ x _ y
      rw [← add_mul, add_sub_cancel, one_mul] at this; rw [sum_add_distrib] at sum
      linarith [step p l, k _ x, k _ y]
  have small (A : Finset U) : √(∑ u ∈ A, p u) ≤ 1 := sqrt_le_one.2 ((sum_le_univ_sum_of_nonneg l).trans one)
  exact (k p l).trans (add_le_add_right ((sum_le_sum fun e _ => mul_le_of_le_one_right (p0 e) ((mul_le_of_le_one_left (sqrt_nonneg _) (small _)).trans (small _))).trans s) _)

variable {L : Lin} [Ranked L] [Complete L] {κ : Type} [Fintype κ] [DecidableEq κ] {α : U → Whole L} {c : ℝ}

theorem deficiency_le_log (pos : 0 ≤ c) (h : ∀ u, c * (α u).mass ⊤ ≤ 1) (l : 0 ≤ p) (one : ∑ u, p u ≤ 1) :
    deficiency α (fun u => p u * c) ≤ 1 + log (Fintype.card U) := by
  refine sub_le_iff_le_add'.2 ((gibbs_sum_le (fun u => (α u).isMass.mul (mul_nonneg (l u) pos)) univ (p := p) fun u =>
    (mul_assoc ..).trans_le (mul_le_of_le_one_right (l u) (h u))).trans (add_le_add_right ?_ _))
  have this (u) : p u * log ((∑ v, p v) / p u) ≤ (Fintype.card U : ℝ)⁻¹ + p u * log (Fintype.card U) := by
    obtain e | e := (show 0 ≤ p u from l u).eq_or_lt; · simp [← e]
    have : Nonempty U := ⟨u⟩
    have P := e.trans_le (single_le_sum (fun u _ => l u) (mem_univ u))
    rw [← sub_le_iff_le_add, ← mul_sub, ← log_div (by positivity) (by positivity)]
    grw [log_le_self (by positivity), one]; exact le_of_eq (by field_simp)
  refine (sum_le_sum fun u _ => this u).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  exact add_le_add (by simpa using mul_inv_le_one) (mul_le_of_le_one_left (log_natCast_nonneg _) one)

theorem Rounds.gain_le [Nonempty E] {δ : ℕ → (U → ℝ) → ℝ} {A B : E → Finset U} {K : ℕ} (r : Rounds δ A B K) (pos : 0 ≤ c) (h : ∀ u, c * (α u).mass ⊤ ≤ 1)
    (zero : ∀ p, δ 0 p = deficiency α fun u => p u * c) (P : U → κ) (apart : ∀ u v, P u ≠ P v → ∃ e, u ∈ A e ∧ v ∈ B e) (l : 0 ≤ p) (one : ∑ u, p u ≤ 1) :
    c * (gibbs (fun Z => ∑ u, p u * (α u).mass Z) - ∑ a, gibbs fun Z => ∑ u with P u = a, p u * (α u).mass Z) ≤
      δ 0 p - δ K p + Fintype.card E * (2 * Fintype.card κ) * (1 - 1 / (18 * Fintype.card E)) ^ K := by
  classical
  have cut {p : U → ℝ} (l : 0 ≤ p) (a) : 0 ≤ fun u => if P u = a then p u else 0 := fun u => ite_nonneg (l u) le_rfl
  have nil : gibbs (fun _ : L.Sub Unit => 0) = 0 := by simpa using (IsMass.meet (⊥ : L.Sub Unit)).gibbs_mul le_rfl
  have gain (p : U → ℝ) : deficiency α p - ∑ a, deficiency α (fun u => if P u = a then p u else 0) =
      gibbs (fun Z => ∑ u, p u * (α u).mass Z) - ∑ a, gibbs fun Z => ∑ u with P u = a, p u * (α u).mass Z := by
    have this (a u) : gibbs (fun Z => (if P u = a then p u else 0) * (α u).mass Z) = if P u = a then gibbs fun Z => p u * (α u).mass Z else 0 := by split_ifs <;> simp [nil]
    simp only [deficiency, this]; simp only [ite_mul, zero_mul, ← sum_filter, sum_sub_distrib, sum_fiberwise]; ring
  have scale {p : U → ℝ} (l : 0 ≤ p) : deficiency α (fun u => p u * c) = c * deficiency α p := by simpa only [mul_comm c] using deficiency_mul α l pos
  have := r.le (D := fun p => ∑ a, c * deficiency α fun u => if P u = a then p u else 0) (C := 2 * Fintype.card κ) (by positivity) (fun p l p' l' => by
    simp only [← sum_add_distrib, ← mul_add]; gcongr with a
    exact (deficiency_add α (cut l a) (cut l' a)).trans_eq (by congr 1; ext; simp only [Pi.add_apply]; split_ifs <;> simp)) (fun p l => ?_) l one
  · rw [← gain, mul_sub, mul_sum, ← scale l, ← zero]; linarith
  have g := gain fun u => p u * c
  simp only [← ite_zero_mul, fun a => scale (cut l a), ← zero] at g
  have b := gibbs_sum_le (fun a => IsMass.sum {u | P u = a} fun u => (α u).isMass.mul (mul_nonneg (l u) pos)) univ (p := fun a => ∑ u with P u = a, p u)
    fun a => sum_le_sum fun u _ => (mul_assoc ..).trans_le (mul_le_of_le_one_right (l u) (h u))
  simp only [sum_fiberwise] at b
  suffices ∀ a, (∑ u with P u = a, p u) * log ((∑ u, p u) / ∑ u with P u = a, p u) ≤ 2 * ∑ e, affinity (A e) (B e) p by
    have := sum_le_sum (s := univ) fun a _ => this a
    rw [sum_const, card_univ, nsmul_eq_mul] at this; linarith
  intro a
  have sq (A : Finset U) : √(∑ u ∈ A, p u) ^ 2 = ∑ u ∈ A, p u := sq_sqrt (sum_nonneg fun u _ => l u)
  have p0 (A B : Finset U) : 0 ≤ affinity A B p := by unfold affinity; positivity
  have e (A B : Finset U) : affinity A B p ^ 2 = ∑ x : U × U, if x ∈ A ×ˢ B then p x.1 * p x.2 else 0 := by
    rw [affinity, mul_pow, sq, sq, sum_mul_sum, sum_ite_mem, univ_inter, sum_product]
  have : affinity {u | P u = a} {u | ¬P u = a} p ≤ ∑ e, affinity (A e) (B e) p := by
    refine le_of_sq_le_sq (le_trans ?_ (sum_sq_le_sq_sum_of_nonneg fun _ _ => p0 ..)) (sum_nonneg fun _ _ => p0 ..)
    simp only [e]; rw [sum_comm]; refine sum_le_sum fun x _ => ?_
    have n (e) (_ : e ∈ univ) : 0 ≤ if x ∈ A e ×ˢ B e then p x.1 * p x.2 else 0 := ite_nonneg (mul_nonneg (l _) (l _)) le_rfl
    split_ifs with m
    · obtain ⟨e, i⟩ := apart x.1 x.2 (by grind)
      exact le_trans (by simp [i]) (single_le_sum n (mem_univ e))
    · exact sum_nonneg n
  grw [← this]
  have key (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) : x ^ 2 * log ((x ^ 2 + y ^ 2) / x ^ 2) ≤ 2 * (x * y) := by
    obtain rfl | a := a.eq_or_lt; · simp
    grw [show (x ^ 2 + y ^ 2) / x ^ 2 ≤ (1 + y / x) ^ 2 by field_simp; nlinarith, log_pow, log_le_sub_one_of_pos (by positivity)]
    exact le_of_eq (by field_simp; ring)
  simpa only [sq, sum_filter_add_sum_filter_not, affinity] using key _ _ (sqrt_nonneg (∑ u with P u = a, p u)) (sqrt_nonneg (∑ u with ¬P u = a, p u))

end RamanujanBound.Labels
