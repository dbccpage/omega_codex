import Gln.Motives.AbelianVarieties.Shtukas.Theta.Germs
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes

noncomputable section
namespace ShtukaTheory.Theta.Mx.Transport
open PowerSeries Finset

def Bd (v : AlgebraicPrime) (f : Qbar⟦X⟧) (r : ℝ) : Prop := ∀ m, v.abs (f.coeff m) ≤ r

variable {v : AlgebraicPrime} {f g u : Qbar⟦X⟧} {r s : ℝ}

theorem abs_sum_le (p : v.p.Prime) {ι : Type*} {t : Finset ι} {x : ι → Qbar} (hr : 0 ≤ r)
    (h : ∀ i ∈ t, v.abs (x i) ≤ r) : v.abs (∑ i ∈ t, x i) ≤ r :=
  sum_induction x (v.abs · ≤ r) (fun a b ha hb => (AlgebraicPrime.isNonarchimedean p a b).trans (max_le ha hb)) (by simpa) h

namespace Bd

theorem nonneg (h : Bd v f r) : 0 ≤ r := (v.abs.nonneg _).trans (h 0)

theorem sum (p : v.p.Prime) {ι : Type*} [Fintype ι] {f : ι → Qbar⟦X⟧} (hr : 0 ≤ r) (h : ∀ i, Bd v (f i) r) :
    Bd v (∑ i, f i) r := fun m => by
  rw [map_sum]; exact abs_sum_le p hr fun i _ => h i m

theorem sub (h : Bd v f r) (k : Bd v g s) : Bd v (f - g) (r + s) := fun m => by
  rw [map_sub]; exact (v.abs.sub_le_add _ _).trans (add_le_add (h m) (k m))

theorem shift (h : Bd v f r) (k : ℕ) : Bd v (X ^ k * f) r := fun m => by
  rw [coeff_X_pow_mul']; split_ifs
  exacts [h _, by simpa using h.nonneg]

theorem smul (h : Bd v f r) {x : Qbar} (k : v.abs x ≤ s) : Bd v (x • f) (s * r) := fun m => by
  rw [coeff_smul, smul_eq_mul, map_mul]; exact mul_le_mul k (h m) (v.abs.nonneg _) ((v.abs.nonneg _).trans k)

theorem cancel (p : v.p.Prime) (h0 : v.abs (u.coeff 0) = 1) (hu : Bd v u 1) (h : Bd v (u * f) r) : Bd v f r := fun m => by
  induction m using Nat.strong_induction_on with | _ m ih
  have e : f.coeff m * u.coeff 0 = (u * f).coeff m - ∑ k ∈ range m, f.coeff k * u.coeff (m - k) := by
    rw [mul_comm u, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]; simp
  rw [← mul_one (v.abs _), ← h0, ← map_mul, e]
  refine (AlgebraicPrime.abs_sub_le_max p _ _).trans (max_le (h m) (abs_sum_le p h.nonneg fun k hk => ?_))
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.abs.nonneg _) (hu _)).trans (ih k (mem_range.1 hk))

end Bd

variable {A : Type} (G : Germs A) {k k' : ℕ}

def ser (x : Fin G.D × Fin k → Qbar) (a : A) : Qbar⟦X⟧ := ∑ i, x i • (X ^ (i.2 : ℕ) * G.f i.1 a)

theorem taylor_eq {Q : Fin G.D → Polynomial Qbar} (h : ∀ i, (Q i).natDegree < k) (a : A) :
    G.taylor (.id _) Q a = ser G (k := k) (fun i => (Q i.1).coeff i.2) a := by
  simp only [Germs.taylor, ser, Fintype.sum_prod_type, map_id, id, ← smul_mul_assoc, ← sum_mul]
  refine sum_congr rfl fun i _ => congrArg (· * _) ?_
  ext m
  rw [map_sum, Fin.sum_univ_eq_sum_range fun j => coeff m ((Q i).coeff j • (X ^ j : Qbar⟦X⟧))]
  simp only [Polynomial.coeff_coe, coeff_smul, coeff_X_pow, smul_ite, smul_zero, sum_ite_eq, mem_range]
  split_ifs with lt
  exacts [by simp, Polynomial.coeff_eq_zero_of_natDegree_lt ((h i).trans_le (not_lt.1 lt))]

def mat {D D' : ℕ} (P : Fin D' → Fin D → Polynomial Qbar) (k k' : ℕ) : Matrix (Fin D × Fin k) (Fin D' × Fin k') Qbar :=
  .of fun i i' => (Polynomial.X ^ (i'.2 : ℕ) * P i'.1 i.1).coeff i.2

theorem ser_mat {D' : ℕ} {P : Fin D' → Fin G.D → Polynomial Qbar} (h : ∀ i' i, k' + (P i' i).natDegree ≤ k) (i' a) :
    ser G (fun i => mat P k k' i i') a = X ^ (i'.2 : ℕ) * G.taylor (.id _) (P i'.1) a := by
  refine (taylor_eq G (Q := fun i => Polynomial.X ^ (i'.2 : ℕ) * P i'.1 i) (fun i => ?_) a).symm.trans ?_
  · refine Polynomial.natDegree_mul_le.trans_lt ?_
    have := h i'.1 i; have := i'.2.2
    rw [Polynomial.natDegree_X_pow]; omega
  · simp [Germs.taylor, mul_sum, mul_assoc]

theorem below [Fintype A] [Nonempty A] {G' G : Germs A} (R' : G'.Regular v) (R : G.Regular v) (π : A → A) :
    ∃ e > 0, ∃ M : ℝ, ∀ (k k' : ℕ) (P : Fin G'.D → Fin G.D → Polynomial Qbar) (u : A → Qbar⟦X⟧),
      (∀ i' i, k' + (P i' i).natDegree ≤ k) → (∀ a, v.abs ((u a).coeff 0) = 1 ∧ Bd v (u a) 1) →
      (∀ i' a, Bd v (G.taylor (.id _) (P i') (π a) - u a * G'.f i' a) e) →
      ∀ x r, 0 < r → (∀ i, v.abs ((mat P k k').mulVec x i) ≤ r) → ∀ i', v.abs (x i') ≤ M * r := by
  classical
  obtain ⟨c, M, hM⟩ := R'.zeros
  obtain ⟨B, -, hB⟩ := G.bound
  have p := R.prime
  refine ⟨(2 * (|M| + 1))⁻¹, by positivity, 2 * (|M| + 1) * Real.exp (B v), fun k k' P u deg hu err x r hr le i₀ => ?_⟩
  have : Nonempty _ := ⟨i₀⟩
  obtain ⟨top, htop⟩ := Finite.exists_max fun i => v.abs (x i)
  have bd (a) : Bd v (ser G' x a) (r * Real.exp (B v) + v.abs (x top) * (2 * (|M| + 1))⁻¹) := by
    refine .cancel p (hu a).1 (hu a).2 ?_
    have e : u a * ser G' x a = ser G ((mat P k k').mulVec x) (π a) -
        ∑ i', x i' • (X ^ (i'.2 : ℕ) * (G.taylor (.id _) (P i'.1) (π a) - u a * G'.f i'.1 a)) := by
      have : ser G ((mat P k k').mulVec x) (π a) = ∑ i', x i' • ser G (fun i => mat P k k' i i') (π a) := by
        simp only [ser, Matrix.mulVec, dotProduct, sum_smul, smul_sum, smul_smul, mul_comm (x _)]
        exact sum_comm
      rw [this, ← sum_sub_distrib, ser, mul_sum]
      refine sum_congr rfl fun i' _ => ?_
      simp only [ser_mat G deg, smul_eq_C_mul]; ring
    rw [e]
    exact .sub (.sum p (by positivity) fun i => .smul (.shift (fun m => by simpa [R.b_eq] using hB v i.1 (π a) m) _) (le i))
      (.sum p (by positivity) fun i => ((err _ _).shift _).smul (htop i))
  let Q i := Polynomial.ofFn k' fun j => x (i, j)
  have lt (i) : (Q i).natDegree < k' := Polynomial.ofFn_natDegree_lt i₀.2.pos _
  have co (i : Fin G'.D × Fin k') : (Q i.1).coeff i.2 = x i := Polynomial.ofFn_coeff_eq_val_of_lt _ i.2.2
  have h := hM k' (fun _ => G'.D * k' + c) Q (r * Real.exp (B v) + v.abs (x top) * (2 * (|M| + 1))⁻¹) (by positivity)
    (by simpa using Nat.le_mul_of_pos_left _ Fintype.card_pos) (fun i => (lt i).le)
    (fun a m _ => by simpa only [taylor_eq G' lt, co] using bd a m) top.1 top.2
  rw [co] at h
  replace h := h.trans (mul_le_mul_of_nonneg_right ((le_abs_self M).trans (lt_add_one _).le) (by positivity))
  have e : (|M| + 1) * (v.abs (x top) * (2 * (|M| + 1))⁻¹) = v.abs (x top) / 2 := by field_simp
  rw [mul_add, e] at h
  linarith [htop i₀]

theorem coeff_blocks (u f : Qbar⟦X⟧) {m n : ℕ} (j : Fin m) (r : Fin n) :
    ∑ j' : Fin m, ∑ r' : Fin n, (X ^ (j' * n + r' : ℕ) * u).coeff (j * n + r) * f.coeff (j' * n + r') =
      (u * f).coeff (j * n + r) := by
  have lt : j * n + r + 1 ≤ m * n := by nlinarith [j.2, r.2]
  generalize j * n + r = o at lt
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv finProdFinEquiv _
    (fun i => (X ^ (i : ℕ) * u).coeff o * f.coeff i) fun i => by simp [add_comm, mul_comm n],
    Fin.sum_univ_eq_sum_range (fun i : ℕ => coeff o (X ^ i * u) * f.coeff i), mul_comm u, coeff_mul o f,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (sum_subset_zero_on_sdiff (range_mono lt) (fun i hi => ?_) fun i hi => ?_).symm
  · rw [coeff_X_pow_mul', ite_eq_right (by simp at hi; omega), zero_mul]
  · rw [coeff_X_pow_mul', ite_eq_left (by simp at hi; omega), mul_comm]

end ShtukaTheory.Theta.Mx.Transport
