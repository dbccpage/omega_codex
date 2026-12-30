import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.FallingFactorials

noncomputable section

namespace ChangeOfWeight.BinomialWeightLine
open Polynomial Finset

variable {O : Type*} [CommRing O]

def AdicCompl (ϖ : O) : Prop :=
  (∀ f : ℕ → O, (∀ n, ϖ ^ n ∣ f (n + 1) - f n) → ∃ L, ∀ n, ϖ ^ n ∣ f n - L) ∧
    (∀ x : O, (∀ n, ϖ ^ n ∣ x) → x = 0)

lemma pow_dvd_sub_of_pow_dvd_succ_sub (ϖ : O) (f : ℕ → O) (hf : ∀ n, ϖ ^ n ∣ f (n + 1) - f n) (m k : ℕ) :
    ϖ ^ m ∣ f (m + k) - f m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : f (m + (k + 1)) - f m = (f (m + k + 1) - f (m + k)) + (f (m + k) - f m) := by
      rw [← add_assoc]; ring
    rw [this]
    exact dvd_add ((pow_dvd_pow ϖ (by omega)).trans (hf (m + k))) ih

lemma smodEq_iff_dvd (ϖ x y : O) (n : ℕ) :
    x ≡ y [SMOD (Ideal.span {ϖ} ^ n • (⊤ : Submodule O O))] ↔ ϖ ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

theorem adicCompl_of_isAdicComplete (ϖ : O) [IsAdicComplete (Ideal.span {ϖ}) O] :
    AdicCompl ϖ := by
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {ϖ}) f (fun {m n} hmn => by
      rw [smodEq_iff_dvd]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [← neg_sub, dvd_neg]; exact pow_dvd_sub_of_pow_dvd_succ_sub ϖ f hf m k)
    exact ⟨L, fun n => (smodEq_iff_dvd ϖ _ _ n).mp (hL n)⟩
  · exact IsHausdorff.haus' (I := Ideal.span {ϖ}) x (fun n => by
      rw [smodEq_iff_dvd, sub_zero]; exact hx n)

lemma dvd_coeff_of_C_dvd (c : O) (f : O[X]) (h : C c ∣ f) (n : ℕ) : c ∣ f.coeff n := by
  obtain ⟨g, rfl⟩ := h; rw [coeff_C_mul]; exact dvd_mul_right _ _

open Classical in
def seriesLim (ϖ q : O) (b : ℕ → O) : PowerSeries O :=
  PowerSeries.mk (fun n => if h : ∃ L, ∀ N, ϖ ^ N ∣ (trunc q b N).coeff n - L then h.choose else 0)

theorem seriesLim_spec (ϖ q : O) (b : ℕ → O) (hC : AdicCompl ϖ) (hb : ∀ k, ϖ ^ k ∣ b k) (n N : ℕ) :
    ϖ ^ N ∣ (trunc q b N).coeff n - PowerSeries.coeff n (seriesLim ϖ q b) := by
  have hex : ∃ L, ∀ N, ϖ ^ N ∣ (trunc q b N).coeff n - L := by
    refine hC.1 (fun N => (trunc q b N).coeff n) (fun N => ?_)
    rw [trunc, sum_range_succ, ← trunc, coeff_add, add_sub_cancel_left, coeff_C_mul]
    exact dvd_mul_of_dvd_left (hb N) _
  rw [seriesLim, PowerSeries.coeff_mk, dif_pos hex]
  exact hex.choose_spec N

theorem seriesLim_mul_of_congr (ϖ q : O) (hC : AdicCompl ϖ) (b1 b2 b3 : ℕ → O)
    (h1 : ∀ k, ϖ ^ k ∣ b1 k) (h2 : ∀ k, ϖ ^ k ∣ b2 k) (h3 : ∀ k, ϖ ^ k ∣ b3 k)
    (hcong : ∀ N, C (ϖ ^ N) ∣ trunc q b1 N * trunc q b2 N - trunc q b3 N) :
    seriesLim ϖ q b1 * seriesLim ϖ q b2 = seriesLim ϖ q b3 := by
  ext n
  refine sub_eq_zero.mp (hC.2 _ (fun N => ?_))
  have hA : ϖ ^ N ∣ (trunc q b1 N * trunc q b2 N).coeff n - PowerSeries.coeff n (seriesLim ϖ q b1 * seriesLim ϖ q b2) := by
    rw [coeff_mul, PowerSeries.coeff_mul, ← sum_sub_distrib]
    refine dvd_sum (fun x _ => ?_)
    have e : (trunc q b1 N).coeff x.1 * (trunc q b2 N).coeff x.2
        - PowerSeries.coeff x.1 (seriesLim ϖ q b1) * PowerSeries.coeff x.2 (seriesLim ϖ q b2)
        = ((trunc q b1 N).coeff x.1 - PowerSeries.coeff x.1 (seriesLim ϖ q b1)) * (trunc q b2 N).coeff x.2
          + PowerSeries.coeff x.1 (seriesLim ϖ q b1) * ((trunc q b2 N).coeff x.2 - PowerSeries.coeff x.2 (seriesLim ϖ q b2)) := by
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (seriesLim_spec ϖ q b1 hC h1 _ N) _)
      (dvd_mul_of_dvd_right (seriesLim_spec ϖ q b2 hC h2 _ N) _)
  have hB : ϖ ^ N ∣ (trunc q b1 N * trunc q b2 N).coeff n - (trunc q b3 N).coeff n := by
    rw [← coeff_sub]; exact dvd_coeff_of_C_dvd _ _ (hcong N) n
  have hD := seriesLim_spec ϖ q b3 hC h3 n N
  have e : PowerSeries.coeff n (seriesLim ϖ q b1 * seriesLim ϖ q b2) - PowerSeries.coeff n (seriesLim ϖ q b3)
      = ((trunc q b1 N * trunc q b2 N).coeff n - (trunc q b3 N).coeff n)
        + ((trunc q b3 N).coeff n - PowerSeries.coeff n (seriesLim ϖ q b3))
        - ((trunc q b1 N * trunc q b2 N).coeff n - PowerSeries.coeff n (seriesLim ϖ q b1 * seriesLim ϖ q b2)) := by
    ring
  rw [e]
  exact dvd_sub (dvd_add hB hD) hA

end ChangeOfWeight.BinomialWeightLine

namespace ChangeOfWeight.BinomialWeightLine
open Polynomial Finset

variable {O : Type*} [CommRing O]

open Classical in
def evalAt (ϖ : O) (f : PowerSeries O) (y : O) : O :=
  if h : ∃ L, ∀ N, ϖ ^ N ∣ (∑ n ∈ range N, PowerSeries.coeff n f * (ϖ * y) ^ n) - L then
    h.choose else 0

theorem evalAt_spec (ϖ : O) (hC : AdicCompl ϖ) (f : PowerSeries O) (y : O) (N : ℕ) :
    ϖ ^ N ∣ (∑ n ∈ range N, PowerSeries.coeff n f * (ϖ * y) ^ n) - evalAt ϖ f y := by
  have hex : ∃ L, ∀ N, ϖ ^ N ∣ (∑ n ∈ range N, PowerSeries.coeff n f * (ϖ * y) ^ n) - L := by
    refine hC.1 _ (fun N => ?_)
    rw [sum_range_succ, add_sub_cancel_left, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right (ϖ ^ N) (y ^ N)) _
  rw [evalAt, dif_pos hex]
  exact hex.choose_spec N

lemma natDegree_fall (q : O) (k : ℕ) : (fall q k).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fall_succ]
    exact (natDegree_mul_le).trans (add_le_add ih (natDegree_X_sub_C_le _))

lemma natDegree_trunc (q : O) (b : ℕ → O) (N : ℕ) : (trunc q b (N + 1)).natDegree ≤ N := by
  rw [trunc]
  refine natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
  exact (natDegree_C_mul_le _ _).trans ((natDegree_fall q k).trans
    (Nat.lt_succ_iff.mp (mem_range.mp hk)))

lemma eval_fall (q : O) (j k : ℕ) : (fall q k).eval (q * j) = q ^ k * (j.descFactorial k : O) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fall_succ, eval_mul, ih, Nat.descFactorial_succ]
    simp only [eval_sub, eval_X, eval_C]
    by_cases hk : k ≤ j
    · rw [Nat.cast_mul, Nat.cast_sub hk]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp

theorem evalAt_seriesLim (ϖ q : O) (b : ℕ → O) (hC : AdicCompl ϖ) (hb : ∀ k, ϖ ^ k ∣ b k) (y V : O)
    (M : ℕ) (hV : ∀ N, M ≤ N → (trunc q b (N + 1)).eval (ϖ * y) = V) :
    evalAt ϖ (seriesLim ϖ q b) y = V := by
  refine sub_eq_zero.mp (hC.2 _ (fun N => ?_))
  refine (pow_dvd_pow ϖ (show N ≤ N + M + 1 by omega)).trans ?_
  have h1 := evalAt_spec ϖ hC (seriesLim ϖ q b) y (N + M + 1)
  have h2 : ϖ ^ (N + M + 1) ∣ (∑ n ∈ range (N + M + 1), (trunc q b (N + M + 1)).coeff n * (ϖ * y) ^ n)
      - ∑ n ∈ range (N + M + 1), PowerSeries.coeff n (seriesLim ϖ q b) * (ϖ * y) ^ n := by
    rw [← sum_sub_distrib]
    refine dvd_sum (fun n _ => ?_)
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (seriesLim_spec ϖ q b hC hb n _) _
  have h3 : (∑ n ∈ range (N + M + 1), (trunc q b (N + M + 1)).coeff n * (ϖ * y) ^ n) = V := by
    rw [← hV (N + M) (by omega), eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_trunc q b _))]
  rw [h3] at h2
  have e : evalAt ϖ (seriesLim ϖ q b) y - V
      = -((V - ∑ n ∈ range (N + M + 1), PowerSeries.coeff n (seriesLim ϖ q b) * (ϖ * y) ^ n)
        + ((∑ n ∈ range (N + M + 1), PowerSeries.coeff n (seriesLim ϖ q b) * (ϖ * y) ^ n)
          - evalAt ϖ (seriesLim ϖ q b) y)) := by ring
  rw [e, dvd_neg]
  exact dvd_add h2 h1

theorem eval_trunc_binom (q z : O) (b : ℕ → O) (hz : ∀ k, (k.factorial : O) * q ^ k * b k = z ^ k)
    (j t : ℕ) : (trunc q b (j + 1 + t)).eval (q * j) = (1 + z) ^ j := by
  rw [trunc, eval_finsetSum, sum_range_add, add_comm (1 : O) z, add_pow]
  have e0 : ∀ k, eval (q * (j : O)) (C (b k) * fall q k) = z ^ k * (j.choose k : O) := by
    intro k
    rw [eval_mul, eval_C, eval_fall, Nat.descFactorial_eq_factorial_mul_choose, ← hz k]
    push_cast; ring
  have e1 : ∑ x ∈ range t, eval (q * (j : O)) (C (b (j + 1 + x)) * fall q (j + 1 + x)) = 0 :=
    sum_eq_zero (fun x _ => by rw [e0, Nat.choose_eq_zero_of_lt (by omega)]; simp)
  rw [e1, add_zero]
  exact sum_congr rfl (fun k _ => by rw [e0, one_pow, mul_one])

end ChangeOfWeight.BinomialWeightLine

namespace ChangeOfWeight.BinomialWeightLine
open Finset

variable {O : Type*} [CommRing O]

def binCoef (p e d : ℕ) (ϖ u w : O) (k : ℕ) : O :=
  ϖ ^ k * ϖ ^ (d * k - e * k.factorial.factorization p) * w ^ k *
    Ring.inverse (u ^ k.factorial.factorization p *
      ((k.factorial / p ^ k.factorial.factorization p : ℕ) : O))

lemma binCoef_dvd (p e d : ℕ) (ϖ u w : O) (k : ℕ) : ϖ ^ k ∣ binCoef p e d ϖ u w k := by
  rw [binCoef, mul_assoc, mul_assoc]; exact dvd_mul_right _ _

lemma legendre_bound (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (p - 1) * k.factorial.factorization p ≤ k := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

theorem binCoef_spec (p e d c1 : ℕ) (hp : p.Prime) (ϖ u w : O) (hpu : (p : O) = ϖ ^ e * u)
    (hu : IsUnit u) (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : O)) (hd : e ≤ d * (p - 1)) (k : ℕ) :
    (k.factorial : O) * (ϖ ^ c1) ^ k * binCoef p e d ϖ u w k = (ϖ ^ (c1 + 1 + d) * w) ^ k := by
  set s := k.factorial.factorization p with hs
  set m := k.factorial / p ^ s with hm
  have hfac : p ^ s * m = k.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hmp : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (Nat.factorial_ne_zero k)
  have hU : IsUnit (u ^ s * (m : O)) := (hu.pow s).mul (hunit m hmp)
  have hle : e * s ≤ d * k := by
    have h1 := legendre_bound p hp k
    calc e * s ≤ d * (p - 1) * s := Nat.mul_le_mul_right s hd
      _ = d * ((p - 1) * s) := by ring
      _ ≤ d * k := Nat.mul_le_mul_left d h1
  have hk : (k.factorial : O) = ϖ ^ (e * s) * (u ^ s * (m : O)) := by
    rw [← hfac]; push_cast; rw [hpu, mul_pow, pow_mul]; ring
  have hexp : ϖ ^ (e * s) * ϖ ^ (c1 * k) * ϖ ^ k * ϖ ^ (d * k - e * s) = ϖ ^ ((c1 + 1 + d) * k) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1
    have : (c1 + 1 + d) * k = c1 * k + k + d * k := by ring
    rw [this]; omega
  rw [binCoef, hk, ← hs, ← hm]
  calc ϖ ^ (e * s) * (u ^ s * (m : O)) * (ϖ ^ c1) ^ k *
        (ϖ ^ k * ϖ ^ (d * k - e * s) * w ^ k * Ring.inverse (u ^ s * (m : O)))
      = (ϖ ^ (e * s) * ϖ ^ (c1 * k) * ϖ ^ k * ϖ ^ (d * k - e * s)) * w ^ k *
          (Ring.inverse (u ^ s * (m : O)) * (u ^ s * (m : O))) := by rw [← pow_mul]; ring
    _ = (ϖ ^ (c1 + 1 + d) * w) ^ k := by
          rw [hexp, Ring.inverse_mul_cancel _ hU, mul_one, mul_pow, pow_mul]

end ChangeOfWeight.BinomialWeightLine

end
