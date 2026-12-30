import Gln.Motives.AbelianVarieties.Shtukas.Gluing.PointsDefs
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Gluing.Points
open Real Finset

variable {e n a b B : ℕ} {v : AlgebraicPrime} {Δ Δ' : ℝ} {x y z z' : Fin e → Qbar}

def lam (v : AlgebraicPrime) (z : Fin e → Qbar) : ℝ := ∑ k, log⁺ (v.abs (z k))

def kap (v : AlgebraicPrime) (b : ℕ) : ℝ := |log (v.abs b)|

theorem lam_nonneg (v : AlgebraicPrime) (z : Fin e → Qbar) : 0 ≤ lam v z := sum_nonneg fun _ _ => posLog_nonneg
theorem kap_nonneg (v : AlgebraicPrime) (b : ℕ) : 0 ≤ kap v b := abs_nonneg _

theorem posLog_le_iff {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) : log⁺ t ≤ r ↔ t ≤ exp r := by
  rw [posLog_eq_log_max_one ht, log_le_iff_le_exp (by positivity)]
  simp [hr]

theorem le_exp_lam (v : AlgebraicPrime) (z : Fin e → Qbar) (k) : v.abs (z k) ≤ exp (lam v z) :=
  (posLog_le_iff (v.abs.nonneg _) (lam_nonneg v z)).1 <|
    single_le_sum (f := fun k => log⁺ (v.abs (z k))) (fun _ _ => posLog_nonneg) (mem_univ k)

theorem lam_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ k, v.abs (z k) ≤ exp r) : lam v z ≤ e * r :=
  (sum_le_sum fun k _ => (posLog_le_iff (v.abs.nonneg _) hr).2 (h k)).trans (by simp)

theorem abs_int_infinite (h : v.p = 0) (c : ℤ) : v.abs c = c.natAbs := by
  simpa [Nat.cast_natAbs] using AlgebraicPrime.abs_ratCast_infinite h c

theorem kap_infinite (h : v.p = 0) (b : ℕ) : kap v b = log b := by
  have : v.abs b = b := by simpa using abs_int_infinite h b
  rw [kap, this, abs_of_nonneg (log_natCast_nonneg b)]

theorem kap_finite (h : v.p.Prime) (b : ℕ) : kap v b = -log (v.abs b) :=
  abs_of_nonpos (log_nonpos (v.abs.nonneg _) (AlgebraicPrime.abs_natCast_le h b))

theorem kap_eq_zero (h : v.p.Prime) (hb : ¬ v.p ∣ b) : kap v b = 0 := by
  simp [kap, AlgebraicPrime.abs_natCast_eq_one h hb]

theorem kap_mul (ha : a ≠ 0) (hb : b ≠ 0) : kap v (a * b) = kap v a + kap v b := by
  rcases v.zero_or_prime with h | h
  · simp [kap_infinite h, log_mul, ha, hb]
  · simp [kap_finite h, log_mul, ha, hb, add_comm]

theorem kap_pow : kap v (b ^ n) = n * kap v b := by simp [kap, abs_mul]

theorem kap_mono (hb : b ≠ 0) (h : a ∣ b) : kap v a ≤ kap v b := by
  obtain ⟨c, rfl⟩ := h
  rw [kap_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  linarith [kap_nonneg v c]

theorem abs_sum_le {ι : Type*} (h : v.p.Prime) {s : Finset ι} {t : ι → Qbar} {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ j ∈ s, v.abs (t j) ≤ M) : v.abs (∑ j ∈ s, t j) ≤ M :=
  sum_induction t (v.abs · ≤ M) (fun _ _ p q => (AlgebraicPrime.isNonarchimedean h _ _).trans (max_le p q)) (by simpa) ht

theorem abs_mul_le {s t : Qbar} {M : ℝ} (hs : v.abs s ≤ 1) (ht : v.abs t ≤ M) : v.abs (s * t) ≤ M :=
  (v.abs.map_mul s t).trans_le ((mul_le_of_le_one_left (v.abs.nonneg _) hs).trans ht)

theorem abs_add_le (h : v.p.Prime) {s t : Qbar} {M : ℝ} (hs : v.abs s ≤ M) (ht : v.abs t ≤ M) : v.abs (s + t) ≤ M :=
  (AlgebraicPrime.isNonarchimedean h _ _).trans (max_le hs ht)

theorem abs_comb_le {ι : Type*} {s : Finset ι} {c : ι → ℤ} {t : ι → Qbar} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∑ j ∈ s, (c j).natAbs ≤ B) (ht : ∀ j ∈ s, v.abs (t j) ≤ M) :
    v.abs (∑ j ∈ s, c j * t j) ≤ exp (kap v B) * M := by
  rcases v.zero_or_prime with h | h
  · calc _ ≤ ∑ j ∈ s, (c j).natAbs * M := (v.abs.sum_le _ _).trans <| sum_le_sum fun j hj => by
          rw [map_mul, abs_int_infinite h]; gcongr; exact ht j hj
      _ ≤ B * M := by rw [← sum_mul]; gcongr; exact_mod_cast hc
      _ ≤ _ := by rw [kap_infinite h]; gcongr; exact le_exp_log _
  · exact (abs_sum_le h hM fun j hj => abs_mul_le (AlgebraicPrime.abs_intCast_le h _) (ht j hj)).trans
      (le_mul_of_one_le_left hM (one_le_exp (kap_nonneg _ _)))

theorem abs_add_le_two {s t : Qbar} {M : ℝ} (hs : v.abs s ≤ M) (ht : v.abs t ≤ M) :
    v.abs (s + t) ≤ exp (kap v 2) * M := by
  simpa using abs_comb_le (v := v) (B := 2) (s := univ) (c := fun _ => 1) (t := ![s, t])
    ((v.abs.nonneg _).trans hs) (by simp) (by simp [hs, ht])

def l1 (f : MvPolynomial (Fin e) ℤ) : ℕ := ∑ μ ∈ f.support, (f.coeff μ).natAbs

theorem aeval_eq_sum {A : Type*} [CommRing A] [Algebra ℤ A] (f : MvPolynomial (Fin e) ℤ) (z : Fin e → A) :
    MvPolynomial.aeval z f = ∑ μ ∈ f.support, ((f.coeff μ : ℤ) : A) * ∏ k, z k ^ μ k := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']

theorem sum_le_totalDegree {f : MvPolynomial (Fin e) ℤ} {μ} (h : μ ∈ f.support) : ∑ k, μ k ≤ f.totalDegree := by
  simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree h

theorem abs_aeval_le {f : MvPolynomial (Fin e) ℤ} (hn : f.totalDegree ≤ n) (hB : l1 f ≤ B) :
    v.abs (MvPolynomial.aeval z f) ≤ exp (kap v B + n * lam v z) := by
  rw [aeval_eq_sum, exp_add]
  refine abs_comb_le (exp_nonneg _) hB fun μ hμ => ?_
  calc _ ≤ ∏ k, exp (lam v z) ^ μ k := by simp only [map_prod, map_pow]; gcongr; exact le_exp_lam ..
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum, exp_nat_mul]
      exact pow_le_pow_right₀ (one_le_exp (lam_nonneg ..)) ((sum_le_totalDegree hμ).trans hn)

theorem abs_aeval_le_one (h : v.p.Prime) (hz : ∀ k, v.abs (z k) ≤ 1) (f : MvPolynomial (Fin e) ℤ) :
    v.abs (MvPolynomial.aeval z f) ≤ 1 := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa using AlgebraicPrime.abs_intCast_le h c
  | add f g p q => rw [map_add (MvPolynomial.aeval z)]; exact abs_add_le h p q
  | mul_X f k p => rw [map_mul (MvPolynomial.aeval z), MvPolynomial.aeval_X]; exact abs_mul_le p (hz k)

theorem abs_aeval_sub_le (h : v.p.Prime) (c : Close v Δ z z') (f : MvPolynomial (Fin e) ℤ) :
    v.abs (MvPolynomial.aeval z f - MvPolynomial.aeval z' f) ≤ exp (-Δ) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [exp_nonneg]
  | add f g p q => convert abs_add_le h p q using 2; simp only [map_add]; ring
  | mul_X f k p =>
    convert abs_add_le h (abs_mul_le (c k).1 p) (abs_mul_le (abs_aeval_le_one h (fun k => (c k).2.1) f) (c k).2.2) using 2
    simp only [map_mul, MvPolynomial.aeval_X]; ring

theorem aeval_conj (σ : GalQ) (z : Fin e → Qbar) (f : MvPolynomial (Fin e) ℤ) :
    MvPolynomial.aeval (σ ∘ z) f = σ (MvPolynomial.aeval z f) := by
  simp [aeval_eq_sum]

theorem aeval_int {A : Type*} [CommRing A] [Algebra ℤ A] (y : Fin e → ℤ) (f : MvPolynomial (Fin e) ℤ) :
    MvPolynomial.aeval (fun k => (y k : A)) f = (MvPolynomial.eval y f : ℤ) := by
  simp [aeval_eq_sum, MvPolynomial.eval_eq']

theorem close_mono (c : Close v Δ x y) (h : Δ' ≤ Δ) : Close v Δ' x y :=
  fun k => ⟨(c k).1, (c k).2.1, (c k).2.2.trans (by gcongr)⟩

theorem close_of (h : v.p.Prime) (hΔ : 0 ≤ Δ) (hx : ∀ k, v.abs (x k) ≤ 1) (c : ∀ k, v.abs (x k - y k) ≤ exp (-Δ)) :
    Close v Δ x y := fun k => ⟨hx k, by
  simpa using (AlgebraicPrime.abs_sub_le_max h _ _).trans (max_le (hx k) ((c k).trans (by simpa))), c k⟩

theorem abs_le_of_dvd (h : v.p.Prime) {c : ℤ} (d : (v.p : ℤ) ∣ c) : v.abs c ≤ (v.p : ℝ)⁻¹ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, Int.cast_mul]
  exact abs_mul_le (AlgebraicPrime.abs_intCast_le h c) (by simp [AlgebraicPrime.abs_p h])

theorem inv_le_exp {p : ℕ} (h : p.Prime) (hΔ : Δ ≤ 2⁻¹) : (p : ℝ)⁻¹ ≤ exp (-Δ) := by
  have : (p : ℝ)⁻¹ ≤ 2⁻¹ := by gcongr; exact_mod_cast h.two_le
  linarith [add_one_le_exp (-Δ)]

open Polynomial

def spec (z : Fin e → Qbar) : (MvPolynomial (Fin e) ℤ)[X] →+* Qbar[X] := mapRingHom (MvPolynomial.aeval z).toRingHom

@[simp] theorem coeff_spec (P : (MvPolynomial (Fin e) ℤ)[X]) (j) :
    (spec z P).coeff j = MvPolynomial.aeval z (P.coeff j) := by simp [spec]

structure Eqn (P : (MvPolynomial (Fin e) ℤ)[X]) (n b : ℕ) : Prop where
  existsFinsetRootsCardLe (z : Fin e → Qbar) : ∃ s : Finset Qbar, s.card ≤ n ∧ ∀ t, (spec z P).eval t = 0 → t ∈ s
  size (v : AlgebraicPrime) {z : Fin e → Qbar} {t} : (spec z P).eval t = 0 → v.abs t ≤ exp (kap v b + n * lam v z)
  near {v : AlgebraicPrime} {Δ : ℝ} {z z' : Fin e → Qbar} {t} : v.p.Prime → ¬ v.p ∣ b → 0 < Δ → Close v Δ z z' → v.abs t ≤ 1 →
    v.abs ((spec z P).eval t) ≤ exp (-Δ) → ∃ t', (spec z' P).eval t' = 0 ∧ v.abs (t - t') ≤ exp (-(Δ / n))

theorem eqn_of {P : (MvPolynomial (Fin e) ℤ)[X]} {c : ℤ} (hc : c ≠ 0) (hn : n ≠ 0) (hB : B ≠ 0)
    (lead : P.leadingCoeff = c) (deg : P.natDegree ≤ n)
    (co : ∀ (v : AlgebraicPrime) z j, v.abs ((spec z P).coeff j) ≤ exp (kap v B + n * lam v z)) : Eqn P n (c.natAbs * n * B) := by
  have top (z) : (spec z P).coeff P.natDegree = c := by simp [lead]
  have dg (z) : (spec z P).natDegree = P.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero natDegree_map_le (by rw [top]; simpa)
  have ld (z) : (spec z P).leadingCoeff = c := by rw [leadingCoeff, dg, top]
  have ne (z) : spec z P ≠ 0 := fun h => hc (by simpa [h] using (ld z).symm)
  refine ⟨fun z => ?_, fun v z t h => ?_, fun {v Δ z z' t} hv hb hΔ cl ht h => ?_⟩
  · classical
    exact ⟨(spec z P).roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((dg z).trans_le deg)),
      fun t h => by simp [ne, h]⟩
  · rcases le_or_gt (v.abs t) 1 with le | lt
    · exact le.trans (one_le_exp (by have := kap_nonneg v (c.natAbs * n * B); have := lam_nonneg v z; positivity))
    rw [eval_eq_sum_range, dg, sum_range_succ, top] at h
    have key := abs_comb_le (v := v) (B := n) (s := range P.natDegree) (c := fun _ => 1)
      (t := fun j => (spec z P).coeff j * t ^ j * t) (M := exp (kap v B + n * lam v z) * v.abs t ^ P.natDegree)
      (by positivity) (by simpa) fun j hj => by
        rw [mul_assoc, ← pow_succ, map_mul, map_pow]
        exact mul_le_mul (co ..) (pow_le_pow_right₀ lt.le (Finset.mem_range.1 hj)) (by positivity) (by positivity)
    simp only [Int.cast_one, one_mul] at key
    rw [← sum_mul, eq_neg_of_add_eq_zero_left h, map_mul, map_neg_eq_map, map_mul, map_pow] at key
    have hk : 1 ≤ exp (kap v c.natAbs) * v.abs c := by
      have : v.abs (c.natAbs : ℕ) = v.abs c := by
        rcases Int.natAbs_eq c with h | h <;> conv_rhs => rw [h]
        all_goals simp only [Int.cast_neg, Int.cast_natCast, map_neg_eq_map]
      rw [kap, this]
      nth_rw 2 [← exp_log (v.abs.pos (x := (c : Qbar)) (by simpa))]
      rw [← exp_add]
      exact one_le_exp (by linarith [neg_le_abs (log (v.abs c))])
    have k2 : v.abs c * v.abs t ≤ exp (kap v n) * exp (kap v B + n * lam v z) :=
      le_of_mul_le_mul_right (a := v.abs t ^ P.natDegree) (by linarith) (by positivity)
    calc _ ≤ exp (kap v c.natAbs) * (v.abs c * v.abs t) := by nlinarith
      _ ≤ exp (kap v c.natAbs) * (exp (kap v n) * exp (kap v B + n * lam v z)) := by gcongr
      _ = _ := by rw [kap_mul (by positivity) hB, kap_mul (by positivity) hn]; simp only [exp_add]; ring
  · have one : v.abs c = 1 := AlgebraicPrime.abs_intCast_eq_one hv fun d => hb (((Int.natCast_dvd.1 d).mul_right _).mul_right _)
    have sm : v.abs ((spec z' P).eval t) ≤ exp (-Δ) := by
      have : v.abs ((spec z P).eval t - (spec z' P).eval t) ≤ exp (-Δ) := by
        rw [eval_eq_sum_range, eval_eq_sum_range, dg, dg, ← sum_sub_distrib]
        refine abs_sum_le hv (exp_nonneg _) fun j _ => ?_
        rw [← sub_mul, mul_comm, coeff_spec, coeff_spec]
        exact abs_mul_le (by rw [map_pow]; exact pow_le_one₀ (v.abs.nonneg _) ht) (abs_aeval_sub_le hv cl _)
      simpa using (AlgebraicPrime.abs_sub_le_max hv _ _).trans (max_le h this)
    by_contra! far
    rw [(IsAlgClosed.splits (spec z' P)).eval_eq_prod_roots, ld, map_mul, one, one_mul, map_multiset_prod,
      Multiset.map_map] at sm
    have card : (spec z' P).roots.card ≤ n := (card_roots' _).trans ((dg z').trans_le deg)
    by_cases em : (spec z' P).roots = 0
    · simp [em] at sm; linarith
    have := (Multiset.prod_map_lt_prod_map em (fun _ => exp (-(Δ / n))) _ (fun _ _ => exp_pos _)
      fun r hr => far r ((mem_roots (ne z')).1 hr)).trans_le sm
    rw [Multiset.map_const', Multiset.prod_replicate] at this
    have := (pow_le_pow_of_le_one (exp_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) card).trans_lt this
    rw [← exp_nat_mul, mul_neg, mul_div_cancel₀ _ (by simpa)] at this
    exact this.false

theorem Eqn.mono {P : (MvPolynomial (Fin e) ℤ)[X]} {n' b'} (h : Eqn P n b) (hn : n ≠ 0) (le : n ≤ n') (hb : b' ≠ 0)
    (d : b ∣ b') : Eqn P n' b' where
  existsFinsetRootsCardLe z := (h.existsFinsetRootsCardLe z).imp fun _ => .imp_left (·.trans le)
  size v z t r := (h.size v r).trans (by have := lam_nonneg v z; have := kap_mono (v := v) hb d; gcongr)
  near hv nd hΔ c ht s := (h.near hv (fun k => nd (k.trans d)) hΔ c ht s).imp fun _ => .imp_right (·.trans (by gcongr))

theorem exists_eqn {P : (MvPolynomial (Fin e) ℤ)[X]} {c : ℤ} (hc : c ≠ 0) (lead : P.leadingCoeff = c) :
    ∃ n ≠ 0, ∃ b ≠ 0, Eqn P n b := by
  let s (j) := (P.coeff j).totalDegree + l1 (P.coeff j)
  have le (j) : s j ≤ P.support.sup s := by
    by_cases h : j ∈ P.support
    · exact le_sup h
    · simp [s, notMem_support_iff.1 h, l1]
  let n := P.support.sup s + P.natDegree + 1
  exact ⟨n, by omega, _, by positivity, eqn_of (B := n) hc (by omega) (by omega) lead (by omega) fun v z j => by
    have : (P.coeff j).totalDegree + l1 (P.coeff j) ≤ _ := le j
    rw [coeff_spec]; exact abs_aeval_le (by omega) (by omega)⟩

variable {m : ℕ}

def zs (R : Set (MvPolynomial (Fin m) ℤ)) : Set (Fin m → Qbar) := {x | ∀ f ∈ R, MvPolynomial.aeval x f = 0}

def proj (ξ : Fin e → MvPolynomial (Fin m) ℤ) (x : Fin m → Qbar) : Fin e → Qbar := fun k => MvPolynomial.aeval x (ξ k)

structure Cover (R : Set (MvPolynomial (Fin m) ℤ)) (ξ : Fin e → MvPolynomial (Fin m) ℤ) (n b : ℕ) : Prop where
  n_ne : n ≠ 0
  b_ne : b ≠ 0
  existsFinsetFibreCardLe (z : Fin e → Qbar) : ∃ s : Finset _, s.card ≤ n ∧ ∀ x ∈ zs R, proj ξ x = z → x ∈ s
  size (v : AlgebraicPrime) {x : Fin m → Qbar} (k) : x ∈ zs R → v.abs (x k) ≤ exp (kap v b + n * lam v (proj ξ x))
  near {v : AlgebraicPrime} {Δ : ℝ} {x : Fin m → Qbar} {z : Fin e → Qbar} : v.p.Prime → ¬ v.p ∣ b → 0 < Δ → (∀ k, v.abs (x k) ≤ 1) →
    (∀ f ∈ R, v.abs (MvPolynomial.aeval x f) ≤ exp (-Δ)) → Close v Δ (proj ξ x) z →
    ∃ x' ∈ zs R, proj ξ x' = z ∧ Close v (Δ / n) x x'

end ShtukaTheory.Gluing.Points
