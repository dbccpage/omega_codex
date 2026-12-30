import Mathlib

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective.SizeClosure
open Finset
open scoped Nat

def pw (x : ℕ) : ℕ := (x + 2) ^ (x + 2)
theorem pow_le {a b x : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) : a ^ b ≤ pw x :=
  (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)
theorem pw_mono : Monotone pw := fun _ _ h => pow_le (by omega) (by omega)
theorem sq_le (x : ℕ) : (x + 2) * (x + 2) ≤ pw x := (sq _).symm.trans_le (pow_le le_rfl (by omega))
theorem mul_le {a b x : ℕ} (ha : a ≤ x) (hb : b ≤ x) : a * b ≤ pw x := (Nat.mul_le_mul (by omega) (by omega)).trans (sq_le x)
theorem self_le_pw (x : ℕ) : x ≤ pw x := by nlinarith [sq_le x]
theorem fac_le (x : ℕ) : x ! ≤ pw x := (Nat.factorial_le_pow x).trans (pow_le (by omega) (by omega))
theorem self_le_iterate_pw (k x : ℕ) : x ≤ pw^[k] x := Function.id_le_iterate_of_id_le self_le_pw k x
theorem iterate_pw_mono {k l : ℕ} (h : k ≤ l) (x : ℕ) : pw^[k] x ≤ pw^[l] x := Function.monotone_iterate_of_id_le self_le_pw h x
theorem pw_le_ackermann_three (x : ℕ) : pw x ≤ ack 3 (ack 3 x) := by
  have a : (x + 2) * (x + 2) + 2 ≤ 2 ^ (x + 3) := by
    induction x with
    | zero => norm_num
    | succ n h => rw [show n + 1 + 3 = n + 3 + 1 from rfl, pow_succ]; nlinarith
  have b : pw x ≤ 2 ^ ((x + 2) * (x + 2)) := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans (pow_mul _ _ _).ge
  have c := Nat.pow_le_pow_right two_pos a
  have d : 0 < 2 ^ ((x + 2) * (x + 2)) := by positivity
  rw [ack_three, ack_three, Nat.sub_add_cancel (by nlinarith)]
  rw [pow_add] at c; omega
theorem ack_succ_add_eq_iterate (m n k : ℕ) : ack (m + 1) (n + k) = (ack m)^[k] (ack (m + 1) n) := by
  induction k with
  | zero => rfl
  | succ k h => rw [← add_assoc, ack_succ_succ, h, Function.iterate_succ_apply']
theorem iterate_ack_le_ack_succ (m : ℕ) {k R : ℕ} (h : 2 * k ≤ R) : (ack (m + 1))^[k] R ≤ ack (m + 2) R := by
  have := ack_succ_add_eq_iterate (m + 1) (R - k) k
  rw [Nat.sub_add_cancel (by omega)] at this
  refine ((ack_mono_right _).iterate k (le_trans ?_ (ack_le_ack (m₁ := 2) (by omega) le_rfl))).trans this.ge
  rw [ack_two]; omega
theorem iterate_pw_le_iterate_ack_three (k R : ℕ) : pw^[k] R ≤ (ack 3)^[2 * k] R :=
  (pw_mono.iterate_le_of_le (g := (ack 3)^[2]) pw_le_ackermann_three k R).trans (congrFun (Function.iterate_mul _ 2 k) R).ge
theorem iterate_pw_le_ack_four {k R : ℕ} (h : 4 * k ≤ R) : pw^[k] R ≤ ack 4 R := (iterate_pw_le_iterate_ack_three k R).trans (iterate_ack_le_ack_succ 2 (by omega))
theorem loop_le (m k R : ℕ) : (ack m)^[k] R ≤ ack (m + 1) (R + k) :=
  ((ack_mono_right m).iterate k (lt_ack_right _ R).le).trans (ack_succ_add_eq_iterate m R k).ge
theorem iterate_pw_le_ack_four_add (k R : ℕ) : pw^[k] R ≤ ack 4 (R + 2 * k) := (iterate_pw_le_iterate_ack_three k R).trans (loop_le 3 _ R)

def SmallElementCondition {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def SmallMvPolynomialCondition {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, SmallElementCondition R (P.coeff m)

section
open Polynomial
variable {K ι α : Type} [CommRing K] [Fintype ι] {v : ι → K} {B B' R R' : ℕ} {x y z : K}
theorem SmallElementCondition.mono (h : SmallElementCondition R z) (l : R ≤ R') : SmallElementCondition R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem smallAlgebraic_intCast {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : SmallElementCondition R (c : K) :=
  ⟨X - C c, X_sub_C_ne_zero c, (natDegree_X_sub_C c).trans_le p, fun i => by
    rcases i with _ | _ | i <;> simp [coeff_X, coeff_C, h, p, -eq_intCast], by simp⟩
theorem smallAlgebraic_zero (p : 1 ≤ R) : SmallElementCondition R (0 : K) := by simpa using smallAlgebraic_intCast (K := K) (c := 0) (by simp) p
theorem SmallElementCondition.pos (h : SmallElementCondition R z) : 1 ≤ R := by
  obtain ⟨P, a, -, c, -⟩ := h
  exact_mod_cast (Int.one_le_abs (leadingCoeff_ne_zero.2 a)).trans (c _)

variable (v B x z) in
def L : Prop := ∃ m : ι → ℤ, ∑ i, (m i).natAbs ≤ B ∧ x = ∑ i, m i * v i
variable (v B z) in
def SmallAlgebraicClosureOps : Prop := ∀ i, L v B (z * v i)
theorem L.mono (h : L v B x) (l : B ≤ B') : L v B' x := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem L.add (h : L v B x) (h' : L v B' y) : L v (B + B') (x + y) :=
  let ⟨m, a, b⟩ := h; let ⟨m', a', b'⟩ := h'
  ⟨m + m', (sum_le_sum fun _ _ => Int.natAbs_add_le _ _).trans (sum_add_distrib.trans_le (add_le_add a a')), by
    simp [b, b', add_mul, sum_add_distrib]⟩
theorem L.small_bound_int_mul (c : ℤ) (h : L v B x) : L v (c.natAbs * B) (c * x) :=
  let ⟨m, a, b⟩ := h
  ⟨fun i => c * m i, by simpa only [Int.natAbs_mul, ← mul_sum] using Nat.mul_le_mul_left _ a, by simp [b, mul_sum, mul_assoc]⟩
theorem L.base (i : ι) : L v 1 (v i) := by
  classical
  exact ⟨fun j => if j = i then 1 else 0, by simp [apply_ite Int.natAbs], by simp⟩
theorem L.sum {s : Finset α} {b : α → ℕ} {f : α → K} (h : ∀ a ∈ s, L v (b a) (f a)) : L v (∑ a ∈ s, b a) (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a s n ih => rw [sum_cons, sum_cons]; exact (h a (mem_cons_self ..)).add (ih fun b m => h b (mem_cons_of_mem m))
theorem L.app {κ : Type} [Fintype κ] {w : κ → K} (h : L v B' x) (o : ∀ i, L w B (z * v i)) : L w (B' * B) (z * x) := by
  obtain ⟨m, a, rfl⟩ := h
  have := L.sum fun i (_ : i ∈ univ) => (o i).small_bound_int_mul (m i)
  rw [← sum_mul] at this
  simpa only [mul_sum, mul_left_comm z] using this.mono (Nat.mul_le_mul_right _ a)
theorem SmallAlgebraicClosureOps.prod {s : Finset α} {f : α → K} (h : ∀ a ∈ s, SmallAlgebraicClosureOps v B (f a)) : SmallAlgebraicClosureOps v (B ^ s.card) (∏ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact fun i => by simpa using L.base i
  | cons a s n ih =>
    intro i
    rw [prod_cons, card_cons, pow_succ, mul_assoc]
    exact (ih (fun b m => h b (mem_cons_of_mem m)) i).app (h a (mem_cons_self ..))

attribute [local instance] Matrix.seminormedAddCommGroup in
theorem SmallAlgebraicClosureOps.sm {d : ℕ} (o : SmallAlgebraicClosureOps v B (d * z)) {i₀ : ι} (e : v i₀ = 1) (d0 : 0 < d) (hd : d ≤ B) (hc : Fintype.card ι ≤ B) :
    SmallElementCondition (pw (pw B)) z := by
  have n0 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  choose m m1 m2 using fun j : Fin (2 * Fintype.card ι) => SmallAlgebraicClosureOps.prod (s := range j) (fun _ _ => o) i₀
  simp only [prod_const, card_range, e, mul_one] at m1 m2
  obtain ⟨t, t0, k, b⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le (Matrix.of fun i j => m j i) (by simp; omega) n0
  have p : ∀ j : Fin (2 * Fintype.card ι), B ^ j.1 ≤ B ^ (2 * B) := fun j => Nat.pow_le_pow_right (by omega) (by omega)
  have n : ‖(Matrix.of fun i j => m j i)‖ ≤ (B ^ (2 * B) : ℕ) := (Matrix.norm_le_iff (by positivity)).2 fun i j => by
    have := ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (m1 j)).trans (p j)
    rw [Matrix.of_apply, Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this
  have b' : ∀ j, (t j).natAbs ≤ 2 * B * B ^ (2 * B) := fun j => by
    have := (norm_le_pi_norm t j).trans b
    rw [Fintype.card_fin, show ((2 * Fintype.card ι : ℕ) : ℝ) - Fintype.card ι = Fintype.card ι by push_cast; ring,
      div_self (by positivity), Real.rpow_one, Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs] at this
    have q : (1 : ℝ) ≤ (B ^ (2 * B) : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this.trans (mul_le_mul (Nat.cast_le.2 (Nat.mul_le_mul_left 2 hc)) (max_le q n) (by positivity) (by positivity))
  have s := sq_le B
  have co : ∀ j : Fin (2 * Fintype.card ι), (∑ j, monomial j.1 (t j * d ^ j.1)).coeff j = t j * d ^ j.1 := fun j => by
    simp [coeff_monomial, Fin.val_inj]
  have dg : (∑ j, monomial j.1 (t j * d ^ j.1)).degree < (2 * Fintype.card ι : ℕ) := by
    simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j => t j * d ^ j.1
  refine ⟨∑ j, monomial j.1 (t j * d ^ j.1), fun z => t0 (funext fun j => ?_),
    (natDegree_le_of_degree_le dg.le).trans (le_trans (by nlinarith) (self_le_pw _)), fun i => ?_, ?_⟩
  · simpa [z, d0.ne'] using co j
  · by_cases l : i < 2 * Fintype.card ι
    · rw [show i = (⟨i, l⟩ : Fin _).1 from rfl, co, ← Nat.cast_pow, abs_mul, Nat.abs_cast, ← Int.natCast_natAbs, ← Nat.cast_mul, Nat.cast_le]
      refine (Nat.mul_le_mul (b' _) ((Nat.pow_le_pow_left hd _).trans (p _))).trans
        (le_trans ?_ (pow_le (a := 2 * B) (b := 4 * B + 1) (by nlinarith) (by nlinarith)))
      rw [mul_assoc, ← pow_add, pow_succ', show 2 * B + 2 * B = 4 * B by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    · rw [coeff_eq_zero_of_degree_lt (dg.trans_le (Nat.cast_le.2 (not_lt.1 l)))]; simp
  · have : ∀ i, ∑ j, (t j : K) * m j i = 0 := fun i => by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrArg (Int.cast : ℤ → K) (congrFun k i)
    simp only [map_sum, aeval_monomial, map_mul, map_pow, map_natCast, eq_intCast, mul_assoc, ← mul_pow, m2, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by simp only [← mul_assoc, ← sum_mul, this, zero_mul]

variable (R) in
def exponentIndexedValue [DecidableEq ι] (c : ι → K) (e : ι → Fin (R + 1)) : K := ∏ k, c k ^ (e k).1
theorem joint [DecidableEq ι] {c : ι → K} {k : ι} (h : SmallElementCondition R (c k)) : SmallAlgebraicClosureOps (exponentIndexedValue R c) (pw R) (R ! * c k) := fun e => by
  have u : ∀ i ≤ R, L (exponentIndexedValue R c) 1 (c k ^ i * ∏ j ∈ univ.erase k, c j ^ (e j).1) := fun i l => by
    convert L.base (v := exponentIndexedValue R c) (Function.update e k ⟨i, by omega⟩) using 1
    rw [exponentIndexedValue, ← mul_prod_erase _ _ (mem_univ k), Function.update_self]
    exact congrArg _ (prod_congr rfl fun j m => by rw [Function.update_of_ne (ne_of_mem_erase m)])
  rw [show exponentIndexedValue R c e = _ from (mul_prod_erase _ _ (mem_univ k)).symm, mul_assoc, ← mul_assoc (c k), ← pow_succ']
  rcases (Nat.lt_succ_iff.1 (e k).2).lt_or_eq with l | l
  · simpa using ((u _ l).small_bound_int_mul R !).mono (by simpa using fac_le R)
  obtain ⟨P, p0, dg, co, ev⟩ := h
  have co' : ∀ i, (P.coeff i).natAbs ≤ R := fun i => by have := co i; rwa [← Int.natCast_natAbs, Nat.cast_le] at this
  obtain ⟨q, hq⟩ : P.leadingCoeff ∣ R ! :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 p0)) (co' _))
  have q1 : q.natAbs ≤ R ^ R :=
    (Nat.le_of_dvd R.factorial_pos (Int.dvd_natCast.1 (Dvd.intro_left _ hq.symm))).trans (Nat.factorial_le_pow R)
  have := (L.sum fun i (m : i ∈ range P.natDegree) => (u (i + (R + 1 - P.natDegree)) (by rw [mem_range] at m; omega)).small_bound_int_mul
    (-q * P.coeff i)).mono (B' := pw R) ((sum_le_card_nsmul _ _ (R ^ R * R) fun i _ => by
      simpa [Int.natAbs_mul] using Nat.mul_le_mul q1 (co' i)).trans (by
        rw [card_range, smul_eq_mul, ← pow_succ]
        exact (Nat.mul_le_mul_right _ dg).trans ((pow_succ' _ _).ge.trans (pow_le (by omega) le_rfl))))
  convert this using 1
  rw [aeval_eq_sum_range, sum_range_succ, add_eq_zero_iff_neg_eq] at ev
  have e : (R ! : K) = P.coeff P.natDegree * q := by exact_mod_cast congrArg (Int.cast : ℤ → K) hq
  simp only [zsmul_eq_mul] at ev
  rw [l, e, ← pow_mul_pow_sub (c k) (dg.trans R.le_succ)]
  simp only [pow_add, Int.cast_mul, Int.cast_neg, mul_assoc, ← mul_sum]
  simp only [← mul_assoc, ← sum_mul]
  rw [mul_right_comm _ (q : K), ← ev]; ring
theorem jv0 [DecidableEq ι] (c : ι → K) : exponentIndexedValue R c 0 = 1 := by simp [exponentIndexedValue]
theorem card_fun_fin_succ_le [DecidableEq ι] (h : Fintype.card ι ≤ R) : Fintype.card (ι → Fin (R + 1)) ≤ pw R := by
  rw [Fintype.card_fun, Fintype.card_fin]; exact pow_le (by omega) (by omega)
theorem smallAlgebraic_sum {s : Finset α} {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, SmallElementCondition R (f a)) : SmallElementCondition (pw^[4] R) (∑ a ∈ s, f a) := by
  classical
  refine SmallAlgebraicClosureOps.sm (B := pw (pw R)) (v := exponentIndexedValue R fun a : s => f a) (fun e => ?_) (jv0 _) R.factorial_pos ((fac_le R).trans (self_le_pw _))
    ((card_fun_fin_succ_le (by simpa using c)).trans (self_le_pw _))
  rw [← sum_coe_sort, mul_sum, sum_mul]
  exact (L.sum fun (a : s) _ => joint (c := fun a : s => f a) (h a.1 a.2) e).mono (by simpa using mul_le (c.trans (self_le_pw R)) le_rfl)
theorem smallAlgebraic_prod {s : Finset α} {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, SmallElementCondition R (f a)) : SmallElementCondition (pw^[4] R) (∏ a ∈ s, f a) := by
  classical
  have := self_le_pw R
  have := fac_le R
  refine SmallAlgebraicClosureOps.sm (B := pw (pw R)) (d := R ! ^ s.card) (v := exponentIndexedValue R fun a : s => f a) (fun e => ?_) (jv0 _) (by positivity)
    (pow_le (by omega) (by omega)) ((card_fun_fin_succ_le (by simpa using c)).trans (self_le_pw _))
  rw [Nat.cast_pow, ← prod_const, ← prod_mul_distrib, ← prod_coe_sort]
  exact (SmallAlgebraicClosureOps.prod (fun a _ => joint (h a.1 a.2)) e).mono (pow_le (by omega) (by simp; omega))
theorem SmallElementCondition.add (h : SmallElementCondition R x) (h' : SmallElementCondition R y) (l : 2 ≤ R) : SmallElementCondition (pw^[4] R) (x + y) := by
  simpa using smallAlgebraic_sum (s := univ) (f := ![x, y]) l fun a _ => by fin_cases a <;> assumption
theorem SmallElementCondition.mul (h : SmallElementCondition R x) (h' : SmallElementCondition R y) (l : 2 ≤ R) : SmallElementCondition (pw^[4] R) (x * y) := by
  simpa using smallAlgebraic_prod (s := univ) (f := ![x, y]) l fun a _ => by fin_cases a <;> assumption
theorem smallAlgebraic_of_monic_relation {n : ℕ} {c : Fin (n + 1) → K} (l : n + 1 ≤ R) (h : ∀ i, SmallElementCondition R (c i)) (e : z ^ (n + 1) = -∑ i, c i * z ^ i.1) :
    SmallElementCondition (pw^[4] R) z := by
  let w : (Fin (n + 1) → Fin (R + 1)) × Fin (n + 1) → K := fun a => z ^ a.2.1 * exponentIndexedValue R c a.1
  have l' := l.trans (self_le_pw R)
  refine SmallAlgebraicClosureOps.sm (B := pw (pw R)) (v := w) (i₀ := 0) (fun ⟨a, j⟩ => ?_) (by simp [w, jv0]) R.factorial_pos
    ((fac_le R).trans (self_le_pw _)) ((Fintype.card_prod _ _).trans_le (mul_le (card_fun_fin_succ_le (by simpa using l)) (by simpa using l')))
  show L w _ (_ * (_ * _))
  rw [mul_assoc, ← mul_assoc z, ← pow_succ']
  rcases (Nat.lt_succ_iff.1 j.2).lt_or_eq with k | k
  · simpa using ((L.base (v := w) (a, ⟨j + 1, by omega⟩)).small_bound_int_mul R !).mono (by simpa using (fac_le R).trans (self_le_pw _))
  · convert ((L.sum fun i (_ : i ∈ univ) => (joint (h i) a).app (z := z ^ i.1) fun b => L.base (v := w) (b, i)).small_bound_int_mul (-1)).mono
      (B' := pw (pw R)) (by simpa using mul_le l' le_rfl) using 1
    simp only [k, e, Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_neg, sum_mul, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
end

section
open Polynomial
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem SmallElementCondition.inv (h : SmallElementCondition R z) : SmallElementCondition R z⁻¹ := by
  by_cases z0 : z = 0
  · rwa [z0, inv_zero, ← z0]
  obtain ⟨P, a, b, c, d⟩ := h
  let _ := invertibleOfNonzero z0
  exact ⟨P.reverse, mt reverse_eq_zero.1 a, P.reverse_natDegree_le.trans b, fun i => (coeff_reverse P i).symm ▸ c _,
    (eval₂_reverse_eq_zero_iff _ z P).2 d⟩
theorem smallAlgebraic_of_root {p : K[X]} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, SmallElementCondition R (p.coeff i)) (e : p.eval z = 0) :
    SmallElementCondition (pw^[8] R) z := by
  have lc : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.2 p0
  rw [eval_eq_sum_range, sum_range_succ] at e
  generalize p.natDegree = n at *
  rcases n with _ | n
  · simp [lc] at e
  refine smallAlgebraic_of_monic_relation (R := pw^[4] R) (c := fun i => (p.coeff (n + 1))⁻¹ * p.coeff i) (d.trans (self_le_iterate_pw _ _))
    (fun i => (h _).inv.mul (h _) l) ?_
  simp only [mul_assoc, ← mul_sum]
  rw [← sum_range fun i => p.coeff i * z ^ i, eq_neg_of_add_eq_zero_left e, mul_neg, neg_neg, inv_mul_cancel_left₀ lc]
end

section
open MvPolynomial
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {P Q : MvPolynomial σ K}
theorem SmallMvPolynomialCondition.mono (h : SmallMvPolynomialCondition R P) (l : R ≤ R') : SmallMvPolynomialCondition R' P := ⟨h.1.trans l, fun m => (h.2 m).mono l⟩
theorem smallAlgebraic_coeff_monomial {c : K} (h : SmallElementCondition R c) (m m' : σ →₀ ℕ) : SmallElementCondition R ((monomial m c).coeff m') := by
  classical
  rw [coeff_monomial]; split_ifs; exacts [h, smallAlgebraic_zero h.pos]
theorem smallPolynomial_C {c : K} (h : SmallElementCondition R c) : SmallMvPolynomialCondition R (C c : MvPolynomial σ K) := ⟨by simp, smallAlgebraic_coeff_monomial h _⟩
theorem smallPolynomial_X (l : 1 ≤ R) (i : σ) : SmallMvPolynomialCondition R (X i : MvPolynomial σ K) :=
  ⟨(totalDegree_monomial_le _ _).trans (by simpa using l), smallAlgebraic_coeff_monomial (by simpa using smallAlgebraic_intCast (K := K) (c := 1) (by simpa using l) l) _⟩
theorem smallPolynomial_sum {s : Finset α} {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, SmallMvPolynomialCondition R (f a)) : SmallMvPolynomialCondition (pw^[4] R) (∑ a ∈ s, f a) :=
  ⟨(totalDegree_finsetSum_le fun a m => (h a m).1).trans (self_le_iterate_pw _ _), fun m => by
    rw [coeff_sum]; exact smallAlgebraic_sum c fun a k => (h a k).2 m⟩
theorem mon_le (h : P.totalDegree ≤ R) {m : σ →₀ ℕ} (k : m ∈ P.support) (i : σ) : m i ≤ R :=
  ((monomial_le_degreeOf i k).trans (degreeOf_le_totalDegree P i)).trans h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem card_supp (h : P.totalDegree ≤ R) : P.support.card ≤ pw R := by
  classical
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ => range (R + 1)) (fun m : σ →₀ ℕ => ⇑m)
    (fun m k => by simpa [Nat.lt_succ_iff] using mon_le h k) DFunLike.coe_injective.injOn).trans ?_
  simpa using pow_le (a := R + 1) (b := Fintype.card σ) (x := R) (by omega) (by omega)
theorem smallPolynomial_prod {s : Finset α} {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, SmallMvPolynomialCondition R (f a)) :
    SmallMvPolynomialCondition (pw^[8] R) (∏ a ∈ s, f a) := by
  classical
  have := self_le_pw R
  refine ⟨((totalDegree_finsetProd _ _).trans (sum_le_card_nsmul _ _ R fun a m => (h a m).1)).trans
    ((mul_le c le_rfl).trans (iterate_pw_mono (k := 1) (by omega) R)), fun m => ?_⟩
  rw [← prod_coe_sort, prod_congr rfl fun (a : s) _ => (f a).as_sum, prod_univ_sum, coeff_sum]
  refine smallAlgebraic_sum (R := pw^[4] R) (le_trans ?_ (iterate_pw_mono (k := 2) (by omega) R)) fun g _ => ?_
  · rw [Fintype.card_piFinset]
    exact (prod_le_pow_card _ _ (pw R) fun a _ => card_supp n (h a.1 a.2).1).trans (pow_le (x := pw R) (by omega) (by simp; omega))
  · rw [← monomial_sum_prod]
    exact smallAlgebraic_coeff_monomial (smallAlgebraic_prod (by simpa using c) fun a _ => (h a.1 a.2).2 _) _ _
theorem SmallMvPolynomialCondition.mul (h : SmallMvPolynomialCondition R P) (h' : SmallMvPolynomialCondition R Q) (l : 2 ≤ R) : SmallMvPolynomialCondition (pw^[8] R) (P * Q) := by
  simpa using smallPolynomial_prod n (s := univ) (f := ![P, Q]) l fun a _ => by fin_cases a <;> assumption
theorem smallPolynomial_bind [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, SmallMvPolynomialCondition R (f i)) (t : SmallMvPolynomialCondition R T) : SmallMvPolynomialCondition (pw^[28] R) (bind₁ f T) := by
  rw [T.as_sum, map_sum]
  refine smallPolynomial_sum (R := pw^[24] R) ((card_supp n' t.1).trans (iterate_pw_mono (k := 1) (by omega) R)) fun d m => ?_
  rw [bind₁_monomial]
  refine SmallMvPolynomialCondition.mul (R := pw^[16] R) (n.trans (self_le_iterate_pw _ _)) (smallPolynomial_C ((t.2 d).mono (self_le_iterate_pw _ _))) (smallPolynomial_prod (R := pw^[8] R) (n.trans (self_le_iterate_pw _ _))
    (((card_le_univ _).trans n').trans (self_le_iterate_pw _ _)) fun i _ => ?_) (l.trans (self_le_iterate_pw _ _))
  simpa only [prod_const, card_range] using smallPolynomial_prod n (s := range (d i)) (by simpa using mon_le t.1 m i) fun _ _ => h i
end

end ShimuraEffective.SizeClosure
