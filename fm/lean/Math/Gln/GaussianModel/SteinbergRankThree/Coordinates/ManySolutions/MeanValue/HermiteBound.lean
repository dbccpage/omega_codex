import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace SteinbergRankThree.Coordinates.Many.Mean
open Polynomial Finset

variable {F ι : Type} [NormedField F] {a b : F} {ρ r c c' : ℝ} {n : ℕ} {f g : F[X]}

def Jet (a : F) (ρ : ℝ) (n : ℕ) (c : ℝ) (f : F[X]) : Prop := ∀ d < n, ‖(taylor a f).coeff d‖ * ρ ^ d ≤ c

def Flat (a : F) (ρ : ℝ) (f : F[X]) : Prop := ∀ b, f.eval b = 0 → ρ < ‖a - b‖

theorem Flat.of_dvd (h : Flat a ρ f) (d : g ∣ f) : Flat a ρ g := fun b e => h b (eval_eq_zero_of_dvd_of_eval_eq_zero d e)
theorem Flat.mono (h : Flat a ρ f) (l : r ≤ ρ) : Flat a r f := fun b e => l.trans_lt (h b e)
theorem Flat.mul (h : Flat a ρ f) (k : Flat a ρ g) : Flat a ρ (f * g) := fun b e => (mul_eq_zero.1 (eval_mul.symm.trans e)).elim (h b) (k b)
theorem Flat.pow (h : Flat a ρ f) (n : ℕ) : Flat a ρ (f ^ n) := fun b e => h b (eq_zero_of_pow_eq_zero ((eval_pow n).symm.trans e))
theorem Flat.prod {s : Finset ι} {f : ι → F[X]} (h : ∀ i ∈ s, Flat a ρ (f i)) : Flat a ρ (∏ i ∈ s, f i) :=
  prod_induction _ _ (fun _ _ => .mul) (fun _ => by simp) h
theorem flat_X_sub_C : Flat a ρ (X - C b) ↔ ρ < ‖a - b‖ := by simp [Flat, sub_eq_zero]
theorem flat_X : Flat a ρ X ↔ ρ < ‖a‖ := by simp [Flat]
theorem Flat.ne_zero (h : Flat a ρ f) (p : 0 < ρ) : f.eval a ≠ 0 := fun e => p.not_gt (by simpa using h a e)

theorem Jet.mono (h : Jet a ρ n c f) (l : c ≤ c') : Jet a ρ n c' f := fun d k => (h d k).trans l

theorem jet_C (b : F) : Jet a ρ n ‖b‖ (C b) := by rintro (_ | d) _ <;> simp

theorem jet_of_dvd (p : 0 ≤ c) (h : (X - C a) ^ n ∣ f) : Jet a ρ n c f := fun d l => by
  obtain ⟨g, rfl⟩ := h
  simpa [coeff_X_pow_mul', l.not_ge]

@[elab_as_elim] theorem root_induction [IsAlgClosed F] {P : F[X] → Prop} (f : F[X]) (const : ∀ c, P (C c))
    (step : ∀ g b, P g → P (g * (X - C b))) : P f := by
  obtain ⟨s, e⟩ := splits_iff_exists_multiset.1 (IsAlgClosed.splits f)
  rw [e]; clear e
  induction s using Multiset.induction with
  | empty => simpa using const _
  | cons b s h => rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - _), ← mul_assoc]; exact step _ _ h

variable [IsUltrametricDist F]

theorem add_le (h : ‖a‖ ≤ c) (k : ‖b‖ ≤ c) : ‖a + b‖ ≤ c := (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)
theorem sub_le (h : ‖a‖ ≤ c) (k : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := sub_eq_add_neg a b ▸ add_le h (by simpa)
theorem norm_eq_of_lt (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne

theorem add_mul_le (p : 0 < r) (h : ‖a‖ * r ≤ c) (k : ‖b‖ * r ≤ c) : ‖a + b‖ * r ≤ c := by
  rw [← le_div_iff₀ p] at *; exact add_le h k

theorem Jet.add (p : 0 < ρ) (h : Jet a ρ n c f) (k : Jet a ρ n c g) : Jet a ρ n c (f + g) := fun d l => by
  simpa using add_mul_le (pow_pos p d) (h d l) (k d l)

theorem Jet.sum {s : Finset ι} {f : ι → F[X]} (p : 0 < ρ) (q : 0 ≤ c) (h : ∀ i ∈ s, Jet a ρ n c (f i)) : Jet a ρ n c (∑ i ∈ s, f i) :=
  sum_induction _ _ (fun _ _ => .add p) (jet_of_dvd q (dvd_zero _)) h

theorem jet_mul_X_sub_C (p : 0 < ρ) (l : ρ < ‖a - b‖) : Jet a ρ n (c * ‖a - b‖) (f * (X - C b)) ↔ Jet a ρ n c f := by
  have e : taylor a (f * (X - C b)) = taylor a f * X + taylor a f * C (a - b) := by simp; ring
  have q := p.trans l
  simp only [Jet, e, coeff_add, coeff_mul_C]
  generalize taylor a f = g
  have A (d) : ‖g.coeff d * (a - b)‖ * ρ ^ d ≤ c * ‖a - b‖ ↔ ‖g.coeff d‖ * ρ ^ d ≤ c := by
    rw [norm_mul, mul_right_comm, mul_le_mul_iff_left₀ q]
  have B {d} (h : ‖g.coeff d‖ * ρ ^ d ≤ c) : ‖(g * X).coeff (d + 1)‖ * ρ ^ (d + 1) ≤ c * ‖a - b‖ := by
    grw [coeff_mul_X, pow_succ, ← mul_assoc, ← h]; gcongr
  refine ⟨fun h d k => ?_, fun h d k => ?_⟩
  · induction d with
    | zero => exact (A 0).1 (by simpa using h 0 k)
    | succ d i =>
      have := add_mul_le (pow_pos p _) (a := -_) (by rw [norm_neg]; exact B (i (by omega))) (h _ k)
      rwa [neg_add_cancel_left, A] at this
  · cases d with
    | zero => simpa using (A 0).2 (h 0 k)
    | succ d => exact add_mul_le (pow_pos p _) (B (h d (by omega))) ((A _).2 (h _ k))

variable [IsAlgClosed F]

theorem Flat.jet_mul (h : Flat a ρ g) (p : 0 < ρ) : Jet a ρ n (c * ‖g.eval a‖) (f * g) ↔ Jet a ρ n c f := by
  induction g using root_induction with
  | const b =>
    have : 0 < ‖b‖ := by simpa using h.ne_zero p
    simp [Jet, mul_right_comm _ ‖b‖, mul_le_mul_iff_left₀ this]
  | step g b i =>
    rw [eval_mul, norm_mul, ← mul_assoc, ← mul_assoc, eval_sub, eval_X, eval_C,
      jet_mul_X_sub_C p (flat_X_sub_C.1 (h.of_dvd (dvd_mul_left ..))), i (h.of_dvd (dvd_mul_right ..))]

theorem Flat.jet (h : Flat a ρ g) (p : 0 < ρ) : Jet a ρ n ‖g.eval a‖ g := by simpa using (h.jet_mul p).2 (jet_C (n := n) 1)

theorem Flat.norm_eval (h : Flat a ρ g) (l : ‖b‖ ≤ ρ) : ‖g.eval (b + a)‖ = ‖g.eval a‖ := by
  induction g using root_induction with
  | const b => simp
  | step g x i =>
    simp only [eval_mul, norm_mul, i (h.of_dvd (dvd_mul_right ..))]
    refine congrArg _ (norm_eq_of_lt ?_)
    simpa using l.trans_lt (h x (by simp))

theorem hermite [Fintype ι] [DecidableEq ι] {t : ι → F} (p : 0 < ρ) (q : 0 ≤ c) (sep : Pairwise fun i j => ρ < ‖t i - t j‖)
    (far : ∀ i, ρ < ‖t i‖) (le : ∀ i, ‖t i‖ ≤ r) (deg : f.natDegree < n * Fintype.card ι)
    (h : ∀ i, Jet (t i) ρ n (c * (∏ j ∈ univ.erase i, ‖t i - t j‖ / ‖t j‖) ^ n) f) (n') : Jet 0 ρ n' (c * (r / ρ) ^ n) f := by
  have mo (i) : ((X - C (t i)) ^ n).Monic := (monic_X_sub_C _).pow n
  have dg (s : Finset ι) : (∏ i ∈ s, (X - C (t i)) ^ n).natDegree = n * #s := by
    rw [natDegree_prod_of_monic _ _ fun i _ => mo i]; simp [mul_comm]
  obtain ⟨u, R, d, e⟩ := eq_quo_mul_prod_add_sum_rem_mul_prod f (s := univ) (fun i _ => mo i) fun i _ j _ k =>
    (isCoprime_X_sub_C_of_isUnit_sub (norm_pos_iff.1 (p.trans (sep k))).isUnit).pow
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at deg)
  replace d (i) : (R i).natDegree < n := by
    by_cases z : R i = 0
    · simpa [z]
    · simpa using natDegree_lt_natDegree z (d i (mem_univ _))
  rw [eq_zero_of_dvd_of_natDegree_lt (dvd_mul_left (∏ i, (X - C (t i)) ^ n) u), zero_add] at e; swap
  · rw [eq_sub_of_add_eq e.symm, dg, card_univ]
    refine (natDegree_sub_le ..).trans_lt (max_lt deg ((natDegree_sum_le_of_forall_le _ _ (n := n * Fintype.card ι - 1) fun i m => ?_).trans_lt (by omega)))
    grw [natDegree_mul_le, dg, ← card_univ, ← card_erase_add_one m, mul_add]
    have := d i; omega
  rw [e]
  refine Jet.sum p ?_ fun i _ => ?_
  · obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun z => by simp [z] at deg)
    have := (norm_nonneg _).trans (le i); positivity
  set L := ∏ j ∈ univ.erase i, (X - C (t j)) ^ n with hL
  have L₀ : Flat 0 ρ L := .prod fun j _ => (flat_X_sub_C.2 (by simpa using far j)).pow n
  have L₁ : Flat (t i) ρ L := .prod fun j m => (flat_X_sub_C.2 (sep (ne_of_mem_erase m).symm)).pow n
  have z := norm_pos_iff.2 (L₀.ne_zero p)
  have J : Jet (t i) ρ n (c / ‖L.eval 0‖) (R i) := by
    rw [← L₁.jet_mul p]
    convert (h i).add p (jet_of_dvd (f := R i * L - f) (by positivity) ?_) using 1
    · simp [L, eval_prod, prod_pow]; ring
    · ring
    · rw [e, ← add_sum_erase _ _ (mem_univ i), sub_add_cancel_left, dvd_neg]
      exact dvd_sum fun j m => (dvd_prod_of_mem (fun j => (X - C (t j)) ^ n) (by simpa using (ne_of_mem_erase m).symm)).mul_left _
  rw [show c * (r / ρ) ^ n = c / ‖L.eval 0‖ * (r / ρ) ^ n * ‖L.eval 0‖ by field_simp, L₀.jet_mul p, ← sum_taylor_eq (R i) (t i)]
  have o : 1 ≤ r / ρ := (one_le_div p).2 ((far i).le.trans (le i))
  refine Jet.sum p (by positivity) fun k m => ?_
  have l : k < n := (le_natDegree_of_mem_supp _ m).trans_lt (by simpa using d i)
  refine ((((flat_X_sub_C.2 (by simpa using far i)).pow k).jet_mul p).2 (jet_C _)).mono ?_
  calc _ = ‖(taylor (t i) (R i)).coeff k‖ * ρ ^ k * (‖t i‖ / ρ) ^ k := by simp [div_pow]; field_simp
    _ ≤ _ := by grw [J k l, le i, pow_le_pow_right₀ o l.le]

end SteinbergRankThree.Coordinates.Many.Mean
