import Mathlib

noncomputable section
namespace Automorphic.Fourth.Large
open Finset ComplexConjugate MeasureTheory
open Complex (I)
open scoped Real
variable {ι J κ : Type} {s : Finset ι} {t : Finset J} {M M' : ι → J → ℂ} {C D P : ℝ}

def cis (x : ℝ) : ℂ := Complex.exp (x * I)

@[simp] theorem norm_cis (x) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_add (x y) : cis (x + y) = cis x * cis y := by simp [cis, add_mul, Complex.exp_add]

def Bessel (s : Finset ι) (t : Finset J) (M : ι → J → ℂ) (C : ℝ) : Prop :=
  ∀ b : J → ℂ, ∑ i ∈ s, ‖∑ n ∈ t, b n * M i n‖ ^ 2 ≤ C * ∑ n ∈ t, ‖b n‖ ^ 2

theorem Bessel.mono (h : Bessel s t M C) (le : C ≤ D) : Bessel s t M D := fun b => (h b).trans (by gcongr)

theorem Bessel.rows (h : Bessel s t M C) (e : ∀ i ∈ s, ∃ z, ‖z‖ ≤ D ∧ ∀ n ∈ t, M' i n = M i n * z) : Bessel s t M' (D ^ 2 * C) := fun b => by
  grw [mul_assoc, ← h b, mul_sum]
  refine sum_le_sum fun i m => ?_
  obtain ⟨z, le, e⟩ := e i m
  rw [sum_congr rfl fun n k => by rw [e n k, ← mul_assoc], ← sum_mul, norm_mul, mul_pow, mul_comm]
  gcongr

theorem bessel_of_orthogonal [DecidableEq J] (h : ∀ m ∈ t, ∀ n ∈ t, ∑ i ∈ s, M i m * conj (M i n) = if m = n then (C : ℂ) else 0) :
    Bessel s t M C := fun b => le_of_eq <| Complex.ofReal_injective <| by
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, sum_mul_sum, map_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m k => ?_
  rw [sum_comm, sum_congr rfl fun n l => by rw [sum_congr rfl fun _ _ => mul_mul_mul_comm .., ← mul_sum, h m k n l]]
  simp [k, mul_comm]

theorem Bessel.bilinear (h : Bessel s t M C) (c : ι → ℂ) (b : J → ℂ) :
    ‖∑ i ∈ s, c i * ∑ n ∈ t, b n * M i n‖ ≤ ∑ i ∈ s, ‖c i‖ ^ 2 + C * ∑ n ∈ t, ‖b n‖ ^ 2 := by
  grw [← h b, ← sum_add_distrib]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖c i‖ - ‖∑ n ∈ t, b n * M i n‖)]

theorem sum_sq_le {f : ι → ℂ} (p : 0 < D) (h : ∀ c : ι → ℂ, ‖∑ i ∈ s, c i * f i‖ ≤ D * (∑ i ∈ s, ‖c i‖ ^ 2 + C)) :
    ∑ i ∈ s, ‖f i‖ ^ 2 ≤ 4 * D ^ 2 * C := by
  have := (Complex.re_le_norm _).trans (h fun i => ((2 * D)⁻¹ : ℝ) * conj (f i))
  simp only [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re, norm_mul, mul_pow,
    Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_sum] at this
  field_simp at this
  linarith

theorem Bessel.flip (h : Bessel s t M C) (p : 0 < C) : Bessel t s (flip M) (4 * C) := fun c => by
  refine (sum_sq_le (C := (∑ i ∈ s, ‖c i‖ ^ 2) / C) p fun b => ?_).trans_eq (by field_simp)
  convert h.bilinear c b using 1
  · simp only [mul_sum, _root_.flip, mul_left_comm (b _)]; rw [sum_comm]
  · field_simp; ring

theorem Bessel.bessel_mul_cis (h : Bessel s t M C) (z : 0 ≤ C) (pos : 0 ≤ P) {u T : ι → ℝ} {p : J → ℝ} (one : ∀ i ∈ s, 1 ≤ T i) (le : ∀ i ∈ s, |u i| ≤ T i)
    (mem : ∀ n ∈ t, |p n| ≤ P) : Bessel s t (fun i n => M i n * cis (u i * p n) / T i) (4 * (1 + 2 * P) ^ 2 * C) := fun b => by
  rw [mul_assoc]
  refine sum_sq_le (by positivity) fun c => ?_
  set X := ∑ i ∈ s, ‖c i‖ ^ 2 + C * ∑ n ∈ t, ‖b n‖ ^ 2
  let β i n := c i / T i * b n * M i n
  have key (f : ι → ℂ) (g : J → ℂ) (k : ∀ i ∈ s, ‖f i‖ ≤ T i) (l : ∀ n, ‖g n‖ ≤ 1) : ‖∑ x ∈ s ×ˢ t, β x.1 x.2 * (f x.1 * g x.2)‖ ≤ X := by
    refine le_trans (le_of_eq ?_) ((h.bilinear (fun i => c i * (f i / T i)) (b * g)).trans ?_)
    · simp only [sum_product, mul_sum, β, Pi.mul_apply]; congr! 3; ring
    · simp only [X, Pi.mul_apply, norm_mul]
      gcongr with i m n <;> refine mul_le_of_le_one_right (norm_nonneg _) ?_
      exacts [by simpa using div_le_one_of_le₀ ((k i m).trans (le_abs_self _)) (abs_nonneg _), l n]
  let f i n := {x | x ≤ p n}.indicator fun x => u i * I * cis (u i * x)
  have cont (i) : Continuous fun x => u i * I * cis (u i * x) := by unfold cis; fun_prop
  have e (i n) (m : n ∈ t) : ∫ x in -P..P, f i n x = cis (u i * p n) - cis (u i * -P) := by
    rw [intervalIntegral.integral_indicator (abs_le.1 (mem n m))]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => cis (u i * x)) (fun x _ => ?_) ((cont i).intervalIntegrable ..)
    exact (((hasDerivAt_const_mul (u i)).ofReal_comp.mul_const I).cexp).congr_deriv (mul_comm ..)
  have a := key (fun i => cis (u i * -P)) 1 (by simpa) (by simp)
  have d := intervalIntegral.norm_integral_le_of_norm_le_const (a := -P) (b := P) (C := X) (f := fun y => ∑ x ∈ s ×ˢ t, β x.1 x.2 * f x.1 x.2 y) fun y _ => by
    simpa [f, Set.indicator] using key (fun i => u i * I * cis (u i * y)) (fun n => if y ≤ p n then 1 else 0) (by simpa) fun n => by split <;> simp
  have int (i n) : IntervalIntegrable (f i n) volume (-P) P := intervalIntegrable_iff.2 ((cont i).integrableOn_uIoc.indicator measurableSet_Iic)
  rw [intervalIntegral.integral_finsetSum fun (x : ι × J) _ => (int x.1 x.2).const_mul _,
    abs_of_nonneg (by linarith)] at d
  convert norm_add_le_of_le a d using 1
  · simp only [← sum_add_distrib, sum_product, mul_sum, intervalIntegral.integral_const_mul]
    congr! 3 with i _ n m
    rw [e i n m]; simp only [β, Pi.one_apply]; ring
  · ring

theorem Bessel.waves (h : Bessel s t M C) (z : 0 ≤ C) (pos : 0 ≤ P) {T : ι → ℝ} {u : κ → ι → ℝ} {p : κ → J → ℝ} (one : ∀ i ∈ s, 1 ≤ T i)
    (le : ∀ j, ∀ i ∈ s, |u j i| ≤ T i) (mem : ∀ j, ∀ n ∈ t, |p j n| ≤ P) (k : Finset κ) :
    Bessel s t (fun i n => M i n * cis (∑ j ∈ k, u j i * p j n) / T i ^ #k) ((4 * (1 + 2 * P) ^ 2) ^ #k * C) := by
  induction k using Finset.cons_induction with
  | empty => simpa
  | cons j k _ ih =>
    convert ih.bessel_mul_cis (by positivity) pos one (le j) (mem j) using 1 <;> simp only [sum_cons, card_cons, cis_add]
    · ext; ring
    · ring

theorem additive (κ : Type) [Fintype κ] : ∃ C ≥ (0 : ℝ), ∀ {ι J : Type} {s : Finset ι} {t : Finset J} (L : ℕ) [NeZero L] (x : ι → κ → ℝ) (v : J → κ → ℤ),
    Set.InjOn v t → (∀ j, ∀ n ∈ t, 2 * |(v n j : ℝ)| < L) → (∀ i ∈ s, ∀ k ∈ s, (∀ j, ∃ z : ℤ, L * |x i j - x k j - z| < 1) → i = k) →
      Bessel s t (fun i n => cis (2 * π * ∑ j, x i j * v n j)) (C * L ^ Fintype.card κ) := by
  classical
  refine ⟨(4 * (1 + 2 * π) ^ 2) ^ Fintype.card κ, by positivity, fun {ι J s t} L _ x v inj lt far => ?_⟩
  have pos : (0 : ℝ) < L := mod_cast NeZero.pos L
  let k i j : ZMod L := ⌊L * x i j⌋
  have grid : Bessel univ t (fun (k : κ → ZMod L) n => ∏ j, ZMod.stdAddChar (k j * (v n j : ZMod L))) (L ^ Fintype.card κ) := bessel_of_orthogonal fun m a n b => by
    simp only [map_prod, ← prod_mul_distrib, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
    rw [← Fintype.prod_sum fun j (k : ZMod L) => ZMod.stdAddChar (N := L) (k * (v m j - v n j))]
    simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar L), Nat.cast_ite, Nat.cast_zero, Fintype.prod_ite_zero]
    refine if_congr ⟨fun h => inj a b (funext fun j => ?_), by simp +contextual⟩ (by simp) rfl
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 (mod_cast h j)) ?_)
    rify
    linarith [abs_sub (v m j : ℝ) (v n j), lt j m a, lt j n b]
  have apart : Set.InjOn k s := fun i a i' b e => far i a i' b fun j => by
    obtain ⟨z, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun e j).symm
    refine ⟨z, ?_⟩
    rify at e
    rw [← Nat.abs_cast L, ← abs_mul, abs_lt]
    constructor <;> linarith [Int.floor_le (L * x i j), Int.floor_le (L * x i' j), Int.lt_floor_add_one (L * x i j), Int.lt_floor_add_one (L * x i' j)]
  have base : Bessel s t (fun i n => ∏ j, ZMod.stdAddChar (k i j * (v n j : ZMod L))) (L ^ Fintype.card κ) := fun b => by
    grw [← grid b, ← sum_le_sum_of_subset_of_nonneg (subset_univ (s.image k)) fun _ _ _ => sq_nonneg _, sum_image apart]
  convert base.waves (by positivity) Real.pi_pos.le (T := 1) (u := fun j i => Int.fract (L * x i j)) (p := fun j n => π * (2 * v n j / L)) (by simp)
    (fun _ _ _ => by simpa [Int.abs_fract] using (Int.fract_lt_one _).le) (fun j n m => ?_) univ using 3 with i n
  · simp only [k, ← Int.cast_mul, ZMod.stdAddChar_coe, ← Complex.exp_sum, cis, ← Complex.exp_add, Pi.one_apply, Int.fract]
    push_cast
    simp only [one_pow, div_one, mul_sum, sum_mul, ← sum_add_distrib]
    congr! 2
    field [NeZero.ne L]
  · rfl
  · simpa [abs_div, abs_of_pos, Real.pi_pos, div_le_one pos] using (lt j n m).le

end Automorphic.Fourth.Large
