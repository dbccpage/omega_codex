import Gln.GaussianModel.SteinbergForms.Legs.Heights.DifferentialOperators

noncomputable section
namespace SteinbergForms.Legs.Heights
open Abelian MvPowerSeries Finsupp Nat

theorem exists_bezout : ∃ C ≥ (1 : ℝ), ∀ (n : ℕ) (J : Ideal ℤ), (∀ p r : ℕ, p.Prime → n ! = p ^ (n / p) * r → (r : ℤ) ∈ J) →
    ∃ r : ℕ, 0 < r ∧ r ≤ C ^ n ∧ (r : ℤ) ∈ J := by
  have s : Summable fun p : ℕ => 4 * (p : ℝ) ^ (1 / 2 - 2 : ℝ) := (Real.summable_nat_rpow.2 (by norm_num)).mul_left 4
  refine ⟨Real.exp (∑' p : ℕ, 4 * (p : ℝ) ^ (1 / 2 - 2 : ℝ)), Real.one_le_exp (by positivity), fun n J h => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, .span {(r : ℤ)} = J := ⟨_, Int.ideal_span_absNorm_eq_self J⟩
  have key {p : ℕ} (k : p.Prime) : r ≠ 0 ∧ r.factorization p * (p - 1) * p ≤ n := by
    have := Fact.mk k
    have e : (n !).factorization p = (n / p)!.factorization p + n / p := by
      rw [factorization_def _ k, factorization_def _ k, ← padicValNat_mul_div_factorial, padicValNat_factorial_mul]
    obtain ⟨t, d⟩ := (k.pow_dvd_iff_le_factorization (k := n / p) (factorial_ne_zero n)).2 (by omega)
    obtain ⟨u, rfl⟩ := Int.natCast_dvd_natCast.1 (Ideal.mem_span_singleton.1 (h p t k d))
    have z := factorial_ne_zero n
    rw [d, mul_ne_zero_iff, mul_ne_zero_iff] at z
    rw [d, Nat.factorization_mul z.1 (mul_ne_zero z.2.1 z.2.2), Nat.factorization_mul z.2.1 z.2.2, k.factorization_pow] at e
    have := factorization_factorial_le_div_pred k (n / p)
    rw [← le_div_iff_mul_le k.pos, ← le_div_iff_mul_le (Nat.sub_pos_of_lt k.one_lt)]
    simp only [Finsupp.add_apply, single_eq_same] at e; omega
  have r0 := Nat.pos_of_ne_zero (key prime_two).1
  refine ⟨r, r0, ?_, Ideal.mem_span_singleton_self _⟩
  rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (by positivity), Real.log_nat_eq_sum_factorization]
  grw [← s.sum_le_tsum r.primeFactors fun _ _ => by positivity, Finset.mul_sum]
  refine Finset.sum_le_sum fun p m => ?_
  have k := prime_of_mem_primeFactors m
  have two : (2 : ℝ) ≤ p := mod_cast k.two_le
  have l := (cast_le (α := ℝ)).2 (key k).2
  push_cast [k.one_le] at l
  dsimp only
  grw [Real.log_le_rpow_div p.cast_nonneg one_half_pos, ← l, show p - 1 ≥ (p / 2 : ℝ) by linarith]
  rw [Real.rpow_sub (by positivity), Real.rpow_two]; apply le_of_eq; field

variable {ι k : Type} [Fintype ι] [Field k] [CharZero k] {O : Subring k} {f g : MvPowerSeries ι k} {w : ι → ℝ} {ν : ℝ} {d e : ι →₀ ℕ} {b c : k}
  {T U : Module.End k (MvPowerSeries ι k)}
set_option linter.unusedSectionVars false

def Deep (w : ι → ℝ) (ν : ℝ) (f : MvPowerSeries ι k) : Prop := ∀ d : ι →₀ ℕ, weight w d < ν → coeff d f = 0

theorem Deep.mono (h : Deep w ν f) {μ} (l : μ ≤ ν) : Deep w μ f := fun d k => h d (k.trans_le l)

theorem deep_monomial (l : ν ≤ weight w d) (c : k) : Deep w ν (monomial d c) := fun e k => coeff_monomial_ne (by rintro rfl; linarith) _

theorem weight_pos (p : ∀ i, 0 < w i) (n : d ≠ 0) : 0 < weight w d := Finset.sum_pos (fun i m => nsmul_pos (p i) (mem_support_iff.1 m)) (by simpa)

theorem finite_weight (p : ∀ i, 0 < w i) (ν : ℝ) : {d : ι →₀ ℕ | weight w d ≤ ν}.Finite := by
  classical
  refine (Set.finite_Iic (equivFunOnFinite.symm fun i => ⌊ν / w i⌋₊)).subset fun d h i => le_floor ((le_div_iff₀ (p i)).2 (le_trans ?_ h))
  rw [weight_eq_sum, ← nsmul_eq_mul]; exact Finset.single_le_sum (f := fun i => d i • w i) (fun i _ => nsmul_nonneg (p i).le _) (Finset.mem_univ i)

theorem Deep.coeff_mul (p : ∀ i, 0 < w i) (h : Deep w (weight w d) f) (g) : coeff d (g * f) = constantCoeff g * coeff d f := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (0, d) _ (by simp)]; · rfl
  rintro ⟨a, b⟩ m n
  obtain rfl : a + b = d := by simpa using m
  exact mul_eq_zero_of_right _ (h b (by simpa using weight_pos p (d := a) (by rintro rfl; simp at n)))

theorem Deep.mul (p : ∀ i, 0 < w i) (h : Deep w ν f) (g) : Deep w ν (g * f) := fun d l => by rw [(h.mono l.le).coeff_mul p, h d l, mul_zero]

def fac (d : ι →₀ ℕ) : ℕ := ∏ i, (d i)!

@[simp] theorem fac_ne_zero : fac d ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => factorial_ne_zero _

def Leads (w : ι → ℝ) (T : Module.End k (MvPowerSeries ι k)) (d : ι →₀ ℕ) (c : k) : Prop :=
  ∀ e f, Deep w (weight w (e + d)) f → fac e * coeff e (T f) = c * (fac (e + d) * coeff (e + d) f)

theorem Leads.lighter (h : Leads w T d c) (l : weight w d < weight w e) : Leads w T e 0 := fun a f v => by
  rw [h a f (v.mono (by simpa using l.le)), v _ (by simpa)]; simp

theorem Leads.add (h : Leads w T d b) (k : Leads w U d c) : Leads w (T + U) d (b + c) := fun a f v => by simp [mul_add, add_mul, h a f v, k a f v]
theorem Leads.smul (h : Leads w T d c) (b : k) : Leads w (b • T) d (b * c) := fun a f v => by simp [mul_left_comm _ b, h a f v, mul_assoc]
theorem leads_zero : Leads w 0 d (0 : k) := by simp [Leads]
theorem leads_one : Leads w 1 0 (1 : k) := by simp [Leads]

theorem Leads.mul (h : Leads w T d b) (k : Leads w U e c) : Leads w (T * U) (d + e) (b * c) := fun a f v => by
  rw [← add_assoc] at v ⊢
  rw [Module.End.mul_apply, h a (U f), k _ f v, mul_assoc]
  intro x l
  have l : weight w (x + e) < weight w (a + d + e) := by simpa using l
  simpa [v _ l] using k x f (v.mono l.le)

theorem leads_der (i : ι) : Leads w (der i) (single i 1) (1 : k) := fun e f _ => by
  classical
  have : fac (e + single i 1) = (∏ j, if i = j then e j + 1 else 1) * fac e := by
    rw [fac, fac, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => ?_; by_cases h : i = j <;> simp [h, factorial_succ]
  simp [this, coeff_pderiv]; ring

theorem leads_der_pow (i : ι) (n) : Leads w (der i ^ n) (single i n) (1 : k) := by
  induction n with
  | zero => simpa using leads_one
  | succ n h => simpa [_root_.pow_succ] using h.mul (leads_der i)

namespace Formal
variable (G : Formal ι O)

def ops : Subalgebra O (Module.End k (MvPowerSeries ι k)) where
  carrier := {T | ∀ O' (l : O ≤ O'), ∀ f ∈ (G.mono l).ring, T f ∈ (G.mono l).ring}
  add_mem' a b _ l f m := Subalgebra.add_mem _ (a _ l f m) (b _ l f m)
  mul_mem' a b _ l f m := a _ l _ (b _ l f m)
  algebraMap_mem' r _ l _ m := Subalgebra.smul_mem _ m ⟨r, l r.2⟩

theorem der_mem_ops (i) : der i ∈ G.ops := fun _ _ _ => der_mem i

variable {G} in
theorem ops_apply (m : T ∈ G.ops) {O'} (l : O ≤ O') (h : G.log.pull f ∈ series ι O') : constantCoeff (T f) ∈ O' := constantCoeff_mem (m O' l f h)

@[simp] theorem hasse_mono {O'} (l : O ≤ O') : (G.mono l).hasse = G.hasse := rfl

def leading (w : ι → ℝ) (d : ι →₀ ℕ) : Submodule O k where
  carrier := {c | ∃ T ∈ G.ops, Leads w T d c}
  zero_mem' := ⟨0, zero_mem _, leads_zero⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, G.ops.add_mem a b, h.add k⟩
  smul_mem' r _ := fun ⟨_, a, h⟩ => ⟨_, G.ops.smul_mem a r, h.smul r.1⟩

instance : SetLike.GradedMonoid (G.leading w) where
  one_mem := ⟨1, one_mem _, leads_one⟩
  mul_mem _ _ _ _ := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, mul_mem a b, h.mul k⟩

theorem div_mem_leading {p : ℕ} (prime : p.Prime) {i} (m : b ∈ O) (h : ∀ l, p * w i ≤ w l → b * G.hasse p i l / p ∈ O) :
    b / p ∈ G.leading w (single i p) := by
  let F : Module.End k (MvPowerSeries ι k) := (p : k)⁻¹ • (der i ^ p - ∑ l, G.hasse p i l • der l)
  refine ⟨b • F + ∑ l with p * w i ≤ w l, (b * G.hasse p i l / p) • der l,
    G.ops.add_mem (G.ops.smul_mem (x := F) (fun _ l _ m => frobenius_mem (G := G.mono l) prime m i) ⟨b, m⟩)
      (sum_mem fun l s => G.ops.smul_mem (G.der_mem_ops l) ⟨_, h l (by simpa using s)⟩), ?_⟩
  have : Leads w (∑ l with ¬p * w i ≤ w l, (b * G.hasse p i l / p) • der l) (single i p) (0 : k) :=
    Finset.sum_induction _ (Leads w · _ 0) (fun _ _ a b => by simpa using a.add b) leads_zero fun l s =>
      ((leads_der l).smul _).lighter (by simpa [weight_single] using s)
  convert ((leads_der_pow i p).smul (b / p)).add (this.smul (-1)) using 1
  swap; · simp
  have e : b • F = (b / p) • der i ^ p - ∑ l, (b * G.hasse p i l / p) • der l := by
    simp only [F, smul_sub, Finset.smul_sum, smul_smul]; congr! 2 <;> ring_nf
  rw [e, ← Finset.sum_filter_add_sum_filter_not .univ (p * w i ≤ w ·)]; module

end Formal

theorem exists_operator : ∃ C ≥ (1 : ℝ), ∀ (O : Subring k) (G : Formal ι O) (w : ι → ℝ) (β : ι → k), (∀ i, β i ∈ O) →
    (∀ p : ℕ, p.Prime → ∀ i l, p * w i ≤ w l → β i ^ p * G.hasse p i l / p ∈ O) → ∀ d : ι →₀ ℕ, ∃ r : ℕ, 0 < r ∧ r ≤ C ^ d.degree ∧
      ∃ T ∈ G.ops, ∀ f, Deep w (weight w d) f → constantCoeff (T f) = r * (∏ i, β i ^ d i) * coeff d f := by
  obtain ⟨C, c, h⟩ := exists_bezout
  refine ⟨C, c, fun O G w β m hasse d => ?_⟩
  have (i) (n : ℕ) : ∃ r : ℕ, 0 < r ∧ r ≤ C ^ n ∧ (r : ℤ) • (β i ^ n / n !) ∈ G.leading w (single i n) := by
    refine h n (((G.leading w (single i n)).restrictScalars ℤ).comap (.toSpanSingleton ℤ k (β i ^ n / n !))) fun p r q e => ?_
    have one : β i * 1 ∈ G.leading w (single i 1) := Submodule.smul_mem _ (⟨_, m i⟩ : O) ⟨_, G.der_mem_ops i, leads_der i⟩
    have := SetLike.mul_mem_graded (SetLike.pow_mem_graded (n / p) (G.div_mem_leading q (pow_mem (m i) p) (hasse p q i))) (SetLike.pow_mem_graded (n % p) one)
    simp only [smul_single, smul_eq_mul, mul_one, ← single_add, Nat.div_add_mod', _root_.div_pow, div_mul_eq_mul_div, ← pow_mul, ← pow_add] at this
    have z : (r : k) ≠ 0 := mod_cast right_ne_zero_of_mul (e ▸ factorial_ne_zero n)
    change (r : ℤ) • (β i ^ n / n !) ∈ G.leading w (single i n)
    convert this using 1; simp [e, Nat.div_add_mod]; field_simp
  choose r pos le mem using this
  obtain ⟨T, t, l⟩ := SetLike.prod_mem_graded (G.leading w) _ _ fun i (_ : i ∈ Finset.univ) => mem i (d i)
  refine ⟨∏ i, r i (d i), Finset.prod_pos fun _ _ => pos .., ?_, T, t, fun f v => ?_⟩
  · rw [degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, cast_prod]; gcongr; exact le ..
  rw [univ_sum_single] at l
  have z : (fac d : k) ≠ 0 := by simp
  have := l 0 f (by simpa)
  simp [fac, Finset.prod_mul_distrib] at this z
  rw [this]; push_cast; field_simp

end SteinbergForms.Legs.Heights
