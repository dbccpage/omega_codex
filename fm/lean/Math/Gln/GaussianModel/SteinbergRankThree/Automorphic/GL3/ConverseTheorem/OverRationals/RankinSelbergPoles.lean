import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.PoleOrder
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses

noncomputable section
namespace AutomorphicGLn.Converse.Rational
open Filter Topology ComplexConjugate AutomorphicGLn.Statement

def powerSum (t : Multiset ℂ) (j : ℕ) : ℂ := (t.map (· ^ j)).sum

@[simp] theorem powerSum_zero (j : ℕ) : powerSum 0 j = 0 := rfl

@[simp] theorem powerSum_add (t u : Multiset ℂ) (j : ℕ) : powerSum (t + u) j = powerSum t j + powerSum u j := by
  simp [powerSum]

@[simp] theorem powerSum_cons (z : ℂ) (t : Multiset ℂ) (j : ℕ) : powerSum (z ::ₘ t) j = z ^ j + powerSum t j := by
  simp [powerSum]

theorem powerSum_tensor (t u : Multiset ℂ) (j : ℕ) :
    ((tensor t (u.map conj)).map (· ^ j)).sum = powerSum t j * conj (powerSum u j) := by
  induction t using Multiset.induction with
  | empty => simp [tensor]
  | cons z t h =>
    rw [powerSum_cons, add_mul, ← h]
    simp [tensor, powerSum, mul_pow, Multiset.sum_map_mul_left, map_multiset_sum]

theorem norm_powerSum_le {t : Multiset ℂ} {r : ℝ} (h : ∀ z ∈ t, ‖z‖ ≤ r) (j : ℕ) : ‖powerSum t j‖ ≤ t.card * r ^ j := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (r ^ j) ?_).trans_eq (by simp))
  simp only [Multiset.forall_mem_map_iff, norm_pow]
  exact fun z hz => pow_le_pow_left₀ (norm_nonneg _) (h z hz) j

def pairing (α β : ℕ → Multiset ℂ) (p j : ℕ) : ℝ := (powerSum (α p) j * conj (powerSum (β p) j)).re

theorem abs_pairing_le {α β : ℕ → Multiset ℂ} {p : ℕ} {r r' : ℝ} (h : ∀ z ∈ α p, ‖z‖ ≤ r) (h' : ∀ z ∈ β p, ‖z‖ ≤ r') (j : ℕ) :
    |pairing α β p j| ≤ (α p).card * (β p).card * (r * r') ^ j :=
  (Complex.abs_re_le_norm _).trans <| (norm_mul_le_of_le (norm_powerSum_le h j)
    ((Complex.norm_conj _).trans_le (norm_powerSum_le h' j))).trans_eq (by ring)

theorem exists_lt {t : Multiset ℂ} {R : ℝ} (hR : 0 < R) (h : ∀ z ∈ t, ‖z‖ < R) : ∃ r < R, 0 ≤ r ∧ ∀ z ∈ t, ‖z‖ ≤ r :=
  ((eventually_ge_nhds hR).and (t.finite_toSet.eventually_all.2 fun z hz => eventually_ge_nhds (h z hz))).exists_lt

variable {Q : RationalCuspForms}

@[simp] theorem params_zero (p : ℕ) : Q.params 0 p = 0 := rfl

@[simp] theorem params_cons (π l) (p : ℕ) : Q.params (π ::ₘ l) p = Q.α π p + Q.params l p := Multiset.cons_bind ..

@[simp] theorem params_add (l l') (p : ℕ) : Q.params (l + l') p = Q.params l p + Q.params l' p := Multiset.add_bind ..

variable (H : Q.RationalCuspFormHypotheses)
include H

theorem card_params (l : Multiset Q.Form) {p : ℕ} (hp : p.Prime) : (Q.params l p).card = (l.map Q.rank).sum := by
  simp [RationalCuspForms.params, H.card_α _ p hp]

theorem isLocal_pairing (π π' : Q.Form) : IsLocal (pairing (Q.α π) (Q.α π')) := isLocal_of_le fun p hp => by
  have pos : 0 < √(p : ℝ) := Real.sqrt_pos.2 (mod_cast hp.pos)
  obtain ⟨r, a, b, c⟩ := exists_lt pos ((H.bound π).1 p hp)
  obtain ⟨r', a', b', c'⟩ := exists_lt pos ((H.bound π').1 p hp)
  exact ⟨_, r * r', by positivity, (mul_lt_mul'' a a' b b').trans_eq (by simp), abs_pairing_le c c'⟩

open Classical in
theorem slope_pairing (π π' : Q.Form) : Slope (pairing (Q.α π) (Q.α π')) (if π = π' then 1 else 0) := by
  obtain ⟨S, R, c, hc, sum, lim⟩ := H.rankinSelberg π π'
  let a (p j : ℕ) : ℝ := if p ∈ S then 0 else pairing (Q.α π) (Q.α π') p j
  refine Slope.congr (a := a) (C := 0) ?_ (isLocal_pairing H π π')
    ((Nat.cofinite_eq_atTop ▸ S.eventually_cofinite_notMem).mono fun p hp _ => by simp [a, hp])
  have sum' (s : ℝ) (hs : 1 < s) : HasSum (fun n : Nat.Primes × ℕ+ => a n.1 n.2 * weight s n.1 n.2) (R s).re := by
    let g (p : {p : ℕ // p.Prime ∧ p ∉ S}) : Nat.Primes := ⟨p, p.2.1⟩
    have inj : Function.Injective g := fun p q h => Subtype.ext (congrArg Subtype.val h :)
    refine ((inj.prodMap Function.injective_id).hasSum_iff fun n hn => ?_).1 ((Complex.hasSum_re (sum s hs)).congr_fun fun n => ?_)
    · have : (n.1 : ℕ) ∈ S := not_not.1 fun h => hn ⟨(⟨n.1, n.1.2, h⟩, n.2), rfl⟩
      simp [a, this]
    · rw [Complex.div_ofReal_re, powerSum_tensor]
      exact congrArg (· * _) (show a n.1 n.2 = pairing (Q.α π) (Q.α π') n.1 n.2 by simp [a, n.1.2.2])
  refine ⟨(isLocal_pairing H π π').mono fun p j => by simp only [a]; split_ifs <;> simp, fun s hs => (sum' s hs).summable, ?_⟩
  have := ((lim.norm.log (norm_ne_zero_iff.2 hc)).div_atTop tendsto_log_pole).add_const (if π = π' then 1 else 0)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin, tendsto_log_pole.eventually_ne_atTop 0] with s (hs : 1 < s) ne
  rw [(sum' s hs).tsum_eq, norm_mul, Complex.norm_exp]
  split_ifs
  · rw [show ‖(s - 1 : ℂ)‖ = s - 1 by norm_cast; exact abs_of_pos (sub_pos.2 hs),
      Real.log_mul (sub_pos.2 hs).ne' (Real.exp_ne_zero _), div_add_one ne]
    simp
  · simp

open Classical in
theorem slope_count (π : Q.Form) (l : Multiset Q.Form) : Slope (pairing (Q.α π) (Q.params l)) (l.count π) := by
  induction l using Multiset.induction with
  | empty => convert Slope.zero using 1 <;> simp [funext_iff, pairing]
  | cons π' l h =>
    convert h.add (slope_pairing H π π') using 1
    · ext; simp only [pairing, params_cons, powerSum_add, map_add, mul_add, Complex.add_re, Pi.add_apply, add_comm]
    · simp [Multiset.count_cons]

theorem params_injective {l l' : Multiset Q.Form} (h : ∀ᶠ p : ℕ in atTop, p.Prime → Q.params l p = Q.params l' p) : l = l' := by
  classical
  refine Multiset.ext' fun π => Nat.cast_injective (R := ℝ) (Slope.unique ?_ (slope_count H π l'))
  exact (slope_count H π l).congr (C := 0) (slope_count H π l').isLocal (h.mono fun p h hp => by simp [pairing, h hp])

theorem tendsto_meanSquare (l : Multiset Q.Form) (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z ∈ Q.params l p, ‖z‖ ≤ 1) :
    ∃ m : ℕ, l.card ≤ m ∧ Tendsto (fun s : ℝ => (∑' p : Nat.Primes, ‖(Q.params l p).sum‖ ^ 2 * (p : ℝ) ^ (-s)) /
      Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 m) := by
  classical
  have slope (l' : Multiset Q.Form) : Slope (pairing (Q.params l') (Q.params l)) ((l'.map l.count).sum : ℕ) := by
    induction l' using Multiset.induction with
    | empty => convert Slope.zero using 1 <;> simp [funext_iff, pairing]
    | cons π l' h =>
      convert (slope_count H π l).add h using 1
      · ext; simp only [pairing, params_cons, powerSum_add, add_mul, Complex.add_re, Pi.add_apply]
      · simp
  refine ⟨(l.map l.count).sum, ?_, ?_⟩
  · simpa using Multiset.card_nsmul_le_sum (s := l.map l.count) (a := 1)
      (Multiset.forall_mem_map_iff.2 fun π => Multiset.one_le_count_iff_mem.2)
  · have := (slope l).primes (C := (l.map Q.rank).sum * (l.map Q.rank).sum) <| h.mono fun p h hp j =>
      (abs_pairing_le (h hp) (h hp) j).trans_eq (by simp only [card_params H l hp, mul_one, one_pow])
    simpa only [pairing, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, powerSum, pow_one, Multiset.map_id'] using this

end AutomorphicGLn.Converse.Rational
