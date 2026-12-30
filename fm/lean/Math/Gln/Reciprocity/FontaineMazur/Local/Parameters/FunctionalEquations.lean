import Gln.Reciprocity.FontaineMazur.Local.Parameters.EulerFactors
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Order
import Gln.Reciprocity.FontaineMazur.Character.Reduction.EulerFactors
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

noncomputable section

open Complex Filter Topology FontaineMazurTheory.Character
open scoped ComplexConjugate Classical

namespace FontaineMazurTheory.Local.Parameters.Parameter

open Order

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {𝔔 : ∀ p, PrimeAbove Ω p} {P Q : Parameter 𝔔} {θ θ' : ℝ} {N M : ℕ}
  {s : ℂ}

namespace Factors

theorem cast_ne (p : Nat.Primes) : ((p : ℕ) : ℂ) ≠ 0 := mod_cast p.2.ne_zero

theorem log_ne (p : Nat.Primes) : (Real.log (p : ℕ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos (mod_cast p.2.one_lt)).ne'

theorem cpow_eq (p : Nat.Primes) (s : ℂ) : ((p : ℕ) : ℂ) ^ s = exp (Real.log (p : ℕ) * s) := by
  rw [cpow_def_of_ne_zero (cast_ne p), natCast_log]

theorem cpow_mirror (p : Nat.Primes) (s : ℂ) : ((p : ℕ) : ℂ) ^ (1 - conj s) = (p : ℕ) / conj (((p : ℕ) : ℂ) ^ s) := by
  rw [cpow_sub _ _ (cast_ne p), cpow_one, cpow_eq, cpow_eq, ← exp_conj, map_mul, conj_ofReal]

variable (P)

def factor (p : Nat.Primes) (s : ℂ) : ℂ := ((P.roots p).map fun α => 1 - α * ((p : ℕ) : ℂ) ^ (-s)).prod

def shifted (θ : ℝ) (p j : ℕ) : ℂ := if h : p.Prime then P.powerSum ⟨p, h⟩ j * ((p : ℂ) ^ (-θ : ℂ)) ^ j else 0

theorem shifted_eq (p : Nat.Primes) : shifted P θ p = Euler.powerSum 1 ((P.roots p).map (· * ((p : ℕ) : ℂ) ^ (-θ : ℂ))) :=
  funext fun j => (dif_pos p.2).trans <| by
    simp only [Euler.powerSum, one_dvd, if_true, Nat.div_one, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right]; rfl

variable {P} (a : P.IsBounded θ)

section
include a

theorem norm_le (p : Nat.Primes) : ∀ z ∈ (P.roots p).map (· * ((p : ℕ) : ℂ) ^ (-θ : ℂ)), ‖z‖ ≤ 1 :=
  Multiset.forall_mem_map_iff.2 fun α m => by
    rw [cpow_neg, norm_mul, norm_inv, norm_natCast_cpow_of_pos p.2.pos]
    exact mul_inv_le_one_of_le₀ (a.norm_root m).le (by positivity)

theorem norm_shifted_le : ∀ p, p.Prime → ∀ j > 0, ‖shifted P θ p j‖ ≤ P.rank := fun p hp j _ =>
  (congrArg (‖· j‖) (shifted_eq P ⟨p, hp⟩)).trans_le ((Euler.norm_powerSum_le (norm_le a _) j).trans (by simpa using a.card_roots _))

theorem exp_localLog (hs : θ + 1 < s.re) (p : Nat.Primes) : exp (Euler.localLog (shifted P θ p) p (s - θ)) = (factor P p s)⁻¹ := by
  have := Euler.exp_localLog p.2 one_pos (norm_le a p) (s := s - θ) (by simp; linarith)
  simp only [Nat.cast_one, one_mul, pow_one, Multiset.map_map, Function.comp_def, mul_assoc, ← cpow_add _ _ (cast_ne p),
    show -(θ : ℂ) + -(s - θ) = -s by ring, Multiset.prod_map_inv] at this
  rwa [shifted_eq]

theorem factor_ne (hs : θ + 1 < s.re) (p : Nat.Primes) : factor P p s ≠ 0 := fun e => by simpa [e] using exp_localLog a hs p

theorem hasProd (hs : θ + 1 < s.re) : HasProd (fun p => (factor P p s)⁻¹) (eulerProduct (shifted P θ) (s - θ)) := by
  simpa only [Function.comp_def, exp_localLog a hs, Euler.eulerProduct_eq] using
    (Euler.summable_localLog (norm_shifted_le a) (s := s - θ) (by simp; linarith)).hasSum.cexp

end

variable (P)

theorem completed_eq (s : ℂ) : P.completed s = (P.gamma.map fun μ => Gammaℝ (s + μ)).prod * ∏' p, (factor P p s)⁻¹ := by
  simp only [completed, factor, Multiset.prod_map_inv]

theorem eventually_pos : ∀ᶠ s in right, ∀ μ ∈ P.gamma, 0 < (s + μ).re :=
  P.gamma.finite_toSet.eventually_all.2 fun μ _ => (eventually_gt (-μ.re)).mono fun s h => by simp; linarith

theorem eventually_gamma_ne : ∀ᶠ s in right, (P.gamma.map fun μ => Gammaℝ (s + μ)).prod ≠ 0 :=
  (eventually_pos P).mono fun s h => Multiset.prod_ne_zero fun m =>
    have ⟨μ, m, e⟩ := Multiset.mem_map.1 m
    Gammaℝ_ne_zero_of_re_pos (h μ m) e

variable {P} in
include a in
theorem eventually_completed_ne : ∀ᶠ s in right, P.completed s ≠ 0 := by
  filter_upwards [eventually_gamma_ne P, eventually_gt (θ + 1)] with s ne hs
  rw [completed_eq, (hasProd a hs).tprod_eq]
  exact mul_ne_zero ne (exp_ne_zero _)

def realPoles (z : ℂ) : ℤ := (P.gamma.map fun μ => gammaPole (z + μ)).sum

def poles (S : Finset Nat.Primes) (z : ℂ) : ℤ := realPoles P z + ∑ p ∈ S, ((P.roots p).count (((p : ℕ) : ℂ) ^ z) : ℤ)

theorem realPoles_eq_zero {z : ℂ} (h : ∀ μ ∈ P.gamma, Gammaℝ (z + μ) ≠ 0) : realPoles P z = 0 :=
  Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun μ m => gammaPole_eq_zero (h μ m))

theorem sum_ite (Z : Multiset ℂ) (β : ℂ) : (Z.map fun α => if β = α then (1 : ℤ) else 0).sum = Z.count β := by
  induction Z using Multiset.induction <;> simp [Multiset.count_cons, add_comm, *]

theorem hasOrder_factor (p : Nat.Primes) (z : ℂ) : HasOrder (factor P p) z ((P.roots p).count (((p : ℕ) : ℂ) ^ z)) := by
  rw [← sum_ite]
  refine HasOrder.prod (f := fun α s => 1 - α * ((p : ℕ) : ℂ) ^ (-s)) (fun α => ?_) _
  have ne (z : ℂ) : ((p : ℕ) : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.2 (.inl (cast_ne p))
  convert hasOrder_of_hasDerivAt ((((hasDerivAt_neg' z).const_cpow (.inl (cast_ne p))).const_mul α).const_sub 1) fun e => ?_ using 2
  · rw [sub_eq_zero, cpow_neg, eq_mul_inv_iff_mul_eq₀ (ne z), one_mul]
  · have : α ≠ 0 := fun k => by simp [k] at e
    exact neg_ne_zero.2 (mul_ne_zero this (mul_ne_zero (mul_ne_zero (ne _) (natCast_log ▸ log_ne p)) (by simp)))

variable {P} in
include a in
theorem exists_partial (h : P.HasEquation N) (S : Finset Nat.Primes) : ∃ f, Meromorphic f ∧
    (∀ᶠ s in right, HasProd (fun p => if p ∈ S then 1 else (factor P p s)⁻¹) (f s)) ∧
    ∀ z, ∃ n, HasOrder f z (n + poles P S z) ∧ HasOrder f (1 - conj z) (n + poles P S (1 - conj z)) := by
  obtain ⟨pos, Λ, ε, mero, eq, symm⟩ := h
  replace eq := eventually_right.2 eq
  have order := exists_hasOrder mero (by filter_upwards [eq, eventually_completed_ne a] with s e ne using e ▸ ne)
  let g s := (P.gamma.map fun μ => (Gammaℝ (s + μ))⁻¹).prod * ∏ p ∈ S, factor P p s
  have diff : Differentiable ℂ g :=
    (differentiable_prod (fun μ => differentiable_Gammaℝ_inv.comp (differentiable_id.add_const μ)) _).mul <|
      differentiable_prod (fun p => differentiable_prod (fun α =>
        ((differentiable_neg.const_cpow (.inl (cast_ne p))).const_mul α).const_sub 1) (P.roots p)) S.1
  have og z : HasOrder g z (poles P S z) := (HasOrder.prod (hasOrder_gamma z) _).mul (HasOrder.prod (hasOrder_factor P · z) S.1)
  refine ⟨fun s => Λ s * g s, mero.mul fun z => (diff.analyticAt z).meromorphicAt, ?_, fun z => ?_⟩
  · filter_upwards [eq, eventually_gamma_ne P, eventually_gt (θ + 1)] with s e ne hs
    convert (hasProd a hs).multipliable.hasProd.mul
      (hasProd_prod_of_ne_finset_one (s := S) (f := fun p => if p ∈ S then factor P p s else 1) fun _ h => if_neg h) using 1
    · ext p; split_ifs <;> simp [factor_ne a hs p]
    · simp only [e, completed_eq, g, Multiset.prod_map_inv, Finset.prod_ite_mem, Finset.inter_self]; field_simp
  obtain ⟨n, o⟩ := order (1 - conj z)
  refine ⟨n, .mul ?_ (og z), o.mul (og _)⟩
  have N0 : (N : ℂ) ≠ 0 := mod_cast pos.ne'
  have ε0 : ε ≠ 0 := fun e => (o.eventually_ne.and (of_codiscrete symm _)).exists.elim fun s k => k.1 (by simpa [e] using k.2)
  rw [← zero_add n]
  exact ((hasOrder_zero (f := fun s => ε * (N : ℂ) ^ (1 / 2 - s)) (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).const_cpow (.inl N0)))
    (mul_ne_zero ε0 (cpow_ne_zero_iff.2 (.inl N0)))).mul (o.comp (1 - conj ·) (norm_mirror z))).congr <|
      (of_codiscrete symm z).mono fun s e => by rw [e]; simp only [norm_mul, norm_conj]

variable {P} in
include a in
theorem exists_poles_eq (same : P.SameFactors Q) (h : P.HasEquation N) (k : Q.HasEquation M) (b : Q.IsBounded θ') (p) :
    ∃ S, p ∈ S ∧ ∀ z, poles P S z + poles Q S (1 - conj z) = poles Q S z + poles P S (1 - conj z) := by
  obtain ⟨S, hS⟩ := ((eventually_cofinite.1 same).insert p).exists_finset
  have eq q (out : q ∉ S) s : factor P q s = factor Q q s := by
    have sums : ∀ j > 0, P.powerSum q j = Q.powerSum q j := by_contra fun n => out ((hS q).2 (.inr n))
    have : P.roots q + .replicate (Q.roots q).card 0 = Q.roots q + .replicate (P.roots q).card 0 :=
      Linear.eq_of_powerSums fun | 0 => by simp [add_comm] | j + 1 => by simpa [powerSum] using sums _ j.succ_pos
    simpa [factor] using congrArg (fun Z => (Z.map fun α => 1 - α * ((q : ℕ) : ℂ) ^ (-s)).prod) this
  obtain ⟨f, mf, pf, of⟩ := exists_partial a h S
  obtain ⟨g, mg, pg, og⟩ := exists_partial b k S
  have same z := (eventually_eq mf mg (by
    filter_upwards [pf, pg] with s u v
    exact u.unique (v.congr_fun fun q => by split_ifs with m; exacts [rfl, by rw [eq q m]])) z).mono fun _ => congrArg norm
  refine ⟨S, (hS p).2 (.inl rfl), fun z => ?_⟩
  obtain ⟨n, u, u'⟩ := of z
  obtain ⟨m, v, v'⟩ := og z
  linarith [(u.congr (same _)).unique v, (u'.congr (same _)).unique v']

theorem eq_zero_of_mul_log {p q : Nat.Primes} (ne : q ≠ p) {m n : ℤ} (h : m * Real.log (q : ℕ) = n * Real.log (p : ℕ)) : m = 0 := by
  have : (q : ℕ) ^ m.natAbs = (p : ℕ) ^ n.natAbs := Nat.cast_injective (R := ℝ) <|
    Real.log_injOn_pos (Set.mem_Ioi.2 (Nat.cast_pos.2 (pow_pos q.2.pos _))) (Set.mem_Ioi.2 (Nat.cast_pos.2 (pow_pos p.2.pos _))) <| by
      simpa [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)] using congrArg abs h
  by_contra m0
  exact ne (Subtype.ext (Nat.prime_eq_prime_of_dvd_pow q.2 p.2 (this ▸ dvd_pow_self _ (Int.natAbs_ne_zero.2 m0))))

theorem eventually_poles {S : Finset Nat.Primes} {p} (mem : p ∈ S) (z : ℂ) : ∀ᶠ k : ℤ in cofinite,
    poles P S (z + (k * (2 * Real.pi / Real.log (p : ℕ)) : ℝ) * I) = (P.roots p).count (((p : ℕ) : ℂ) ^ z) := by
  have l0 := ofReal_ne_zero.1 (log_ne p)
  generalize hT : 2 * Real.pi / Real.log (p : ℕ) = T
  have T0 : T ≠ 0 := by rw [← hT]; positivity
  have other (q : Nat.Primes) (ne : q ≠ p) : Function.Injective fun k : ℤ => ((q : ℕ) : ℂ) ^ (z + (k * T : ℝ) * I) := fun k l e => by
    simp only [cpow_eq, exp_eq_exp_iff_exists_int] at e
    obtain ⟨n, e⟩ := e
    refine sub_eq_zero.1 (eq_zero_of_mul_log ne (n := n) (mul_right_cancel₀ T0 ?_))
    rw [div_eq_iff l0] at hT
    generalize Real.log (q : ℕ) = x at e
    have := congrArg im e
    simp at this
    push_cast
    linear_combination this + n * hT
  have real (μ : ℂ) : Function.Injective fun k : ℤ => (z + (k * T : ℝ) * I + μ).im := fun k l e => by simpa [T0] using e
  filter_upwards [P.gamma.finite_toSet.eventually_all.2 fun μ _ => (real μ).tendsto_cofinite.eventually (eventually_cofinite_ne 0),
    (eventually_all_finset S).2 fun q _ => eventually_imp_distrib_left.2 fun ne =>
      (other q ne).tendsto_cofinite.eventually (P.roots q).finite_toSet.eventually_cofinite_notMem] with k u v
  rw [poles, realPoles_eq_zero P fun μ m e => (Gammaℝ_eq_zero_iff.1 e).elim fun n e => u μ m (by rw [e]; simp), zero_add,
    Finset.sum_eq_single_of_mem p mem fun q m ne => by rw [Multiset.count_eq_zero_of_notMem (v q m ne)]; rfl]
  congr 2
  rw [cpow_eq, cpow_eq, exp_eq_exp_iff_exists_int, ← hT]
  have := log_ne p
  generalize Real.log (p : ℕ) = x at this
  exact ⟨k, by push_cast; field_simp⟩

end Factors

open Factors

theorem hasEquation_zero : (0 : Parameter 𝔔).HasEquation 1 :=
  ⟨one_pos, fun _ => 1, 1, fun z => .const 1 z, ⟨0, by simp [completed]⟩, .of_forall (by simp)⟩

theorem HasEquation.add (h : P.HasEquation N) (k : Q.HasEquation M) (a : P.IsBounded θ) (b : Q.IsBounded θ') :
    (P + Q).HasEquation (N * M) := by
  obtain ⟨pos, Λ, ε, mero, eq, symm⟩ := h
  obtain ⟨pos', Λ', ε', mero', eq', symm'⟩ := k
  refine ⟨mul_pos pos pos', fun s => Λ s * Λ' s, ε * ε', mero.mul mero', eventually_right.1 ?_, ?_⟩
  · filter_upwards [eventually_right.2 eq, eventually_right.2 eq', eventually_gt (θ + 1), eventually_gt (θ' + 1)] with s e e' u v
    rw [e, e', completed_eq, completed_eq, completed_eq, mul_mul_mul_comm, ← (hasProd a u).multipliable.tprod_mul (hasProd b v).multipliable]
    simp only [factor, gamma_add, roots_add, Multiset.map_add, Multiset.prod_add, mul_inv]
  · filter_upwards [symm, symm'] with s e e'
    rw [e, e', Nat.cast_mul, natCast_mul_natCast_cpow, map_mul]; ring

theorem SameFactors.count_roots (same : P.SameFactors Q) (h : P.HasEquation N) (k : Q.HasEquation M) (a : P.IsBounded θ)
    (b : Q.IsBounded θ') (p : Nat.Primes) (β : ℂ) :
    (P.roots p).count β + (Q.roots p).count ((p : ℕ) / conj β) = (Q.roots p).count β + (P.roots p).count ((p : ℕ) / conj β) := by
  rcases eq_or_ne β 0 with rfl | ne
  · simp [add_comm]
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, ((p : ℕ) : ℂ) ^ z = β := ⟨log β / Real.log (p : ℕ), by rw [cpow_eq, mul_div_cancel₀ _ (log_ne p), exp_log ne]⟩
  obtain ⟨S, mem, eq⟩ := exists_poles_eq a same h k b p
  obtain ⟨n, ⟨e₁, e₂⟩, e₃, e₄⟩ := (((eventually_poles P mem z).and (eventually_poles Q mem z)).and
    ((eventually_poles P mem (1 - conj z)).and (eventually_poles Q mem (1 - conj z)))).exists
  generalize n * (2 * Real.pi / Real.log (p : ℕ)) = t at *
  have := eq (z + t * I)
  rw [show 1 - conj (z + t * I) = 1 - conj z + t * I by simp; ring, e₁, e₂, e₃, e₄, cpow_mirror] at this
  exact_mod_cast this

theorem SameFactors.gamma_eq (same : P.SameFactors Q) (h : P.HasEquation N) (k : Q.HasEquation M) (a : P.IsBounded θ)
    (b : Q.IsBounded θ') (left : ∀ μ ∈ P.gamma + Q.gamma, -(1 / 2) < μ.re) : P.gamma = Q.gamma := by
  obtain ⟨S, -, eq⟩ := exists_poles_eq a same h k b default
  have zero (z : ℂ) (ge : 1 / 2 ≤ z.re) : realPoles P z = realPoles Q z := by
    have ne μ m : Gammaℝ (z + μ) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; linarith [left μ m])
    rw [realPoles_eq_zero P fun μ m => ne μ (by simp [m]), realPoles_eq_zero Q fun μ m => ne μ (by simp [m])]
  have all z : realPoles P z = realPoles Q z := (le_total _ _).elim (zero z) fun le => by
    have u := congrArg (Nat.cast (R := ℤ)) (Finset.sum_congr (Eq.refl S) fun p _ => same.count_roots h k a b p (((p : ℕ) : ℂ) ^ z))
    have v := eq z
    simp only [← cpow_mirror, Finset.sum_add_distrib, Nat.cast_add, Nat.cast_sum, poles] at u v
    linarith [zero (1 - conj z) (by simp; linarith)]
  have step (P : Parameter 𝔔) μ : realPoles P (-μ) = realPoles P (-μ + 2) + P.gamma.count μ := by
    rw [← sum_ite, realPoles, realPoles, ← Multiset.sum_map_add]
    congr! 2 with ν
    rw [gammaPole_eq, add_right_comm]; simp only [neg_add_eq_zero]
  ext μ
  linarith [step P μ, step Q μ, all (-μ), all (-μ + 2)]

end FontaineMazurTheory.Local.Parameters.Parameter
