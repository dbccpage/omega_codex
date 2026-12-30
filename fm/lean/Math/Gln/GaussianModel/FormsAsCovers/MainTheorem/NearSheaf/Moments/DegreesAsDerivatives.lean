import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.Lattice
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.IntersectionNumbers

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves Fibres Finset Polynomial

variable {P : Type} {T : Sheaves P} {u D : P → ℝ} {χ : T.Ob → ℝ} {M : T.Ob} {a c : ℝ}

theorem eq_of_naturals {p q : ℝ[X]} (h : ∀ n : ℕ, p.eval ↑n = q.eval ↑n) : p = q :=
  eq_of_infinite_eval_eq p q (Set.infinite_of_injective_forall_mem Nat.cast_injective h)

theorem op_line (t : T.IsTest (fun _ => True) a χ) (m : u ∈ T.Div) {q : ℝ[X]} (h : ∀ n : ℕ, χ (T.twist (n • u) M) = q.eval ↑n) : T.op (.X u) χ M = q.coeff 1 := by
  obtain ⟨p, slope, log⟩ : ∃ p : ℝ[X], p.derivative.eval 1 = -1 ∧ ∀ v, T.log (-v) = aeval (T.shift v) p :=
    ⟨(X * (exists_logPoly (2 * T.C)).choose).comp (1 - X),
      by simp [← coeff_zero_eq_eval_zero, coeff_logPoly (n := 2 * T.C) (by linarith [T.one_le])], by simp [Sheaves.log, todd, aeval_comp]⟩
  have power (k : ℕ) : T.shift (k • u) = T.shift u ^ k := by
    induction k with
    | zero => rw [zero_smul, shift_zero, pow_zero]
    | succ k ih => rw [succ_nsmul, shift_add (nsmul_mem m k) m, ih, pow_succ]
  have : ∑ k ∈ p.support, C (p.coeff k) * q.comp (C (k : ℝ) * X) = C (-T.op (.X u) χ M) * X := eq_of_naturals fun n => by
    have := thick_top.op_X_smul t (M := M) trivial m (-n)
    rw [neg_smul, op_X, log, Nat.cast_smul_eq_nsmul, power, aeval_def, eval₂_eq_sum, sum_def] at this
    rw [sum_congr rfl fun k _ => show _ = p.coeff k • T.shift ((n * k) • u) by rw [Algebra.smul_def, power, pow_mul]] at this
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, act_shift (nsmul_mem m _), h] at this
    simp only [eval_finsetSum, eval_mul, eval_C, eval_comp, eval_X]
    simp only [Nat.cast_mul, mul_comm (n : ℝ), smul_eq_mul] at this; linarith
  replace this := congrArg (coeff · 1) this
  simp only [finsetSum_coeff, coeff_C_mul, comp_C_mul_X_coeff, pow_one, coeff_X_one, mul_left_comm _ (q.coeff 1), ← mul_sum] at this
  simp only [derivative_eval, sum_def, one_pow, mul_one] at slope
  rw [slope] at this; linarith

theorem exists_binomial {A : Type*} [CommRing A] [Algebra ℝ A] (Λ : A →ₗ[ℝ] ℝ) (c a b : A) (j : ℕ) :
    ∃ q : ℝ[X], (∀ n : ℕ, Λ (c * (n • b + a) ^ (j + 1)) / (j + 1).factorial = q.eval ↑n) ∧ q.coeff 1 = Λ (c * b * a ^ j) / j.factorial := by
  refine ⟨∑ k ∈ range (j + 2), monomial k ((j + 1).choose k * Λ (c * b ^ k * a ^ (j + 1 - k)) / (j + 1).factorial), fun n => ?_, ?_⟩
  · rw [add_pow, mul_sum, map_sum, sum_div, eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    rw [show c * ((n • b) ^ k * a ^ (j + 1 - k) * (j + 1).choose k) = (n ^ k * (j + 1).choose k) • (c * b ^ k * a ^ (j + 1 - k)) by simp only [nsmul_eq_mul]; push_cast; ring,
      map_nsmul, nsmul_eq_mul, eval_monomial]
    push_cast; ring
  · simp [finsetSum_coeff, coeff_monomial, Nat.factorial_succ]; field_simp

theorem todd_cancel (add : T.Additive (fun _ => True) χ) (m : u ∈ T.Div) (h : ∀ g ∈ T.Div, T.act (T.todd u) χ (T.twist g M) = c) : ∀ g ∈ T.Div, χ (T.twist g M) = c := by
  have nil : IsNilpotent (Ideal.Quotient.mk T.triv ((1 - T.shift (-u)) * aeval (1 - T.shift (-u)) (exists_logPoly (2 * T.C)).choose.divX)) :=
    ⟨2 * T.C, by rw [← map_pow, mul_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (pow_mem_triv _))⟩
  obtain ⟨y, e⟩ := nil.isUnit_add_one.exists_left_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  replace e : y * T.todd u - 1 ∈ T.triv := by
    rw [← Ideal.Quotient.eq, todd, ← X_mul_divX_add (exists_logPoly _).choose, coeff_logPoly (by linarith [T.one_le])]
    simpa only [map_mul, map_add, map_one, aeval_X] using e
  replace e N : T.act y (T.act (T.todd u) χ) N = χ N := by simpa [sub_eq_zero] using thick_top.act_triv (M := N) e add trivial
  obtain ⟨b, k⟩ : ∃ b, ∀ g ∈ T.Div, T.act y (T.act (T.todd u) χ) (T.twist g M) = b := by
    clear * - h
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y a b => exact ⟨a.choose + b.choose, fun g m => by rw [map_add, ← a.choose_spec g m, ← b.choose_spec g m]; rfl⟩
    | single v r => exact ⟨r * c, fun g m => by rw [act_single, ← T.twist_add v.2 m, h _ (add_mem v.2 m)]⟩
  simp only [e] at k
  refine fun g x => (k g x).trans (.trans (.symm ?_) (h g x))
  refine todd_const (Q := fun N => ∃ g ∈ T.Div, T.twist g M = N) m ?_ (by simpa) _ ⟨g, x, rfl⟩
  rintro _ ⟨g, x, rfl⟩; exact ⟨_, add_mem (neg_mem m) x, T.twist_add (neg_mem m) x M⟩

theorem res_scale (e : T.Eff D) (t : T.IsTest (T.LiesOn D) a χ) (pos : 0 ≤ c) : T.res (c • D) χ M = c * T.res D χ M := by
  have eff {c : ℝ} (p : 0 ≤ c) : T.Eff (c • D) := ⟨T.Div.smul_mem c e.1, smul_nonneg p e.2⟩
  have test {c : ℝ} (p : 0 ≤ c) := t.mono (Q' := fun N => True ∧ T.LiesOn (c • D) N) fun _ n => n.2.of_smul p
  have add {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : T.res ((x + y) • D) χ M = T.res (x • D) χ M + T.res (y • D) χ M :=
    add_smul x y D ▸ thick_top.res_add (eff p) (eff q) (add_smul x y D ▸ (test (add_nonneg p q)).1) trivial
  have mul {x : ℝ} (p : 0 ≤ x) (n : ℕ) : T.res ((n * x) • D) χ M = n * T.res (x • D) χ M := by
    induction n with
    | zero => simpa using add le_rfl le_rfl
    | succ n ih => rw [Nat.cast_succ, add_one_mul, add (by positivity) p, ih, add_one_mul]
  obtain ⟨R, one, dom⟩ := exists_dom e.1
  refine sub_eq_zero.1 (eq_zero_of_bounded (b := T.price R ^ 2 * a * T.mass M + 1 * |T.res D χ M|) fun n => ?_)
  obtain ⟨k, x, p, l, eq⟩ : ∃ (k : ℕ) (x : ℝ), 0 ≤ x ∧ x ≤ 1 ∧ n * c = k * 1 + x :=
    ⟨⌊n * c⌋₊, n * c - ⌊n * c⌋₊, sub_nonneg.2 (Nat.floor_le (by positivity)), by linarith [Nat.lt_floor_add_one (n * c)], by ring⟩
  rw [← abs_of_nonneg p] at l
  rw [mul_sub, ← mul pos, ← mul_assoc, eq, add (by positivity) p, mul zero_le_one, one_smul, mul_one, add_mul, add_sub_add_left_eq_sub]
  grw [abs_sub, abs_mul, l, (thick_top.isTest_res (eff p) (test p) one (one_mul R ▸ dom.smul l)).le trivial]

variable [Grand.Limit.Divisors P] {d : ℕ} [NeZero d]

omit [Grand.Limit.Divisors P] in
theorem nef_pow_null (real : IsTrue d T) (m : u ∈ T.Nef) : .X u ^ (d + 1) ∈ (thick_top (T := T)).null := by
  refine thick_top.mem_null.2 fun a χ t M _ => ?_
  obtain ⟨N, rfl, zero, ext⟩ : ∃ N : ℕ → T.Ob, N 0 = M ∧ T.mass (N (d + 1)) = 0 ∧ ∀ k, T.Ext (T.twist (-u) (N k)) (N k) (N (k + 1)) := by
    obtain ⟨_, _, _, F, H, _, _, _, _, rfl⟩ := real
    obtain ⟨N, e, z, t⟩ := (F.cox H).toAmple.koszul ((F.cox H).deg_mem m) (Cox.IsomorphismClass.out M)
    refine ⟨fun k => Cox.ob (N k), (congrArg _ e).trans (Cox.isoClass_out M), Cox.mass_isoClass.trans (RamanujanBound.FinPart.isNorm.zero (z _ le_rfl)), fun k => ?_⟩
    change ((Cox.ob (N k)).twist ((F.cox H).deg (-u))).Ext (Cox.ob _) (Cox.ob _)
    simpa only [Cox.twist_isoClass, Cox.ext_ob_iff_isExt, map_neg] using t k
  have key (k : ℕ) (χ) (add : T.Additive (fun _ => True) χ) : T.act ((1 - T.shift (-u)) ^ k) χ (N 0) = χ (N k) := by
    induction k generalizing χ with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, ih _ (thick_top.additive_act add _)]
      simp [act_shift (neg_mem (T.mem_div m)), add (ext k)]
  rw [op_apply, map_pow, MvPolynomial.aeval_X, Sheaves.log, mul_pow, map_mul, Module.End.mul_apply, key _ _ (thick_top.additive_act t.1 _)]
  exact (thick_top.additive_act t.1 _).zero trivial zero

omit [Grand.Limit.Divisors P] in
theorem prod_null (real : IsTrue d T) {l : List (P → ℝ)} (mem : ∀ u ∈ l, u ∈ T.Div) (top : l.length = d + 1) : (l.map .X).prod ∈ (thick_top (T := T)).null := by
  let x (u : P → ℝ) := Ideal.Quotient.mk (thick_top (T := T)).null (.X u)
  have add {u v} (a : u ∈ T.Div) (b : v ∈ T.Div) : x (u + v) = x u + x v :=
    Ideal.Quotient.eq.2 (thick_top.mem_null.2 fun _ χ t M _ => by simpa [sub_eq_zero] using thick_top.op_X_add t.1 (M := M) trivial a b)
  have key (l : List (P → ℝ)) (mem : ∀ u ∈ l, u ∈ T.Div) (j) (e : l.length + j = d + 1) : ∀ v ∈ T.Nef, (l.map x).prod * x v ^ j = 0 := by
    induction l generalizing j with
    | nil => obtain rfl : j = d + 1 := by simpa using e
             exact fun v m => (one_mul _).trans (Ideal.Quotient.eq_zero_iff_mem.2 (nef_pow_null real m))
    | cons u l ih =>
      intro v m
      rw [List.forall_mem_cons] at mem
      have nef w (k : w ∈ T.Nef) : (l.map x).prod * x w * x v ^ j = 0 := (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun Λ => by
        obtain ⟨q, value, slope⟩ := exists_binomial Λ (l.map x).prod (x v) (x w) j
        have sum (n : ℕ) : n • x w + x v = x (n • w + v) := by
          induction n with
          | zero => simp
          | succ n ih => rw [succ_nsmul', succ_nsmul', add_assoc, add_assoc, ih, add (T.mem_div k) (T.mem_div (add_mem (nsmul_mem k n) m))]
        obtain rfl : q = 0 := eq_of_naturals fun n => by rw [← value, sum, ih mem.2 _ (by grind) _ (add_mem (nsmul_mem k n) m)]; simp
        simpa [Nat.factorial_ne_zero] using slope.symm
      obtain ⟨w, p, q⟩ := mem_span_cone.1 mem.1
      have := nef _ q
      rw [add (T.mem_div p) mem.1] at this
      rw [List.map_cons, List.prod_cons]; linear_combination this - nef w p
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_list_prod, List.map_map]
  exact (mul_one _).symm.trans (pow_zero (x 0) ▸ key l mem 0 top 0 (zero_mem _))

theorem op_twist (real : IsTrue d T) (t : T.IsTest (fun _ => True) a χ) {l : List (P → ℝ)} (mem : ∀ u ∈ l, u ∈ T.Div) (top : l.length = d) (m : u ∈ T.Div) :
    T.op (l.map .X).prod χ (T.twist u M) = T.op (l.map .X).prod χ M := by
  have zero := prod_null real (List.forall_mem_cons.2 ⟨neg_mem m, mem⟩) (by simpa)
  have := todd_cancel (M := M) (c := 0) (thick_top.additive_act (thick_top.additive_op t.1 (l.map .X).prod) (1 - T.shift u)) (neg_mem m) (fun g _ => by
    have := thick_top.mem_null.1 zero t (M := T.twist g M) trivial
    rwa [List.map_cons, List.prod_cons, op_mul, op_X, Sheaves.log, neg_neg, mul_comm, map_mul] at this) 0 (zero_mem _)
  symm; simpa [T.twist_zero, act_shift m, sub_eq_zero] using this

end FormsAsCovers.Summit.Near
