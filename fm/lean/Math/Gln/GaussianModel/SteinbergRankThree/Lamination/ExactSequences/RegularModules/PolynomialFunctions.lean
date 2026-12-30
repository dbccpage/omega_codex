import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace SteinbergRankThree.Lam

open Filter Set Polynomial Topology

def PolyOn (n : ℕ) (s : Set ℝ) (f : ℝ → ℝ) : Prop := ∃ p : Polynomial ℝ, p.degree < n ∧ ∀ v ∈ s, f v = p.eval v

variable {n n' : ℕ} {s t : Set ℝ} {f g : ℝ → ℝ} {a v : ℝ} {p q : ℝ[X]}

theorem PolyOn.congr (h : PolyOn n s f) (e : EqOn f g s) : PolyOn n s g := h.imp fun _ k => ⟨k.1, fun v m => e m ▸ k.2 v m⟩

theorem PolyOn.mono (h : PolyOn n s f) (l : n ≤ n') (u : t ⊆ s) : PolyOn n' t f :=
  h.imp fun _ k => ⟨k.1.trans_le (mod_cast l), fun v m => k.2 v (u m)⟩

theorem PolyOn.add : PolyOn n s f → PolyOn n s g → PolyOn n s fun v => f v + g v :=
  fun ⟨p, a, b⟩ ⟨q, c, d⟩ => ⟨p + q, (degree_add_le p q).trans_lt (max_lt a c), by simp_all⟩

theorem PolyOn.sub : PolyOn n s f → PolyOn n s g → PolyOn n s fun v => f v - g v :=
  fun ⟨p, a, b⟩ ⟨q, c, d⟩ => ⟨p - q, (degree_sub_le p q).trans_lt (max_lt a c), by simp_all⟩

theorem PolyOn.const_mul (h : PolyOn n s f) (c : ℝ) : PolyOn n s fun v => c * f v :=
  let ⟨p, a, b⟩ := h
  ⟨c • p, (degree_smul_le c p).trans_lt a, by simp_all⟩

theorem degree_comp_affine_lt (d : p.degree < n) (a b : ℝ) : (p.comp (C a + C b * X)).degree < n := by
  obtain rfl | z := eq_or_ne p 0
  · simp
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_comp_le.trans_lt ?_))
  exact (mul_le_of_le_one_right' (add_comm (C a) _ ▸ natDegree_linear_le)).trans_lt ((natDegree_lt_iff_degree_lt z).2 d)

theorem PolyOn.affine (h : PolyOn n s f) (a b : ℝ) (u : ∀ v ∈ t, a + b * v ∈ s) : PolyOn n t fun v => f (a + b * v) :=
  let ⟨_, d, e⟩ := h
  ⟨_, degree_comp_affine_lt d a b, fun v m => by simpa using e _ (u v m)⟩

theorem poly_eq_of_frequently (h : ∃ᶠ v in atTop, p.eval v = q.eval v) : p = q :=
  eq_of_infinite_eval_eq p q (frequently_cofinite_iff_infinite.1 (h.filter_mono atTop_le_cofinite))

theorem PolyOn.eqOn (h : PolyOn n s f) (k : PolyOn n' s g) (m : s ∈ atTop) (e : ∃ᶠ v in atTop, f v = g v) : EqOn f g s := by
  obtain ⟨p, -, a⟩ := h
  obtain ⟨q, -, b⟩ := k
  obtain rfl : p = q := poly_eq_of_frequently ((e.and_eventually m).mono fun v k => by rw [← a v k.2, ← b v k.2, k.1])
  exact fun v m => (a v m).trans (b v m).symm

theorem polyOn_Ioi (h : ∀ b > a, PolyOn n (Ici 0) fun v => f (b + v)) : PolyOn n (Ioi a) f := by
  have k {b} (l : a < b) : PolyOn n (Ici b) f := by simpa using (h b l).affine (t := Ici b) (-b) 1 (by simp)
  obtain ⟨p, d, e⟩ := k (lt_add_one a)
  exact ⟨p, d, fun v l => (k l).eqOn (g := p.eval) ⟨p, d, fun _ _ => rfl⟩ (Ici_mem_atTop v) (eventually_atTop.2 ⟨_, e⟩).frequently self_mem_Ici⟩

theorem PolyOn.of_le (h : PolyOn n s f) (m : s ∈ atTop) {C : ℝ} {d : ℕ} (l : ∃ᶠ v in atTop, |f v| ≤ C * v ^ d) : PolyOn (d + 1) s f := by
  obtain ⟨p, -, e⟩ := h
  refine ⟨p, (le_of_not_gt fun k => ?_).trans_lt (Nat.cast_lt.2 d.lt_add_one), e⟩
  obtain ⟨v, l, m, o, k⟩ := (l.and_eventually (Eventually.and m ((eventually_gt_atTop 0).and
    ((abs_div_tendsto_atTop_atTop_of_degree_gt p (X ^ d) (by rwa [degree_X_pow]) (by simp)).eventually_gt_atTop C)))).exists
  rw [← e v m, abs_div, eval_pow, eval_X, abs_of_pos (pow_pos o d), lt_div_iff₀ (pow_pos o d)] at k
  exact k.not_ge l

theorem PolyOn.eq_sum {ι : Type*} [DecidableEq ι] {t : Finset ι} {x : ι → ℝ} (h : PolyOn n s f) (c : t.card = n) (i : InjOn x t)
    (u : ∀ k ∈ t, x k ∈ s) (m : v ∈ s) : f v = ∑ k ∈ t, f (x k) * (Lagrange.basis t x k).eval v := by
  obtain ⟨p, d, e⟩ := h
  rw [e v m, Lagrange.eq_interpolate (f := p) i (c ▸ d), Lagrange.interpolate_apply, eval_finsetSum]
  exact Finset.sum_congr rfl fun k m => by simp [e _ (u k m)]

def PolySteps (n : ℕ) (f : ℝ → ℝ) : Prop := ∀ v ≥ 0, ∀ w > 0, PolyOn n (range Nat.cast) fun k => f (v + w * k)

theorem polySteps_of_fwdDiff (h : ∀ v ≥ 0, ∀ w > 0, (fwdDiff w)^[n] f v = 0) : PolySteps n f := fun v p w o => by
  have z {j} (l : n ≤ j) : ∀ v ≥ 0, (fwdDiff w)^[j] f v = 0 := by
    induction j, l using Nat.le_induction with
    | base => exact fun v p => h v p w o
    | succ j _ ih => exact fun v p => by rw [Function.iterate_succ_apply', fwdDiff, ih v p, ih _ (by positivity), sub_self]
  refine ⟨∑ j ∈ .range n, ((fwdDiff w)^[j] f v / j.factorial) • descPochhammer ℝ j,
    mem_degreeLT.1 (sum_mem fun j m => Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_le_natDegree.trans_lt (by simpa using m)))), ?_⟩
  rintro _ ⟨k, rfl⟩
  trans ∑ j ∈ .range n, k.choose j • (fwdDiff w)^[j] f v
  · simp only [← nsmul_eq_mul', shift_eq_sum_fwdDiff_iter]
    exact Finset.sum_congr_of_eq_on_inter (fun j _ l => by rw [z (by simpa using l) v p, smul_zero])
      (fun j _ l => by rw [Nat.choose_eq_zero_of_lt (by grind), zero_smul]) fun _ _ _ => rfl
  · simp only [eval_finsetSum, eval_smul, nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div, smul_eq_mul, div_mul_comm]

theorem PolySteps.eq_zero (h : PolySteps n f) (z : ∀ k : ℕ, f k = 0) (p : 0 ≤ v) {C} (b : ∀ x ∈ Icc 0 (v + n), |f x| ≤ C) : f v = 0 := by
  have r {N : ℕ} (o : 0 < N) (k : ℕ) : f (k / N) = 0 := by
    obtain ⟨q, -, e⟩ := h 0 le_rfl (N : ℝ)⁻¹ (by positivity)
    obtain rfl : q = 0 := poly_eq_of_frequently ((tendsto_natCast_atTop_atTop.const_mul_atTop (Nat.cast_pos.2 o)).frequently (.of_forall fun j => by
      simpa [o.ne', z] using (e _ ⟨N * j, rfl⟩).symm))
    simpa [inv_mul_eq_div] using e _ ⟨k, rfl⟩
  let L (k x) := (Lagrange.basis (.range n) (Nat.cast : ℕ → ℝ) k).eval x
  have c : Tendsto (fun x => ∑ k ∈ .range n, C * |L k 0 - L k x|) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine abs_nonpos_iff.1 (ge_of_tendsto (c.comp tendsto_inv_atTop_nhds_zero_nat) ((eventually_gt_atTop 0).mono fun N o => ?_))
  obtain ⟨w, u, l, y⟩ : ∃ w > 0, w ≤ 1 ∧ f (v + w / N) = 0 := ⟨⌊v * N⌋₊ + 1 - v * N, sub_pos.2 (Nat.lt_floor_add_one _),
    by linarith [Nat.floor_le (show 0 ≤ v * N by positivity)], by convert r o (⌊v * N⌋₊ + 1) using 2; push_cast; field⟩
  obtain ⟨q, d, e⟩ := h v p (w / N) (by positivity)
  simp only [forall_mem_range] at e
  have i (x : ℝ) : q.eval (0 + N * x) = ∑ k ∈ .range n, q.eval (0 + N * (k : ℝ)) * L k x :=
    (PolyOn.affine (s := univ) (t := univ) (f := q.eval) ⟨q, d, fun _ _ => rfl⟩ 0 N (by simp)).eq_sum (Finset.card_range n)
      Nat.cast_injective.injOn (by simp) trivial
  have k : f v = q.eval (0 + N * 0 : ℝ) - q.eval (0 + N * (N : ℝ)⁻¹) := by simpa [o.ne', y] using congr($(e 0) - $(e 1))
  rw [k, i, i, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j m => ?_)
  have m : (j : ℝ) < n := mod_cast Finset.mem_range.1 m
  rw [← mul_sub, abs_mul, zero_add, ← Nat.cast_mul, ← e, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  gcongr
  exact b _ ⟨by positivity, by nlinarith [j.cast_nonneg (α := ℝ)]⟩

theorem PolySteps.polyOn (h : PolySteps n f) (b : ∀ a ≥ 0, ∃ C, ∀ v ∈ Icc 0 a, |f v| ≤ C) : PolyOn n (Ici 0) f := by
  obtain ⟨p, d, e⟩ := h 0 le_rfl 1 one_pos
  refine ⟨p, d, fun v (l : 0 ≤ v) => sub_eq_zero.1 ?_⟩
  obtain ⟨C, b⟩ := b (v + n) (by positivity)
  obtain ⟨D, c⟩ := (isCompact_Icc (a := 0) (b := v + n)).exists_bound_of_continuousOn p.continuousOn
  exact PolySteps.eq_zero (f := fun v => f v - p.eval v) (fun v l w o => (h v l w o).sub ⟨_, degree_comp_affine_lt d v w, by simp⟩)
    (by simpa [sub_eq_zero] using e) l fun x m => (abs_sub _ _).trans (add_le_add (b x m) (c x m))

variable {ι : Type*} [DecidableEq ι] {S : ι → Set ℝ} {F : (ι → ℝ) → ℝ}

theorem degreeOf_toMvPolynomial_le (p : ℝ[X]) (i j : ι) : (p.toMvPolynomial i).degreeOf j ≤ if j = i then p.natDegree else 0 := by
  rw [toMvPolynomial, aeval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k m => ?_)
  grw [MvPolynomial.smul_eq_C_mul, MvPolynomial.degreeOf_C_mul_le, MvPolynomial.degreeOf_pow_le, MvPolynomial.degreeOf_X]
  grind

variable [Finite ι]

theorem exists_mvPolynomial_of_polyOn (u : ∀ i, (S i).Infinite)
    (h : ∀ x, (∀ i, x i ∈ S i) → ∀ i, PolyOn n (S i) fun v => F (Function.update x i v)) :
    ∃ p : MvPolynomial ι ℝ, (∀ i, p.degreeOf i ≤ n - 1) ∧ ∀ x, (∀ i, x i ∈ S i) → F x = MvPolynomial.eval x p := by
  have := Fintype.ofFinite ι
  choose y b using fun i => (u i).nonempty
  suffices ∀ T : Finset ι, ∃ p : MvPolynomial ι ℝ, (∀ i, p.degreeOf i ≤ if i ∈ T then n - 1 else 0) ∧
    ∀ x, (∀ i, x i ∈ S i) → F (T.piecewise x y) = MvPolynomial.eval x p by simpa using this .univ
  intro T
  induction T using Finset.induction_on generalizing y with
  | empty => exact ⟨.C (F y), by simp, by simp⟩
  | insert i T o ih =>
    obtain ⟨t, m, c⟩ := (u i).exists_subset_card_eq n
    choose! p d e using fun a (l : a ∈ S i) => ih (Function.update y i a) (by grind)
    refine ⟨∑ a ∈ t, p a * (Lagrange.basis t id a).toMvPolynomial i, fun j => ?_, fun x k => ?_⟩
    · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a l => ?_)
      grw [MvPolynomial.degreeOf_mul_le, d a (m l), degreeOf_toMvPolynomial_le, Lagrange.natDegree_basis (injOn_id _) l]
      grind
    · rw [Finset.piecewise_insert, map_sum]
      refine ((h _ (by grind [Finset.piecewise]) i).eq_sum c (injOn_id _) m (k i)).trans (Finset.sum_congr rfl fun a l => ?_)
      rw [id, Finset.update_piecewise_of_notMem _ _ _ o, e a (m l) x k, map_mul, MvPolynomial.eval_toMvPolynomial]

theorem polyOn_ray (u : ∀ i, (S i).Infinite) (h : ∀ x, (∀ i, x i ∈ S i) → ∀ i, PolyOn n (S i) fun v => F (Function.update x i v))
    (a b : ι → ℝ) (m : ∀ v ∈ s, ∀ i, a i + b i * v ∈ S i) : ∃ n', PolyOn n' s fun v => F fun i => a i + b i * v := by
  obtain ⟨p, -, e⟩ := exists_mvPolynomial_of_polyOn u h
  refine ⟨_, p.aeval fun i => C (a i) + C (b i) * X, degree_le_natDegree.trans_lt (Nat.cast_lt.2 (Nat.lt_add_one _)), fun v k => ?_⟩
  rw [← coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  simpa using e _ (m v k)

end SteinbergRankThree.Lam
