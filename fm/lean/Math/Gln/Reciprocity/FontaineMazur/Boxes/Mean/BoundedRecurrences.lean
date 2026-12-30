import Gln.ForMathlib.NumberTheory.SixExponentials.Theorems
import Mathlib

noncomputable section

open Polynomial Filter Topology

namespace FontaineMazurTheory.Boxes.Mean

def shift (h : ℝ) : Module.End ℂ (ℝ → ℂ) := LinearMap.funLeft ℂ ℂ (· + h)

variable {c : ℝ → ℂ} {h h' : ℝ} {P : ℂ[X]} {V : Submodule ℂ (ℝ → ℂ)}

@[simp] theorem shift_apply (h : ℝ) (c : ℝ → ℂ) (u : ℝ) : shift h c u = c (u + h) := rfl

theorem shift_pow (h : ℝ) (n : ℕ) : shift h ^ n = shift (n * h) := by
  induction n with
  | zero => ext; simp
  | succ n ih => rw [pow_succ, ih]; ext; simp [add_mul, add_assoc]

theorem shift_comm (h h' : ℝ) (c : ℝ → ℂ) : shift h (shift h' c) = shift h' (shift h c) := by
  ext; simp [add_right_comm]

theorem aeval_shift (h : ℝ) (P : ℂ[X]) (c : ℝ → ℂ) :
    aeval (shift h) P c = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • shift (j * h) c := by
  simp [aeval_eq_sum_range, shift_pow]

theorem exists_eigenfunction (stable : ∀ h, ∀ c ∈ V, shift h c ∈ V) (mem : c ∈ V) (ne : c ≠ 0) (hP : P ≠ 0)
    (kills : aeval (shift h) P c = 0) : ∃ c' ∈ V, c' ≠ 0 ∧ ∃ μ : ℂ, shift h c' = μ • c' := by
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, aeval_C, Module.End.mul_apply,
    Module.algebraMap_end_apply, smul_eq_zero_iff_right (leadingCoeff_ne_zero.2 hP)] at kills
  generalize P.roots = s at kills
  induction s using Multiset.induction generalizing c with
  | empty => exact (ne (by simpa using kills)).elim
  | cons μ s ih =>
    by_cases e : shift h c - μ • c = 0
    · exact ⟨c, mem, ne, μ, sub_eq_zero.1 e⟩
    · refine ih (sub_mem (stable h c mem) (V.smul_mem μ mem)) e ?_
      rwa [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, map_sub, aeval_X, aeval_C] at kills

theorem exists_eq_exp (cont : Continuous c) (one : c 0 = 1) (mul : ∀ h u, c (u + h) = c h * c u) :
    ∃ s : ℂ, c = fun u : ℝ => Complex.exp (s * u) := by
  have F (u) := (cont.integral_hasStrictDerivAt 0 u).hasDerivAt
  obtain ⟨δ, ne⟩ : ∃ δ, ∫ t in (0 : ℝ)..δ, c t ≠ 0 := by
    by_contra! zero
    simp only [zero] at F
    simpa [one] using (F 0).unique (hasDerivAt_const _ _)
  have eq (u) : ((∫ t in (0 : ℝ)..δ + u, c t) - ∫ t in (0 : ℝ)..u, c t) / (∫ t in (0 : ℝ)..δ, c t) = c u := by
    rw [intervalIntegral.integral_interval_sub_left (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _),
      div_eq_iff ne, ← intervalIntegral.integral_const_mul]
    simp only [← mul, intervalIntegral.integral_comp_add_right, zero_add]
  obtain ⟨s, der⟩ : ∃ s, ∀ u, HasDerivAt c (s * c u) u := ⟨(c δ - 1) / ∫ t in (0 : ℝ)..δ, c t, fun u => by
    have := (((F (δ + u)).comp_const_add δ u).fun_sub (F u)).div_const (∫ t in (0 : ℝ)..δ, c t)
    simp only [eq] at this
    exact this.congr_deriv (by rw [mul]; ring)⟩
  have zero (u) : HasDerivAt (fun u : ℝ => c u * Complex.exp (-s * u)) 0 u :=
    ((der u).mul (((hasDerivAt_id (u : ℂ)).const_mul (-s)).cexp.comp_ofReal)).congr_deriv (by ring)
  refine ⟨s, funext fun u => ?_⟩
  simpa [one, Complex.exp_neg, mul_inv_eq_one₀] using
    is_const_of_deriv_eq_zero (fun u => (zero u).differentiableAt) (fun u => (zero u).deriv) u 0

theorem exists_exp_mem (stable : ∀ h, ∀ c ∈ V, shift h c ∈ V) (cont : ∀ c ∈ V, Continuous c) (mem : c ∈ V)
    (ne : c ≠ 0) (irr : Irrational (h / h')) {P' : ℂ[X]} (hP : P ≠ 0) (hP' : P' ≠ 0)
    (kills : ∀ c ∈ V, aeval (shift h) P c = 0) (kills' : ∀ c ∈ V, aeval (shift h') P' c = 0) :
    ∃ s : ℂ, (fun u : ℝ => Complex.exp (s * u)) ∈ V := by
  obtain ⟨c₁, mem₁, ne₁, μ, e₁⟩ := exists_eigenfunction stable mem ne hP (kills c mem)
  obtain ⟨c₂, ⟨mem₂, e₂⟩, ne₂, μ', e₂'⟩ := exists_eigenfunction (V := V ⊓ (shift h).eigenspace μ)
    (fun t c hc => ⟨stable t c hc.1, Module.End.mem_eigenspace_iff.2 <| by
      rw [shift_comm, Module.End.mem_eigenspace_iff.1 hc.2, map_smul]⟩)
    ⟨mem₁, Module.End.mem_eigenspace_iff.2 e₁⟩ ne₁ hP' (kills' c₁ mem₁)
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.1 ne₂
  obtain ⟨d, hd⟩ : ∃ d, d = (c₂ u₀)⁻¹ • shift u₀ c₂ := ⟨_, rfl⟩
  have memd : d ∈ V := hd ▸ V.smul_mem _ (stable _ _ mem₂)
  have one : d 0 = 1 := by simpa [hd] using inv_mul_cancel₀ hu₀
  let S : AddSubgroup ℝ :=
    { carrier := {t | ∀ u, d (u + t) = d t * d u}
      zero_mem' := fun u => by simp [one]
      add_mem' := fun ha hb u => by rw [← add_assoc, hb, ha, hb, mul_assoc]
      neg_mem' := fun {t} ht u => by
        have a := ht (-t)
        have b := ht (u + -t)
        rw [neg_add_cancel, one] at a
        rw [neg_add_cancel_right] at b
        linear_combination d (u + -t) * a - d (-t) * b }
  have memS {t : ℝ} {ν : ℂ} (e : shift t c₂ = ν • c₂) : t ∈ S := fun u => by
    have : shift t d = ν • d := by rw [hd, map_smul, shift_comm, e, map_smul, smul_comm]
    rw [show d t = ν by simpa [one] using congrFun this 0]
    exact congrFun this u
  have dense : Dense (S : Set ℝ) := (dense_addSubgroupClosure_pair_iff.2 irr).mono <|
    (AddSubgroup.closure_le S).2 (Set.pair_subset (memS (Module.End.mem_eigenspace_iff.1 e₂)) (memS e₂'))
  have contd := cont d memd
  obtain ⟨s, e⟩ := exists_eq_exp contd one fun t u =>
    congrFun (Continuous.ext_on dense (f := fun t => d (u + t)) (g := fun t => d t * d u) (by fun_prop)
      (by fun_prop) fun t ht => ht u) t
  exact ⟨s, e ▸ memd⟩

theorem linearIndependent_log {ι : Type} [Fintype ι] {q : ι → ℕ} (inj : q.Injective) (prime : ∀ i, (q i).Prime) :
    LinearIndependent ℚ fun i => Real.log (q i) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro n e i
  have pos (j) : (0 : ℝ) < q j := mod_cast (prime j).pos
  have one : ∏ j, (q j : ℚ) ^ n j = 1 := Rat.cast_injective (α := ℝ) <| by
    have := congrArg Real.exp e
    simp only [zsmul_eq_mul, ← Real.log_zpow, Real.exp_sum, Real.exp_log (zpow_pos (pos _) _)] at this
    simpa using this
  have := Fact.mk (prime i)
  have norm := congrArg (fun x : ℚ => ‖(x : ℚ_[q i])‖) one
  simp only [Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast, norm_prod, norm_zpow, Rat.cast_one, norm_one] at norm
  rw [Fintype.prod_eq_single i fun j ne => by
    rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes (prime i) (prime j)).2 (inj.ne ne.symm)),
      one_zpow]] at norm
  exact (zpow_eq_one_iff_right₀ (norm_nonneg _) Padic.norm_p_lt_one.ne).1 norm

theorem eq_zero_of_sub_eq {C : ℝ} (bounded : ∀ u, ‖c u‖ ≤ C) {m : ℂ} (e : ∀ u, c (u + h) - c u = m) : m = 0 := by
  have key (n : ℕ) : c (n * h) - c 0 = n * m := by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [add_one_mul]; linear_combination ih + e (n * h)
  by_contra ne
  obtain ⟨n, hn⟩ := exists_lt_nsmul (norm_pos_iff.2 ne) (C + C)
  exact hn.not_ge (by simpa [key] using norm_sub_le_of_le (bounded (n * h)) (bounded 0))

theorem eq_of_recurrences (cont : Continuous c) {C : ℝ} (bounded : ∀ u, ‖c u‖ ≤ C)
    (often : ∃ᶠ q : ℕ in atTop, q.Prime ∧ ∃ P : ℂ[X], P ≠ 0 ∧ (∀ z, P.IsRoot z → IsAlgebraic ℚ z) ∧
      aeval (shift (Real.log q)) P c = 0) (h : ℝ) : c h = c 0 := by
  obtain ⟨q, mono, hq⟩ := extraction_of_frequently_atTop often
  choose prime P hP alg kills using hq
  have indep (n : ℕ) := linearIndependent_log (mono.injective.comp (Fin.val_injective (n := n))) fun _ => prime _
  have irr : Irrational (Real.log (q 0) / Real.log (q 1)) := fun ⟨r, e⟩ => by
    obtain ⟨ne, no⟩ := linearIndependent_fin2.1 (indep 2)
    exact no r (by rw [Rat.smul_def, e]; exact div_mul_cancel₀ _ ne)
  let V : Submodule ℂ (ℝ → ℂ) :=
    { carrier := {c | Continuous c ∧ (∃ C, ∀ u, ‖c u‖ ≤ C) ∧ ∀ i, aeval (shift (Real.log (q i))) (P i) c = 0}
      zero_mem' := ⟨continuous_const, ⟨0, by simp⟩, by simp⟩
      add_mem' := fun ⟨a, ⟨_, b⟩, k⟩ ⟨a', ⟨_, b'⟩, k'⟩ =>
        ⟨a.add a', ⟨_, fun u => norm_add_le_of_le (b u) (b' u)⟩, fun i => by rw [map_add, k, k', add_zero]⟩
      smul_mem' := fun r _ ⟨a, ⟨_, b⟩, k⟩ =>
        ⟨a.const_smul r, ⟨_, fun u => norm_mul_le_of_le le_rfl (b u)⟩, fun i => by rw [map_smul, k, smul_zero]⟩ }
  have stable (t) : ∀ c ∈ V, shift t c ∈ V := fun c ⟨a, ⟨C, b⟩, k⟩ =>
    ⟨a.comp (continuous_add_const t), ⟨C, fun _ => b _⟩, fun i => by
      simpa only [aeval_shift, map_sum, map_smul, shift_comm t, map_zero] using congrArg (shift t) (k i)⟩
  have le : V.map (shift h - 1) ≤ V := Submodule.map_le_iff_le_comap.2 fun c hc => sub_mem (stable h c hc) hc
  by_contra ne
  obtain ⟨s, mem⟩ := exists_exp_mem (V := V.map (shift h - 1))
    (by rintro t _ ⟨d, hd, rfl⟩; exact ⟨_, stable t d hd, by simp [shift_comm t]⟩) (fun _ hc => (le hc).1)
    ⟨c, ⟨cont, ⟨C, bounded⟩, kills⟩, rfl⟩ (fun e => ne (by simpa [sub_eq_zero] using congrFun e 0)) irr
    (hP 0) (hP 1) (fun _ hc => (le hc).2.2 0) fun _ hc => (le hc).2.2 1
  obtain ⟨-, ⟨C', bounded'⟩, kills'⟩ := le mem
  have root (i) : IsAlgebraic ℚ (Complex.exp (s * Real.log (q i))) := alg i _ <| by
    have := congrFun (kills' i) 0
    simp only [aeval_shift, Finset.sum_apply, Pi.smul_apply, shift_apply, zero_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, mul_left_comm s, Complex.exp_nat_mul] at this
    exact (eval_eq_sum_range _).trans this
  obtain ⟨r, rfl⟩ : ∃ r : ℚ, (r : ℂ) = s := by
    by_contra! no
    obtain ⟨j, i, tr⟩ := Science.SixExponentials.exists_transcendental_exp_mul (x := ![s, 1])
      (y := fun i : Fin 3 => (Real.log (q i) : ℂ))
      (linearIndependent_fin2.2 (by simpa [Rat.smul_def] using no))
      ((indep 3).map' Complex.ofRealHom.toRatAlgHom.toLinearMap (LinearMap.ker_eq_bot.2 Complex.ofReal_injective))
      (by simp)
    fin_cases j
    · exact tr (root i)
    · refine tr ?_
      change IsAlgebraic ℚ (Complex.exp (1 * _))
      rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (mod_cast (prime i).pos)]
      exact isAlgebraic_nat (q i)
  obtain rfl : r = 0 := by_contra fun ne => by
    have := bounded' (C' / r)
    beta_reduce at this
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, mul_div_cancel₀ _ (mod_cast ne), Complex.norm_exp_ofReal] at this
    linarith [Real.add_one_le_exp C']
  obtain ⟨d, ⟨-, ⟨_, b⟩, -⟩, e⟩ := mem
  exact one_ne_zero (eq_zero_of_sub_eq (h := h) (m := 1) b fun u => by simpa using congrFun e u)

end FontaineMazurTheory.Boxes.Mean
