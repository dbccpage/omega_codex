import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Peak.Metric
open Real Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g} {P : Patch X}

theorem height_nonneg {ι : Type} [Fintype ι] (x : ι → Qbar) (v : AlgebraicPrime) : 0 ≤ localHeight x v :=
  Finset.sum_nonneg fun _ _ => log_nonneg (le_max_left _ _)

theorem abs_le_height {ι : Type} [Fintype ι] (x : ι → Qbar) (v : AlgebraicPrime) (i) : v.abs (x i) ≤ exp (localHeight x v) := by
  refine (le_max_right 1 _).trans ((log_le_iff_le_exp (by positivity)).1 ?_)
  exact Finset.single_le_sum (f := fun i => log (max 1 (v.abs (x i)))) (fun _ _ => log_nonneg (le_max_left _ _))
    (Finset.mem_univ i)

theorem nat_le_exp (n : ℕ) {h : ℝ} (h0 : 0 ≤ h) : n ≤ exp (n * (h + 1)) := by
  have := add_one_le_exp (n * (h + 1))
  nlinarith [n.cast_nonneg (α := ℝ)]

variable (P) in
theorem ev_le (q) : ∀ᶠ C : ℕ in atTop, ∀ x (v : AlgebraicPrime) (e : Qbar →+* ℂ), (∀ a, v.abs a = ‖e a‖) →
    ‖e (P.ev x q)‖ ≤ exp (C * (localHeight (P.coord x) v + 1)) := by
  suffices ∃ C : ℕ, ∀ x (v : AlgebraicPrime) (e : Qbar →+* ℂ), (∀ a, v.abs a = ‖e a‖) →
      ‖e (P.ev x q)‖ ≤ exp (C * (localHeight (P.coord x) v + 1)) by
    obtain ⟨C, h⟩ := this
    filter_upwards [eventually_ge_atTop C] with C' le x v e he
    have := height_nonneg (P.coord x) v
    exact (h x v e he).trans (by gcongr)
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨⌈‖(a : ℂ)‖⌉₊, fun x v e _ => le_trans ?_ (nat_le_exp _ (height_nonneg _ _))⟩
    rw [show e (P.ev x (.C a)) = a from eq_ratCast (e.comp ((P.ev x).comp MvPolynomial.C)) a]
    exact Nat.le_ceil _
  | add p q a b =>
    obtain ⟨C, a⟩ := a
    obtain ⟨D, b⟩ := b
    refine ⟨2 + (C + D), fun x v e he => ?_⟩
    have h0 := height_nonneg (P.coord x) v
    have a' : _ ≤ exp ((C + D : ℕ) * (localHeight (P.coord x) v + 1)) := (a x v e he).trans (by gcongr; omega)
    have b' : _ ≤ exp ((C + D : ℕ) * (localHeight (P.coord x) v + 1)) := (b x v e he).trans (by gcongr; omega)
    rw [map_add, map_add, Nat.cast_add, add_mul, exp_add]
    refine (norm_add_le_of_le a' b').trans ?_
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (nat_le_exp 2 h0) (exp_pos _).le
  | mul_X p i a =>
    obtain ⟨C, a⟩ := a
    refine ⟨C + 1, fun x v e he => ?_⟩
    rw [map_mul, map_mul, norm_mul, Nat.cast_succ, add_one_mul, exp_add]
    refine mul_le_mul (a x v e he) ?_ (norm_nonneg _) (exp_pos _).le
    rw [← he, show P.ev x (.X i) = P.coord x i from MvPolynomial.aeval_X _ _]
    exact (abs_le_height _ _ _).trans (by simp)

variable (P) in
theorem eval_le {σ : Type} (Q : MvPolynomial σ _) : ∀ᶠ C : ℕ in atTop, ∀ x (v : AlgebraicPrime) (e : Qbar →+* ℂ),
    (∀ a, v.abs a = ‖e a‖) → ∀ (y : σ → ℂ) (m : ℝ) (M : ℕ), 0 ≤ m → (∀ i, ‖y i‖ ≤ m) →
    Q.IsHomogeneous M ∨ 1 ≤ m ∧ Q.totalDegree ≤ M →
    ‖Q.eval₂ (e.comp (P.ev x)) y‖ ≤ exp (C * (localHeight (P.coord x) v + 1)) * m ^ M := by
  obtain ⟨C, h⟩ := (Q.support.eventually_all.2 fun d _ => ev_le P (Q.coeff d)).exists
  filter_upwards [eventually_ge_atTop (Q.support.card + C)] with C' le x v e he y m M m0 hy deg
  have h0 := height_nonneg (P.coord x) v
  rw [MvPolynomial.eval₂_eq]
  refine (norm_sum_le_of_le (n := fun _ => exp (C * (localHeight (P.coord x) v + 1)) * m ^ M) _ fun d hd => ?_).trans ?_
  · refine norm_mul_le_of_le (h d hd x v e he) ?_
    rw [norm_prod]
    calc _ ≤ ∏ i ∈ d.support, m ^ d i := by gcongr with i; rw [norm_pow]; gcongr; exact hy i
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum]
        rcases deg with deg | ⟨m1, deg⟩
        · rw [← deg.degree_eq_sum_deg_support hd]
        · exact pow_le_pow_right₀ m1 ((MvPolynomial.le_totalDegree hd).trans deg)
  · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    gcongr
    refine (mul_le_mul_of_nonneg_right (nat_le_exp _ h0) (exp_pos _).le).trans ?_
    rw [← exp_add, ← add_mul, ← Nat.cast_add]
    gcongr

variable {period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g)}

theorem norm_shift {φ} (h : IsTheta period 1 1 φ) (a : HomologyBasisIndex g → ℤ) (z) : ‖φ (z + period fun i => a i)‖ =
    exp (3 * π * ‖z + period fun i => a i‖ ^ 2 - 3 * π * ‖z‖ ^ 2) * ‖φ z‖ := by
  have := h.shift a z
  simp only [Nat.cast_one, one_mul] at this
  rw [this, norm_mul, Complex.norm_exp, add_comm z, @norm_add_sq ℂ]
  congr 2
  simp [← Complex.ofReal_pow]
  ring

theorem telescope {ι : Type} [Fintype ι] [Nonempty ι] {θ : ι → EuclideanSpace ℂ (Fin g) → ℂ} {b : ℝ}
    (h : ∀ i, IsTheta period 1 1 (θ i)) (ne : (θ · 0) ≠ 0) (up : ∀ z, ‖(θ · (2 • z))‖ ≤ exp b * ‖(θ · z)‖ ^ 4)
    (low : ∀ z, (θ · z) ≠ 0 → ‖(θ · z)‖ ^ 4 ≤ exp b * ‖(θ · (2 • z))‖) (z) :
    (∀ i, ‖θ i z‖ ≤ exp (3 * π * ‖z‖ ^ 2 + b)) ∧ ∃ i, exp (3 * π * ‖z‖ ^ 2 - b) ≤ ‖θ i z‖ := by
  have cont : Continuous fun z => (θ · z) := continuous_pi fun i => (h i).differentiable.continuous
  have pos (z) : 0 < ‖(θ · z)‖ := by
    have t : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n • z) atTop (𝓝 0) := by
      simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).smul_const z
    obtain ⟨n, hn⟩ := (t.eventually (cont.continuousAt.eventually_ne ne)).exists
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      refine ih fun e => ?_
      have := low _ hn
      rw [show 2 • (2⁻¹ : ℝ) ^ (n + 1) • z = (2⁻¹ : ℝ) ^ n • z by module, e, norm_zero, mul_zero] at this
      exact (pow_pos (norm_pos_iff.2 hn) 4).not_ge this
  let F (z : EuclideanSpace ℂ (Fin g)) := |log ‖(θ · z)‖ - 3 * π * ‖z‖ ^ 2|
  have per (a : HomologyBasisIndex g → ℤ) (z) : F (z + period fun i => a i) = F z := by
    have : ‖(θ · (z + period fun i => a i))‖ = ‖exp (3 * π * ‖z + period fun i => a i‖ ^ 2 - 3 * π * ‖z‖ ^ 2) • (θ · z)‖ := by
      simp only [Pi.norm_def]
      congr 2
      ext i
      simp only [coe_nnnorm, norm_shift (h i), Pi.smul_apply, norm_smul, norm_eq_abs, abs_exp]
    simp only [F]
    rw [this, norm_smul, norm_eq_abs, abs_exp, log_mul (exp_ne_zero _) (pos z).ne', log_exp]
    congr 1
    ring
  have cF : Continuous (F ∘ period) :=
    ((cont.norm.log fun z => (pos z).ne').sub (by fun_prop)).abs.comp period.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := (0 : HomologyBasisIndex g → ℝ)) (b := 1)).exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ cF.continuousOn
  have top (z) : F z ≤ F (period y) := by
    obtain ⟨u, rfl⟩ := period.surjective z
    have : u = (fun i => Int.fract (u i)) + fun i => (⌊u i⌋ : ℝ) := funext fun i => (Int.fract_add_floor _).symm
    rw [this, map_add, per]
    exact hy ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  have key : F (period y) ≤ b := by
    have a := log_le_log (pos _) (up (period y))
    have c := log_le_log (pow_pos (pos _) 4) (low (period y) (norm_pos_iff.1 (pos _)))
    rw [log_mul (exp_ne_zero _) (pow_pos (pos _) 4).ne', log_exp, log_pow] at a
    rw [log_mul (exp_ne_zero _) (pos _).ne', log_exp, log_pow] at c
    have := abs_le.1 (top (2 • period y))
    rw [RCLike.norm_nsmul ℝ, nsmul_eq_mul] at this
    push_cast at a c this
    simp only [F] at this ⊢
    rcases abs_cases (log ‖(θ · (period y))‖ - 3 * π * ‖period y‖ ^ 2) with e | e <;> linarith [this.1, this.2, e.1, e.2]
  obtain ⟨l, u⟩ := abs_le.1 ((top z).trans key)
  refine ⟨fun i => (norm_le_pi_norm (θ · z) i).trans ((log_le_iff_le_exp (pos z)).1 (by linarith)), ?_⟩
  by_contra! c
  have := (log_lt_iff_lt_exp (pos z)).2 ((pi_norm_lt_iff (exp_pos _)).2 c)
  linarith

theorem metrics (S : P.Standard) : Metrics P := by
  obtain ⟨M, Q, G, hQ, hG, h⟩ := S.analytic
  obtain ⟨C, bQ, bG⟩ := ((eventually_all.2 fun i => eval_le P (Q i)).and
    (eventually_all.2 fun i => eventually_all.2 fun k => eval_le P (G i k))).exists
  refine ⟨P.r + 2 + C, fun x v e hx he => ?_⟩
  obtain ⟨T, h⟩ := h x e hx
  have h0 := height_nonneg (P.coord x) v
  refine ⟨T, telescope T.isTheta (fun e => by simpa [T.θ_zero] using congrFun e none) (fun z => ?_) fun z hz => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [(h i z).1]
    exact (bQ i x v e he _ _ 4 (norm_nonneg _) (norm_le_pi_norm (T.θ · z)) (.inl (hQ i))).trans (by gcongr; omega)
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖T.θ i z‖
    have eq : ‖(T.θ · z)‖ = ‖T.θ i z‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi) (norm_le_pi_norm (T.θ · z) i)
    refine le_of_mul_le_mul_left ?_ (pow_pos (norm_pos_iff.2 hz) M)
    rw [← pow_add]
    nth_rw 1 [eq]
    rw [← norm_pow, (h i z).2]
    refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (bG i k x v e he _ _ M (norm_nonneg _)
      (norm_le_pi_norm (T.θ · z)) (.inl (hG i k))) (norm_le_pi_norm (T.θ · (2 • z)) k)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (nat_le_exp _ h0) (by positivity)).trans_eq ?_
    rw [Nat.cast_add _ C, add_mul, exp_add]
    ring

theorem lower (S : P.Standard) : ∃ C : ℕ, ∀ x (v : AlgebraicPrime) (e : Qbar →+* ℂ) (T : AnalyticStructureAt P x e) b, P.In x → (∀ a, v.abs a = ‖e a‖) →
    Comparable T b → ∀ z ∈ T.curve, ‖T.point z (P.tower x).t‖ ≤ 1 →
    exp (3 * π * ‖z‖ ^ 2 - b - C * (localHeight (P.coord x) v + 1)) ≤ ‖T.θ none z‖ := by
  obtain ⟨M, h⟩ := S.finite
  choose G H hG hH h using h
  obtain ⟨C, bG, bH⟩ := ((eventually_all.2 fun i => eval_le P (G i)).and (eventually_all.2 fun i => eval_le P (H i))).exists
  refine ⟨2 + C, fun x v e T b hx he cmp z hz ht => ?_⟩
  have h0 := height_nonneg (P.coord x) v
  let y i := T.point z ((P.tower x).y i)
  have one : 1 ≤ exp ((2 + C : ℕ) * (localHeight (P.coord x) v + 1)) := one_le_exp (by positivity)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖y i‖
  have key : ‖y i‖ ≤ exp ((2 + C : ℕ) * (localHeight (P.coord x) v + 1)) := by
    rcases le_total ‖y i‖ 1 with le | le
    · exact le.trans one
    have eq := congrArg (T.point z) (h i x hx)
    have cp : (T.point z).comp ((algebraMap Qbar _).comp (P.ev x)) = e.comp (P.ev x) :=
      RingHom.ext fun _ => T.point_const _ z hz
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval₂_comp_left, cp] at eq
    refine le_of_mul_le_mul_left ?_ (pow_pos (one_pos.trans_le le) M)
    rw [← pow_succ, ← norm_pow, eq]
    refine (norm_add_le_of_le (bG i x v e he y _ M (norm_nonneg _) hi (.inr ⟨le, hG i⟩))
      (norm_mul_le_of_le ht (bH i x v e he y _ M (norm_nonneg _) hi (.inr ⟨le, hH i⟩)))).trans ?_
    rw [one_mul, ← two_mul]
    refine (mul_le_mul_of_nonneg_right (nat_le_exp 2 h0) (by positivity)).trans_eq ?_
    rw [Nat.cast_add _ C, add_mul, exp_add]
    ring
  obtain ⟨k, hk⟩ := (cmp z).2
  rw [exp_sub, div_le_iff₀ (exp_pos _)]
  refine hk.trans ?_
  cases k with
  | none => exact le_mul_of_one_le_right (norm_nonneg _) one
  | some k =>
    rw [← div_le_iff₀' (norm_pos_iff.2 (T.θ_ne z hz)), ← norm_div, ← T.point_y k z hz]
    exact (hi k).trans key

end ShtukaTheory.Abelian.Peak.Metric
