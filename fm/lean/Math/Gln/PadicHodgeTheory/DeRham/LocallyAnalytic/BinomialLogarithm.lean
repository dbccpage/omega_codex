import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.BinomialSeries

noncomputable section

namespace DeRhamLocal.AnalyticAux

open Filter Topology Finset

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem q_pos : 0 < 𝐪 := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem q_lt : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem q_sq_lt : 𝐪 ^ 2 < 1 := pow_lt_one₀ q_pos.le q_lt two_ne_zero

variable {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

theorem norm_pow_sub_one_le {a : A} (h : ‖a - 1‖ ≤ 1) (n : ℕ) : ‖a ^ n - 1‖ ≤ ‖a - 1‖ := by
  have h1 : ‖a‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (a - 1) 1
    rw [sub_add_cancel] at this
    exact this.trans (max_le h (by simp))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - 1 = (a ^ n - 1) * a + (a - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h1).trans ih)

variable [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem le_of_mul {M : ℝ} (one : 1 ≤ M) (x : ℚ_[p]) : ‖x‖ ≤ p * M * ‖x‖ := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hp one)

theorem norm_F_sub_one {N : A} {M : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) {x : ℚ_[p]} (hx : p * M * ‖x‖ < 1) :
    ‖F N x - 1‖ ≤ p * M * ‖x‖ := by
  rw [F, (summable_F one h hx).tsum_eq_zero_add, binomial_zero_right, pow_zero, one_smul, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => (norm_term_le one h x _).trans ?_
  exact pow_le_of_le_one (by positivity) hx.le (Nat.succ_ne_zero i)

theorem norm_F_sub_two {N : A} {M : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) {x : ℚ_[p]} (hx : p * M * ‖x‖ < 1) :
    ‖F N x - 1 - x • N‖ ≤ (p * M * ‖x‖) ^ 2 := by
  have s := summable_F one h hx
  rw [F, s.tsum_eq_zero_add, binomial_zero_right, pow_zero, one_smul, add_sub_cancel_left,
    ((summable_nat_add_iff 1).2 s).tsum_eq_zero_add, zero_add, binomial_one_right, pow_one, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => (norm_term_le one h x _).trans ?_
  exact pow_le_pow_of_le_one (by positivity) hx.le (by omega)

theorem small_pow {M : ℝ} (one : 1 ≤ M) {u : ℚ_[p]} (hx : p * M * ‖u - 1‖ < 1) (n : ℕ) :
    p * M * ‖u ^ n - 1‖ < 1 := by
  refine lt_of_le_of_lt ?_ hx
  gcongr
  exact norm_pow_sub_one_le ((le_of_mul one _).trans hx.le) n

theorem F_pow {N : A} {M : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) {u : ℚ_[p]} (hx : p * M * ‖u - 1‖ < 1) (n : ℕ) :
    F N (u ^ n - 1) = F N (u - 1) ^ n := by
  induction n with
  | zero =>
    have := norm_F_sub_one one h (x := (0 : ℚ_[p])) (by simp)
    simpa [sub_eq_zero] using this
  | succ n ih =>
    rw [pow_succ (F N (u - 1)), ← ih, ← F_mul one h (small_pow one hx n) hx]
    congr 1; ring

theorem padicLog_binomialSeries {N : A} {M : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) {u : ℚ_[p]} (hx : p * M * ‖u - 1‖ < 1) :
    padicBanachLog p (F N (u - 1)) = padicBanachLog p u • N := by
  have t1 := tendsto_logSeq (p := p) ((norm_F_sub_one one h hx).trans_lt hx)
  have t2 := tendsto_logSeq (p := p) ((le_of_mul one _).trans_lt hx)
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have t3 : Tendsto (fun k => logSeq p (F N (u - 1)) k - logSeq p u k • N) atTop (𝓝 0) := by
    have t4 : Tendsto (fun k : ℕ => 𝐪 ^ k * (p * M * ‖logSeq p u k‖) ^ 2) atTop
        (𝓝 (0 * (p * M * ‖padicBanachLog p u‖) ^ 2)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt).mul ((t2.norm.const_mul _).pow 2)
    rw [zero_mul] at t4
    refine squeeze_zero_norm (fun k => ?_) t4
    have e : logSeq p (F N (u - 1)) k - logSeq p u k • N =
        ((p : ℚ_[p]) ^ k)⁻¹ • (F N (u ^ p ^ k - 1) - 1 - (u ^ p ^ k - 1) • N) := by
      rw [logSeq, logSeq, F_pow one h hx, smul_assoc, ← smul_sub]
    have hq : (0 : ℝ) < 𝐪 ^ k := pow_pos q_pos k
    rw [e, norm_smul, logSeq, norm_smul, norm_inv, norm_pow, Padic.norm_p]
    refine (mul_le_mul_of_nonneg_left (norm_F_sub_two one h (small_pow one hx _)) (by positivity)).trans
      (le_of_eq ?_)
    field_simp
  have := (t2.smul_const N).add t3
  simp only [add_sub_cancel, add_zero] at this
  exact tendsto_nhds_unique t1 this

theorem exists_F_eq {a : A} (ha : ‖a - 1‖ ≤ 𝐪 ^ 2) {u : ℚ_[p]} (hu : ‖u - 1‖ ≤ 𝐪 ^ 2) (ne : u ≠ 1) :
    ∃ N : A, ∀ M : ℝ, 1 ≤ M → ‖N‖ ≤ M → ∀ n : ℕ, p * M * ‖u ^ n - 1‖ ≤ 𝐪 ^ 2 → F N (u ^ n - 1) = a ^ n := by
  refine ⟨(padicBanachLog p u)⁻¹ • padicBanachLog p a, fun M one h n hn => ?_⟩
  have hl : padicBanachLog p u ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_padicBanachLog hu, norm_ne_zero_iff]
    exact sub_ne_zero.2 ne
  have hn' := hn.trans_lt q_sq_lt
  have := norm_padicBanachLog_sub (p := p) ((norm_F_sub_one one h hn').trans hn)
    ((norm_pow_sub_one_le (ha.trans q_sq_lt.le) n).trans ha)
  rw [padicLog_binomialSeries one h hn', padicBanachLog_pow (hu.trans_lt q_sq_lt), padicBanachLog_pow (ha.trans_lt q_sq_lt), smul_smul, mul_assoc,
    mul_inv_cancel₀ hl, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

theorem continuousOn_F {N : A} {M δ : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) (pos : 0 ≤ δ) (hδ : p * M * δ < 1) :
    ContinuousOn (F (p := p) N) {x | ‖x‖ ≤ δ} := by
  refine continuousOn_tsum (fun i => by fun_prop) (summable_geometric_of_lt_one (by positivity) hδ)
    fun i x hx => (norm_term_le one h x i).trans ?_
  have : ‖x‖ ≤ δ := hx
  gcongr

section Coeff
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W] [CompleteSpace W]

theorem mem_zero {X : Set ℚ_[p]} (acc : ∀ ε > 0, ∃ x ∈ X, ‖x‖ ≤ ε) {S : Submodule ℚ_[p] W}
    (closed : IsClosed (S : Set W)) {c : ℕ → W} {B C : ℝ} (hC : 0 < C) (bound : ∀ i, ‖c i‖ ≤ B * C ^ i)
    (h : ∀ x ∈ X, ∃ s ∈ S, HasSum (fun i => x ^ i • c i) s) : c 0 ∈ S := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (bound 0)
  have cont : ContinuousOn (fun x : ℚ_[p] => ∑' i, x ^ i • c i) (Metric.closedBall 0 (1 / 2 * C⁻¹)) := by
    refine continuousOn_tsum (fun i => by fun_prop) (summable_geometric_two.mul_left B) fun i x hx => ?_
    have : ‖x‖ ≤ 1 / 2 * C⁻¹ := by simpa using hx
    rw [norm_smul, norm_pow]
    calc _ ≤ (1 / 2 * C⁻¹) ^ i * (B * C ^ i) := by gcongr; exact bound i
      _ = _ := by rw [mul_pow, inv_pow]; field_simp
  have c0 := cont.continuousAt (Metric.closedBall_mem_nhds _ (by positivity))
  have cl : (0 : ℚ_[p]) ∈ closure X := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx, hx'⟩ := acc (ε / 2) (by positivity)
    exact ⟨x, hx, by rw [dist_zero_left]; linarith⟩
  have := c0.continuousWithinAt.mem_closure cl (t := (S : Set W)) fun x hx => by
    obtain ⟨s, hs, e⟩ := h x hx
    simpa [e.tsum_eq] using hs
  rw [closed.closure_eq, tsum_eq_single 0 (fun i hi => by simp [hi])] at this
  simpa using this

theorem mem_all {X : Set ℚ_[p]} (acc : ∀ ε > 0, ∃ x ∈ X, ‖x‖ ≤ ε) (ne : ∀ x ∈ X, x ≠ 0) {S : Submodule ℚ_[p] W}
    (closed : IsClosed (S : Set W)) {C : ℝ} (hC : 0 < C) (i : ℕ) : ∀ {c : ℕ → W} {B : ℝ},
    (∀ i, ‖c i‖ ≤ B * C ^ i) → (∀ x ∈ X, ∃ s ∈ S, HasSum (fun i => x ^ i • c i) s) → c i ∈ S := by
  induction i with
  | zero => exact fun bound h => mem_zero acc closed hC bound h
  | succ i ih =>
    intro c B bound h
    have h0 := mem_zero acc closed hC bound h
    refine ih (c := fun i => c (i + 1)) (B := B * C) (fun i => (bound _).trans (le_of_eq (by ring))) fun x hx => ?_
    obtain ⟨s, hs, e⟩ := h x hx
    refine ⟨x⁻¹ • (s - c 0), S.smul_mem _ (S.sub_mem hs h0), ?_⟩
    have := ((hasSum_nat_add_iff' 1).2 e).const_smul x⁻¹
    simp only [sum_range_one, pow_zero, one_smul, smul_smul] at this
    convert this using 3 with j
    rw [pow_succ']; field_simp [ne x hx]

end Coeff

end DeRhamLocal.AnalyticAux
