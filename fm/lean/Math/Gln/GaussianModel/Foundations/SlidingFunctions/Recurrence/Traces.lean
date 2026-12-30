import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Polynomial Matrix
open GaussianFoundations.Integers (PrimePlace placesOver)
variable {ℓ r p : ℕ} [hℓ : Fact ℓ.Prime] {M : Coefs ℓ} {β ε : ℝ} {Q : ℕ → ℤ[X]} {Z : Flow}

def level (ξ : ℝ) : ℕ := ⌈ξ ^ 2⌉₊

theorem tendsto_level : Tendsto level atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_pow_atTop two_ne_zero)

theorem high_level_sub : ∀ᶠ ξ in atTop, High (level ξ) (ξ - 1) := (eventually_ge_atTop 4).mono fun ξ l => by
  rw [High, one_div, rpow_inv_le_iff_of_pos (by simp) (by linarith) four_pos, rpow_ofNat]
  exact (Nat.ceil_lt_add_one (sq_nonneg ξ)).le.trans (by nlinarith [show 2 * ξ ≤ (ξ - 1) ^ 2 by nlinarith])

theorem high_level : ∀ᶠ ξ in atTop, High (level ξ) ξ := high_level_sub.mono fun _ h => le_trans h (by simp)

variable (ℓ) in
theorem tendsto_exp_div_pow_level (β : ℝ) : Tendsto (fun ξ => exp (β * ξ) / ℓ ^ level ξ) atTop (𝓝 0) := by
  have one : (1 : ℝ) < ℓ := mod_cast hℓ.out.one_lt
  have := log_pos one
  refine squeeze_zero (fun _ => by positivity) (fun ξ => ?_) (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-β) (tendsto_id.atTop_mul_const this))))
  rw [← exp_log (pow_pos (one_pos.trans one) _), log_pow, ← exp_sub]
  exact exp_le_exp.2 (by simp only [id, level]; nlinarith [Nat.le_ceil (ξ ^ 2)])

def angleSum (β : ℝ) (Q : ℕ → ℤ[X]) (p k : ℕ) : ℝ := (((Q p).aroots ℂ).map fun z => ((z / ((p : ℝ) ^ β : ℝ)) ^ k : ℂ).re).sum

theorem measurable_trace (M : Coefs ℓ) (γ : Z →ₜ* GalQ) : Measurable fun ζ => (M.int M.f 0 (γ ζ) : ℝ) := by
  classical
  borelize ℤ_[ℓ]
  refine Measurable.comp (g := fun x : ℤ_[ℓ] => ((if h : ∃ a : ℤ, x = a then h.choose else 0 : ℤ) : ℝ)) (f := fun ζ => M.form 0 (γ ζ) ⬝ᵥ M.f)
    ((measurable_const (a := 0)).measurable_of_countable_ne ((countable_range Int.cast).mono fun x n => ?_)) (Continuous.measurable (by unfold Coefs.form; fun_prop))
  by_contra k; simp [eq_comm] at k; simp [k] at n

theorem trace_eq {σ} {a : ℤ} (h : M.form 0 σ ⬝ᵥ M.f = a) : M.int M.f 0 σ = a := by simp [Coefs.int, h]

theorem eventually_good (M : Coefs ℓ) : ∀ᶠ p : Nat.Primes in cofinite, M.Good p :=
  (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ M.unramified.and (eventually_ne_atTop ℓ))).mono fun p h => ⟨p.2, h.2, h.1 p.2⟩

def translate (M : Coefs ℓ) (γ : Z →ₜ* GalQ) (z : Z) : Fin M.s → ℤ_[ℓ] := M.act (γ z) *ᵥ M.f

theorem form_translate (γ : Z →ₜ* GalQ) (ζ z) : M.form 0 (γ ζ) ⬝ᵥ translate M γ z = M.form 0 (γ (ζ * z)) ⬝ᵥ M.f := by
  simp [translate, Coefs.form, dotProduct_mulVec]

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

theorem ae_frobenius (T : Frobenius D Z) {p : Nat.Primes} (g : M.Good p) :
    ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ M.act (T.galois (T.θ (p, v))) = M.act σ :=
  (T.isFrobenius p).mono fun _ ⟨σ, f, m⟩ => ⟨σ, f, by rw [← mul_inv_cancel_left σ (T.galois _), map_mul, g.unramified _ m, mul_one]⟩

variable (S : M.RecurrenceHypothesis r β Q)
include S

theorem card_roots (g : M.Good p) : ((Q p).aroots ℂ).card = r := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, (S.monic g).natDegree_map, S.natDegree g]

theorem norm_angle (g : M.Good p) {z} (m : z ∈ (Q p).aroots ℂ) : ‖z / ((p : ℝ) ^ β : ℝ)‖ = 1 := by
  have := rpow_pos_of_pos (Nat.cast_pos.2 g.prime.pos) β
  simp [S.norm_root g z m, abs_of_pos this, this.ne']

theorem angleSum_zero (g : M.Good p) : angleSum β Q p 0 = r := by simpa [angleSum] using card_roots S g

theorem abs_sum_le (g : M.Good p) {f : ℂ → ℝ} (h : ∀ z ∈ (Q p).aroots ℂ, |f z| ≤ ε) : |(((Q p).aroots ℂ).map f).sum| ≤ r * ε := by
  grw [Multiset.abs_sum_le_sum_abs, Multiset.map_map, Function.comp_def, Multiset.sum_le_card_nsmul _ ε (Multiset.forall_mem_map_iff.2 h), Multiset.card_map, card_roots S g, nsmul_eq_mul]

theorem abs_angleSum_le (g : M.Good p) (k) : |angleSum β Q p k| ≤ r :=
  (abs_sum_le S g fun z m => (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow, norm_angle S g m, one_pow])).trans_eq (mul_one _)

theorem exists_dense (g : M.Good p) (e : 0 < ε) : ∃ G, ∀ m, ∃ k ∈ Icc m (m + G), ∀ i, |angleSum β Q p (k + i) - angleSum β Q p i| ≤ ε := by
  have := S.pos
  let f (k : ℕ) (z : ((Q p).aroots ℂ).toFinset) : ℂ := (z / ((p : ℝ) ^ β : ℝ)) ^ k
  obtain ⟨_, sub, fin, net⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall 0 1).totallyBounded.subset (s₁ := range f)
    (range_subset_iff.2 fun k => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => by
      rw [norm_pow, norm_angle S g (Multiset.mem_toFinset.1 z.2), one_pow]))) (ε / r) (by positivity)
  obtain ⟨G, h⟩ := (fin.eventually_all.2 fun x m => (sub m).elim fun i e => (eventually_ge_atTop i).mono fun G l => (⟨i, l, e⟩ : ∃ i ≤ G, f i = x)).exists
  refine ⟨G, fun m => ?_⟩
  obtain ⟨_, k, near⟩ := mem_iUnion₂.1 (net ⟨m + G, rfl⟩)
  obtain ⟨j, l, rfl⟩ := h _ k
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨m + k, by simp, fun i => ?_⟩
  rw [angleSum, angleSum, ← Multiset.sum_map_sub]
  refine (abs_sum_le S g (ε := ε / r) fun z mem => ?_).trans_eq (by field_simp)
  have n := norm_angle S g mem
  have d := (dist_le_pi_dist _ _ ⟨z, Multiset.mem_toFinset.2 mem⟩).trans (Metric.mem_ball.1 near).le
  simp only [f] at d
  generalize z / ((p : ℝ) ^ β : ℝ) = a at n d
  rw [dist_eq_norm, add_left_comm, pow_add, ← mul_sub_one] at d
  grw [← Complex.sub_re, Complex.abs_re_le_norm, pow_add, ← sub_one_mul]
  simpa [n] using d

theorem trace_pow (g : M.Good p) {σ} (f : IsFrobenius p σ) (k : ℕ) :
    M.form 0 (σ ^ k) ⬝ᵥ M.f = M.int M.f 0 (σ ^ k) ∧ M.int M.f 0 (σ ^ k) = exp (β * (k * log p)) * angleSum β Q p k := by
  obtain ⟨a, e, s⟩ := S.trace k g f
  rw [trace_eq e, ← Complex.intCast_re a, ← s, angleSum, ← Multiset.sum_map_mul_left]
  refine ⟨e, (map_multiset_sum Complex.reAddGroupHom _).trans ?_⟩
  rw [Multiset.map_map]; congr 2; ext z
  rw [div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re, rpow_def_of_pos (Nat.cast_pos.2 g.prime.pos), ← exp_nat_mul, mul_rotate', mul_div_cancel₀ _ (exp_ne_zero _)]; rfl

variable (T : Frobenius D Z)

theorem ae_trace {p : Nat.Primes} (g : M.Good p) : ∀ᵐ v ∂placesOver D p, ∀ k : ℕ,
    M.form 0 (T.galois (T.θ (p, v) ^ k)) ⬝ᵥ M.f = M.int M.f 0 (T.galois (T.θ (p, v) ^ k)) ∧
      M.int M.f 0 (T.galois (T.θ (p, v) ^ k)) = exp (β * (k * log p)) * angleSum β Q p k :=
  (ae_frobenius T g).mono fun v ⟨σ, f, e⟩ k => by
    have : M.form 0 (T.galois (T.θ (p, v) ^ k)) = M.form 0 (σ ^ k) := by simp [Coefs.form, e]
    rw [trace_eq (this ▸ (trace_pow S g f k).1), this]; exact trace_pow S g f k

theorem ae_small : ∀ᶠ ξ in atTop, ∀ᵐ ω ∂weights D, log ω.1 - ξ ∈ Ioo 0 (1 / 2) →
    M.form 0 (T.galois (T.θ ω)) ⬝ᵥ M.f = M.int M.f 0 (T.galois (T.θ ω)) ∧ |(M.int M.f 0 (T.galois (T.θ ω)) : ℝ)| ≤ exp (β * ξ) * (exp |β| * r) := by
  filter_upwards [(eventually_good M).eventually_all.2 fun p _ => eventually_ge_atTop (log p)] with ξ h
  refine ae_weights.2 fun p => eventually_imp_distrib_left (p := log p - ξ ∈ Ioo 0 (1 / 2)).2 fun m => ?_
  have g : M.Good p := by_contra fun n => by linarith [h p n, m.1]
  filter_upwards [ae_trace S T g] with v t
  have t := t 1
  rw [pow_one, Nat.cast_one, one_mul] at t
  refine ⟨t.1, ?_⟩
  grw [t.2, abs_mul, abs_exp, abs_angleSum_le S g, ← mul_assoc, ← exp_add]
  gcongr; nlinarith [le_abs_self β, abs_nonneg β, m.1, m.2]

theorem ae_relation {p : Nat.Primes} (g : M.Good p) : ∀ᵐ v ∂placesOver D p, ∀ (z) (w₀ w₁ : ℤ) (a : ℕ → ℤ) (s : Finset ℕ),
    Q p ∣ monomial 1 w₁ - monomial 0 w₀ - ∑ m ∈ s, monomial m (a m) →
      w₁ • translate M T.galois (z * T.θ (p, v)) - w₀ • translate M T.galois z = ∑ m ∈ s, a m • translate M T.galois (z * T.θ (p, v) ^ m) := by
  filter_upwards [ae_frobenius T g] with v ⟨σ, f, e⟩ z w₀ w₁ a s d
  have := congrArg (fun A => (M.act (T.galois z) * A) *ᵥ M.f) (aeval_eq_zero_of_dvd_aeval_eq_zero d (S.kills g f))
  simp only [map_sub, map_sum, aeval_monomial, ← Algebra.smul_def] at this
  simpa only [translate, map_mul, map_pow, e, mul_sub, Finset.mul_sum, mul_smul_comm, sub_mulVec,
    sum_mulVec, smul_mulVec, pow_one, pow_zero, mul_one, mul_zero, zero_mulVec, sub_eq_zero] using this

end GaussianFoundations.SlidingFunctions.RecurrentFamily
