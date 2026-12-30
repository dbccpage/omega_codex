import Gln.GaussianModel.RankTwo.Automorphic.Twists.RieszMeans
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting

noncomputable section
namespace Automorphic.Twists
open Complex Set MeasureTheory NumberField ComplexConjugate Filter
open scoped Real
variable {F : Type} [Field F] [NumberField F] {a b : Ideal (𝓞 F) → ℂ} {A : ℕ} {u B T κ : ℝ}

theorem mirror_line (t : ℝ) : 1 - conj (1 / 2 + t * I) = 1 / 2 + t * I := by simp [map_ofNat]; ring

theorem norm_div_line (z : ℂ) (n : ℕ) (t : ℝ) : ‖z / (n : ℂ) ^ (1 / 2 + t * I)‖ = ‖z‖ / √n := by
  rw [norm_div, norm_natCast_cpow_of_re_ne_zero _ (by simp), Real.sqrt_eq_rpow]; simp

theorem integrable_short (b : Ideal (𝓞 F) → ℂ) (y T B : ℝ) : Integrable fun t : ℝ => ‖short b y (1 / 2 + (T + B * t : ℝ) * I)‖ ^ 2 * (1 + t ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.bdd_mul (Measurable.aestronglyMeasurable (by unfold short; fun_prop)) (.of_forall fun t => (norm_pow _ 2).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le (norm_sum_le_of_le _ fun _ _ => (norm_div_line ..).le)) 2))

def Turns (γ : ℂ → ℂ) (K : ℝ → ℝ) : Prop := ∃ (ε : ℂ) (θ : ℝ → ℝ), ‖ε‖ = 1 ∧ ∀ t : ℝ, γ (1 / 2 + t * I) = ε * exp (-θ t * I) ∧ HasDerivAt θ (K t) t

theorem turns_of_log {γ g : ℂ → ℂ} {K : ℝ → ℂ} {ε : ℂ} (n : ‖ε‖ = 1) (d : ∀ t : ℝ, HasDerivAt g (K t) (1 / 2 + t * I))
    (e : ∀ t : ℝ, γ (1 / 2 + t * I) = ε * conj (exp (g (1 / 2 + t * I))) / exp (g (1 / 2 + t * I))) : Turns γ fun t => 2 * (K t).re := by
  refine ⟨ε, fun t => 2 * (g (1 / 2 + t * I)).im, n, fun t => ⟨?_, .const_mul 2 ?_⟩⟩
  · rw [e, mul_div_assoc, ← exp_conj, ← exp_sub, neg_mul, ← sub_conj, neg_sub]
  exact (imCLM.hasFDerivAt.comp_hasDerivAt t ((d t).comp (t : ℂ) ((hasDerivAt_mul_const I).const_add (1 / 2))).comp_ofReal).congr_deriv (by simp)

structure Equation (b : Ideal (𝓞 F) → ℂ) (A : ℕ) (u B T κ : ℝ) where
  (η : ℝ) (L γ : ℂ → ℂ) (K : ℝ → ℝ)
  mem : η ∈ Icc (1 / 4) 1
  sums : Sums b L
  slow : Slow L (1 / 2 - η) (3 / 2 + η)
  slow_factor : Slow γ (1 / 2 - η) (1 / 2)
  eq (s : ℂ) : s.re = 1 / 2 - η → L s = γ s * conj (L (1 - conj s))
  le (s : ℂ) : s.re = 1 / 2 - η → ‖γ s‖ ≤ rexp (2 * η * u) * (B * (1 + |s.im|)) ^ A
  lindelof (s : ℂ) : s.re ∈ Icc (7 / 16 + η) (3 / 2 + η) → ‖L s‖ ≤ rexp (u / 64) * B * √(1 + |s.im|)
  turns : Turns γ K
  steady (t) : |t - T| ≤ B ^ 2 → |K t - κ| ≤ (B ^ 8)⁻¹

theorem Equation.near (E : Equation b A u B T κ) (p : 0 < B) (t : ℝ) :
    ‖E.γ (1 / 2 + (T + B * t : ℝ) * I) - E.γ (1 / 2 + T * I) * exp (-(t * I) * (B * κ : ℝ))‖ ≤ 2 * (B ^ 6)⁻¹ * (1 + |t|) ^ 6 := by
  obtain ⟨ε, θ, n, e⟩ := E.turns
  rw [(e _).1, (e _).1, mul_assoc, ← mul_sub, norm_mul, n, one_mul]
  obtain l | l := le_total B |t|
  · grw [norm_sub_le, ← show B ≤ 1 + |t| by linarith]; simp [norm_exp, p.ne']; norm_num
  have m : ‖T + B * t - T‖ ≤ B ^ 2 := by simp [abs_of_pos p, sq]; gcongr
  have := (convex_closedBall T (B ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => θ x - κ * x)
    (fun x _ => ((e x).2.sub (hasDerivAt_const_mul κ)).hasDerivWithinAt) E.steady (Metric.mem_closedBall_self (sq_nonneg B)) (mem_closedBall_iff_norm.2 m)
  have lip (x y : ℝ) : ‖exp (-x * I) - exp (-y * I)‖ ≤ ‖x - y‖ := by
    rw [show exp (-y * I) = exp (-x * I) * exp (I * (x - y : ℝ)) by rw [← exp_add]; push_cast; ring_nf, norm_sub_rev, ← mul_sub_one]
    exact (norm_mul_le_of_le (by simp [norm_exp]) Real.norm_exp_I_mul_ofReal_sub_one_le).trans (one_mul _).le
  rw [← exp_add, show -θ T * I + -(t * I) * (B * κ : ℝ) = -(θ T + κ * B * t : ℝ) * I by push_cast; ring]
  grw [lip, show θ (T + B * t) - (θ T + κ * B * t) = θ (T + B * t) - κ * (T + B * t) - (θ T - κ * T) by ring, this, m, ← abs_nonneg t]
  field_simp; norm_num

variable (F) in
theorem far : ∃ C ≥ 0, ∀ {b : Ideal (𝓞 F) → ℂ} {A u B T κ} (E : Equation b A u B T κ), 0 ≤ u → 0 ≤ B → ∀ s : ℂ, s.re = 1 / 2 - E.η →
    ‖E.L s - E.γ s * conj (short b (u / 2) (1 - conj s))‖ ≤ C * rexp (2 * E.η * u - u / 64) * (B * (1 + |s.im|)) ^ (A + 1) := by
  obtain ⟨C, p, h⟩ := short_near F
  refine ⟨C, p, fun {b A u B T κ} E _ _ s r => ?_⟩
  have := E.mem.1
  have mem {w : ℂ} (m : w.re ∈ Icc (-(1 / 16)) 1) : (1 - conj s + w).re ∈ Icc (7 / 16 + E.η) (3 / 2 + E.η) := by simp; constructor <;> linarith [m.1, m.2]
  replace h := h b E.L (1 - conj s) (rexp (u / 64) * B * (1 + |s.im|)) (u / 2) E.sums (by simp; linarith) (by positivity)
    (E.slow.differentiable.comp (by fun_prop) fun w m => Icc_subset_Icc_left (by linarith) (mem m)) fun w m => by
      grw [E.lindelof _ (mem m), show (1 - conj s + w).im = s.im + w.im by simp, one_add_abs_le, Real.sqrt_mul (by positivity), ← mul_assoc]
      gcongr; simp
  grw [E.eq s r, ← mul_sub, ← map_sub, norm_mul, norm_conj, h, E.le s r, show 2 * E.η * u - u / 64 = 2 * E.η * u + u / 64 + -(1 / 16) * (u / 2) by ring]
  simp only [Real.exp_add, pow_succ]; linarith

variable (F A) in
theorem normSq_le_integral_short : ∃ C ≥ 0, ∀ {a} {ψ : Hecke F} {u B T κ}, Equation (fun 𝔫 => a 𝔫 * ψ.χ 𝔫) A u B T κ → 0 ≤ u → 1 ≤ B → ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ x,
    rexp (|x - 2 * u| - u / 64) * (B * (B + |T|)) ^ (A + 1) ≤ (B ^ 6)⁻¹ →
    ‖twistedIdealSum a B T ψ x - ε * conj (∑ 𝔫 ∈ ideals F (rexp (u / 2)), (1 - 𝔫.absNorm / rexp (u / 2) : ℝ) * term a B T (κ - x) 𝔫 * ψ.χ 𝔫)‖ ^ 2 ≤
      C * (B ^ 6)⁻¹ ^ 2 * (1 + ∫ t : ℝ, ‖short (fun 𝔫 => a 𝔫 * ψ.χ 𝔫) (u / 2) (1 / 2 + (T + B * t : ℝ) * I)‖ ^ 2 * (1 + t ^ 2)⁻¹) := by
  obtain ⟨C, _, far⟩ := far F
  obtain ⟨D, _, first⟩ := smear_sq_le (A + 1)
  obtain ⟨D', _, second⟩ := smear_sq_le 6
  refine ⟨2 * max (D * C ^ 2 * π) (D' * 2 ^ 2), by positivity, fun {a ψ u B T κ} E u₀ one =>
    ⟨E.γ (1 / 2 + T * I), by obtain ⟨ε, θ, n, e⟩ := E.turns; rw [(e T).1]; simpa [norm_exp], fun x small => ?_⟩⟩
  have p := one_pos.trans_le one
  obtain ⟨η₀, η₁⟩ := E.mem
  rw [E.sums.twistedIdealSum_eq one]
  set z := 1 / 2 + T * I with hz
  obtain ⟨σ, e⟩ : ∃ σ, B * σ = -E.η := ⟨_, mul_div_cancel₀ _ p.ne'⟩
  have l : -1 ≤ σ := by nlinarith
  have n : σ ≤ 0 := by nlinarith
  let c (𝔫 : Ideal (𝓞 F)) := conj ((1 - 𝔫.absNorm / rexp (u / 2) : ℝ) * (a 𝔫 * ψ.χ 𝔫) / (𝔫.absNorm : ℂ) ^ z)
  let P (w) := ∑ 𝔫 ∈ ideals F (rexp (u / 2)), c 𝔫 * exp (-w * (-B * Real.log 𝔫.absNorm : ℝ))
  let Q (w) := ∑ 𝔫 ∈ ideals F (rexp (u / 2)), E.γ z * c 𝔫 * exp (-w * (B * κ + -B * Real.log 𝔫.absNorm : ℝ))
  have eP (w) : P w = conj (short (fun 𝔫 => a 𝔫 * ψ.χ 𝔫) (u / 2) (1 - conj (z + B * w))) := by
    refine (Finset.sum_congr rfl fun 𝔫 m => ?_).trans (map_sum ..).symm
    simp only [c, div_cpow (mem_ideals.1 m).1, map_mul, mul_assoc, ← exp_conj, ← exp_add, conj_ofReal]
    simp [z, map_ofNat]; ring_nf; simp
  have eQ (w) : Q w = E.γ z * exp (-w * (B * κ : ℝ)) * P w := by
    simp only [P, Q, Finset.mul_sum, ofReal_add, mul_add, exp_add, mul_mul_mul_comm (E.γ z) (c _)]
  have sL : Slow (fun w => E.L (z + B * w)) σ B⁻¹ := E.slow.comp one z (by simp [z, e]) (by simp [z, p.ne']; linarith)
  have sP : Slow (fun w => E.γ (z + B * w) * P w) σ 0 := (E.slow_factor.comp one z (by simp [z, e]) (by simp [z])).mul (.sum ..)
  have i := integrable_short (fun 𝔫 => a 𝔫 * ψ.χ 𝔫) (u / 2) T B
  replace first := first (fun w => E.L (z + B * w) - E.γ (z + B * w) * P w) σ (B * x) (fun _ => C * (B ^ 6)⁻¹) (abs_le.2 ⟨l, by linarith⟩)
    (integrable_inv_one_add_sq.const_mul _) fun t => by
      have : σ * (B * x) + (2 * E.η * u - u / 64) ≤ |x - 2 * u| - u / 64 := by
        rw [← mul_assoc, mul_comm σ, e]; nlinarith [neg_le_abs (x - 2 * u), abs_nonneg (x - 2 * u)]
      grw [eP, far E u₀ p.le _ (by simp [z, e]; ring), show (z + B * (σ + t * I)).im = T + B * t by simp [z], height_le one, ← small, ← this, Real.exp_add]
      simp only [mul_pow]; linarith
  replace second := second (fun w => E.γ (z + B * w) * P w - Q w) 0 (B * x)
    (fun t => 2 * (B ^ 6)⁻¹ * ‖short (fun 𝔫 => a 𝔫 * ψ.χ 𝔫) (u / 2) (1 / 2 + (T + B * t : ℝ) * I)‖) (by simp)
    ((i.const_mul ((2 * (B ^ 6)⁻¹) ^ 2)).congr (.of_forall fun t => by ring)) fun t => by
      rw [zero_mul, Real.exp_zero, one_mul, ofReal_zero, zero_add, eQ, ← sub_mul, eP, show z + B * (t * I) = 1 / 2 + (T + B * t : ℝ) * I by simp [z]; ring]
      grw [norm_mul, norm_conj, hz, E.near p, mirror_line, mul_right_comm]
  rw [(sL.mono le_rfl (n.trans (inv_pos.2 p).le)).smear_sub (sP.mono le_rfl n) l (by linarith), sP.shift l n zero_le_one,
    sL.shift l (n.trans (inv_pos.2 p).le) (inv_le_one_of_one_le₀ one), integral_const_mul, integral_univ_inv_one_add_sq] at first
  rw [(sP.mono n le_rfl).smear_sub (.sum ..) (by simp) (by simp), smear_sum] at second
  simp only [mul_pow _ ‖_‖, mul_assoc ((2 * (B ^ 6)⁻¹) ^ 2), integral_const_mul] at second
  rw [map_sum, Finset.mul_sum, Finset.sum_congr rfl (g := fun 𝔫 => E.γ z * c 𝔫 * bump (B * x - (B * κ + -B * Real.log 𝔫.absNorm))) fun 𝔫 _ => by
    simp only [term_eq, c, z, map_mul, map_div₀, conj_ofReal, bump]; ring_nf]
  grw [norm_sub_le_norm_sub_add_norm_sub _ (smear (fun w => E.γ (z + B * w) * P w) 0 (B * x)), add_sq_le, first, second, mul_one_add]
  nth_grw 1 [← le_max_left]; grw [← le_max_right]; linarith

theorem sieve_le {𝔮 : Place F} (X : Family 𝔮 B) {Z δ : ℝ} (z : Z ^ 2 ≤ pnorm 𝔮) {c : Ideal (𝓞 F) → ℂ} (h : ∀ 𝔫 ∈ ideals F Z, ‖c 𝔫‖ ≤ δ * (‖a 𝔫‖ / √𝔫.absNorm)) :
    ∑ i, X.w i * ‖∑ 𝔫 ∈ ideals F Z, c 𝔫 * (X.ψ i).χ 𝔫‖ ^ 2 ≤ 2 * (δ ^ 2 * ∑ 𝔫 ∈ ideals F Z, ‖a 𝔫‖ ^ 2 / 𝔫.absNorm) := by
  grw [X.sieve c z, Finset.mul_sum _ _ (δ ^ 2)]
  gcongr 2 with 𝔫 m
  grw [h 𝔫 m]; simp [mul_pow, div_pow]

theorem mass_le {𝔮 : Place F} (X : Family 𝔮 B) : ∑ i, X.w i ≤ 2 := by
  have : ideals F 1 = {1} := by ext 𝔫; simp only [mem_ideals, ne_eq, Finset.mem_singleton, Ideal.one_eq_top, ← Ideal.absNorm_eq_zero_iff, ← Ideal.absNorm_eq_one_iff, Nat.cast_le_one]; omega
  simpa [this, -Ideal.one_eq_top] using X.sieve (Z := 1) 1 (by linarith [two_le_pnorm 𝔮])

theorem reflects (m : Moment a 2) (k A : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ᶠ B : ℝ in atTop, ∀ T ∈ Icc (B ^ k) (2 * B ^ k), ∀ 𝔮 ∈ moduli F (B ^ l), ∀ κ,
    |κ - 2 * Real.log (pnorm 𝔮)| ≤ k ^ 2 * Real.log B → (∀ ψ, Admissible 𝔮 B ψ → Nonempty (Equation (fun 𝔫 => a 𝔫 * ψ.χ 𝔫) A (Real.log (pnorm 𝔮)) B T κ)) →
      Reflects a 𝔮 B T k := by
  obtain ⟨C, _, h⟩ := normSq_le_integral_short F A
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (64 * (4 * k ^ 2 + (k + 3) * (A + 1) + 6) : ℝ)] with l big
  obtain ⟨M, m⟩ := m ((l + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (20 * C + 4), Real.tendsto_log_atTop.eventually_ge_atTop 1] with B hM hC lB T t 𝔮 q κ near E
  have one : 1 ≤ B := by linarith
  have p := one_pos.trans_le one
  obtain ⟨-, q₁, q₂⟩ := mem_moduli.1 q
  refine ⟨κ, near, fun X => ?_⟩
  have z : rexp (Real.log (pnorm 𝔮) / 2) ^ 2 = pnorm 𝔮 := by rw [sq, ← Real.exp_add, add_halves, Real.exp_log (pnorm_pos 𝔮)]
  have low := Real.log_le_log (by positivity) q₁
  grw [Real.log_pow, ← big] at low
  have u₀ := Real.log_natCast_nonneg (pnorm 𝔮)
  generalize Real.log (pnorm 𝔮) = u at *
  choose ε n e using fun i => h (E _ (X.admissible i)).some u₀ one
  refine ⟨ε, fun i => (n i).le, fun x hx => ?_⟩
  set Z := rexp (u / 2)
  have mom : ∑ 𝔫 ∈ ideals F Z, ‖a 𝔫‖ ^ 2 / 𝔫.absNorm ≤ B ^ 2 := by
    have : Z ≤ B ^ (l + 1) := by grw [le_self_pow₀ (a := Z) (Real.one_le_exp (by positivity)) two_ne_zero, z, q₂, pow_succ']; gcongr; linarith
    grw [ideals_mono this, m _ (one_le_pow₀ one), Real.pow_rpow_inv_natCast p.le (by simp), hM, sq]
  replace e i := e i x <| by
    have : B + |T| ≤ B ^ (k + 2) := by
      rw [abs_of_pos ((pow_pos p k).trans_le t.1), pow_add]; nlinarith [t.2, one_le_pow₀ (n := k) one, show B + 2 ≤ B ^ 2 by nlinarith]
    grw [this, ← pow_succ', ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp; linarith
  have cut : rexp (κ - x + 1) / Z ≤ (B ^ 6)⁻¹ := by
    rw [← Real.exp_sub, ← Real.le_log_iff_exp_le (by positivity)]
    simp; linarith [abs_le.1 near, abs_le.1 hx, show 0 ≤ (k + 3) * (A + 1) * B.log by positivity, show 0 ≤ k ^ 2 * B.log by positivity]
  have tail := sieve_le (a := a) X z.le (δ := (B ^ 6)⁻¹) (c := fun 𝔫 => (𝔫.absNorm / Z : ℝ) * term a B T (κ - x) 𝔫) fun 𝔫 _ => by
    by_cases i : 𝔫 ∈ ideals F (rexp (κ - x + 1)); swap
    · rw [term_eq_zero one i, mul_zero, norm_zero]; positivity
    refine norm_mul_le_of_le (by grw [Complex.norm_of_nonneg (by positivity), (mem_ideals.1 i).2, cut]) ?_
    grw [term_eq, norm_mul, norm_real, Real.norm_eq_abs, bump_le, mul_one, norm_div_line]
  have int i := (integrable_short (fun 𝔫 => a 𝔫 * (X.ψ i).χ 𝔫) (u / 2) T B).const_mul (X.w i)
  have mean := integral_mono (integrable_finsetSum .univ fun i _ => int i) (integrable_inv_one_add_sq.const_mul (2 * (1 ^ 2 * B ^ 2))) fun t => by
    simp only [← mul_assoc (X.w _), ← Finset.sum_mul, short, ← mul_assoc _ (a _), mul_div_right_comm _ ((X.ψ _).χ _)]
    grw [sieve_le (a := a) X z.le (δ := 1) fun 𝔫 i => ?_, mom]
    rw [mul_div_assoc]
    refine norm_mul_le_of_le ?_ (norm_div_line ..).le
    rw [Complex.norm_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (mem_ideals.1 i).2 (by positivity)))]; simp; positivity
  rw [integral_finsetSum _ fun i _ => int i] at mean
  simp only [integral_const_mul, integral_univ_inv_one_add_sq] at mean
  have split i : twistedIdealSum a B T (X.ψ i) (κ - x) = ∑ 𝔫 ∈ ideals F Z, (1 - 𝔫.absNorm / Z : ℝ) * term a B T (κ - x) 𝔫 * (X.ψ i).χ 𝔫 +
      ∑ 𝔫 ∈ ideals F Z, (𝔫.absNorm / Z : ℝ) * term a B T (κ - x) 𝔫 * (X.ψ i).χ 𝔫 := by
    simp only [← Finset.sum_add_distrib, ← add_mul, ← ofReal_add, sub_add_cancel, ofReal_one, one_mul]
    exact Finset.sum_subset (ideals_mono ((div_le_one (by positivity)).1 (cut.trans (inv_le_one_of_one_le₀ (one_le_pow₀ one))))) fun 𝔫 _ i => by
      rw [term_eq_zero one i, zero_mul]
  have tri {x y z ε : ℂ} {r} (n : ‖ε‖ = 1) (h : ‖x - ε * conj y‖ ^ 2 ≤ r) : ‖x - ε * conj (y + z)‖ ^ 2 ≤ 2 * (r + ‖z‖ ^ 2) := by
    grw [map_add, mul_add, ← sub_sub, norm_sub_le, add_sq_le, h]; simp [n]
  simp only [split]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (tri (n i) (e i)) (X.nonneg i)).trans ?_
  simp only [mul_add (X.w _), mul_left_comm (X.w _) 2, mul_left_comm (X.w _) (C * _), ← Finset.mul_sum, Finset.sum_add_distrib, mul_one]
  grw [mean, tail, mass_le, mom, Real.pi_le_four, show 2 + 2 * (1 ^ 2 * B ^ 2) * 4 ≤ 10 * B ^ 2 by nlinarith]
  field_simp; nlinarith only [hC, one]

end Automorphic.Twists
