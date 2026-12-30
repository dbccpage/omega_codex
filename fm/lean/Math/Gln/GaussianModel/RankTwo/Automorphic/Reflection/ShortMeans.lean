import Gln.GaussianModel.RankTwo.Automorphic.Reflection.Means

noncomputable section
namespace Automorphic.Reflection
open NumberField Finset ComplexConjugate Filter MeasureTheory
variable {F : Type} [Field F] [NumberField F] {a b : Ideal (𝓞 F) → ℂ} {Z : ℝ} {S : Finset (Place F)} {p : ℕ} (o : Setup S)

theorem Setup.square {x} (le : (x + 1 : ℝ).exp ≤ Z) (big : Z ^ 2 ≤ pnorm o.𝔮) (h : ∑ 𝔫 ∈ ideals F Z, ‖a 𝔫‖ ^ 2 * wt 𝔫 ≤ o.t) :
    ∑ i, o.X.w i * ‖o.waves a i x‖ ^ 2 ≤ 2 * o.t := by
  simp only [waves, ContinuousMap.coe_mk, twistedIdealSum, sum_term o.big le]
  refine (o.X.sieve _ big).trans (mul_le_mul_of_nonneg_left (h.trans' (sum_le_sum fun 𝔫 _ => ?_)) zero_le_two)
  grw [norm_term, mul_pow, Real.sq_sqrt (wt_nonneg _)]

def Setup.Close (f g : o.X.ι → C(ℝ, ℂ)) (x : ℝ) : Prop :=
  ∑ i, o.X.w i * ‖f i x - g i x‖ ^ 2 ≤ ((o.t ^ 50) ^ 8)⁻¹ ∧ ∑ i, o.X.w i * ‖g i x‖ ^ 2 ≤ 2 * o.t

theorem Setup.pair_sub {f f' g g' k} (h : ∀ x ∈ Set.Icc 0 1, o.Close f f' (o.u + k.2 + x - shift S k.1) ∧ o.Close g g' (o.u + k.2 + x)) :
    ‖o.pair f g k - o.pair f' g' k‖ ≤ 8 / o.t ^ 2 := by
  have pos := one_pos.trans_le o.one
  have am {L : ℝ} (l : 1 ≤ L) (x x' y y' : ℂ) :
      ‖x * conj y - x' * conj y'‖ ≤ 2 * L * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) + L⁻¹ * (‖x'‖ ^ 2 + ‖y'‖ ^ 2) := by
    have (u v : ℝ) : u * v ≤ L * u ^ 2 + L⁻¹ * v ^ 2 := by field_simp; nlinarith [sq_nonneg (L * u - v), sq_nonneg (L * u), sq_nonneg v]
    grw [show x * conj y - x' * conj y' = (x - x') * conj (y - y') + (x - x') * conj y' + conj (y - y') * x' by simp; ring, norm_add₃_le]
    simp only [norm_mul, Complex.norm_conj]
    nlinarith [this ‖x - x'‖ ‖y'‖, this ‖y - y'‖ ‖x'‖, sq_nonneg (‖x - x'‖ - ‖y - y'‖), sq_nonneg ‖x - x'‖, sq_nonneg ‖y - y'‖]
  have l : 1 ≤ o.t ^ 53 := one_le_pow₀ o.one
  rw [pair, pair, ← mul_sub, ← intervalIntegral.integral_sub, norm_mul, Complex.norm_of_nonneg (by positivity)]
  any_goals exact Continuous.intervalIntegrable (by fun_prop) ..
  grw [intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 / o.t ^ 52), sub_zero, abs_of_nonneg o.mem.1, o.mem.2]
  · apply le_of_eq; field_simp
  intro x m
  rw [Set.uIoc_of_le o.mem.1] at m
  obtain ⟨c, d⟩ := h x ⟨m.1.le, m.2.trans o.mem.2⟩
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add c.1 d.1) (by positivity : 0 ≤ 2 * o.t ^ 53))
    (mul_le_mul_of_nonneg_left (add_le_add c.2 d.2) (by positivity : 0 ≤ (o.t ^ 53)⁻¹))).trans ?_)
  · simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum, ← mul_sub]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_mul, norm_mul, norm_z, one_mul, Complex.norm_of_nonneg (o.X.nonneg i)]
    exact (mul_le_mul_of_nonneg_left (am l ..) (o.X.nonneg i)).trans_eq (by ring)
  · have : ((o.t ^ 50) ^ 8)⁻¹ ≤ (o.t ^ 105)⁻¹ := by rw [← pow_mul]; exact inv_pow_le_inv_pow_of_le o.one (by norm_num)
    grw [this]; apply le_of_eq; field_simp; ring

theorem Setup.short_le (h : Small a b Z o.t) (one : 1 ≤ Z) (big : o.t ^ 10 * Z ^ 4 ≤ pnorm o.𝔮) (two : 2 ≤ o.t) {k : _ × ℝ}
    (za : ∀ 𝔫 ≠ ⊥, p ∣ 𝔫.absNorm → a 𝔫 = 0) (zb : ∀ 𝔫 ≠ ⊥, p ∣ 𝔫.absNorm → b 𝔫 = 0)
    (le : ∀ x ∈ Set.Icc 0 1, (o.κ - (o.u + k.2 + x - shift S k.1) + 1).exp ≤ Z ∧ (o.κ' - (o.u + k.2 + x) + 1).exp ≤ Z)
    (far : Far p (o.t ^ 20) (2 / o.t ^ 50) (o.κ' - o.κ - shift S k.1)) : ‖o.short a b k‖ ≤ 11 / o.t ^ 2 := by
  have pos := one_pos.trans_le o.one
  obtain ⟨f, hf⟩ : ∃ f : _ → _ → ℝ → ℂ, f = fun 𝔫 𝔪 x =>
    conj (term a (o.t ^ 50) o.T (o.κ - (o.u + k.2 + x - shift S k.1)) 𝔫) * term b (o.t ^ 50) o.T (o.κ' - (o.u + k.2 + x)) 𝔪 := ⟨_, rfl⟩
  have cf (𝔫 𝔪) : Continuous (f 𝔫 𝔪) := hf ▸ (continuous_term.comp (by fun_prop)).star.mul (continuous_term.comp (by fun_prop))
  have ne {𝔫 𝔪 x} (n : f 𝔫 𝔪 x ≠ 0) := (show _ ∧ _ by simpa only [hf, mul_ne_zero_iff, map_ne_zero] using n :
    term a _ o.T (o.κ - (o.u + k.2 + x - shift S k.1)) 𝔫 ≠ 0 ∧ term b _ o.T (o.κ' - (o.u + k.2 + x)) 𝔪 ≠ 0).imp (term_ne_zero o.big) (term_ne_zero o.big)
  have ex {𝔫 𝔪} (n : ∫ x in 0..o.h, f 𝔫 𝔪 x ≠ 0) : ∃ x ∈ Set.Icc 0 1, f 𝔫 𝔪 x ≠ 0 := by
    contrapose! n
    rw [intervalIntegral.integral_of_le o.mem.1]; exact setIntegral_eq_zero_of_forall_eq_zero fun x m => n x ⟨m.1.le, m.2.trans o.mem.2⟩
  refine le_trans ?_ (h.bilinear o.X one big (by positivity) ?_ far (W := fun 𝔫 𝔪 => (o.t ^ 50 : ℝ) * ∫ x in 0..o.h, f 𝔫 𝔪 x) (fun 𝔫 𝔪 => ?_) fun 𝔫 𝔪 n => ?_)
  · have sum {ι : Type} (s : Finset ι) (g : ι → ℝ → ℂ) (c : ∀ i, Continuous (g i)) : ∑ i ∈ s, ∫ x in 0..o.h, g i x = ∫ x in 0..o.h, ∑ i ∈ s, g i x :=
      (intervalIntegral.integral_finsetSum fun i _ => (c i).intervalIntegrable ..).symm
    rw [short, pair, ← sum _ _ fun _ => by fun_prop, mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    simp only [mul_assoc, ← mul_sum, ← intervalIntegral.integral_mul_const]
    rw [sum_congr rfl fun 𝔫 _ => sum _ _ fun _ => by fun_prop, sum _ _ fun _ => by fun_prop]
    have this (x) : mirror o.ε o.κ (o.waves a) i (o.u + k.2 + x - shift S k.1) * conj (mirror o.ε' o.κ' (o.waves b) i (o.u + k.2 + x)) =
        o.ε i * conj (o.ε' i) * ∑ 𝔫 ∈ ideals F Z, ∑ 𝔪 ∈ ideals F Z, f 𝔫 𝔪 x * (conj ((o.X.ψ i).χ 𝔫) * (o.X.ψ i).χ 𝔪) ∨ x ∉ Set.uIcc 0 o.h :=
      or_iff_not_imp_right.2 fun m => by
        rw [not_not, Set.uIcc_of_le o.mem.1] at m
        have l := le x ⟨m.1, m.2.trans o.mem.2⟩
        simp only [mirror, waves, ContinuousMap.coe_mk, twistedIdealSum, map_mul, Complex.conj_conj, sum_term o.big l.1, sum_term o.big l.2]
        rw [mul_mul_mul_comm, map_sum, sum_mul_sum, hf]; simp only [map_mul, mul_mul_mul_comm (conj (term ..))]
    simp only [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr fun x m => (this x).neg_resolve_right m, intervalIntegral.integral_const_mul]
    have := o.X.nonneg i
    simp only [norm_mul, norm_z, Complex.norm_conj, Complex.norm_of_nonneg this]
    grw [o.le i, o.le' i]; apply le_of_eq; ring
  · field_simp; exact two.trans (le_self_pow₀ o.one (by norm_num))
  · by_cases n : ∫ x in 0..o.h, f 𝔫 𝔪 x = 0
    · rw [n, mul_zero, norm_zero]; positivity
    obtain ⟨x, m, n⟩ := ex n
    have l := h.le 𝔫 (mem_ideals.2 ⟨(ne n).1.2.1, (mem_ideals.1 (mem_exp.2 ⟨(ne n).1.2.1, by
      linarith [abs_le.1 (ne n).1.2.2, inv_le_one_of_one_le₀ o.big]⟩)).2.trans (le x m).1⟩)
    have i := (integrable_indicator_iff (μ := volume) (measurableSet_closedBall (x := o.κ' - o.u - k.2 - lg 𝔪) (ε := (o.t ^ 50)⁻¹))).2
      (integrableOn_const (C := o.t * ‖b 𝔪‖ * √(wt 𝔫 * wt 𝔪)) measure_closedBall_lt_top.ne)
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), intervalIntegral.integral_of_le o.mem.1]
    grw [norm_integral_le_of_norm_le i.integrableOn (.of_forall fun x => ?_), setIntegral_le_integral i
      (.of_forall (Set.indicator_nonneg fun _ _ => by positivity)), integral_indicator_const _ measurableSet_closedBall,
      Real.volume_real_closedBall (by positivity)]
    · apply le_of_eq; rw [smul_eq_mul]; field_simp
    by_cases n : f 𝔫 𝔪 x = 0
    · rw [n, norm_zero]; exact Set.indicator_nonneg (fun _ _ => by positivity) _
    rw [Set.indicator_of_mem (by rw [Metric.mem_closedBall', Real.dist_eq]; convert (ne n).2.2.2 using 2; ring), hf]
    grw [norm_mul, Complex.norm_conj, norm_term, norm_term, l, Real.sqrt_mul (wt_nonneg _)]; apply le_of_eq; ring
  · obtain ⟨x, -, n⟩ := ex (right_ne_zero_of_mul n)
    obtain ⟨⟨a, n, l⟩, b, m, k⟩ := ne n
    refine ⟨?_, mt (za _ n) a, mt (zb _ m) b⟩
    rw [abs_le] at l k ⊢; rw [div_eq_mul_inv]; constructor <;> linarith

theorem far_or (prime : p.Prime) {r s : ℕ} {H η κ : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (ne : r.factorization p ≠ s.factorization p)
    (small : 2 * η * (H * H * (r + s)) < 1) : Far p H η κ ∨ Far p H η (κ + Real.log r - Real.log s) := by
  by_contra h; simp only [Far] at h; push Not at h
  obtain ⟨⟨n, m, dn, dm, l, hn, hm⟩, n', m', dn', dm', l', hn', hm'⟩ := h
  have nz {n} (h : ¬p ∣ n) : n ≠ 0 := by rintro rfl; simp at h
  have := nz dn; have := nz dm; have := nz dn'; have := nz dm'
  have p₁ := (abs_nonneg _).trans l
  have p₂ := n.cast_nonneg.trans hn.le
  have key (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (l : Real.log x - Real.log y ≤ 2 * η) (le : x ≤ H * H * (r + s)) : x ≤ y := by
    have := Real.log_le_sub_one_of_pos (x := y / x) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    have : 1 - 2 * η ≤ y / x := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    exact Nat.le_of_lt_add_one (Nat.cast_lt (α := ℝ).1 (by push_cast; nlinarith))
  rw [abs_le] at l l'
  have e : m * n' * r = m' * n * s := by
    apply le_antisymm <;> refine key _ _ (by positivity) (by positivity) ?_ (by push_cast; gcongr; simp) <;>
      push_cast <;> simp (disch := positivity) only [Real.log_mul] <;> linarith
  have := congr(Nat.factorization $e p)
  simp (disch := positivity) only [Nat.factorization_mul] at this
  exact ne (by simpa [Nat.factorization_eq_zero_of_not_dvd, dn, dm, dn', dm'] using this)

end Automorphic.Reflection
