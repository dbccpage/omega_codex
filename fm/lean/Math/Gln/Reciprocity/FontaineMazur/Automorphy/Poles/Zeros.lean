import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Laplace

noncomputable section

open MeasureTheory Real Set Filter Topology Metric
open scoped Nat

namespace FontaineMazurTheory.Automorphy.Poles

theorem convolve_comm (f g : ℝ → ℂ) : convolve f g = convolve g f := by
  ext t
  rw [convolve, ← integral_sub_left_eq_self _ _ t]
  simp [convolve, mul_comm]

theorem exists_quotient {D l b : ℝ → ℂ} {Λ Θ B X : ℝ} (hl : HalfLineExponentialBound (-1) Λ (-B) l) (cont : Continuous D)
    (zero : ∀ t < -1, D t = 0) (hD : ∀ y ≤ X + 2, ‖D y‖ ≤ exp (Θ + -(B + 1) * y)) (hb : convolve D l = b)
    (cb : Continuous b) (ends : ∀ t > X, b t = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z : ℂ, -B + 1 ≤ z.re →
      ‖G z * laplace l z - laplace b z‖ ≤ exp (Θ + 1 + Λ + (-B - z.re) * X) := by
  let D₁ (y : ℝ) := smoothTransition (X + 2 - y) * D y
  have top (y) (hy : y > X + 2) : D₁ y = 0 := by simp [D₁, smoothTransition.zero_of_nonpos (sub_nonpos.2 hy.le)]
  have h₁ : HalfLineExponentialBound (-1) Θ (-(B + 1)) D₁ := ⟨by fun_prop, fun t ht => by simp [D₁, zero t ht], fun y => by
    rcases le_or_gt y (X + 2) with hy | hy
    · grw [norm_mul, Complex.norm_of_nonneg (smoothTransition.nonneg _), smoothTransition.le_one, one_mul, hD y hy]
    · simp [top y hy, exp_nonneg]⟩
  have h₂ := (h₁.convolve hl (by linarith)).mono (M' := Θ + 1 + Λ) le_rfl (by linarith)
  have eq (t) (ht : t ≤ X) : convolve D₁ l t = b t := hb ▸ integral_congr_ae (.of_forall fun y => by
    rcases le_or_gt y (X + 1) with hy | hy
    · simp [D₁, smoothTransition.one_of_one_le (show 1 ≤ X + 2 - y by linarith)]
    · simp [hl.2 (t - y) (by linarith)])
  have h₃ : HalfLineExponentialBound X (Θ + 1 + Λ) (-B) (convolve D₁ l - b) := ⟨h₂.1.sub cb, fun t ht => by simp [eq t ht.le], fun t => by
    rcases le_or_gt t X with ht | ht
    · simp [eq t ht, exp_nonneg]
    · simpa [ends t ht] using h₂.3 t⟩
  refine ⟨_, differentiable_laplace h₁.1 h₁.2 top, fun z hz => ?_⟩
  have := h₂.laplace_sub h₃ (z := z) (by linarith) (by linarith)
  rw [sub_sub_cancel] at this
  rw [← h₁.laplace_convolve hl (by linarith) (by linarith), this, sub_sub_cancel]
  exact h₃.norm_laplace_le hz

theorem norm_iteratedDeriv_le_of_near {S G L : ℂ → ℂ} {z₀ : ℂ} {ε : ℝ} {i : ℕ} (hS : Differentiable ℂ S)
    (hG : DifferentiableOn ℂ G (closedBall z₀ 1)) (hL : DifferentiableOn ℂ L (closedBall z₀ 1))
    (hi : i < analyticOrderAt L z₀) (le : ∀ z ∈ closedBall z₀ 1, ‖G z * L z - S z‖ ≤ ε) :
    ‖iteratedDeriv i S z₀‖ ≤ i ! * ε := by
  have aG := hG.analyticAt (closedBall_mem_nhds _ one_pos)
  have aL := hL.analyticAt (closedBall_mem_nhds _ one_pos)
  have zero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := i + 1) (aG.mul aL)).1 (by
    rw [analyticOrderAt_mul aG aL]; exact le_add_left (Order.add_one_le_of_lt hi)) i i.lt_succ_self
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i one_pos
    (((hG.mul hL).sub hS.differentiableOn).diffContOnCl_ball subset_rfl) fun z hz => le z (sphere_subset_closedBall hz)
  rw [iteratedDeriv_sub (aG.mul aL).contDiffAt hS.contDiff.contDiffAt, zero] at this
  simpa

structure IsWeight (R : ℝ) (α : ℝ → ℂ) : Prop where
  continuous : Continuous α
  left : ∀ t < -1, α t = 0
  right : ∀ t > 1, α t = 0
  large : ∀ z : ℂ, ‖z‖ ≤ R → 1 ≤ ‖laplace α z‖

namespace IsWeight

variable {R : ℝ} {α : ℝ → ℂ} (h : IsWeight R α)
include h

theorem causal (σ : ℝ) : ∃ M, HalfLineExponentialBound (-1) M σ α := HalfLineExponentialBound.of_compact h.1 h.2 h.3 σ

theorem differentiable : Differentiable ℂ (laplace α) := differentiable_laplace h.1 h.2 h.3

theorem ne_zero {z : ℂ} (hz : ‖z‖ ≤ R) : laplace α z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (h.4 z hz))

end IsWeight

variable {ι : Type*} [Countable ι] {ℓ : ι → ℝ} {E : ι → ℂ} {α u w l : ℝ → ℂ} {R B Y η : ℝ}

variable (ℓ E α u w l R B Y η) in
structure Band : Prop where
  radius : 20 ≤ R
  one_le : 1 ≤ Y
  pos : 0 < η
  le_one : η ≤ 1
  precision : 2 * R + 70 ≤ B * η
  weight : IsWeight R α
  series : AbsSumLEExp ℓ E Y 3
  first : HalfLineExponentialBound (-1) Y 3 u
  inverse : HalfLineExponentialBound (-1) Y 3 w
  decay : HalfLineExponentialBound (-1) (B * Y) (-B) l
  mul_eq : ∀ z : ℂ, z.re = 4 → laplace l z * laplace w z = laplace α z ^ 2
  small : ∀ x ≥ Y, ∀ t, |t - x| ≤ η * x → ‖shiftSum ℓ (fun e => E e * u (x - ℓ e)) w t‖ ≤ exp (-B * x)

namespace Band

variable (h : Band ℓ E α u w l R B Y η) {z₀ : ℂ} {i : ℕ}
include h

omit [Countable ι] in
theorem finite (x σ : ℝ) : ∃ M, AbsSumLEExp ℓ (fun e => E e * u (x - ℓ e)) M σ := by
  refine ⟨2 * Y + 3 * x + |σ| * (x + 1), h.series.mul fun e => ?_⟩
  rcases lt_or_ge (x - ℓ e) (-1) with k | k
  · simp [h.first.2 _ k, exp_nonneg]
  · exact (h.first.3 _).trans (exp_le_exp.2 (by nlinarith [h.series.1 e, neg_le_abs σ, abs_nonneg σ]))

theorem negligible (hz : ‖z₀‖ ≤ 14) (hi : i < analyticOrderAt (laplace l) z₀) {x : ℝ} (hx : 10 * Y ≤ η * x) :
    ‖iteratedDeriv i (dirichlet ℓ fun e => E e * u (x - ℓ e)) z₀‖ ≤ i ! * exp (-(R + 1) * x) := by
  have ⟨hR, hY, η0, η1, hB, hα, hE, hu, hw, hl, mul, small⟩ := h
  have x0 : 0 < x := pos_of_mul_pos_right (by linarith : 0 < η * x) η0.le
  have B0 : 0 < B := pos_of_mul_pos_left (by linarith : 0 < B * η) η0.le
  have ηx : η * x ≤ x := mul_le_of_le_one_left x0.le η1
  have Bη : B * η ≤ B := mul_le_of_le_one_right B0.le η1
  have hc : AbsSumLEExp ℓ (fun e => E e * u (x - ℓ e)) (2 * Y + 3 * x) 3 :=
    hE.mul fun e => (hu.3 _).trans (exp_le_exp.2 (by linarith [hE.1 e]))
  have hD := hc.causal hw
  have hκ (σ : ℝ) := (hα.causal (σ - 1)).choose_spec.convolve (hα.causal σ).choose_spec (by linarith)
  have hb := hc.causal (hκ 3)
  have transform (z : ℂ) : laplace (shiftSum ℓ (fun e => E e * u (x - ℓ e)) (convolve α α)) z =
      dirichlet ℓ (fun e => E e * u (x - ℓ e)) z * laplace α z ^ 2 := by
    obtain ⟨_, k⟩ := hα.causal (z.re - 1)
    rw [(h.finite x z.re).choose_spec.laplace_eq (hκ (z.re - 1)) le_rfl (by simp),
      k.laplace_convolve k (by simp) (by simp), sq]
  have eq := (hl.convolve hD (by linarith)).eq_of_laplace hb (c := 4) (by norm_num) (by norm_num) fun z hz => by
    rw [transform, hl.laplace_convolve hD (by linarith) (by linarith), hc.laplace_eq hw (by linarith) (by linarith),
      ← mul z hz]; ring
  obtain ⟨G, hG, near⟩ := exists_quotient (X := x + 3) (Θ := 15 * x + B * x - B * η * x + 5 * B) hl hD.1 hD.2
    (fun y hy => by
      rcases le_total y (x - η * x) with k | k
      · exact (hD.3 y).trans (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left k B0.le]))
      · exact (small x (by linarith) y (abs_le.2 ⟨by linarith, by linarith⟩)).trans (exp_le_exp.2 (by
          linarith [mul_le_mul_of_nonneg_left hy B0.le, mul_le_mul_of_nonneg_left ηx B0.le])))
    ((convolve_comm ..).trans eq) hb.1 fun t ht => by
      refine (tsum_congr fun e => ?_).trans tsum_zero
      rcases lt_or_ge (x - ℓ e) (-1) with k | k
      · simp [hu.2 _ k]
      refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun y => ?_))
      rcases lt_or_ge 1 y with k' | k'
      · simp [hα.3 y k']
      · simp [hα.3 (t - ℓ e - y) (by linarith)]
  have disc (z) (k : z ∈ closedBall z₀ 1) : ‖z‖ ≤ R ∧ -15 ≤ z.re := by
    have := norm_le_of_mem_closedBall k
    constructor <;> linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1]
  refine norm_iteratedDeriv_le_of_near (G := fun z => G z / laplace α z ^ 2)
    (fun z => (h.finite x (z.re - 1)).choose_spec.differentiableAt (by simp))
    (hG.differentiableOn.div (hα.differentiable.pow 2).differentiableOn fun z k => pow_ne_zero _ (hα.ne_zero (disc z k).1))
    (fun z k => (hl.differentiableAt (by linarith [(disc z k).2])).differentiableWithinAt) hi fun z k => ?_
  obtain ⟨k, k'⟩ := disc z k
  rw [div_mul_eq_mul_div, div_sub' (pow_ne_zero _ (hα.ne_zero k)), mul_comm (_ ^ 2), ← transform, norm_div, norm_pow]
  refine (div_le_self (norm_nonneg _) (one_le_pow₀ (hα.4 z k))).trans ((near z (by linarith)).trans (exp_le_exp.2 ?_))
  linarith [mul_le_mul_of_nonneg_left hx B0.le, mul_le_mul_of_nonneg_left hY B0.le, mul_le_mul_of_nonneg_left hB x0.le,
    mul_le_mul_of_nonneg_left k' x0.le, mul_le_mul_of_nonneg_left hR x0.le]

theorem exists_continuation (hz : ‖z₀‖ ≤ 14) (hi : i < analyticOrderAt (laplace l) z₀) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧ (∀ s ∈ ball (0 : ℂ) R, ‖G s‖ ≤ i ! * exp (40 / η * R * Y)) ∧
      ∀ s : ℂ, 18 < s.re → G s = laplace u s / laplace α s * iteratedDeriv i (dirichlet ℓ E) (s + z₀) := by
  have ⟨hR, hY, η0, η1, _, hα, hE, hu, _, _, _, _⟩ := h
  have re : -14 ≤ z₀.re := by linarith [(abs_le.1 (Complex.abs_re_le_norm z₀)).1]
  have fact : exp (log i !) = i ! := exp_log (by positivity)
  have hc : AbsSumLEExp ℓ (fun e => E e * (-ℓ e : ℂ) ^ i * Complex.exp (-z₀ * ℓ e)) (Y + log i !) 18 :=
    (hE.mul_pow i).mul fun e => by rw [norm_kernel, exp_le_exp]; nlinarith [hE.1 e]
  have hg := (hc.causal (hu.mono (M' := Y + 15) (by norm_num) (by linarith))).of_decay (x := 10 * (Y / η)) (B := R + 1)
    (by positivity) (by linarith) fun x hx => by
      have := h.negligible hz hi (x := x) (by rwa [← div_le_iff₀' η0, mul_div_assoc])
      rw [(h.finite x (-16)).choose_spec.iteratedDeriv_eq i (by linarith), ← fact, ← exp_add] at this
      refine le_trans (congrArg norm (tsum_congr fun e => ?_)).le (this.trans (exp_le_exp.2 (by linarith)))
      ring
  have disc (s : ℂ) (hs : s ∈ ball 0 R) : ‖s‖ ≤ R ∧ -R < s.re ∧ s.re < R :=
    ⟨(mem_ball_zero_iff.1 hs).le, abs_lt.1 ((Complex.abs_re_le_norm s).trans_lt (mem_ball_zero_iff.1 hs))⟩
  refine ⟨_, fun s hs => ((hg.differentiableAt (by linarith [(disc s hs).2.1])).div (hα.differentiable s)
    (hα.ne_zero (disc s hs).1)).differentiableWithinAt, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨k, k₁, k₂⟩ := disc s hs
    rw [Pi.div_apply, norm_div, ← fact, ← exp_add, show 40 / η * R * Y = 40 * R * (Y / η) by ring]
    refine (div_le_self (norm_nonneg _) (hα.4 s k)).trans ((hg.norm_laplace_le (by linarith)).trans (exp_le_exp.2 ?_))
    have : Y ≤ Y / η := le_div_self (by linarith) η0 η1
    nlinarith
  · rw [Pi.div_apply, hc.laplace_eq hu hs.le (by linarith), hE.iteratedDeriv_eq i (by rw [Complex.add_re]; linarith),
      mul_div_assoc, mul_comm]
    refine congrArg _ (tsum_congr fun e => ?_)
    rw [neg_add, add_mul, Complex.exp_add]; ring

end Band

end FontaineMazurTheory.Automorphy.Poles
