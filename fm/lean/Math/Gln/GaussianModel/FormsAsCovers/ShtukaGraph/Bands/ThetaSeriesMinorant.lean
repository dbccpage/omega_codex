import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.UnitVectorJets

namespace FormsAsCovers.Graph.GraphBandOrders
open Grand Real
open FormsAsCovers.Tube (ι grid)
open scoped SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
variable {d : ℕ} {f g : Euc (Fin d) → ℝ} {x : Euc (Fin d)} {κ : ℝ → ℝ} {σ β : ℝ} {O : Euc (Fin d) ≃ₗᵢ[ℝ] Euc (Fin d)}
local notation "V" => Euc (Fin d)

def node (σ : ℝ) (O : V ≃ₗᵢ[ℝ] V) (v : Fin d → ℤ) : V := exp (-σ / d) • O (ι v)

def theta (f : V → ℝ) (σ : ℝ) (O : V ≃ₗᵢ[ℝ] V) : ℝ := ∑' v, f (node σ O v)

@[simp] theorem node_zero : node σ O 0 = 0 := by simp [node]
theorem norm_node (v) : ‖node σ O v‖ = exp (-σ / d) * ‖ι v‖ := by simp [node, norm_smul]

theorem one_le_norm {v : Fin d → ℤ} (z : v ≠ 0) : 1 ≤ ‖ι v‖ := by
  obtain h | h := unit_cases v
  · exact h.1.ge
  · nlinarith [h.2.resolve_left z, norm_nonneg (ι v)]

theorem le_norm_node (l : σ ≤ 0) (O v) : ‖ι (n := d) v‖ ≤ ‖node σ O v‖ :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (div_nonneg (neg_nonneg.2 l) d.cast_nonneg))).trans (norm_node v).ge

theorem IsPair.hasSum (h : IsPair f g) (σ O) : HasSum (fun v => f (node σ O v)) (theta f σ O) := ((h.dilate (exp_pos _)).turn O).summable.hasSum

structure Narrow (κ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ κ
  zero {σ : ℝ} : 1 / 8 ≤ |σ| → κ σ = 0

variable [NeZero d]

theorem exp_div_pow (σ : ℝ) : exp (σ / d) ^ d = exp σ := by rw [← exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne _)]

theorem IsPair.theta_eq (h : IsPair f g) (σ O) : theta f σ O = exp σ * theta g (-σ) O := by
  refine ((h.dilate (exp_pos _)).turn O).poisson.trans ?_
  rw [tsum_mul_left, exp_div_pow]; simp [theta, node, ← exp_neg, neg_div]

theorem Narrow.far (k : Narrow κ) (h : 3 / 2 ≤ ‖x‖ ^ 2) : κ (-(d / 2) * log (‖x‖ ^ 2)) = 0 := by
  have : 1 / 3 ≤ log (‖x‖ ^ 2) := by grw [← h, ← one_sub_inv_le_log_of_pos] <;> norm_num
  exact k.zero (le_abs.2 (.inr (by nlinarith [Nat.one_le_cast (α := ℝ).2 (NeZero.one_le (n := d))])))

def radial (κ : ℝ → ℝ) (x : V) : ℝ := κ (-(d / 2) * log (‖x‖ ^ 2)) / (2 * d)

theorem Narrow.exists_error (k : Narrow κ) (b : HasDerivAt κ β 0) (F : 𝓢(V, ℝ)) (j : Jet F (κ 0 / (2 * d)) (-β / 2)) :
    F 0 = 0 ∧ ∃ e : V → ℝ, Small e ∧ (∀ v, e (ι v) = 0) ∧ ∀ x, 1 ≤ ‖x‖ → e x = F x - radial κ x := by
  have n : (d : ℝ) ≠ 0 := NeZero.ne _
  let c : ContDiffBump (1 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let q (r : ℝ) := c r * (κ (-(d / 2) * log r) / (2 * d))
  have z {r : ℝ} (h : r = 0 ∨ 2 ≤ r) : q =ᶠ[nhds r] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 (show r ∉ tsupport c by rw [c.tsupport_eq]; simp [c, dist_eq]; grind)).mono fun _ h => mul_eq_zero_of_left h _
  have smooth : ContDiff ℝ ∞ q := contDiff_iff_contDiffAt.2 fun r => if h : r = 0 then contDiffAt_const.congr_of_eventuallyEq (z (.inl h)) else
    c.contDiffAt.mul ((k.smooth.contDiffAt.comp r (contDiffAt_const.mul (contDiffAt_log.2 h))).div_const _)
  have s : HasCompactSupport fun x : V => q (‖x‖ ^ 2) := .intro (isCompact_closedBall 0 2) fun x h => (z (.inr (by simp at h; nlinarith))).self_of_nhds
  let E := F - s.toSchwartzMap (smooth.comp (contDiff_norm_sq ℝ))
  have one : HasDerivAt q (-β / 4) 1 := by
    refine (((b.comp_of_eq 1 ((hasDerivAt_log one_ne_zero).const_mul (-(d / 2 : ℝ))) (by simp)).div_const (2 * d)).congr_deriv (by field_simp; ring)).congr_of_eventuallyEq ?_
    filter_upwards [c.eventuallyEq_one] with r h using by simp [q, h]
  have germ (v w) : Germ (ι v) w E 0 0 := by
    have r := Germ.of_fderiv (w := w) (hasStrictFDerivAt_norm_sq (ι v)).hasFDerivAt
    obtain ⟨a, u⟩ | ⟨u, a⟩ := unit_cases v
    · rw [a, one_pow] at r
      exact ((j v w).sub (r.comp one)).congr (by simp [u, q, c.eventuallyEq_one.self_of_nhds]) (by simp [u]; ring)
    · have z := z (r := ‖ι v‖ ^ 2) (by simpa)
      exact ((j v w).sub (r.comp ((hasDerivAt_const ..).congr_of_eventuallyEq z))).congr (by simp [u, z.self_of_nhds]) (by simp [u])
  refine ⟨by simpa [unit, delta] using (j 0 0).eq, E, small_of_double E (fun v => (germ v 0).eq) fun v => ContinuousLinearMap.ext fun w =>
    (Germ.of_fderiv E.differentiableAt.hasFDerivAt).deriv.unique (germ v w).deriv, fun v => (germ v 0).eq, fun x l => congrArg (F x - ·) ?_⟩
  change c _ * radial κ x = _
  obtain h | h := le_total (3 / 2) (‖x‖ ^ 2)
  · rw [radial, k.far h]; simp
  · rw [c.one_of_mem_closedBall (show |‖x‖ ^ 2 - 1| ≤ 1 / 2 from abs_le.2 ⟨by nlinarith, by linarith⟩), one_mul]

theorem Narrow.theta_le (k : Narrow κ) (p : IsPair f g) (z : f 0 = 0) (le : ∀ x, 1 ≤ ‖x‖ → f x ≤ radial κ x ∧ (x ∈ grid d → f x = radial κ x)) (l : σ ≤ 0) :
    theta f σ O ≤ κ σ ∧ ((∀ v, node σ O v ∈ grid d) → theta f σ O = κ σ) := by
  have n : (d : ℝ) ≠ 0 := NeZero.ne _
  have s := (hasSum_unit (d := d)).mul_right (κ σ / (2 * d))
  rw [mul_div_cancel₀ _ (by simpa using n)] at s
  have e (v) (z : v ≠ 0) : radial κ (node σ O v) = unit v * (κ σ / (2 * d)) := by
    obtain ⟨a, u⟩ | ⟨u, a⟩ := unit_cases v
    · rw [radial, norm_node, a, u, one_mul]; congr 2; simp; field_simp
    · rw [radial, k.far (by grw [← le_norm_node l, ← a.resolve_left z]; norm_num), u]; simp
  have t (v) : f (node σ O v) ≤ unit v * (κ σ / (2 * d)) ∧ (node σ O v ∈ grid d → f (node σ O v) = unit v * (κ σ / (2 * d))) :=
    if h : v = 0 then by simp [h, z, unit, delta] else e v h ▸ le _ ((one_le_norm h).trans (le_norm_node l O v))
  exact ⟨hasSum_le (fun v => (t v).1) (p.hasSum σ O) s, fun m => (tsum_congr fun v => (t v).2 (m v)).trans s.tsum_eq⟩

def Nested (σ : ℝ) (O : V ≃ₗᵢ[ℝ] V) : Prop := (∀ v, node σ O v ∈ grid d) ∨ ∀ v, node (-σ) O v ∈ grid d

theorem nonpos_of_nested (h : ∀ v, node σ O v ∈ grid d) : σ ≤ 0 := by
  obtain ⟨v, e⟩ := h (Pi.single 0 1)
  have n : ‖ι v‖ = exp (-σ / d) := by rw [e, norm_node, ← axis]; simp
  have := one_le_norm (v := v) fun z => (exp_pos (-σ / d)).ne (by simpa [z] using n)
  rwa [n, one_le_exp_iff, le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos d)), zero_mul, neg_nonneg] at this

theorem Narrow.exists_minorant (two : d ≤ 2) (k : Narrow κ) :
    ∃ f g : V → ℝ, IsPair f g ∧ f 0 = 0 ∧ g 0 = 0 ∧ ∀ σ O, theta f σ O ≤ κ σ ∧ (Nested σ O → theta f σ O = κ σ) := by
  obtain ⟨f, g, p, a, b⟩ := exists_jets d
  obtain ⟨β, h⟩ : ∃ β, HasDerivAt κ β 0 := ⟨_, (k.smooth.differentiable (by simp) 0).hasDerivAt⟩
  have k' : Narrow fun σ => exp σ * κ (-σ) := ⟨by have := k.smooth; fun_prop, fun h => by rw [k.zero (by rwa [abs_neg]), mul_zero]⟩
  have h' := (hasDerivAt_exp 0).fun_mul (h.comp_of_eq 0 (hasDerivAt_neg 0) (by simp))
  have P := (p.mul β).add (p.symm.mul (κ 0 - β))
  obtain ⟨F, e⟩ := P.schwartz
  obtain ⟨G, e'⟩ := P.symm.schwartz
  rw [← e, ← e'] at P
  obtain ⟨z, r, s, v, l⟩ := k.exists_error h F fun v w => e ▸ (((a v w).smul _).add ((b v w).smul _)).congr (by ring) (by ring)
  obtain ⟨z', r', s', v', l'⟩ := k'.exists_error h' G fun v w => e' ▸ (((b v w).smul _).add ((a v w).smul _)).congr (by simp; ring) (by simp; ring)
  obtain ⟨A, B, Q, zero, le⟩ : Covered r r' := (s.covered two).add (s'.covered two).symm (by simp)
  have Z := zero 0
  rw [map_zero] at Z
  have one {σ O} := k.theta_le (σ := σ) (O := O) (P.sub Q) (by simp [z, Z]) fun x n =>
    ⟨by linarith [l x n, le x n], by rintro ⟨w, rfl⟩; linarith [l _ n, v w, zero w]⟩
  have two {σ O} := k'.theta_le (σ := -σ) (O := O) (P.sub Q).symm (by simp [z', Z]) fun x n =>
    ⟨by linarith [l' x n, le x n], by rintro ⟨w, rfl⟩; linarith [l' _ n, v' w, zero w]⟩
  refine ⟨_, _, P.sub Q, by simp [z, Z], by simp [z', Z], fun σ O => ⟨(le_total σ 0).elim (fun l => (one l).1) fun l => ?_,
    fun n => n.elim (fun n => (one (nonpos_of_nested n)).2 n) fun n => ?_⟩⟩
  · grw [(P.sub Q).theta_eq, (two (neg_nonpos.2 l)).1]; simp [exp_neg]
  · rw [(P.sub Q).theta_eq, (two (nonpos_of_nested n)).2 n]; simp [exp_neg]

end
end FormsAsCovers.Graph.GraphBandOrders
