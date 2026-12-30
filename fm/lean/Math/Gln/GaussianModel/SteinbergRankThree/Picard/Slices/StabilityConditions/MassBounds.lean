import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Angles
open Filter Real Set Triangles MeasureTheory Topology

theorem induction_up {p : ℝ → Prop} (b : ∀ᶠ t in atBot, p t) (s : ∀ t, p t → p (t + π)) (t : ℝ) : p t := by
  obtain ⟨a, b⟩ := eventually_atBot.1 b
  obtain ⟨n, l⟩ := Archimedean.arch (t - a) pi_pos
  induction n generalizing t with
  | zero => exact b t (by simpa using l)
  | succ n ih => simpa using s _ (ih (t - π) (by linarith [succ_nsmul π n]))

theorem induction_down {p : ℝ → Prop} (b : ∀ᶠ t in atTop, p t) (s : ∀ t, p (t + π) → p t) (t : ℝ) : p t := by
  simpa using induction_up (p := fun t => p (-t)) (tendsto_neg_atBot_atTop.eventually b) (fun t q => s _ (by simpa using q)) (-t)

variable {C : Type*} [Triangles C] (σ : Angles C) (θ : ℝ) (E : C)

section
variable {θ} {η t : ℝ}

theorem sin_nonneg_of_acute (m : η ∈ Icc 0 (π / 2)) : 0 ≤ sin η := sin_nonneg_of_nonneg_of_le_pi m.1 (by linarith [m.2, pi_pos])

theorem h_le_sub (m : η ∈ Icc 0 (π / 2)) (t : ℝ) : 2 * sin η * σ.h t E ≤ σ.above (t - η) E - σ.above (t + η) E := by
  have c := σ.continuous_h E
  have l : IntervalIntegrable (fun x => σ.h (t - x) E) volume 0 η := (c.comp (continuous_sub_left t)).intervalIntegrable _ _
  have r : IntervalIntegrable (fun x => σ.h (t + x) E) volume 0 η := (c.comp (continuous_const_add t)).intervalIntegrable _ _
  have := intervalIntegral.integral_mono_on_of_le_Ioo (f := fun x => 2 * σ.h t E * cos x) m.1
    (Continuous.intervalIntegrable (by fun_prop) _ _) (l.add r) fun x ⟨p, q⟩ => by
      have := σ.convex_h E (a := t - x) (b := t) (c := t + x) (by linarith) (by linarith) (by linarith [m.2])
      rw [add_sub_sub_cancel, add_sub_cancel_left, sub_sub_cancel, sin_add] at this
      exact le_of_mul_le_mul_left (by linarith) (sin_pos_of_pos_of_lt_pi p (by linarith [m.2, pi_pos]))
  rw [intervalIntegral.integral_add l r, intervalIntegral.integral_comp_sub_left (σ.h · E), intervalIntegral.integral_comp_add_left (σ.h · E),
    ← above_sub_above, ← above_sub_above, intervalIntegral.integral_const_mul, integral_cos, sin_zero, sub_zero, sub_zero, add_zero] at this
  linarith

theorem h_le_above (m : η ∈ Icc 0 (π / 2)) (l : θ + η ≤ t) : 2 * sin η * σ.h t E ≤ σ.above θ E := by
  linarith [σ.h_le_sub E m t, σ.above_nonneg (t + η) E, σ.above_anti E (le_sub_iff_add_le.2 l)]

theorem h_le_below (m : η ∈ Icc 0 (π / 2)) (l : t + π + η ≤ θ) : 2 * sin η * σ.h t E ≤ σ.below θ E := by
  linarith [σ.h_le_sub E m t, σ.above_le_mass (t - η) E, σ.above_add_below (t + η) E, σ.below_mono E (show t + η + π ≤ θ by linarith)]

theorem abs_χ_sub_le_above (m : η ∈ Icc 0 (π / 2)) (l : θ + η ≤ t) : 2 * sin η * |σ.χ t E - σ.lin t E| ≤ σ.above θ E := by
  refine le_trans ?_ (σ.above_anti E (le_sub_iff_add_le.2 l))
  refine induction_down (p := fun t => 2 * sin η * |σ.χ t E - σ.lin t E| ≤ σ.above (t - η) E)
    ((σ.χ_atTop E).mono fun t e => by simp [e, lin, above_nonneg]) (fun t ih => ?_) t
  have : |σ.χ t E - σ.lin t E| ≤ σ.h t E + |σ.χ (t + π) E - σ.lin (t + π) E| := by
    have := σ.h_nonneg t E
    rw [lin_add_pi]; grind [h]
  linarith [mul_le_mul_of_nonneg_left this (sin_nonneg_of_acute m), σ.h_le_sub E m t, σ.above_anti E (show t + η ≤ t + π - η by linarith [m.2])]

theorem abs_χ_le_below (m : η ∈ Icc 0 (π / 2)) (l : t + η ≤ θ) : 2 * sin η * |σ.χ t E| ≤ σ.below θ E := by
  refine le_trans ?_ (σ.below_mono E l)
  refine induction_up (p := fun t => 2 * sin η * |σ.χ t E| ≤ σ.below (t + η) E)
    ((σ.χ_atBot E).mono fun t e => by simp [e, below_nonneg]) (fun t ih => ?_) t
  have : |σ.χ (t + π) E| ≤ σ.h t E + |σ.χ t E| := by
    have := σ.h_nonneg t E
    grind [h]
  rw [add_right_comm]
  linarith [mul_le_mul_of_nonneg_left this (sin_nonneg_of_acute m), σ.h_le_sub E m t, σ.above_add_below (t + η) E, σ.above_add_below (t - η) E,
    σ.below_mono E (show t + η ≤ t - η + π by linarith [m.2])]

end

theorem h_le_mass : σ.h θ E ≤ σ.mass E := by
  simpa using (σ.h_le_above E ⟨pi_div_two_pos.le, le_rfl⟩ (sub_add_cancel θ _).le).trans (σ.above_le_mass _ E)

theorem abs_χ_le_mass : |σ.χ θ E| ≤ σ.mass E := by
  simpa using (σ.abs_χ_le_below E (t := θ) ⟨pi_div_two_pos.le, le_rfl⟩ le_rfl).trans (σ.below_le_mass _ E)

theorem norm_Z_le_mass : ‖σ.Z E‖ ≤ σ.mass E := by
  simpa [lin_eq] using induction_down (p := fun t => |σ.lin t E| ≤ σ.mass E)
    ((σ.χ_atTop E).mono fun t e => by rw [lin, ← e]; exact σ.abs_χ_le_mass t E) (by simp [lin_add_pi]) ((σ.Z E).arg + π / 2)

variable {θ} {η t : ℝ}

theorem above_le_add (l : θ ≤ t) : σ.above θ E ≤ σ.above t E + (t - θ) * σ.mass E := by
  rw [← sub_le_iff_le_add', above_sub_above]
  simpa using intervalIntegral.integral_mono l (σ.integrable_h E).intervalIntegrable intervalIntegrable_const (σ.h_le_mass · E)

theorem below_le_add (l : θ ≤ t) : σ.below t E ≤ σ.below θ E + (t - θ) * σ.mass E := by
  have p := σ.above_add_below (θ - π) E
  have q := σ.above_add_below (t - π) E
  rw [sub_add_cancel] at p q
  linarith [σ.above_le_add E (sub_le_sub_right l π)]

theorem χ_lipschitz : |σ.χ t E - σ.χ θ E| ≤ 2 * σ.mass E * |t - θ| := by
  obtain l | l := le_total |t - θ| (π / 2)
  · exact σ.abs_χ_sub_le_of θ E (σ.abs_χ_le_mass _ E) (σ.abs_χ_le_mass _ E) (σ.abs_χ_le_mass _ E) l
  · nlinarith [abs_sub (σ.χ t E) (σ.χ θ E), σ.abs_χ_le_mass t E, σ.abs_χ_le_mass θ E, one_le_pi_div_two, σ.mass_nonneg E]

theorem lin_lipschitz : |σ.lin t E - σ.lin θ E| ≤ σ.mass E * |t - θ| := by
  grw [lin_eq, lin_eq, ← mul_sub, abs_mul, abs_sin_sub_sin_le, abs_norm, norm_Z_le_mass, sub_sub_sub_cancel_right]

theorem le_two_mul_sin (m : η ∈ Ioc 0 1) : η ≤ 2 * sin η := by
  have := mul_le_sin m.1.le (m.2.trans one_le_pi_div_two)
  have p := m.1
  grw [pi_le_four] at this
  linarith

theorem abs_χ_le_add (m : η ∈ Ioc 0 1) (l : t ≤ θ + η) : |σ.χ t E| ≤ 4 * η * σ.mass E + σ.below θ E / η := by
  have p := σ.abs_χ_le_below E (θ := θ) (t := t - 2 * η) ⟨m.1.le, m.2.trans one_le_pi_div_two⟩ (by linarith)
  grw [← le_two_mul_sin m, ← le_div_iff₀' m.1] at p
  have q := (abs_sub_abs_le_abs_sub _ _).trans (σ.χ_lipschitz E (θ := t - 2 * η) (t := t))
  rw [sub_sub_cancel, abs_of_pos (mul_pos two_pos m.1)] at q
  linarith

theorem abs_χ_sub_le_add (m : η ∈ Ioc 0 1) (l : θ ≤ t + η) : |σ.χ t E - σ.lin t E| ≤ 8 * η * σ.mass E + σ.above θ E / η := by
  have p := σ.abs_χ_sub_le_above E (θ := θ) (t := t + 2 * η) ⟨m.1.le, m.2.trans one_le_pi_div_two⟩ (by linarith)
  grw [← le_two_mul_sin m, ← le_div_iff₀' m.1] at p
  have q := σ.χ_lipschitz E (θ := t) (t := t + 2 * η)
  have r := σ.lin_lipschitz E (θ := t) (t := t + 2 * η)
  rw [add_sub_cancel_left, abs_of_pos (mul_pos two_pos m.1)] at q r
  rw [abs_le] at p q r ⊢
  constructor <;> linarith [p.1, p.2, q.1, q.2, r.1, r.2, mul_nonneg m.1.le (σ.mass_nonneg E)]

theorem above_le_tan (l : θ ≤ t) (u : t < θ + π) : σ.above θ E ≤ σ.above t E + tan ((t - θ) / 2) * (σ.h θ E + σ.h t E) := by
  obtain rfl | l := l.eq_or_lt
  · simp
  have := intervalIntegral.integral_mono_on l.le ((σ.integrable_h E).intervalIntegrable.const_mul _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x m => σ.convex_h E m.1 m.2 u.le
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)] at this
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_sub_right, integral_sin, sub_self, cos_zero, ← above_sub_above] at this
  have c := cos_pos_of_mem_Ioo (x := (t - θ) / 2) ⟨by linarith, by linarith⟩
  have e : 1 - cos (2 * ((t - θ) / 2)) = sin (2 * ((t - θ) / 2)) * tan ((t - θ) / 2) := by
    rw [cos_two_mul, sin_two_mul, tan_eq_sin_div_cos, cos_sq']; field
  rw [mul_div_cancel₀ _ two_ne_zero] at e
  rw [e] at this
  exact le_of_mul_le_mul_left (by linarith) (sin_pos_of_pos_of_lt_pi (sub_pos.2 l) (by linarith))

theorem exists_tail_bound {w x : ℝ} (l : w < x) : ∃ k > 0, ∀ {C : Type*} [Triangles C] (σ : Angles C) (θ t E),
    (θ + x ≤ t → σ.χ t E ≤ σ.lin t E + k * σ.above (θ + w) E ∧ σ.h t E ≤ k * σ.above (θ + w) E) ∧
      (t ≤ θ - x → σ.χ t E ≤ k * σ.below (θ - w) E ∧ σ.h (t - π) E ≤ k * σ.below (θ - w) E) := by
  obtain ⟨η, p, q⟩ := exists_between (lt_min pi_div_two_pos (sub_pos.2 l))
  obtain ⟨q, r⟩ := lt_min_iff.1 q
  have m : η ∈ Icc 0 (π / 2) := ⟨p.le, q.le⟩
  have s := mul_pos two_pos (sin_pos_of_pos_of_lt_pi p (by linarith))
  refine ⟨_, inv_pos.2 s, fun σ θ t E => ?_⟩
  simp only [← sub_le_iff_le_add', le_inv_mul_iff₀ s]
  refine ⟨fun _ => ⟨?_, σ.h_le_above E m (by linarith)⟩, fun _ => ⟨?_, σ.h_le_below E m (by linarith)⟩⟩
  · grw [← σ.abs_χ_sub_le_above E (t := t) m (by linarith), ← le_abs_self]
  · grw [← σ.abs_χ_le_below E (t := t) m (by linarith), ← le_abs_self]

theorem exists_mass_add_le.{u} {w : ℝ} (l : w < π / 2) : ∃ M > 0, ∀ {C : Type u} [Triangles C] (σ : Angles C) (θ) {A E Q : C}, Tri A E Q →
    σ.mass A + σ.mass Q ≤ M * (σ.mass E + σ.above (θ + w) A + σ.below (θ - w) Q) := by
  obtain ⟨x, p, u⟩ := exists_between (max_lt pi_div_two_pos l)
  obtain ⟨p, l⟩ := max_lt_iff.1 p
  obtain ⟨k, kp, K⟩ := exists_tail_bound.{u} l
  have tp := tan_pos_of_pos_of_lt_pi_div_two p u
  refine ⟨3 + tan x * (1 + k), by positivity, fun σ θ A E Q T => ?_⟩
  have a := σ.above_nonneg (θ + w) A
  have b := σ.below_nonneg (θ - w) Q
  have q := σ.above_le_tan A (θ := θ - x) (t := θ + x) (by linarith) (by linarith)
  have r : σ.h (θ - x) A + σ.h (θ + x) A ≤ (1 + k) * (σ.mass E + σ.above (θ + w) A + σ.below (θ - w) Q) := by
    linarith [σ.h_le T.prev (θ - x), σ.h_unshift (θ - x) Q, σ.h_le_mass (θ - x) E, ((K σ θ _ A).1 le_rfl).2, ((K σ θ _ Q).2 le_rfl).2,
      mul_nonneg kp.le (σ.mass_nonneg E)]
  grw [show (θ + x - (θ - x)) / 2 = x by ring, r] at q
  have s := σ.below_le T.prev (θ - x + π)
  rw [below_unshift, add_sub_cancel_right] at s
  linarith [σ.above_add_below (θ - x) A, σ.below_le_mass (θ - x + π) E, σ.mass_le T.next, σ.mass_shift A,
    σ.above_anti A (show θ + w ≤ θ + x by linarith), σ.below_mono Q (sub_le_sub_left l.le θ)]

theorem exists_mul_mass_le.{u} {w c : ℝ} (m : w ∈ Ico 0 (π / 2)) (l : c < cos w) : ∃ M > 0, ∀ {C : Type u} [Triangles C] (σ : Angles C) (θ E),
    c * σ.mass E ≤ σ.lin (θ + π / 2) E + M * (σ.above (θ + w) E + σ.below (θ - w) E) := by
  obtain ⟨x, l, u, lc⟩ := ((eventually_lt_nhds m.2).and ((continuous_cos.tendsto w).eventually_const_lt l)).exists_gt
  have p := m.1.trans_lt l
  obtain ⟨k, kp, K⟩ := exists_tail_bound.{u} l
  have sp := sin_pos_of_pos_of_lt_pi p (by linarith)
  have cp := cos_pos_of_mem_Ioo ⟨by linarith, u⟩
  have tp := tan_pos_of_pos_of_lt_pi_div_two p u
  refine ⟨cos x / 2 * (1 + k * tan x + 2 * k * (tan x + (tan x)⁻¹)), by positivity, fun σ θ E => ?_⟩
  have q₁ := σ.above_le_tan E (θ := θ - x - π) (t := θ + x - π) (by linarith) (by linarith)
  have q₂ := σ.above_le_tan E (θ := θ + x - π) (t := θ - x) (by linarith) (by linarith)
  have q₃ := σ.above_le_tan E (θ := θ - x) (t := θ + x) (by linarith) (by linarith)
  rw [show (θ + x - π - (θ - x - π)) / 2 = x by ring] at q₁
  rw [show (θ - x - (θ + x - π)) / 2 = π / 2 - x by ring, tan_pi_div_two_sub] at q₂
  rw [show (θ + x - (θ - x)) / 2 = x by ring] at q₃
  have s := σ.above_add_below (θ - x - π) E
  rw [sub_add_cancel] at s
  have r : σ.h (θ + x - π) E + σ.h (θ - x) E ≤ 2 * sin x * σ.lin (θ + π / 2) E + 2 * k * (σ.above (θ + w) E + σ.below (θ - w) E) := by
    have : σ.lin (θ + x) E + σ.lin (θ - x + π) E = 2 * sin x * σ.lin (θ + π / 2) E := by
      simp [lin, sin_add, cos_add, sin_sub, cos_sub]; ring
    rw [h, h, sub_add_cancel]
    linarith [((K σ θ _ E).1 le_rfl).1, ((K σ θ _ E).2 le_rfl).1, ((K σ θ (θ - x + π) E).1 (by linarith)).1,
      ((K σ θ (θ + x - π) E).2 (by linarith)).1]
  have e : cos x * sin x * (tan x + (tan x)⁻¹) = 1 := by rw [tan_eq_sin_div_cos, ← sin_sq_add_cos_sq x]; field
  have a : σ.above (θ + x) E ≤ σ.above (θ + w) E := σ.above_anti E (by linarith)
  have b : σ.below (θ - x) E ≤ σ.below (θ - w) E := σ.below_mono E (by linarith)
  have n := σ.mass_nonneg E
  linear_combination σ.mass E * lc.le + σ.lin (θ + π / 2) E * e + cos x / 2 *
    (q₁ + q₂ + q₃ - s + a + b + tan x * (((K σ θ _ E).1 le_rfl).2 + ((K σ θ _ E).2 le_rfl).2) + (tan x + (tan x)⁻¹) * r)

theorem exists_mass_le_lin.{u} {w : ℝ} (l : w < π / 2) : ∃ c > 0, ∃ M > 0, ∀ {C : Type u} [Triangles C] (σ : Angles C) (θ E),
    c * σ.mass E ≤ σ.lin (θ + π / 2) E + M * (σ.above (θ + w) E + σ.below (θ - w) E) := by
  obtain ⟨x, p, u⟩ := exists_between (max_lt pi_div_two_pos l)
  obtain ⟨p, l⟩ := max_lt_iff.1 p
  have c := cos_pos_of_mem_Ioo ⟨by linarith, u⟩
  obtain ⟨M, m, H⟩ := exists_mul_mass_le.{u} ⟨p.le, u⟩ (half_lt_self c)
  refine ⟨_, half_pos c, M, m, fun σ θ E => (H σ θ E).trans ?_⟩
  gcongr
  exacts [σ.above_anti E (by linarith), σ.below_mono E (by linarith)]

end SteinbergRankThree.Picard.Slices.Angles
