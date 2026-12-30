import Gln.GaussianModel.SteinbergForms.Descent.Angles.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.ComplexMean

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Triangles Filter Topology Real Set MeasureTheory

universe u
variable {C : Type*} [Triangles C] {σ ρ ρ' : Angles C} {a b η δ : ℝ}

section
variable (z : ℂ) (σ : Angles C) (θ : ℝ) (E : C) {β : Type*} (t : Finset β) (f : β → Angles C)

@[simp] theorem rot_h : (rot z σ).h θ E = exp z.re * σ.h (θ - z.im) E := by simp [h, mul_add, add_sub_right_comm]

@[simp] theorem rot_mass : (rot z σ).mass E = exp z.re * σ.mass E := by
  simp only [mass, rot_h, integral_const_mul, integral_sub_right_eq_self (σ.h · E), mul_div_assoc]

@[simp] theorem rot_above : (rot z σ).above θ E = exp z.re * σ.above (θ - z.im) E := by
  simp only [above, rot_h, integral_const_mul]
  rw [← (measurePreserving_sub_right volume z.im).setIntegral_preimage_emb (measurableEmbedding_subRight _) (σ.h · E)]
  simp

@[simp] theorem rot_below : (rot z σ).below θ E = exp z.re * σ.below (θ - z.im) E := by
  simp only [Angles.below, rot_h, integral_const_mul]
  rw [← (measurePreserving_sub_right volume z.im).setIntegral_preimage_emb (measurableEmbedding_subRight _) (σ.h · E)]
  simp [sub_right_comm θ z.im]

@[simp] theorem sum_Z : (∑ b ∈ t, f b).Z E = ∑ b ∈ t, (f b).Z E := map_sum (AddMonoidHom.mk' (fun σ : Angles C => σ.Z E) (by simp)) f t
@[simp] theorem sum_χ : (∑ b ∈ t, f b).χ θ E = ∑ b ∈ t, (f b).χ θ E := map_sum (AddMonoidHom.mk' (fun σ : Angles C => σ.χ θ E) (by simp)) f t
@[simp] theorem sum_h : (∑ b ∈ t, f b).h θ E = ∑ b ∈ t, (f b).h θ E := map_sum (AddMonoidHom.mk' (fun σ : Angles C => σ.h θ E) (by simp)) f t
@[simp] theorem sum_mass : (∑ b ∈ t, f b).mass E = ∑ b ∈ t, (f b).mass E := map_sum (AddMonoidHom.mk' (fun σ : Angles C => σ.mass E) (by simp)) f t

@[simp] theorem sum_above : (∑ b ∈ t, f b).above θ E = ∑ b ∈ t, (f b).above θ E :=
  map_sum (AddMonoidHom.mk' (fun σ : Angles C => σ.above θ E) (by simp)) f t

@[simp] theorem sum_below : (∑ b ∈ t, f b).below θ E = ∑ b ∈ t, (f b).below θ E :=
  map_sum (AddMonoidHom.mk' (fun σ : Angles C => σ.below θ E) (by simp)) f t

@[simp] theorem rot_zero : rot 0 σ = σ := angles_ext (by simp) (by simp)

theorem rot_rot (y : ℂ) : rot z (rot y σ) = rot (z + y) σ := angles_ext (by simp [Complex.exp_add, mul_assoc]) (by simp [exp_add, mul_assoc, sub_sub])

theorem rot_sum : rot z (∑ b ∈ t, f b) = ∑ b ∈ t, rot z (f b) := angles_ext (by simp [Finset.mul_sum]) (by simp [Finset.mul_sum])

theorem moves_rot : Moves σ (rot z σ) z.im z.im := .of_bound (exp_pos z.re) (by simp) (by simp)

theorem rot_moves : Moves (rot z σ) σ (-z.im) (-z.im) := by simpa [rot_rot] using moves_rot (-z) (rot z σ)

end

scoped instance instIsOrderedAddMonoidAngles : IsOrderedAddMonoid (Angles C) where
  add_le_add_left _ _ l _ := ⟨by simp [l.1], by simp [l.2]⟩

theorem rot_mono (l : σ ≤ ρ) (z) : rot z σ ≤ rot z ρ := ⟨by simp [l.1], fun _ _ => mul_le_mul_of_nonneg_left (l.2 ..) (exp_pos _).le⟩

theorem mass_mono (l : σ ≤ ρ) (E) : σ.mass E ≤ ρ.mass E := by
  linarith [σ.above_add_below 0 E, ρ.above_add_below 0 E, above_le_above l 0 E, below_le_below l (0 + π) E]

theorem moves_rot_rot (m : Moves σ ρ a b) (z y : ℂ) : Moves (rot z σ) (rot y ρ) (a + (y.im - z.im)) (b + (y.im - z.im)) :=
  (((rot_moves z σ).trans m).trans (moves_rot y ρ)).mono

theorem cuts_rot (H : σ.HasCuts) (z) : (rot z σ).HasCuts := fun E θ ε p => by
  obtain ⟨A, Q, c⟩ := H.exists_isCut E (θ - z.im) (div_pos p (exp_pos z.re))
  refine ⟨A, Q, c.tri, ?_⟩
  simp only [rot_above, rot_below, ← le_div_iff₀' (exp_pos _)]
  exact ⟨(σ.above_anti A (by linarith)).trans c.above_le, (σ.below_mono Q (by linarith)).trans c.below_le⟩

theorem le_of_small {x y : ℝ} (K : ℝ) {r : ℝ} (p : 0 < r) (h : ∀ ε, 0 < ε → ε < r → x ≤ y + K * ε) : x ≤ y :=
  ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (f := fun ε => y + K * ε) (by fun_prop) 0 y (by simp)).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsGT p) fun ε m => h ε m.1 m.2)

def seen (θ : ℝ) : ℂ := ⟨cos θ, -sin θ⟩

@[simp] theorem norm_seen (θ) : ‖seen θ‖ = 1 := by simp [seen, Complex.norm_def, ← sq]

theorem lin_eq_re (σ : Angles C) (θ E) : σ.lin (θ + π / 2) E = (seen θ * σ.Z E).re := by simp [lin, seen, sin_add, cos_add]

def dev (σ : Angles C) (θ : ℝ) (E : C) : ℝ := σ.above θ E + σ.below θ E

theorem deviation_nonneg₃ (σ : Angles C) (θ E) : 0 ≤ dev σ θ E := add_nonneg (σ.above_nonneg ..) (σ.below_nonneg ..)

theorem integral_lin (σ : Angles C) (E) : ∫ x in a..b, σ.lin x E = σ.lin (a + π / 2) E - σ.lin (b + π / 2) E := by
  unfold lin
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [sin_add, cos_add]; ring

theorem mass_eq_integral (σ : Angles C) (E) : ∀ᶠ a in atBot, ∀ᶠ b in atTop, σ.mass E = (∫ x in a..b, σ.χ x E) + σ.lin (b + π / 2) E := by
  filter_upwards [σ.below_atBot E, eventually_forall_le_atBot.2 (σ.χ_atBot E)] with a p q
  filter_upwards [σ.above_atTop E, eventually_forall_ge_atTop.2 (σ.χ_atTop E)] with b r s
  have i (a b) : IntervalIntegrable (σ.χ · E) volume a b := (σ.continuous_χ E).intervalIntegrable a b
  have add (a b c) := intervalIntegral.integral_add_adjacent_intervals (i a b) (i b c)
  have l : ∫ x in a - π..a, σ.χ x E = ∫ _ in a - π..a, 0 := intervalIntegral.integral_congr fun x m => q x (by simpa [pi_pos.le] using m.2)
  have u : ∫ x in b..b + π, σ.χ x E = ∫ x in b..b + π, σ.lin x E := intervalIntegral.integral_congr fun x m => s x (by simpa [pi_pos.le] using m.1)
  rw [intervalIntegral.integral_zero] at l
  rw [integral_lin, add_right_comm, lin_add_pi] at u
  have v := σ.above_sub_above (a - π) E b
  unfold h at v
  rw [intervalIntegral.integral_add (i ..) (by simpa using (i a (b + π)).comp_add_right π), intervalIntegral.integral_comp_add_right (σ.χ · E)] at v
  have w := σ.above_add_below (a - π) E
  rw [sub_add_cancel] at v w
  linarith [add (a - π) a b, add a b (b + π)]

variable {φ : C → ℝ}

theorem le_mass_add (H : σ.HasCuts) (m : Moves σ ρ (-b) b) (l : b < π) (sub : ∀ {A E Q}, Tri A E Q → φ E ≤ φ A + φ Q) {s M : ℝ} (ps : 0 ≤ s) (pM : 0 ≤ M)
    (loc : ∀ θ E, φ E ≤ ρ.lin (θ + π / 2) E + s * σ.mass E + M * dev σ θ E) (E) : φ E ≤ ρ.mass E + s * σ.mass E := by
  obtain ⟨r, pr, rfl⟩ : ∃ r > 0, b = π - 3 * r := ⟨(π - b) / 3, by linarith, by ring⟩
  obtain ⟨N, pN, hN⟩ := m r pr
  obtain ⟨k, pk, hk⟩ := exists_tail_bound pr
  refine le_of_small (M * σ.mass E) pr fun d pd ld => ?_
  have i (E a b) : IntervalIntegrable (ρ.χ · E) volume a b := (ρ.continuous_χ E).intervalIntegrable a b
  have key (a : ℝ) (n : ℕ) (E) : φ E ≤ (∫ x in a..a + n * d, ρ.χ x E) + ρ.lin (a + n * d + π / 2) E + (s + M * d) * σ.mass E +
      M * (σ.above (a + n * d) E + σ.below a E) := by
    induction n generalizing E with
    | zero => have := loc a E; simp [dev] at this ⊢; linarith [mul_nonneg (mul_nonneg pM pd.le) (σ.mass_nonneg E)]
    | succ n ih =>
      rw [show a + (n + 1 : ℕ) * d = a + n * d + d by push_cast; ring]
      have lt : a ≤ a + n * d := le_add_of_nonneg_right (by positivity)
      generalize a + n * d = t at *
      refine le_of_small ((t - a + 2 * d) * (k * N) + (s + M * d) + 4 * M) one_pos fun ε pε _ => ?_
      obtain ⟨A, Q, c⟩ := H.exists_isCut E t pε
      have lo (x) (_ : x ≤ t + d) : ρ.χ x A ≤ ρ.χ x E + k * (N * ε) := by
        have := ((hk ρ (t - π + 2 * r) (x - π) Q).2 (by linarith)).1
        grw [(hN t _ Q).1 (by linarith), c.below_le] at this
        linarith [ρ.χ_le c.tri.prev x, ρ.χ_unshift x Q]
      have hi (x) (_ : t ≤ x) : ρ.lin x A ≤ ρ.χ x A + k * (N * ε) := by
        have := ((hk ρ (t + π - r) (x + π) A).1 (by linarith)).1
        grw [(hN t _ A).2 (by linarith), c.above_le, lin_add_pi] at this
        linarith [ρ.h_nonneg x A, h.eq_1 ρ x A]
      have x := intervalIntegral.integral_mono_on lt (i A ..) ((i E ..).add intervalIntegrable_const) fun x m => lo x (by linarith [m.2])
      have y := intervalIntegral.integral_mono_on (f := (ρ.lin · A)) (le_add_of_nonneg_right (a := t) pd.le)
        (Continuous.intervalIntegrable (by unfold lin; fun_prop) _ _) ((i E ..).add (intervalIntegrable_const (c := 2 * (k * (N * ε)))))
        fun x m => by linarith [lo x m.2, hi x m.1]
      rw [intervalIntegral.integral_add (i ..) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at x y
      rw [integral_lin] at y
      have z := loc (t + d) Q
      rw [dev] at z
      linear_combination sub c.tri + ih A + x + y + z + intervalIntegral.integral_add_adjacent_intervals (i E a t) (i E t (t + d)) -
        ρ.lin_add c.tri (t + d + π / 2) + (s + M * d) * c.mass_add + M * (c.above_le + c.below_le + c.below_add a + c.above_add (t + d) +
          σ.below_nonneg a Q + σ.above_nonneg (t + d) A + σ.below_le_add Q (le_add_of_nonneg_right (a := t) pd.le))
  obtain ⟨a, p, q⟩ := ((σ.below_atBot E).and (mass_eq_integral ρ E)).exists
  obtain ⟨n, q, e⟩ := ((tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.atTop_mul_const pd)).eventually ((σ.above_atTop E).and q)).exists
  grw [key a n E, p, q]; linarith

theorem exists_narrow (m : Moves σ ρ (-η) η) (i : η ∈ Ico 0 (π / 2)) {c : ℝ} (l : c < cos η) :
    ∀ᶠ M in atTop, ∀ θ E, c * ρ.mass E ≤ (seen θ * ρ.Z E).re + M * dev σ θ E := by
  obtain ⟨x, lt, u, lc⟩ := ((eventually_lt_nhds i.2).and ((continuous_cos.tendsto η).eventually_const_lt l)).exists_gt
  obtain ⟨k, _, hk⟩ := exists_mul_mass_le ⟨i.1.trans lt.le, u⟩ lc
  obtain ⟨N, _, hN⟩ := m _ (sub_pos.2 lt)
  filter_upwards [eventually_ge_atTop (k * N)] with M l θ E
  have := deviation_nonneg₃ σ θ E
  grw [hk ρ θ, (hN θ _ E).1 (by linarith), (hN θ _ E).2 (by linarith), lin_eq_re, ← l, dev]; linarith

theorem exists_norm_sub_le (σ : Angles C) (p : 0 < δ) : ∃ M ≥ 0, ∀ θ E, ‖seen θ * σ.Z E - σ.mass E‖ ≤ δ * σ.mass E + M * dev σ θ E := by
  obtain ⟨M, H, q⟩ := ((exists_narrow (Close.refl σ).1 ⟨le_rfl, pi_div_two_pos⟩ (c := 1 - δ ^ 2 / 2) (by simp; positivity)).and
    (eventually_ge_atTop 0)).exists
  refine ⟨M / δ, by positivity, fun θ E => ?_⟩
  have := deviation_nonneg₃ σ θ E
  have := σ.mass_nonneg E
  have n : ‖seen θ * σ.Z E‖ ^ 2 ≤ σ.mass E ^ 2 := by gcongr; simpa using σ.norm_Z_le_mass E
  have H := H θ E
  generalize seen θ * σ.Z E = z at *
  refine le_of_sq_le_sq ?_ (by positivity)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at n ⊢
  linear_combination n + 2 * σ.mass E * H + sq_nonneg (M / δ * dev σ θ E) - 2 * σ.mass E * dev σ θ E * div_mul_cancel₀ M p.ne'

theorem le_mass (H : σ.HasCuts) (m : Moves σ ρ (-b) b) (l : b < π) (sub : ∀ {A E Q}, Tri A E Q → φ E ≤ φ A + φ Q) {k : ℝ} (p : 0 < k) (M N : ℝ)
    (loc : ∀ θ E, φ E ≤ k * (seen θ * ρ.Z E).re + M * dev σ θ E + N * ‖seen θ * σ.Z E - σ.mass E‖) (E) : φ E ≤ k * ρ.mass E := by
  refine le_of_small (|N| * σ.mass E) one_pos fun s ps _ => ?_
  obtain ⟨L, _, hL⟩ := exists_norm_sub_le σ ps
  have := le_mass_add (φ := (φ · / k)) H m l (fun T => by grw [sub T, add_div]) (s := |N| * s / k) (M := (|M| + |N| * L) / k) (by positivity)
    (by positivity) (fun θ E => by
      have := deviation_nonneg₃ σ θ E
      have x := mul_le_mul_of_nonneg_right (le_abs_self M) this
      have y := mul_le_mul (le_abs_self N) (hL θ E) (norm_nonneg _) (abs_nonneg _)
      grw [loc θ, x, y, lin_eq_re]; exact le_of_eq (by field)) E
  exact ((div_le_iff₀ p).1 this).trans_eq (by field)

theorem mul_mass_le (H : σ.HasCuts) (m : Moves σ ρ (-b) b) (l : b < π) (u : δ ≤ 1) (e : ∀ E, ‖σ.Z E - ρ.Z E‖ ≤ δ * σ.mass E) (E) :
    (1 - δ) * σ.mass E ≤ ρ.mass E := by
  have := sub_nonneg.2 u
  simpa using le_mass (φ := fun E => (1 - δ) * σ.mass E) H m l (fun T => by grw [σ.mass_le T, mul_add]) one_pos 0 1 (fun θ E => by
    have x := (seen θ * (σ.Z E - ρ.Z E)).re_le_norm
    have y := (σ.mass E - seen θ * σ.Z E).re_le_norm
    rw [norm_mul, norm_seen, mul_sub, Complex.sub_re] at x
    rw [norm_sub_rev, Complex.sub_re, Complex.ofReal_re] at y
    linarith [e E]) E

theorem close_of_moves (H : σ.HasCuts) (m : Moves σ ρ (-η) η) (l : η < π / 2) (u : δ < 1) (e : ∀ E, ‖σ.Z E - ρ.Z E‖ ≤ δ * σ.mass E) : Close σ ρ η :=
  ⟨m, (m.symm H (by linarith) fun E => (le_inv_mul_iff₀ (sub_pos.2 u)).2 (mul_mass_le H m (by linarith [pi_pos]) u.le e E)).mono⟩

theorem close_of_charge (H : σ.HasCuts) (K : ρ.HasCuts) (m : Close σ ρ b) (i : η ∈ Ioo 0 (π / 2)) (l : b + η < π) (u : δ < sin η)
    (e : ∀ E, ‖σ.Z E - ρ.Z E‖ ≤ δ * σ.mass E) : Close σ ρ η :=
  have h := H.moves m.1 m.2 i l u e
  ⟨(h.symm K (by linarith [i.2]) m.1.mass_le.choose_spec.2).mono, h⟩

theorem cos_mul_mass_le (H : σ.HasCuts) (m : Moves σ ρ a b) (o : a ≤ b) (u : b - a < π) (l : ρ' ≤ ρ) (E) :
    cos ((b - a) / 2) / 2 * ρ.mass E ≤ ρ'.mass E := by
  have p : 0 < cos ((b - a) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let z : ℂ := ⟨0, -(a + b) / 2⟩
  have n : Moves σ (rot z ρ) (-((b - a) / 2)) ((b - a) / 2) := (m.trans (moves_rot z ρ)).mono (by dsimp [z]; linarith) (by dsimp [z]; linarith)
  obtain ⟨M, hM⟩ := (exists_narrow n ⟨by linarith, by linarith⟩ (half_lt_self p)).exists
  simpa [z] using le_mass (φ := fun E => cos ((b - a) / 2) / 2 * (rot z ρ).mass E) H (n.le (rot_mono l z)) (by linarith)
    (fun T => by grw [mass_le _ T, mul_add]) one_pos M 0 (fun θ E => by rw [(rot_mono l z).1]; linarith [hM θ E]) E

theorem exists_uniform {s : ℝ} (p : 0 < s) : ∃ k > 0, ∀ {C : Type u} [Triangles C] {σ ρ : Angles C} {η M : ℝ}, σ.HasCuts → Moves σ ρ (-η) η → 0 ≤ M →
    (∀ E, ρ.mass E ≤ M * σ.mass E) → ∀ θ E, ρ.above (θ + (η + s)) E ≤ k * M * σ.above θ E ∧ ρ.below (θ - (η + s)) E ≤ k * M * σ.below θ E := by
  obtain ⟨k, q, hk⟩ := exists_mass_add_le.{u} (w := (π - s / 2) / 2) (by linarith)
  refine ⟨2 * k, by positivity, fun {C _ σ ρ η M} H m _ l θ E => ?_⟩
  have tails (θ E) : σ.mass E ≤ k * (σ.above θ E + σ.below (θ + s / 2) E) := by
    have := hk σ (θ - (π - s / 2) / 2) (Triangles.rotate.2 (tri_zero (shift E)))
    rw [mass_zero, mass_shift, below_shift, sub_add_cancel, show θ - (π - s / 2) / 2 - (π - s / 2) / 2 + π = θ + s / 2 by ring] at this
    linarith [σ.mass_nonneg E]
  obtain ⟨N, _, hN⟩ := m _ (half_pos p)
  constructor <;> refine le_of_small (N + 4 * M * k) one_pos fun ε pε _ => ?_
  · obtain ⟨A, Q, c⟩ := H.exists_isCut E (θ + s / 2) pε
    linear_combination ρ.above_le c.tri (θ + (η + s)) + (hN (θ + s / 2) (θ + (η + s)) A).2 (by linarith) + N * c.above_le +
      ρ.above_le_mass (θ + (η + s)) Q + 2 * l Q + 2 * M * tails θ Q + 2 * M * k * (c.below_le + c.above_add θ + σ.above_nonneg θ A)
  · obtain ⟨A, Q, c⟩ := H.exists_isCut E (θ - s / 2) pε
    have := tails (θ - s / 2) A
    rw [sub_add_cancel] at this
    linear_combination ρ.below_le c.tri (θ - (η + s)) + (hN (θ - s / 2) (θ - (η + s)) Q).1 (by linarith) + N * c.below_le +
      ρ.below_le_mass (θ - (η + s)) A + 2 * l A + 2 * M * this + 2 * M * k * (c.above_le + c.below_add θ + σ.below_nonneg θ Q)

end SteinbergForms.Descent.Angle
