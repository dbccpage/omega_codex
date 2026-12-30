import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.ThetaSeriesMinorant

namespace FormsAsCovers.Graph.GraphBandOrders
open Grand Real Set
open FormsAsCovers.Tube (ι)
open scoped SchwartzMap ContDiff
noncomputable section
variable {d K : ℕ} {x : Euc (Fin d)} {σ M N : ℝ} {ψ χ : ℝ → ℝ} {F : 𝓢(Euc (Fin d), ℝ)}
local notation "V" => Euc (Fin d)

def Decays (K : ℕ) (M : ℝ) (ψ : ℝ → ℝ) : Prop := ∃ a b : ℝ → ℝ, ∀ σ, HasDerivAt ψ (a σ) σ ∧ HasDerivAt a (b σ) σ ∧ |ψ σ| + |a σ| + |b σ| ≤ M * exp (-K * |σ|)

namespace Decays
theorem abs_le : Decays K M ψ → ∀ σ, |ψ σ| ≤ M * exp (-K * |σ|) | ⟨a, b, h⟩, σ => by linarith [(h σ).2.2, abs_nonneg (a σ), abs_nonneg (b σ)]
theorem nonneg (h : Decays K M ψ) : 0 ≤ M := by simpa using (abs_nonneg _).trans (h.abs_le 0)
theorem continuous : Decays K M ψ → Continuous ψ | ⟨_, _, h⟩ => continuous_iff_continuousAt.2 fun σ => (h σ).1.continuousAt

theorem mul : Decays K M ψ → ∀ c, Decays K (|c| * M) fun σ => c * ψ σ
  | ⟨_, _, h⟩, c => ⟨_, _, fun σ => ⟨(h σ).1.const_mul c, (h σ).2.1.const_mul c, by simp only [abs_mul, ← mul_add, mul_assoc]; grw [(h σ).2.2]⟩⟩

theorem add : Decays K M ψ → Decays K N χ → Decays K (M + N) fun σ => ψ σ + χ σ
  | ⟨_, _, h⟩, ⟨_, _, k⟩ => ⟨_, _, fun σ => ⟨(h σ).1.fun_add (k σ).1, (h σ).2.1.fun_add (k σ).2.1, by
    dsimp only; grw [abs_add_le, abs_add_le, abs_add_le]; linarith [(h σ).2.2, (k σ).2.2]⟩⟩

theorem translate : Decays K M ψ → ∀ t, Decays K (M * exp (K * |t|)) fun σ => ψ (σ - t)
  | k@⟨_, _, h⟩, t => ⟨_, _, fun σ => ⟨(h _).1.comp_sub_const σ t, (h _).2.1.comp_sub_const σ t, (h _).2.2.trans (by
    have := k.nonneg
    rw [mul_assoc, ← exp_add]; gcongr; nlinarith [abs_sub_abs_le_abs_sub σ t, K.cast_nonneg (α := ℝ)])⟩⟩
end Decays

theorem exists_decays (c : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ) (K) : ∃ M, Decays K M ψ := by
  obtain ⟨a, c'⟩ := contDiff_infty_iff_deriv.1 c
  obtain ⟨b, c''⟩ := contDiff_infty_iff_deriv.1 c'
  obtain ⟨M, l⟩ := (((c.continuous.abs.add c'.continuous.abs).add c''.continuous.abs).mul (g := fun σ => exp (K * |σ|)) (by fun_prop)).bddAbove_range_of_hasCompactSupport
    ((s.abs.add s.deriv.abs).add s.deriv.deriv.abs).mul_right
  exact ⟨M, _, _, fun σ => ⟨(a σ).hasDerivAt, (b σ).hasDerivAt, by rw [neg_mul, exp_neg, le_mul_inv_iff₀ (exp_pos _)]; exact l ⟨σ, rfl⟩⟩⟩

def seed (x : V) : ℝ := gauss ((2⁻¹ : ℝ) • x) + 2 ^ d * gauss ((2 : ℝ) • x) - (1 + 2 ^ d) * gauss x

@[simp] theorem seed_zero : seed (0 : V) = 0 := by simp [seed]

theorem isPair_seed : IsPair (d := d) seed seed :=
  (((isPair_gauss.dilate (inv_pos.2 two_pos)).add ((isPair_gauss.dilate two_pos).mul (2 ^ d))).sub (isPair_gauss.mul (1 + 2 ^ d))).congr
    (fun _ => rfl) (by simp [seed, add_comm])

theorem seed_pos (two : d ≤ 2) (h : 1 ≤ ‖x‖) : 0 < seed x := by
  have e : gauss ((2⁻¹ : ℝ) • x) = exp (3 / 4 * π * ‖x‖ ^ 2) * gauss x := by simp [gauss, norm_smul, ← exp_add]; ring
  have a : 5 ≤ exp (3 / 4 * π * ‖x‖ ^ 2) := by grw [← h, ← pi_gt_three, ← quadratic_le_exp_of_nonneg] <;> norm_num
  have b : (2 : ℝ) ^ d ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two two
  rw [seed, e]; nlinarith [gauss_pos x, mul_pos (pow_pos two_pos d) (gauss_pos ((2 : ℝ) • x))]

variable (d) in
def profile (σ : ℝ) : ℝ := theta seed σ (.refl ℝ V)

theorem theta_seed (O : V ≃ₗᵢ[ℝ] V) : theta seed σ O = profile d σ := by simp only [profile, theta, seed, gauss, norm_smul, norm_node]

variable [NeZero d]

theorem profile_eq (σ) : profile d σ = exp σ * profile d (-σ) := isPair_seed.theta_eq ..

theorem profile_pos (two : d ≤ 2) (σ) : 0 < profile d σ := by
  have k {σ} (l : σ ≤ 0) : 0 < profile d σ :=
    have p {v} (z : v ≠ 0) := seed_pos two ((one_le_norm z).trans (le_norm_node l (.refl ℝ V) v))
    (isPair_seed.hasSum ..).summable.tsum_pos (fun v => if z : v = 0 then by simp [z] else (p z).le) 1 (p one_ne_zero)
  exact (le_total σ 0).elim k fun l => profile_eq (d := d) σ ▸ mul_pos (exp_pos _) (k (neg_nonpos.2 l))

theorem exists_summable (z : F 0 = 0) (O) (K : ℕ) (s : ℝ) : ∃ u, Summable u ∧ ∀ σ ≤ s, ∀ v, ‖F (node σ O v)‖ ≤ u v * exp (K * σ) := by
  obtain ⟨M, -, even, -, l⟩ := Label.exists_majorant (fun i : Iic s × (Fin d → ℤ) => ι i.2) (fun i => ‖F (node i.1 O i.2)‖ / exp (K * i.1)) fun k =>
    ⟨(1 + exp (s / d)) ^ k * Schwartz.size (k + d * K) F, fun ⟨⟨σ, (l : σ ≤ s)⟩, v⟩ => by
      have S := Schwartz.size_nonneg (k + d * K) F
      obtain rfl | o := eq_or_ne v 0
      · simp only [node_zero, z, norm_zero, zero_div, mul_zero]; positivity
      have e := norm_node (σ := σ) (O := O) v
      have a : 1 + ‖ι v‖ ≤ (1 + exp (s / d)) * (1 + ‖node σ O v‖) := by
        have : ‖ι v‖ ≤ exp (s / d) * ‖node σ O v‖ := by grw [← l]; simp [e, neg_div, exp_neg]
        linarith [exp_pos (s / d), norm_nonneg (node σ O v)]
      have b : exp (-σ / d) ≤ 1 + ‖node σ O v‖ := by grw [e, ← one_le_norm o]; simp
      dsimp only
      rw [div_eq_inv_mul _ (exp _), ← exp_neg, ← mul_neg, exp_nat_mul, ← exp_div_pow (d := d) (-σ), ← pow_mul]
      grw [a, b, ← Schwartz.apply_le_size F _ (node σ O v), mul_pow, pow_add]; simp only [mul_assoc, le_rfl]⟩
  exact ⟨_, IsPair.summable ⟨⟨M, rfl⟩, even, fun _ => rfl⟩, fun σ m v => (div_le_iff₀ (exp_pos _)).1 (l (⟨σ, m⟩, v))⟩

theorem exists_theta_le (z : F 0 = 0) (O) (K : ℕ) : ∃ C, ∀ σ ≤ 0, |theta F σ O| ≤ C * exp (K * σ) :=
  have ⟨_, s, l⟩ := exists_summable z O K 0
  ⟨_, fun σ m => tsum_of_norm_bounded (s.hasSum.mul_right _) (l σ m)⟩

theorem exists_theta_deriv (F : 𝓢(V, ℝ)) (O) : ∃ G : 𝓢(V, ℝ), G 0 = 0 ∧ ∀ σ, HasDerivAt (theta F · O) (theta G σ O) σ := by
  obtain ⟨G, e⟩ : ∃ G : 𝓢(V, ℝ), ∀ x, G x = -1 / d * fderiv ℝ F x x :=
    ⟨(-1 / d : ℝ) • SchwartzMap.bilinLeftCLM (.id ℝ _) Function.HasTemperateGrowth.id (SchwartzMap.fderivCLM ℝ _ _ F), fun _ => rfl⟩
  have z : G 0 = 0 := by simp [e]
  refine ⟨G, z, fun σ => ?_⟩
  obtain ⟨u, s, l⟩ := exists_summable z O 0 (σ + 1)
  refine hasDerivAt_tsum_of_isPreconnected (g := fun v σ => F (node σ O v)) (g' := fun v σ => G (node σ O v)) s isOpen_Iio isPreconnected_Iio (fun v t _ =>
    (F.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((((hasDerivAt_neg t).div_const (d : ℝ)).exp).smul_const (O (ι v)))).congr_deriv (by simp [e, node]; ring))
    (fun v t m => by simpa using l t m.out.le v) (lt_add_one σ) ?_ (lt_add_one σ)
  simpa [Test.cell_apply, FormsAsCovers.Tube.finite_diag_mem, Entry.stretch_apply, node] using
    (FormsAsCovers.Tube.hasSum_diag (φ := Test.cell (Entry.subst O.toContinuousLinearEquiv (Entry.stretch (exp (-σ / d))⁻¹ F)) 0 1) (by simp)).summable

variable (d) in
theorem decays_profile (K) : ∃ M, Decays K M (profile d) := by
  obtain ⟨F, e⟩ := (isPair_seed (d := d)).schwartz
  obtain ⟨G, g, a⟩ := exists_theta_deriv F (.refl ..)
  obtain ⟨H, h, b⟩ := exists_theta_deriv G (.refl ..)
  obtain ⟨A, p⟩ := exists_theta_le (F := F) (by simp [e]) (.refl ..) (K + 1)
  obtain ⟨B, q⟩ := exists_theta_le g (.refl ..) (K + 1)
  obtain ⟨C, r⟩ := exists_theta_le h (.refl ..) (K + 1)
  simp only [e, theta_seed] at a p
  obtain ⟨u, U⟩ : ∃ u : ℝ → ℝ, ∀ σ, theta G σ (.refl ..) = u σ := ⟨_, fun _ => rfl⟩
  obtain ⟨w, W⟩ : ∃ u : ℝ → ℝ, ∀ σ, theta H σ (.refl ..) = u σ := ⟨_, fun _ => rfl⟩
  simp only [U, W] at a b q r
  have one (σ) : u σ = exp σ * (profile d (-σ) - u (-σ)) :=
    ((a σ).unique (((hasDerivAt_exp σ).mul ((a _).comp σ (hasDerivAt_neg σ))).congr_of_eventuallyEq (.of_forall profile_eq))).trans (by dsimp; ring)
  have two (σ) : w σ = exp σ * (profile d (-σ) - 2 * u (-σ) + w (-σ)) :=
    ((b σ).unique (((hasDerivAt_exp σ).mul (((a _).sub (b _)).comp σ (hasDerivAt_neg σ))).congr_of_eventuallyEq (.of_forall one))).trans (by dsimp; ring)
  have l (σ) (m : σ ≤ 0) : 3 * |profile d σ| + 3 * |u σ| + |w σ| ≤ (3 * A + 3 * B + C) * exp (K * σ) * exp σ := by
    rw [mul_assoc, ← exp_add, ← add_one_mul, ← Nat.cast_succ]; linarith [p σ m, q σ m, r σ m]
  generalize 3 * A + 3 * B + C = M at l
  have pos : 0 ≤ M := by simpa using le_trans (a := 0) (by positivity) (l 0 le_rfl)
  refine ⟨M, u, w, fun σ => ⟨a σ, b σ, ?_⟩⟩
  obtain m | m := le_total σ 0
  · have := (l σ m).trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 m))
    rw [abs_of_nonpos m, neg_mul_neg]; linarith [abs_nonneg (profile d σ), abs_nonneg (u σ)]
  have := l _ (neg_nonpos.2 m)
  rw [exp_neg σ, le_mul_inv_iff₀' (exp_pos _)] at this
  rw [abs_of_nonneg m, neg_mul_comm, one, two, profile_eq σ]
  simp only [abs_mul, abs_exp, ← mul_add]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) this
  grw [abs_add_le, abs_sub, abs_sub, abs_mul, abs_two]; linarith

theorem exists_le_profile (two : d ≤ 2) (c : Continuous ψ) (s : HasCompactSupport ψ) : ∃ C ≥ 0, ∀ σ, |ψ σ| ≤ C * profile d σ := by
  obtain ⟨C, l⟩ := (c.abs.mul ((decays_profile d 0).choose_spec.continuous.inv₀ fun σ => (profile_pos two σ).ne')).bddAbove_range_of_hasCompactSupport s.abs.mul_right
  exact ⟨|C|, abs_nonneg _, fun σ => (mul_inv_le_iff₀ (profile_pos two σ)).1 ((l ⟨σ, rfl⟩).trans (le_abs_self _))⟩

end
end FormsAsCovers.Graph.GraphBandOrders
