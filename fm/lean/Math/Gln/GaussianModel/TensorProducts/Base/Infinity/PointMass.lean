import Gln.GaussianModel.TensorProducts.Base.Infinity.LinePotential
import Gln.GaussianModel.TensorProducts.FibreProduct.Rational

noncomputable section
namespace GaussianTensorProducts.Base.Infinity
open Grand Grand.𝔸 Real MeasureTheory Set BallForms
open FormsAsCovers.Graph.GraphBandOrders (IsPair theta node Turns quarter)
open scoped SchwartzMap Matrix

local notation "V" => Euc (Fin 1)

variable {F G : 𝓢(V, ℝ)} {c : Chain 1} {j : ℕ} {b : BlurredBall 1 j} {m σ : ℝ} {τ : ℝ → ℝ}

def line : ℝ ≃ₗᵢ[ℝ] V := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

@[simp] theorem line_apply (x i) : line x i = x := OrthonormalBasis.singleton_repr ..

theorem line_eq (u : V) : line (u 0) = u := by ext i; simp [Subsingleton.elim i 0]

theorem nice (F : 𝓢(V, ℝ)) : Nice (fun x => F (line x)) (Schwartz.size 7 F) where
  deriv x := ⟨_, (F.hasFDerivAt _).comp_hasDerivAt x (line.toContinuousLinearEquiv : ℝ →L[ℝ] V).hasDerivAt, by
    refine le_trans ?_ (Schwartz.le_size F (j := 1) (by simp) (line x))
    rw [mul_comm, norm_iteratedFDeriv_one, line.norm_map, norm_eq_abs]
    exact mul_le_mul (pow_le_pow_right₀ (by simp) (by simp)) ((fderiv ℝ F (line x)).unit_le_opNorm (line 1) (by simp)) (abs_nonneg _) (by positivity)⟩
  le x := by simpa [mul_comm] using Schwartz.apply_le_size F 7 (line x)

theorem radial {f g : V → ℝ} (p : IsPair f g) {u v : V} (e : ‖u‖ = ‖v‖) : f u = f v := by
  obtain ⟨x, rfl⟩ := line.surjective u; obtain ⟨y, rfl⟩ := line.surjective v
  obtain rfl | rfl := abs_eq_abs.1 (show |x| = |y| by simpa using e) <;> simp [p.even]

theorem hasSum_theta {f g : V → ℝ} (p : IsPair f g) {x : ℝ} (e : |x| = exp (-σ)) (O) : HasSum (fun k : ℤ => f (line (x * k))) (theta f σ O) :=
  ((Equiv.funUnique (Fin 1) ℤ).symm.hasSum_iff.2 (p.hasSum σ O)).congr_fun fun k => radial p <| by
    rw [node, norm_smul, O.norm_map, ← line_eq (FormsAsCovers.Tube.ι _)]; simp [e, FormsAsCovers.Tube.ι]

theorem theta_eq {f g : V → ℝ} (p : IsPair f g) (σ O) : theta f σ O = theta f σ (.refl ..) :=
  (hasSum_theta p (abs_exp _) O).unique (hasSum_theta p (abs_exp _) _)

theorem integral_line (p : IsPair F G) : ∫ x, F (line x) = G 0 := (integral_comp line F).trans p.integral_eq

theorem turns (c : Chain 1) : Turns c :=
  ⟨fun _ => by simp [show quarter 1 = 0 by ext i j; simp [quarter]], 0, .inl rfl, fun _ _ => by simp⟩

theorem width_pos (h : c.IsSmoothedChain b) : 0 < b.q' 0 0 :=
  b.q'_nonneg.diag_nonneg.lt_of_ne' fun e => h.q'_ne_zero (by ext i j; rwa [Subsingleton.elim i 0, Subsingleton.elim j 0])

theorem green (h : c.IsSmoothedChain b) (p : IsPair F G) (f0 : F 0 = 0) (g0 : G 0 = 0) :
    c.G (Test.cell F 0 1) = c.z * ∫ a, ∫ x, Test.cell F 0 1 x ∂(b.flow a).measure := by
  have l : Chain.HasRealLine c.core := ⟨WithLp.toLp 2 (b.q' *ᵥ 1), fun e => (width_pos h).ne' (by simpa [Matrix.mulVec, dotProduct] using congr($e 0)),
    fun a => by simpa [Matrix.mulVec_smul] using h.blur_mem_core (a • 1)⟩
  have o := p.integral_cell.trans g0
  have i := c.integrableOn_Iic 1 (τ := 0) (by simp [c.times_of_z_pos 1 h.z_pos]) (Test.cell F 0 1)
  rw [c.G_eq 1 0 o, Chain.before, FormsAsCovers.Graph.GraphBandOrders.second_half_eq_zero fun ξ m => by simp [p.mirror_apply, (turns c).perp_real l m, g0]]
  simp only [FormsAsCovers.Graph.GraphBandOrders.cell_zero, f0, sub_zero, zero_mul, zero_add, add_zero] at i ⊢
  rw [intervalIntegral.integral_Iic_add_Ioi i (c.integrableOn_Ioi 1 0 o)]
  simpa [Chain.mass_apply, h.measure_eq, abs_of_pos h.z_pos] using Measure.integral_comp_div (fun a => ∫ x, Test.cell F 0 1 x ∂(b.flow a).measure) c.z

theorem integral_gauss {q : Matrix (Fin 1) (Fin 1) ℝ} (z : 0 ≤ q 0 0) {f : V → ℝ} (k : Continuous f) : ∫ v, f v ∂gauss q = ∫ x, f (line (√(q 0 0) * x)) * bell x := by
  have : q = √(q 0 0) ^ 2 • 1 := by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, z]
  conv_lhs => rw [this, ← map_smul_gauss .one]
  rw [integral_map (by fun_prop) k.aestronglyMeasurable, gauss_one, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), ← integral_comp line]
  congr with x
  rw [ENNReal.toReal_ofReal (exp_pos _).le, ← line.map_smul]; simp [bell, mul_comm]

theorem green_eq (h : c.IsSmoothedChain b) (p : IsPair F G) (f0 : F 0 = 0) (g0 : G 0 = 0) : c.G (Test.cell F 0 1) =
    c.z * ∫ a, ∑' k : Fin j → ℤ, atom (fun x => F (line x)) (b.pos (k ·) 0) √(b.q' 0 0 * b.quad (k ·)) a := by
  have z := width_pos h
  rw [green h p f0 g0]
  conv_rhs => rw [← integral_add_right_eq_self _ (log √(b.q' 0 0))]
  congr with a
  rw [← (Chain.SmoothedBallAction.hasSum_term b _ a).tsum_eq, ← Function.Injective.tsum_eq (g := fun (k : Fin j → ℤ) i => (k i : ℚ)) Int.cast_injective.comp_left]
  · congr with k
    have m : b.fin (fun i => (k i : ℚ)) ∈ lattice (Fin 1) 1 := b.fin_mem_lattice.2 ⟨k, by simp⟩
    simp only [Chain.SmoothedBallAction.term, integral_const_mul, Test.cell_apply _ _ one_ne_zero, finite_vec, sub_zero, m, ite_true, real_vec, Rat.cast_intCast]
    rw [integral_gauss z.le (by fun_prop), atom, blur, exp_add, exp_log (sqrt_pos.2 z)]
    congr 1
    · rw [bell, div_pow, mul_pow, sq_sqrt z.le, sq_sqrt (mul_nonneg z.le (b.zero_le_quad _)), neg_mul 2, exp_neg, two_mul, exp_add]; congr 2; field_simp
    congr! 4 with x; ext i; simp [Subsingleton.elim i 0, mul_assoc]
  intro t n
  by_cases m : b.fin t ∈ lattice (Fin 1) 1
  · simpa [eq_comm] using b.fin_mem_lattice.1 m
  simp [Chain.SmoothedBallAction.term, Test.cell_apply, m] at n

def span (b : BlurredBall 1 1) : ℝ := ∫ a, sharp (b.g 0 0) √(b.q' 0 0 * b.q 0 0) a

def HasMass (c : Chain 1) (m σ : ℝ) : Prop := ∃ b : BlurredBall 1 1, c.IsSmoothedChain b ∧ m = c.z * span b ∧ (m = 0 ∨ |b.g 0 0| = exp (-σ))

theorem exists_mass {b : BlurredBall 1 1} (h : c.IsSmoothedChain b) : ∃ m σ, HasMass c m σ :=
  ⟨_, -log (b.g 0 0), b, h, rfl, (eq_or_ne (b.g 0 0) 0).imp (fun e => by simp [span, e, sharp, bell]) fun e => by rw [neg_neg, exp_log_eq_abs e]⟩

namespace HasMass

theorem nonneg : HasMass c m σ → 0 ≤ m | ⟨_, _, e, _⟩ => e ▸ mul_nonneg c.z_nonneg (integral_nonneg (sharp_nonneg _ _))

theorem pos : HasMass c m σ → 0 < c.z ∧ 0 < c.mirror.z | ⟨_, h, _⟩ => ⟨h.z_pos, h.mirror_z ▸ div_pos h.z_pos (sqrt_pos.2 h.det_pos)⟩

theorem flow (h : HasMass c m σ) (t) : HasMass (dilation 1 t • c) m (σ - t) := by
  obtain ⟨b, h, e, k⟩ := h
  have g (a) : ((b.flow a).act (stretch 1 t) 1).g 0 0 = exp t * b.g 0 0 := by simp [BlurredBall.act, BlurredBall.flow, act, BallForms.flow, stretch, Matrix.mul_apply]
  have q (a) : ((b.flow a).act (stretch 1 t) 1).q' 0 0 * ((b.flow a).act (stretch 1 t) 1).q 0 0 = exp t ^ 2 * (b.q' 0 0 * b.q 0 0) := by
    simp [BlurredBall.act, BlurredBall.flow, act, BallForms.flow, stretch, Matrix.mul_apply, exp_neg]; field_simp
  refine ⟨_, h.smul (stretch 1 t) 1, ?_, k.imp_right fun k => by rw [g, abs_mul, k, abs_exp, ← exp_add]; congr 1; ring⟩
  rw [e, Chain.smul_z, span, span, g, q, sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le, ← integral_sub_right_eq_self _ t]
  simp only [sharp, exp_sub, div_div_eq_mul_div, mul_comm (exp t)]

end HasMass

theorem exists_full : ∃ C ≥ 0, ∀ c m σ (F G : 𝓢(V, ℝ)), HasMass c m σ → IsPair F G → F 0 = 0 → G 0 = 0 →
    |c.G (Test.cell F 0 1) - m * theta F σ (.refl ..)| ≤ C * Schwartz.size 7 F * (c.z + c.mirror.z) := by
  obtain ⟨C, C0, le⟩ := exists_lattice
  refine ⟨2 * C, by positivity, fun c m σ F G ⟨b, h, e, k⟩ p f0 g0 => ?_⟩
  have q : 0 < b.q 0 0 := by simpa [quad, Matrix.mulVec, dotProduct] using h.quad_pos (t := 1) one_ne_zero
  have w := mul_pos (width_pos h) q
  have z := h.z_pos
  have S := Schwartz.size_nonneg 7 F
  have sum : Summable fun k : ℤ => F (line (b.g 0 0 * k)) :=
    (eq_or_ne (b.g 0 0) 0).elim (fun e => by simp [e, f0]) fun e => (hasSum_theta p (σ := -log (b.g 0 0)) (by rw [neg_neg, exp_log_eq_abs e]) (.refl ..)).summable
  have main : m * theta F σ (.refl ..) = c.z * ((∑' k : ℤ, F (line (b.g 0 0 * k))) * span b) := by
    rw [mul_comm _ (span b), ← mul_assoc, ← e]
    exact k.elim (fun e => by simp [e]) fun k => by rw [(hasSum_theta p k (.refl ..)).tsum_eq]
  have atoms (a) : ∑' k : Fin 1 → ℤ, atom (fun x => F (line x)) (b.pos (k ·) 0) √(b.q' 0 0 * b.quad (k ·)) a =
      ∑' k : ℤ, atom (fun x => F (line x)) (b.g 0 0 * k) (√(b.q' 0 0 * b.q 0 0) * k) a := by
    rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]; congr with k
    simp only [atom, bell, div_pow, mul_pow, sq_sqrt w.le, sq_sqrt (mul_nonneg (width_pos h).le (b.zero_le_quad _))]
    congr 2
    · simp [quad, Matrix.mulVec, dotProduct]; ring
    · simp [pos_apply, Matrix.mulVec, dotProduct]
  have second : c.z / (|b.g 0 0| + √(b.q' 0 0 * b.q 0 0)) ≤ c.mirror.z := by
    refine (div_le_div_of_nonneg_left z.le (sqrt_pos.2 h.det_pos) ((sqrt_le_left (by positivity)).2 ?_)).trans h.mirror_z.ge
    rw [← Matrix.det_reindex_self (n := Fin 2) finSumFinEquiv, Matrix.det_fin_two, add_sq, sq_abs, sq_sqrt w.le]
    change b.q 0 0 * b.q' 0 0 - b.g 0 0 * -b.g 0 0 ≤ _
    linarith [mul_nonneg (abs_nonneg (b.g 0 0)) (sqrt_nonneg (b.q' 0 0 * b.q 0 0))]
  simp only [green_eq h p f0 g0, atoms]
  grw [main, ← mul_sub, abs_mul, abs_of_pos z, span, le _ _ _ _ (nice F) (by simpa) ((integral_line p).trans g0) (sqrt_pos.2 w) sum, ← second]
  simp only [div_eq_mul_inv]; linarith [show 0 ≤ C * Schwartz.size 7 F * c.z by positivity]

theorem exists_empty : ∃ C ≥ 0, ∀ (c : Chain 1) (F G : 𝓢(V, ℝ)), 0 < c.z → (¬∃ m σ, HasMass c m σ) → IsPair F G → F 0 = 0 → G 0 = 0 →
    |c.G (Test.cell F 0 1)| ≤ C * Schwartz.size 7 F * c.z := by
  obtain ⟨C, C0, le⟩ := exists_atom
  refine ⟨C, C0, fun c F G z no p f0 g0 => ?_⟩
  obtain ⟨j, b, h⟩ := c.exists_isBlurred z
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 b.rank_le
  · rw [green_eq h p f0 g0, abs_mul, abs_of_pos z, mul_comm]; gcongr
    simpa [f0, pos_apply, quad] using (norm_integral_le_integral_norm _).trans (le _ _ 0 0 (nice F) (by simpa) ((integral_line p).trans g0)).2
  · exact (no (exists_mass h)).elim

def slack : ℝ := exists_full.choose + exists_empty.choose

theorem slack_nonneg : 0 ≤ slack := add_nonneg exists_full.choose_spec.1 exists_empty.choose_spec.1

structure IsOrder (c : Chain 1) (τ : ℝ → ℝ) : Prop where
  cases : τ = densityTime c ∨ 0 < c.z ∧ 0 < c.mirror.z ∧ ∃ m ≥ 0, ∃ σ, τ = Pi.single σ m
  eq {F G : 𝓢(V, ℝ)} : IsPair F G → F 0 = 0 → G 0 = 0 → ∃ u, HasSum (fun σ => τ σ * theta F σ (.refl ..)) u ∧
    |c.G (Test.cell F 0 1) - u| ≤ slack * (Schwartz.size 7 F + Schwartz.size 7 G) * (c.z + c.mirror.z)

theorem HasMass.isOrder (h : HasMass c m σ) : IsOrder c (Pi.single σ m) := by
  obtain ⟨z, z'⟩ := h.pos
  refine ⟨.inr ⟨z, z', m, h.nonneg, σ, rfl⟩, fun {F G} p f0 g0 => ⟨_, hasSum_single σ fun s n => by simp [n], ?_⟩⟩
  have := Schwartz.size_nonneg 7 F; have := Schwartz.size_nonneg 7 G; have := slack_nonneg
  grw [Pi.single_eq_same, exists_full.choose_spec.2 c m σ F G h p f0 g0]
  gcongr; exacts [le_add_of_nonneg_right exists_empty.choose_spec.1, by linarith]

theorem isOrder_dwell (no : ¬∃ m σ, HasMass c m σ) : IsOrder c (densityTime c) := by
  refine ⟨.inl rfl, fun {F G} p f0 g0 => ?_⟩
  by_cases f : c.z = 0 ∧ c.mirror.z = 0
  · exact ⟨_, ((turns c).hasSum (turns _) f p f0 g0).congr_fun fun σ => by rw [theta_eq p σ (FormsAsCovers.Graph.GraphBandOrders.angle ..)], by simp [f]⟩
  refine ⟨0, hasSum_zero.congr_fun fun σ => by rw [of_not_not (mt isFinite_of_dwell f), zero_mul], ?_⟩
  have := Schwartz.size_nonneg 7 F; have := Schwartz.size_nonneg 7 G; have := slack_nonneg
  have z := c.z_nonneg; have z' := c.mirror.z_nonneg
  have le : exists_empty.choose ≤ slack := le_add_of_nonneg_left exists_full.choose_spec.1
  rw [sub_zero]
  obtain f | f := not_and_or.1 f
  · grw [exists_empty.choose_spec.2 c F G (z.lt_of_ne' f) no p f0 g0]; gcongr <;> linarith
  grw [← p.symm.mirror, ← Chain.mirror_G, exists_empty.choose_spec.2 _ G F (z'.lt_of_ne' f) (fun ⟨_, _, _, h, _⟩ => no (exists_mass h.exists_mirror.choose_spec.1)) p.symm g0 f0]
  gcongr <;> linarith

theorem exists_order (c : Chain 1) : ∃ τ : ℝ → ℝ, ∀ t, IsOrder (dilation 1 t • c) fun σ => τ (σ + t) := by
  by_cases no : ∃ m σ, HasMass c m σ
  · obtain ⟨m, σ, h⟩ := no
    exact ⟨Pi.single σ m, fun t => by convert (h.flow t).isOrder using 2; simp [Pi.single_apply, eq_sub_iff_add_eq]⟩
  refine ⟨densityTime c, fun t => ?_⟩
  simp only [← dwell_dilation]
  exact isOrder_dwell fun ⟨m, σ, h⟩ => no ⟨m, σ + t, by simpa [dilation_neg] using h.flow (-t)⟩

end GaussianTensorProducts.Base.Infinity
