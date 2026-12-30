import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.Family.FibresOfPoints
import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.FibreHeights

noncomputable section

open Real Set Filter Topology FontaineMazurTheory.Traces FontaineMazurTheory.Registers CatZeroCone EuclideanCone
open scoped NNReal

namespace FontaineMazurTheory.DeRham.Moving

open Integral

section

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} [Registers G] {K : Type} [Fintype K] [Group K]
  {bad : Finset ℕ} {law : ℕ → K → ℝ} [UniformLaw bad law] (V : PlaceDepths P bad law)
  {Ω : Type} [Finite Ω] [AddCommGroup Ω] (act : K →* Equiv.Perm Ω) {E W : Bundle Λ}
  (t : Tensor E G.toBundle W) (S : (Pt K → ℝ) → E.Sub)

structure AreMarks (τ : ℕ → K → Equiv.Perm Ω) (C H x D : ℝ) (y : ℝ → Point G Ω) : Prop where
  le_size : x ≤ D
  unramified : ∀ p ∈ bad, p < exp x
  additive : ∀ g a a', act g (a + a') = act g a + act g a'
  comm : ∀ q ∈ window x (exp x), ∀ g κ, Commute (τ q g) (act κ)
  norm_le : ∀ μ ∈ Icc 1 (exp (4 * x)), ‖y μ‖ ≤ C * √D
  tail : ∀ μ ∈ Icc 1 (exp (4 * x)), ∀ a : ℝ≥0, C * √D ≤ a →
    dist ((y μ).filt.truncate a) (y μ).filt ≤ (C * √D) ^ 2 / a
  cheap : ∀ μ ∈ Icc 1 (exp (4 * x)), ∀ a : ℝ≥0, C * √D ≤ a →
    HasBoundedSectionHeights (onRegister act) t S H (a * μ) (a⁻¹ • (y μ).filt)
  closed : ∀ μ ∈ Icc 1 (exp (4 * x)), G.points.move (shear id) (G.points.sum (y μ) (y μ)) ≤ C
  congruent : ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ X ∈ Icc (exp (2 * x)) (exp (4 * x)),
    ((V.model G).integral (window x (exp x)) fun q v => ((V.model G).atDepth v (σ * X / q)).dis
      ((y X).relabel (act v.1)⁻¹) ((y (X / q)).relabel (τ q v.1)) ^ 2) ≤ (C * √D) ^ 2 * (σ * x + σ⁻¹)

variable {V act t S}

theorem AreMarks.exists_isMoving {τ} {C H x D η θ θ' ε N : ℝ} {y : ℝ → Point G Ω}
    (m : AreMarks V act t S τ C H x D y)
    (fib : ∀ b > 0, ∃ Φ, AreFibres V (onRegister act) t S (η ^ 12) θ H (b / N) b Φ) (hN : 0 < N) (hC : 1 ≤ C)
    (hH : 1 ≤ H) (hx : 0 < x) (hη : η ∈ Ioc 0 1) (hθ : θ ∈ Ioc 0 1) (large : 12 * H ≤ x * (θ ^ 3 * η ^ 13))
    (primes : weight (window x (exp x)) ∈ Icc (x / 2) (2 * x)) (saving : C ^ 2 * (200 * η) ≤ θ')
    (error : 40 * C * η ≤ ε) :
    ∃ (d : ℝ) (Θ : ℝ → (V.model G).Point Ω), IsMoving (V.model G) (fun q v => τ q v.1) (C * 4) θ' d x D Θ ∧
      ∀ μ ∈ Icc 1 (exp (4 * x)), (V.model G).IsFibre (fun _ v => act v.1)
        ((V.model G).eta (fun _ v => act v.1) (y μ) 1 μ) (ε * √D) (N * μ)⁻¹ (Θ μ) := by
  have ⟨η₀, η₁⟩ := hη
  have ⟨θ₀, θ₁⟩ := hθ
  have hD := hx.trans_le m.le_size
  obtain ⟨a, ha, eq⟩ : ∃ a : ℝ≥0, 0 < a ∧ a * η ^ 4 = C * √D :=
    ⟨(C * √D / η ^ 4).toNNReal, toNNReal_pos.2 (by positivity), by rw [coe_toNNReal _ (by positivity)]; field_simp⟩
  have ha' : (0 : ℝ) < a := ha
  have B₁ : η ^ 4 ≤ 1 := pow_le_one₀ η₀.le η₁
  have le : C * √D ≤ a := eq ▸ mul_le_of_le_one_right ha'.le B₁
  have hσ : θ / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have big (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 13) : 12 ≤ x * (θ ^ i * η ^ j) := by
    grw [← pow_le_pow_of_le_one θ₀.le θ₁ hi, ← pow_le_pow_of_le_one η₀.le η₁ hj]
    linarith
  obtain ⟨Φ, fib⟩ := fib a ha'
  obtain ⟨Θ, moving, fibre⟩ := fib.exists_isMoving (B := η ^ 4) (fun μ => a⁻¹ • y μ) τ ha' (by positivity)
    (by linarith) hx hθ ⟨by positivity, B₁⟩ hη hσ (by linarith) (by linarith) primes m.unramified m.additive m.comm
    (fun μ hμ => by
      rw [EuclideanCone.norm_smul, NNReal.coe_inv, inv_mul_le_iff₀ ha', eq]
      exact m.norm_le μ hμ)
    (fun μ hμ => by
      grw [Point.filt_smul, ← inv_mul_cancel₀ ha.ne', ← RealFiltration.smul_truncate, dist_smul_smul,
        m.tail μ hμ a le, ← eq, NNReal.coe_inv]
      exact le_of_eq (by field_simp))
    (fun μ hμ => m.cheap μ hμ a le)
    (fun μ hμ => by
      have : 1 ≤ √D * η := le_of_sq_le_sq (by
        grw [mul_pow, sq_sqrt hD.le, ← m.le_size]
        linarith [big 0 2 (by simp) (by simp)]) (by positivity)
      grw [← G.points.smul_sum, move_smul, m.closed μ hμ, NNReal.coe_inv, inv_mul_le_iff₀ ha', ← mul_assoc, eq]
      nlinarith)
    (fun X hX => by
      have depth (q : ℕ) : (a : ℝ)⁻¹ * (θ / 2 * (a * X) / q) = θ / 2 * X / q := by field_simp
      have scale (e : Equiv.Perm Ω) (z : Point G Ω) : (a⁻¹ • z).relabel e = a⁻¹ • z.relabel e :=
        G.points.relabel_smul e _ z
      simp only [scale, (V.model G).atDepth_dis_smul, NNReal.coe_inv, depth, mul_pow, Model.integral_const_mul]
      grw [m.congruent _ hσ X hX, le]
      field_simp
      linarith [big 2 0 (by simp) (by simp)])
  refine ⟨_, _, isMoving_smul moving ha (by positivity) hD.le hx.le (by positivity) eq hC saving, fun μ hμ => ?_⟩
  have pos := one_pos.trans_le hμ.1
  have := isFibre_smul (e' := ε * √D) (fibre μ hμ) ha pos (by grw [← error]; linear_combination 40 * η * eq)
  rwa [smul_inv_smul₀ ha.ne', show a / N / (a * μ) = (N * μ)⁻¹ by field_simp] at this

end

theorem eventually_weight_mem : ∀ᶠ x : ℝ in atTop, weight (window x (exp x)) ∈ Icc (x / 2) (2 * x) := by
  obtain ⟨C, h⟩ := Window.abs_weight_sub_le
  filter_upwards [eventually_ge_atTop 1, tendsto_exp_atTop.eventually_ge_atTop (2 ^ C)] with x one large
  have := abs_le.1 (h (w := x) le_rfl large (by linarith))
  constructor <;> linarith [this.1, this.2]

theorem exists_family : ∃ c > (0 : ℝ), ∀ C ≥ (1 : ℝ), ∀ H ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ C' ≥ C, ∀ᶠ x : ℝ in atTop,
    ∀ {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} [Registers G] {F : Type} [Field F] [NumberField F]
      [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)} {Q} {γ : ℝ} {E W : Bundle Λ}
      {t : Tensor E G.toBundle W} {S}, IsGaloisCurve V Q γ t S → γ ≤ exp (C * x) →
    ∀ {Ω : Type} [Finite Ω] [AddCommGroup Ω] {act : Gal(F/ℚ) →* Equiv.Perm Ω} {τ D y},
      AreMarks V act t S τ C H x D y →
    ∃ (d : ℝ) (Θ : ℝ → (V.model G).Point Ω), IsMoving (V.model G) (fun q v => τ q v.1) C' (x ^ (-c)) d x D Θ ∧
      ∀ μ ∈ Icc 1 (exp (4 * x)), ∃ ν, |log ν| ≤ C' * x ∧ (V.model G).IsFibre (fun _ v => act v.1)
        ((V.model G).eta (fun _ v => act v.1) (y μ) 1 μ) (ε * √D) ν (Θ μ) := by
  obtain ⟨k, -, core⟩ := exists_areFibres
  have hc : (0 : ℝ) < ((72 * k + 27 : ℕ) : ℝ)⁻¹ := by positivity
  refine ⟨_, hc, fun C hC H hH ε hε => ?_⟩
  have more : 0 ≤ k * (C + 1) := by positivity
  refine ⟨C * 4 + k * (C + 1), by linarith, ?_⟩
  have small (f : ℝ → ℝ) {b : ℝ} (cont : Continuous f) (lt : f 0 < b) :=
    ((cont.tendsto 0).comp (tendsto_rpow_neg_atTop hc)).eventually_le_const lt
  filter_upwards [eventually_gt_atTop 0, eventually_weight_mem,
    small (b := 1) (· ^ 2) (by fun_prop) (by simp), small (b := 1) (fun u => k * (u ^ 2) ^ 12) (by fun_prop) (by simp),
    small (b := 1) (12 * H * ·) (by fun_prop) (by simp), small (b := 1) (C ^ 2 * 200 * ·) (by fun_prop) (by simp),
    small (b := ε) (40 * C * · ^ 2) (by fun_prop) (by simpa)] with x hx primes h₁ h₂ h₃ h₄ h₅
  intro Λ P G _ F _ _ _ V Q γ E W t S curve hγ Ω _ _ act τ D y m
  have root : x * (x ^ (-((72 * k + 27 : ℕ) : ℝ)⁻¹)) ^ (72 * k + 27) = 1 := by
    rw [rpow_neg hx.le, inv_pow, rpow_inv_natCast_pow hx.le (by omega), mul_inv_cancel₀ hx.ne']
  have hu := rpow_pos_of_pos hx (-((72 * k + 27 : ℕ) : ℝ)⁻¹)
  simp only [Function.comp_apply] at h₁ h₂ h₃ h₄ h₅
  generalize x ^ (-((72 * k + 27 : ℕ) : ℝ)⁻¹) = u at *
  have two := curve.two_le
  have e₁ : (u ^ 2) ^ 12 ≤ 1 := pow_le_one₀ (by positivity) h₁
  have θ₁ : ((u ^ 2) ^ 12) ^ k ≤ 1 := pow_le_one₀ (by positivity) e₁
  have large : 12 * H ≤ x * ((((u ^ 2) ^ 12) ^ k) ^ 3 * (u ^ 2) ^ 13) :=
    le_of_mul_le_mul_right (h₃.trans_eq (root.symm.trans (by ring))) hu
  have lower : 1 ≤ γ * H / (u ^ 2) ^ 12 := (one_le_div (by positivity)).2 (by nlinarith)
  have upper : γ * H / (u ^ 2) ^ 12 ≤ exp ((C + 1) * x) := by
    rw [add_one_mul, exp_add, mul_div_assoc]
    gcongr
    grw [θ₁, pow_le_pow_of_le_one (by positivity) h₁ (show 12 ≤ 13 by simp)] at large
    grw [div_le_iff₀ (by positivity), ← add_one_le_exp]
    linarith [show 0 < (u ^ 2) ^ 12 by positivity]
  have hN := one_le_pow₀ (n := k) lower
  obtain ⟨d, Θ, moving, fibre⟩ := m.exists_isMoving (η := u ^ 2) (θ' := u) (N := (γ * H / (u ^ 2) ^ 12) ^ k)
    (fun b hb => core curve _ (by positivity) h₂ hH (by positivity) (div_mul_cancel₀ _ (by positivity)).le)
    (by positivity) hC hH hx ⟨by positivity, h₁⟩ ⟨by positivity, θ₁⟩ large primes (by nlinarith) h₅
  refine ⟨d, Θ, { moving with norm_le := fun μ hμ => (moving.norm_le μ hμ).trans ?_ }, fun μ hμ => ⟨_, ?_, fibre μ hμ⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  · have one := one_le_mul_of_one_le_of_one_le hN hμ.1
    have := one_pos.trans_le hμ.1
    grw [log_inv, abs_neg, abs_of_nonneg (log_nonneg one), log_le_iff_le_exp (by positivity), upper, hμ.2,
      ← exp_nat_mul, ← exp_add, exp_le_exp]
    nlinarith

end FontaineMazurTheory.DeRham.Moving
