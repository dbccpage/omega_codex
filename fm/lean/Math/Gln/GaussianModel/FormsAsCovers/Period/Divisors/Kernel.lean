import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Blaschke
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

namespace FormsAsCovers.Period.Delay

open GaussianFoundations GaussianFoundations.Zeros FormsAsCovers.Powers.Bands Filter Topology MeasureTheory Real
open Complex (I)
open scoped ContDiff FourierTransform SchwartzMap

noncomputable section

variable {Z : GaussianFoundations.Flow} {A : Z → ℝ} {μ : Kernel} {r ε K : ℝ}

def act : Kernel →ₐ[ℝ] Module.End ℝ (Z → ℝ) := AddMonoidAlgebra.lift ℝ _ ℝ ⟨⟨fun x => slide x.toAdd, by ext; simp [slide_apply]⟩, fun x y => by
  ext A z
  simp only [Module.End.mul_apply, slide_apply, toAdd_mul, neg_add, add_div, exp_add, Z.real_add, mul_assoc]⟩

@[simp] theorem act_single (x c) : act (.single x c) A = c • slide x A := by simp [act]

theorem act_mem (a : A ∈ flowTestFunctions Z) (μ) : act μ A ∈ flowTestFunctions Z := by
  induction μ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ x y => simpa using add_mem x y
  | single x c => simpa using Submodule.smul_mem _ c (slide_mem a x)

theorem hat_act (a : A ∈ flowTestFunctions Z) (σ : URep Z) (t : ℝ) (μ) : σ.hat (1 / 2 + t * I) (act μ A) = laplace (-(t * I)) μ • σ.hat (1 / 2 + t * I) A := by
  have one (x c) : σ.hat (1 / 2 + t * I) (act (.single x c) A) = laplace (-(t * I)) (.single x c) • σ.hat (1 / 2 + t * I) A := by
    rw [act_single, σ.hat_smul, hat_slide a, laplace_single, mul_smul, show -(-(t * I) * x) = (t * x : ℝ) * I by push_cast; ring]; rfl
  induction μ using AddMonoidAlgebra.induction_linear with
  | zero => simpa only [AddMonoidAlgebra.single_zero] using one 0 0
  | add _ _ x y => rw [map_add, LinearMap.add_apply, σ.hat_add _ (flowTestFunctions.isBdd (act_mem a _)) (flowTestFunctions.isBdd (act_mem a _)), x, y, map_add, add_smul]
  | single x c => exact one x c

def Starts (r : ℝ) (A : Z → ℝ) : Prop := ∀ z, Z.pos z < r → A z = 0

theorem Starts.act (h : Starts r A) (m : μ ∈ delays) : Starts r (act μ A) := by
  induction m using Algebra.adjoin_induction generalizing A with
  | mem _ m => obtain ⟨x, p, c, rfl⟩ := m; exact fun z l => by simp [slide_apply, h (z * Z.real (-x)) (by simp; linarith)]
  | algebraMap c => exact fun z l => by rw [AlgHom.commutes]; simp [h z l]
  | add _ _ _ _ x y => exact fun z l => by simp [x h z l, y h z l]
  | mul _ _ _ _ x y => simpa using x (y h)

theorem exists_fourier {g : ℝ → ℝ} (d : ContDiff ℝ ∞ g) (k : HasCompactSupport g) : ∃ G : 𝓢(ℝ, ℂ), ∀ ξ : ℝ,
    ∫ t : ℝ, Complex.exp ((2 * π * t * ξ : ℝ) * I) * G t = g ξ := by
  let f : 𝓢(ℝ, ℂ) := (k.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp d)
  refine ⟨𝓕 f, fun ξ => .trans ?_ (show (𝓕⁻ (𝓕 f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) ξ = f ξ by simp)⟩
  rw [SchwartzMap.fourierInv_coe, fourierInv_eq']
  congr 1; ext t; congr 3; simp; ring

theorem exists_bound (a : A ∈ flowTestFunctions Z) (c : ℝ) : ∃ M, ∀ μ ε, (∀ t : ℝ, ‖laplace (c + t * I) μ‖ ≤ ε * (1 + t ^ 2)) → Bound c (ε * M) (act μ A) := by
  induction a using flowTestFunctions.induction with
  | add A B _ _ a b =>
    obtain ⟨M, a⟩ := a; obtain ⟨M', b⟩ := b
    exact ⟨M + M', fun μ ε l => by rw [map_add, mul_add]; exact (a μ ε l).add (b μ ε l)⟩
  | gen φ p d k m =>
    obtain ⟨G, inv⟩ := exists_fourier (g := fun ξ => φ ξ * exp ((1 / 2 - c) * ξ)) (d.mul (by fun_prop)) k.mul_right
    obtain ⟨Q, q⟩ := Z.isCompact_ker.exists_bound_of_continuousOn (polys.continuous m).continuousOn
    have int : Integrable fun t : ℝ => (1 + (2 * π * t) ^ 2) * ‖G t‖ :=
      (G.integrable.norm.add ((G.integrable_pow_mul volume 2).const_mul ((2 * π) ^ 2))).congr (.of_forall fun t => by simp; ring)
    refine ⟨Q * ∫ t : ℝ, (1 + (2 * π * t) ^ 2) * ‖G t‖, fun μ ε l z => ?_⟩
    replace q : |(p z).re| ≤ Q := (Complex.abs_re_le_norm _).trans (by simpa only [Z.phase_apply, polys.real_mul m] using q _ (Z.pos_phase z))
    have key (μ) : Integrable (fun t : ℝ => laplace (c + (2 * π * t : ℝ) * I) μ * (.exp ((2 * π * t * Z.pos z : ℝ) * I) * G t)) ∧
        (act μ (fun z => φ (Z.pos z) * (p z).re) z : ℂ) = (exp ((c - 1 / 2) * Z.pos z) * (p z).re : ℝ) *
          ∫ t : ℝ, laplace (c + (2 * π * t : ℝ) * I) μ * (.exp ((2 * π * t * Z.pos z : ℝ) * I) * G t) := by
      induction μ using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ x y =>
        simp only [map_add, add_mul (laplace _ _), LinearMap.add_apply, Pi.add_apply]
        exact ⟨x.1.add y.1, by rw [integral_add x.1 y.1, Complex.ofReal_add, x.2, y.2, mul_add]⟩
      | single x b =>
        have e (t : ℝ) : laplace (c + (2 * π * t : ℝ) * I) (.single x b) * (.exp ((2 * π * t * Z.pos z : ℝ) * I) * G t) =
            (b * exp (-(c * x)) : ℝ) * (.exp ((2 * π * t * (Z.pos z - x) : ℝ) * I) * G t) := by
          rw [laplace_single, Complex.ofReal_mul b, Complex.ofReal_exp, mul_assoc (b : ℂ), mul_assoc (b : ℂ), ← mul_assoc _ _ (G t), ← mul_assoc (Complex.exp _) _ (G t),
            ← Complex.exp_add, ← Complex.exp_add]
          congr 3; push_cast; ring
        simp only [e, integral_const_mul, inv]
        refine ⟨(G.integrable.bdd_mul (c := 1) (by fun_prop) (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)).const_mul _, ?_⟩
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj, act_single, Pi.smul_apply, slide_apply, ← Z.real_comm, polys.real_mul m,
          show Z.pos (Z.real (-x) * z) = Z.pos z - x by simp; ring,
          show -x / 2 = (c - 1 / 2) * Z.pos z + -(c * x) + (1 / 2 - c) * (Z.pos z - x) by ring, exp_add, exp_add, smul_eq_mul]
        ring
    have le := norm_integral_le_of_norm_le (f := fun t : ℝ => laplace (c + (2 * π * t : ℝ) * I) μ * (.exp ((2 * π * t * Z.pos z : ℝ) * I) * G t)) (int.const_mul ε)
      (.of_forall fun t => by grw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, l, mul_assoc])
    have := (abs_nonneg _).trans q
    grw [← norm_eq_abs, ← Complex.norm_real, (key μ).2, norm_mul, Complex.norm_real, norm_eq_abs, abs_mul, q, le, integral_const_mul, abs_exp]
    exact le_of_eq (by ring)

theorem exists_norm_le (μ : Kernel) (c : ℝ) : ∃ C, ∀ t : ℝ, ‖laplace (c + t * I) μ‖ ≤ C := by
  induction μ using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ x y => obtain ⟨⟨a, x⟩, b, y⟩ := And.intro x y; exact ⟨a + b, fun t => by grw [map_add, norm_add_le, x, y]⟩
  | single x b => exact ⟨|b| * exp (-(c * x)), by simp [Complex.norm_exp]⟩

theorem exists_notch (s : Finset ℝ) : ∀ ε > 0, ∃ ν ∈ delays, (∀ t ∈ s, laplace (-(t * I)) ν = 0) ∧ ∀ t : ℝ, ‖laplace ((1 / 4 : ℝ) + t * I) ν - 1‖ ≤ ε := by
  refine s.induction (fun ε e => ⟨1, one_mem _, by simp, by simp [e.le]⟩) fun γ s _ h ε e => ?_
  obtain ⟨ν, m, zero, near⟩ := h _ (half_pos e)
  obtain ⟨C, le⟩ := exists_norm_le ν (1 / 4)
  obtain ⟨x, pos, one⟩ : ∃ x > (0 : ℝ), Complex.exp ((γ * x : ℝ) * I) = 1 := by
    obtain l | rfl | l := lt_trichotomy γ 0
    · exact ⟨-(2 * π) / γ, div_pos_of_neg_of_neg (by simp [pi_pos]) l, by rw [mul_div_cancel₀ _ l.ne]; simp [Complex.exp_neg]⟩
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨2 * π / γ, by positivity, by rw [mul_div_cancel₀ _ l.ne']; simp⟩
  obtain ⟨n, small⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-(1 / 4 * x))).le (by simpa)).const_mul C).eventually_le_const (u := ε / 2) (by simpa)).exists
  refine ⟨ν * (1 - .single x 1 ^ n), mul_mem m (sub_mem (one_mem _) (pow_mem (Algebra.subset_adjoin (by exact ⟨x, pos.le, 1, rfl⟩)) n)),
    (Finset.forall_mem_insert ..).2 ⟨?_, fun t m => by simp [zero t m]⟩, fun t => ?_⟩ <;> rw [map_mul, map_sub, map_pow, map_one]
  · rw [laplace_single, show -(-(γ * I) * x) = (γ * x : ℝ) * I by push_cast; ring, one]; simp
  have : ‖laplace ((1 / 4 : ℝ) + t * I) (.single x 1)‖ = exp (-(1 / 4 * x)) := by simp [Complex.norm_exp]
  grw [mul_one_sub, sub_right_comm, norm_sub_le, near, norm_mul, le, norm_pow, this, small, add_halves]

theorem exists_product (k : 1 ≤ K) (e : 0 < ε) : ∃ δ > 0, ∀ (s : Finset ℝ) (h : ℕ → ℝ), Summable (h · ^ 2) → ∑' n, h n ^ 2 ≤ δ → ∃ κ : ℕ → Kernel, (∀ n, κ n ∈ delays) ∧
    (∀ t : ℝ, (t ∈ s ∨ ∃ n, cos (t * h n) = 0) → ∀ᶠ n in atTop, laplace (-(t * I)) (κ n) = 0) ∧
    (∀ n (t : ℝ), ‖laplace ((1 / 4 : ℝ) + t * I) (κ n - 1)‖ ≤ ε * (1 + t ^ 2)) ∧ ∀ c ≥ -K, ∃ C D, ∀ n (t : ℝ),
      ‖laplace ((c : ℝ) + t * I) (κ n)‖ ≤ C ∧ ‖laplace (c + t * I) (κ (n + 1) - κ n)‖ ≤ h n ^ 2 * D * (1 + t ^ 2) := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) (42 + 8 * K ^ 2 + 40 * (1 / 4 + K) ^ 2)
  refine ⟨min δ ((1 / 2 / K) ^ 2), by positivity, fun s h sum le => ?_⟩
  choose μ m zero near using fun n => exists_factor (K := K) (h := h n) (by positivity) <| (le_div_iff₀' (by positivity)).1 <|
    abs_le_of_sq_le_sq ((sum.le_tsum n fun _ _ => sq_nonneg _).trans (le_min_iff.1 le).2) (by positivity)
  replace near (n) {c} (l : c ≥ -K) (t : ℝ) : ‖laplace (c + t * I) (μ n)‖ ≤ 1 ∧
      ‖laplace (c + t * I) (μ n) - 1‖ ≤ h n ^ 2 * ((42 + 8 * K ^ 2 + 40 * (c + K) ^ 2) * (1 + t ^ 2)) :=
    (near n _ (by simpa)).imp_right (·.trans (mul_le_mul_of_nonneg_left (by
      simp [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg t, sq_nonneg (K * t), sq_nonneg ((c + K) * t)]) (sq_nonneg _)))
  obtain ⟨ν, late, low, close⟩ := exists_notch s _ (half_pos e)
  refine ⟨fun n => ν * ∏ j ∈ .range n, μ j, fun n => mul_mem late (prod_mem fun j _ => m j), ?_, fun n t => ?_, fun c l => ?_⟩
  · rintro t (z | ⟨j, z⟩)
    · simp [low t z]
    · exact (eventually_gt_atTop j).mono fun n l => by rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_range.2 l) (zero j t z), mul_zero]
  · have : ‖laplace ((1 / 4 : ℝ) + t * I) (ν * ∏ j ∈ .range n, μ j) - 1‖ ≤
        ε / 2 + (∑ j ∈ .range n, h j ^ 2) * ((42 + 8 * K ^ 2 + 40 * (1 / 4 + K) ^ 2) * (1 + t ^ 2)) := by
      induction n with
      | zero => simpa using close t
      | succ n i =>
        have b := near n (c := 1 / 4) (by linarith) t
        rw [Finset.prod_range_succ, ← mul_assoc, map_mul, show ∀ x y : ℂ, x * y - 1 = (x - 1) * y + (y - 1) by intros; ring, Finset.sum_range_succ]
        grw [norm_add_le, norm_mul, b.1, b.2, i]; linarith
    grw [map_sub, map_one, this, sum.sum_le_tsum _ fun _ _ => sq_nonneg _, le, min_le_left, ← mul_assoc, mul_comm δ, small]
    nlinarith [sq_nonneg t]
  obtain ⟨C, b⟩ := exists_norm_le ν c
  replace b (n) (t : ℝ) : ‖laplace (c + t * I) (ν * ∏ j ∈ .range n, μ j)‖ ≤ C := by
    grw [map_mul, map_prod, norm_mul, norm_prod, Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => (near j l t).1, mul_one, b]
  refine ⟨C, C * (42 + 8 * K ^ 2 + 40 * (c + K) ^ 2), fun n t => ⟨b n t, ?_⟩⟩
  dsimp only
  grw [Finset.prod_range_succ, ← mul_assoc ν, ← mul_sub_one, map_mul, norm_mul, map_sub, map_one, (near n l t).2, b]
  exact le_of_eq (by ring)

end

end FormsAsCovers.Period.Delay
