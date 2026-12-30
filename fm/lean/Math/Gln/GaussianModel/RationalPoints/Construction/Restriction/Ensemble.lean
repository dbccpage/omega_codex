import Gln.GaussianModel.RationalPoints.Construction.Restriction.Piece

noncomputable section
namespace GaussianFoundations.Points.Construction.Cut
open Filter Topology MeasureTheory Rules Probe Mixture
open scoped NNReal
variable {Z : Flow} {S : Zeros.Spectrum Z} {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {n : Form E} {P : Mixture E}

variable (n P) in
structure Choices where
  (ψ : Z → ℝ) (θ : ℝ) (c : ℝ≥0) (rest : E → Mixture E)
  posDef : n.PosDef
  divisor : S.Divisor ψ
  mass : mass ψ = 1
  comass : comass ψ = 1
  near (x) : n x = 1 → spread n ψ x ≤ 1 / 4
  share : θ ∈ Set.Ioc 0 1
  small : θ * ‖S.classOf ψ‖ ^ 2 ≤ 1 / 8
  pos : 0 < c
  agree {x} : n x = 1 → Agree (forms E) P (c • dirac (-x) + rest x)
  rest_le {x} : n x = 1 → (rest x).eval n ≤ P.eval n

def Choices.error (C : Choices n P) (I : ℝ) (Δ : E → E → ℝ) (x : E) : ℝ :=
  (C.c * Δ x (-x) + (C.rest x).eval (Δ x) + (2 * I + 2 * C.c * (C.rest x).eval (Δ (-x)) + C.c ^ 2 * Δ (-x) (-x)) / (C.c * C.θ)) / (C.c * C.θ)

def Restricted (R : ℝ) (H : E → ℝ → ℝ) (I : Mixture E → ℝ) (Δ : E → E → ℝ) : Prop := ∀ n P (C : Choices n P) x b, ∀ η > 0,
  ∃ H', Restricts n C.ψ R H' (C.error (I P) Δ · + η) ∧ ∫ a in -b..b, H x a ≤ (∫ a in -b..b, H' x a) + η

def Controls (var : E → ℝ) (I : Mixture E → ℝ) (Δ : E → E → ℝ) : Prop :=
  ∃ R H, Restricted R H I Δ ∧ ∀ x, Tendsto (fun b => 2 * (∫ a in -b..b, H x a) - R * b ^ 2) atTop (𝓝 (var x))

variable [FiniteDimensional ℝ E] [S.Growth]

theorem exists_choices (d : n.PosDef) (pos : P.Positive (forms E)) : Nonempty (Choices n P) := by
  obtain ⟨ψ, s, μ, ν, near⟩ := exists_near d (ε := 1 / 4) (by simp)
  obtain ⟨θ, p, small⟩ := exists_pos_mul_lt (a := 1 / 8) (by simp) (‖S.classOf ψ‖ ^ 2)
  obtain ⟨c, q, h⟩ := pos.uniform d
  choose! rest a l using h
  exact ⟨ψ, min θ 1, c, fun x => rest (-x), d, s, μ, ν, fun x e => (near x).trans (by simp [e]), by simpa, by grw [min_le_left]; linarith, q,
    fun e => a _ (by simp [e]), fun e => l _ (by simp [e])⟩

theorem exists_restricted_le (d : n.PosDef) (pos : P.Positive (forms E)) : ∃ K ≥ 0, ∀ {J : Type} [Fintype J] {w R : J → ℝ} {H I Δ : J → _} {ε : ℝ},
    0 ≤ w → (∀ j, Restricted (R j) (H j) (I j) (Δ j)) → 0 ≤ ε → ∑ j, w j * I j P ≤ ε → (∀ x v, ∑ j, w j * Δ j x v ≤ ε * n x * n v) →
      ∀ x, ∀ b ≥ 0, ∑ j, w j * (2 * (∫ a in -b..b, H j x a) - R j * b ^ 2) ≤ K * ε * n x ^ 2 := by
  obtain ⟨C⟩ := exists_choices d pos
  have ⟨_, _⟩ := And.intro C.share.1 (P.eval_nonneg d.nonneg)
  let K := (C.c + P.eval n + (2 + 2 * C.c * P.eval n + C.c ^ 2) / (C.c * C.θ)) / (C.c * C.θ)
  refine ⟨4 * K, by positivity, fun {J _ w R H I Δ ε} p h q instability disc x b l => le_of_forall_pos_le_add fun δ o => ?_⟩
  obtain ⟨η, o, small⟩ := exists_pos_mul_lt o ((∑ j, w j) * (2 + 4 * n x ^ 2))
  choose H' r near using fun j => h j n P C x b η o
  have := (Restricts.sum (s := .univ) C.divisor.nonneg d fun j _ => (r j).smul (p j)).integral_le' (e := K * ε + (∑ j, w j) * η) (integrable_spread n C.divisor) C.near
    (fun x e => ?_) x l
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [intervalIntegral.integral_finsetSum fun j _ => ((r j).mono x).intervalIntegrable.const_mul _] at this
    calc _ ≤ ∑ j, (2 * (∫ a in -b..b, w j * H' j x a) + 2 * η * w j - b ^ 2 * (w j * R j)) :=
          Finset.sum_le_sum fun j _ => by rw [intervalIntegral.integral_const_mul]; linarith [mul_le_mul_of_nonneg_left (near j) (p j)]
      _ ≤ _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  have sum : ∑ j, w j * C.error (I j P) (Δ j) x = C.error (∑ j, w j * I j P) (fun x v => ∑ j, w j * Δ j x v) x := by
    simp only [Choices.error, eval_fun_sum, eval_const_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have rest {y} (u : n y = 1) : (C.rest x).eval (fun v => ∑ j, w j * Δ j y v) ≤ ε * P.eval n := by
    grw [(C.rest x).eval_mono (disc y), eval_const_mul, u, mul_one, ← C.rest_le e]
  have e' := (n.apply_neg x).trans e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, sum, ← Finset.sum_mul]
  grw [Choices.error, rest e, rest e', disc, disc, instability, e, e']; apply le_of_eq; ring

theorem restriction (d : n.PosDef) (pos : P.Positive (forms E)) : ∃ K ≥ 0, ∀ {J : Type} [Fintype J] {w : J → ℝ} {var I Δ : J → _} {ε : ℝ},
    0 ≤ w → (∀ j, Controls (var j) (I j) (Δ j)) → 0 ≤ ε → ∑ j, w j * I j P ≤ ε → (∀ x v, ∑ j, w j * Δ j x v ≤ ε * n x * n v) →
      ∀ x, ∑ j, w j * var j x ≤ K * ε * n x ^ 2 := by
  obtain ⟨K, k, le⟩ := exists_restricted_le d pos
  refine ⟨K, k, fun p h q instability disc x => ?_⟩
  choose R H r t using h
  exact le_of_tendsto (tendsto_finsetSum _ fun j _ => (t j x).const_mul _) ((eventually_ge_atTop 0).mono (le p r q instability disc x))

def truncated (b s : ℝ) : ℝ := max (s + b) 0 ^ 2 - max (s - b) 0 ^ 2 - b ^ 2 - 2 * b * s

theorem truncated_mem {b : ℝ} (l : 0 ≤ b) (s) : truncated b s ∈ Set.Icc 0 (s ^ 2) := by
  unfold truncated
  rcases max_cases (s + b) 0 with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases max_cases (s - b) 0 with ⟨f, _⟩ | ⟨f, _⟩ <;> rw [e, f] <;> constructor <;> nlinarith [sq_nonneg s]

theorem tendsto_truncated (s : ℝ) : Tendsto (truncated · s) atTop (𝓝 (s ^ 2)) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop |s|).mono fun b l => by
    obtain ⟨_, _⟩ := abs_le.1 l
    dsimp only; rw [truncated, max_eq_left, max_eq_right] <;> linarith

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ}

theorem integral_truncated (i : Integrable (fun σ => σ) μ) (mean : ∫ σ, σ ∂μ = μ.real .univ * g) {b : ℝ} (l : 0 ≤ b) :
    Integrable (fun σ => truncated b (σ - g)) μ ∧ 2 * (∫ a in -b..b, ∫ σ, max (σ + (a - g)) 0 ∂μ) - μ.real .univ * b ^ 2 = ∫ σ, truncated b (σ - g) ∂μ := by
  have ramp (u : ℝ) : ∫ a in 0..u, max a 0 = max u 0 ^ 2 / 2 := by
    obtain p | p := le_total 0 u
    · rw [intervalIntegral.integral_congr (g := fun a => a) fun a m => max_eq_left (Set.uIcc_of_le p ▸ m).1]; simp [p]
    · rw [intervalIntegral.integral_congr (g := fun _ => 0) fun a m => max_eq_right (Set.uIcc_of_ge p ▸ m).2]; simp [p]
  have e (σ) : truncated b (σ - g) = 2 * (∫ a in .Ioc (-b) b, max (σ + (a - g)) 0) - (2 * b * σ + (b ^ 2 - 2 * b * g)) := by
    have k {u v : ℝ} := (continuous_id'.max (continuous_const (y := (0 : ℝ)))).intervalIntegrable (μ := volume) u v
    simp only [← intervalIntegral.integral_of_le (neg_le_self l), show ∀ a, σ + (a - g) = σ - g + a from fun _ => by ring]
    rw [intervalIntegral.integral_comp_add_left (max · 0), ← intervalIntegral.integral_interval_sub_left (a := 0) k k, ramp, ramp, truncated, ← sub_eq_add_neg]; ring
  have j : Integrable (Function.uncurry fun a σ => max (σ + (a - g)) 0) ((volume.restrict (.Ioc (-b) b)).prod μ) :=
    ((i.comp_snd _).add (Integrable.comp_fst (continuous_sub_right g).integrableOn_Ioc _)).pos_part
  have k := (i.const_mul (2 * b)).fun_add (integrable_const (b ^ 2 - 2 * b * g))
  have j' := j.integral_prod_right.const_mul 2
  simp only [Function.uncurry_apply_pair] at j'
  simp only [e, intervalIntegral.integral_of_le (neg_le_self l), integral_integral_swap j, integral_sub j' k, integral_add (i.const_mul _) (integrable_const _), integral_const_mul (μ := μ), mean, integral_const, smul_eq_mul]
  exact ⟨j'.sub k, by ring⟩

theorem memLp_of_truncated {K : ℝ} (h : ∀ b ≥ 0, Integrable (fun σ => truncated b (σ - g)) μ ∧ ∫ σ, truncated b (σ - g) ∂μ ≤ K) : MemLp (fun σ => σ) 2 μ := by
  suffices MemLp (· - g) 2 μ by simpa [Pi.add_def] using this.add (memLp_const g)
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).2 ?_⟩
  simp only [← fun σ => (ENNReal.tendsto_ofReal ((tendsto_truncated (σ - g)).comp tendsto_natCast_atTop_atTop)).liminf_eq]
  refine ((lintegral_liminf_le' fun b => (h _ b.cast_nonneg).1.aemeasurable.ennreal_ofReal).trans
    (liminf_le_of_frequently_le' (.of_forall fun b => ?_))).trans_lt (ENNReal.ofReal_lt_top (r := K))
  grw [← ofReal_integral_eq_lintegral_ofReal (h _ b.cast_nonneg).1 (.of_forall fun _ => (truncated_mem b.cast_nonneg _).1), (h _ b.cast_nonneg).2]

theorem tendsto_variance (h : MemLp (fun σ => σ) 2 μ) (g : ℝ) : Tendsto (fun b => ∫ σ, truncated b (σ - g) ∂μ) atTop (𝓝 (∫ σ, (σ - g) ^ 2 ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ => by unfold truncated; fun_prop)
    ((eventually_ge_atTop 0).mono fun _ l => .of_forall fun _ => (Real.norm_of_nonneg (truncated_mem l _).1).trans_le (truncated_mem l _).2)
    (h.sub (memLp_const g)).integrable_sq (.of_forall fun _ => tendsto_truncated _)

end GaussianFoundations.Points.Construction.Cut
