import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.PeriodFunctionRing
import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.AlmostPurity

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

variable {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra ℚ_[p] B]
  [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B] (𝒬 : Periods p B)

namespace InvAux

theorem translate {H W : Type} [Group H] [NormedAddCommGroup W] [IsUltrametricDist W] (N : Subgroup H) [Fintype (H ⧸ N)]
    (F : H → W) {η : ℝ} (pos : 0 ≤ η) (near : ∀ h, ∀ n ∈ N, ‖F (h * n) - F h‖ ≤ η) (g : H) :
    ‖∑ θ : H ⧸ N, F (g * θ.out) - ∑ θ : H ⧸ N, F θ.out‖ ≤ η := by
  rw [← Equiv.sum_comp (MulAction.toPerm g) (fun θ : H ⧸ N => F θ.out), ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos fun θ _ => ?_
  have hu : (g • θ).out⁻¹ * (g * θ.out) ∈ N := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  have := near (g • θ).out _ hu
  rwa [mul_inv_cancel_left] at this

theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

theorem q_lt : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

omit [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] in
theorem r_pos : 0 < 𝒬.r := q_pos.trans_le 𝒬.le_r

omit [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] in
theorem exists_c : ∃ c : ℝ, 1 < c ∧ c * 𝒬.r < 1 := by
  have h0 := r_pos 𝒬
  have h1 := 𝒬.r_lt
  refine ⟨2 / (1 + 𝒬.r), ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith

theorem root_bounds (n : ℕ) : 0 < ‖sharp p (rt n (pF p))‖ ∧ ‖sharp p (rt n (pF p))‖ < 1 := by
  have e : ‖sharp p (rt n (pF p))‖ ^ p ^ n = 𝐪 := by
    rw [← norm_pow, ← map_pow, root_pow₂]
    exact tiltNorm_pFlat
  have ne : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  constructor
  · refine (norm_nonneg _).lt_of_ne fun h => ?_
    rw [← h, zero_pow ne] at e
    exact q_pos.ne e
  · by_contra h
    have := one_le_pow₀ (n := p ^ n) (not_lt.1 h)
    rw [e] at this
    exact absurd q_lt (not_lt.2 this)

variable {𝒞 𝒬}

theorem act_const (σ : 𝒞.H) (b : B) : σ • algebraMap B (𝒞.Lam 𝒬) b = algebraMap B _ b := by
  have e : 𝒞.gal σ = 1 := σ.2.1
  have := Cover.act_const (𝒞 := 𝒞) (𝒬 := 𝒬) (σ : G) b
  rwa [e, one_smul] at this

theorem norm_act (σ : 𝒞.H) (m : 𝒞.Lam 𝒬) : ‖σ • m‖ = ‖m‖ := Cover.norm_act (σ : G) m

theorem const_mem (b : B) : algebraMap B (𝒞.Lam 𝒬) b ∈ 𝒞.LambdaInfinity 𝒬 :=
  (Algebra.adjoin B (Set.range (𝒞.Y 𝒬))).topologicalClosure.algebraMap_mem b

theorem Y_mem (n : ℕ) : 𝒞.Y 𝒬 n ∈ 𝒞.LambdaInfinity 𝒬 :=
  (Algebra.adjoin B (Set.range (𝒞.Y 𝒬))).le_topologicalClosure (Algebra.subset_adjoin ⟨n, rfl⟩)

theorem norm_const_mul {b : B} {m : 𝒞.Lam 𝒬} {s t : ℝ} (hb : ‖b‖ ≤ s) (hm : ‖m‖ ≤ t) :
    ‖algebraMap B (𝒞.Lam 𝒬) b * m‖ ≤ s * t := by
  refine (norm_mul_le _ _).trans ?_
  rw [Evaluation.norm_const]
  exact mul_le_mul hb hm (norm_nonneg _) ((norm_nonneg _).trans hb)

theorem lifts_pow {w : 𝒞.W} {f : A} (h : 𝒞.Lifts w f) (i : ℕ) : 𝒞.Lifts (w ^ i) (f ^ i) := by
  induction i with
  | zero =>
    have := 𝒞.lifts_const 1
    rw [map_one, map_one, map_one] at this
    rwa [pow_zero, pow_zero]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem near_lambdaInfinity {w : 𝒞.W} {f : A} (h : 𝒞.Lifts w f) (fixed : ∀ σ : 𝒞.H, σ • f = f) :
    ∃ l ∈ 𝒞.LambdaInfinity 𝒬, ‖(𝒞.eval 𝒬).w w - l‖ ≤ 𝒬.r := by
  have le : ‖f‖ ≤ 1 := by
    obtain ⟨f', rfl, -⟩ := h
    exact f'.2.2
  obtain ⟨n, P, hP, near⟩ := 𝒞.near f (fun g h1 h2 => fixed ⟨g, h1, h2⟩) 𝐪 q_pos
  choose x hx using fun i => exists_sharp_eq ((hP i).trans le)
  have l := Cover.Lifts.sum (Finset.range (P.natDegree + 1)) fun i _ =>
    (𝒞.lifts_const (WittVector.teichmuller p (x i))).mul (lifts_pow (𝒞.lifts_T n) i)
  refine ⟨_, ?_, h.norm_sub_le l ?_⟩
  · rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul, map_pow, Cover.w_const]
    exact mul_mem (const_mem _) (pow_mem (Y_mem n) i)
  · rw [Polynomial.aeval_eq_sum_range] at near
    simpa only [theta_teichmuller, hx, Algebra.smul_def] using near

theorem sum_act {N : Subgroup 𝒞.H} [Fintype (𝒞.H ⧸ N)] (v : B) (u : 𝒞.W) :
    ∑ᶠ θ : 𝒞.H ⧸ N, θ.out • (algebraMap B (𝒞.Lam 𝒬) v * (𝒞.eval 𝒬).w u)
      = algebraMap B _ v * (𝒞.eval 𝒬).w (∑ θ : 𝒞.H ⧸ N, WittVector.map (𝒞.tiltAction (θ.out : 𝒞.H)) u) := by
  rw [finsum_eq_sum_of_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [smul_mul', act_const, ← Cover.act_w]
  rfl

end InvAux

open InvAux

namespace Cover

variable {𝒞}

theorem IsLevel.exists_average {N : Subgroup 𝒞.H} (h : 𝒞.IsLevel N) {c : ℝ} (lt : 1 < c) : ∃ α : 𝒞.Lam 𝒬, ‖α‖ ≤ c ∧
    (∀ n ∈ N, ‖n • α - α‖ ≤ c * 𝒬.r) ∧ ‖∑ᶠ θ : 𝒞.H ⧸ N, θ.out • α - 1‖ ≤ c * 𝒬.r ∧
    ∀ w f, 𝒞.Lifts w f → (∀ n ∈ N, n • f = f) →
      ∃ l ∈ 𝒞.LambdaInfinity 𝒬, ‖∑ᶠ θ : 𝒞.H ⧸ N, θ.out • (α * (𝒞.eval 𝒬).w w) - l‖ ≤ c * 𝒬.r := by
  haveI := h.finite
  haveI : Finite (𝒞.H ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Fintype (𝒞.H ⧸ N) := Fintype.ofFinite _
  obtain ⟨k, v, hv, nv⟩ := 𝒬.inv_root c lt
  obtain ⟨b0, b1⟩ := root_bounds (p := p) k
  obtain ⟨a, na, fa, ta⟩ := h.exists_trace ((one_lt_inv₀ b0).2 b1)
  rw [finsum_eq_sum_of_fintype] at ta
  have lc := 𝒞.lifts_const (WittVector.teichmuller p (rt k (pF p)))
  rw [theta_teichmuller] at lc
  generalize sharp p (rt k (pF p)) = ϖ at b0 b1 na lc
  have lin : ∀ σ : 𝒞.H, σ • ϖ • a = ϖ • σ • a := fun σ => 𝒞.smul_smul_of_one σ.2.1 ϖ a
  have fg : ∀ n ∈ N, n • ϖ • a = ϖ • a := fun n hn => by rw [lin, fa n hn]
  have ng : ‖ϖ • a‖ ≤ 1 := by
    refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left na b0.le).trans (le_of_eq ?_))
    exact mul_inv_cancel₀ b0.ne'
  obtain ⟨u, hu⟩ := 𝒞.exists_lifts (f := ϖ • a) ⟨N, h, fg⟩ ng
  have zero : ∀ {f f' : A}, f = f' → ‖f - f'‖ ≤ 𝐪 := fun e => by
    rw [e, sub_self, norm_zero]; exact q_pos.le
  refine ⟨algebraMap B _ v * (𝒞.eval 𝒬).w u, ?_, fun n hn => ?_, ?_, fun w f hw hf => ?_⟩
  · exact (norm_const_mul nv (Evaluation.norm_w _ u)).trans (mul_one c).le
  · rw [smul_mul', InvAux.act_const, ← mul_sub]
    refine norm_const_mul nv ?_
    have := Lifts.norm_sub_le (𝒬 := 𝒬) (hu.smul (n : G)) hu (zero (fg n hn))
    rwa [← act_w] at this
  · have l := Lifts.sum (Finset.univ : Finset (𝒞.H ⧸ N)) fun θ _ => hu.smul ((θ.out : 𝒞.H) : G)
    have e : ∑ θ : 𝒞.H ⧸ N, θ.out • ϖ • a = algebraMap ℂ_[p] A ϖ := by
      simp only [lin]
      rw [← Finset.smul_sum, ta, Algebra.algebraMap_eq_smul_one]
    have := norm_const_mul nv (Lifts.norm_sub_le (𝒬 := 𝒬) l lc (zero e))
    rwa [mul_sub, w_const, ← map_mul, mul_comm v, hv, map_one, ← sum_act] at this
  · have l := Lifts.sum (Finset.univ : Finset (𝒞.H ⧸ N)) fun θ _ => (hu.mul hw).smul ((θ.out : 𝒞.H) : G)
    obtain ⟨m, hm, near⟩ := near_lambdaInfinity (𝒬 := 𝒬) l fun σ => by
      have := translate N (fun g : 𝒞.H => g • (ϖ • a * f)) le_rfl (fun g n hn => by
        rw [mul_smul, smul_mul' n, fg n hn, hf n hn, sub_self, norm_zero]) σ
      rw [norm_le_zero_iff, sub_eq_zero] at this
      simp only [mul_smul] at this
      rw [← Finset.smul_sum] at this
      exact this
    refine ⟨algebraMap B _ v * m, mul_mem (const_mem v) hm, ?_⟩
    rw [mul_assoc, ← map_mul, sum_act, ← mul_sub]
    exact norm_const_mul nv near

end Cover

namespace InvAux

variable {𝒞 𝒬}

theorem step {c : ℝ} (lt : 1 < c) {m : 𝒞.Lam 𝒬} (fixed : ∀ σ : 𝒞.H, σ • m = m) {s : ℝ} (hs : ‖m‖ < s) :
    ∃ l ∈ 𝒞.LambdaInfinity 𝒬, ‖m - l‖ ≤ c * 𝒬.r * s := by
  classical
  have s0 : 0 < s := (norm_nonneg _).trans_lt hs
  have r0 := r_pos 𝒬
  have c0 : 0 < c := by linarith
  obtain ⟨n, b, a, hb, near⟩ := (𝒞.eval 𝒬).exists_near m hs (mul_pos r0 s0)
  choose f fS _ fl using fun i => 𝒞.exists_lifted (a i)
  obtain ⟨N, hN, fix⟩ := 𝒞.exists_level_fixing (Finset.univ.image f) fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact fS i
  haveI := hN.finite
  haveI : Finite (𝒞.H ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Fintype (𝒞.H ⧸ N) := Fintype.ofFinite _
  obtain ⟨α, nα, -, tα, lα⟩ := hN.exists_average 𝒬 lt
  choose l hl nl using fun i => lα (a i) (f i) (fl i) fun σ hσ => fix σ hσ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  simp only [finsum_eq_sum_of_fintype] at tα nl
  simp only [Algebra.smul_def] at near
  refine ⟨∑ i, algebraMap B _ (b i) * l i, sum_mem fun i _ => mul_mem (const_mem _) (hl i), ?_⟩
  have e1 : ∑ θ : 𝒞.H ⧸ N, θ.out • (α * m) = (∑ θ : 𝒞.H ⧸ N, θ.out • α) * m := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun θ _ => by rw [smul_mul', fixed]
  have e2 : ∑ θ : 𝒞.H ⧸ N, θ.out • (α * ∑ i, algebraMap B (𝒞.Lam 𝒬) (b i) * (𝒞.eval 𝒬).w (a i))
      = ∑ i, algebraMap B (𝒞.Lam 𝒬) (b i) * ∑ θ : 𝒞.H ⧸ N, θ.out • (α * (𝒞.eval 𝒬).w (a i)) := by
    simp only [Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun θ _ => ?_
    rw [mul_left_comm, smul_mul', act_const]
  rw [← sub_add_sub_cancel _ (∑ θ : 𝒞.H ⧸ N, θ.out • (α * m)),
    ← sub_add_sub_cancel (∑ θ : 𝒞.H ⧸ N, θ.out • (α * m))
      (∑ θ : 𝒞.H ⧸ N, θ.out • (α * ∑ i, algebraMap B (𝒞.Lam 𝒬) (b i) * (𝒞.eval 𝒬).w (a i))) (∑ i, algebraMap B _ (b i) * l i)]
  refine MatAux.add_le ?_ (MatAux.add_le ?_ ?_)
  · rw [norm_sub_rev, e1, ← sub_one_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul tα hs.le (norm_nonneg _) (by positivity))
  · rw [← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun θ _ => ?_
    rw [← smul_sub, norm_act, ← mul_sub, mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul nα near (norm_nonneg _) c0.le)
  · rw [e2, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [← mul_sub, mul_comm _ s]
    exact norm_const_mul (hb i) (nl i)

end InvAux

namespace Cover

variable {𝒞}

variable {𝒬} in
theorem mem_lambdaInfinity {m : 𝒞.Lam 𝒬} (fixed : ∀ σ : 𝒞.H, σ • m = m) : m ∈ 𝒞.LambdaInfinity 𝒬 := by
  obtain ⟨c, lt, hc⟩ := exists_c 𝒬
  obtain ⟨k, k0, k1⟩ := exists_between hc
  have kp : 0 < k := (mul_pos (by linarith) (r_pos 𝒬)).trans k0
  have s0 : 0 < ‖m‖ + 1 := by positivity
  have key : ∀ j : ℕ, ∃ l ∈ 𝒞.LambdaInfinity 𝒬, ‖m - l‖ < k ^ j * (‖m‖ + 1) := by
    intro j
    induction j with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨l, hl, nl⟩ := ih
      obtain ⟨l', hl', nl'⟩ := step lt (m := m - l) (fun σ => by rw [smul_sub, fixed, act_eq_of_mem hl]) nl
      refine ⟨l + l', add_mem hl hl', ?_⟩
      rw [← sub_sub, pow_succ', mul_assoc]
      exact nl'.trans_lt (mul_lt_mul_of_pos_right k0 (by positivity))
  refine (isClosed_gen (B := B) (Set.range (𝒞.Y 𝒬))).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos pos s0) k1
  obtain ⟨l, hl, nl⟩ := key j
  refine ⟨l, hl, ?_⟩
  rw [dist_eq_norm]
  exact nl.trans ((lt_div_iff₀ s0).1 hj)

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
