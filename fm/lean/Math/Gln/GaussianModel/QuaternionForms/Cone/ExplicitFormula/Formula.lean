import Gln.GaussianModel.QuaternionForms.Cone.Defs
import Gln.GaussianModel.Foundations.RiemannHypothesisAndCodes
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.RiemannHypothesisConsequences

noncomputable section
namespace QuaternionForms.Cone
open GaussianFoundations Zeros Zeta Filter Topology Set MeasureTheory Metric ComplexConjugate
open Complex (I)
open scoped ContDiff Pointwise Matrix.Norms.Frobenius
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {B C : Z → ℝ}

instance riemann : Riemann := Zeros.riemann GaussianFoundations.Main.riemann

theorem IsCrossing.full (h : IsCrossing κ S) : Full κ := let ⟨_, c, g⟩ := h.energy; IsFull.out c g

section
variable (h : 𝓔.Crosses κ) (G : S.Gives 𝓔)
include h

theorem integrable_off {E : Type*} [NormedAddCommGroup E] {f : Z → E} (k : Continuous f) (c : HasCompactSupport f) (p : 1 ∉ tsupport f) :
    Integrable f κ := (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 <|
  k.continuousOn.integrableOn_of_subset_isCompact c (isClosed_tsupport f).measurableSet le_rfl (h.finite c p).ne

include G

theorem hasSum_cross (b : 𝓔.Tame B) (c : 𝓔.Tame C) (d : 1 ∉ tsupport B * tsupport C) :
    HasSum (S.terms fun χ t => (trace χ t (conv B C)).re) (mass B * mass C + comass B * comass C - ∫ z, conv B C z ∂κ) := by
  have f := (𝓔.transpose b.fin).1
  have := polar h ⟨f, continuous_transpose b.2⟩ c (disjoint_left.2 fun z u v => d ⟨z⁻¹, by rwa [tsupport_transpose] at u, z, v, by simp⟩)
  rw [transpose_transpose, mass_transpose, comass_transpose] at this
  rw [← this]
  convert (((G.hasSum (𝓔.add f c.fin).1).sub (G.hasSum f)).sub (G.hasSum c.fin)).div_const 2 using 1
  · ext π
    by_cases z : S.m π.1 π.2 = 0
    · simp [Spectrum.terms, z]
    · rw [Irr.normSq_add (S.irr z) _ (Formula.bdd b).transpose (Formula.bdd c), transpose_transpose, Spectrum.terms]; ring
  · ring

omit h in
theorem exists_tame (t : C ∈ flowTestFunctions Z) (r : 1 ∉ tsupport C) : ∃ A, 𝓔.Tame A ∧ 𝓔.Tame (C + A) ∧ 1 ∉ tsupport A := by
  have c := flowTestFunctions.isBdd t
  obtain ⟨A, a, o, l⟩ : ∃ A, 𝓔.Tame A ∧ 1 ∉ tsupport A ∧ ∀ z ∈ tsupport C, -C z ≤ A z := by
    refine c.compact.induction_on (p := fun s => ∃ A, 𝓔.Tame A ∧ 1 ∉ tsupport A ∧ ∀ z ∈ s, -C z ≤ A z)
      ⟨0, ⟨(G.of_test (zero_mem _) le_rfl).1, continuous_const⟩, by simp, by simp⟩ (fun _ _ s ⟨A, a, o, l⟩ => ⟨A, a, o, fun z m => l z (s m)⟩)
      (fun _ _ ⟨A, a, o, l⟩ ⟨B, b, p, k⟩ => ⟨A + B, ⟨(𝓔.add a.1 b.1).1, a.2.add b.2⟩, fun m => (tsupport_add A B m).elim o p, fun z m =>
        m.elim (fun m => le_add_of_le_of_nonneg (l z m) ((𝓔.profile b.1).nonneg z)) fun m => le_add_of_nonneg_of_le ((𝓔.profile a.1).nonneg z) (k z m)⟩)
      fun z m => ?_
    obtain ⟨A, a, k, p, s⟩ := 𝓔.bump (compl_singleton_mem_nhds (x := z⁻¹) (y := 1) (by rintro e; simp_all))
    refine ⟨{x | -C x < (((|C z| + 1) / A 1) • shift z A) x}, nhdsWithin_le_nhds ((isOpen_lt (flowTestFunctions.continuous t).neg (by fun_prop)).mem_nhds ?_), ((|C z| + 1) / A 1) • shift z A,
      ⟨(𝓔.smul (𝓔.shift z a).1 (by positivity)).1, by fun_prop⟩, fun m => ?_, fun _ l => l.out.le⟩
    · simp [shift, p.ne']; linarith [neg_le_abs (C z)]
    · simpa using s ((tsupport_shift ..).le (tsupport_smul_subset_right (fun _ => (|C z| + 1) / A 1) (shift z A) m))
  refine ⟨A, a, ?_, o⟩
  have k := (flowTestFunctions.continuous t).add a.2
  have b := Formula.bdd a
  refine ⟨G.fin (.of_continuous k (c.add b).compact fun z => ?_) ((((S.hasSum_traceSq t).summable.add (G.hasSum a.1).summable).mul_left 2).of_norm_bounded
    fun π => ?_), k⟩
  · by_cases m : z ∈ tsupport C
    · exact neg_le_iff_add_nonneg'.1 (l z m)
    · simpa [image_eq_zero_of_notMem_tsupport m] using (𝓔.profile a.1).nonneg z
  refine (S.norm_terms_le (f := (normSq · · (C + A))) (g := fun χ t => 2 * (normSq χ t C + normSq χ t A)) (fun χ i t => ?_) π).trans_eq
    (by simp only [Spectrum.terms]; ring)
  rw [abs_of_nonneg (Irr.normSq_nonneg i t (c.add b))]
  refine (Real.sqrt_le_iff.1 (Irr.sqrt_normSq_add_le i t c b)).2.trans (add_sq_le.trans_eq ?_)
  rw [Real.sq_sqrt (Irr.normSq_nonneg i t c), Real.sq_sqrt (Irr.normSq_nonneg i t b)]

end

theorem IsCrossing.explicit (h : IsCrossing κ S) (t : C ∈ flowTestFunctions Z) (r : 1 ∉ tsupport C) :
    2 * S.τ C = Zeros.mass C + Zeros.comass C - ∫ z, C z ∂κ := by
  obtain ⟨𝓔, h, G⟩ := h.energy
  have c := flowTestFunctions.isBdd t
  obtain ⟨A, a, a', o⟩ := exists_tame G t r
  obtain ⟨δ, δ₀, far⟩ := Metric.mem_nhds_iff.1 (((isClosed_tsupport C).union (isClosed_tsupport A)).compl_mem_nhds (x := 1) (by simp [r, o]))
  choose β mollifierFilter small using fun k : ℕ => Formula.exists_mollifierFilter 𝓔 (lt_min (half_pos δ₀) k.one_div_pos_of_nat)
  have b (k) := Formula.bdd (mollifierFilter k).tame
  have near (k) : tsupport (β k) ⊆ closedBall 1 (δ / 2) :=
    closure_minimal (fun z m => (small k m).out.le.trans (min_le_left _ _)) isClosed_closedBall
  have off {s t} (u : s ⊆ closedBall 1 (δ / 2)) (v : t ⊆ tsupport C ∪ tsupport A) : 1 ∉ s * t := by
    rintro ⟨y, m, z, n, e⟩
    obtain rfl := inv_eq_of_mul_eq_one_right e
    exact far (by rw [mem_ball, ← dist_inv_inv]; simpa using (u m).out.trans_lt (half_lt_self δ₀)) (v n)
  have apart := off le_rfl subset_union_left
  have lim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Z → E} (c : Continuous f) :
      Tendsto (fun k => ∫ z, β k z • f z) atTop (𝓝 (f 1)) := by
    have : Tendsto β atTop (Formula.mollifierFilter 𝓔) := tendsto_inf.2 ⟨tendsto_comap_iff.2 (nhds_basis_ball.smallSets.tendsto_right_iff.2 fun ε p =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun k l => (small k).trans (ball_subset_ball (min_le_of_right_le l))),
      tendsto_principal.2 (.of_forall mollifierFilter)⟩
    simpa [Function.comp_def, smul_smul, mul_comm (Formula.half _)] using (Formula.tendsto_mollifierFilter 𝓔 (Formula.continuous_half_inv.smul c)).comp this
  have T₀ : Tendsto (fun k => mass (β k)) atTop (𝓝 1) := by simpa [mass] using lim (continuous_const (y := (1 : ℝ)))
  have T₁ : Tendsto (fun k => comass (β k)) atTop (𝓝 1) := by simpa [comass, mul_comm] using lim Z.continuous_exp
  have k := flowTestFunctions.continuous t
  have T₂ : Tendsto (fun k => ∫ z, conv (β k) C z ∂κ) atTop (𝓝 (∫ z, C z ∂κ)) := by
    obtain ⟨M, le⟩ := c.bdd
    have K := (isCompact_closedBall 1 (δ / 2)).mul c.compact
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun k => (continuous_conv (b k) c).aestronglyMeasurable)
      ((T₀.eventually_le_const one_lt_two).mono fun k l => .of_forall fun z => le_indicator_apply (fun _ => ?_) fun m => ?_)
      ((integrableOn_const (C := 2 * M) (h.finite K apart).ne).integrable_indicator K.measurableSet) (.of_forall fun z => ?_)
    · refine (abs_conv_le (b k).integrable le z).trans (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (le 1)))
      simpa only [fun z => abs_of_nonneg (a := β k z) ((𝓔.profile (mollifierFilter k).tame.fin).nonneg z), mass] using l
    · exact norm_le_zero_iff.2 (image_eq_zero_of_notMem_tsupport fun n => m (mul_subset_mul_right (near k) (tsupport_conv (b k) c n)))
    · simpa [conv_apply'] using lim (f := fun y => C (y⁻¹ * z)) (by fun_prop)
  have e (σ : URep Z) (t k) := (σ.trace_eq t ((b k).conv c)).trans (congrArg _ (σ.hat_conv _ (b k) c))
  have T := S.tendsto_terms (f := fun k χ t => (trace χ t (conv (β k) C)).re) (g := fun χ t => (trace χ t C).re) (F := atTop)
    ⟨(flowTestFunctions.finite t).imp fun F z σ i m k t => by simp [e, z σ i m], fun σ => by
      obtain ⟨D, le⟩ := flowTestFunctions.hat_decay t σ 1
      refine ⟨‖(1 : Matrix σ.ι σ.ι ℂ)‖ * D, fun k t => ?_⟩
      grw [Complex.abs_re_le_norm, e, ← one_mul (_ * σ.hat _ C), norm_trace_mul_le, σ.norm_hat_mul_le t (b k), (mollifierFilter k).one, ← le t]
      exact le_of_eq (by ring)⟩ fun χ t m => by
    obtain ⟨σ, -, rfl⟩ := S.irr m
    have := lim (f := fun z => Complex.exp ((1 / 2 + t * I) * Z.pos z) • σ.hom z) (.fun_smul (by fun_prop) σ.continuous)
    simp only [e, σ.trace_eq t c, σ.hat_eq_integral _ (b _)]
    replace := (Continuous.tendsto (f := fun M : Matrix σ.ι σ.ι ℂ => (M * σ.hat (1 / 2 + t * I) C).trace.re) (by fun_prop) _).comp this
    simp only [Z.pos_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, map_one, one_smul, one_mul] at this
    exact this
  have := tendsto_nhds_unique (T.congr fun n => ?_) (((T₀.mul_const (mass C)).add (T₁.mul_const (comass C))).sub T₂)
  · rw [S.τ_eq, this]; ring
  have w := Formula.bdd a
  have u := (hasSum_cross h G (mollifierFilter n).tame a' (off (near n) (tsupport_add _ _))).sub (hasSum_cross h G (mollifierFilter n).tame a (off (near n) subset_union_right))
  have i {X} (x : IsBdd X) (s : tsupport X ⊆ tsupport C ∪ tsupport A) :=
    integrable_off h (continuous_conv (b n) x) ((b n).conv x).compact fun m => off (near n) s (tsupport_conv (b n) x m)
  rw [conv_add (b n) c w, mass_add c w, comass_add c w, integral_add' (i c subset_union_left) (i w subset_union_right)] at u
  refine (u.congr_fun fun π => ?_).tsum_eq.trans (by ring)
  by_cases z : S.m π.1 π.2 = 0
  · simp [Spectrum.terms, z]
  · simp [Spectrum.terms, Irr.trace_add (S.irr z) _ ((b n).conv c) ((b n).conv w), mul_add]

end QuaternionForms.Cone
