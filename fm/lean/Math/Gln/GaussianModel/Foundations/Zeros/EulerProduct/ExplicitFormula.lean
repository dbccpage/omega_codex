import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Polarization
import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.Mollifiers
import Gln.GaussianModel.Foundations.Zeros.Margin.PositiveTrace

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set MeasureTheory Metric ComplexConjugate
open Complex (I)
open scoped ContDiff Pointwise Matrix.Norms.Frobenius
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {C : Z → ℝ} {φ : ℝ → ℝ} {χ : Z → ℂ}

theorem exists_cutoff {K U : Set ℝ} (c : IsCompact K) (o : IsOpen U) (s : K ⊆ U) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ (∀ ξ, φ ξ ∈ Icc 0 1) ∧ ∀ ξ ∈ K, φ ξ = 1 := by
  obtain ⟨V, o, s, u, k⟩ := exists_open_between_and_isCompact_closure c o s
  obtain ⟨φ, d, r, rfl, e⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) o c.isClosed s
  exact ⟨φ, d, k, u, range_subset_iff.1 r, fun ξ => (e ξ).1⟩

theorem tsupport_pos {E : Type*} [Zero E] (φ : ℝ → E) : tsupport (fun z => φ (Z.pos z)) ⊆ Z.pos ⁻¹' tsupport φ :=
  tsupport_comp_subset_preimage φ Z.continuous_pos

variable (h : 𝓔.Crosses κ) (G : S.Gives 𝓔)
include h

theorem integrable_crosses {E : Type*} [NormedAddCommGroup E] {f : Z → E} (k : Continuous f) (c : HasCompactSupport f)
    (p : tsupport f ⊆ Z.pos ⁻¹' Ioi 0) : Integrable f κ := (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 <|
  k.continuousOn.integrableOn_of_subset_isCompact c (isClosed_tsupport f).measurableSet le_rfl (h.finite c fun m => by simpa using p m).ne

include G

theorem explicit_nonneg (t : C ∈ flowTestFunctions Z) (p : 0 ≤ C) (r : tsupport C ⊆ Z.pos ⁻¹' Ioi 0) : 2 * S.τ C = mass C + comass C - ∫ z, C z ∂κ := by
  have c := flowTestFunctions.isBdd t
  obtain ⟨δ, δ₀, far⟩ := c.compact.exists_forall_le' Z.continuous_pos.continuousOn r
  choose β mollifierFilter small using fun k : ℕ => Formula.exists_mollifierFilter 𝓔 (lt_min (half_pos δ₀) k.one_div_pos_of_nat)
  have b (k) := Formula.bdd (mollifierFilter k).tame
  have near (k) : tsupport (β k) ⊆ closedBall 1 (δ / 2) :=
    closure_minimal (fun z m => (small k m).out.le.trans (min_le_left _ _)) isClosed_closedBall
  have apart : 1 ∉ closedBall 1 (δ / 2) * tsupport C := by
    rintro ⟨y, m, z, n, e⟩
    have := congrArg Z.pos e
    linarith [(abs_le.1 ((Z.abs_pos_sub_le y 1).trans m)).1, far z n, Z.pos_mul y z]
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
  have f := (𝓔.transpose (mollifierFilter n).tame.fin).1
  have g := (G.of_test t p).1
  have := polar h ⟨f, continuous_transpose (mollifierFilter n).tame.2⟩ ⟨g, k⟩ (disjoint_left.2 fun z u v =>
    apart ⟨z⁻¹, near n (by rwa [tsupport_transpose] at u), z, v, by simp⟩)
  rw [transpose_transpose, mass_transpose, comass_transpose] at this
  rw [← this, ((((G.hasSum (𝓔.add f g).1).sub (G.hasSum f)).sub (G.hasSum g)).div_const 2 |>.congr_fun fun π => ?_).tsum_eq]
  · ring
  by_cases z : S.m π.1 π.2 = 0
  · simp [Spectrum.terms, z]
  · rw [Irr.normSq_add (S.irr z) _ (b n).transpose c, transpose_transpose, Spectrum.terms]; ring

theorem explicit_test (t : C ∈ flowTestFunctions Z) (r : tsupport C ⊆ Z.pos ⁻¹' Ioi 0) : 2 * S.τ C = mass C + comass C - ∫ z, C z ∂κ := by
  have c := flowTestFunctions.isBdd t
  obtain ⟨B, u, s, le⟩ : ∃ B ∈ flowTestFunctions Z, tsupport B ⊆ Z.pos ⁻¹' Ioi 0 ∧ ∀ z, |C z| ≤ B z := by
    obtain ⟨φ, d, k, s, m, e⟩ := exists_cutoff (c.compact.image Z.continuous_pos) isOpen_Ioi (image_subset_iff.2 r)
    obtain ⟨M, le⟩ := c.bdd
    refine ⟨fun z => M * φ (Z.pos z), (flowTestFunctions Z).smul_mem M (flowTestFunctions.comp_pos d k), fun z n => s (tsupport_pos φ (tsupport_mul_subset_right n)), fun z => ?_⟩
    by_cases n : C z = 0
    · simpa [n] using mul_nonneg ((abs_nonneg _).trans (le z)) (m _).1
    · simpa [e _ ⟨z, subset_tsupport _ n, rfl⟩] using le z
  have b := flowTestFunctions.isBdd u
  have e := explicit_nonneg h G (add_mem t u) (fun z => neg_le_iff_add_nonneg.1 (abs_le.1 (le z)).1) ((tsupport_add _ _).trans (union_subset r s))
  rw [(S.hasSum_τ (add_mem t u)).unique (((S.hasSum_τ t).add (S.hasSum_τ u)).congr_fun fun π => ?_), mass_add c b, comass_add c b,
    integral_add' (integrable_crosses h (flowTestFunctions.continuous t) c.compact r) (integrable_crosses h (flowTestFunctions.continuous u) b.compact s)] at e
  · linarith [explicit_nonneg h G u (fun z => (abs_nonneg _).trans (le z)) s]
  by_cases z : S.m π.1 π.2 = 0
  · simp [Spectrum.terms, z]
  · simp [Spectrum.terms, Irr.trace_add (S.irr z) _ c b, mul_add]

theorem explicit_irr (m : χ ∈ Irr Z) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (p : tsupport φ ⊆ Ioi 0) :
    HasSum (fun t => S.m χ (-t) * tilde φ t) ((∫ g, χ g ∂haar Z) * ((∫ ξ, φ ξ) + ∫ ξ, Real.exp ξ * φ ξ : ℝ) - ∫ z, φ (Z.pos z) * χ z ∂κ) := by
  classical
  obtain ⟨D, le⟩ := tilde_decay d k 1
  obtain ⟨X, sum⟩ : Summable fun t => S.m χ (-t) * tilde φ t := (((S.summable χ).comp_injective neg_injective).mul_right D).of_norm_bounded fun t => by
    have := S.zero_le_m χ (-t)
    grw [Function.comp, ← le t, norm_mul, Complex.norm_of_nonneg this]; exact le_of_eq (by field_simp)
  have cont := Irr.continuous m
  have ext {Y : ℂ} (e : ∀ c, (c * Y).re = (c * X).re) : Y = X := Complex.ext (by simpa using e 1) (by simpa using e I)
  refine (congrArg (HasSum _ ·) (ext fun c => ?_)).mpr sum
  have t : (fun z => φ (Z.pos z) * (c * χ z).re) ∈ flowTestFunctions Z := by obtain ⟨σ, -, rfl⟩ := m; exact flowTestFunctions.mem d k ((polys Z).smul_mem σ.char_mem c)
  have real (t z) : (c * χ (Z.real t * z)).re = (c * χ z).re := by rw [Irr.real_mul m]
  have single (ψ : Z → ℂ) {f : ℝ → ℝ} {x} (s : HasSum f x) : HasSum (fun π : (Z → ℂ) × ℝ => if π.1 = ψ then f π.2 else 0) x :=
    ((Prod.mk_right_injective ψ).hasSum_iff (by rintro ⟨a, b⟩; simp +contextual [eq_comm])).1 (by simpa [Function.comp_def])
  have half := (Complex.hasSum_re (sum.mul_left c)).div_const 2
  rw [← add_halves (c * X).re, ← (S.hasSum_τ t).unique (((single (star χ) half).add (single χ ((Equiv.neg ℝ).hasSum_iff.2 half))).congr_fun ?_)]
  · have i : Integrable (fun z => φ (Z.pos z) * χ z) κ := integrable_crosses h (by have := d.continuous; fun_prop)
      ((hasCompactSupport_comp_pos k).comp_left Complex.ofReal_zero).mul_right
      fun z m => p (tsupport_pos φ (tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_left m)))
    have a := integral_re (i.const_mul c)
    have b := integral_re (integrable_haar (c := fun g : Z.ker => c * χ g) (by fun_prop))
    rw [integral_const_mul] at a b
    simp only [RCLike.re_to_complex, mul_left_comm c, Complex.re_ofReal_mul] at a b
    rw [explicit_test h G t fun z m => p (tsupport_pos φ (tsupport_mul_subset_left m)), mul_sub, Complex.sub_re, a]
    simp only [mass, comass, ← mul_assoc, Flow.exp, Complex.re_mul_ofReal]
    rw [integral_pos_mul φ real, integral_pos_mul (fun ξ => Real.exp ξ * φ ξ) real, b]; ring
  rintro ⟨ψ, t⟩
  have e : S.m ψ t * (trace ψ t fun z => φ (Z.pos z) * (c * χ z).re).re =
      S.m ψ t * (tilde φ t * (c / 2 * (if ψ = star χ then 1 else 0) + conj c / 2 * if ψ = χ then 1 else 0)).re := by
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => congrArg _ ?_)
    have n := S.irr z
    have := Irr.continuous n
    rw [← Irr.orthonormal n (Irr.star m), ← Irr.orthonormal n m, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrable_haar (by simp only [Pi.star_apply]; fun_prop)) (integrable_haar (by fun_prop)), tilde,
      ← integral_pos_mul _ (c := fun z => c / 2 * (ψ z * conj (star χ z)) + conj c / 2 * (ψ z * conj (χ z))) (by simp [Irr.real_mul m, Irr.real_mul n]), trace]
    congr 1; ext z; rw [Complex.ofReal_mul, Complex.re_eq_add_conj]; simp; ring
  have neg : tilde φ (-t) = conj (tilde φ t) := by simp [tilde, ← integral_conj, ← Complex.exp_conj, map_ofNat]
  rw [Spectrum.terms, e, mul_add, Complex.add_re, mul_add]
  congr 1 <;> dsimp only <;> split_ifs with q
  · simp [q, ← S.conj χ (-t)]; ring
  · simp
  · simp [q, neg]; ring
  · simp

end GaussianFoundations.Zeros.Zeta
