import Gln.ZilberPink.SiegelEffective.ThetaEquations.PolynomialGrowth
import Gln.ZilberPink.SiegelEffective.ThetaDerivatives.Basic
import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.WeaklySpecial.ZariskiDenseImage

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.QuotientDegreeBound
open SiegelZilberPink Matrix Complex MvPolynomial SiegelEffective.P Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym HS thetaFirstMoment)
variable {g M b : ℕ}

theorem eval_mul_hom {σ : Type} {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = k := by
    rw [← hP (mem_support_iff.1 hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem deg_of_growth {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {D : ℕ} {B : ℝ}
    (h : ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖eval t P‖ ≤ B * ρ ^ D) : P.totalDegree ≤ D := by
  by_contra! hD
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hD
  have h0 : P ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0) fun s => s.sum fun _ e => e
  refine mem_support_iff.1 hm ?_
  suffices homogeneousComponent P.totalDegree P = 0 by
    have := congrArg (fun P : MvPolynomial σ ℂ => P.coeff m) this
    simp only [coeff_homogeneousComponent] at this
    rw [if_pos (show m.degree = P.totalDegree from e.symm)] at this
    simpa using this
  refine MvPolynomial.funext fun t => ?_
  let F : ℝ → ℂ := fun y => ∑ i ∈ Finset.range (P.totalDegree + 1),
    (y : ℂ) ^ (P.totalDegree - i) * eval t (homogeneousComponent i P)
  have h1 : F 0 = eval t (homogeneousComponent P.totalDegree P) := by
    simp only [F]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [ofReal_zero, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), zero_mul]]
    simp
  have h2 : Tendsto (fun y => ‖F y‖) (𝓝[>] 0) (𝓝 ‖F 0‖) :=
    (show Continuous fun y => ‖F y‖ by fun_prop).continuousWithinAt
  have h3 : Tendsto (fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1)) (𝓝[>] 0) (𝓝 (B * (‖t‖ + 1) ^ D * 0 ^ (r + 1))) :=
    (show Continuous fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1) by fun_prop).continuousWithinAt
  have h4 := le_of_tendsto_of_tendsto h2 h3 (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
    have e1 : F y = (y : ℂ) ^ P.totalDegree * eval (fun i => (y : ℂ)⁻¹ * t i) P := by
      rw [← congrArg (eval _) (sum_homogeneousComponent P), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [eval_mul_hom (homogeneousComponent_isHomogeneous i P), ← mul_assoc, inv_pow,
        pow_sub₀ _ hy0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have hy1 := hy.1
    have := h (fun i => (y : ℂ)⁻¹ * t i) (y⁻¹ * (‖t‖ + 1))
      (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hy.1).2 hy.2.le) (by simp)) fun i => by
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hy.1.le]
        gcongr
        linarith [norm_le_pi_norm t i]
    rw [e1, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy.1.le, hr]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [mul_pow, inv_pow]
    field_simp
    ring)
  rw [h1] at h4
  simpa using h4

theorem det_comb {κ : Type} [Fintype κ] (Z : Fin g → κ → ℂ) (w : κ → Fin g → ℂ) :
    (of fun i => ∑ d, Z i d • w d).det = ∑ e : Fin g → κ, (∏ i, Z i (e i)) * (of fun j a => w (e a) j).det := by
  refine ((detRowAlternating (n := Fin g) (R := ℂ)).toMultilinearMap.map_sum fun i d => Z i d • w d).trans
    (Finset.sum_congr rfl fun e _ => ?_)
  rw [MultilinearMap.map_smul_univ, ← det_transpose]
  rfl

abbrev U (g : ℕ) := ↥(Prod.fst ⁻¹' SiegelReducedSet g : Set (SymmetricCoordinateSpace g × ℂ))
def yy (M : ℕ) (x : SymmetricCoordinateSpace g × ℂ) : LevelCharacteristic g M ⊕ (Fin g → LevelCharacteristic g M) → ℂ :=
  Sum.elim (fun c => exp x.2 * thetaNull₂ M (sym x.1) c) fun e => exp x.2 ^ (g + 2) * gd M e (sym x.1)
def Y (g M : ℕ) (a : LevelCharacteristic g M ⊕ (Fin g → LevelCharacteristic g M)) (x : U g) : ℂ := yy M x.1 a

theorem aeval_fun {σ X : Type} (z : σ → X → ℂ) (P : MvPolynomial σ ℂ) (x : X) : aeval z P x = eval (fun a => z a x) P :=
  comp_aeval_apply z (Pi.evalAlgHom ℂ (fun _ => ℂ) x) P
theorem nzd {X : Type} {f : X → ℂ} (h : ∀ x, f x ≠ 0) : f ∈ nonZeroDivisors (X → ℂ) :=
  (Pi.isUnit_iff.2 fun x => (h x).isUnit).mem_nonZeroDivisors

theorem isPrime_ker_aeval_of_analyticAt {E ν : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} (f : E → ν → ℂ) (ho : IsOpen s)
    (hc : IsPreconnected s) (hf : ∀ x ∈ s, ∀ a, AnalyticAt ℂ (f · a) x) (x₀ : s) :
    (RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _)).IsPrime := by
  have hk : ∀ P, P ∈ RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _) ↔
      ∀ x ∈ s, aeval (f x) P = 0 := fun P => by
    simp only [RingHom.mem_ker, funext_iff, aeval_fun, Subtype.forall, aeval_eq_eval, Pi.zero_apply]
  refine ⟨fun h => ?_, fun {P Q} h => or_iff_not_imp_left.2 fun hP => ?_⟩
  · simpa using (hk 1).1 (h.ge Submodule.mem_top) _ x₀.2
  rw [hk] at h hP ⊢
  push Not at hP
  obtain ⟨x₁, h0, h1⟩ := hP
  have an : ∀ R : MvPolynomial ν ℂ, AnalyticOnNhd ℂ (fun x => aeval (f x) R) s := fun R x hx =>
    .aeval_mvPolynomial (hf x hx) R
  refine (an Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h0 ?_
  filter_upwards [(an P x₁ h0).continuousAt.eventually_ne h1, ho.mem_nhds h0] with x h2 h3
  have := h x h3
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left h2
theorem sym_add (v Δ : SymmetricCoordinateSpace g) (t : ℂ) : sym (v + t • Δ) = sym v + t • sym Δ := by
  ext i j
  simp only [sym, of_apply, Matrix.add_apply, Matrix.smul_apply]
  split_ifs <;> rfl
theorem sym_symm (Δ : SymmetricCoordinateSpace g) : (sym Δ).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with a a' a'
  · cases le_antisymm a a'
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge a) a'
theorem exists_algebraically_independent_exp_mul {ι κ : Type} [Fintype ι] [Fintype κ] (n : (ι → ℂ) → κ → ℂ) {s : Set (ι → ℂ)} (ho : IsOpen s)
    (hn : ∀ u ∈ s, ∀ c, DifferentiableAt ℂ (n · c) u) {v : ι → ℂ} (hv : v ∈ s) {c : κ} (hc : n v c ≠ 0)
    (imm : ∀ (Δ : ι → ℂ) (z : ℂ), (∀ c, deriv (fun t : ℂ => n (v + t • Δ) c) 0 = z * n v c) → Δ = 0) :
    ∃ j : Option ι → κ, ∀ P : MvPolynomial (Option ι) ℂ,
      (∀ u ∈ s, ∀ ζ, eval (fun o => exp ζ * n u (j o)) P = 0) → P = 0 := by
  have e := Fintype.equivFin (Option ι)
  have hΦ : Differentiable ℂ fun w : Fin _ → ℂ => v + fun p => w (e (some p)) := by fun_prop
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (ho.preimage hΦ.continuous) 0 (show v + 0 ∈ s by rwa [add_zero])
  have hd : ∀ w ∈ Metric.ball 0 r, DifferentiableAt ℂ
      (fun (w : Fin _ → ℂ) c => exp (w (e none)) * n (v + fun p => w (e (some p))) c) w := fun w hw =>
    differentiableAt_pi.2 fun c => DifferentiableAt.fun_mul (by fun_prop) (DifferentiableAt.comp (g := (n · c)) w (hn _ (hb hw) c) (hΦ w))
  obtain ⟨j, hj⟩ := zariskiDense_image_of_injective_derivative _ _ _ r hr (fun w hw => (hd w hw).differentiableWithinAt)
    ((injective_iff_map_eq_zero _).2 fun ξ hξ => by
      have h1 := (hd 0 (Metric.mem_ball_self hr)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).smul_const ξ) (by simp)
      rw [one_smul, hξ] at h1
      have h2 : ∀ c, deriv (fun t : ℂ => n (v + t • fun p => ξ (e (some p))) c) 0 = -ξ (e none) * n v c := fun c => by
        have h3 : HasDerivAt (fun t : ℂ => exp (t * ξ (e none)) * n (v + t • fun p => ξ (e (some p))) c) 0 0 :=
          hasDerivAt_pi.1 h1 c
        simpa [← mul_assoc, ← Complex.exp_add] using
          (((hasDerivAt_id (0 : ℂ)).mul_const (ξ (e none))).fun_neg.cexp.fun_mul h3).deriv
      have h3 := imm _ _ h2
      funext i
      obtain ⟨o, rfl⟩ := e.surjective i
      cases o with
      | none => simpa [h3, hc] using h2 c
      | some p => exact congrFun h3 p)
  refine ⟨j ∘ e, fun P hP => rename_injective e e.injective ((hj _ fun w hw => ?_).trans (map_zero _).symm)⟩
  rw [eval_rename]
  exact hP _ (hb hw) _
theorem two_mem {ν F : Type} [CommRing F] [Algebra ℂ F] {y : ν → F} {a a' : F} (h : a ∈ BoundedDegreeValues ℂ y 1) (h' : a' ∈ BoundedDegreeValues ℂ y 1) :
    a * a' ∈ BoundedDegreeValues ℂ y 2 := mem_GS_of_le (e := 1 + 1) le_rfl (SetLike.mul_mem_graded (A := BoundedDegreeValues ℂ y) h h')

variable (mom : GaussianMomentCalculus)
include mom
theorem tc_one_eq_nul (c : LevelCharacteristic g M) (v : SymmetricCoordinateSpace g) : WeightedThetaChar M c 1 v = thetaNull₂ M (sym v) c := ((mom g).2.2.2.2.2.2.2 M c v).2.1
theorem gd_eq_det (e : Fin g → LevelCharacteristic g M) (v : SymmetricCoordinateSpace g) : gd M e (sym v) = (of fun j a => WeightedThetaChar M (e a) (fun u => u j) v).det := by
  simp only [gd, fun c => ((mom g).2.2.2.2.2.2.2 M c v).2.2]

theorem analyticAt_yy {x : SymmetricCoordinateSpace g × ℂ} (hx : x.1 ∈ SiegelReducedSet g) (a) : AnalyticAt ℂ (yy M · a) x := by
  have h : ∀ (c : LevelCharacteristic g M) F, IsExpGrowthTestFunction F → AnalyticAt ℂ (fun x : SymmetricCoordinateSpace g × ℂ => WeightedThetaChar M c F x.1) x := fun c F hF =>
    AnalyticAt.comp (f := Prod.fst) ((isHeatFunctional_weightedThetaChar mom M c).an F hF _ (mem_HS_of_mem_Rd mom hx)) analyticAt_fst
  rcases a with c | e
  · simp only [yy, Sum.elim_inl, ← tc_one_eq_nul mom]
    exact analyticAt_snd.cexp'.fun_mul (h c 1 (t_one mom))
  · simp only [yy, Sum.elim_inr, gd_eq_det mom, det_apply', of_apply]
    exact (analyticAt_snd.cexp'.fun_pow _).fun_mul (Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun i _ => h _ _ (t_co mom _)))

theorem prime_Y (x₀ : U g) : (RingHom.ker (aeval (Y g M) : MvPolynomial _ ℂ →ₐ[ℂ] _)).IsPrime := by
  have h1 := (mom g).2.2.2.2.2.1.isPreconnected.prod (isPreconnected_univ (α := ℂ))
  rw [Set.prod_univ] at h1
  have h2 := isPrime_ker_aeval_of_analyticAt (yy M) ((mom g).2.2.2.2.1.preimage continuous_fst) h1 (fun x hx a => analyticAt_yy mom hx a) x₀
  unfold Y
  exact h2

theorem indep_Y (h : Good g M b) {v : SymmetricCoordinateSpace g} (hv : v ∈ SiegelReducedSet g) : ∃ j : Option (UpperTriangleIndex g) → LevelCharacteristic g M,
    ∀ P : MvPolynomial (Option (UpperTriangleIndex g)) ℂ, aeval (Y g M ∘ Sum.inl ∘ j) P = 0 → P = 0 := by
  obtain ⟨T, hT, h4⟩ := h.base.chi _ (mem_HS_of_mem_Rd mom hv)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 ((h.base.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  obtain ⟨j, hj⟩ := exists_algebraically_independent_exp_mul (fun u => thetaNull₂ M (sym u)) (mom g).2.2.2.2.1 (fun u hu c => by
    simp only [← tc_one_eq_nul mom]
    exact ((isHeatFunctional_weightedThetaChar mom M c).an 1 (t_one mom) _ (mem_HS_of_mem_Rd mom hu)).differentiableAt) hv (Finset.prod_ne_zero_iff.1 h4 c hc)
    fun Δ s h2 => by
      simp only [sym_add] at h2
      have h3 := h.base.immersionCondition _ (mem_HS_of_mem_Rd mom hv) _ _ (sym_symm Δ) h2
      funext p
      simpa [sym, p.2] using congrFun (congrFun h3 p.1.1) p.1.2
  refine ⟨j, fun P hP => hj P fun u hu ζ => ?_⟩
  have := congrFun hP ⟨(u, ζ), hu⟩
  rw [aeval_fun] at this
  simpa only [Function.comp_apply, Y, yy, Sum.elim_inl, Pi.zero_apply] using this

theorem rel_Y (h : Good g M b) (j : Option (UpperTriangleIndex g) → LevelCharacteristic g M) (a) : ∃ P : MvPolynomial (Option (Option (UpperTriangleIndex g))) ℂ, P ≠ 0 ∧
    P.totalDegree ≤ b ∧ aeval (fun o : Option (Option (UpperTriangleIndex g)) => o.elim (Y g M a) (Y g M ∘ Sum.inl ∘ j)) P = 0 := by
  rcases a with c | e
  · obtain ⟨P, p1, p2, p3⟩ := h.rel0 fun o => o.elim c j
    refine ⟨map (algebraMap ℤ ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℂ).injective_int)).2 p1,
      deg_of_growth fun t ρ a a' => (congrArg _ (eval_map _ _ _)).trans_le (p2 t ρ a a'), funext fun x => ?_⟩
    rw [aeval_fun, eval_map, ← aeval_def]
    convert p3 _ (mem_HS_of_mem_Rd mom x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl
  · obtain ⟨P, p1, p2, p3⟩ := h.rel1 e j
    refine ⟨P, p1, p2, funext fun x => ?_⟩
    rw [aeval_fun]
    convert p3 _ (mem_HS_of_mem_Rd mom x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl

theorem det_mem (Z : Fin g → LevelCharacteristic g M → ℂ) : (fun x : U g => exp x.1.2 ^ (g + 2) *
    (of fun i => ∑ d, Z i d • fun j => WeightedThetaChar M d (fun u => u j) x.1.1).det) ∈ BoundedDegreeValues ℂ (Y g M) 1 := by
  convert sum_mem (t := Finset.univ) fun (e : Fin g → LevelCharacteristic g M) _ =>
    Submodule.smul_mem _ (∏ i, Z i (e i)) (var_mem_GS_one (k := ℂ) (y := Y g M) (.inr e)) using 1
  funext x
  simp only [det_comb, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, yy, Sum.elim_inr, gd_eq_det mom,
    mul_left_comm]

variable (cmb : CongruenceCharacterExpansion) (es : ThetaQuotientEstimate) (hM : 0 < M) (hL : IsLargeLevel g M)
include cmb hM hL
theorem th_mem (k c) : (fun x : U g => exp x.1.2 * WeightedThetaHalfLevel M k c 1 x.1.1) ∈ BoundedDegreeValues ℂ (Y g M) 1 := by
  obtain ⟨z, -, hz⟩ := cmb g M k c hM (dvd_trans (by norm_num) hL.2)
  convert sum_mem (t := Finset.univ) fun (d : LevelCharacteristic g M) _ =>
    Submodule.smul_mem _ (z d) (var_mem_GS_one (k := ℂ) (y := Y g M) (.inl d)) using 1
  funext x
  simp only [hz 1 (t_one mom) _ (mem_HS_of_mem_Rd mom x.2), Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, yy,
    Sum.elim_inl, tc_one_eq_nul mom, mul_left_comm]

include es
omit mom cmb hM in
theorem th_ne (x : U g) (i) : WeightedThetaHalfLevel M (ee i) 0 1 x.1.1 ≠ 0 := by
  simpa only [show ee (none : Option (Fin g)) = 0 from rfl, add_zero] using ((es g M hL).2.2 _ x.2).1 i none 0

theorem qt_two_ph (a) : IsBoundedDegreeQuotient ℂ (Y g M) 2 fun x => ph M a x.1.1 := by
  classical
  have hT : ∀ x : U g, T0 M x.1.1 ≠ 0 := fun x => th_ne es hL x none
  have m0 : (fun x : U g => exp x.1.2 * T0 M x.1.1) ∈ BoundedDegreeValues ℂ (Y g M) 1 := th_mem mom cmb hM hL 0 0
  rcases a with c | ⟨c, i⟩ | ⟨k, c⟩
  · refine IsBoundedDegreeQuotient.mono ⟨_, m0, nzd fun x => mul_ne_zero (exp_ne_zero _) (hT x), ?_⟩ one_le_two
    convert var_mem_GS_one (k := ℂ) (y := Y g M) (.inl c) using 1
    funext x
    simp only [Pi.mul_apply, ph, Y, yy, Sum.elim_inl, tc_one_eq_nul mom, mul_assoc, mul_div_cancel₀ _ (hT x)]
  · choose Z _ hZ using fun i => cmb g M (ee (some i)) 0 hM (dvd_trans (by norm_num) hL.2)
    have key : ∀ x : U g, (of fun i => ∑ d, Z i d • fun j => WeightedThetaChar M d (fun u => u j) x.1.1) =
        diagonal (fun i => WeightedThetaHalfLevel M (ee (some i)) 0 1 x.1.1) * BB M x.1.1 := fun x => by
      ext i j
      simp only [of_apply, diagonal_mul, BB, mul_div_cancel₀ _ (th_ne es hL x _), hZ i _ (t_co mom j) _ (mem_HS_of_mem_Rd mom x.2),
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨_, two_mem m0 (det_mem mom Z), nzd fun x => mul_ne_zero (mul_ne_zero (exp_ne_zero _) (hT x))
      (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) ?_), ?_⟩
    · rw [key, det_mul, det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => th_ne es hL x _) ((es g M hL).2.2 _ x.2).2.1
    convert two_mem (th_mem mom cmb hM hL (ee (some i)) 0)
      (det_mem mom (Function.update Z i (Pi.single c 1))) using 1
    funext x
    obtain ⟨w, hw⟩ : ∃ w : LevelCharacteristic g M → Fin g → ℂ, ∀ d, (fun j => WeightedThetaChar M d (fun u => u j) x.1.1) = w d := ⟨_, fun _ => rfl⟩
    have h1 : WeightedThetaChar M c (ut M x.1.1 i) x.1.1 = (w c ᵥ* (BB M x.1.1)⁻¹) i := by
      rw [← hw, show ut M x.1.1 i = fun u => ∑ j, (BB M x.1.1)⁻¹ j i * u j from
        _root_.funext fun u => by simp only [ut, vecMul, dotProduct, mul_comm],
        (isHeatFunctional_weightedThetaChar mom M c).sum mom (mem_HS_of_mem_Rd mom x.2) _ _ (t_co mom)]
      simp only [vecMul, dotProduct, mul_comm]
    have k1 := key x
    simp only [hw] at k1
    have h2 : (of fun i' => ∑ d, Function.update Z i (Pi.single c 1) i' d • w d) = (of fun i => ∑ d, Z i d • w d).updateRow i
        (∑ l, ((w c ᵥ* (BB M x.1.1)⁻¹) l / WeightedThetaHalfLevel M (ee (some l)) 0 1 x.1.1) • (of fun i => ∑ d, Z i d • w d) l) := by
      ext i' j
      by_cases h : i' = i
      · have := congrFun (vecMul_vecMul (w c) (BB M x.1.1)⁻¹ (BB M x.1.1)) j
        rw [nonsing_inv_mul _ (((es g M hL).2.2 _ x.2).2.1).isUnit, vecMul_one] at this
        rw [h, updateRow_self, k1]
        simp only [of_apply, Function.update_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagonal_mul, ← mul_assoc,
          div_mul_cancel₀ _ (th_ne es hL x _)]
        exact Eq.trans (by simp [Pi.single_apply]) this.symm
      · rw [updateRow_ne h]
        simp only [of_apply, Function.update_of_ne h]
    have h3 := hT x
    have h4 := th_ne es hL x (some i)
    simp only [Pi.mul_apply, ph, hw, h1, h2, det_updateRow_sum, smul_eq_mul]
    field_simp
  · have h1 := fun x : U g => ((es g M hL).2.2 _ x.2).1 k.1 k.2 fun i => c i
    refine IsBoundedDegreeQuotient.mono ⟨_, th_mem mom cmb hM hL _ _, nzd fun x => mul_ne_zero (exp_ne_zero _) (h1 x), ?_⟩ one_le_two
    convert m0 using 1
    funext x
    simp only [Pi.mul_apply, ph, mul_assoc, mul_div_cancel₀ _ (h1 x)]

theorem isBoundedDegreeQuotient_ex (p : UpperTriangleIndex g) : IsBoundedDegreeQuotient ℂ (Y g M) 2 fun x => ex (x.1.1 p + psi M x.1.1 p) := by
  refine ⟨_, two_mem (th_mem mom cmb hM hL (ee (some p.1.1)) 0) (th_mem mom cmb hM hL (ee (some p.1.2)) 0),
    mul_mem (nzd fun x => mul_ne_zero (exp_ne_zero _) (th_ne es hL x _))
      (nzd fun x => mul_ne_zero (exp_ne_zero _) (th_ne es hL x _)), ?_⟩
  convert two_mem (th_mem mom cmb hM hL (ee (some p.1.1) + ee (some p.1.2)) 0)
    (th_mem mom cmb hM hL 0 0) using 1
  funext x
  have h1 := th_ne es hL x (some p.1.1)
  have h2 := th_ne es hL x (some p.1.2)
  simp only [Pi.mul_apply, ((es g M hL).2.2 _ x.2).2.2.2 p, P.T0]
  field_simp

omit mom cmb es hM hL in
theorem thetaQuotientAlgebraicityOfInputs₂_of : ThetaQuotientAlgebraicityOfInputs := by
  rintro mom cmb es g M b h f f' ⟨P, p1, p2⟩ ⟨P', p1', p2'⟩ h0
  rcases (SiegelReducedSet g).eq_empty_or_nonempty with hR | ⟨v₀, hv₀⟩
  · exact ⟨1, one_ne_zero, by simp, by simp [hR]⟩
  have hL : IsLargeLevel g M := ⟨h.low, dvd_trans (by norm_num) h.dvd⟩
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) h.big
  obtain ⟨j, hj⟩ := indep_Y mom h hv₀
  have q := qt_two_ph mom cmb es h.pos hL
  have q1 := (IsBoundedDegreeQuotient.poly q p1).div (IsBoundedDegreeQuotient.poly q p1') (z := fun x => f x.1.1 / f' x.1.1)
    (nzd fun x => by rw [aeval_fun, ← p2' _ x.2]; exact h0 _ x.2)
    (funext fun x => by rw [Pi.mul_apply, aeval_fun, aeval_fun, ← p2 _ x.2, ← p2' _ x.2, mul_div_cancel₀ _ (h0 _ x.2)])
  obtain ⟨Q, r1, r2, r3⟩ := exists_rel (grow (prime_Y mom ⟨(v₀, 0), hv₀⟩) (Sum.inl ∘ j) hj hb (rel_Y mom h j))
    (Fintype.card_option (α := Option (UpperTriangleIndex g))) (e := b * (Fintype.card (N0 g M) * 2) + b * (Fintype.card (N0 g M) * 2) + 2)
    (z := fun o => o.elim (fun x => exp x.1.2 * T0 M x.1.1) fun o => o.elim (fun x => f x.1.1 / f' x.1.1)
      fun p x => ex (x.1.1 p + psi M x.1.1 p)) (by
      rintro (_ | _ | p)
      · exact IsBoundedDegreeQuotient.mono (e := 1) ⟨1, mem_GS_of_le zero_le_one (SetLike.one_mem_graded _), one_mem _,
          by rw [one_mul]; exact th_mem mom cmb h.pos hL 0 0⟩ (by omega)
      · exact q1.mono (by omega)
      · exact (isBoundedDegreeQuotient_ex mom cmb es h.pos hL p).mono (by omega))
  refine ⟨(optionEquivLeft ℂ _ Q).leadingCoeff, by simpa using r1,
    (totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans (r2.trans (step0 h.big ?_)), fun v hv => ?_⟩
  · have a1 : Fintype.card (LevelCharacteristic g M) ≤ b := by simpa [two_mul] using h.le.2
    have a2 := h.g_le
    have a3 : ∀ j, Le (j + 1) b (Fintype.card (UpperTriangleIndex g)) := fun j =>
      ((Le.atom a2).mul (Le.atom a2)).of_le ((Fintype.card_subtype_le _).trans (by simp))
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_option, Fintype.card_fun (α := Fin g), Fintype.card_fin]
    generalize Fintype.card (LevelCharacteristic g M) = m at a1
    generalize Fintype.card (UpperTriangleIndex g) = n at a3
    repeat' first
      | exact Le.atom a1 | exact Le.atom a2 | exact Le.atom le_rfl | exact a3 _ | (apply Le.lit; decide) | apply Le.add
      | apply Le.mul | apply Le.pow
  · have hT : T0 M v ≠ 0 := th_ne es hL ⟨(v, 0), hv⟩ none
    have : (optionEquivLeft ℂ _ Q).map (eval fun o : Option (UpperTriangleIndex g) => o.elim (f v / f' v) fun p => ex (v p + psi M v p)) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
      have := congrFun r3 ⟨(v, log (t / T0 M v)), hv⟩
      rw [aeval_fun] at this
      refine (optionEquivLeft_elim_eval _ _ _ _ _).symm.trans (Eq.trans ?_ this)
      congr 2
      funext o
      rcases o with _ | _ | p
      · exact ((congrArg (· * T0 M v) (exp_log (div_ne_zero ht hT))).trans (div_mul_cancel₀ _ hT)).symm
      · rfl
      · rfl
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

end SiegelEffective.QuotientDegreeBound
