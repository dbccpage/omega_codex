import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.LieTotalLaplacian

set_option autoImplicit false

open NumberField Matrix Filter
open scoped Matrix.Norms.Operator Classical Topology

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Spec
open RamanujanSelberg (G Ad)
open AutomorphicRepresentation (InfiniteAdeleSpace jArch SmFin height rt UnitaryMatrices)
open GeneralLinearForms.MainStatements₂ (FiniteLevel)
open GeneralLinearForms.Spectrum (IsUnitary)
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties IsCuspidalFunction₂ Lev)
open GeneralLinearForms.BorelJacquet hiding IsKFinite Base
open GeneralLinearForms.Main.Top

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : G F n → ℂ}

theorem level_iff : FiniteLevel φ ↔ HasLevel φ := by
  have e (y : G F n) : (∀ a b, ((y.val - 1) a b).1 = 0) ↔ infPart y = 1 :=
    (GeneralLinearForms.MainStatements₂.Form.norm_archComponent_sub_one_iff y).symm.trans (norm_le_zero_iff.trans (sub_eq_zero.trans Units.val_eq_one))
  exact ⟨fun h => ⟨_, h, fun y m i => funext (m ((e y).2 i))⟩, fun ⟨N, m, h⟩ => mem_of_superset m fun y q i => congrFun (h y q ((e y).1 i))⟩
theorem kFinite_iff_borelJacquet : KFinite φ ↔ GeneralLinearForms.BorelJacquet.IsKFinite φ := by
  have : {ψ | ∃ κ ∈ UnitaryMatrices n (InfiniteAdeleSpace F), ψ = rt (jArch κ) φ} = Set.range fun κ => R (maximalCompactInclusion κ) φ := Set.ext fun ψ =>
    ⟨fun ⟨κ, m, e⟩ => ⟨⟨κ.val, m⟩, e.symm ▸ congrArg (fun x => rt (jArch x) φ) (Units.ext rfl : Unitary.toUnits ⟨κ.val, m⟩ = κ)⟩,
      fun ⟨κ, e⟩ => ⟨Unitary.toUnits κ, κ.2, e.symm⟩⟩
  rw [KFinite, this]
  rfl
theorem cc (b : Basic F n) (h : SmFin φ) : IsSmoothWithLevel φ :=
  have := (b.smooth φ).1.1 h
  ⟨this.1, level_iff.1 ((b.smooth φ).2.1.1 this.2.1)⟩

theorem entry_le (u : (Lie F n)ˣ) (a b : Fin n) : ∃ c : ℝ, ∀ y : Lie F n, ‖(u⁻¹.val * y * u.val) a b‖ ≤ c * ‖y‖ := by
  have l (A : Lie F n) : ‖A a b‖₊ ≤ ‖A‖₊ := by
    rw [linfty_opNNNorm_def]
    exact (Finset.single_le_sum (f := fun j => ‖A a j‖₊) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ a))
  refine ⟨‖u⁻¹.val‖ * ‖u.val‖, fun y => (NNReal.coe_le_coe.2 (l _)).trans ((norm_mul_le _ _).trans ?_)⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
theorem height_le (hn : 0 < n) (u : (Lie F n)ˣ) : ∃ c : ℝ, ∀ y : (Lie F n)ˣ, height (u⁻¹ * y * u) ≤ c * (‖y.val‖ + ‖y.inv‖) := by
  choose c hc using entry_le u
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨1 + ∑ a, ∑ b, c a b, fun y => ?_⟩
  have one : 1 ≤ ‖y.val‖ + ‖y.inv‖ := by
    have h : 1 ≤ ‖y.val‖ * ‖y.inv‖ := (one_le_norm_one (Lie F n)).trans (y.val_inv ▸ norm_mul_le _ _)
    nlinarith [norm_nonneg y.val, norm_nonneg y.inv]
  rw [add_mul, one_mul, Finset.sum_mul]
  refine add_le_add one (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_add, show (u⁻¹ * y * u)⁻¹ = u⁻¹ * y⁻¹ * u by group]
  exact add_le_add (hc a b y.val) (hc a b y.inv)

variable [AdeleTopologyProperties F] {η : (Ad F)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie F n}

theorem moderate (hn : 0 < n) (h : Aut φ) (x : G F n) : ∃ (C : ℝ) (m : ℕ), ∀ y : (Lie F n)ˣ, ‖φ (atInf y * x)‖ ≤ C * (‖y.val‖ + ‖y.inv‖) ^ m := by
  obtain ⟨C, m, g⟩ := h.growth x
  obtain ⟨c, hc⟩ := height_le hn (infPart x)
  refine ⟨|C| * c ^ m, m, fun y => ?_⟩
  have p : 0 ≤ height ((infPart x)⁻¹ * y * infPart x) := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  rw [LieAlgebraAction₂.swap, mul_assoc |C|, ← mul_pow]
  exact (g _).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ p (hc y) m) (pow_nonneg p m) (abs_nonneg C))
theorem cu (h : Aut φ) : IsCuspidalFunction₂ φ := ⟨fun γ g _ => h.inv γ g, fun i hi hin g => by
  have hc := h.cusp i hi hin
  revert hc
  rw [GeneralLinearForms.Proofs₂.AdelicCuspForms.meq]
  exact fun hc => @hc (GeneralLinearForms.RankinSelbergDefinitions.muP F _) (adelicAnalysis_average_holds F _).haar _ (adelicAnalysis_average_holds F _).dom g⟩

omit [AdeleTopologyProperties F] in
theorem casimir_iter (h3 : St_lie F n) (fr : Frame e) (c : IsSmoothWithLevel φ) (m : ℕ) : total^[m] φ = (-2 : ℂ)⁻¹ ^ m • (CasimirOperator₃ e)^[m] φ := by
  obtain ⟨-, -, -, P, d, hP, hd, -⟩ := h3
  obtain ⟨O, hO⟩ : ∃ O : Module.End ℂ P, ∀ φ, (O φ).1 = CasimirOperator₃ e φ.1 := ⟨∑ i, d (e i) * d (star (e i)), fun φ => by
    simp only [LinearMap.sum_apply, Submodule.coe_sum, Module.End.mul_apply, hd]; rfl⟩
  have it (T : Module.End ℂ P) (A : (G F n → ℂ) → G F n → ℂ) (h : ∀ φ, (T φ).1 = A φ.1) (m : ℕ) : ∀ φ : P, A^[m] φ.1 = ((T ^ m) φ).1 := by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => intro φ; rw [Function.iterate_succ_apply, ← h, ih, pow_succ]; rfl
  lift φ to P using (hP _).2 c
  rw [it O _ hO, it ((-2 : ℂ)⁻¹ • O) total fun ψ => by
    rw [LinearMap.smul_apply, Submodule.coe_smul, hO, fr.casimir _ ((hP _).1 ψ.2), inv_smul_smul₀ (by norm_num)], smul_pow]
  rfl

open FiniteVectorTypes in
theorem poly (h2 : St_gen F n) (h3 : St_lie F n) (h4 : St_env e) (fr : Frame e) (c : IsSmoothWithLevel φ) (k : KFinite φ) (z : LaplaceFinite φ) :
    ∃ p ≠ 0, pl (LieLaplacian e) p φ = 0 := by
  obtain ⟨m, ρ, t⟩ := @type _ _ _ _ _ (rep F n) φ (kFinite_iff_borelJacquet.1 k)
  obtain ⟨p, hp, h⟩ := exists_polynomial_compactLaplacian_eq_zero (e := e) ρ h2 h3
  replace h := h φ c t
  obtain ⟨q, hq, h'⟩ := @poly_fin _ _ _ _ z (fun m => (CasimirOperator₃ e)^[m] φ) fun m =>
    (Submodule.smul_mem_iff _ (pow_ne_zero m (by norm_num : (-2 : ℂ)⁻¹ ≠ 0))).1 (Submodule.subset_span ⟨m, casimir_iter h3 fr c m⟩)
  change pl (CasimirOperator₃ e) q φ = 0 at h'
  obtain ⟨-, -, -, P, d, hP, hd, -⟩ := h3
  have two : ∀ (a b : Fin r → Lie F n) (φ : P), ((∑ i, d (a i) * d (b i)) φ).1 = ∑ i, D (a i) (D (b i) φ.1) := fun a b φ => by
    simp only [LinearMap.sum_apply, Submodule.coe_sum, Module.End.mul_apply, hd]
  obtain ⟨O, hO⟩ : ∃ O : Module.End ℂ P, ∀ φ, (O φ).1 = CasimirOperator₃ e φ.1 := ⟨_, two _ _⟩
  have cm : ∀ X, Commute O (d X) := fun X => LinearMap.ext fun ψ => Subtype.ext (by
    simp only [Module.End.mul_apply, hO, hd]; exact ((h4 _ ((hP _).1 ψ.2)).2.2.1 X).1)
  obtain ⟨Λ, hΛ, cΛ⟩ : ∃ Λ : Module.End ℂ P, (∀ φ, (Λ φ).1 = CompactLaplacian e φ.1) ∧ Commute O Λ :=
    ⟨_, two _ _, Commute.sum_right _ _ _ fun i _ => (cm _).mul_right (cm _)⟩
  lift φ to P using (hP _).2 c
  rw [pl_coe_eq_aeval Λ hΛ] at h
  rw [pl_coe_eq_aeval O hO] at h'
  obtain ⟨s, hs, h⟩ := poly_add cΛ 2⁻¹ ⟨q, hq, Subtype.ext h'⟩ ⟨p, hp, Subtype.ext h⟩
  refine ⟨s, hs, ?_⟩
  rw [pl_coe_eq_aeval (O + (2⁻¹ : ℂ) • Λ) fun ψ => by rw [(h4 _ ((hP _).1 ψ.2)).1, ← hO, ← hΛ]; rfl, h]; rfl

theorem vv (hn : 0 < n) (h3 : St_lie F n) (h10 : ApproximateIdentityExists n η) (h11 : ConvolutionCommutesLaplacian η e) (h13 : St_rel η e) (h : Aut φ) (cc : IsSmoothWithLevel φ) (ce : HasCharacter η φ)
    {M p} (l : Lev Set.univ M φ) (hp : p ≠ 0) (z : pl (LieLaplacian e) p φ = 0) : IsKilledByLaplacianPolynomial η e M p φ := by
  have ct := (h3.2.2.1 φ cc).1
  obtain ⟨s, mg⟩ := moderate_growth_height_bound F n φ M ct (cu h).1 l (moderate hn h)
  obtain ⟨β, g, -, t⟩ := h10
  refine closedP (h13 M p hp).1 (h13 M p hp).2.1 (fun i => ?_) (t φ ct).2
  obtain ⟨w, hw⟩ := (g i).mg s φ mg (cu h) ce
  obtain ⟨a, c, d⟩ := (g i).smooth φ ct
  exact ⟨hw ▸ BorelJacquetSmoothVectors.smoothVector_convolution_of_good (g i) (hw ▸ c (cu h)) (hw ▸ d ce), (g i).lev ((g i).lev l), by
    rw [(h11 _ _ (g i) a).2, (h11 _ _ (g i) cc).2, z, convolution_zero_right, convolution_zero_right]⟩

theorem laplace (hn : 0 < n) (h : IsAutomorphicCusp η φ) : LaplaceFinite φ := by
  have h3 : St_lie F n := borelJacquet_lie_algebra_action hn (exponentials_generate hn)
  obtain ⟨r, e, fr⟩ := frame h3
  have c : IsSmoothWithLevel φ := ⟨h.smooth, h.level⟩
  refine @BorelJacquetFiniteDimension.fs_le _ _ _ _ _ _ _ h.zFinite ?_
  rintro _ ⟨m, rfl⟩
  exact Set.mem_of_eq_of_mem (casimir_iter h3 fr c m) (Submodule.smul_mem _ _ (Submodule.subset_span ((lf_env hn fr.cas (exponentials_generate hn) h3 φ c).2.1 m)))

theorem analytic (b : Basic F n) (hn : 0 < n) (hη : IsUnitary η) (fr : Frame e) : (∀ φ : G F n → ℂ, Aut φ → HasCharacter η φ → IsAutomorphicCusp η φ) ∧
    ∀ M, ∀ p ≠ 0, FiniteSpan {φ | Aut φ ∧ HasCharacter η φ ∧ Lev Set.univ M φ ∧ pl (LieLaplacian e) p φ = 0} := by
  obtain ⟨μ, H, _, _, _, U, J, B⟩ := base hn hη
  have he := fr.cas
  have h2 : St_gen F n := exponentials_generate hn
  have h3 : St_lie F n := borelJacquet_lie_algebra_action hn h2
  have h4 : St_env e := lf_env hn he h2 h3
  have h7 : InvariantSmoothingKernelsSmallSupport F n := invariantSmoothingKernelsSmallSupport_of hn (smooth_convolution_families hn)
  have h10 : ApproximateIdentityExists n η := approximateIdentityExists_of_goodKernels hn h7 (borelJacquet_good_kernels B h3 h7 (rapidDecay_holds hn))
  have h11 : ConvolutionCommutesLaplacian η e := convolutionCommutesLaplacian_of_casimir hn he h2 h3 h4
  have h12 : SmoothVectorSpaceProperties η U J := smoothVectors_of_base B h2 h3
  have h13 : St_rel η e := borelJacquet_finite_dimension B he h2 h3 h4 h10 h12
  have h14 : St_hc η e := borelJacquet_hc B he h2 h3 h4 (borelJacquet_finite_vector_types hn he h2 h3 h4) h10 h11 h12 h13
  refine ⟨fun φ h ce => ?_, fun M p hp => @BorelJacquetFiniteDimension.fs_le _ _ _ _ _ _ _ (h13 M p hp).2.1 fun φ ⟨h, ce, l, z⟩ =>
    Submodule.subset_span (vv hn h3 h10 h11 h13 h (cc b h.finite) ce l hp z)⟩
  have c := cc b h.finite
  obtain ⟨M, l, -⟩ := common h3 c.2 c.2
  obtain ⟨p, hp, z⟩ := poly h2 h3 h4 fr c h.finite.compactFinite h.laplace
  exact (h14.1 φ).2 ⟨M, p, hp, vv hn h3 h10 h11 h13 h c ce l hp z⟩

end MainClauses.ArithmeticGeometry.Congruence.Spec
