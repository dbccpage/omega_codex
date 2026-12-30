import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.AdelicModels
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms

open NumberField MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (jG tG jG_tG_eq_self)
open RankinSelbergTheory (Sm RightDerivativesBounded₂ IsSmoothBoundedCuspidal rI ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF)
open RankinSelbergTheory.PoleAnalysis.PoleEstimates (RightMulCLM Rm_apply rightMul_one₂ continuous_rightMul)
open scoped ContDiff Matrix.Norms.Operator

namespace FontaineMazurTheory.Automorphy.Bridges

theorem eventually_norm_iteratedFDeriv_difference_le {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (i : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ X : A, N * ‖X - 1‖ ≤ 1 → ∀ (B : ℝ) (f : A → ℂ), ContDiffOn ℝ ∞ f {M | IsUnit M} →
      ‖iteratedFDeriv ℝ i f 1‖ ≤ B → (∀ z : Aˣ, ‖iteratedFDeriv ℝ (i + 1) f z‖ ≤ B * ‖((z⁻¹ : Aˣ) : A)‖ ^ (i + 1)) →
      ‖iteratedFDeriv ℝ i (fun M => f (RightMulCLM X M + 0) - f M) 1‖ ≤ N * ‖X - 1‖ * B := by
  let T : A → _ := fun X => ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) fun _ : Fin i => RightMulCLM X
  have smooth : ContDiff ℝ 1 T := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin i => A) (fun _ : Fin i => A) ℂ).contDiff.comp
      (contDiff_pi.2 fun _ => (ContinuousLinearMap.mul ℝ A).flip.contDiff)
  have one (B) : T 1 B = B := by ext v; simp only [T, rightMul_one₂]; rfl
  have units : IsOpen {M : A | IsUnit M} := Units.isOpen
  obtain ⟨c, hc⟩ := (smooth.differentiable one_ne_zero 1).isBigO_sub.bound
  have inv : ContinuousAt (Ring.inverse : A → A) 1 := by simpa using NormedRing.inverse_continuousAt (1 : Aˣ)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.1 ((units.eventually_mem isUnit_one).and
    ((inv.norm.eventually_le_const (lt_add_one _)).and
      (((smooth.continuous.tendsto 1).norm.eventually_le_const (lt_add_one _)).and hc)))
  filter_upwards [eventually_ge_atTop ((‖T 1‖ + 1) * (‖Ring.inverse (1 : A)‖ + 1) ^ (i + 1) + c),
    eventually_gt_atTop r⁻¹] with N large big X hX B f hf h0 h1
  have B0 := (norm_nonneg _).trans h0
  have mem : X ∈ Metric.ball (1 : A) r := mem_ball_iff_norm.2 <| lt_of_mul_lt_mul_left
    (hX.trans_lt ((inv_lt_iff_one_lt_mul₀ r0).1 big)) ((inv_pos.2 r0).trans big).le
  obtain ⟨unit, -, nT, dT⟩ := hr X mem
  have mean : ‖iteratedFDeriv ℝ i f X - iteratedFDeriv ℝ i f 1‖ ≤ B * (‖Ring.inverse (1 : A)‖ + 1) ^ (i + 1) * ‖X - 1‖ := by
    refine (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz => ?_) (fun z hz => ?_)
      (Metric.mem_ball_self r0) mem
    · exact (RankinSelbergTheory.A1.contDiffAt_iteratedFDeriv_smooth (RankinSelbergTheory.A1.at_of units hf (hr z hz).1) i).differentiableAt (by simp)
    · obtain ⟨⟨y, rfl⟩, b, -⟩ := hr z hz
      rw [Ring.inverse_unit] at b
      grw [norm_fderiv_iteratedFDeriv, h1, b]
  have e : RightMulCLM X 1 + 0 = X := by simp [Rm_apply]
  have hx : RightMulCLM X 1 + 0 ∈ {M : A | IsUnit M} := by rwa [e]
  have f2 : ContDiffAt ℝ ∞ (fun M => f (RightMulCLM X M + 0)) 1 :=
    ContDiffAt.comp (f := fun M => RightMulCLM X M + 0) 1 (RankinSelbergTheory.A1.at_of units hf hx) (by fun_prop)
  rw [show (fun M => f (RightMulCLM X M + 0) - f M) = (fun M => f (RightMulCLM X M + 0)) - f from rfl,
    iteratedFDeriv_sub_apply (f2.of_le (RankinSelbergTheory.A1.le_inf i)) ((RankinSelbergTheory.A1.at_of units hf isUnit_one).of_le (RankinSelbergTheory.A1.le_inf i)),
    RankinSelbergTheory.A1.iteratedFDeriv_comp_affine units hf _ _ hx i, e]
  generalize iteratedFDeriv ℝ i f 1 = A₀, iteratedFDeriv ℝ i f X = A₁ at *
  have split : A₁.compContinuousLinearMap (fun _ => RightMulCLM X) - A₀ = T X (A₁ - A₀) + (T X - T 1) A₀ := by
    rw [_root_.sub_apply, one, map_sub]
    exact (sub_add_sub_cancel ..).symm
  rw [split]
  refine (norm_add_le_of_le ((T X).le_of_opNorm_le_of_le nT mean) ((T X - T 1).le_of_opNorm_le_of_le dT h0)).trans ?_
  grw [← large]
  exact le_of_eq (by ring)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem eventually_derivBound_difference (k : ℕ) : ∀ᶠ N : ℝ in atTop, ∀ (φ : RankinSelbergTheory.G K n → ℂ) B x, Sm φ → RightDerivativesBounded₂ (k + 1) B φ →
    N * ‖rI x - 1‖ ≤ 1 → RightDerivativesBounded₂ k (N * ‖rI x - 1‖ * B) fun g => φ (g * (x, 1)) - φ g := by
  filter_upwards [(Set.finite_Iic k).eventually_all.2 fun i _ =>
    eventually_norm_iteratedFDeriv_difference_le (A := ArchimedeanMatrixAlgebra₂ K n) i] with N hN φ B x hs h hx i hi g
  rw [((RankinSelbergTheory.PoleAnalysis.PoleEstimates.lc_sub φ g x).iteratedFDeriv ℝ i).eq_of_nhds]
  refine hN i hi _ hx B _ ?_ (h i (by omega) g) fun z => ?_
  · rw [← RankinSelbergTheory.A1.range_matrixRealisation]; exact hs g
  obtain ⟨y, e⟩ : (z : ArchimedeanMatrixAlgebra₂ K n) ∈ Set.range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := by rw [RankinSelbergTheory.A1.range_matrixRealisation]; exact z.isUnit
  have : ((z⁻¹ : (ArchimedeanMatrixAlgebra₂ K n)ˣ) : ArchimedeanMatrixAlgebra₂ K n) = rI y⁻¹ := Units.inv_eq_of_mul_eq_one_right (by rw [← e, ← map_mul]; simp)
  rw [this, ← e]
  exact RankinSelbergTheory.A1.norm_iteratedFDeriv_lc_le_of_sem hs h (by omega) g y

theorem norm_le_of_derivBound {φ : RankinSelbergTheory.G K n → ℂ} {k : ℕ} {B : ℝ} (h : RightDerivativesBounded₂ k B φ) (g : RankinSelbergTheory.G K n) : ‖φ g‖ ≤ B := by
  have := h 0 k.zero_le g
  rwa [norm_iteratedFDeriv_zero, ← map_one rI, RankinSelbergTheory.A1.localChart_matrixRealisation, Prod.mk_one_one, mul_one] at this

theorem norm_infinitePart_sub_one_le_displacement (u : G K n) : ‖rI (tG u).1 - 1‖ ≤ displacement u := by
  have d0 := displacement_nonneg u
  have key {𝕜 : Type} [NormedField 𝕜] (f : Adele K →+* 𝕜) (hf : ∀ x, ‖f x‖ ≤ ‖x.1‖) :
      ‖f.mapMatrix u.val - 1‖ ≤ displacement u := by
    rw [← map_one f.mapMatrix, ← map_sub, linfty_opNorm_def]
    refine (NNReal.coe_le_coe (r₂ := ⟨_, d0⟩)).2 (Finset.sup_le fun i _ => NNReal.coe_le_coe.1 ?_)
    push_cast
    exact (Finset.sum_le_sum fun j _ => hf _).trans (sum_le_archNorm (u.val - 1) i)
  exact max_le ((pi_norm_le_iff_of_nonneg d0).2 fun w => key (LocalHarmonicAnalysis.FlathNumberField.eR w) fun x =>
      (norm_le_pi_norm x.1.1 w).trans (norm_fst_le x.1))
    ((pi_norm_le_iff_of_nonneg d0).2 fun w => key (LocalHarmonicAnalysis.FlathNumberField.eC w) fun x => (norm_le_pi_norm x.1.2 w).trans (norm_snd_le x.1))

theorem eventually_oscillation_of_derivBound {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (m : ℕ) :
    ∀ᶠ N in divisible, ∀ φ B, Sm φ → RightDerivativesBounded₂ m B φ → RankinSelbergTheory.Fix U φ → HasOscillation N m B fun g => φ (tG g) := by
  induction m with
  | zero => exact .of_forall fun N φ B _ h _ g => norm_le_of_derivBound h _
  | succ m ih =>
    have level : {u : G K n | (tG u).2 ∈ U} ∈ 𝓝 1 := (hU.preimage continuous_modelTransfer.snd).mem_nhds (by simp [modelTransfer_one])
    filter_upwards [ih, eventually_near_subset level, (tendsto_natCast_atTop_atTop.mono_left divisible_le_atTop).eventually
      (eventually_derivBound_difference (K := K) (n := n) m)] with N ih level step φ B hs h fix
    refine ⟨fun g => norm_le_of_derivBound h _, fun u hu => ?_⟩
    have le := mul_le_mul_of_nonneg_left (norm_infinitePart_sub_one_le_displacement u) N.cast_nonneg
    refine (ih (fun g => φ (g * ((tG u).1, 1)) - φ g) _ (fun g => (RankinSelbergTheory.A1.smoothFunction_rightTranslate hs ((tG u).1, 1) g).sub (hs g))
      (step φ B _ hs h (le.trans hu.2)) fun y hy g => ?_).congr (fun g => ?_)
      (mul_le_mul_of_nonneg_right le ((norm_nonneg _).trans (norm_le_of_derivBound h 1)))
    · simp only [fix y hy g, ← fix y hy (g * ((tG u).1, 1))]
      simp only [mul_assoc, Prod.mk_mul_mk, one_mul, mul_one]
    · beta_reduce
      rw [← fix _ (level hu) (tG g * _), modelTransfer_mul, mul_assoc, Prod.fst_mul_snd]

theorem exists_eventually_hasOscillation {φ : RankinSelbergTheory.G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) (m : ℕ) : ∃ B, ∀ᶠ N in divisible, HasOscillation N m B fun g => φ (tG g) :=
  let ⟨_, hU, fix⟩ := h.lev
  (h.bd m).imp fun B hB => (eventually_oscillation_of_derivBound hU m).mono fun _ k => k φ B h.sm hB fix

end FontaineMazurTheory.Automorphy.Bridges
