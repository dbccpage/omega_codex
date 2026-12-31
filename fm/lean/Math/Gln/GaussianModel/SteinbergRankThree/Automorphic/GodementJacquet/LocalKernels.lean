import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalHaar
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.Basic
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open NumberField GaussianFoundations.Ideles Filter Topology Set Function
open MeasureTheory hiding integral
open scoped FourierTransform SchwartzMap ContDiff

variable [Datum]

section
variable {K : Type} [NormedField K] [ProperSpace K] [Algebra E K] (χ : Char K) (s : ℂ) (g h : (Alg K)ˣ)

@[simp] theorem norm_weight : ‖weight χ s g‖ = ‖reducedNorm₂ g.1‖ ^ s.re := by
  simp [weight, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (reducedNorm_unit_ne_zero g))]

@[fun_prop] theorem continuous_weight : Continuous (weight χ s) :=
  (continuous_subtype_val.comp (χ.continuous.comp continuous_det)).mul (.cpow (by fun_prop) continuous_const (by simp))

@[simp] theorem weight_one : weight χ s 1 = 1 := by simp [weight]

theorem weight_mul : weight χ s (g * h) = weight χ s g * weight χ s h := by
  simp [weight, Complex.mul_cpow_ofReal_nonneg, mul_mul_mul_comm]

theorem weight_add (z) : weight χ (s + z) g = weight χ s g * (‖reducedNorm₂ g.1‖ : ℂ) ^ z := by simp [weight, Complex.cpow_add, mul_assoc]

theorem weight_twist (t : ℝ) : weight (twist χ t) s g = weight χ (s + t * Complex.I) g := by
  rw [weight_add]; simp [weight, coe_twist, mul_right_comm]

theorem weight_inv_mul : weight χ⁻¹ (-s) g * weight χ s g = 1 := by
  show (((χ (det g))⁻¹ : Circle) : ℂ) * _ * _ = _
  rw [weight, mul_mul_mul_comm]; simp [Complex.cpow_neg]

theorem direct_twist (t : ℝ) (Φ) : direct (twist χ t) s Φ = direct χ (s + t * Complex.I) Φ := by ext; simp [direct, weight_twist, add_right_comm]
theorem dual_twist (t : ℝ) (e Φ) : dual e (twist χ t) s Φ = dual e χ (s + t * Complex.I) Φ := by ext; simp [dual, weight_twist, add_sub_right_comm]
theorem direct_add (z Φ) : direct χ (s + z) Φ g = direct χ s Φ g * (‖reducedNorm₂ g.1‖ : ℂ) ^ z := by rw [direct, add_right_comm, weight_add, direct, mul_assoc]
theorem dual_add (z e Φ) : dual e χ (s + z) Φ g = dual e χ s Φ g * (‖reducedNorm₂ g.1‖ : ℂ) ^ z := by rw [dual, add_sub_right_comm, weight_add, dual, mul_assoc]

theorem integrable_dual_of [IsLocal K] {e Φ} (i : Integrable fun ξ => ‖reducedNorm₂ ξ‖ ^ (-1 - s.re) • transform (R := K) e Φ ξ) : Integrable (dual e χ s Φ) := by
  have p (g : (Alg K)ˣ) : 0 < ‖reducedNorm₂ g.1‖ := by simp
  convert (integrable_inv (integrable_units i)).mul_bdd (c := 1) (continuous_weight χ (s - s.re)).aestronglyMeasurable (by simp) using 2 with g
  rw [dual, show s - 2 = s - s.re + (s.re - 2 : ℝ) by simp, weight_add, ← Complex.ofReal_cpow (p g).le, smul_smul, ← Real.rpow_natCast,
    ← Real.rpow_add (p _), reducedNorm_unit_inv, norm_inv, ← Real.rpow_neg_eq_inv_rpow, Complex.real_smul]
  ring_nf

end

theorem exists_pow_trivial {v : Place E} (χ : Char (v.adicCompletion E)) : ∃ n : ℕ, ∀ u, ‖u.1‖ = 1 → ‖u.1 - 1‖ ≤ (pnorm v : ℝ)⁻¹ ^ n → χ u = 1 := by
  have : ∀ᶠ u in 𝓝 1, χ u ∈ Circle.centeredArc (Real.pi / 2) := χ.continuous.continuousAt.eventually_mem
    ((Circle.isOpen_centeredArc _).mem_nhds ⟨0, by simp [Real.pi_pos], by simp⟩)
  rw [Units.isEmbedding_val₀.nhds_eq_comap] at this
  obtain ⟨r, p, h⟩ := (Metric.nhds_basis_ball.comap _).eventually_iff.1 this
  refine (exists_pow_lt v p).imp fun n l u a b => Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ => ?_
  exact map_pow χ u k ▸ h (mem_ball_iff_norm.2 ((near _ p).pow_mem (x := u) ⟨a, b.trans_lt l⟩ k).2)

theorem eventually_char {v : Place E} (χ : Char (v.adicCompletion E)) (s : ℂ) (a) : ∀ᶠ b in 𝓝 a, χ b * (‖b.1‖ : ℂ) ^ s = χ a * (‖a.1‖ : ℂ) ^ s := by
  obtain ⟨n, h⟩ := exists_pow_trivial χ
  rw [← map_mul_left_nhds_one, eventually_map]
  filter_upwards [(near _ (pow_pos (inv_pos.2 (pnorm_pos v)) n)).mem_nhds_one] with u m
  simp [h u m.1 m.2.le, m.1]

omit [Datum] in
theorem exists_frequency (χ : Char ℝ) : ∃ τ : ℝ, ∀ a : ℝˣ, 0 < a.1 → χ a = Circle.exp (τ * Real.log a) := by
  let f (t : ℝ) : ℝˣ := .mk0 _ (Real.exp_ne_zero t)
  obtain ⟨l, h⟩ := GaussianFoundations.HeckeCharacters₂.exists_linear (E := ℝ) ⟨χ ∘ f, by simp [f], by simp [f, Real.exp_add]⟩
    (χ.continuous.comp (f := f) (Units.isEmbedding_val₀.continuous_iff.2 Real.continuous_exp))
  exact ⟨l 1, fun a p => by rw [mul_comm, ← smul_eq_mul, ← map_smul]; simpa [f, Real.exp_log p] using h (Real.log a)⟩

open Classical in
def quasi {K : Type} [NormedField K] (χ : Char K) (s : ℂ) (a : K) : ℂ := if h : a = 0 then 0 else χ (.mk0 a h) * (‖a‖ : ℂ) ^ s

omit [Datum] in
theorem quasi_val {K : Type} [NormedField K] (χ : Char K) (s) (a : Kˣ) : quasi χ s a = χ a * (‖a.1‖ : ℂ) ^ s := by simp [quasi]

omit [Datum] in
theorem quasi_mul {K : Type} [NormedField K] (χ : Char K) (s) (a b : K) : quasi χ s (a * b) = quasi χ s a * quasi χ s b := by
  by_cases p : a = 0 <;> by_cases q : b = 0 <;> simp [quasi, p, q, Complex.mul_cpow_ofReal_nonneg, mul_mul_mul_comm]

theorem reducedNorm_one_add_smul {K : Type} [Field K] [Algebra E K] (a : K) (x : Alg K) : reducedNorm₂ (1 + a • x) = 1 + a * (trd x + a * (reducedMiddleCoeff x + a * reducedNorm₂ x)) := by
  have := charZero_of_injective_algebraMap (algebraMap E K).injective
  simp only [reducedNorm_apply, reducedMiddleCoeff, pow_succ, pow_zero, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, map_add, map_smul, reducedTrace_one₂,
    smul_eq_mul, map_inv₀, map_ofNat]
  ring

theorem eventually_quasi {v : Place E} (χ : Char (v.adicCompletion E)) (s) {a} (u : IsUnit a) : ∀ᶠ b in 𝓝 a, quasi χ s b = quasi χ s a := by
  obtain ⟨a, rfl⟩ := u
  rw [← Units.isOpenEmbedding_val.map_nhds_eq, eventually_map]; simpa only [quasi_val] using eventually_char χ s a

omit [Datum] in
theorem contDiffAt_quasi (χ : Char ℝ) (s) {a} (u : IsUnit a) : ContDiffAt ℝ ∞ (quasi χ s) a := by
  obtain ⟨a, rfl⟩ := u
  obtain ⟨τ, t⟩ := exists_frequency χ
  refine .congr_of_eventuallyEq (f := fun x : ℝ => quasi χ s a * Complex.exp (Real.log (x / a) * (τ * Complex.I + s)))
    (contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.comp_contDiffAt _ ((contDiffAt_id.div_const _).log (by simp))).mul contDiffAt_const).cexp) ?_
  rw [EventuallyEq, ← Units.isOpenEmbedding_val.map_nhds_eq, ← map_mul_left_nhds_one, eventually_map, eventually_map]
  filter_upwards [Units.continuous_val.continuousAt.eventually (lt_mem_nhds (b := (1 : ℝˣ).1) one_pos)] with u l
  rw [quasi_val, quasi_val, map_mul, t u l, Units.val_mul, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _),
    Real.norm_of_nonneg l.le, Complex.cpow_def_of_ne_zero (x := u.1) (by simp), ← Complex.ofReal_log l.le, mul_add, Complex.exp_add]
  simp; ring_nf

theorem Local.e_eq_one {v : Place E} {a : v.adicCompletion E} (h : ‖a‖ ≤ 1) : (prime v).e a = 1 := Automorphic.Tate.psi_adeleAt h

theorem exists_annihilator (v : Place E) : ∃ C, ∀ (a : v.adicCompletion E) (ξ : Alg (v.adicCompletion E)),
    (∀ x, ‖Alg.coords x‖ ≤ ‖a‖ → (Local.prime v).e (trd (x * ξ)) = 1) → ‖a‖ * ‖Alg.coords ξ‖ ≤ C := by
  obtain ⟨b, n⟩ := Automorphic.Tate.exists_psi_adeleAt_ne v
  choose c h using Alg.exists_repr_eq
  let d (i) := Alg.coords (b • Alg.of (v.adicCompletion E) (c i))
  refine ⟨‖d‖, fun a ξ k => ?_⟩
  rw [← norm_smul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  refine fun i => le_trans (not_lt.1 fun l => n ?_) (norm_le_pi_norm d i)
  have z : Alg.coords ξ i ≠ 0 := right_ne_zero_of_mul (norm_pos_iff.1 ((norm_nonneg _).trans_lt l))
  have := k ((Alg.coords ξ i)⁻¹ • b • Alg.of _ (c i)) (by
    rw [map_smul, norm_smul, norm_inv, inv_mul_le_iff₀' (norm_pos_iff.2 z), ← norm_mul]; exact l.le)
  rwa [smul_smul, smul_mul_assoc, map_smul, reducedTrace_comm, ← h, ← Alg.coords_apply, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ z, one_mul] at this

theorem Local.e_real (w a) : (real w).e a = 𝐞 a := by
  classical
  refine (Automorphic.Tate.psi_withArch _).trans ?_
  simp [Automorphic.Tate.tr_apply]

section
variable [Algebra E ℝ]

abbrev Nine := EuclideanSpace ℝ (Fin 9)

def toNine : Alg ℝ ≃L[ℝ] Nine := Alg.coords.trans (EuclideanSpace.equiv _ ℝ).symm

theorem exists_fourier : ∃ (c : ℝ) (L : Alg ℝ ≃L[ℝ] Nine), c ≠ 0 ∧ ∀ (f : Nine → ℂ) ξ, transform 𝐞 (f ∘ toNine) ξ = c * 𝓕 f (L ξ) := by
  let L : Alg ℝ →ₗ[ℝ] Nine := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ .pi fun i => -trd ∘ₗ .mulLeft ℝ (Alg.of ℝ (basisD i))
  have e (x ξ : Alg ℝ) : trd (x * ξ) = -inner ℝ (toNine x) (L ξ) := by
    conv_lhs => rw [← Alg.sum_coord x]
    simp [Finset.sum_mul, L, toNine, PiLp.inner_apply, mul_comm]
  have i : Injective L := (injective_iff_map_eq_zero _).2 fun ξ z => Alg.eq_zero_of_reducedTrace fun d => by rw [reducedTrace_comm, e, z]; simp
  let M := L.linearEquivOfInjective i (by simp)
  have := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := Nine)
  refine ⟨Measure.addHaarScalarFactor (volume.map toNine) (volume : Measure Nine), ⟨M, IsModuleTopology.continuous_of_linearMap L,
    IsModuleTopology.continuous_of_linearMap M.symm.toLinearMap⟩, by simpa using (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', fun f ξ => ?_⟩
  rw [Real.fourier_eq, ← Complex.real_smul, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← Measure.isAddLeftInvariant_eq_smul]
  refine .trans ?_ (toNine.toHomeomorph.measurableEmbedding.integral_map _).symm
  simp only [transform, e, mul_comm _ (𝐞 _ : ℂ)]; rfl

theorem integrable_nine {V : Type} [NormedAddCommGroup V] (L : Alg ℝ ≃L[ℝ] Nine) {f : Nine → V} (i : Integrable f) : Integrable fun x => f (L x) := by
  refine Integrable.comp_measurable (g := f) ?_ L.continuous.measurable
  rw [Measure.isAddLeftInvariant_eq_smul (volume.map L) volume]
  exact i.smul_measure_nnreal

theorem reducedNorm_mem_subalgebra (L : Alg ℝ ≃L[ℝ] Nine) {A : Subalgebra ℝ (Nine → ℝ)} (h : ∀ l : Nine →L[ℝ] ℝ, ⇑l ∈ A) : (fun y => reducedNorm₂ (L.symm y)) ∈ A := by
  have t (n : ℕ) (c : Alg ℝ) : (fun y => trd (L.symm y ^ n * c)) ∈ A := by
    induction n generalizing c with
    | zero => simp only [pow_zero, one_mul]; exact A.algebraMap_mem (trd c)
    | succ n k =>
      convert A.sum_mem (t := .univ) fun i _ => A.mul_mem (h (.proj i ∘L (L.symm.trans Alg.coords).toContinuousLinearMap)) (k (Alg.of ℝ (basisD i) * c)) with y
      rw [pow_succ, mul_assoc]
      nth_rw 2 [← Alg.sum_coord (L.symm y)]
      simp [Finset.sum_mul, Finset.mul_sum]
  convert A.smul_mem (add_mem (sub_mem (pow_mem (t 1 1) 3) (mul_mem (A.smul_mem (t 1 1) 3) (t 2 1))) (A.smul_mem (t 3 1) 2)) (algebraMap E ℝ 6⁻¹) with y
  simp [reducedNorm_apply, mul_assoc]

theorem integrable_schwartz (L : Alg ℝ ≃L[ℝ] Nine) (f : 𝓢(Nine, ℂ)) (n : ℕ) : Integrable fun ξ => ‖reducedNorm₂ ξ‖ ^ n • f (L ξ) := by
  have t : HasTemperateGrowth fun y => reducedNorm₂ (L.symm y) := reducedNorm_mem_subalgebra L (A :=
    {carrier := {f | f.HasTemperateGrowth}, mul_mem' := .mul, add_mem' := .add, algebraMap_mem' := .const}) (·.hasTemperateGrowth)
  refine (integrable_nine L (f.smulLeftCLM ℂ fun y => reducedNorm₂ (L.symm y) ^ n).integrable).mono (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun ξ => ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply (g := fun y => reducedNorm₂ (L.symm y) ^ n) (t.pow n)]; simp

theorem contDiff_reducedNorm : ContDiff ℝ ∞ fun y : Fin 9 → ℝ => reducedNorm₂ (Alg.coords.symm y) :=
  have n : ContDiff ℝ ∞ fun y => reducedNorm₂ (toNine.symm y) := reducedNorm_mem_subalgebra toNine (A :=
    {carrier := {f | ContDiff ℝ ∞ f}, mul_mem' a b := ContDiff.mul (𝕜 := ℝ) (n := ∞) a b, add_mem' a b := ContDiff.add (𝕜 := ℝ) (n := ∞) a b,
      algebraMap_mem' r := contDiff_const (𝕜 := ℝ) (E := Nine) (n := ∞) (c := r)}) fun l => l.contDiff (n := ∞)
  (n.comp (EuclideanSpace.equiv (Fin 9) ℝ).symm.contDiff :)

theorem decay_real {Φ : Alg ℝ → ℂ} (d : ContDiff ℝ ∞ fun y => Φ (Alg.coords.symm y)) (k : HasCompactSupport Φ) (n : ℕ) :
    Integrable fun ξ => ‖reducedNorm₂ ξ‖ ^ n • transform 𝐞 Φ ξ := by
  obtain ⟨c, L, -, e⟩ := exists_fourier
  have d := d.comp (EuclideanSpace.equiv _ ℝ).contDiff
  let f : 𝓢(Nine, ℂ) := (k.comp_homeomorph toNine.symm.toHomeomorph).toSchwartzMap d
  rw [show Φ = f ∘ toNine from funext fun x => congrArg Φ (toNine.symm_apply_apply x).symm]
  simpa only [e, mul_smul_comm, SchwartzMap.fourier_coe] using (integrable_schwartz L (𝓕 f) n).const_mul c

end

end SteinbergRankThree.Analysis.Standard
