import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.SmoothWeights
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Poisson

noncomputable section
namespace Automorphic.Abelian
open Finset MeasureTheory Filter GaussianFoundations.HeckeCharacters₂ Module Family
open scoped ContDiff FourierTransform
variable {κ E : Type} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {N : ℕ} {B : ℝ} {Φ : E → ℂ}

structure Test (K : Set E) (N : ℕ) (B : ℝ) (Φ : E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  support : tsupport Φ ⊆ K
  le (u) : ∀ i ≤ N, ‖iteratedFDeriv ℝ i Φ u‖ ≤ B

theorem Test.nonneg (h : Test K N B Φ) : 0 ≤ B := (norm_nonneg _).trans (h.le 0 0 zero_le)

theorem Test.compact (h : Test K N B Φ) (k : IsCompact K) : HasCompactSupport Φ := k.of_isClosed_subset (isClosed_tsupport _) h.support

theorem Test.comp (h : Test K N B Φ) (e : (κ → ℝ) →L[ℝ] E) : Test (e ⁻¹' K) N (B * (1 + ‖e‖) ^ N) (Φ ∘ e) where
  smooth := h.smooth.comp e.contDiff
  support := (tsupport_comp_subset_preimage _ e.continuous).trans (Set.preimage_mono h.support)
  le u i l := by
    have := h.nonneg
    grw [e.iteratedFDeriv_comp_right h.smooth _ (mod_cast le_top), ContinuousMultilinearMap.norm_compContinuousLinearMap_le, h.le _ i l, Fin.prod_const]
    gcongr B * ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) (by simp) _).trans (pow_le_pow_right₀ (by simp) l)

theorem exists_test (c : ContDiff ℝ ∞ Φ) (k : HasCompactSupport Φ) (N) : ∃ B, Test (tsupport Φ) N B Φ :=
  (eventually_deriv_le c k N).exists.imp fun _ h => ⟨c, le_rfl, fun u i l => h i l u⟩

theorem exists_test_mul [FiniteDimensional ℝ E] (c : ContDiff ℝ ∞ Φ) (k : HasCompactSupport Φ) {w : ℝ → ℂ} (d : ContDiff ℝ ∞ w) (l : HasCompactSupport w)
    {f : E → ℝ} (s : ContDiff ℝ ∞ f) (N) : ∃ B, ∀ H ≥ (1 : ℝ), ∀ r, |r| ≤ H → Test (tsupport Φ) N (B * H ^ N) fun u => Φ u * w (r * f u) := by
  obtain ⟨g, s, m, -, e⟩ := exists_cutoff k isOpen_univ (Set.subset_univ _) fun _ _ => s.contDiffAt
  obtain ⟨D, one, dΦ, dw, dg⟩ := ((eventually_ge_atTop 1).and ((eventually_deriv_le c k N).and
    ((eventually_deriv_le d l N).and (eventually_deriv_le s m N)))).exists
  refine ⟨2 ^ N * D * (N.factorial * D * D ^ N), fun H o r le => ?_⟩
  have t := s.const_smul r
  have big := one_le_mul_of_one_le_of_one_le o one
  have h (u) (i) (l : i ≤ N) : ‖iteratedFDeriv ℝ i (w ∘ fun u => r • g u) u‖ ≤ N.factorial * D * (H * D) ^ N :=
    (norm_iteratedFDeriv_comp_le d t (mod_cast le_top) u (fun j k => dw j (k.trans l) _) fun j a k => le_trans (by
      grw [iteratedFDeriv_const_smul_apply' (s.of_le (mod_cast le_top)).contDiffAt, norm_smul, Real.norm_eq_abs, le, dg j (k.trans l)])
      (le_self_pow₀ big (by omega))).trans (by gcongr)
  convert Test.mk (c.mul (d.comp t)) tsupport_mul_subset_left fun u => deriv_mul_le c (d.comp t) (dΦ · · u) (h u) using 1
  · ring
  ext u; by_cases m : u ∈ tsupport Φ
  exacts [by simp [e u m], by simp [image_eq_zero_of_notMem_tsupport m]]

theorem Test.hat_le {K} {Φ : (κ → ℝ) → ℂ} (h : Test K N B Φ) (k : IsCompact K) (y) : (1 + ‖y‖) ^ N * ‖hat Φ y‖ ≤ 4 ^ N * ((N + 1) * (B * volume.real K)) := by
  have := h.nonneg
  have key (n) (l : n ≤ N) (v) : |v ⬝ᵥ y| ^ n * ‖hat Φ y‖ ≤ ‖v‖ ^ n * 2 ^ N * ((N + 1) * (B * volume.real K)) := by
    have := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le (dotProductBilin ℝ ℝ (m := κ) (A := ℝ)).toContinuousBilinearMap (μ := volume) (K := 0) h.smooth
      (fun j i _ _ => ((continuous_norm.pow j).mul (h.smooth.continuous_iteratedFDeriv (mod_cast le_top)).norm).integrable_of_hasCompactSupport
        ((h.compact k).iteratedFDeriv i).norm.mul_left) (k := 0) (n := n) le_rfl le_top v y
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · simp [hat, VectorFourier.fourierIntegral, ec, Circle.smul_def, Real.fourierChar_apply, dotProduct_comm y]
    grw [sum_le_card_nsmul _ _ (B * volume.real K) fun p m => ?_]
    · simp; gcongr; simp
    obtain ⟨z, m⟩ : p.1 = 0 ∧ p.2 ≤ n := by grind
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun u o => by
      rw [Function.notMem_support.1 fun m => o (h.support (support_iteratedFDeriv_subset (𝕜 := ℝ) _ m))]; simp]
    exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const k.measure_lt_top fun u _ => by simpa [z] using h.le u _ (m.trans l))
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
  by_cases o : ‖y‖ ≤ 1
  · gcongr; linarith; simpa using key 0 zero_le 0
  classical
  obtain ⟨j, e⟩ : ∃ j, ‖y‖ ≤ |y j| := by simpa using (pi_norm_lt_iff (x := y) (r := ‖y‖) (by linarith)).not
  grw [show 1 + ‖y‖ ≤ 2 * |y j| by linarith, mul_pow, mul_assoc]
  gcongr _ * ?_
  simpa [Pi.norm_single] using key N le_rfl (Pi.single j 1)

theorem pt_injective {κ} : Function.Injective (pt (ι := κ)) := Int.cast_injective.comp_left

variable (κ) in
theorem exists_summable : ∃ d : ℕ, Summable fun m : κ → ℤ => ((1 + ‖pt m‖) ^ d)⁻¹ := by
  have := (ZLattice.summable_norm_pow_inv (.span ℤ (.range (Pi.basisFun ℝ κ))) _ (lt_add_one _)).comp_injective
    (i := fun m : κ → ℤ => ⟨pt m, (Basis.mem_span_iff_repr_mem ..).2 fun i => ⟨m i, rfl⟩⟩) fun _ _ e => pt_injective (Subtype.ext_iff.1 e)
  refine ⟨finrank ℤ (Submodule.span ℤ (.range (Pi.basisFun ℝ κ))) + 1, this.of_norm_bounded_eventually
    ((pt_injective.tendsto_cofinite.eventually (eventually_cofinite_ne 0)).mono fun m n => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity), ← inv_pow]
  change _ ≤ ‖pt m‖⁻¹ ^ _
  gcongr; simp

theorem poisson {Φ : (κ → ℝ) → ℂ} (c : Continuous Φ) (k : HasCompactSupport Φ) {τ} (s : Summable fun m => hat Φ (pt m - τ)) (x) :
    HasSum (fun m => hat Φ (pt m - τ) * ec ((pt m - τ) ⬝ᵥ x)) (∑' n, ec (τ ⬝ᵥ pt n) * Φ (x + pt n)) := by
  have f : Fast fun x => ec (τ ⬝ᵥ x) * Φ x := ⟨by fun_prop, fun A => by
    obtain ⟨C, h⟩ := (k.norm.mul_right (f' := fun x => Real.exp (A * ‖x‖))).exists_bound_of_continuous (by fun_prop)
    exact ⟨C, fun x => by simpa [Real.exp_neg, le_mul_inv_iff₀, Real.exp_pos] using h x⟩⟩
  have e (y) : hat (fun x => ec (τ ⬝ᵥ x) * Φ x) y = hat Φ (y - τ) := by simp [hat, ← mul_assoc, ← additiveCharacter_add₂, neg_add_eq_sub]
  convert (f.poisson (by simpa only [e]) x).mul_right (ec (-(τ ⬝ᵥ x))) using 1
  · simp [e, mul_assoc, ← additiveCharacter_add₂, sub_eq_add_neg]
  · simp [← tsum_mul_right, mul_right_comm _ (Φ _), ← additiveCharacter_add₂]

theorem exists_coefficients (e : (κ → ℝ) ≃L[ℝ] E) (k : IsCompact K) (A : ℕ) : ∃ N C, ∀ {B Φ}, Test K N B Φ → ∀ τ : κ → ℝ, ‖τ‖ ≤ 1 → ∃ c : (κ → ℤ) → ℂ,
    (∃ S ≤ C * B, HasSum (fun m => ‖c m‖ * (1 + ‖pt m - τ‖) ^ A) S) ∧
      ∀ x, HasSum (fun m => c m * ec ((pt m - τ) ⬝ᵥ e.symm x)) (∑' n, ec (τ ⬝ᵥ pt n) * Φ (x + e (pt n))) := by
  obtain ⟨d, S, s⟩ := exists_summable κ
  refine ⟨A + d, 2 ^ d * 4 ^ (A + d) * (A + d + 1) * (1 + ‖e.toContinuousLinearMap‖) ^ (A + d) * volume.real (e ⁻¹' K) * S, fun {B Φ} h τ o => ?_⟩
  replace k : IsCompact (e ⁻¹' K) := e.toHomeomorph.isCompact_preimage.2 k
  replace h : Test (e ⁻¹' K) _ _ _ := h.comp e.toContinuousLinearMap
  have le (m) : ‖hat (Φ ∘ e.toContinuousLinearMap) (pt m - τ)‖ * (1 + ‖pt m - τ‖) ^ A ≤ 2 ^ d * _ * ((1 + ‖pt m‖) ^ d)⁻¹ :=
    (le_mul_inv_iff₀ (by positivity)).2 <| le_trans (by
      grw [show 1 + ‖pt m‖ ≤ 2 * (1 + ‖pt m - τ‖) by linarith [norm_sub_norm_le (pt m) τ, norm_nonneg (pt m - τ)], mul_pow]; exact le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (h.hat_le k (pt m - τ)) (by positivity))
  have t := Summable.of_nonneg_of_le (fun _ => by positivity) le (s.summable.mul_left _)
  refine ⟨_, ⟨_, (hasSum_le le t.hasSum (s.mul_left _)).trans_eq (by push_cast; ring), t.hasSum⟩, fun x => ?_⟩
  simpa using poisson h.smooth.continuous (h.compact k) (t.of_norm_bounded fun _ => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by simp))) (e.symm x)

end Automorphic.Abelian
