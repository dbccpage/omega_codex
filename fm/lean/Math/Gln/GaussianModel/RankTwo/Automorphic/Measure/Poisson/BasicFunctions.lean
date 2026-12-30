import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.SummationFormula

noncomputable section
namespace Automorphic.Tate
open NumberField GaussianFoundations.Ideles Matrix Filter Topology
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical SchwartzMap FourierTransform
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {N : ℕ}

theorem sq_le_tr (y : mixedSpace F) : ‖y‖ ^ 2 ≤ tr (y * star y) := by
  have e : tr (y * star y) = ∑ w, ‖y.1 w‖ ^ 2 + (∑ w, ‖y.2 w‖ ^ 2 + ∑ w, ‖y.2 w‖ ^ 2) := by
    simp only [Complex.sq_norm]; simp [tr_apply, two_mul, sq, Complex.normSq_apply]
  rw [e, ← Real.le_sqrt (norm_nonneg _) (by positivity), norm_prod_le_iff]
  constructor <;> refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => Real.le_sqrt_of_sq_le ?_
  · exact le_add_of_le_of_nonneg (Finset.single_le_sum (fun w _ => sq_nonneg ‖y.1 w‖) (Finset.mem_univ w)) (by positivity)
  · rw [← add_assoc]; exact le_add_of_nonneg_of_le (by positivity) (Finset.single_le_sum (fun w _ => sq_nonneg ‖y.2 w‖) (Finset.mem_univ w))

theorem sq_le_tr_pi (y : ι → mixedSpace F) : ‖y‖ ^ 2 ≤ tr (y ⬝ᵥ star y) := by
  refine le_trans ?_ ((Finset.sum_le_sum fun i _ => sq_le_tr (y i)).trans (map_sum tr ..).ge)
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ => sq_nonneg ‖y i‖) (Finset.mem_univ i))

instance isAddHaar_arch : (volume : Measure (ι → mixedSpace F)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure (mixedSpace F))

set_option synthInstance.maxSize 512 in
theorem decay_arch (f : 𝓢(ι → mixedSpace F, ℂ)) (k : ℕ) : ∃ C, ∀ η, (1 + ‖η‖) ^ k * ‖∫ u, f u * 𝐞 (-tr (η ⬝ᵥ u))‖ ≤ C := by
  let L : (ι → mixedSpace F) →L[ℝ] (ι → mixedSpace F) →L[ℝ] ℝ := ((dotProductBilin ℝ ℝ).flip.compr₂ (tr (F := F)).toLinearMap).toContinuousBilinearMap
  have e (η) : ∫ u, f u * 𝐞 (-tr (η ⬝ᵥ u)) = VectorFourier.fourierIntegral 𝐞 volume L.toLinearMap₁₂ f η := congrArg _ (funext fun _ => mul_comm ..)
  have key (k : ℕ) : ∃ C, ∀ η, |tr (η ⬝ᵥ star η)| ^ k * ‖iteratedFDeriv ℝ 0 (VectorFourier.fourierIntegral 𝐞 volume L.toLinearMap₁₂ f) η‖ ≤ ‖star η‖ ^ k * C :=
    ⟨_, fun η => (VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le L (K := ⊤) (f.smooth ⊤)
      (fun k n _ _ => f.integrable_pow_mul_iteratedFDeriv volume k n) le_top le_top (star η) η).trans_eq (by rw [mul_assoc, mul_assoc])⟩
  simp only [norm_iteratedFDeriv_zero, ← e, norm_star] at key
  obtain ⟨⟨B, p⟩, C, q⟩ := And.intro (key 0) (key k)
  simp only [pow_zero, one_mul] at p
  refine ⟨(1 + 1) ^ k * max B C, fun η => ?_⟩
  obtain l | l := le_total ‖η‖ 1
  · grw [l, p, ← le_max_left]
  specialize q η
  grw [← le_abs_self, ← sq_le_tr_pi, sq, mul_pow, mul_assoc, mul_le_mul_iff_right₀ (by positivity)] at q
  · grw [← le_max_right, ← q, ← mul_assoc, ← mul_pow]; gcongr; linarith
  · exact (sq_nonneg _).trans (sq_le_tr_pi η)

theorem coe_psi_split (z : Adele F) : (psi z : ℂ) = 𝐞 (tr (arch z)) * psi (withArch 0 z) := by
  rw [← psi_withArch, ← coe_psi_add]; congr; apply Adele.ext <;> simp

theorem Bruhat.of_slices {Φ : (ι → Adele F) → ℂ} (n : N ≠ 0) (s : ∀ y, Φ y ≠ 0 → ∀ i, N * y i ∈ integral F)
    (p : ∀ y u, (∀ i, u i ∈ small F N 0) → Φ (y + u) = Φ y)
    (h : ∀ y : ι → Adele F, ∃ f : 𝓢(ι → mixedSpace F, ℂ), ∀ u, Φ (fun i => withArch (u i) (y i)) = f u) : Bruhat Φ := by
  choose f e using h
  have val (y) : Φ y = f y fun i => arch (y i) := by simp [← e]
  have near (y) : ∀ᶠ z in 𝓝 y, f z = f y := by
    filter_upwards [eventually_all.2 fun i => ((continuous_apply i).sub (continuous_const (y := y i))).continuousAt (x := y)
      ((isOpen_multiples n).mem_nhds (by simp))] with z m
    ext u
    rw [← e, ← e y, ← p (fun i => withArch (u i) (y i)) (fun i => withArch 0 (z i - y i)) fun i => ⟨by simp, m i⟩]
    congr; ext1; apply Adele.ext <;> simp
  let S := Set.univ.pi fun _ : ι => {z : Adele F | N * z ∈ integral F}
  have fin : (f '' S).Finite := by
    have := isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ : ι => isCompact_nat_mul (F := F) n 0)
    refine (@IsLocallyConstant.range_finite _ _ _ this _ (((IsLocallyConstant.iff_eventually_eq f).2 near).comp_continuous continuous_subtype_val)).subset ?_
    rintro _ ⟨y, m, rfl⟩
    exact ⟨⟨fun i => withArch 0 (y i), fun i t => ⟨by simp, m i t⟩⟩, by ext; simp [← e]⟩
  have bound {P : _ → (ι → mixedSpace F) → ℝ} (h : ∀ g, ∃ C, ∀ u, P g u ≤ C) : ∃ C ≥ 0, ∀ y ∈ S, ∀ u, P (f y) u ≤ C := by
    choose C l using h
    obtain ⟨B, p, b⟩ := (fin.image C).bddAbove.exists_ge 0
    exact ⟨B, p, fun y m u => (l _ u).trans (b _ ⟨_, ⟨y, m, rfl⟩, rfl⟩)⟩
  have r : Rapid Φ := by
    refine ⟨continuous_iff_continuousAt.2 fun y => ContinuousAt.congr (f := fun z => f y fun i => arch (z i)) (Continuous.continuousAt (by fun_prop))
      ((near y).mono fun z h => by rw [val, h]), ⟨N, n, s⟩, fun k => ?_⟩
    obtain ⟨C, q, l⟩ := bound (P := fun g u => (1 + ‖u‖) ^ k * ‖iteratedFDeriv ℝ 0 g u‖) fun g =>
      ⟨_, g.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl⟩
    refine ⟨C, fun y => ?_⟩
    by_cases z : Φ y = 0
    exacts [by simpa [z], by simpa [val] using l y (fun i _ => s y z i) _]
  obtain ⟨D, d, H⟩ := exists_conductor F
  refine ⟨r, continuous_transform r.integrable, ⟨D * N, mul_ne_zero d n, fun ξ z i => ?_⟩, fun k => ?_⟩
  · rw [Nat.cast_mul, mul_assoc]
    refine H _ fun u m => ?_
    have k : u * N ∈ small F N 0 := ⟨by simp [norm_le_zero_iff.1 m.1], fun v => by grw [map_mul, norm_mul, m.2 v]; simp⟩
    have := transform_translate Φ (Pi.single i (u * N)) ξ
    simp only [p _ (Pi.single i (u * N)) fun j => by by_cases j = i <;> simp_all only [Pi.single_apply] <;> simp_all only [ite_true, ite_false] <;> simp [small]] at this
    simpa [z, mul_assoc, Circle.coe_eq_one] using this
  obtain ⟨C, q, l⟩ := bound (decay_arch · k)
  have m : MeasurableSet S := .univ_pi fun _ => isOpen_nat_mul.measurableSet
  refine ⟨∫ z, S.indicator (fun _ => C) z ∂.pi fun _ => finVol F, fun ξ => ?_⟩
  rw [transform, integral_split_pi, integral_prod_symm (fun p => Φ (joinArch p) * psi (-(ξ ⬝ᵥ joinArch p)))
    (preserving_joinArch.integrable_comp_of_integrable (r.rapid_mul_additive_character ξ).integrable), ← norm_smul_of_nonneg (by positivity), ← integral_smul]
  refine norm_integral_le_of_norm_le ((integrableOn_const (by
    rw [Measure.pi_pi]; exact ENNReal.prod_ne_top fun _ _ => (finVol_lt_top n).ne)).integrable_indicator m) (.of_forall fun z => ?_)
  by_cases h : z ∈ S
  · have this (u) : (psi (-(ξ ⬝ᵥ joinArch (u, z))) : ℂ) = 𝐞 (-tr ((fun i => arch (ξ i)) ⬝ᵥ u)) * psi (withArch 0 (-(ξ ⬝ᵥ z))) := by
      rw [← tr.map_neg, ← psi_withArch, ← coe_psi_add]; congr 2; apply Adele.ext <;> simp [dotProduct]
    rw [Set.indicator_of_mem h, norm_smul_of_nonneg (by positivity)]
    simpa only [this, ← mul_assoc, integral_mul_const, norm_mul, Circle.norm_coe, mul_one, show ∀ u, Φ (joinArch (u, z)) = _ from e z] using l z h _
  · have this (u) : Φ (joinArch (u, z)) = 0 := by_contra fun k => h fun i _ => s _ k i
    simp [this, h]

theorem Bruhat₁.of_slices {Φ : Adele F → ℂ} (n : N ≠ 0) (s : ∀ x, Φ x ≠ 0 → N * x ∈ integral F) (p : ∀ x, ∀ u ∈ small F N 0, Φ (x + u) = Φ x)
    (h : ∀ x, ∃ f : 𝓢(mixedSpace F, ℂ), ∀ u, Φ (withArch u x) = f u) : Bruhat₁ Φ :=
  Bruhat.of_slices n (fun _ z _ => s _ z) (fun _ _ m => p _ _ (m _)) fun y =>
    have ⟨f, e⟩ := h (y ()); ⟨f.compCLMOfContinuousLinearEquiv ℂ (.funUnique Unit ℝ _), fun _ => e _⟩

def basic (f : mixedSpace F → ℂ) (x : Adele F) : ℂ := if x ∈ integral F then f (arch x) else 0

def basic₂ (f : (Fin 2 → mixedSpace F) → ℂ) (y : Fin 2 → Adele F) : ℂ := if ∀ i, y i ∈ integral F then f fun i => arch (y i) else 0

@[simp] theorem withArch_mem_integral {u} {z : Adele F} : withArch u z ∈ integral F ↔ z ∈ integral F := .rfl

theorem mem_cube_zero {z : Adele F} : z ∈ cube F 0 ↔ arch z = 0 ∧ z ∈ integral F := norm_le_zero_iff.and .rfl

theorem bruhat_basic (f : 𝓢(mixedSpace F, ℂ)) : Bruhat₁ (basic f) :=
  .of_slices one_ne_zero (by simp +contextual [basic]) (by simp +contextual [basic, mem_cube_zero, add_mem_cancel_right])
    fun x => ⟨if x ∈ integral F then f else 0, by split <;> simp [basic, *]⟩

theorem bruhat_basic₂ (f : 𝓢(Fin 2 → mixedSpace F, ℂ)) : Bruhat (basic₂ f) :=
  .of_slices one_ne_zero (by simp +contextual [basic₂]) (by simp +contextual [basic₂, mem_cube_zero, add_mem_cancel_right, -Fin.forall_fin_two])
    fun y => ⟨if ∀ i, y i ∈ integral F then f else 0, by split <;> simp [basic₂, -Fin.forall_fin_two, *]⟩

theorem integral_finVol_psi (ξ : Adele F) : ∫ z, (if z ∈ integral F then psi (withArch 0 (-(ξ * z))) else 0 : ℂ) ∂finVol F =
    if (different F).1 * ξ ∈ integral F then (covol F : ℂ)⁻¹ else 0 := by
  split_ifs with h
  · have this (z) : (if z ∈ integral F then psi (withArch 0 (-(ξ * z))) else 0 : ℂ) = (integral F : Set (Adele F)).indicator (fun _ => 1) z := by
      refine ite_congr rfl (fun m => Circle.coe_eq_one.2 ?_) fun _ => rfl
      convert psi_finite_iff.2 h (withArch 0 (-z)) (by simpa [mem_cube_zero]) using 2
      apply Adele.ext <;> simp [mul_comm]
    simp [this, integral_indicator_const _ isOpen_integral.measurableSet, Measure.real, finVol_integral, (covol_pos F).le]
  rw [← psi_finite_iff] at h
  push Not at h
  obtain ⟨u, m, n⟩ := h
  rw [mem_cube_zero] at m
  let f : mixedSpace F → ℂ := (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)).indicator fun _ => 1
  let g (z : Adele F) : ℂ := if z ∈ integral F then psi (withArch 0 (-(ξ * z))) else 0
  have e (z) : g (z - u) = g z * psi (u * ξ) := by
    simp only [g, sub_eq_add_neg, add_mem_cancel_right (neg_mem m.2), ite_mul, zero_mul, ← coe_psi_add]
    congr 3; apply Adele.ext <;> simp [m.1, mul_add, mul_comm, add_comm]
  have := integral_sub_right_eq_self (μ := volume) (fun z => f (arch z) * g z) u
  simp only [e, map_sub, m.1, sub_zero, ← mul_assoc, integral_mul_const] at this
  replace this := (integral_split _).symm.trans (eq_zero_of_mul_eq_self_right (Circle.coe_eq_one.not.2 n) this)
  simp only [arch_withArch, show ∀ u z, g (withArch u z) = g z from fun _ _ => rfl, integral_prod_mul] at this
  refine (mul_eq_zero.1 this).resolve_left ?_
  rw [integral_indicator_const _ (ZSpan.fundamentalDomain_measurableSet _)]
  exact smul_ne_zero (covol_pos F).ne' one_ne_zero

theorem coe_psi_withArch (ξ z : Adele F) (u) : (psi (-(ξ * withArch u z)) : ℂ) = 𝐞 (-tr (arch ξ * u)) * psi (withArch 0 (-(ξ * z))) := by
  rw [coe_psi_split, map_neg, map_neg, map_mul, arch_withArch]; rfl

theorem transform₁_basic (f : mixedSpace F → ℂ) (ξ) :
    transform₁ (basic f) ξ = basic (fun η => (covol F : ℂ)⁻¹ * ∫ u, f u * 𝐞 (-tr (η * u))) ((different F).1 * ξ) := by
  rw [basic, map_mul, arch_different, one_mul, ← ite_zero_mul, ← integral_finVol_psi, mul_comm, ← integral_prod_mul, transform₁, integral_split]
  simp only [basic, coe_psi_withArch, withArch_mem_integral, arch_withArch, ite_mul, mul_ite, zero_mul, mul_zero, mul_assoc]

theorem transform_basic₂ (f : (Fin 2 → mixedSpace F) → ℂ) (ξ) :
    transform (basic₂ f) ξ = basic₂ (fun η => (covol F : ℂ)⁻¹ ^ 2 * ∫ u, f u * 𝐞 (-tr (η ⬝ᵥ u))) ((different F).1 • ξ) := by
  trans (∫ u, f u * 𝐞 (-tr ((fun i => arch (ξ i)) ⬝ᵥ u))) * ∏ i, if (different F).1 * ξ i ∈ integral F then (covol F : ℂ)⁻¹ else 0
  · simp only [← integral_finVol_psi]
    rw [← integral_fintype_prod_eq_prod, ← integral_prod_mul, transform, integral_split_pi]
    congr 1 with p
    simp only [basic₂, dotProduct, Fin.sum_univ_two, Fin.prod_univ_two, Fin.forall_fin_two, map_add, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul,
      coe_psi_withArch, withArch_mem_integral, arch_withArch, ite_and]
    split_ifs <;> ring
  · simp only [basic₂, Fin.prod_univ_two, Fin.forall_fin_two, Pi.smul_apply, smul_eq_mul, map_mul, arch_different, one_mul, ite_and]
    split_ifs <;> ring

end Automorphic.Tate
