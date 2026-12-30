import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FundamentalDomain

noncomputable section
namespace Automorphic.Tate
open NumberField GaussianFoundations.Ideles mixedEmbedding
open MeasureTheory hiding integral
open scoped Classical ENNReal
variable {F ι E : Type} [Field F] [NumberField F] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

@[simp] theorem withArch_withArch (u u') (z : Adele F) : withArch u (withArch u' z) = withArch u z := rfl
@[simp] theorem withArch_arch (z : Adele F) : withArch (arch z) z = z := by apply Adele.ext <;> simp

theorem norm_arch_nat_mul (z : Adele F) : ‖arch (N * z : Adele F)‖ = N * ‖arch z‖ := by rw [← nsmul_eq_mul, map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul]

theorem isCompact_nat_mul (n : N ≠ 0) (r) : IsCompact {z : Adele F | N * z ∈ cube F r} := by
  have : IsCompact ((algebraMap F (Adele F) N * ·) ⁻¹' cube F r) :=
    (Homeomorph.smul (α := Adele F) (diag (.mk0 (N : F) (by simpa)))).isCompact_preimage.2 isCompact_cube
  rwa [map_natCast] at this

variable (F) in
irreducible_def finVol : Measure (Adele F) :=
  ENNReal.ofReal (covol F)⁻¹ • (volume.restrict (arch ⁻¹' ZSpan.fundamentalDomain (latticeBasis F))).map (withArch 0)

theorem isOpen_nat_mul : IsOpen {z : Adele F | N * z ∈ integral F} := isOpen_integral.preimage (continuous_const_mul _)

theorem finVol_lt_top (n : N ≠ 0) : finVol F {z : Adele F | N * z ∈ integral F} < ⊤ := by
  obtain ⟨r, h⟩ := (ZSpan.fundamentalDomain_isBounded (latticeBasis F)).exists_norm_le
  rw [finVol, Measure.smul_apply, Measure.map_apply (Continuous.measurable (by fun_prop)) isOpen_nat_mul.measurableSet,
    Measure.restrict_apply (isOpen_nat_mul.preimage (by fun_prop)).measurableSet]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top_of_subset (fun z m => by exact ⟨by grw [norm_arch_nat_mul, h _ m.2], m.1⟩)
    (isCompact_nat_mul n (N * r)).measure_ne_top)

instance : SigmaFinite (finVol F) :=
  Measure.sigmaFinite_of_countable ((Set.to_countable {N : ℕ | N ≠ 0}).image fun N : ℕ => {z : Adele F | N * z ∈ integral F})
    (Set.forall_mem_image.2 fun _ => finVol_lt_top) (Set.eq_univ_of_forall fun z => by simpa using exists_nat_mul_integral z)

theorem ae_finVol : ∀ᵐ z ∂finVol F, arch z = 0 := by
  rw [finVol]
  exact Measure.ae_smul_measure ((ae_map_iff (Continuous.aemeasurable (by fun_prop)) (isClosed_eq continuous_arch continuous_const).measurableSet).2 (by simp)) _

instance borel_mixed : BorelSpace (mixedSpace F) := inferInstance
instance secondCountable_mixed : SecondCountableTopology (mixedSpace F) := inferInstance
instance measurableAdd_mixed : MeasurableAdd (mixedSpace F) := ⟨fun _ => (continuous_const_add _).measurable, fun _ => (continuous_add_const _).measurable⟩

set_option synthInstance.maxSize 512 in
instance isNegInvariant_mixed : (volume : Measure (mixedSpace F)).IsNegInvariant := inferInstance

theorem preserving_withArch : MeasurePreserving (fun p : mixedSpace F × Adele F => withArch p.1 p.2) (volume.prod (finVol F)) := by
  have w : Measurable fun p : mixedSpace F × Adele F => withArch p.1 p.2 := Continuous.measurable (by fun_prop)
  refine ⟨w, Measure.ext_of_lintegral _ fun f m => ?_⟩
  have d := ZSpan.fundamentalDomain_measurableSet (latticeBasis F)
  let h : mixedSpace F → ℝ≥0∞ := (ZSpan.fundamentalDomain (latticeBasis F)).indicator 1
  have k : Measurable h := measurable_one.indicator d
  have a := (continuous_arch (K := F)).measurable
  rw [lintegral_map m w, lintegral_prod_symm _ (by fun_prop), finVol, lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop),
    ← lintegral_indicator (a d), smul_eq_mul, ENNReal.ofReal_inv_of_pos (covol_pos F)]
  refine .trans (congrArg _ ?_) (ENNReal.inv_mul_cancel_left (by simp [covol_pos]) ENNReal.ofReal_ne_top)
  calc _ = ∫⁻ z, ∫⁻ u, h (arch z) * f (withArch (u + arch z) z) := lintegral_congr fun z => by
        rw [lintegral_add_right_eq_self fun u => h (arch z) * f (withArch u z)]
        by_cases p : arch z ∈ ZSpan.fundamentalDomain (latticeBasis F) <;> simp [-ZSpan.mem_fundamentalDomain, h, p]
    _ = ∫⁻ u, ∫⁻ z, h (arch z - u) * f z := (lintegral_lintegral_swap (by fun_prop)).trans <| lintegral_congr fun u => by
        rw [← lintegral_add_left_eq_self (fun z => h (arch z - u) * f z) (withArch u 0)]
        exact lintegral_congr fun z => congrArg₂ (h · * f ·) (by simp) (Adele.ext (by simp) (by simp))
    _ = _ := by
        rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ m]
        refine lintegral_congr fun z => ?_
        rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_left_eq_self, lintegral_indicator_one d, covol,
          ofReal_measureReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]

theorem finVol_integral : finVol F (integral F) = .ofReal (covol F)⁻¹ := by
  rw [finVol, Measure.smul_apply, Measure.map_apply (Continuous.measurable (by fun_prop)) isOpen_integral.measurableSet,
    Measure.restrict_apply (isOpen_integral.preimage (by fun_prop)).measurableSet, Set.inter_comm]
  exact (congrArg _ (volume_domain (K := F))).trans (mul_one _)

theorem integral_of_section {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {p : X → Y} {s : Y → X}
    (m : MeasurePreserving p μ ν) (e : MeasurableEmbedding s) (l : ∀ y, p (s y) = y) (r : ∀ᵐ x ∂μ, s (p x) = x) (f : Y → E) :
    ∫ y, f y ∂ν = ∫ x, f (p x) ∂μ := by
  have : ν.map s = μ := by rw [← m.map_eq, Measure.map_map e.measurable m.1]; exact (Measure.map_congr r).trans Measure.map_id
  simp only [← this, e.integral_map, l]

theorem integral_split (f : Adele F → E) : ∫ z, f z = ∫ p, f (withArch p.1 p.2) ∂volume.prod (finVol F) :=
  integral_of_section (s := fun z => (arch z, withArch 0 z)) preserving_withArch
    (Function.LeftInverse.isClosedEmbedding (f := fun p : mixedSpace F × Adele F => withArch p.1 p.2) (g := fun z => (arch z, withArch 0 z))
      withArch_arch (by fun_prop) (by fun_prop)).measurableEmbedding withArch_arch
    ((Measure.quasiMeasurePreserving_snd.ae ae_finVol).mono fun p h => by simp [← h]) f

abbrev joinArch (p : (ι → mixedSpace F) × (ι → Adele F)) (i : ι) : Adele F := withArch (p.1 i) (p.2 i)

theorem preserving_joinArch : MeasurePreserving joinArch (volume.prod (.pi fun _ : ι => finVol F)) :=
  (measurePreserving_pi _ _ fun _ : ι => preserving_withArch (F := F)).comp (measurePreserving_arrowProdEquivProdArrow _ _ ι _ _).symm

theorem ae_pi_finVol : ∀ᵐ z ∂Measure.pi fun _ : ι => finVol F, ∀ i, arch (z i) = 0 :=
  ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : ι => finVol F) i).ae ae_finVol

theorem integral_split_pi (f : (ι → Adele F) → E) : ∫ z, f z = ∫ p, f (joinArch p) ∂volume.prod (.pi fun _ => finVol F) :=
  have l : Function.LeftInverse joinArch fun z : ι → Adele F => (fun i => arch (z i), fun i => withArch 0 (z i)) := fun _ => funext fun _ => withArch_arch _
  integral_of_section preserving_joinArch (l.isClosedEmbedding (by unfold joinArch; fun_prop) (by fun_prop)).measurableEmbedding l
    ((Measure.quasiMeasurePreserving_snd.ae ae_pi_finVol).mono fun p h => Prod.ext (by simp) (funext fun i => by simp [← h i])) f

end Automorphic.Tate
