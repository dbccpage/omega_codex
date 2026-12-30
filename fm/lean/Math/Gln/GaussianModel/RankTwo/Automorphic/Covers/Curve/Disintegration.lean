import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.MaximumPrinciple
import Gln.GaussianModel.Foundations.Motives.Conductors.CrossingMeasures

noncomputable section
namespace Automorphic.Curve
open GaussianFoundations GaussianFoundations.Zeros Zeta MeasureTheory ProbabilityTheory Set
open Motives.Conductors (slice atom_eq)
open Complex (I exp)
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {K : Kernel ℝ Z}

def Disintegrates (K : Kernel ℝ Z) (κ : Measure Z) : Prop := ∀ ⦃χ : Z → ℂ⦄ ⦃d : ℝ⦄, Measurable χ → (∀ z, ‖χ z‖ ≤ d) → ∀ f : ℝ → ℝ, Measurable f →
  Integrable f primeMeasure → f.support ⊆ Ioi 0 → ∫ z, f (Z.pos z) * χ z ∂κ = ∫ ξ, f ξ * ∫ z, χ z ∂K ξ ∂primeMeasure

theorem exists_kernel (full : Full κ) : ∃ K, IsMarkovKernel K ∧ Disintegrates K κ := by
  set μ := κ.restrict (Z.pos ⁻¹' Ioi 0)
  have P : MeasurePreserving Z.pos μ primeMeasure := ⟨Z.measurable_pos, (Measure.restrict_map Z.measurable_pos measurableSet_Ioi).symm.trans full⟩
  let ν := μ.withDensity fun z => ‖rampExponential 2 (Z.pos z)‖₊
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (P.integrable_comp_of_integrable (integrable_expTestFunction_primeMeasure (s := 2) (by simp))).2.ne
  refine ⟨condDistrib id Z.pos ν, inferInstance, fun χ d m b f mf i s => ?_⟩
  have ma : Measurable fun ξ => ∫ z, χ z ∂condDistrib id Z.pos ν ξ := m.stronglyMeasurable.integral_kernel.measurable
  let g (ξ) : ℂ := (f ξ / ‖rampExponential 2 ξ‖ : ℝ)
  have mg : Measurable g := by fun_prop
  have cancel (ξ) (x : ℂ) : ‖rampExponential 2 ξ‖₊ • (g ξ * x) = f ξ * x := by
    rw [NNReal.smul_def, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, coe_nnnorm,
      mul_div_cancel_of_imp' (not_imp_not.1 fun n => by simpa [rampExponential] using s n)]
  have e (w : Z → ℂ) : ∫ z, f (Z.pos z) * w z ∂μ = ∫ z, g (Z.pos z) * w z ∂ν := by
    rw [integral_withDensity_eq_integral_smul (by fun_prop)]; simp only [cancel]
  have split := compProd_map_condDistrib (μ := ν) Z.measurable_pos.aemeasurable aemeasurable_id
  have mF : Measurable fun p : ℝ × Z => g p.1 * χ p.2 := by fun_prop
  have := Measure.integral_compProd (split ▸ (integrable_map_measure mF.aestronglyMeasurable (by fun_prop)).2
    ((integrable_withDensity_iff_integrable_smul (by fun_prop)).2 (by
      simp only [Function.comp, cancel]; exact (P.integrable_comp_of_integrable i).ofReal.mul_bdd m.aestronglyMeasurable (.of_forall b))) :
    Integrable _ (ν.map Z.pos ⊗ₘ condDistrib id Z.pos ν))
  simp only [integral_const_mul, split] at this
  rw [integral_map (by fun_prop) mF.aestronglyMeasurable, integral_map (by fun_prop) (mg.fun_mul ma).aestronglyMeasurable] at this
  rw [← P.map_eq, integral_map (by fun_prop) (mf.complex_ofReal.fun_mul ma).aestronglyMeasurable, e, ← this, ← e]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z n => by simp [not_not.1 (n <| s ·)]).symm

theorem Disintegrates.slice (D : Disintegrates K κ) {χ : Z → ℂ} {d : ℝ} (m : Measurable χ) (b : ∀ z, ‖χ z‖ ≤ d) {p j : ℕ} (hp : p.Prime) (pos : 0 < j) :
    ∫ z, χ z ∂slice κ p j = Real.log p * ∫ z, χ (Z.real (j * Real.log p) * Z.phase z) ∂K (j * Real.log p) := by
  have atom := atom_eq hp pos
  have q : 0 < j * Real.log p := mul_pos (mod_cast pos) hp.log_pos
  rw [Motives.Conductors.slice, ← integral_indicator (Z.measurable_pos (.singleton _))]
  generalize j * Real.log p = ξ at *
  refine Eq.trans ?_ ((D (χ := fun z => χ (Z.real ξ * Z.phase z)) (by fun_prop) (fun _ => b _) (({ξ} : Set ℝ).indicator fun _ => 1)
    (measurable_const.indicator (.singleton _)) ((integrableOn_const (by simp [atom])).integrable_indicator (.singleton _))
    (support_indicator_subset.trans (by simpa))).trans
    (Eq.trans ?_ ((integral_indicator_const (μ := primeMeasure) (∫ z, χ (Z.real ξ * Z.phase z) ∂K ξ) (.singleton ξ)).trans ?_)))
  · congr 1; ext z; obtain rfl | e := eq_or_ne (Z.pos z) ξ <;> simp [*]
  · congr 1; ext x; by_cases e : x = ξ <;> simp [e]
  · simp [Measure.real, atom, hp.log_pos.le]

theorem Disintegrates.formula [Riemann] [IsMarkovKernel K] (D : Disintegrates K κ) (h : 𝓔.Crosses κ) (G : S.Gives 𝓔) (int : S.Integral) (σ : URep Z) (τ : ℝ) :
    ∃ n : ℝ → ℕ, LFun.Formula (fun ξ => ∫ z, σ.char z ∂K ξ) σ.dim (∫ g, σ.char g ∂haar Z) (fun t => n t) ∧
      (fun z => σ.char z * exp (τ * Z.pos z * I), fun t => (n (t - τ) : ℝ)) ∈ zeros S := by
  obtain ⟨ι, _, ρ, irr, sum⟩ := σ.char_eq_sum
  replace irr i : (ρ i).char ∈ Irr Z := ⟨_, irr i, rfl⟩
  choose n hn using int
  refine ⟨fun t => ∑ i, n (ρ i).char (-t), Obeys.formula ⟨σ.continuous_char.stronglyMeasurable.integral_kernel.measurable,
    fun ξ => by simpa using norm_integral_le_of_norm_le_const (μ := K ξ) (.of_forall σ.norm_char_le), ?_, fun {φ} d c p => ?_⟩, ?_⟩
  · simpa [← hn, Finset.sum_div] using summable_sum (s := .univ) fun i _ => (S.summable (ρ i).char).comp_injective neg_injective
  · rw [← D σ.continuous_char.measurable σ.norm_char_le φ d.continuous.measurable (integrable_right primeMeasure_lt_top d.continuous c p) ((subset_tsupport _).trans p)]
    convert hasSum_sum (s := .univ) fun i _ => explicit_irr h G (irr i) d c p using 1
    · simp [hn, Finset.sum_mul]
    simp only [sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop), Finset.sum_mul, integral_finsetSum _ fun i _ => ?_]
    exact integrable_crosses h (by have := d.continuous; fun_prop) ((hasCompactSupport_comp_pos c).comp_left Complex.ofReal_zero).mul_right
      fun z m => p (tsupport_pos φ (tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_left m)))
  convert sum_mem (t := .univ) fun i _ => mem_zeros (S := S) (irr i) τ using 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, sum, hn, Finset.sum_mul]

variable {H : Subgroup Z} (o : IsOpen (H : Set Z)) {f : H → ℂ} {M : ℝ}

open Classical in
def extend (f : H → ℂ) (z : Z) : ℂ := if h : z ∈ H then f ⟨_, h⟩ else 0

theorem ind_eq [Fintype (Z ⧸ H)] (z) : ind f z = ∑ c : Z ⧸ H, extend f (c.out⁻¹ * z * c.out) := finsum_eq_sum_of_fintype _

theorem norm_extend_le (b : ∀ g, ‖f g‖ ≤ M) (z) : ‖extend f z‖ ≤ M := by
  unfold extend; split_ifs
  exacts [b _, by simpa using (norm_nonneg _).trans (b 1)]

theorem norm_ind_le [Fintype (Z ⧸ H)] (b : ∀ g, ‖f g‖ ≤ M) (z) : ‖ind f z‖ ≤ H.index * M := by
  simpa [ind_eq, Subgroup.index] using norm_sum_le_of_le .univ fun (c : Z ⧸ H) _ => norm_extend_le b (c.out⁻¹ * z * c.out)

def indMap [Fintype (Z ⧸ H)] : (H → ℂ) →ₗ[ℝ] Z → ℂ where
  toFun := ind
  map_add' f g := by ext; simp only [Pi.add_apply, ind_eq, ← Finset.sum_add_distrib, extend]; congr! 1; split_ifs <;> simp
  map_smul' r f := by ext; simp only [Pi.smul_apply, ind_eq, Finset.smul_sum, extend]; congr! 1; split_ifs <;> simp

include o

theorem measurable_extend (c : Continuous f) : Measurable (extend f) := by classical exact c.measurable.dite (measurable_const (a := 0)) o.measurableSet

theorem exists_measure (ν : Measure Z) [IsProbabilityMeasure ν] {q : Z → Z} (k : Continuous q) : ∃ μ : Measure H, μ univ ≤ H.index ∧
    ∀ d f, IsChar d f → ∫ g, f g ∂μ = ∫ z, ind f (q z) ∂ν := by
  have := finite_cosets o
  have := Fintype.ofFinite (Z ⧸ H)
  have m (c : Z ⧸ H) : Measurable fun z => c.out⁻¹ * q z * c.out := by fun_prop
  let μ (c : Z ⧸ H) : Measure H := (ν.map fun z => c.out⁻¹ * q z * c.out).comap Subtype.val
  have le c : μ c univ ≤ 1 := (comap_subtype_coe_apply o.measurableSet ..).trans_le prob_le_one
  have fin c : IsFiniteMeasure (μ c) := ⟨(le c).trans_lt (by simp)⟩
  refine ⟨∑ c, μ c, by simpa [Subgroup.index] using Finset.sum_le_sum (s := .univ) fun c _ => le c, fun d f h => ?_⟩
  have e := measurable_extend o h.continuous
  simp only [ind_eq]
  rw [integral_finsetSum_measure fun c _ => .of_bound h.continuous.aestronglyMeasurable _ (.of_forall h.norm_le),
    integral_finsetSum _ fun c _ => .of_bound (by exact (e.comp (m c)).aestronglyMeasurable) _ (.of_forall fun _ => norm_extend_le h.norm_le _)]
  congr! 1 with c
  rw [← integral_map (m c).aemeasurable e.aestronglyMeasurable, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := H) (f := extend f) fun _ n => dite_eq_right n,
    ← integral_subtype_comap o.measurableSet]
  exact congrArg (integral _) (funext fun g => by simp [extend])

end Automorphic.Curve
