import Gln.GaussianModel.QuaternionForms.Spectral.Potential.Lengths
import Gln.GaussianModel.QuaternionForms.Spectral.Baire.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {R R' : Type} [NRing R] [NRing R'] {K K' : Set (Pt R)} {x : Pt R} {a : R} {s c ε : ℝ} {α : Type*} {μ ν : Measure (Pt R)}

namespace Potential
variable {u w f g : Pt R → ℝ}

theorem integrable [IsFiniteMeasure μ] (c : Continuous u) : Integrable u μ := c.integrable_of_hasCompactSupport (.of_compactSpace u)

theorem dist_integral_le [IsFiniteMeasure μ] (i : Integrable u μ) (j : Integrable w μ) (h : ∀ᵐ x ∂μ, |u x - w x| ≤ ε) :
    dist (∫ x, u x ∂μ) (∫ x, w x ∂μ) ≤ μ.real univ * ε := by
  rw [dist_eq_norm, ← integral_sub i j, mul_comm]; exact norm_integral_le_of_norm_le_const h

theorem exists_integral_near (h : Continuous u) (C : ℝ) (p : 0 < ε) : ∃ f g, IsBasicPotential f ∧ IsBasicPotential g ∧
    ∀ (μ : Measure (Pt R)) [IsFiniteMeasure μ], μ.real univ ≤ C → dist (∫ x, u x ∂μ) (∫ x, f x ∂μ - ∫ x, g x ∂μ) < ε := by
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p C
  obtain ⟨f, g, b, c, e⟩ := Pt.exists_sub_near h q
  refine ⟨f, g, b, c, fun μ _ m => ?_⟩
  rw [← integral_sub (integrable b.continuous) (integrable c.continuous)]
  exact (dist_integral_le (integrable h) (integrable (b.continuous.sub c.continuous)) (.of_forall e)).trans_lt (by grw [m]; exact l)

end Potential

open Potential

theorem Pt.tendsto_integral {l : Filter α} {μ : α → Measure (Pt R)} [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ u, IsBasicPotential u → Tendsto (fun i => ∫ x, u x ∂μ i) l (𝓝 (∫ x, u x ∂ν))) {u : Pt R → ℝ} (k : Continuous u) :
    Tendsto (fun i => ∫ x, u x ∂μ i) l (𝓝 (∫ x, u x ∂ν)) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  have q : 0 < ε / 3 := by positivity
  obtain ⟨f, g, b, c, e⟩ := exists_integral_near k (ν.real univ + 1) q
  filter_upwards [Metric.tendsto_nhds.1 ((h f b).sub (h g c)) _ q, (h _ (basic_const zero_le_one)).eventually_le_const (lt_add_one _)] with i d m
  have := e ν (by simp)
  rw [dist_comm] at this
  exact (dist_triangle4 ..).trans_lt ((add_lt_add (add_lt_add (e (μ i) (by simpa using m)) d) this).trans_eq (add_thirds ε))

theorem Pt.measure_ext [μ.Regular] [ν.Regular] (h : ∀ u, IsBasicPotential u → ∫ x, u x ∂μ = ∫ x, u x ∂ν) : μ = ν :=
  measure_ext_of_continuous fun _ k => tendsto_const_nhds_iff.1
    (Pt.tendsto_integral (l := pure ()) (μ := fun _ => μ) (fun u b => tendsto_const_nhds_iff.2 (h u b)) k)

theorem Pt.measure_ext_len [HasConst R] [μ.Regular] [ν.Regular] (k : Anchored K) (m : ∀ᵐ x ∂μ, x ∈ K) (n : ∀ᵐ x ∂ν, x ∈ K)
    (h : ∀ a C, (∀ x ∈ K, Within 0 C (x a)) → ∫⁻ x, x.len a ∂μ = ∫⁻ x, x.len a ∂ν) : μ = ν := by
  refine Pt.measure_ext fun u b => eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (μ.real univ + ν.real univ)
  obtain ⟨a, C, w, e⟩ := b.isContinuousPotential₂.exists_len k subset_rfl q
  have (μ : Measure (Pt R)) [IsFiniteMeasure μ] (m : ∀ᵐ x ∂μ, x ∈ K) : dist (∫ x, u x ∂μ) (∫⁻ x, x.len a ∂μ).toReal ≤ μ.real univ * δ := by
    rw [← integral_toReal (measurable_len a).aemeasurable (m.mono fun x i => (e x i).2.trans_lt ENNReal.ofReal_lt_top)]
    refine dist_integral_le (integrable b.continuous) ((IsContinuousPotential.len w).integrable m) (m.mono fun x i => ?_)
    have := e x i
    simp only [len_eq (w x i), ENNReal.ofReal_le_ofReal_iff, ENNReal.toReal_ofReal, lenTo_nonneg, add_nonneg (b.nonneg x) q.le] at this ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith [this μ m, h a C w ▸ this ν n, dist_triangle_right (∫ x, u x ∂μ) (∫ x, u x ∂ν) (∫⁻ x, x.len a ∂μ).toReal]

theorem Pt.exists_limit {l : Filter α} [l.NeBot] {μ : α → Measure (Pt R)} [∀ i, IsFiniteMeasure (μ i)]
    (h : ∀ u, IsBasicPotential u → ∃ c, Tendsto (fun i => ∫ x, u x ∂μ i) l (𝓝 c)) :
    ∃ ν : Measure (Pt R), ν.Regular ∧ ∀ u : Pt R → ℝ, Continuous u → Tendsto (fun i => ∫ x, u x ∂μ i) l (𝓝 (∫ x, u x ∂ν)) := by
  obtain ⟨C, t⟩ := h _ (basic_const zero_le_one)
  let F (i) : FiniteMeasure (Pt R) := ⟨μ i, inferInstance⟩
  have : ∀ᶠ i in l, (F i).mass ≤ (C + 1).toNNReal := (t.eventually_le_const (lt_add_one C)).mono fun i m =>
    NNReal.le_toNNReal_of_coe_le (show (μ i).real univ ≤ _ by simpa using m)
  obtain ⟨G, -, t⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace _ _).ultrafilter_le_nhds' ((Ultrafilter.of l).map F) (Ultrafilter.of_le l this)
  obtain ⟨ν, r, _, e⟩ := Measure.exists_regular_eq_of_compactSpace (G : Measure (Pt R))
  refine ⟨ν, r, fun _ => Pt.tendsto_integral fun u b => ?_⟩
  obtain ⟨c, k⟩ := h u b
  let w := BoundedContinuousFunction.mkOfCompact ⟨u, b.continuous⟩
  rwa [tendsto_nhds_unique (k.mono_left (Ultrafilter.of_le l)) (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 t w), e] at k

theorem Pt.isKernel [TopologicalSpace α] {κ : α → Measure (Pt R)} (r : ∀ i, (κ i).Regular) (b : ∃ C : NNReal, ∀ i, κ i univ ≤ C)
    (h : ∀ u, IsBasicPotential u → Baire fun i => ∫ x, u x ∂κ i) : IsKernel κ := by
  refine ⟨r, b, fun k => ?_⟩
  obtain ⟨C, l⟩ := b
  choose f g b c e using fun n : ℕ => exists_integral_near k C (Nat.one_div_pos_of_nat (n := n))
  let _ := baire α
  refine measurable_of_tendsto_metrizable (fun n => (h _ (b n)).sub (h _ (c n))) (tendsto_pi_nhds.2 fun i => tendsto_iff_dist_tendsto_zero.2 ?_)
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm ..).trans_le (e n (κ i) (ENNReal.toReal_le_coe_of_le_coe (l i))).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end QuaternionForms
