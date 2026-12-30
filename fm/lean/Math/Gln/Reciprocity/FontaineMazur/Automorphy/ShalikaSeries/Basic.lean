import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.ConstantTerms

noncomputable section

open MeasureTheory Set Function Matrix Filter Topology
open scoped ComplexConjugate
open LocalHarmonicAnalysis.FlathNumberField (φK)

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {F W W' : G K n → ℂ} {A : Set (G K n)}

structure IsLocallyBounded (F : G K n → ℂ) : Prop where
  measurable : Measurable F
  bounded : ∀ A, IsCompact A → ∃ M, ∀ g ∈ A, ‖F g‖ ≤ M

theorem IsLocallyBounded.of_continuous (c : Continuous F) : IsLocallyBounded F :=
  ⟨c.measurable, fun _ h => h.exists_bound_of_continuousOn c.continuousOn⟩

theorem IsLocallyBounded.of_le {M : ℝ} (m : Measurable F) (le : ∀ g, ‖F g‖ ≤ M) : IsLocallyBounded F :=
  ⟨m, fun _ _ => ⟨M, fun g _ => le g⟩⟩

theorem IsLocallyBounded.mul (h : IsLocallyBounded W) (h' : IsLocallyBounded F) : IsLocallyBounded fun g => W g * F g :=
  ⟨h.1.mul h'.1, fun A c => let ⟨_, a⟩ := h.2 A c; let ⟨_, b⟩ := h'.2 A c; ⟨_, fun g m => norm_mul_le_of_le (a g m) (b g m)⟩⟩

theorem IsLocallyBounded.star (h : IsLocallyBounded F) : IsLocallyBounded fun g => conj (F g) :=
  ⟨Complex.continuous_conj.measurable.comp h.1, by simpa only [Complex.norm_conj] using h.2⟩

theorem IsLocallyBounded.comp (h : IsLocallyBounded F) {φ : G K n → G K n} (c : Continuous φ) :
    IsLocallyBounded fun g => F (φ g) :=
  ⟨h.1.comp c.measurable, fun _ hA => (h.2 _ (hA.image c)).imp fun _ => forall_mem_image.1⟩

theorem IsLocallyBounded.integrable (h : IsLocallyBounded F) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (hμ : ∃ C, IsCompact C ∧ ∀ᵐ x ∂μ, x ∈ C)
    {φ : X → G K n} (c : Continuous φ) : Integrable (fun x => F (φ x)) μ := by
  obtain ⟨C, hC, ae⟩ := hμ
  obtain ⟨M, hM⟩ := h.2 _ (hC.image c)
  exact .of_bound (h.1.comp c.measurable).aestronglyMeasurable M (ae.mono fun x m => hM _ ⟨x, m, rfl⟩)

structure IsCompactWhittaker (W : G K n → ℂ) : Prop where
  whittaker : IsWhittaker W
  bounded : IsLocallyBounded W
  support : ∃ C, IsCompact C ∧ ∀ g, W g ≠ 0 → ∃ x, upper x * g ∈ C

theorem IsSeed.isCompactWhittaker {N m : ℕ} (h : IsSeed N m W) (hm : 0 < m) (hN : 0 < N) : IsCompactWhittaker W :=
  ⟨h.whittaker, .of_continuous (h.osc.continuous hm hN), _, isCompact_ball hN, h.support⟩

theorem IsWhittaker.mul_lastRow (h : IsWhittaker W) (u : Fin n → Adele K) :
    IsWhittaker fun g => W g * psi K (lastRow g ⬝ᵥ u) := fun x g => by
  simp only [h x g, lastRow_unipotent_mul (upper_mem x), mul_assoc]

theorem series_eq_cosetSum (W : G K n → ℂ) (u : Fin n → Adele K) :
    series W u = cosetSum (unipotent n K) fun g => W g * psi K (lastRow g ⬝ᵥ u) := rfl

theorem IsWhittaker.isAutomorphic_series (h : IsWhittaker W) (u : Fin n → Adele K) : IsAutomorphic (series W u) :=
  (h.mul_lastRow u).fixedBy.cosetSum_rat

theorem lastRow_rat_dotProduct (γ : GL (Fin n) K) (h : G K n) (y : Fin n → Adele K) :
    lastRow (rat K γ * h) ⬝ᵥ ((h⁻¹).val *ᵥ y) = (fun i => φK K (lastRow γ i)) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← lastRow_mul, mul_inv_cancel_right]; rfl

theorem series_add_rat (W : G K n → ℂ) (u : Fin n → Adele K) (h : G K n) (ξ : Fin n → K) :
    series W (u + (h⁻¹).val *ᵥ fun i => φK K (ξ i)) h = series W u h :=
  tsum_congr fun γ => by
    have e : (fun i => φK K (lastRow γ.out⁻¹ i)) ⬝ᵥ (fun i => φK K (ξ i)) = _ := ((φK K).map_dotProduct _ ξ).symm
    rw [dotProduct_add, lastRow_rat_dotProduct, e, AddChar.map_add_eq_mul, psi_rat, mul_one]

namespace IsCompactWhittaker

variable (hW : IsCompactWhittaker W)
include hW

theorem mul (hF : IsLocallyBounded F) (fixed : ∀ x g, F (upper x * g) = F g) : IsCompactWhittaker fun g => W g * F g :=
  ⟨fun x g => by simp only [hW.1 x g, fixed, mul_assoc], hW.2.mul hF,
    hW.3.imp fun _ h => ⟨h.1, fun g ne => h.2 g (left_ne_zero_of_mul ne)⟩⟩

theorem mul_lastRow (u : Fin n → Adele K) : IsCompactWhittaker fun g => W g * psi K (lastRow g ⬝ᵥ u) :=
  hW.mul (.of_continuous (by fun_prop)) fun x g => by rw [lastRow_unipotent_mul (upper_mem x)]

theorem exists_isCompact : ∃ C, IsCompact C ∧ ∀ g, W g ≠ 0 → ∃ γ ∈ unipotent n K, rat K γ * g ∈ C := by
  obtain ⟨C, c, hC⟩ := hW.support
  obtain ⟨B, b, hB⟩ := exists_isCompact_unipotent K n
  refine ⟨_, b.mul c, fun g ne => ?_⟩
  obtain ⟨x, hx⟩ := hC g ne
  obtain ⟨γ, hγ, mem⟩ := hB _ (inv_mem (upper_mem x))
  exact ⟨γ, hγ, _, mem, _, hx, by group⟩

theorem exists_finset (hA : IsCompact A) :
    ∃ s : Finset (GL (Fin n) K ⧸ unipotent n K), ∀ g ∈ A, ∀ γ ∉ s, W (rat K γ.out⁻¹ * g) = 0 := by
  obtain ⟨C, c, hC⟩ := hW.exists_isCompact
  refine ⟨((finite_rat_mem (hA.mul c.inv)).image QuotientGroup.mk).toFinset, fun g hg γ => Not.imp_symm fun ne => ?_⟩
  obtain ⟨δ, hδ, mem⟩ := hC _ ne
  exact (Finite.mem_toFinset _).2 ⟨γ.out * δ⁻¹, ⟨g, hg, _, inv_mem_inv.2 mem, by simp [mul_assoc]⟩, by simp [hδ]⟩

theorem summable (g : G K n) {f : GL (Fin n) K ⧸ unipotent n K → ℂ} (h : ∀ γ, W (rat K γ.out⁻¹ * g) = 0 → f γ = 0) :
    Summable f :=
  let ⟨_, hs⟩ := hW.exists_finset (isCompact_singleton (x := g))
  summable_of_ne_finset_zero fun γ out => h γ (hs g rfl γ out)

theorem series_add (hW' : IsCompactWhittaker W') (u : Fin n → Adele K) (h : G K n) :
    series (fun g => W g + W' g) u h = series W u h + series W' u h := by
  simp only [series, add_mul]
  exact (hW.summable h fun _ e => by rw [e, zero_mul]).tsum_add (hW'.summable h fun _ e => by rw [e, zero_mul])

theorem measurable_series {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {u : X → Fin n → Adele K} {h : X → G K n} (cu : Continuous u) (ch : Continuous h) :
    Measurable fun x => series W (u x) (h x) :=
  Measurable.tsum fun _ => (hW.2.1.comp (Continuous.measurable (by fun_prop))).mul (Continuous.measurable (by fun_prop))

theorem continuous_series (c : Continuous W) : Continuous fun p : (Fin n → Adele K) × G K n => series W p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨A, hA, mem⟩ := exists_compact_mem_nhds p.2
  obtain ⟨s, hs⟩ := hW.exists_finset hA
  refine (Continuous.continuousAt (by fun_prop : Continuous fun p : (Fin n → Adele K) × G K n =>
    ∑ γ ∈ s, W (rat K γ.out⁻¹ * p.2) * psi K (lastRow (rat K γ.out⁻¹ * p.2) ⬝ᵥ p.1))).congr ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds mem] with q hq
  exact (tsum_eq_sum fun γ out => by rw [hs _ hq γ out, zero_mul]).symm

theorem integrable_mul (fixed : FixedBy (unipotent n K) F) (hF : IsLocallyBounded F) :
    Integrable (fun g => W g * F g) (quotientMeasure (unipotent n K)) := by
  obtain ⟨C, c, hC⟩ := hW.exists_isCompact
  obtain ⟨M, hM⟩ := (hW.2.mul hF).2 C c
  refine (integrableOn_iff_integrable_of_support_subset (support_mul_subset_left W F)).1 (.of_bound
    ((quotientMeasure_le hC).trans_lt c.measure_lt_top) (hW.2.mul hF).1.aestronglyMeasurable M
    (ae_restrict_of_forall_mem (measurableSet_support hW.2.1) fun g ne => ?_))
  obtain ⟨γ, hγ, mem⟩ := hC g ne
  simpa only [hW.1.fixedBy γ hγ, fixed γ hγ] using hM _ mem

theorem integrable_norm_sq : Integrable (fun g => ‖W g‖ ^ 2) (quotientMeasure (unipotent n K)) := by
  simpa only [norm_mul, Complex.norm_conj, sq] using (hW.integrable_mul (hW.1.fixedBy.comp conj) hW.2.star).norm

theorem integral_mul (fixed : FixedBy (unipotent n K) F) (hF : IsLocallyBounded F) :
    ∫ g, W g * F g ∂quotientMeasure (unipotent n K) = ∫ g, W g * Automorphy.whittaker F g ∂quotientMeasure (unipotent n K) :=
  hW.1.integral_mul fixed (hW.2.mul hF).1 (hW.integrable_mul fixed hF)

theorem integral_series_mul (auto : IsAutomorphic F) (hF : IsLocallyBounded F) (u : Fin n → Adele K) :
    ∫ h, series W u h * F h ∂quotientMeasure ⊤ = ∫ g, W g * psi K (lastRow g ⬝ᵥ u) * F g ∂quotientMeasure (unipotent n K) :=
  have h := hW.mul_lastRow u
  h.1.fixedBy.integral_cosetSum_mul auto (h.2.mul hF).1 (h.integrable_mul auto.fixedBy hF)

end IsCompactWhittaker

end FontaineMazurTheory.Automorphy
