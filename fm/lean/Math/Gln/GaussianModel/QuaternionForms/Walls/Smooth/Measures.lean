import Gln.GaussianModel.QuaternionForms.Walls.Smooth.TestFunctions

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

set_option linter.unusedSectionVars false
variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [MeasurableSpace X'] [BorelSpace X'] [T2Space X']
variable {L L' : (X → ℝ) → F}

namespace Elem
variable {μ : Measure X} {p : X → F}

theorem integrable_smul (a : IsTest φ) (i : Integrable p μ) : Integrable (fun x => φ x • p x) μ :=
  a.bounded.elim fun r b => i.bdd_smul r a.measurable.aestronglyMeasurable (.of_forall b)

theorem tsupport_indicator_subset : tsupport (U.indicator φ) ⊆ tsupport φ := closure_mono (by simp [-Function.support_subset_iff])

theorem tsupport_indicator_subset_of (s : U ⊆ K) (k : IsCompact K) : tsupport (U.indicator φ) ⊆ K :=
  closure_minimal (support_indicator_subset.trans s) k.isClosed

theorem isTest_restrict (a : IsTest φ) (m : MeasurableSet U) : IsTest (U.indicator φ) :=
  ⟨a.measurable.indicator m, a.bounded.imp fun _ b x => (norm_indicator_le_norm_self φ x).trans (b x),
    a.compact.of_isClosed_subset (isClosed_tsupport _) tsupport_indicator_subset⟩

theorem integral_indicator_smul (m : MeasurableSet U) : ∫ x, (U.indicator 1 x : ℝ) • p x ∂μ = ∫ x in U, p x ∂μ := by
  simp [← indicator_smul_apply_left, integral_indicator m]

theorem exists_densities [Countable κ] {L : κ → (X → ℝ) → F} {K : κ → Set X} (m : ∀ i, IsMeasureOn (L i) (K i)) (k : ∀ i, IsCompact (K i)) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ.Regular ∧
      ∀ i, ∃ p, StronglyMeasurable p ∧ Integrable p μ ∧ ∀ φ, IsTest φ → tsupport φ ⊆ K i → L i φ = ∫ x, φ x • p x ∂μ := by
  choose μ p _ _ n e using fun i => m i _ le_rfl (k i)
  obtain ⟨w, q, b⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero (μ · univ) fun _ => measure_ne_top _ _
  let ν := Measure.sum fun i => w i • μ i
  have : IsFiniteMeasure ν := ⟨by simpa [ν, mul_comm] using b.trans ENNReal.one_lt_top⟩
  have : ν.InnerRegular := inferInstanceAs (Measure.sum _).InnerRegular
  refine ⟨ν, inferInstance, inferInstance, fun i => ?_⟩
  have a : μ i ≪ ν := Measure.absolutelyContinuous_sum_right i (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 (q i).ne'))
  have n := (integrable_rnDeriv_smul_iff a).2 (n i)
  refine ⟨_, n.1.stronglyMeasurable_mk, n.congr n.1.ae_eq_mk, fun φ t s => ?_⟩
  rw [e i φ t s, ← integral_rnDeriv_smul a]
  exact integral_congr_ae (n.1.ae_eq_mk.mono fun x e => (smul_comm ..).trans (congrArg (φ x • ·) e))

end Elem
open Elem

namespace IsMeasureOn

theorem mono (m : IsMeasureOn L U) (s : V ⊆ U) : IsMeasureOn L V := fun K t => m K (t.trans s)
theorem zero : IsMeasureOn (fun _ : X → ℝ => (0 : F)) U := fun _ _ _ => ⟨0, 0, inferInstance, inferInstance, by simp⟩

theorem add (m : IsMeasureOn L U) (n : IsMeasureOn L' U) : IsMeasureOn (fun φ => L φ + L' φ) U := fun K s k => by
  obtain ⟨μ, a, b, e⟩ := exists_densities (L := (cond · L L')) (Bool.rec (n.mono s) (m.mono s)) fun _ => k
  obtain ⟨p', -, i', e'⟩ := e false
  obtain ⟨p, -, i, e⟩ := e true
  refine ⟨μ, _, a, b, i.add i', fun φ t s => ?_⟩
  simp [integral_add (integrable_smul t i) (integrable_smul t i'), ← e φ t s, ← e' φ t s]

theorem clm [CompleteSpace F] [CompleteSpace G] (m : IsMeasureOn L U) (T : F →L[ℝ] G) : IsMeasureOn (fun φ => T (L φ)) U := fun K s k => by
  obtain ⟨μ, p, a, b, i, e⟩ := m K s k
  exact ⟨μ, _, a, b, T.integrable_comp i, fun φ t s => by simp [e φ t s, ← T.integral_comp_comm (integrable_smul t i)]⟩

theorem mul_continuousOn (m : IsMeasureOn L U) (k : ContinuousOn f U) : IsMeasureOn (fun φ => L (φ * f)) U := fun K s c => by
  obtain ⟨μ, p, a, b, i, e⟩ := m K s c
  have t := (isTest_indicator c.measurableSet le_rfl c).mul_continuousOn (k.mono ((tsupport_indicator_subset_of le_rfl c).trans s))
  refine ⟨μ, _, a, b, integrable_smul t i, fun φ t l => (e _ (t.mul_continuousOn (k.mono (l.trans s))) (tsupport_mul_subset_left.trans l)).trans ?_⟩
  congr with x
  by_cases i : x ∈ K
  · simp [i, mul_smul]
  · simp [image_eq_zero_of_notMem_tsupport (mt (@l x) i)]

theorem map [FiniteDimensional ℝ F] {τ : X → X'} (m : IsMeasureOn L U) (k : Continuous τ) (a : IsTest ψ) (s : tsupport ψ ⊆ U) :
    IsMeasureOn (fun φ => L (ψ * φ ∘ τ)) univ := fun _ _ _ => by
  obtain ⟨μ, p, _, _, i, e⟩ := m _ s a.compact
  obtain ⟨q, n, d⟩ := (stronglyMeasurable_condExp (m := .comap τ ‹_›) (μ := μ) (f := fun x => ψ x • p x)).exists_eq_measurable_comp
  have := Measure.InnerRegular.map_of_continuous (μ := μ) k
  have j : Integrable q (μ.map τ) := (integrable_map_measure n.aestronglyMeasurable k.aemeasurable).2 (d ▸ integrable_condExp)
  refine ⟨_, q, inferInstance, inferInstance, j, fun φ t _ => ?_⟩
  obtain ⟨r, b⟩ := t.bounded
  have l := t.measurable.comp k.measurable
  have i := integrable_smul a i
  have c := integral_congr_ae (condExp_smul_of_aestronglyMeasurable_left (t.measurable.comp (comap_measurable τ)).stronglyMeasurable.aestronglyMeasurable
    (i.bdd_smul r l.aestronglyMeasurable (.of_forall fun _ => b _)) i)
  rw [integral_condExp k.measurable.comap_le, d] at c
  rw [integral_map k.aemeasurable (integrable_smul t j).1]
  exact (e _ (a.mul_bounded l fun _ _ => b _) tsupport_mul_subset_left).trans (.trans (by simp [smul_smul, mul_comm]) c)

theorem map_proper [FiniteDimensional ℝ F] {τ : X → X'} {W} (m : IsMeasureOn L (τ ⁻¹' W)) (k : IsProperMap τ) : IsMeasureOn (fun φ => L (φ ∘ τ)) W := fun K s c => by
  have d := k.isCompact_preimage c
  obtain ⟨μ, p, a, b, i, e⟩ := m.map k.continuous (isTest_indicator d.measurableSet le_rfl d)
    ((tsupport_indicator_subset_of le_rfl d).trans (preimage_mono s)) K (subset_univ _) c
  refine ⟨μ, p, a, b, i, fun φ t l => .trans (congrArg L (funext fun x => ?_)) (e φ t l)⟩
  by_cases i : τ x ∈ K
  · simp [i]
  · simp [image_eq_zero_of_notMem_tsupport (mt (@l _) i)]

theorem apply_zero (m : IsMeasureOn L U) : L 0 = 0 := by
  obtain ⟨μ, p, -, -, -, e⟩ := m ∅ (empty_subset _) isCompact_empty
  simpa using e 0

theorem apply_add (m : IsMeasureOn L U) (a : IsTest φ) (b : IsTest ψ) (s : tsupport φ ⊆ U) (t : tsupport ψ ⊆ U) : L (φ + ψ) = L φ + L ψ := by
  obtain ⟨μ, p, -, -, i, e⟩ := m _ (union_subset s t) (a.compact.union b.compact)
  rw [e φ a subset_union_left, e ψ b subset_union_right, e _ (a.add b) (tsupport_add ..), ← integral_add (integrable_smul a i) (integrable_smul b i)]
  simp [add_smul]

theorem apply_smul (m : IsMeasureOn L U) (a : IsTest φ) (s : tsupport φ ⊆ U) : L (r • φ) = r • L φ := by
  obtain ⟨μ, p, -, -, i, e⟩ := m _ s a.compact
  simp [e φ a le_rfl, e _ a.smul (tsupport_smul_subset_right (fun _ => r) φ), mul_smul, integral_smul]

theorem apply_sum {s : Finset κ} {φ : κ → X → ℝ} (m : IsMeasureOn L U) (a : ∀ i ∈ s, IsTest (φ i) ∧ tsupport (φ i) ⊆ U) :
    L (∑ i ∈ s, φ i) = ∑ i ∈ s, L (φ i) := by
  suffices IsTest (∑ i ∈ s, φ i) ∧ tsupport (∑ i ∈ s, φ i) ⊆ U ∧ L (∑ i ∈ s, φ i) = ∑ i ∈ s, L (φ i) from this.2.2
  induction s using Finset.cons_induction with
  | empty => simp [m.apply_zero]
  | cons i s n e =>
    obtain ⟨⟨a, l⟩, b⟩ := (Finset.forall_mem_cons ..).1 a
    obtain ⟨b, t, e⟩ := e b
    simp only [Finset.sum_cons, ← e]
    exact ⟨a.add b, (tsupport_add ..).trans (union_subset l t), m.apply_add a b l t⟩

theorem tendsto {t : ℕ → X → ℝ} (m : IsMeasureOn L K) (k : IsCompact K) (a : ∀ n, Measurable (t n)) (s : ∀ n, tsupport (t n) ⊆ K)
    (b : ∀ n x, |t n x| ≤ r) (l : ∀ x, Tendsto (t · x) atTop (𝓝 (φ x))) : Tendsto (fun n => L (t n)) atTop (𝓝 (L φ)) := by
  obtain ⟨μ, p, -, -, i, e⟩ := m K le_rfl k
  have z : tsupport φ ⊆ K := closure_minimal (Function.support_subset_iff'.2 fun x i =>
    tendsto_nhds_unique (l x) (by simp [image_eq_zero_of_notMem_tsupport (mt (@s _ x) i)])) k.isClosed
  have c (n : ℕ) : IsTest (t n) := ⟨a n, ⟨r, b n⟩, k.of_isClosed_subset (isClosed_tsupport _) (s n)⟩
  simp only [e _ (c _) (s _), e φ ⟨measurable_of_tendsto_metrizable a (tendsto_pi_nhds.2 l), ⟨r, fun x => le_of_tendsto' (l x).abs (b · x)⟩,
    k.of_isClosed_subset (isClosed_tsupport _) z⟩ z]
  exact tendsto_integral_of_dominated_convergence _ (fun n => (integrable_smul (c n) i).1) (i.norm.const_mul r)
    (fun n => .of_forall fun x => by grw [norm_smul, Real.norm_eq_abs, b]) (.of_forall fun x => (l x).smul_const _)

end IsMeasureOn

end QuaternionForms.Walls
