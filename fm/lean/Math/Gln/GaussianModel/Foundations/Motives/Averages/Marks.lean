import Gln.GaussianModel.Foundations.Motives.Averages.Defs
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Places
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {β γ δ : Type*} {p : Nat.Primes} {w w' : Nat.Primes →₀ ℝ}

namespace IsPart
variable {U U' : Set L.Place}

theorem univ : IsPart D p univ := ⟨.univ, D.div p, D.div_nonneg p, by simp⟩
theorem empty : IsPart D p ∅ := ⟨.empty, 0, le_rfl, by simpa using order_smul (D.div_nonneg p) le_rfl⟩

theorem inter (h : IsPart D p U) (h' : IsPart D p U') : IsPart D p (U ∩ U') := by
  obtain ⟨m, V, n, e⟩ := h
  obtain ⟨m', V', n', e'⟩ := h'
  refine ⟨m.inter m', V ⊓ V', le_inf n n', ?_⟩
  filter_upwards [e, e', order_inf n n'] with v a b c
  by_cases x : v ∈ U <;> by_cases y : v ∈ U' <;> simp [a, b, c, x, y, order_nonneg]

theorem union (h : IsPart D p U) (h' : IsPart D p U') : IsPart D p (U ∪ U') := by
  obtain ⟨m, V, n, e⟩ := h
  obtain ⟨m', V', n', e'⟩ := h'
  refine ⟨m.union m', (V + V') ⊓ D.div p, le_inf (add_nonneg n n') (D.div_nonneg p), ?_⟩
  filter_upwards [e, e', order_inf (add_nonneg n n') (D.div_nonneg p), order_add n n'] with v a b c d
  by_cases x : v ∈ U <;> by_cases y : v ∈ U' <;> simp [a, b, c, d, x, y, order_nonneg]

theorem biUnion {S : Set β} (f : S.Finite) {U : β → Set L.Place} (h : ∀ b, IsPart D p (U b)) : IsPart D p (⋃ b ∈ S, U b) := by
  induction S, f using Set.Finite.induction_on with
  | empty => simpa using empty
  | insert _ _ ih => rw [biUnion_insert]; exact (h _).union ih

end IsPart

instance : IsFiniteMeasure (loads D w) := by unfold loads; infer_instance

theorem loads_eq {S : Finset Nat.Primes} (h : w.support ⊆ S) : loads D w = ∑ p ∈ S, (w p).toNNReal • (placesOver D p).map (Prod.mk p) :=
  Finset.sum_subset h (by simp +contextual)

theorem loads_add (h : ∀ p, 0 ≤ w p) (h' : ∀ p, 0 ≤ w' p) : loads D (w + w') = loads D w + loads D w' := by
  classical
  rw [loads_eq Finsupp.support_add, loads_eq (w := w) (Finset.subset_union_left (s₂ := w'.support)),
    loads_eq (w := w') (Finset.subset_union_right (s₁ := w.support))]
  simp only [Finsupp.add_apply, Real.toNNReal_add (h _) (h' _), add_smul, Finset.sum_add_distrib]

theorem ae_loads {P : PrimePlace L → Prop} : (∀ᵐ ω ∂loads D w, P ω) ↔ ∀ p, 0 < w p → ∀ᵐ v ∂placesOver D p, P (p, v) := by
  simp only [ae_iff, loads, Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_zero_iff, Measure.smul_apply,
    (measurableEmbedding_prodMk_left _).map_apply]
  refine forall_congr' fun p => ?_
  by_cases h : 0 < w p
  · simp [h, h.ne', h.not_ge]
  · simp [h, not_lt.1 h]

theorem integrable_loads {f : PrimePlace L → ℝ} : Integrable f (loads D w) ↔ ∀ p, 0 < w p → Integrable (fun v => f (p, v)) (placesOver D p) := by
  rw [loads, integrable_finsetSum_measure]
  refine forall_congr' fun p => ?_
  by_cases h : 0 < w p
  · rw [ENNReal.smul_def, integrable_smul_measure (by simpa using h) (by simp), (measurableEmbedding_prodMk_left _).integrable_map_iff]
    simp [h, h.ne', Function.comp_def]
  · simp [h, Real.toNNReal_of_nonpos (not_lt.1 h)]

theorem integral_loads (h : ∀ p, 0 ≤ w p) {S : Finset Nat.Primes} (l : w.support ⊆ S) {f : PrimePlace L → ℝ} (i : Integrable f (loads D w)) :
    ∫ ω, f ω ∂loads D w = ∑ p ∈ S, w p * ∫ v, f (p, v) ∂placesOver D p := by
  rw [loads_eq l] at i ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 i)]
  simp [(measurableEmbedding_prodMk_left _).integral_map, NNReal.smul_def, h]

theorem integral_loads_single {c : ℝ} (h : 0 ≤ c) (f : PrimePlace L → ℝ) : ∫ ω, f ω ∂loads D (.single p c) = c * ∫ v, f (p, v) ∂placesOver D p := by
  simp [loads_eq Finsupp.support_single_subset, (measurableEmbedding_prodMk_left _).integral_map, NNReal.smul_def, h]

theorem loads_real_univ (h : ∀ p, 0 ≤ w p) : (loads D w).real univ = w.degree := by
  simpa [Finsupp.degree_apply] using integral_loads (D := D) h le_rfl (integrable_const 1)

theorem loads_univ (h : ∀ p, 0 ≤ w p) : loads D w univ = .ofReal w.degree := by simp [← loads_real_univ (D := D) h]

theorem ae_ord_pos (D : PrimeDivisors L Nat.Primes) (p) : ∀ᵐ v ∂placesOver D p, 0 < D.ord p v :=
  (ae_withDensity_iff (measurable_order _).ennreal_ofReal).2 (.of_forall (by simp))

@[fun_prop] theorem measurable_markOrder (s) : Measurable (markOrder D w s) :=
  measurable_from_prod_countable_right fun p => (measurable_order (D.div p)).const_mul (s * w p)

theorem ae_markOrder_pos {s} (h : 0 < s) : ∀ᵐ ω ∂loads D w, 0 < markOrder D w s ω :=
  ae_loads.2 fun p k => (ae_ord_pos D p).mono fun _ => mul_pos (mul_pos h k)

namespace IsMarks
variable {m : PrimePlace L → β} {m' : PrimePlace L → γ}

theorem of_prime (f : Nat.Primes → β) : IsMarks D fun ω => f ω.1 :=
  ⟨fun p => finite_range_const (c := f p), fun p U => by by_cases h : f p ∈ U <;> simp [h, IsPart.univ, IsPart.empty]⟩

theorem const (b : β) : IsMarks D fun _ => b := of_prime fun _ => b

theorem of_frobenius (F : Frobenii D) {f : Nat.Primes → GalQ → β} (h : ∀ p, IsLocallyConstant (f p)) : IsMarks D fun ω => f ω.1 (F ω) :=
  ⟨fun p => (h p).range_finite.subset (range_comp_subset_range (fun v => F (p, v)) (f p)), fun p U =>
    ⟨measurable_prodMk_left (F.measurableSet (h p U)), F.exists_part p ⟨⟨h p Uᶜ⟩, h p U⟩⟩⟩

theorem map (h : IsMarks D m) (f : β → γ) : IsMarks D fun ω => f (m ω) :=
  ⟨fun p => range_comp' f _ ▸ (h.finite p).image f, fun p U => h.isPart p (f ⁻¹' U)⟩

theorem prod (h : IsMarks D m) (h' : IsMarks D m') : IsMarks D fun ω => (m ω, m' ω) := by
  have f (p) := (h.finite p).prod (h'.finite p)
  refine ⟨fun p => (f p).subset (range_pair_subset ..), fun p U => ?_⟩
  convert IsPart.biUnion ((f p).inter_of_left U) fun b => (h.isPart p {b.1}).inter (h'.isPart p {b.2})
  ext v; simp; grind

theorem map₂ (h : IsMarks D m) (h' : IsMarks D m') (f : β → γ → δ) : IsMarks D fun ω => f (m ω) (m' ω) := (h.prod h').map f.uncurry

theorem measurable [MeasurableSpace γ] (h : IsMarks D m) (f : β → PrimePlace L → γ) (k : ∀ b, Measurable (f b)) : Measurable fun ω => f (m ω) ω := by
  refine measurable_from_prod_countable_right fun p U u => ?_
  convert (h.finite p).measurableSet_biUnion fun b _ => (h.isPart p {b}).measurableSet.inter ((k b).comp (measurable_prodMk_left (x := p)) u)
  ext v; aesop

theorem countable (h : IsMarks D m) : (range m).Countable :=
  (countable_iUnion fun p => (h.finite p).countable).mono (by rintro _ ⟨ω, rfl⟩; exact mem_iUnion.2 ⟨ω.1, ω.2, rfl⟩)

theorem measurable_comp [MeasurableSpace γ] [MeasurableSpace δ] (h : IsMarks D m) {g : δ → PrimePlace L} (i : Measurable g) (f : β → δ → γ)
    (k : ∀ b, Measurable (f b)) : Measurable fun x => f (m (g x)) x := fun U u => by
  convert MeasurableSet.biUnion h.countable fun b _ => ((h.measurable (fun c _ => c = b) (by fun_prop)).comp i).setOf.inter (k b u)
  ext x; simp only [mem_iUnion]
  exact ⟨fun e => ⟨_, mem_range_self (g x), rfl, e⟩, fun ⟨b, _, (e : m (g x) = b), j⟩ => by subst e; exact j⟩

theorem integrable (h : IsMarks D m) (f : β → ℝ) : Integrable (fun ω => f (m ω)) (loads D w) := integrable_loads.2 fun p _ =>
  let ⟨C, b⟩ := ((h.finite p).image (‖f ·‖)).bddAbove
  .of_bound ((h.measurable (fun b _ => f b) fun _ => measurable_const).comp measurable_prodMk_left).aestronglyMeasurable C
    (.of_forall fun v => b ⟨_, ⟨v, rfl⟩, rfl⟩)

theorem integrable_of_le (h : IsMarks D m) (f : β → PrimePlace L → ℝ) (k : ∀ b, Measurable (f b)) (g : β → ℝ) (l : ∀ b ω, |f b ω| ≤ g b) :
    Integrable (fun ω => f (m ω) ω) (loads D w) := (h.integrable g).mono' (h.measurable f k).aestronglyMeasurable (.of_forall fun _ => l ..)

variable {m m' z : PrimePlace L → L.SubspaceFlag} {a : PrimePlace L → ℝ} (h : IsMarks D m) (h' : IsMarks D m')
include h h'

theorem integrable_rampPairing [RampLaws.Responses L] (k : Measurable a) : Integrable (fun ω => response ω.2 (a ω) (m ω) (m' ω)) (loads D w) :=
  (h.prod h').integrable_of_le (fun b ω => response ω.2 (a ω) b.1 b.2) (by fun_prop) _ fun _ _ => abs_rampPairing_le ..

theorem integrable_rampDist [RampLaws.Distances L] (k : Measurable a) : Integrable (fun ω => rampDist ω.2 (a ω) (m ω) (m' ω)) (loads D w) :=
  (h.prod h').integrable_of_le (fun b ω => rampDist ω.2 (a ω) b.1 b.2) (by fun_prop) _ fun _ _ => (abs_of_nonneg (by simp)).trans_le (rampDist_le_l2Dist ..)

theorem integrable_rampDist₁ [RampLaws.Distances L] (k : Measurable a) : Integrable (fun ω => rampDist₁ ω.2 (a ω) (m ω) (m' ω)) (loads D w) :=
  (h.prod h').integrable_of_le (fun b ω => rampDist₁ ω.2 (a ω) b.1 b.2) (by fun_prop) _ fun _ _ => (abs_of_nonneg (by simp)).trans_le (rampDist₁_le_dist ..)

theorem integrable_midRampPairing [RampLaws.Midpoints L] (hz : IsMarks D z) (k : Measurable a) :
    Integrable (fun ω => midRampPairing ω.2 (a ω) (m ω) (m' ω) (z ω)) (loads D w) :=
  (h.prod (h'.prod hz)).integrable_of_le (fun b ω => midRampPairing ω.2 (a ω) b.1 b.2.1 b.2.2) (by fun_prop) _ fun _ _ => abs_midRampPairing_le ..

end IsMarks

theorem Avg.of_marks {s m m'} (h : Avg D w s m) (k : IsMarks D m') : Avg D w s m' := ⟨h.nonneg, h.pos, k⟩
theorem Avg.map {s m} (h : Avg D w s m) (f : L.SubspaceFlag → L.SubspaceFlag) : Avg D w s fun ω => f (m ω) := h.of_marks (h.marks.map f)
theorem Avg.degree_nonneg {s m} (h : Avg D w s m) : 0 ≤ w.degree := Finset.sum_nonneg fun p _ => h.nonneg p

theorem avg_single {c s : ℝ} {m} (h : 0 ≤ c) (k : 0 < s) (i : IsMarks D m) : Avg D (.single p c) s m := ⟨Finsupp.single_nonneg.2 h, k, i⟩

end GaussianFoundations.Motives
