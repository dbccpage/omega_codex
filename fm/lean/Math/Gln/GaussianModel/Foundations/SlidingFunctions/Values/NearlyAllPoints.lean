import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open Filter Topology MeasureTheory Set

def Nearly {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ε : ℝ) (P : Ω → Prop) : Prop := μ.real {x | ¬P x} ≤ ε

abbrev onBand (Z : Flow) (ξ : ℝ) : Measure Z := volume.restrict (unitBand Z ξ)

namespace Nearly
variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {ε η c B : ℝ} {P Q : Ω → Prop} {f g : Ω → ℝ}

theorem nonneg (h : Nearly μ ε P) : 0 ≤ ε := measureReal_nonneg.trans h
theorem le (h : Nearly μ ε P) (l : ε ≤ η) : Nearly μ η P := le_trans h l
theorem of_ae (h : ∀ᵐ x ∂μ, P x) (p : 0 ≤ ε) : Nearly μ ε P := by simpa [Nearly, Measure.real, ae_iff.1 h]
theorem of_forall (h : ∀ x, P x) (p : 0 ≤ ε) : Nearly μ ε P := of_ae (.of_forall h) p
protected theorem «exists» (h : Nearly μ ε P) (l : ε < μ.real univ) : ∃ x, P x := by
  by_contra! n; exact l.not_ge (by simpa [Nearly, n] using h)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem iff_le (p : 0 ≤ ε) : Nearly μ ε P ↔ μ {x | ¬P x} ≤ .ofReal ε := (ENNReal.le_ofReal_iff_toReal_le (by finiteness) p).symm
theorem mono_ae (h : Nearly μ ε P) (l : ε ≤ η) (k : ∀ᵐ x ∂μ, P x → Q x) : Nearly μ η Q :=
  (ENNReal.toReal_mono (by finiteness) (measure_mono_ae (k.mono fun _ => mt))).trans (h.le l)
theorem mono (h : Nearly μ ε P) (l : ε ≤ η) (k : ∀ x, P x → Q x) : Nearly μ η Q := h.mono_ae l (.of_forall k)
theorem imp (h : Nearly μ ε P) (k : ∀ x, P x → Q x) : Nearly μ ε Q := h.mono le_rfl k
protected theorem and (h : Nearly μ ε P) (k : Nearly μ η Q) : Nearly μ (ε + η) fun x => P x ∧ Q x := by
  simp only [Nearly, not_and_or, ofPred_or]; exact (measureReal_union_le ..).trans (add_le_add h k)
theorem all {P : I → Ω → Prop} (s : Finset I) (h : ∀ i ∈ s, Nearly μ ε (P i)) : Nearly μ (s.card * ε) fun x => ∀ i ∈ s, P i x := by
  induction s using Finset.cons_induction with
  | empty => simp [Nearly]
  | cons i s n ih => simp only [Finset.forall_mem_cons] at h ⊢; exact (h.1.and (ih h.2)).le (by simp; linarith)

theorem exists_set (h : Nearly μ ε P) : ∃ S, MeasurableSet S ∧ μ.real S ≤ ε ∧ ∀ x ∉ S, P x :=
  ⟨_, measurableSet_toMeasurable μ {x | ¬P x}, by rwa [Measure.real, measure_toMeasurable], fun _ n => by_contra fun k => n (subset_toMeasurable _ _ k)⟩

theorem of_integral (i : Integrable f μ) (n : ∀ᵐ x ∂μ, 0 ≤ f x) (p : 0 < c) (h : ∫ x, f x ∂μ ≤ c * ε) : Nearly μ ε (f · ≤ c) :=
  (measureReal_mono fun _ k => le_of_not_ge k).trans (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg n i c).trans h) p)

theorem integral_le_add (h : Nearly μ ε fun x => f x ≤ g x) (i : Integrable g μ) (n : ∀ x, 0 ≤ g x) (p : 0 ≤ B) (b : ∀ x, f x ≤ B) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ + ε * B := by
  obtain ⟨S, m, l, k⟩ := h.exists_set
  by_cases j : Integrable f μ
  · have s := (integrable_const (μ := μ) B).indicator m
    refine (integral_mono j (i.add s) fun x => ?_).trans (by grw [integral_add' i s, integral_indicator_const _ m, smul_eq_mul, l])
    by_cases e : x ∈ S <;> simp [e, k]; linarith [n x, b x]
  · rw [integral_undef j]; exact add_nonneg (integral_nonneg n) (mul_nonneg h.nonneg p)

theorem integral_le (h : Nearly μ ε (f · ≤ c)) (n : 0 ≤ c) (p : 0 ≤ B) (b : ∀ x, f x ≤ B) : ∫ x, f x ∂μ ≤ μ.real univ * c + ε * B := by
  simpa using h.integral_le_add (integrable_const c) (fun _ => n) p b

theorem swap {P : Ω → Ω' → Prop} (m : MeasurableSet {x : Ω × Ω' | P x.1 x.2}) (h : ∀ᵐ y ∂ν, Nearly μ ε (P · y)) (p : 0 < c)
    (l : ν.real univ * ε ≤ c * η) : Nearly μ η fun x => Nearly ν c (P x) := by
  have i := (integrable_const (μ := μ.prod ν) (1 : ℝ)).indicator m.compl
  have e (x) : ∫ y, {x : Ω × Ω' | P x.1 x.2}ᶜ.indicator (fun _ => (1 : ℝ)) (x, y) ∂ν = ν.real {y | ¬P x y} :=
    integral_indicator_one (measurable_prodMk_left m.compl)
  have e' (y) : ∫ x, {x : Ω × Ω' | P x.1 x.2}ᶜ.indicator (fun _ => (1 : ℝ)) (x, y) ∂μ = μ.real {x | ¬P x y} :=
    integral_indicator_one (measurable_prodMk_right m.compl)
  refine (of_integral i.integral_prod_left (.of_forall fun x => e x ▸ measureReal_nonneg) p ?_).imp fun x k => (e x).ge.trans k
  rw [← integral_prod _ i, integral_prod_symm _ i]
  exact (integral_mono_ae i.integral_prod_right (integrable_const ε) (h.mono fun y k => (e' y).le.trans k)).trans (by simpa)

theorem comp {φ : Ω' → Ω} (h : Nearly μ ε P) (m : MeasurePreserving φ ν μ) : Nearly ν ε fun y => P (φ y) :=
  (ENNReal.toReal_mono (by finiteness) (m.measure_preimage_le {x | ¬P x})).trans h

open Motives Real
open Integers (PrimePlace placesOver window)
variable {Z Z' : Flow} {P : Z → Prop} {ξ : ℝ}

theorem _root_.GaussianFoundations.SlidingFunctions.Cells.preserving_mul (u : Z) (ξ) : MeasurePreserving (· * u) (onBand Z ξ) (onBand Z (ξ + Z.pos u)) := by
  convert (measurePreserving_mul_right volume u).restrict_preimage (band_measurableSet Z (ξ + Z.pos u))
  ext; simp [unitBand, add_right_comm ξ _ 1]

theorem _root_.GaussianFoundations.SlidingFunctions.Cells.preserving_onto (q : Onto Z' Z) (ξ) : MeasurePreserving q (onBand Z' ξ) (onBand Z ξ) := by
  convert q.measurePreserving.restrict_preimage (band_measurableSet Z ξ)
  ext; simp [unitBand, q.pos_hom]

theorem mul (u : Z) (h : Nearly (onBand Z (ξ + Z.pos u)) ε P) : Nearly (onBand Z ξ) ε fun z => P (z * u) := h.comp (preserving_mul u ξ)
theorem onto (h : Nearly (onBand Z ξ) ε P) (q : Onto Z' Z) : Nearly (onBand Z' ξ) ε fun z => P (q z) := h.comp (preserving_onto q ξ)

theorem translates [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I] {θ : Ω → Z} {i : Ω → I} (s : I → ℝ) (m : Measurable θ)
    (m' : Measurable i) (e : ∀ x, Z.pos (θ x) = s (i x)) (h : ∀ᵐ x ∂μ, Nearly (onBand Z (ξ + s (i x))) ε P) (p : 0 < c)
    (l : μ.real univ * ε ≤ c * η) : Nearly (onBand Z ξ) η fun z => Nearly μ c fun x => P (z * θ x) := by
  choose S a b d using fun j => exists_set (μ := onBand Z (ξ + s j)) (P := P) le_rfl
  have : MeasurableSet {x : Z × I | x.1 ∉ S x.2} := measurableSet_setOfPred.2 (measurable_from_prod_countable_left fun j => (a j).compl.mem)
  refine (swap (P := fun z x => z * θ x ∉ S (i x)) (this.preimage (f := fun x : Z × Ω => (x.1 * θ x.2, i x.2)) (by fun_prop))
    (h.mono fun x k => mul (P := (· ∉ S (i x))) _ ?_) p l).imp fun _ k => k.imp fun _ => d _ _
  simpa only [e, Nearly, not_not, ofPred_mem_eq] using (b _).trans k

end GaussianFoundations.SlidingFunctions.Cells.Nearly
