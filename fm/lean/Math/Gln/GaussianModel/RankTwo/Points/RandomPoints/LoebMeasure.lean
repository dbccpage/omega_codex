import Gln.GaussianModel.RankTwo.Points.RandomPoints.Means
import Gln.GaussianModel.RankTwo.Foundations.Weights.Cells
import Mathlib.Probability.Kernel.MeasurableIntegral

noncomputable section
namespace RankTwoForms
open GaussianFoundations Filter Topology MeasureTheory Set

theorem Weight.eq_of_prob {X : Type*} [MeasurableSpace X] {w v : Weight X} [w.IsMean] [v.IsMean] (h : ∀ s, MeasurableSet s → w.prob s = v.prob s)
    {f : X → ℝ} (m : Measurable f) (b : Bdd f) : w f = v f := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨C, b⟩ := b
  let c (x) : Finset.Icc ⌊-C / (ε / 2)⌋ ⌊C / (ε / 2)⌋ := ⟨⌊f x / (ε / 2)⌋, by obtain ⟨_, _⟩ := _root_.abs_le.1 (b x); rw [Finset.mem_Icc]; constructor <;> gcongr⟩
  have near x : |f x - (c x).1 * (ε / 2)| ≤ ε / 2 :=
    (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (half_pos e))).trans_le (Int.sub_floor_div_mul_lt _ (half_pos e)).le
  have same : (w fun x => (c x).1 * (ε / 2)) = v fun x => (c x).1 * (ε / 2) := by
    simp only [apply_comp _ c fun k => k.1 * (ε / 2)]
    congr! 2 with k
    exact h _ ((m.div_const _).floor.subtype_mk (measurableSet_singleton k))
  have := w.abs_sub_le_const near; have := v.abs_sub_le_const near
  rw [Real.dist_eq]; grind

variable {I : Type*} {P Q R : I → Type*} (𝒰 : Ultrafilter I)

def internalSet (p : ∀ i, P i → Prop) : Set (∀ i, P i) := {x | ∀ᶠ i in 𝒰, p i (x i)}

variable (P) in
class Loeb [m : MeasurableSpace (∀ i, P i)] : Prop where
  eq : m = .generateFrom (range (internalSet 𝒰))

theorem isPiSystem_internal : IsPiSystem (range (internalSet (P := P) 𝒰)) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ -
  exact ⟨fun i z => p i z ∧ q i z, ext fun _ => eventually_and⟩

namespace Loeb
variable [MeasurableSpace (∀ i, P i)] [h : Loeb P 𝒰] [MeasurableSpace (∀ i, Q i)] [k : Loeb Q 𝒰]

theorem measurableSet (p : ∀ i, P i → Prop) : MeasurableSet {x : ∀ i, P i | ∀ᶠ i in 𝒰, p i (x i)} := h.eq.ge _ (.basic _ ⟨p, rfl⟩)

include 𝒰 in
theorem measurable_map (e : ∀ i, P i → Q i) : Measurable fun (x : ∀ i, P i) i => e i (x i) :=
  (measurable_generateFrom (by rintro _ ⟨p, rfl⟩; exact measurableSet 𝒰 fun i z => p i (e i z))).mono le_rfl k.eq.le

variable {𝒰} in
theorem measurable_lim (f : ∀ i, P i → ℝ) {F : (∀ i, P i) → ℝ} (t : ∀ x, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))) : Measurable F := by
  refine measurable_of_Iio fun c => ?_
  convert MeasurableSet.iUnion fun q : {q : ℚ // q < c} => measurableSet 𝒰 fun i z => f i z ≤ q.1
  refine ext fun x => ⟨fun l => ?_, fun l => (mem_iUnion.1 l).elim fun q l => (le_of_tendsto (t x) l).trans_lt q.2⟩
  obtain ⟨q, a, b⟩ := exists_rat_btwn (show F x < c from l)
  exact mem_iUnion.2 ⟨⟨q, b⟩, (t x).eventually_le_const a⟩

end Loeb

namespace Weight
variable {μ : ∀ i, Weight (P i)} (w : Weight (∀ i, P i)) {A B : Set (∀ i, P i)}

def NearlyInternal (A : Set (∀ i, P i)) : Prop := ∀ ε > 0, ∃ p, A ⊆ internalSet 𝒰 p ∧ w.prob (internalSet 𝒰 p \ A) ≤ ε

variable {𝒰 w}

theorem NearlyInternal.inter (h : NearlyInternal 𝒰 w A) (k : NearlyInternal 𝒰 w B) : NearlyInternal 𝒰 w (A ∩ B) := fun ε e => by
  obtain ⟨⟨p, a, b⟩, q, c, d⟩ := And.intro (h _ (half_pos e)) (k _ (half_pos e))
  use fun i z => p i z ∧ q i z
  rw [show internalSet 𝒰 (fun i z => p i z ∧ q i z) = internalSet 𝒰 p ∩ internalSet 𝒰 q from Set.ext fun _ => eventually_and]
  exact ⟨inter_subset_inter a c, (w.prob_mono (by grind)).trans ((w.prob_union_le _ _).trans ((add_le_add b d).trans_eq (add_halves ε)))⟩

namespace IsLimit
variable [Unbounded (𝒰 : Filter I)] (h : IsLimit 𝒰 μ w)
include h

theorem exists_cover {A : ℕ → Set (∀ i, P i)} (k : ∀ n, NearlyInternal 𝒰 w (A n)) {ε : ℝ} (e : 0 < ε) :
    ∃ p N, ⋃ n, A n ⊆ internalSet 𝒰 p ∧ w.prob (internalSet 𝒰 p \ ⋃ n ∈ Finset.range N, A n) ≤ ε := by
  choose p sub near using fun n => k n (ε / 4 * (1 / 2) ^ n) (by positivity)
  let a (N) := w.prob (⋃ n ∈ Finset.range N, A n)
  obtain ⟨N, big⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup a) (half_pos e))
  have small M : w.prob (internalSet 𝒰 fun i z => ∃ n ∈ Finset.range M, p n i z) < a N + ε := by
    grw [w.prob_mono (t := (⋃ n ∈ Finset.range M, A n) ∪ ⋃ n ∈ Finset.range M, internalSet 𝒰 (p n) \ A n)]
    · grw [w.prob_union_le, w.prob_biUnion_le _ fun n => internalSet 𝒰 (p n) \ A n, Finset.sum_le_sum fun n _ => near n, ← Finset.mul_sum, sum_geometric_two_le]
      linarith [le_ciSup (f := a) ⟨w.mass, forall_mem_range.2 fun _ => w.prob_le_mass _⟩ M]
    intro x m
    obtain ⟨n, l, m⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.range M).finite_toSet).1 m
    exact (em (x ∈ A n)).imp (mem_biUnion l) fun o => mem_biUnion l ⟨m, o⟩
  obtain ⟨M, t, l⟩ := exists_slow fun M => (h.tendsto_prob fun i z => ∃ n ∈ Finset.range M, p n i z).eventually_le_const (small M)
  have cover : ⋃ n, A n ⊆ internalSet 𝒰 fun i z => ∃ n ∈ Finset.range (M i), p n i z :=
    iUnion_subset fun n x m => ((t.eventually_gt_atTop n).and (sub n m)).mono fun i k => ⟨n, Finset.mem_range.2 k.1, k.2⟩
  refine ⟨_, N, cover, ?_⟩
  have total : w.prob (internalSet 𝒰 fun i z => ∃ n ∈ Finset.range (M i), p n i z) ≤ _ :=
    le_of_tendsto (h.tendsto_prob fun i z => ∃ n ∈ Finset.range (M i), p n i z) (l.mono fun i l => l _ le_rfl)
  rw [← w.prob_inter_add_diff _ (⋃ n ∈ Finset.range N, A n), inter_eq_right.2 ((iUnion₂_subset_iUnion ..).trans cover)] at total
  linarith

variable [MeasurableSpace (∀ i, P i)] [k : Loeb P 𝒰]

theorem nearlyInternal (m : MeasurableSet A) : NearlyInternal 𝒰 w A := by
  have all : NearlyInternal 𝒰 w univ := fun _ e => ⟨fun _ _ => True, by simp [internalSet, e.le]⟩
  refine And.left (b := NearlyInternal 𝒰 w Aᶜ) ?_
  replace m := k.eq.le _ m
  induction m with
  | basic _ m =>
    obtain ⟨p, rfl⟩ := m
    have : internalSet 𝒰 (fun i z => ¬p i z) = (internalSet 𝒰 p)ᶜ := Set.ext fun _ => Ultrafilter.eventually_not
    exact ⟨fun _ e => ⟨p, by simp [e.le]⟩, fun _ e => ⟨_, this.ge, by simp [this, e.le]⟩⟩
  | empty => exact ⟨fun _ e => ⟨fun _ _ => False, by simp [internalSet, e.le, 𝒰.neBot.ne]⟩, by simpa⟩
  | compl _ _ a => simpa using a.symm
  | iUnion A _ a =>
    refine ⟨fun ε e => ?_, fun ε e => ?_⟩
    · obtain ⟨p, N, s, l⟩ := h.exists_cover (fun n => (a n).1) e
      exact ⟨p, s, (w.prob_mono (sdiff_le_sdiff_left (iUnion₂_subset_iUnion ..))).trans l⟩
    obtain ⟨p, N, s, l⟩ := h.exists_cover (fun n => (a n).1) (half_pos e)
    have (S : Finset ℕ) : NearlyInternal 𝒰 w (⋃ n ∈ S, A n)ᶜ := by
      induction S using Finset.induction with
      | empty => simpa
      | insert n S _ b => rw [Finset.set_biUnion_insert, compl_union]; exact (a n).2.inter b
    obtain ⟨q, s', l'⟩ := this (.range N) _ (half_pos e)
    refine ⟨q, (compl_le_compl (iUnion₂_subset_iUnion ..)).trans s', (w.prob_mono ?_).trans ((w.prob_union_le _ _).trans ((add_le_add l l').trans_eq (add_halves ε)))⟩
    exact fun x m => (em' _).imp (⟨s (not_not.1 m.2), ·⟩) fun o => ⟨m.1, not_not.2 o⟩

theorem exists_measure : ∃ ν : Measure (∀ i, P i), IsProbabilityMeasure ν ∧ (∀ A, MeasurableSet A → w.prob A = ν.real A) ∧
    ∀ f, Measurable f → Bdd f → w f = ∫ x, f x ∂ν := by
  have := h.isMean
  let ν := Measure.ofMeasurable (fun A _ => .ofReal (w.prob A)) (by simp) fun A m d => by
    have sum N := w.prob_biUnion (d.set_pairwise (Finset.range N))
    have le N := (sum N).ge.trans (w.prob_mono (iUnion₂_subset_iUnion ..))
    have s := summable_of_sum_range_le (by simp) le
    rw [← ENNReal.ofReal_tsum_of_nonneg (by simp) s]
    refine congrArg _ (le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (s.tsum_le_of_sum_range_le le))
    obtain ⟨p, N, sub, l⟩ := h.exists_cover (fun n => h.nearlyInternal (m n)) e
    grw [← s.sum_le_tsum (.range N) (by simp), ← sum, ← l, ← w.prob_union_le]
    exact w.prob_mono (sub.trans le_sup_sdiff)
  have e A (m : MeasurableSet A) : w.prob A = ν.real A := by simp [Measure.real, ν, Measure.ofMeasurable_apply _ m]
  have p : IsProbabilityMeasure ν := isProbabilityMeasure_iff_real.2 (by simp [← e])
  exact ⟨ν, p, e, fun f m b => (eq_of_prob (v := ofMeasure ν) (fun A m => by rw [e A m, prob_ofMeasure m]) m b).trans
    (ofMeasure_apply (b.integrable m.aestronglyMeasurable))⟩

theorem tendsto_apply {α : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot] {f : α → (∀ i, P i) → ℝ} {F} {C : ℝ} (m : ∀ a, Measurable (f a))
    (b : ∀ a x, |f a x| ≤ C) (t : ∀ x, Tendsto (f · x) l (𝓝 (F x))) : Tendsto (fun a => w (f a)) l (𝓝 (w F)) := by
  obtain ⟨ν, _, -, e⟩ := h.exists_measure
  simp only [fun a => e _ (m a) ⟨C, b a⟩, e F (measurable_of_tendsto_metrizable' l m (tendsto_pi_nhds.2 t)) ⟨C, fun x => le_of_tendsto' (t x).abs (b · x)⟩]
  exact tendsto_integral_filter_of_norm_le_const (.of_forall fun a => (m a).aestronglyMeasurable) ⟨C, .of_forall fun a => .of_forall (b a)⟩ (.of_forall t)

theorem ae_forall {α : Type*} [Countable α] {p : α → (∀ i, P i) → Prop} (m : ∀ a, MeasurableSet {x | p a x}) (l : ∀ a, ∀ᶠ x in w.ae, p a x) :
    ∀ᶠ x in w.ae, ∀ a, p a x := by
  obtain ⟨ν, _, e, -⟩ := h.exists_measure
  have iff {p : (∀ i, P i) → Prop} (m : MeasurableSet {x | p x}) : (∀ᶠ x in w.ae, p x) ↔ ∀ᵐ x ∂ν, p x := by
    rw [Weight.ae_iff, e {x | ¬p x} m.compl, measureReal_eq_zero_iff]; rfl
  exact (iff (by simpa only [ofPred_forall] using MeasurableSet.iInter m)).2 (ae_all_iff.2 fun a => (iff (m a)).1 (l a))

theorem apply_eq {ν v} (h' : IsLimit 𝒰 ν v) (near : ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ A, (μ i).prob A ≤ (ν i).prob A + ε) {f} (m : Measurable f) (b : Bdd f) : w f = v f := by
  obtain ⟨⟨a, _, e, i⟩, a', _, e', i'⟩ := And.intro h.exists_measure h'.exists_measure
  have le p : w.prob (internalSet 𝒰 p) ≤ v.prob (internalSet 𝒰 p) := le_of_forall_pos_le_add fun ε e =>
    le_of_tendsto_of_tendsto (h.tendsto_prob p) ((h'.tendsto_prob p).add_const ε) ((near ε e).mono fun _ l => l _)
  rw [i f m b, i' f m b, ext_of_generate_finite (μ := a) (ν := a') _ k.eq (isPiSystem_internal 𝒰) _ (by simp)]
  rintro _ ⟨p, rfl⟩
  have := h.isMean; have := h'.isMean
  rw [← measureReal_eq_measureReal_iff, ← e (internalSet 𝒰 p) (Loeb.measurableSet 𝒰 p), ← e' (internalSet 𝒰 p) (Loeb.measurableSet 𝒰 p)]
  have ge := le fun i z => ¬p i z
  simp only [internalSet, Ultrafilter.eventually_not, prob_not, IsMean.mass_eq, sub_le_sub_iff_left] at ge
  exact (le p).antisymm ge

theorem unique {v} (h' : IsLimit 𝒰 μ v) {f} (m : Measurable f) (b : Bdd f) : w f = v f := h.apply_eq h' (fun _ e => by simp [e.le]) m b

theorem measurable_apply [MeasurableSpace (∀ i, Q i)] [Loeb Q 𝒰] [MeasurableSpace (∀ i, R i)] [r : Loeb R 𝒰] (e : ∀ i, Q i → P i → R i)
    {f : (∀ i, R i) → ℝ} (m : Measurable f) (b : Bdd f) : Measurable fun y : ∀ i, Q i => w fun x => f fun i => e i (y i) (x i) := by
  obtain ⟨ν, _, p, q⟩ := h.exists_measure
  have s (y : ∀ i, Q i) := Loeb.measurable_map 𝒰 fun i => e i (y i)
  have _ (y : ∀ i, Q i) : IsProbabilityMeasure (ν.map fun x i => e i (y i) (x i)) := ⟨by simp [Measure.map_apply (s y)]⟩
  have κ : Measurable fun y : ∀ i, Q i => ν.map fun x i => e i (y i) (x i) := by
    refine .measure_of_isPiSystem_of_isProbabilityMeasure r.eq (isPiSystem_internal 𝒰) ?_
    rintro _ ⟨a, rfl⟩
    convert (Loeb.measurable_lim (fun i y => (μ i).prob {z | a i (e i y z)}) fun y => h.tendsto_prob _).ennreal_ofReal with y
    rw [Measure.map_apply (s := internalSet 𝒰 a) (s y) (Loeb.measurableSet 𝒰 a), p _ (Loeb.measurableSet 𝒰 fun i z => a i (e i (y i) z)), ofReal_measureReal]; rfl
  convert (m.stronglyMeasurable.integral_kernel (κ := ⟨_, κ⟩)).measurable with y
  exact (q _ (m.comp (s y)) (b.comp _)).trans (integral_map (s y).aemeasurable m.aestronglyMeasurable).symm

end IsLimit
end Weight
end RankTwoForms
