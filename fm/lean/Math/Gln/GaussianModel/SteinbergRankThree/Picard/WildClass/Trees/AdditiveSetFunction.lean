import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace SteinbergRankThree.Picard.Wild

open MeasureTheory Filter Topology Set

variable {X : Type*} [TopologicalSpace X] [MeasureSpace X] [OpensMeasurableSpace X] {U : Set X}

theorem eventually_of_small {α : Type*} {l : Filter α} (m : MeasurableSet U) (c : IsCompact (closure U)) {p : α → Set X → Prop}
    (empty : ∀ a, p a ∅) (union : ∀ a, ∀ S ⊆ U, ∀ Z, MeasurableSet S → MeasurableSet Z → p a (S ∩ Z) → p a (S \ Z) → p a S)
    (small : ∀ x ∈ closure U, ∃ V ∈ 𝓝 x, ∀ᶠ a in l, ∀ S ⊆ U, S ⊆ V → MeasurableSet S → p a S) : ∀ᶠ a in l, p a U := by
  suffices ∃ V ⊇ closure U, MeasurableSet V ∧ ∀ᶠ a in l, ∀ S ⊆ U, S ⊆ V → MeasurableSet S → p a S from
    let ⟨V, s, _, h⟩ := this; h.mono fun a h => h U le_rfl (subset_closure.trans s) m
  refine c.induction_on ⟨∅, le_rfl, .empty, by simp +contextual [empty]⟩ (fun _ _ s ⟨V, t, h⟩ => ⟨V, s.trans t, h⟩) ?_ fun x m => ?_
  · rintro A B ⟨V, a, v, h⟩ ⟨W, b, w, k⟩
    refine ⟨V ∪ W, union_subset_union a b, v.union w, ?_⟩
    filter_upwards [h, k] with a h k S u s m
    exact union a S u V m v (h _ (by grind) (by grind) (m.inter v)) (k _ (by grind) (by grind) (m.diff v))
  · obtain ⟨V, v, h⟩ := small x m
    exact ⟨interior V, nhdsWithin_le_nhds (interior_mem_nhds.2 v), _, le_rfl, measurableSet_interior,
      h.mono fun _ h S u s => h S u (s.trans interior_subset)⟩

variable [T2Space X] [SecondCountableTopology X] [IsFiniteMeasureOnCompacts (volume : Measure X)] [SFinite (volume : Measure X)]

theorem near_integral (m : MeasurableSet U) (c : IsCompact (closure U)) {h : X × X → ℝ} (cont : Continuous h) (q : Set X → Set X → ℝ) {ε : ℝ}
    (add : ∀ S ⊆ U, ∀ T ⊆ U, ∀ Z, MeasurableSet S → MeasurableSet T → MeasurableSet Z →
      q S T = q (S ∩ Z) T + q (S \ Z) T ∧ q S T = q S (T ∩ Z) + q S (T \ Z))
    (near : ∀ p ∈ closure U ×ˢ closure U, ∃ W ∈ 𝓝 p, ∃ a, (∀ x ∈ W, |h x - a| ≤ ε) ∧ ∀ S ⊆ U, ∀ T ⊆ U, MeasurableSet S → MeasurableSet T → S ×ˢ T ⊆ W →
      |q S T - a * (volume.real S * volume.real T)| ≤ ε * (volume.real S * volume.real T)) :
    |q U U - ∫ x in U ×ˢ U, h x| ≤ 2 * ε * (volume.real U * volume.real U) := by
  have fin {S} (s : S ⊆ U) : volume S ≠ ⊤ := measure_ne_top_of_subset (s.trans subset_closure) c.measure_ne_top
  have int {S T} (s : S ⊆ U) (t : T ⊆ U) : IntegrableOn h (S ×ˢ T) :=
    (cont.continuousOn.integrableOn_compact (c.prod c)).mono_set (prod_mono (s.trans subset_closure) (t.trans subset_closure))
  let p (S T) := |q S T - ∫ x in S ×ˢ T, h x| ≤ 2 * ε * (volume.real S * volume.real T)
  have empty {S} (s : S ⊆ U) (m : MeasurableSet S) : p ∅ S ∧ p S ∅ :=
    ⟨by simpa [p] using (add ∅ (by simp) S s ∅ .empty m .empty).1, by simpa [p] using (add S s ∅ (by simp) ∅ m .empty .empty).2⟩
  have small {S T r} (s : S ⊆ U) (t : T ⊆ U) (k : ∀ x ∈ S ×ˢ T, |h x - r| ≤ ε)
      (l : |q S T - r * (volume.real S * volume.real T)| ≤ ε * (volume.real S * volume.real T)) : p S T := by
    have f : volume (S ×ˢ T) < ⊤ := (Measure.prod_prod ..).trans_lt (ENNReal.mul_lt_top (fin s).lt_top (fin t).lt_top)
    have e := norm_setIntegral_le_of_norm_le_const (f := fun x => h x - r) f k
    rw [integral_sub (int s t) (integrableOn_const f.ne), setIntegral_const, show volume.real (S ×ˢ T) = _ from measureReal_prod_prod ..] at e
    simp only [p, abs_le, Real.norm_eq_abs, smul_eq_mul] at e l ⊢
    constructor <;> linarith
  refine eventually_top.1 (eventually_of_small (p := fun (_ : Unit) S => p S U) m c (fun _ => (empty le_rfl m).1) ?_ fun x i => ?_) ()
  · intro _ S s Z a z e f
    have k := integral_inter_add_sdiff (z.preimage measurable_fst) (int s le_rfl)
    rw [show S ×ˢ U ∩ Prod.fst ⁻¹' Z = (S ∩ Z) ×ˢ U by ext; simp; tauto, show S ×ˢ U \ Prod.fst ⁻¹' Z = (S \ Z) ×ˢ U by ext; simp; tauto] at k
    simp only [p, abs_le, ← measureReal_inter_add_sdiff z (fin s), (add S s U le_rfl Z a m z).1] at e f ⊢
    constructor <;> linarith
  suffices ∀ᶠ S in (𝓝 x).smallSets, S ⊆ U → MeasurableSet S → p S U from
    let ⟨V, v, k⟩ := eventually_smallSets.1 this; ⟨V, v, .of_forall fun _ S u s => k S s u⟩
  refine eventually_of_small (p := fun S T => S ⊆ U → MeasurableSet S → p S T) m c (fun _ s a => (empty s a).2) ?_ fun y j => ?_
  · intro S T t Z b z e f s a
    specialize e s a; specialize f s a
    have k := integral_inter_add_sdiff (z.preimage measurable_snd) (int s t)
    rw [show S ×ˢ T ∩ Prod.snd ⁻¹' Z = S ×ˢ (T ∩ Z) by ext; simp; tauto, show S ×ˢ T \ Prod.snd ⁻¹' Z = S ×ˢ (T \ Z) by ext; simp; tauto] at k
    simp only [p, abs_le, ← measureReal_inter_add_sdiff z (fin t), (add S s T t Z a b z).2] at e f ⊢
    constructor <;> linarith
  obtain ⟨Z, z, r, osc, near⟩ := near (x, y) ⟨i, j⟩
  obtain ⟨V, v, W, w, k⟩ := mem_nhds_prod_iff.1 z
  refine ⟨W, w, (eventually_smallSets_subset.2 v).mono fun S e T t f b s a => ?_⟩
  replace k := (prod_mono e f).trans k
  exact small s t (fun _ m => osc _ (k m)) (near S s T t a b k)

end SteinbergRankThree.Picard.Wild
