import Gln.Motives.AbelianVarieties.Shtukas.Basic.Measure
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AnchoredPlaces

noncomputable section
namespace ShtukaTheory
open MeasureTheory
open scoped ENNReal

namespace Spot

theorem randomPlace_underlyingPrime_p (v : Spot) (h : v.p = 0 ∨ v.p.Prime) : v.pri.p = v.p := AlgebraicPrime.base_p h

def of (v : AlgebraicPrime) : Spot := ⟨v.p, v.exists_smul_base.choose⟩

@[simp] theorem of_p (v : AlgebraicPrime) : (of v).p = v.p := rfl
@[simp] theorem prime_of₂ (v : AlgebraicPrime) : (of v).pri = v := v.exists_smul_base.choose_spec

instance instInhabited : Inhabited Spot := ⟨0, 1⟩

end Spot

namespace HeightedPlaceSystem
variable (W : HeightedPlaceSystem) {p : ℕ} {A : Set W.Place}

theorem measurable_char : Measurable W.char := W.law.measurable.fst
theorem measurable_anchor : Measurable W.anchor := W.law.measurable.snd
theorem measurable_underlyingPrime : Measurable W.pri := AlgebraicPrime.measurable_param.comp W.law.measurable
theorem measurable_mover (v : Spot) : Measurable (W.mover v) := W.measurable_anchor.mul_const _
private theorem measurable_conj {X G : Type*} [MeasurableSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {c : X → ℕ} {a : X → G} (hc : Measurable c) (ha : Measurable a) (f : ℕ → G) :
    Measurable fun x => a x * f (c x) * (a x)⁻¹ :=
  have h : Measurable fun x : ℕ × G => x.2 * f x.1 * x.2⁻¹ :=
    measurable_from_prod_countable_right fun n => (IsTopologicalGroup.continuous_conj' (f n)).measurable
  h.comp (hc.prodMk ha)
theorem measurable_frob : Measurable W.frob := by
  have := measurable_conj W.measurable_char W.measurable_anchor fun p => (AlgebraicPrime.base p).frob
  unfold Preworld.frob
  exact this
theorem measurableSet_char (P : ℕ → Prop) : MeasurableSet {ω | P (W.char ω)} := W.measurable_char (t := {n | P n}) trivial

@[simp] theorem underlyingPrime_p_eq_char (ω : W.Place) : (W.pri ω).p = W.char ω := AlgebraicPrime.base_p (W.char_spec ω)

theorem measurePreserving_underlyingPrime : MeasurePreserving W.pri :=
  MeasurePreserving.comp ⟨AlgebraicPrime.measurable_param, rfl⟩ W.law

instance sigmaFinite_place : SigmaFinite (volume : Measure W.Place) := W.law.sigmaFinite

theorem above_apply (p : ℕ) (A : Set W.Place) : W.above p A = volume (A ∩ {ω | W.char ω = p}) :=
  Measure.restrict_apply' (W.measurableSet_char (· = p))

theorem above_le_volume (p : ℕ) : W.above p ≤ volume := Measure.restrict_le_self

theorem ae_above (p : ℕ) : ∀ᵐ ω ∂W.above p, W.char ω = p := ae_restrict_mem (W.measurableSet_char (· = p))

theorem above_eq_zero (h : ¬ (p = 0 ∨ p.Prime)) : W.above p = 0 := by
  have : {ω | W.char ω = p} = ∅ := Set.eq_empty_of_forall_notMem fun ω e => h (e ▸ W.char_spec ω)
  rw [Preworld.above, this, Measure.restrict_empty]

theorem measurePreserving_prime_above (h : p = 0 ∨ p.Prime) : MeasurePreserving W.pri (W.above p) (AlgebraicPrime.lawAt p) := by
  simpa [AlgebraicPrime.volume_restrict h, Preworld.above] using W.measurePreserving_underlyingPrime.restrict_preimage (AlgebraicPrime.measurableSet_p (· = p))

theorem above_anchor (h : p = 0 ∨ p.Prime) : MeasurePreserving W.anchor (W.above p) haar := by
  refine ⟨W.measurable_anchor, Measure.ext fun s hs => ?_⟩
  have := W.law.measure_preimage ((measurableSet_singleton p).prod hs).nullMeasurableSet
  rw [Measure.prod_prod, countPrimes, Measure.restrict_eq_self _ (by simpa using h), Measure.count_singleton, one_mul] at this
  rw [Measure.map_apply W.measurable_anchor hs, above_apply, ← this]
  exact congrArg _ (Set.ext fun _ => and_comm)

theorem above_mover {v : Spot} (h : v.p = 0 ∨ v.p.Prime) : MeasurePreserving (W.mover v) (W.above v.p) haar :=
  (measurePreserving_mul_right haar v.g⁻¹).comp (W.above_anchor h)

theorem isProbability_above (h : p = 0 ∨ p.Prime) : IsProbabilityMeasure (W.above p) :=
  ⟨by simpa using (W.above_anchor h).measure_preimage (s := .univ) MeasurableSet.univ.nullMeasurableSet⟩

instance isProbability_above_zero : IsProbabilityMeasure (W.above 0) := W.isProbability_above (.inl rfl)

instance isZeroOrProbability_above : IsZeroOrProbabilityMeasure (W.above p) := by
  by_cases h : p = 0 ∨ p.Prime
  · have := W.isProbability_above h; infer_instance
  · rw [W.above_eq_zero h]; infer_instance

instance nonempty_place : Nonempty W.Place := nonempty_of_isProbabilityMeasure (W.above 0)

theorem exists_char_eq (h : p = 0 ∨ p.Prime) : ∃ ω, W.char ω = p :=
  have := W.isProbability_above h
  (W.ae_above p).exists

theorem volume_eq_sum_above : (volume : Measure W.Place) = .sum W.above := by
  have := Measure.restrict_iUnion (μ := (volume : Measure W.Place)) (s := fun p => {ω | W.char ω = p})
    (fun p q ne => Set.disjoint_left.2 fun _ a b => ne (a.symm.trans b)) fun p => W.measurableSet_char (· = p)
  rwa [show ⋃ p, {ω | W.char ω = p} = .univ by ext; simp, Measure.restrict_univ] at this

theorem volume_eq_tsum_above (A : Set W.Place) : volume A = ∑' p, W.above p A := by
  rw [← Measure.sum_apply_of_countable, ← volume_eq_sum_above]

theorem withDensity_char (c : ℕ → ℝ≥0∞) (A : Set W.Place) :
    (volume.withDensity fun ω => c (W.char ω)) A = ∑' p, c p * W.above p A := by
  conv_lhs => rw [W.volume_eq_sum_above, withDensity_sum, Measure.sum_apply_of_countable]
  refine tsum_congr fun p => ?_
  rw [withDensity_congr_ae (g := fun _ => c p) ((W.ae_above p).mono fun _ e => congrArg c e), withDensity_const]
  rfl

variable (w : Weight)

theorem measurable_density : Measurable fun ω => w.d (W.pri ω) := w.measurable.comp W.measurable_underlyingPrime

theorem weighted_apply (A : Set W.Place) : W.weighted w A = ∫⁻ ω in A, .ofReal (w.d (W.pri ω)) := withDensity_apply' _ A

theorem measurePreserving_prime_weighted : MeasurePreserving W.pri (W.weighted w) w.law := by
  refine ⟨W.measurable_underlyingPrime, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply W.measurable_underlyingPrime hs, weighted_apply, w.law_apply]
  have := W.measurePreserving_underlyingPrime.setLIntegral_comp_preimage hs w.measurable.ennreal_ofReal
  exact this

instance isProbability_weighted : IsProbabilityMeasure (W.weighted w) :=
  ⟨by rw [← Set.preimage_univ (f := W.pri), ← Measure.map_apply W.measurable_underlyingPrime .univ, (W.measurePreserving_prime_weighted w).map_eq, measure_univ]⟩

theorem ae_weighted : ∀ᵐ ω ∂W.weighted w, w.d (W.pri ω) ≠ 0 :=
  (W.measurePreserving_prime_weighted w).quasiMeasurePreserving.ae (p := fun v => w.d v ≠ 0) w.ae_ne_zero

theorem lintegral_weighted (f : W.Place → ℝ≥0∞) : ∫⁻ ω, f ω ∂W.weighted w = ∫⁻ ω, .ofReal (w.d (W.pri ω)) * f ω :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ (W.measurable_density w).ennreal_ofReal (by simp) f

theorem integral_weighted (f : W.Place → ℝ) : ∫ ω, f ω ∂W.weighted w = ∫ ω, w.d (W.pri ω) * f ω := by
  rw [Preworld.weighted, integral_withDensity_eq_integral_toReal_smul (W.measurable_density w).ennreal_ofReal (by simp)]
  simp [w.nonneg]

theorem integral_comp_pri_of_measurable {f : AlgebraicPrime → ℝ} (hf : Measurable f) : ∫ ω, f (W.pri ω) = ∫ v, f v := by
  rw [← W.measurePreserving_underlyingPrime.map_eq, integral_map W.measurable_underlyingPrime.aemeasurable hf.aestronglyMeasurable]

theorem integral_weighted_prime {f : AlgebraicPrime → ℝ} (hf : Measurable f) : ∫ ω, f (W.pri ω) ∂W.weighted w = ∫ v, f v ∂w.law := by
  rw [← (W.measurePreserving_prime_weighted w).map_eq, integral_map W.measurable_underlyingPrime.aemeasurable hf.aestronglyMeasurable]

variable {w} {w' : Weight}

theorem weighted_le_volume {c : ℝ} (h : ∀ v, w.d v ≤ c) : W.weighted w ≤ ENNReal.ofReal c • volume := by
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun _ => ENNReal.ofReal_le_ofReal (h _))

theorem weighted_le_weighted {c : ℝ} (h : ∀ v, w.d v ≤ c * w'.d v) : W.weighted w ≤ ENNReal.ofReal c • W.weighted w' := by
  rw [Preworld.weighted, Preworld.weighted, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  exact withDensity_mono (.of_forall fun _ => (ENNReal.ofReal_le_ofReal (h _)).trans_eq (ENNReal.ofReal_mul' (w'.nonneg _)))

theorem weighted_le_sum {S : Finset ℕ} {c : ℕ → ℝ} (h : ∀ v, w.d v ≠ 0 → v.p ∈ S ∧ w.d v ≤ c v.p) (A : Set W.Place) :
    W.weighted w A ≤ ∑ p ∈ S, .ofReal (c p) * W.above p A := by
  have := W.withDensity_char (fun p => if p ∈ S then .ofReal (c p) else 0) A
  rw [tsum_eq_sum (s := S) (by simp +contextual), Finset.sum_congr rfl fun p hp => by rw [ite_eq_left hp]] at this
  rw [← this]
  refine withDensity_mono (.of_forall fun ω => ?_) A
  by_cases z : w.d (W.pri ω) = 0
  · simp [z]
  · obtain ⟨a, b⟩ := h _ z
    rw [underlyingPrime_p_eq_char] at a b
    simpa only [ite_eq_left a] using ENNReal.ofReal_le_ofReal b

theorem weighted_eq_sum {S : Finset ℕ} {c : ℕ → ℝ} (h : ∀ v, w.d v = if v.p ∈ S then c v.p else 0) (A : Set W.Place) :
    W.weighted w A = ∑ p ∈ S, .ofReal (c p) * W.above p A := by
  have := W.withDensity_char (fun p => .ofReal (if p ∈ S then c p else 0)) A
  rw [tsum_eq_sum (s := S) (by simp +contextual), Finset.sum_congr rfl fun p hp => by rw [ite_eq_left hp]] at this
  simpa only [Preworld.weighted, h, underlyingPrime_p_eq_char] using this

theorem weighted_single (h : p = 0 ∨ p.Prime) : W.weighted (.single p h) = W.above p :=
  Measure.ext fun A _ => by
    simpa using W.weighted_eq_sum (w := .single p h) (S := {p}) (c := fun _ => 1) (by simp) A

variable {H H' : Subgroup GalQ} {v : Spot}

theorem measurableSet_mover (v : Spot) (o : IsOpen (H : Set GalQ)) : MeasurableSet {ω | W.mover v ω ∈ H} :=
  W.measurable_mover v o.measurableSet

theorem anchored_apply (o : IsOpen (H : Set GalQ)) (A : Set W.Place) :
    W.anchored H v A = H.index * W.above v.p (A ∩ {ω | W.mover v ω ∈ H}) := by
  rw [Preworld.anchored, Measure.smul_apply, Measure.restrict_apply' (W.measurableSet_mover v o)]; rfl

@[simp] theorem anchored_top (v : Spot) : W.anchored ⊤ v = W.above v.p := by simp [Preworld.anchored]

theorem anchored_le_above (H : Subgroup GalQ) (v : Spot) : W.anchored H v ≤ (H.index : ℝ≥0∞) • W.above v.p :=
  fun A => mul_le_mul_right (Measure.restrict_le_self (μ := W.above v.p) A) (H.index : ℝ≥0∞)

theorem anchored_le_volume (H : Subgroup GalQ) (v : Spot) : W.anchored H v ≤ (H.index : ℝ≥0∞) • volume :=
  fun A => (W.anchored_le_above H v A).trans (mul_le_mul_right (W.above_le_volume v.p A) (H.index : ℝ≥0∞))

theorem anchored_le_anchored (le : H ≤ H') (v : Spot) : W.anchored H v ≤ (H.relIndex H' : ℝ≥0∞) • W.anchored H' v := by
  rw [Preworld.anchored, Preworld.anchored, smul_smul, ← Nat.cast_mul, Subgroup.relIndex_mul_index le]
  exact fun A => mul_le_mul_right (Measure.restrict_mono (μ := W.above v.p) (s := {ω | W.mover v ω ∈ H})
    (s' := {ω | W.mover v ω ∈ H'}) (fun _ h => le h) le_rfl A) (H.index : ℝ≥0∞)

theorem ae_anchored (o : IsOpen (H : Set GalQ)) (v : Spot) : ∀ᵐ ω ∂W.anchored H v, W.char ω = v.p ∧ W.mover v ω ∈ H :=
  Measure.ae_smul_measure ((ae_restrict_of_ae (W.ae_above v.p)).and (ae_restrict_mem (W.measurableSet_mover v o))) _

theorem anchored_mover (o : IsOpen (H : Set GalQ)) (h : v.p = 0 ∨ v.p.Prime) :
    MeasurePreserving (W.mover v) (W.anchored H v) (haarOn H) :=
  ((W.above_mover h).restrict_preimage o.measurableSet).smul_measure _

theorem isProbability_anchored (o : IsOpen (H : Set GalQ)) (h : v.p = 0 ∨ v.p.Prime) :
    IsProbabilityMeasure (W.anchored H v) :=
  have := isProbability_haarOn o
  ⟨by simpa using (W.anchored_mover o h).measure_preimage (s := .univ) MeasurableSet.univ.nullMeasurableSet⟩

instance isFinite_anchored : IsFiniteMeasure (W.anchored H v) :=
  ⟨(W.anchored_le_above H v _).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ _))⟩

theorem anchored_mul {g : GalQ} (hg : g ∈ H) : W.anchored H ⟨v.p, g * v.g⟩ = W.anchored H v := by
  simp [Preworld.anchored, Preworld.mover, ← mul_assoc, H.mul_mem_cancel_right (H.inv_mem hg)]

end HeightedPlaceSystem
end ShtukaTheory
