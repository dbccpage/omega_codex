import Gln.GaussianModel.QuaternionForms.Spectral.Potential.Measures

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {R : Type} [NRing R] {μ ν : Measure (Pt R)}

namespace Potential

theorem tail_eq (μ : Measure (Pt R)) [IsFiniteMeasure μ] {u : Pt R → ℝ≥0∞} (m : Measurable u) : μ {x | 1 < u x} =
    ⨆ (q : ℚ) (_ : (0 : ℝ) < q), (∫⁻ x, min (u x) (.ofReal (1 + q)) ∂μ - ∫⁻ x, min (u x) (.ofReal 1) ∂μ) / .ofReal q := by
  simp +contextual only [ENNReal.ofReal_add zero_le_one, le_of_lt, ENNReal.ofReal_one]
  have e (t δ) : ∫⁻ x, min (u x) 1 + {x | t < u x}.indicator (fun _ => δ) x ∂μ = ∫⁻ x, min (u x) 1 ∂μ + δ * μ {x | t < u x} := by
    rw [lintegral_add_left (by fun_prop), lintegral_indicator_const (measurableSet_lt measurable_const m)]
  refine le_antisymm ?_ (iSup₂_le fun q _ => ENNReal.div_le_of_le_mul' (tsub_le_iff_left.2 (e .. ▸ lintegral_mono fun x => ?_)))
  · have : {x | 1 < u x} ⊆ ⋃ q : {q : ℚ // (0 : ℝ) < q}, {x | 1 + .ofReal q.1 < u x} := fun x l =>
      let ⟨q, _, p, l⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (tsub_pos_of_lt l)
      mem_iUnion.2 ⟨⟨q, ENNReal.ofReal_pos.1 p⟩, lt_tsub_iff_left.1 l⟩
    have a : Antitone fun q : {q : ℚ // (0 : ℝ) < q} => {x | 1 + .ofReal q.1 < u x} := fun _ _ _ => by dsimp only; gcongr
    grw [this, a.measure_iUnion]
    refine iSup_le fun q => le_iSup₂_of_le q.1 q.2 ?_
    rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 q.2).ne') (by simp), mul_comm]
    refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top (by simp) (lintegral_mono fun x => min_le_right (u x) 1)) (e .. ▸ lintegral_mono fun x => ?_)
    by_cases l : 1 + .ofReal q.1 < u x
    · simp [l, l.le, le_self_add.trans l.le]
    · simp [l]
  · obtain l | l := lt_or_ge 1 (u x)
    · simp [l, l.le]
    · simp [l]

def tails (L : List R) : Set (Pt R) := {x | ∀ a ∈ L, 1 < x.len a}

theorem measurable_tails (L : List R) : MeasurableSet (tails L) := by
  simp only [tails, ofPred_forall]
  exact .biInter L.finite_toSet.countable fun a _ => measurableSet_lt measurable_const (Pt.measurable_len a)

theorem isPiSystem_tails : IsPiSystem (range (tails (R := R))) := by
  rintro _ ⟨L, rfl⟩ _ ⟨L', rfl⟩ -
  exact ⟨L ++ L', Set.ext fun _ => List.forall_mem_append⟩

theorem tails_le : .generateFrom (range tails) ≤ (inferInstance : MeasurableSpace (Pt R)) :=
  MeasurableSpace.generateFrom_le (forall_mem_range.2 measurable_tails)

theorem lowest {E : Type} [VField E] {a b : E} {r s : ℝ} (p : 0 ≤ s) (h : ∀ t, 0 ≤ t → rks t b = min r (rks t a) + (1 - r)) :
    lenTo s a ≤ lenTo s b + s * (1 - r) ∧ (r ≤ rks s a → len b = .ofReal (lenTo s b) ∧ lenTo s b ≤ lenTo s a + s * (rks s a - 1)) := by
  have le (a b : E) (c : ℝ) (l : ∀ t ∈ Ioc 0 s, rks t b ≤ rks t a + c) : lenTo s a ≤ lenTo s b + s * c := by
    have i (a : E) : IntegrableOn (fun t => 1 - rks t a) (Ioc 0 s) := (intervalIntegrable_const.sub (monotone_rks a).intervalIntegrable).1
    have j : IntegrableOn (fun _ : ℝ => c) (Ioc 0 s) := intervalIntegrable_const.1
    have := setIntegral_mono_on (i a) ((i b).add j) measurableSet_Ioc fun t m => by dsimp; linarith [l t m]
    simpa [integral_add (i b) j, p, lenTo] using this
  refine ⟨le _ _ _ fun t m => by simp [h t m.1.le], fun l => ⟨len_eq_lenTo (by simp [h s p, l]), le _ _ _ fun t m => ?_⟩⟩
  have := rks_mono a m.2
  rw [h t m.1.le]
  grind

variable [HasConst R]

theorem exists_inter (a b : R) : ∃ d : ℕ → R, ∀ x : Pt R, ∀ᶠ n in atTop, 1 < x.len (d n) ↔ 1 < x.len a ∧ 1 < x.len b := by
  choose d _ l using fun n : ℕ => exists_min a b n.cast_nonneg (Nat.one_div_pos_of_nat (n := n))
  refine ⟨d, fun x => ?_⟩
  simp only [← lt_min_iff]
  by_cases h : 1 < min (x.len a) (x.len b)
  · have t (a) : Tendsto (fun n : ℕ => ENNReal.ofReal (x.lenTo n a)) atTop (𝓝 (x.len a)) :=
      tendsto_atTop_iSup fun _ _ l => ENNReal.ofReal_le_ofReal (x.lenTo_mono a (Nat.mono_cast l))
    have := ENNReal.Tendsto.sub ((t a).min (t b)) (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (by simp)
    exact (this.eventually_const_lt (u := 1) (by simpa using h)).mono fun n k => iff_of_true (k.trans_le (tsub_le_iff_right.2 (l n x).2)) h
  · exact .of_forall fun n => iff_of_false (fun k => h (k.trans_le (l n x).1)) h

theorem measurable_of_tails {m : MeasurableSpace (Pt R)} (h : ∀ a, MeasurableSet[m] {x : Pt R | 1 < x.len a}) {u} (b : IsBasicPotential u) :
    Measurable[m] u := by
  have len (a : R) : Measurable[m] fun x : Pt R => x.len a := measurable_of_Ioi fun t => by
    have : (fun x : Pt R => x.len a) ⁻¹' Ioi t = ⋃ (q : ℚ) (_ : t < .ofReal q), {x : Pt R | .ofReal q < x.len a} := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun l => let ⟨q, _, i, j⟩ := ENNReal.lt_iff_exists_rat_btwn.1 l; ⟨q, i, j⟩, fun ⟨_, i, j⟩ => i.trans j⟩
    refine this ▸ .iUnion fun q => .iUnion fun l => ?_
    have p := ENNReal.ofReal_pos.1 l.pos
    obtain ⟨b, -, e⟩ := exists_mul a (inv_pos.2 p).le
    simpa only [e, ← not_le, ENNReal.ofReal_inv_of_pos p, ENNReal.inv_mul_le_iff l.pos.ne' ENNReal.ofReal_ne_top, mul_one] using h b
  induction b with
  | add _ _ i j => exact i.add j
  | min _ _ i j => exact i.min j
  | const_mul _ _ i => exact i.const_mul _
  | lenTo s a =>
    obtain p | p := le_or_gt s 0
    · simp [← Pt.lenTo_hom, lenTo_of_nonpos p]
    choose! b e using fun r : ℚ => Pt.exists_lowest a (r := r)
    refine measurable_of_Iio fun t => ?_
    suffices (fun x : Pt R => x.lenTo s a) ⁻¹' Iio t = ⋃ (r : ℚ) (_ : (r : ℝ) ∈ Icc 0 1), {x : Pt R | x.len (b r) < .ofReal (t - s * (1 - r))} from
      this ▸ .iUnion fun r => .iUnion fun _ => len _ measurableSet_Iio
    ext x
    simp only [mem_iUnion, mem_preimage, mem_Iio, mem_ofPred, ← Pt.lenTo_hom, ← Pt.len_hom]
    refine ⟨fun l => ?_, fun ⟨r, i, l⟩ => ?_⟩
    · obtain ⟨δ, q, l⟩ := exists_pos_mul_lt (sub_pos.2 l) s
      obtain ⟨r, z, i, j⟩ : ∃ r : ℚ, (0 : ℝ) ≤ r ∧ rks s (x a) - δ < r ∧ r ≤ rks s (x a) :=
        let ⟨r, i, j⟩ := exists_rat_btwn (sub_lt_self (rks s (x a)) q); ⟨max r 0, by simp [i, j.le]⟩
      have o := j.trans (rks_le_one ..)
      obtain ⟨k, n⟩ := (lowest p.le (e r z o x)).2 j
      exact ⟨r, ⟨z, o⟩, k ▸ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (lenTo_nonneg ..)).2 (by nlinarith)⟩
    · linarith [(lowest p.le (e r i.1 i.2 x)).1, (ENNReal.ofReal_lt_ofReal_iff'.1 ((lenTo_le_len s _).trans_lt l)).1]

theorem measurable_basic {u : Pt R → ℝ} (b : IsBasicPotential u) : Measurable[.generateFrom (range tails)] u :=
  measurable_of_tails (m := .generateFrom (range tails)) (fun a => .basic _ ⟨[a], by simp [tails]⟩) b

theorem tails_induction {P : Set (Pt R) → Prop} (one : ∀ a, P {x | 1 < x.len a}) (lim : ∀ V (W : ℕ → Set (Pt R)), (∀ n, P (W n)) →
    (∀ (μ : Measure (Pt R)) [IsFiniteMeasure μ], Tendsto (fun n => μ (W n)) atTop (𝓝 (μ V))) → P V) (L) : P (tails L) := by
  suffices ∀ a, P (tails (a :: L)) by simpa [tails] using this 0
  induction L with
  | nil => simpa [tails]
  | cons b L i =>
    intro a
    obtain ⟨d, e⟩ := exists_inter a b
    exact lim _ _ (fun n => i (d n)) fun μ _ => tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ μ (fun _ => measurable_tails _)
      fun x => (e x).mono fun n e => by simp [tails, e, and_assoc]

end Potential

open Potential

theorem Pt.measure_ext_min [HasConst R] [μ.Regular] [ν.Regular]
    (h : ∀ a (s : ℝ), 0 < s → ∫⁻ x, min (x.len a) (.ofReal s) ∂μ = ∫⁻ x, min (x.len a) (.ofReal s) ∂ν) : μ = ν := by
  have e := tails_induction (P := fun V => μ V = ν V)
    (fun a => by simp +contextual only [tail_eq _ (measurable_len a), h, one_pos, add_pos])
    fun V W e t => tendsto_nhds_unique ((t μ).congr e) (t ν)
  have : μ.trim tails_le = ν.trim tails_le := @Measure.ext _ (.generateFrom (range tails)) _ _ fun W k => by
    rw [trim_measurableSet_eq _ k, trim_measurableSet_eq _ k]
    exact ext_on_measurableSpace_of_generate_finite _ _ (forall_mem_range.2 e) tails_le rfl isPiSystem_tails (by simpa [tails] using e []) k
  refine Pt.measure_ext fun u b => ?_
  have k := (measurable_basic b).stronglyMeasurable
  rw [integral_trim tails_le k, this, ← integral_trim tails_le k]

theorem Pt.isKernel_min {α : Type*} [HasConst R] [TopologicalSpace α] {κ : α → Measure (Pt R)} (r : ∀ i, (κ i).Regular)
    (b : ∃ C : NNReal, ∀ i, κ i univ ≤ C) (h : ∀ a (s : ℝ), 0 < s → Baire fun i => ∫⁻ x, min (x.len a) (.ofReal s) ∂κ i) : IsKernel κ := by
  let _ := baire α
  have e := tails_induction (P := fun V => Baire fun i => κ i V)
    (fun a => by
      simp only [tail_eq _ (measurable_len a)]
      exact .iSup fun q => .iSup fun p => ((h a _ (add_pos one_pos p)).sub (h a 1 one_pos)).div_const _)
    fun V W e t => measurable_of_tendsto_metrizable e (tendsto_pi_nhds.2 fun i => t (κ i))
  have e (L) : Baire fun i => (κ i).trim tails_le (tails L) := by
    simpa only [trim_measurableSet_eq tails_le (.basic _ (mem_range_self L))] using e L
  have : Measurable fun i => (κ i).trim tails_le := @Measurable.measure_of_isPiSystem α (Pt R) _ (.generateFrom (range tails))
    (fun i => (κ i).trim tails_le) (fun i => isFiniteMeasure_trim _) _ rfl isPiSystem_tails (forall_mem_range.2 e) (by simpa [tails] using e [])
  refine isKernel r b fun u b => ?_
  have k := ENNReal.measurable_ofReal.comp (measurable_basic b)
  have e (i) : ∫ x, u x ∂κ i = (∫⁻ x, (ENNReal.ofReal ∘ u) x ∂(κ i).trim tails_le).toReal := by
    rw [lintegral_trim _ k]; exact integral_eq_lintegral_of_nonneg_ae (.of_forall b.nonneg) b.continuous.aestronglyMeasurable
  simp only [e]
  exact ((Measure.measurable_lintegral k).comp this).ennreal_toReal

end QuaternionForms
