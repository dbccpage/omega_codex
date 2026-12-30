import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Defs
import Gln.GaussianModel.MaassForms.Line.Sites.Equidistribution

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology MeasureTheory Set Line Adelic
open scoped Classical

variable {ℓ : ℕ} [Fact ℓ.Prime] {L : Lin} [World L] {δ ε M : ℝ}

instance : IsProbabilityMeasure (volume.restrict Legs.square) := ⟨by simp [Legs.square, Real.volume_pi_Ico]⟩

theorem square_subset : Legs.square ⊆ Icc 0 1 := fun _ h => ⟨fun i => (h i trivial).1, fun i => (h i trivial).2.le⟩

theorem measurableSet_unit : MeasurableSet Legs.square := .univ_pi fun _ => measurableSet_Ico

theorem exists_below {P : Pattern L (Fin 2 → ℝ)} (b : P.Balanced δ) (e : 0 < ε) : ∃ (I : Finset (L.Sub Unit)) (φ : L.Sub Unit → (Fin 2 → ℝ) → ℝ),
    (∀ Y ∈ I, rk Y = 1 / 2 ∧ Y ∈ range P ∧ Continuous (φ Y) ∧ HasCompactSupport (φ Y) ∧ ∀ u, φ Y u ∈ Icc 0 1 ∧ (φ Y u ≠ 0 → P u = Y)) ∧
    ∀ h : L.Sub Unit → ℝ, (∀ Y, h Y ∈ Icc 0 1) → (∫ u in Legs.square, h (P u)) - ε ≤ ∑ Y ∈ I, (∫ u, φ Y u) * h Y := by
  let I := P.finite.toFinset.filter (rk · = 1 / 2)
  let ν := volume.restrict Legs.square
  let O (Y) := interior {u | P u = Y}
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (I.card : ℝ)
  have (Y : L.Sub Unit) : ∃ φ : (Fin 2 → ℝ) → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ u, φ u ∈ Icc 0 1 ∧ (φ u ≠ 0 → P u = Y)) ∧ ν.real (O Y) ≤ (∫ u, φ u) + η := by
    obtain ⟨K, s, k, l⟩ := (isOpen_interior (s := {u | P u = Y})).measurableSet.exists_isCompact_lt_add (μ := ν) (MeasureTheory.measure_ne_top (volume.restrict Legs.square) (O Y)) (ENNReal.ofReal_pos.2 p).ne'
    obtain ⟨φ, one, zero, c, r⟩ := exists_continuous_one_zero_of_isCompact k isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 s)
    refine ⟨φ, φ.continuous, c, fun u => ⟨r u, fun n => interior_subset (s := {u | P u = Y}) (not_not.1 (mt (zero ·) n))⟩, ?_⟩
    have i : 0 ≤ ∫ u, φ u := integral_nonneg fun u => (r u).1
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) (l.le.trans ?_)
    rw [ENNReal.ofReal_add i p.le]; gcongr
    exact (Measure.restrict_apply_le ..).trans ((φ.continuous.integrable_of_hasCompactSupport c).measure_le_integral (.of_forall fun u => (r u).1) fun _ m => (one m).ge)
  choose φ c k r l using this
  refine ⟨I, φ, fun Y m => ⟨(Finset.mem_filter.1 m).2, by simpa using (Finset.mem_filter.1 m).1, c Y, k Y, r Y⟩, fun h r => ?_⟩
  have : ∫ u, h (P u) ∂ν = ∫ u, ∑ Y ∈ I, (O Y).indicator (fun _ => h Y) u ∂ν := integral_congr_ae <| by
    filter_upwards [ae_restrict_of_ae P.steady, ae_restrict_mem measurableSet_unit] with u s m
    rw [Finset.sum_eq_single_of_mem (P u) (by simp [I, b.rk_eq u m]) fun Y _ n => indicator_of_notMem (fun m => n (Eq.symm (interior_subset (s := {u | P u = Y}) m))) _,
      indicator_of_mem (mem_interior_iff_mem_nhds.2 s)]
  rw [this, integral_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_interior]
  grw [Finset.sum_le_sum (g := fun Y => (∫ u, φ Y u) * h Y + η) fun Y _ => ?_]
  · simp [Finset.sum_add_distrib, small.le]
  · rw [integral_indicator_const _ measurableSet_interior, smul_eq_mul]; nlinarith [l Y, (r Y).1, (r Y).2]

def re : Plane ℓ →+ Fin 2 → ℝ := (AddMonoidHom.fst ℝ (Af ℓ)).compLeft _

@[fun_prop] theorem continuous_re : Continuous (re (ℓ := ℓ)) := continuous_pi fun i => (continuous_apply i).fst

@[simp] theorem re_realAddr (x) : re (realAddr ℓ x) = x := rfl

structure IsStrip (Λ : AddSubgroup (Plane ℓ)) : Prop where
  isOpen : IsOpen (Λ : Set (Plane ℓ))
  real (x) : realAddr ℓ x ∈ Λ
  compact {K} : IsCompact K → IsCompact (re ⁻¹' K ∩ (Λ : Set (Plane ℓ)))

def height (Λ : AddSubgroup (Plane ℓ)) : ℝ := volume.real (re ⁻¹' Legs.square ∩ (Λ : Set (Plane ℓ)))

namespace IsStrip
variable {Λ : AddSubgroup (Plane ℓ)} (s : IsStrip Λ)
include s

theorem map_re : 0 < height Λ ∧ (volume.restrict (Λ : Set (Plane ℓ))).map re = (height Λ).toNNReal • volume := by
  set ν := (volume.restrict (Λ : Set (Plane ℓ))).map re
  have e {K} (m : MeasurableSet K) : ν K = volume (re ⁻¹' K ∩ (Λ : Set (Plane ℓ))) := by
    rw [Measure.map_apply continuous_re.measurable m, Measure.restrict_apply' s.isOpen.measurableSet]
  have : ν.IsAddHaarMeasure :=
    { lt_top_of_isCompact _ k := e k.measurableSet ▸ (s.compact k).measure_lt_top
      open_pos := fun O o ⟨x, m⟩ => e o.measurableSet ▸ ((o.preimage continuous_re).inter s.isOpen).measure_ne_zero _ ⟨realAddr ℓ x, m, s.real x⟩
      map_add_left_eq_self x := Measure.ext fun K m => by
        rw [Measure.map_apply (measurable_const_add x) m, e (measurable_const_add x m), e m, ← measure_preimage_add _ (realAddr ℓ x) (re ⁻¹' K ∩ _)]
        congr 1; ext v; simp [Λ.add_mem_cancel_left (s.real x)] }
  have h := ν.isAddLeftInvariant_eq_smul volume
  have : height Λ = ν.addHaarScalarFactor volume := by
    rw [height, Measure.real, ← e measurableSet_unit]; conv_lhs => rw [h]
    simp [Legs.square, Real.volume_pi_Ico]
  rw [this, Real.toNNReal_coe]
  exact ⟨Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure .., h⟩

theorem exists_div {φ : (Fin 2 → ℝ) → ℝ} (n : ∀ u, 0 ≤ φ u) (c : Continuous φ) (k : HasCompactSupport φ) :
    ∃ D : Div ℓ, (∀ v, D v = if v ∈ Λ then φ (re v) else 0) ∧ D.mass = height Λ * ∫ u, φ u := by
  refine ⟨divisor ((Λ : Set (Plane ℓ)).indicator fun v => φ (re v)) (indicator_nonneg fun _ _ => n _)
    (IsClopen.continuous_indicator ⟨Λ.isClosed_of_isOpen s.isOpen, s.isOpen⟩ (by fun_prop))
    (.intro (s.compact k) fun v h => indicator_apply_eq_zero.2 fun m => image_eq_zero_of_notMem_tsupport fun t => h ⟨t, m⟩), fun _ => by simp [indicator], ?_⟩
  rw [mass_div, coe_divisor, integral_indicator s.isOpen.measurableSet, ← integral_map continuous_re.aemeasurable c.aestronglyMeasurable, s.map_re.2]
  simp [NNReal.smul_def, s.map_re.1.le]

end IsStrip

structure Marking (μ : Plane ℓ → L.Sub Unit) (M δ : ℝ) : Prop where
  pos : 0 < M
  rk_eq {v} : μ v ≠ ⊤ → rk (μ v) = 1 / 2
  outer : ∀ ε > 0, ∃ D : Div ℓ, D.mass ≤ M * (1 + ε) ∧ ∀ v, μ v ≠ ⊤ → 1 ≤ D v
  inner : ∀ ε > 0, ∃ (I : Finset (L.Sub Unit)) (D : L.Sub Unit → Div ℓ), (∀ Y ∈ I, Y ≠ ⊤ ∧ Y ∈ range μ ∧ ∀ v, D Y v ≤ 1 ∧ (D Y v ≠ 0 → μ v = Y)) ∧
    M * (1 - ε) ≤ ∑ Y ∈ I, (D Y).mass ∧ ∀ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding L Ω) (Z), M * (rk Z / 2 - δ - ε) ≤ ∑ Y ∈ I, (D Y).mass * exc Z (j Y)

theorem le_integral_excess {P : Pattern L (Fin 2 → ℝ)} (b : P.Balanced δ) {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding L Ω) (Z) :
    rk Z / 2 - δ ≤ ∫ u in Legs.square, exc Z (j (P u)) := by
  have i : IntegrableOn (fun u => rk (Z ⊓ j (P u))) Legs.square := by
    refine Integrable.of_bound (.restrict ?_) 1 (.of_forall fun _ => by simpa [abs_of_nonneg] using rk_le_one _)
    rw [← Measure.restrict_eq_self_of_ae_mem (s := {u | ContinuousAt (fun u => rk (Z ⊓ j (P u))) u})
      (P.steady.mono fun u h => (EventuallyEq.fun_comp h fun Y => rk (Z ⊓ j Y)).continuousAt)]
    exact (continuousOn_of_forall_continuousAt fun _ => id).aestronglyMeasurable (measurableSet_of_continuousAt _)
  simp only [excess_eq_rank_sub_rank_inf₂]
  rw [integral_sub (integrable_const _) i, integral_const, probReal_univ, one_smul]
  linarith [b.le j Z]

theorem IsStrip.marking {Λ : AddSubgroup (Plane ℓ)} (s : IsStrip Λ) {P : Pattern L (Fin 2 → ℝ)} (b : P.Balanced δ) :
    Marking (fun v => if v ∈ Λ then P (re v) else ⊤) (height Λ) δ := by
  have p := s.map_re.1
  have mem {v} (h : (if v ∈ Λ then P (re v) else ⊤) ≠ ⊤) : v ∈ Λ ∧ re v ∈ Legs.square := by have := b.eq_top (re v); grind
  refine ⟨p, fun h => by simpa only [(mem h).1, ite_true] using b.rk_eq _ (mem h).2, fun ε e => ?_, fun ε e => ?_⟩
  · have : volume (Icc (0 : Fin 2 → ℝ) 1) < .ofReal (1 + ε) := by simpa [Real.volume_Icc_pi]
    simp only [isCompact_Icc.measure_eq_biInf_integral_hasCompactSupport, iInf_lt_iff] at this
    obtain ⟨φ, c, k, one, n, l⟩ := this
    obtain ⟨D, d, m⟩ := s.exists_div n c k
    exact ⟨D, by grw [m, (ENNReal.ofReal_lt_ofReal_iff'.1 l).1], fun v h => by simp [d, (mem h).1, one (square_subset (mem h).2)]⟩
  obtain ⟨I, φ, h, sum⟩ := exists_below b e
  choose half mem c k r using h
  choose! D d m using fun Y i => s.exists_div (fun u => (r Y i u).1.1) (c Y i) (k Y i)
  have key (h : L.Sub Unit → ℝ) (r : ∀ Y, h Y ∈ Icc 0 1) : height Λ * ((∫ u in Legs.square, h (P u)) - ε) ≤ ∑ Y ∈ I, (D Y).mass * h Y := by
    grw [sum h r, Finset.mul_sum]; exact Finset.sum_le_sum fun Y i => by rw [m Y i, mul_assoc]
  refine ⟨I, D, fun Y i => ⟨fun t => by simpa [t] using half Y i, ?_, fun v => ?_⟩, by simpa [-measureReal_restrict_apply] using key 1 (by simp), fun j Z => ?_⟩
  · obtain ⟨u, rfl⟩ := mem Y i; exact ⟨realAddr ℓ u, by simp [s.real]⟩
  · rw [d Y i]; split; exacts [(r Y i _).imp_left (·.2), by simp]
  · grw [le_integral_excess b j Z]; exact key (fun Y => exc Z (j Y)) fun _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_le_one _)⟩

end Maass.Legs.Theta
