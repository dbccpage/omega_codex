import Gln.GaussianModel.QuaternionForms.Cone.Theorems
import Gln.GaussianModel.Foundations.Motives.Conductors.CrossingMeasures

noncomputable section
namespace QuaternionForms.Cone
open GaussianFoundations Zeros Zeta LFun Motives.Conductors MeasureTheory Set Filter
variable {Z : Flow} {κ : Measure Z} {S : Spectrum Z} {D : Spot → Subgroup Z} {μ : Spot → Measure Z} {σ : URep Z} {a : ℝ → ℂ} {s K : Set ℝ} {θ : ℕ → Z}

structure IsTerms (κ : Measure Z) (σ : URep Z) (a : ℝ → ℂ) : Prop where
  measurable : Measurable a
  bound (ξ) : ‖a ξ‖ ≤ σ.dim
  mean : ∀ {s}, MeasurableSet s → s ⊆ Ioi 0 → primeMeasure s ≠ ⊤ → ∫ z in Z.pos ⁻¹' s, (σ.char z - a (Z.pos z)) ∂κ = 0
  formula : ∃ (r : ℕ) (n : ℝ → ℕ), ∫ g, σ.char g ∂Zeros.haar Z = r ∧ LFun.Formula a σ.dim r (n ·)

theorem map_restrict (h : Full κ) (m : MeasurableSet s) (p : s ⊆ Ioi 0) : (κ.restrict (Z.pos ⁻¹' s)).map Z.pos = primeMeasure.restrict s := by
  rw [← h, Measure.restrict_restrict_of_subset p, Measure.restrict_map Z.measurable_pos m]

theorem IsCrossing.exists_terms (h : IsCrossing κ S) (σ : URep Z) : ∃ a, IsTerms κ σ a := by
  classical
  obtain ⟨a, ma, le, e⟩ := h.full.exists_local σ.continuous_char.measurable σ.norm_char_le
  obtain ⟨ι, _, ρ, irr, sum⟩ := σ.char_eq_sum
  replace irr (i) : (ρ i).char ∈ Irr Z := ⟨_, irr i, rfl⟩
  obtain ⟨⟨𝓔, cr, G⟩, int⟩ := id h
  choose n hn using int
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∫ g, σ.char g ∂Zeros.haar Z = r := ⟨∑ i, if (ρ i).char = 1 then 1 else 0, by
    simp only [sum, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop), Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by simpa using Irr.orthonormal (irr i) one_mem_irr⟩
  refine ⟨a, ma, le, fun {s} m p fin => ?_, r, fun t => ∑ i, n (ρ i).char (-t), hr, Obeys.formula ⟨ma, le, ?_, fun {φ} d c p => ?_⟩⟩
  · have P : MeasurePreserving Z.pos _ _ := ⟨Z.measurable_pos, map_restrict h.full m p⟩
    have := isFiniteMeasure_restrict.2 fin
    have : IsFiniteMeasure (κ.restrict (Z.pos ⁻¹' s)) := ⟨(P.measure_preimage nullMeasurableSet_univ).trans_lt (measure_lt_top ..)⟩
    rw [integral_sub (.of_bound (by fun_prop) _ (.of_forall σ.norm_char_le)) 
      (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) _ (.of_forall fun _ => le _)), sub_eq_zero,
      ← integral_map (by fun_prop) ma.aestronglyMeasurable, P.map_eq, ← integral_indicator m, ← integral_indicator (Z.measurable_pos m)]
    simpa [indicator_apply, apply_ite] using e (s.indicator fun _ => 1) (measurable_const.indicator m) ((integrableOn_const fin).integrable_indicator m)
      (support_indicator_subset.trans p)
  · simpa [← hn, Finset.sum_div] using summable_sum (s := .univ) fun i _ => (S.summable (ρ i).char).comp_injective neg_injective
  rw [← e φ d.continuous.measurable (integrable_right primeMeasure_lt_top d.continuous c p) ((subset_tsupport _).trans p), ← hr]
  convert hasSum_sum (s := .univ) fun i _ => explicit_irr cr G (irr i) d c p using 1
  · simp [hn, Finset.sum_mul]
  simp only [sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop), Finset.sum_mul, integral_finsetSum _ fun i _ => ?_]
  exact integrable_crosses cr (by have := d.continuous; fun_prop) ((hasCompactSupport_comp_pos c).comp_left Complex.ofReal_zero).mul_right
    fun z m => p (tsupport_pos φ (tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_left m)))

def CrossesAt (κ : Measure Z) (σ : URep Z) (θ : ℕ → Z) : Prop := ∀ᶠ p in atTop, p.Prime → ∀ j > 0, ∀ᵐ z ∂slice κ p j, σ.char z = σ.char (θ p ^ j)

theorem IsTerms.large (h : IsTerms κ σ a) (full : Full κ) (f : CrossesAt κ σ θ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → a (j * Real.log p) = σ.char (θ p ^ j) := f.mono fun p f hp j l => by
  have := h.mean (.singleton (j * Real.log p)) (by simpa [hp.log_pos]) (by simp [atom_eq hp l])
  rw [integral_congr_ae (g := fun _ => σ.char (θ p ^ j) - a (j * Real.log p)), integral_const, Measure.real, ← slice, slice_univ full hp l] at this
  · exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (by simpa [hp.log_pos.le, -Real.log_eq_zero] using hp.log_pos.ne'))).symm
  filter_upwards [f hp j l, ae_restrict_mem (Z.measurable_pos (.singleton _))] with z c e
  rw [show Z.pos _ = _ from e, c]

def Spot.own (v : Spot) : Set ℝ := (Ioi 0 ∩ v.periods) \ ⋃ (p : Nat.Primes) (_ : v ≠ p), Spot.periods p

theorem Spot.countable (p : Nat.Primes) : (Spot.periods p : Set ℝ).Countable := countable_range _

theorem Spot.measurableSet (v : Spot) : MeasurableSet v.own :=
  (measurableSet_Ioi.inter (by cases v; exacts [.univ, (countable _).measurableSet])).diff (.iUnion fun p => .iUnion fun _ => (countable p).measurableSet)

theorem Spot.own_prime_eq_Ioi_inter_periods (p : Nat.Primes) : Spot.own p = Ioi 0 ∩ Spot.periods p := by
  refine sdiff_eq_left.2 (disjoint_iUnion₂_right.2 fun q n => disjoint_left.2 fun ξ ⟨l, i, e⟩ ⟨j, f⟩ => n ?_)
  rw [eq_of_mul_log (p := p) (q := q) (m := j) (n := i) (by rintro rfl; simp [← e] at l) (by simpa using f.trans e.symm)]

theorem Spot.ae_mem_own_none_of_noAtoms {ν : Measure ℝ} (h : ∀ t, ν {t} = 0) : ∀ᵐ ξ ∂ν, 0 < ξ → ξ ∈ Spot.own none :=
  have : NullSingletonClass ν := ⟨h⟩
  ((countable_iUnion fun p => countable_iUnion fun _ => countable p).ae_notMem ν).mono fun _ n l => ⟨⟨l, trivial⟩, n⟩

namespace Splits
variable (h : Splits κ D μ) (v : Spot)
include h

theorem ae_pos_mem_own : ∀ᵐ z ∂μ v, 0 < Z.pos z → Z.pos z ∈ v.own := by
  obtain _ | p := v
  · exact ae_of_ae_map (f := Z.pos) (by fun_prop) (Spot.ae_mem_own_none_of_noAtoms fun t => (Measure.map_apply Z.measurable_pos (.singleton t)).trans (h.null t))
  · exact (h.ae_pos p).mono fun z m l => (Spot.own_prime_eq_Ioi_inter_periods p).ge ⟨l, m⟩

theorem restrict_own_eq_conjMean (m : MeasurableSet s) (p : s ⊆ Ioi 0) : κ.restrict (Z.pos ⁻¹' (s ∩ v.own)) = conjMean ((μ v).restrict (Z.pos ⁻¹' s)) := by
  rw [h.restrict_eq (v := v) (m.inter v.measurableSet)]
  · exact congrArg _ (Measure.restrict_congr_set ((h.ae_pos_mem_own v).mono fun z k => propext (and_iff_left_of_imp fun m => k (p m))))
  rintro (_ | q) n
  · obtain _ | q := v; · cases n rfl
    exact h.null_countable ((Spot.countable q).mono fun _ m => m.2.1.2)
  · exact measure_eq_zero_iff_ae_notMem.2 ((h.ae_pos q).mono fun z m k => k.2.2 (mem_iUnion₂.2 ⟨q, n.symm, m⟩))

theorem map_pos : ((μ v).map Z.pos).restrict (Ioi 0) = (κ.map Z.pos).restrict v.own := by
  have := h.sigmaFinite v
  rw [Measure.restrict_map Z.measurable_pos v.measurableSet, ← (inter_eq_right (s := Ioi 0) (t := v.own)).2 fun _ m => m.1.1,
    h.restrict_own_eq_conjMean v measurableSet_Ioi le_rfl, Measure.restrict_map Z.measurable_pos measurableSet_Ioi]
  refine Measure.ext_of_lintegral _ fun f m => ?_
  rw [lintegral_map m Z.measurable_pos, lintegral_map m Z.measurable_pos, lintegral_conjMean (by fun_prop) (by simp [Z.pos_mul, add_comm])]

theorem mean (t : IsTerms κ σ a) (m : MeasurableSet s) (p : s ⊆ Ioi 0) (fin : primeMeasure s ≠ ⊤) :
    ∫ z in Z.pos ⁻¹' s, (σ.char z - a (Z.pos z)) ∂μ v = 0 := by
  have := h.sigmaFinite v
  have := t.measurable
  rw [← t.mean (m.inter v.measurableSet) (fun _ m => p m.1) (measure_ne_top_of_subset inter_subset_left fin), h.restrict_own_eq_conjMean v m p, conjMean,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  simpa [σ.char_comm _ _⁻¹, Z.pos_mul] using (integral_fun_snd (μ := Zeros.haar Z) (ν := (μ v).restrict (Z.pos ⁻¹' s)) fun z => σ.char z - a (Z.pos z)).symm

end Splits
end QuaternionForms.Cone
