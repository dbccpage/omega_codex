import Gln.GaussianModel.QuaternionForms.Disc.Potential.RieszMeasure

set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {K : Set (Pt B)}
  {s m n : ℝ} {u w : Pt R → ℝ≥0∞}

variable {V : Vars c d Unit} {ψ χ : Pt R → ℝ≥0∞} {N ε : ℝ≥0}
open DiscPotential

section
variable [y.IsAnchored]

namespace DiscPotential

variable {T : SeriesSpace F}

theorem integrable_add (h : T.Integrable V y u) (k : T.Integrable V y w) : T.Integrable V y fun p => u p + w p :=
  ⟨h.1.add k.1, by rw [lintegral_add_left' (h.1.aemeasurable ae_gauss)]; exact ENNReal.add_lt_top.2 ⟨h.2, k.2⟩⟩

theorem integrable_smul (h : T.Integrable V y u) (a : ℝ≥0) : T.Integrable V y fun p => a * u p :=
  ⟨h.1.const_mul (by simp), by rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_lt_top (by simp) h.2⟩

theorem integrable_const (a : ℝ≥0) : T.Integrable V y fun _ => a := ⟨.const _, lintegral_const_lt_top (by simp)⟩

theorem integrable_of_le (h : T.Integrable V y u) (k : IsPot (V.space y) w) (l : ∀ p ∈ V.space y, w p ≤ u p) : T.Integrable V y w :=
  ⟨k, (lintegral_mono_ae (ae_gauss.mono l)).trans_lt h.2⟩

variable (T) in
theorem tendsto_gauss (h : V.HasMass {y} w n) :
    Tendsto (fun k : ℕ => (k + 1) * ∫⁻ p, w p ∂T.gauss V y (k + 1)⁻¹) atTop (𝓝 (.ofReal n)) := by
  refine (ENNReal.tendsto_nhds (by simp)).2 fun ε e => ?_
  obtain ⟨δ, p, l⟩ := eventually_edge.1 ((ENNReal.tendsto_nhds (by simp)).1 (ratio h) ε e)
  filter_upwards [(ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).eventually_le_const (u := δ) (by simpa using p)] with k m
  have o : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
  have := T.isProbabilityMeasure_gauss V (y := y) o
  have a : ∀ᵐ x ∂T.gauss V y (k + 1)⁻¹, (k + 1) * w x ∈ Icc (.ofReal n - ε) (.ofReal n + ε) := by
    filter_upwards [ae_gauss, T.ae_gauss V o] with x a b
    have := l x a (by simpa [b.2] using m)
    rwa [b.2, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.div_eq_inv_mul, inv_inv, ← Nat.cast_succ, ENNReal.ofReal_natCast, Nat.cast_succ] at this
  rw [← lintegral_const_mul' _ _ (by simp)]
  exact ⟨le_trans (by simp) (lintegral_mono_ae (a.mono fun _ => And.left)), (lintegral_mono_ae (a.mono fun _ => And.right)).trans (by simp)⟩

theorem formula (h : T.Integrable V y u) (k : IsProper (V.space y) V.t N ψ) :
    ∫⁻ p, u p ∂pz T V y ψ = T.boundary V y u * N + ∫⁻ p, ψ p ∂T.zeros V y u :=
  formula_of_smooth h.1 T.ae_zeros (fun _ _ _ p q _ c => (T.isRiesz h).lintegral (test_smooth p q c).1 (test_smooth p q c).2) k

theorem lintegral_gauss (h : T.Integrable V y u) (p : 0 < s) :
    ∫⁻ p, u p ∂T.gauss V y s = T.boundary V y u + ∫⁻ p, min (V.t p) (.ofReal s) ∂T.zeros V y u := by
  simp [gauss_eq, formula h (test_real p).1]

theorem le_of_small {a b A : ℝ≥0∞} (f : A ≠ ∞) (h : ∀ ε > (0 : ℝ≥0), a ≤ ε * A + b) : a ≤ b :=
  ENNReal.le_of_forall_pos_le_add fun δ p _ =>
    let ⟨ε, e, l⟩ := ENNReal.exists_nnreal_pos_mul_lt f (b := δ) (by simp [p.ne']); (h ε e).trans (by grw [l, add_comm])

end DiscPotential

namespace SeriesSpace

variable (T : SeriesSpace F)

theorem riesz_add (h : T.Integrable V y u) (k : T.Integrable V y w) :
    T.boundary V y (fun p => u p + w p) = T.boundary V y u + T.boundary V y w ∧ T.zeros V y (fun p => u p + w p) = T.zeros V y u + T.zeros V y w := by
  have := (T.isRiesz h).regular; have := (T.isRiesz k).regular
  refine T.riesz_eq (integrable_add h k) ⟨ae_add_measure_iff.2 ⟨T.ae_zeros, T.ae_zeros⟩, by rw [withDensity_add_measure]; exact regular_add, fun p _ => ?_⟩
  rw [lintegral_add_left' (h.1.aemeasurable ae_rieszMeasure_mem_space), formula h p, formula k p, lintegral_add_measure]
  push_cast; ring

theorem riesz_const_mul (h : T.Integrable V y u) (a : ℝ≥0) :
    T.boundary V y (fun p => a * u p) = a * T.boundary V y u ∧ T.zeros V y (fun p => a * u p) = a • T.zeros V y u := by
  refine T.riesz_eq (integrable_smul h a) ⟨Measure.ae_smul_measure T.ae_zeros _, ?_, fun p _ => ?_⟩
  · rw [ENNReal.smul_def, withDensity_smul_measure]; exact (T.isRiesz h).regular.smul (by simp)
  · simp [lintegral_const_mul', formula h p, mul_add, mul_assoc]; rfl

theorem riesz_const (a : ℝ≥0) : T.boundary V y (fun _ => a) = a ∧ T.zeros V y (fun _ => a) = 0 :=
  T.riesz_eq (DiscPotential.integrable_const a) ⟨by simp, by rw [withDensity_zero_left]; infer_instance, fun p _ => by simp [pz_univ_of_isProper p]⟩

theorem integrable_of_hasMass (h : V.HasMass {y} w n) : T.Integrable V y w := by
  obtain ⟨k, l⟩ := ((tendsto_gauss T h).eventually_lt_const ENNReal.ofReal_lt_top).exists
  exact ⟨h.2, (T.lintegral_gauss_le V (s' := (k + 1)⁻¹) one_pos (by positivity) h.2).trans_lt
    (ENNReal.mul_lt_top (by simp) (ENNReal.lt_top_of_mul_ne_top_right l.ne (by simp)))⟩

private theorem mass_eq (h : V.HasMass {y} w n) : ∞ * T.boundary V y w + T.zeros V y w univ = .ofReal n := by
  have r := rises_cut V (K := {y}) one_pos (.const 0)
  have a : Tendsto (fun k : ℕ => (k + 1 : ℝ≥0∞)) atTop (𝓝 ∞) := ENNReal.tendsto_nat_nhds_top.add_const 1
  have b := tendsto_atTop_iSup (f := fun k => ∫⁻ p, cut V 1 (fun _ => 0) k p ∂T.zeros V y w)
    fun _ _ l => lintegral_mono_ae (T.ae_zeros.mono fun p m => r.mono p m l)
  rw [← r.lintegral T.ae_zeros] at b
  refine tendsto_nhds_unique (((ENNReal.Tendsto.mul_const a (by simp)).add (by simpa using b)).congr fun k => ?_) (tendsto_gauss T h)
  rw [lintegral_gauss (T.integrable_of_hasMass h) (by positivity), mul_add, ← lintegral_const_mul' _ _ (by simp),
    ENNReal.ofReal_inv_of_pos (by positivity)]
  simp [cut, mul_min, ENNReal.ofReal_add, ENNReal.mul_inv_cancel]

theorem boundary_of_hasMass (h : V.HasMass {y} w n) : T.boundary V y w = 0 := by
  by_contra k
  simpa [ENNReal.top_mul, k] using T.mass_eq h

theorem zeros_univ (h : V.HasMass {y} w n) : T.zeros V y w univ = .ofReal n := by simpa [T.boundary_of_hasMass h] using T.mass_eq h

theorem zeros_of_proper {n : ℝ≥0} (h : IsProper (V.space y) V.t n w) : T.zeros V y w = (T.variety V).zeros y fun _ => w :=
  (T.riesz_eq (T.integrable_of_hasMass (Vars.hasMass_of_proper h)) (isRiesz_rieszMeasure h)).2

theorem zeros_min_t (h : 0 < s) : T.zeros V y (fun p => min (V.t p) (.ofReal s)) = T.gauss V y s :=
  (T.zeros_of_proper (test_real h).1).trans gauss_eq.symm

end SeriesSpace

namespace DiscPotential

variable (T : SeriesSpace F)

theorem finite_zeros (h : V.HasMass {y} w n) : IsFiniteMeasure (T.zeros V y w) := ⟨by simp [T.zeros_univ h]⟩

theorem lintegral_eq_iSup (h : V.HasMass {y} w n) (k : IsPot (V.space y) u) (p : 0 < ε) :
    ε * .ofReal n + ∫⁻ p, u p ∂T.zeros V y w = ⨆ j, ∫⁻ p, w p ∂pz T V y (cut V ε u j) := by
  simpa [lintegral_const_add, T.zeros_univ h, formula (T.integrable_of_hasMass h) (proper_cut p k _), T.boundary_of_hasMass h] using
    (rises_cut V p k).lintegral (T.ae_zeros (u := w))

theorem _root_.QuaternionForms.SeriesSpace.lintegral_zeros_mono {w'} (h : V.HasMass {y} w m) (k : V.HasMass {y} w' n) (l : ∀ p ∈ V.space y, w p ≤ w' p)
    (p : IsPot (V.space y) u) : ∫⁻ p, u p ∂T.zeros V y w ≤ ∫⁻ p, u p ∂T.zeros V y w' := by
  refine le_of_small (ENNReal.ofReal_ne_top (r := n)) fun ε e => le_add_self.trans ((lintegral_eq_iSup T h p e).trans_le ?_)
  rw [lintegral_eq_iSup T k p e]
  exact iSup_mono fun _ => lintegral_mono_ae (ae_rieszMeasure_mem_space.mono l)

theorem functional_zeros (p : IsPot (V.space y) u) : Functional y V fun w => ∫⁻ p, u p ∂T.zeros V y w where
  add h k := by simp [(T.riesz_add (T.integrable_of_hasMass h) (T.integrable_of_hasMass k)).2]
  smul h a := by simp [(T.riesz_const_mul (T.integrable_of_hasMass h) a).2]; rfl
  mono h k l := T.lintegral_zeros_mono h k l p
  sup {w n} h := by
    rw [← ENNReal.add_right_inj (a := (1 : ℝ≥0) * .ofReal n) (by simp), ENNReal.add_iSup]
    simp only [lintegral_eq_iSup T h p one_pos, lintegral_eq_iSup T (mass_min_nat h _) p one_pos, (rises_min h.2).lintegral ae_rieszMeasure_mem_space]
    exact iSup_comm

end DiscPotential

theorem SeriesSpace.reciprocity (T : SeriesSpace F) (h : T.Integrable V y u) (k : V.HasMass {y} w n) :
    ∫⁻ p, u p ∂T.zeros V y w = T.boundary V y u * .ofReal n + ∫⁻ p, w p ∂T.zeros V y u := by
  rw [← T.zeros_univ k]
  refine (functional_zeros T h.1).ext (L' := fun w => T.boundary V y u * T.zeros V y w univ + ∫⁻ p, w p ∂T.zeros V y u)
    ⟨fun h k => ?_, fun h a => ?_, fun h k l => ?_, fun h => ?_⟩ (fun N ψ t => ?_) k
  · rw [(T.riesz_add (T.integrable_of_hasMass h) (T.integrable_of_hasMass k)).2, lintegral_add_left' (h.2.aemeasurable T.ae_zeros), Measure.add_apply]
    ring
  · simp [(T.riesz_const_mul (T.integrable_of_hasMass h) a).2, lintegral_const_mul']; ring
  · exact add_le_add (by simpa using T.lintegral_zeros_mono h k l (.const (T.boundary V y u))) (lintegral_mono_ae (T.ae_zeros.mono l))
  · simp only [T.zeros_univ h, T.zeros_univ (mass_min_nat h _), (rises_min h.2).lintegral T.ae_zeros, ENNReal.add_iSup]
  · rw [T.zeros_of_proper t.1, pz_univ_of_isProper t.1]
    exact ⟨formula h t.1, (t.lt_top h).ne⟩

end

theorem SeriesSpace.isPot_zeros (T : SeriesSpace F) (a : Pt.Anchored K) (l : IsClosed K) (h : V.HasMass K w n) (k : IsPot (V.spaces K) u) :
    IsPot K fun y => ∫⁻ p, u p ∂T.zeros V y w := by
  refine .of_approx l fun δ d => ?_
  obtain ⟨ε, e, s⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.ofReal_ne_top (r := n)) (b := .ofReal δ) (by simpa)
  have p {y} (m : y ∈ K) : IsPot (V.space y) u := k.mono fun _ i => ⟨i.1.out ▸ m, i.2⟩
  refine ⟨fun y => ⨆ j, ∫⁻ p, w p ∂pz T V y (cut V ε u j), .iSup l (fun j => ?_) fun y m i j o => ?_, fun y m => ?_⟩
  · exact Variety.isPot_zeros (n := fun _ => j + 1) a l (fun _ => by simpa using proper_cut e k j) (by simpa using h.2)
  · have := a.isAnchored m
    exact Variety.lintegral_zeros_mono (n := fun _ => _) (n' := fun _ => _) (onVariety T (proper_cut e (p m) i)) (onVariety T (proper_cut e (p m) j))
      (fun _ _ _ => by unfold cut; gcongr) (by simpa using! (h.mono (singleton_subset_iff.2 m)).2)
  · have := a.isAnchored m
    simp only [← lintegral_eq_iSup T (h.mono (singleton_subset_iff.2 m)) (p m) e]
    exact ⟨le_add_right le_add_self, by grw [s, add_comm]⟩

end QuaternionForms
