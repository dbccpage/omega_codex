import Gln.GaussianModel.SteinbergForms.Definite.Traces.Coxeter
import Gln.GaussianModel.SteinbergForms.Definite.Traces.CompactTraceFormula
import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.Defs

noncomputable section
namespace SteinbergForms.Definite.Traces
open Unitary.Building (periods)
open MeasureTheory Filter Topology Function
open scoped MatrixGroups ENNReal NNReal
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

variable [Datum] {U : Wide} {e ψ χ : LeafGroup → ℝ}

variable (U) in
def spare : SL(n, ℚ_[U.p]) →* LeafGroup := Full.toGc.comp U.P.full.sl

variable (U) in
def word : Word U.p := (exists_coxeter U.p).choose

variable (U e) in
def power : ℕ → LeafGroup → ℝ
  | 0 => fun u => ∑ i, e ((spare U ((word U).g i))⁻¹ * u)
  | k + 1 => conv (power k) fun u => ∑ i, e ((spare U ((word U).g i))⁻¹ * u)

section
variable (t : IsTest U e)
include t

theorem tame : Tame e := by
  classical
  obtain ⟨b, i, le⟩ := t.le
  obtain ⟨c, m, q⟩ := i.comp_inv.1.enorm
  obtain ⟨s, sub, o, z⟩ := exists_measurable_superset_of_null q
  refine ⟨t.continuous, s.piecewise ⊤ c, .piecewise o measurable_const m,
    (lintegral_congr_ae ?_).trans_ne i.comp_inv.2.ne, ((continuous_inv.tendsto' 1 1 inv_one).eventually le).mono fun v le u => ?_⟩
  · filter_upwards [q, measure_eq_zero_iff_ae_notMem.1 z] with u a b using by simp [a, b]
  by_cases p : u * v ∈ s
  · simp [p]
  rw [s.piecewise_eq_of_notMem _ _ p, ← show ‖b (u * v)⁻¹‖ₑ = c _ from not_not.1 (mt (@sub _) p), enorm_le_iff_norm_le, mul_inv_rev, ← t.symm]
  exact (le _).trans (le_abs_self _)

theorem tame_power : ∀ k, Tame (power U e k)
  | 0 => (tame t).sum _
  | k + 1 => (tame_power k).conv ((tame t).sum _)

theorem level_left {k} (h : k ∈ chamber U.p) (u) : e ((spare U k)⁻¹ * u) = e u := by
  rw [← t.symm, mul_inv_rev, inv_inv]; exact (t.iwahori_level _ (mem_chamber_iff.1 h)).trans (t.symm u)

theorem stable_power (k) : Stable (power U e k) := fun c => by
  obtain ⟨h, p, q⟩ := U.onto c
  refine ⟨h, q, ?_⟩
  have first (u) : power U e 0 (LeafGroup.conj (Full.toAddr h) u) = power U e 0 u := by
    obtain ⟨⟨c, a⟩, d, b⟩ := And.intro (U.iwahori (inv_mem p)) (U.iwahori p)
    obtain ⟨α, neat, eq⟩ := exists_preservesCorners_toGL_eq_conj a (d := d) (by rwa [map_inv, inv_inv])
    have s (g) : LeafGroup.conj (Full.toAddr h) (spare U (α g)) = spare U g := by
      have : h * U.P.full.gl (α g).toGL * h⁻¹ = U.P.full.gl g.toGL := by rw [Split.conj_gl, eq, map_inv]; congr 1; group
      replace this := congrArg Full.toAddr this
      rw [map_mul, map_mul, map_inv] at this
      exact (LeafGroup.conj_toGc ..).trans (congrArg G.toGc (Subtype.ext this))
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) <| (word U).keeps (f := fun g => e ((spare U g)⁻¹ * u)) neat fun k z g => by
      simp only [map_mul, mul_inv_rev, mul_assoc, level_left t z]
    rw [← t.keeps (_ * u) p, map_mul, map_inv, s]
  induction k with
  | zero => exact first
  | succ k last =>
    intro u
    have := (tame_power t k).continuous; have := (tame_power t 0).continuous
    change ∫ w, _ * power U e 0 _ = ∫ w, _ * power U e 0 _
    conv_lhs => rw [← (LeafGroup.measurePreserving_conj (Full.toAddr h)).map_eq, integral_map (by fun_prop) (by fun_prop)]
    simp only [← map_inv, ← map_mul, first, last]

theorem regular_power (k) : Regular U.P (power U e k) := by
  suffices ∀ g, power U e k (Full.toGc g) ≠ 0 → Dominant (U.P.full.slAt g).1 from fun g z f _ => (this g z).regular f
  have mul {g h} (a : Dominant (U.P.full.slAt h).1) (b : Weak (U.P.full.slAt (h⁻¹ * g)).1) : Dominant (U.P.full.slAt g).1 := by
    rw [← mul_inv_cancel_left h g, map_mul]; exact a.mul b
  have first (g) (z : power U e 0 (Full.toGc g) ≠ 0) : Dominant (U.P.full.slAt g).1 := by
    obtain ⟨i, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    exact mul (h := U.P.full.sl ((word U).g i)) (by rw [Split.slAt_sl]; exact (exists_coxeter U.p).choose_spec i)
      (weak_of_iwahori (t.iwahori_support (by rwa [map_mul, map_inv])))
  induction k with
  | zero => exact first
  | succ k last =>
    intro g z
    obtain ⟨h, z⟩ := Full.isOpenQuotientMap_toGc.surjective.exists.1 (exists_ne_zero_of_integral_ne_zero z)
    exact mul (last h (left_ne_zero_of_mul z)) (first _ (by rw [map_mul, map_inv]; exact right_ne_zero_of_mul z)).weak

end

variable {Λ X : Type} [Group X] [TopologicalSpace X] [MeasureSpace X]

variable (U X) in
structure Frame where
  H : OpenSubgroup X
  π : X →* LeafGroup
  continuous : Continuous π
  c : ℝ≥0
  pos : c ≠ 0
  map : (volume.restrict H).map π = c • volume
  σ : SL(n, ℚ_[U.p]) →* X
  mem (g) : σ g ∈ H
  eq (g) : π (σ g) = spare U g
  conj (x) : ∃ h, Full.toGc h = π x ∧ ∀ g, x * σ g * x⁻¹ = σ (U.P.full.slAt h * g * (U.P.full.slAt h)⁻¹)

namespace Frame
variable [IsTopologicalGroup X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [(volume : Measure X).IsHaarMeasure] (𝓕 : Frame U X)

open Classical in
def lift (ψ : LeafGroup → ℝ) (x : X) : ℝ := if x ∈ 𝓕.H then (𝓕.c : ℝ)⁻¹ * ψ (𝓕.π x) else 0

theorem integral_lift (h : Continuous ψ) : ∫ x, 𝓕.lift ψ x = ∫ u, ψ u := by
  refine (integral_indicator (f := fun x => (𝓕.c : ℝ)⁻¹ * ψ (𝓕.π x)) 𝓕.H.isOpen.measurableSet).trans ?_
  rw [integral_const_mul, ← integral_map 𝓕.continuous.aemeasurable h.aestronglyMeasurable, 𝓕.map]
  simp [NNReal.smul_def, 𝓕.pos]

theorem tame (h : Tame ψ) : Tame (𝓕.lift ψ) := by
  classical
  obtain ⟨c, b, m, i, le⟩ := h
  have o := 𝓕.H.isOpen.measurableSet
  refine ⟨.if (fun x p => (𝓕.H.isClopen.frontier_eq.le p).elim) ((c.comp 𝓕.continuous).const_mul _) continuous_const,
    Set.indicator 𝓕.H fun x => ‖(𝓕.c : ℝ)⁻¹‖ₑ * b (𝓕.π x), ((m.comp 𝓕.continuous.measurable).const_mul _).indicator o, ?_,
    ((𝓕.continuous.tendsto' 1 1 (map_one _)).eventually le).mp (eventually_of_mem 𝓕.H.mem_nhds_one fun v p le u => ?_)⟩
  · rw [lintegral_indicator o, lintegral_const_mul' _ _ enorm_ne_top, ← lintegral_map m 𝓕.continuous.measurable, 𝓕.map, lintegral_smul_measure]
    exact ENNReal.mul_ne_top enorm_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top i)
  rw [lift]; split
  · grw [Set.indicator_of_mem (mul_mem ‹u ∈ 𝓕.H› p), map_mul, enorm_mul, le]
  · simp

theorem lift_inv (h : ∀ u, ψ u⁻¹ = ψ u) (x) : 𝓕.lift ψ x⁻¹ = 𝓕.lift ψ x := by by_cases p : x ∈ 𝓕.H <;> simp [lift, h, p, show x⁻¹ ∈ 𝓕.H ↔ x ∈ 𝓕.H from 𝓕.H.1.inv_mem_iff]

theorem lift_mul {y} (h : y ∈ 𝓕.H) (x) : 𝓕.lift ψ (y⁻¹ * x) = 𝓕.lift (fun u => ψ ((𝓕.π y)⁻¹ * u)) x := by
  classical exact if_congr (𝓕.H.1.mul_mem_cancel_left (𝓕.H.1.inv_mem h)) (by simp) rfl

variable [Group Λ] [Countable Λ] (d : Λ →* X) [IsLattice d]

def op (h : Tame ψ) : Module.End ℝ (forms d) := (𝓕.tame h).op d

theorem op_apply (h : Tame ψ) (φ x) : (𝓕.op d h φ).1 x = ∫ g, 𝓕.lift ψ g * φ.1 (x * g) := rfl

theorem op_conv (h : Tame ψ) (k : Tame χ) (φ) : 𝓕.op d (h.conv k) φ = 𝓕.op d h (𝓕.op d k φ) := by
  refine .trans ?_ ((𝓕.tame h).op_conv d (𝓕.tame k) φ)
  suffices e : ∀ g, 𝓕.lift (conv ψ χ) g = conv (𝓕.lift ψ) (𝓕.lift χ) g by ext x; simp only [op_apply, Tame.op_apply, e]
  intro g
  have := h.continuous; have := k.continuous
  refine .trans (b := 𝓕.lift 1 g * conv ψ χ (𝓕.π g)) (by simp [lift]) ?_
  rw [conv, ← 𝓕.integral_lift (by fun_prop), ← integral_const_mul]
  refine congrArg _ (funext fun w => ?_)
  by_cases p : w ∈ 𝓕.H
  · rw [𝓕.lift_mul p]; by_cases q : g ∈ 𝓕.H <;> simp [lift, p, q]; ring
  · simp [lift, p]

theorem op_mul (h : Tame ψ) {y} (p : y ∈ 𝓕.H) (φ x) : (𝓕.op d h φ).1 (x * y) = ∫ g, 𝓕.lift (fun u => ψ ((𝓕.π y)⁻¹ * u)) g * φ.1 (x * g) := by
  rw [op_apply, ← integral_mul_left_eq_self _ y⁻¹]; simp only [𝓕.lift_mul p, mul_assoc, mul_inv_cancel_left]

variable (t : IsTest U e)

theorem op_level {φ} (p : φ ∈ (𝓕.op d (Traces.tame t)).range) (x) : chamber U.p ≤ periods fun g => φ.1 (x * 𝓕.σ g) := fun k z g => by
  obtain ⟨φ, rfl⟩ := p
  dsimp only
  rw [map_mul, ← mul_assoc, 𝓕.op_mul d _ (𝓕.mem k), op_apply]; simp only [𝓕.eq, level_left t z]

theorem op_first (φ x) : (𝓕.op d (tame_power t 0) φ).1 x = ∑ i, (𝓕.op d (Traces.tame t) φ).1 (x * 𝓕.σ ((word U).g i)) := by
  simp only [𝓕.op_mul d _ (𝓕.mem _)]
  rw [← integral_finsetSum, op_apply]
  · exact congrArg _ (funext fun g => by by_cases p : g ∈ 𝓕.H <;> simp [lift, p, power, 𝓕.eq, Finset.mul_sum, Finset.sum_mul])
  · simp only [← 𝓕.lift_mul (𝓕.mem _)]; exact fun _ _ => integrable_mul ((𝓕.tame (Traces.tame t)).integrable.comp_mul_left _) ..

theorem op_first_mem {φ} (p : φ ∈ (𝓕.op d (Traces.tame t)).range) : 𝓕.op d (tame_power t 0) φ ∈ (𝓕.op d (Traces.tame t)).range := by
  refine ⟨∑ i, move (𝓕.σ ((word U).g i)) φ, ?_⟩
  ext x
  rw [𝓕.op_first d t]; simp only [op_apply]
  rw [← integral_finsetSum _ fun _ _ => integrable_mul (𝓕.tame (Traces.tame t)).integrable ..]
  refine congrArg _ (funext fun g => ?_)
  rw [← Finset.mul_sum, mul_eq_mul_left_iff, or_iff_not_imp_right]
  intro z
  obtain ⟨h, a, b⟩ := 𝓕.conj g
  have k := (word U).keeps (preservesCorners_conj (g := U.P.full.slAt h) (mem_chamber_iff.2 (t.iwahori_support fun e => z (by simp [lift, ← a, e]))))
    (f := fun y => φ.1 (x * 𝓕.σ y * g)) ?_
  · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← b] at k
    simpa [mul_assoc] using k
  have c := mem_chamber_iff (g := U.P.full.slAt h) |>.2 (t.iwahori_support fun e => z (by simp [lift, ← a, e]))
  generalize U.P.full.slAt h = h at b c
  intro k q y
  have s := 𝓕.op_level d t p (x * 𝓕.σ y * g) (mul_mem (mul_mem (inv_mem c) q) c) 1
  replace b := mul_inv_eq_iff_eq_mul.1 (b (h⁻¹ * k * h))
  simp only [one_mul, mul_assoc _ g, b] at s
  simpa [mul_assoc] using s

variable [(volume : Measure X).IsMulRightInvariant]

theorem eq_zero {φ} : φ ∈ (𝓕.op d (Traces.tame t)).range → 𝓕.op d (Traces.tame t) φ = 0 → φ = 0 := (𝓕.tame (Traces.tame t)).eq_zero d (𝓕.lift_inv t.symm)

theorem exists_traces [FiniteDimensional ℝ (𝓕.op d (Traces.tame t)).range] :
    ∃ s ∈ recurrent, s 0 = Module.finrank ℝ (𝓕.op d (Traces.tame t)).range ∧ ∀ k, s (k + 1) = diagonal d (𝓕.lift (power U e k)) := by
  let E := 𝓕.op d (Traces.tame t)
  let A : Module.End ℝ E.range := (𝓕.op d (tame_power t 0)).restrict fun _ => 𝓕.op_first_mem d t
  have onto : Surjective (E.rangeRestrict.domRestrict E.range) := LinearMap.injective_iff_surjective.1 <| (injective_iff_map_eq_zero _).2 fun φ z =>
    Subtype.ext (𝓕.eq_zero d t φ.2 (congrArg Subtype.val z))
  have first (φ) : 𝓕.op d (tame_power t 0) φ ∈ E.range := by
    obtain ⟨ψ, q⟩ := onto ⟨_, φ, rfl⟩
    convert 𝓕.op_first_mem d t ψ.2 using 1
    ext x; rw [𝓕.op_first d t, 𝓕.op_first d t, show 𝓕.op d _ ψ = E φ from congrArg Subtype.val q]
  have next (k φ) : 𝓕.op d (tame_power t (k + 1)) φ = _ := 𝓕.op_conv d (tame_power t k) (tame_power t 0) φ
  have pow (k φ) : ((A ^ (k + 1)) φ).1 = 𝓕.op d (tame_power t k) φ := by
    induction k generalizing φ with
    | zero => rfl
    | succ k h => rw [next, pow_succ]; exact h (A φ)
  refine ⟨_, trace_mem_recurrent (A := A) <| (injective_iff_map_eq_zero _).2 fun φ z => Subtype.ext (𝓕.eq_zero d t φ.2 ?_), by simp [E], fun k =>
    (𝓕.tame (tame_power t k)).trace_eq d (fun φ => ?_) (pow k)⟩
  · ext x
    simpa using (word U).inj (𝓕.op_level d t ⟨φ, rfl⟩ x) (fun g => by simp only [map_mul, ← mul_assoc, ← 𝓕.op_first d t]; exact congr($(z).1.1 (x * 𝓕.σ g))) 1
  · cases k with
    | zero => exact first φ
    | succ k => exact Set.mem_of_eq_of_mem ((next k φ).trans (pow k ⟨_, first φ⟩).symm) (Submodule.coe_mem _)

end Frame
end SteinbergForms.Definite.Traces
