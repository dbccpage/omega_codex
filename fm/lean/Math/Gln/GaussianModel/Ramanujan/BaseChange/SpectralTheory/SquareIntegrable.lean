import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.CuspVolume
import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.UnitaryHecke

noncomputable section
namespace RamanujanBound.Change.Spectral
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Bounded Automorphic.Tate Filter Topology
open _root_.MeasureTheory.Measure (haar)
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction Pointwise
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {φ ψ : GA n E → ℂ} {g : GA n E}

def point (g : GA n E) : GA n E := global (existsUnique_region g).choose * g

theorem point_mem : point g ∈ region n E := (existsUnique_region g).choose_spec.1

theorem point_eq {γ} (m : global γ * g ∈ region n E) : point g = global γ * g := by rw [(existsUnique_region g).choose_spec.2 γ m]; rfl

@[simp] theorem point_global (γ) : point (global γ * g) = point g :=
  have e : point (global γ * g) = global (_ * γ) * g := by rw [map_mul, mul_assoc]; rfl
  e.trans (point_eq (e ▸ point_mem)).symm

theorem ae_point : ∀ᵐ g ∂vol n E, point g = g :=
  (ae_restrict_mem measurableSet_region).mono fun g m => by simpa using point_eq (γ := 1) (g := g) (by simpa)

theorem measurable_point : Measurable (point (n := n) (E := E)) := fun s m => by
  convert MeasurableSet.iUnion fun γ => measurable_const_mul (global γ) (m.inter measurableSet_region)
  exact Set.ext fun g => .trans ⟨fun h => ⟨_, h, point_mem⟩, fun ⟨γ, a, b⟩ => by rwa [Set.mem_preimage, point_eq b]⟩ Set.mem_iUnion.symm

theorem lintegral_point {f : GA n E → ℝ≥0∞} : ∫⁻ g, f (point g) ∂vol n E = ∫⁻ g, f g ∂vol n E :=
  lintegral_congr_ae (ae_point.mono fun _ e => congrArg f e)

theorem preserving_point (x : GA n E) : MeasurePreserving (fun g => point (g * x)) (vol n E) (vol n E) :=
  have m := measurable_point.fun_comp (measurable_mul_const x)
  ⟨m, Measure.ext_of_lintegral _ fun f p => by
    rw [lintegral_map p m, lintegral_vol_mul (f := fun g => f (point g)) (by simp), lintegral_point]⟩

theorem map_point_le {C : Set (GA n E)} (c : IsCompact C) : ∃ N : ℕ, (haar.restrict C).map point ≤ (N : ℝ≥0∞) • vol n E := by
  obtain ⟨N, l⟩ := exists_multiplicity c
  refine ⟨N, Measure.le_iff.2 fun s m => ?_⟩
  have p := (measurable_point m).inter c.measurableSet
  rw [Measure.map_apply measurable_point m, Measure.restrict_apply (measurable_point m), ← lintegral_indicator_one p,
    ← lintegral_unfold (measurable_one.indicator p), Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_const m]
  refine lintegral_mono_ae (ae_point.mono fun g e => ?_)
  classical
  by_cases h : g ∈ s
  · have := ENat.toENNReal_le.2 (l g)
    rw [← ENNReal.tsum_set_one, tsum_subtype _ fun _ => 1] at this
    simpa [Set.indicator_apply, e, h] using this
  · simp [e, h]

theorem quasi_point : Measure.QuasiMeasurePreserving point haar (vol n E) := by
  refine ⟨measurable_point, .mk fun s m z => ?_⟩
  rw [Measure.map_apply measurable_point m]
  exact measure_mono_null (t := ⋃ γ, (global γ * ·) ⁻¹' (s ∩ region n E)) (fun g h => Set.mem_iUnion.2 ⟨_, h, point_mem⟩)
    (measure_iUnion_null fun γ => by rwa [measure_preimage_mul, ← Measure.restrict_apply m])

variable (n E) in
def L2 : Type := Lp ℂ 2 (vol n E)
deriving NormedAddCommGroup, InnerProductSpace ℂ, CompleteSpace

def toLp : L2 n E ≃ₗᵢ[ℂ] Lp ℂ 2 (vol n E) := .refl ..

variable (n E) in
abbrev Op := L2 n E →L[ℂ] L2 n E

def fn (w : L2 n E) (g : GA n E) : ℂ := toLp w (point g)

def Rep (w : L2 n E) (φ : GA n E → ℂ) : Prop := fn w =ᵐ[haar] φ

variable {w y : L2 n E}

theorem rep (w : L2 n E) : Rep w (fn w) := EventuallyEq.rfl

theorem fn_global (γ g) : fn w (global γ * g) = fn w g := by simp [fn]

theorem measurable_fn : Measurable (fn w) := (Lp.stronglyMeasurable _).measurable.comp measurable_point

theorem rep_of_ae (e : toLp w =ᵐ[vol n E] φ) (left : ∀ γ g, φ (global γ * g) = φ g) : Rep w φ :=
  (quasi_point.ae e).mono fun _ e => e.trans (left ..)

theorem memLp_two_of_support_subset_slab {V : Type} [NormedAddCommGroup V] {f : GA n E → V} (m : AEStronglyMeasurable f (vol n E)) {C T} (b : ∀ g, ‖f g‖ ≤ C)
    (s : f.support ⊆ boundedDeterminantSet₂ n E T) : MemLp f 2 (vol n E) :=
  (memLp_top_of_bound m C (.of_forall b)).mono_exponent_of_measure_support_ne_top (Function.support_subset_iff'.1 s) (vol_slab_lt_top T).ne le_top

theorem exists_rep (m : MemLp φ 2 (vol n E)) (left : ∀ γ g, φ (global γ * g) = φ g) : ∃ w, Rep w φ :=
  ⟨toLp.symm m.toLp, rep_of_ae m.coeFn_toLp left⟩

namespace Rep
variable (r : Rep w φ)
include r

theorem ae : toLp w =ᵐ[vol n E] φ := by filter_upwards [ae_restrict_of_ae r, ae_point] with g a b using by rwa [fn, b] at a

theorem ext (s : Rep y φ) : w = y := Lp.ext (r.ae.trans s.ae.symm)

theorem unique (s : Rep w ψ) (c : Continuous φ) (d : Continuous ψ) : φ = ψ := (c.ae_eq_iff_eq haar d).1 (.trans (.symm r) s)

theorem congr (e : ∀ g, φ g = ψ g) : Rep w ψ := funext e ▸ r

theorem add (s : Rep y ψ) : Rep (w + y) fun g => φ g + ψ g := (quasi_point.ae_eq_comp (Lp.coeFn_add (toLp w) (toLp y))).trans (EventuallyEq.add r s)

theorem smul (c : ℂ) : Rep (c • w) fun g => c * φ g := (quasi_point.ae_eq_comp (Lp.coeFn_smul c (toLp w))).trans (EventuallyEq.const_smul r c)

theorem enorm : eLpNorm φ 2 (vol n E) = ‖w‖ₑ := (eLpNorm_congr_ae r.ae).symm.trans (Lp.enorm_def _).symm

theorem inner (s : Rep y ψ) : ⟪y, w⟫_ℂ = ∫ g, φ g * conj (ψ g) ∂vol n E :=
  integral_congr_ae (by filter_upwards [r.ae, s.ae] with g a b using congr($a * conj $b))

end Rep

theorem rep_zero : Rep (0 : L2 n E) 0 := by simpa using! (rep (0 : L2 n E)).smul 0

theorem rep_sum {ι : Type} (s : Finset ι) {w : ι → L2 n E} {φ : ι → GA n E → ℂ} (r : ∀ i, Rep (w i) (φ i)) :
    Rep (∑ i ∈ s, w i) fun g => ∑ i ∈ s, φ i g := by
  induction s using Finset.cons_induction with
  | empty => exact rep_zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (r i).add ih

theorem exists_local_bound {C : Set (GA n E)} (c : IsCompact C) : ∃ B : ℝ≥0, ∀ w, ∫⁻ g in C, ‖fn w g‖ₑ ∂haar ≤ B * ‖w‖ₑ := by
  obtain ⟨N, l⟩ := map_point_le c
  suffices ∃ B ≠ ⊤, ∀ w, ∫⁻ g in C, ‖fn w g‖ₑ ∂haar ≤ B * ‖w‖ₑ from ENNReal.exists_ne_top.1 this
  refine ⟨N ^ (1 / 2 : ℝ≥0∞).toReal * haar C ^ (1 / 2 : ℝ), by finiteness [c.measure_ne_top (μ := haar)], fun w => ?_⟩
  have := eLpNorm_le_of_measure_le_smul l (f := toLp w) (p := 2)
  rw [eLpNorm_map_measure (Lp.stronglyMeasurable _).aestronglyMeasurable measurable_point.aemeasurable, ← Lp.enorm_def] at this
  change eLpNorm (fn w) _ _ ≤ _ * ‖w‖ₑ at this
  grw [← eLpNorm_one_eq_lintegral_enorm measurable_fn.aestronglyMeasurable,
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two measurable_fn.aestronglyMeasurable, this, mul_right_comm]
  norm_num

theorem locallyIntegrable_fn (w : L2 n E) : LocallyIntegrable (fn w) haar := locallyIntegrable_iff.2 fun _ c =>
  (exists_local_bound c).elim fun _ b => ⟨measurable_fn.aestronglyMeasurable, (b w).trans_lt (by finiteness)⟩

variable (n E) in
theorem exists_right : ∃ R : GA n E →* Op n E, ∀ x w, ‖R x w‖ = ‖w‖ ∧ ∀ φ, Rep w φ → Rep (R x w) fun g => φ (g * x) := by
  have (x : GA n E) : ∃ R : Op n E, ∀ w, ‖R w‖ = ‖w‖ ∧ ∀ φ, Rep w φ → Rep (R w) fun g => φ (g * x) := by
    refine ⟨(Lp.compMeasurePreservingₗᵢ ℂ _ (preserving_point x)).toContinuousLinearMap, fun w => ⟨Lp.norm_compMeasurePreserving _ (preserving_point x), fun φ r => ?_⟩⟩
    refine EventuallyEq.trans (rep_of_ae (φ := fun g => fn w (g * x)) (Lp.coeFn_compMeasurePreserving _ (preserving_point x)) (by simp [mul_assoc, fn_global])) ?_
    exact (eventually_mul_right_iff (p := fun g => fn w g = φ g) haar x).2 r
  choose R a b using this
  exact ⟨⟨⟨R, ContinuousLinearMap.ext fun w => (b 1 w _ (rep w)).ext (by simpa using rep w)⟩, fun x y => ContinuousLinearMap.ext fun w =>
    (b _ w _ (rep w)).ext ((b x _ _ (b y w _ (rep w))).congr (by simp [mul_assoc]))⟩, fun x w => ⟨a x w, b x w⟩⟩

@[irreducible] def right : GA n E →* Op n E := (exists_right n E).choose

@[simp] theorem norm_right : ‖right g w‖ = ‖w‖ := by rw [right]; exact ((exists_right n E).choose_spec g w).1

protected theorem Rep.right (r : Rep w φ) (x) : Rep (right x w) fun g => φ (g * x) := by
  rw [right]; exact ((exists_right n E).choose_spec x w).2 φ r

theorem unitary_right : IsUnitary (right (n := n) (E := E)) := fun g => .symm <| (ContinuousLinearMap.eq_adjoint_iff ..).2 fun y w => by
  refine (LinearIsometry.inner_map_map ⟨(right g).1, fun _ => norm_right⟩ _ _).symm.trans ?_
  change ⟪(right g * right g⁻¹) y, _⟫_ℂ = _
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

theorem unitary_comp {G : Type} [Group G] (ι : G →* GA n E) : IsUnitary (right.comp ι) := fun g => by
  simp only [MonoidHom.comp_apply, unitary_right _, ι.map_inv]

variable (n E) in
theorem exists_weight (χ : ℝ →ᵇ ℝ) : ∃ A : Op n E, ∀ w φ, Rep w φ → Rep (A w) fun g => χ (detPos g) * φ g := by
  have m : MemLp (fun g => (χ (detPos g) : ℂ)) ∞ (vol n E) :=
    memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ‖χ‖ (.of_forall fun _ => by simpa using χ.norm_coe_le_norm _)
  refine ⟨(ContinuousLinearMap.mul ℂ ℂ).holderL (vol n E) ∞ 2 2 m.toLp, fun w φ r =>
    EventuallyEq.trans (rep_of_ae (φ := fun g => χ (detPos g) * fn w g) ?_ (by simp [fn_global])) (EventuallyEq.mul .rfl r)⟩
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) m.toLp (toLp w), m.coeFn_toLp, (rep w).ae] with g a b c using a.trans congr($b * $c)

def weight (χ : ℝ →ᵇ ℝ) : Op n E := (exists_weight n E χ).choose

variable {χ : ℝ →ᵇ ℝ}

protected theorem Rep.weight (r : Rep w φ) (χ) : Rep (weight χ w) fun g => χ (detPos g) * φ g := (exists_weight n E χ).choose_spec w φ r

theorem star_weight : star (weight χ : Op n E) = weight χ := .symm <| (ContinuousLinearMap.eq_adjoint_iff ..).2 fun y w => by
  rw [(rep w).inner ((rep y).weight χ), ((rep w).weight χ).inner (rep y)]
  simp [mul_assoc, mul_left_comm]

theorem commute_weight (z : detPos g = 0) : Commute (weight χ) (right g) := ContinuousLinearMap.ext fun w =>
  (((rep w).right g).weight χ).ext ((((rep w).weight χ).right g).congr (by simp [z]))

def tentFunction₈ (T : ℝ) : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun s => max (T - |s|) 0) (by fun_prop) |T| fun s => by simp only [Real.norm_eq_abs]; grind

theorem tent_ne_zero_iff {T s : ℝ} : tentFunction₈ T s ≠ 0 ↔ |s| < T := by simp [tentFunction₈]

end RamanujanBound.Change.Spectral
