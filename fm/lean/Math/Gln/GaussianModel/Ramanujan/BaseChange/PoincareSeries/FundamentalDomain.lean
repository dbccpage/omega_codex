import Gln.GaussianModel.Ramanujan.BaseChange.Defs
import Gln.GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise
variable {n : ℕ} {E V : Type} [Field E] [NumberField E] [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set (GA n E)} {T : ℝ}

theorem global_injective : Function.Injective (global (n := n) (E := E)) := fun _ _ e =>
  GeneralLinearGroup.ext fun i j => AdeleRing.algebraMap_injective (𝓞 E) E congr($e i j)

theorem finite_global (c : IsCompact C) : (global ⁻¹' C).Finite :=
  ((Set.Finite.pi' fun i => Set.Finite.pi' fun j => finite_of_isCompact (c.image (Units.continuous_val.matrix_elem i j))).preimage
    (f := fun γ : GL (Fin n) E => γ.1) Units.val_injective.injOn).subset fun _ m _ _ => ⟨_, m, rfl⟩

theorem finite_moves {K : Set (GA n E)} (k : IsCompact K) (c : IsCompact C) : {γ | ∃ g ∈ K, global γ * g ∈ C}.Finite :=
  (finite_global (c.mul k.inv)).subset fun _ ⟨g, p, q⟩ => ⟨_, q, _, Set.inv_mem_inv.2 p, mul_inv_cancel_right _ g⟩

theorem exists_multiplicity (c : IsCompact C) : ∃ N : ℕ, ∀ g, {γ | global γ * g ∈ C}.encard ≤ N := by
  refine (finite_moves c c).exists_encard_eq_coe.imp fun N e g => ?_
  obtain z | ⟨δ, m⟩ := {γ | global γ * g ∈ C}.eq_empty_or_nonempty
  · simp [z]
  exact e ▸ Set.encard_le_encard_of_injOn (fun γ p => ⟨_, m, by simpa [mul_assoc] using p⟩) (mul_left_injective δ⁻¹).injOn

namespace Series

variable (n E) in
abbrev rationals : Subgroup (GA n E) := global.range

instance : Countable (rationals n E) := (Set.countable_range global).to_subtype

instance : DiscreteTopology (rationals n E) := by
  obtain ⟨C, c, m⟩ := exists_compact_mem_nhds (1 : GA n E)
  exact discreteTopology_of_isOpen_singleton_one (isOpen_singleton_of_finite_mem_nhds _ (continuous_subtype_val.tendsto 1 m)
    (.of_preimage (f := global.rangeRestrict) (finite_global c) global.rangeRestrict_surjective))

theorem region_spec : MeasurableSet (region n E) ∧ ∀ g, ∃! γ, global γ * g ∈ region n E := by
  obtain ⟨T, t⟩ := Maass.Adelic.AdelicHaarMeasure.exists_transversal (rationals n E)
  refine Classical.epsilon_spec (p := fun D : Set (GA n E) => MeasurableSet D ∧ ∀ g, ∃! γ, global γ * g ∈ D) ⟨T⁻¹, t.measurable.inv, fun g => ?_⟩
  obtain ⟨_, ⟨γ, rfl⟩, m⟩ := t.meets g⁻¹
  refine ⟨γ⁻¹, by simpa, fun δ p => global_injective ?_⟩
  simpa [inv_eq_iff_eq_inv] using t.unique _ p _ m ⟨δ * γ, by simp [mul_assoc]⟩

theorem fundamental_region (x : GA n E) : IsFundamentalDomain (rationals n E) ((· * x) ⁻¹' region n E) .haar :=
  .mk' (measurable_mul_const x region_spec.1).nullMeasurableSet fun g =>
    (MonoidHom.ofInjective global_injective).bijective.existsUnique_iff.2 (by simpa only [← mul_assoc] using! region_spec.2 (g * x))

end Series

open Series

theorem measurableSet_region : MeasurableSet (region n E) := region_spec.1

theorem existsUnique_region (g : GA n E) : ∃! γ, global γ * g ∈ region n E := region_spec.2 g

theorem isFundamentalDomain_region : IsFundamentalDomain (rationals n E) (region n E) .haar := by simpa using fundamental_region (1 : GA n E)

theorem tsum_lintegral_vol (f : GA n E → ℝ≥0∞) : ∑' γ, ∫⁻ g, f (global γ * g) ∂vol n E = ∫⁻ g, f g ∂.haar := by
  rw [isFundamentalDomain_region.lintegral_eq_tsum'' f, ← (MonoidHom.ofInjective global_injective).tsum_eq]; rfl

theorem lintegral_unfold {f : GA n E → ℝ≥0∞} (m : Measurable f) : ∫⁻ g, ∑' γ, f (global γ * g) ∂vol n E = ∫⁻ g, f g ∂.haar :=
  (lintegral_tsum fun γ => (m.comp (measurable_const_mul (global γ))).aemeasurable).trans (tsum_lintegral_vol f)

theorem integral_vol_tsum {f : GA n E → V} (i : Integrable f .haar) : ∫ g, ∑' γ, f (global γ * g) ∂vol n E = ∫ g, f g ∂.haar := by
  rw [integral_tsum (fun γ => (i.comp_mul_left (global γ)).1.restrict) ((tsum_lintegral_vol (‖f ·‖ₑ)).trans_ne i.2.ne) (μ := vol n E),
    isFundamentalDomain_region.integral_eq_tsum'' f i, ← (MonoidHom.ofInjective global_injective).tsum_eq]; rfl

def detPos (g : GA n E) : ℝ := pos (g.det : Class E)

theorem mem_boundedDeterminantSet_iff {g : GA n E} : g ∈ boundedDeterminantSet₂ n E T ↔ |detPos g| ≤ T := .rfl

@[simp] theorem detPos_mul (g h : GA n E) : detPos (g * h) = detPos g + detPos h := by simp [detPos]

@[simp] theorem detPos_global (γ : GL (Fin n) E) : detPos (global γ) = 0 := by
  rw [detPos, pos_mk, GeneralLinearGroup.map_det]
  exact (congrArg (-Real.log ·) (inorm_diag γ.det)).trans (by simp)

@[fun_prop] theorem continuous_detPos : Continuous (detPos (n := n) (E := E)) :=
  continuous_pos.comp (QuotientGroup.continuous_mk.comp GeneralLinearGroup.continuous_det)

theorem isClosed_boundedDeterminantSet₂ : IsClosed (boundedDeterminantSet₂ n E T) := isClosed_le continuous_detPos.abs continuous_const

theorem exists_subset_slab_of_isCompact₂ (c : IsCompact C) : ∃ T, C ⊆ boundedDeterminantSet₂ n E T := c.exists_bound_of_continuousOn continuous_detPos.continuousOn

end RamanujanBound.Change
