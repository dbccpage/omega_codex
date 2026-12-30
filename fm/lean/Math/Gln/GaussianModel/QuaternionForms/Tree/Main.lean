import Gln.GaussianModel.QuaternionForms.Tree.NewtonPotential

noncomputable section
namespace QuaternionForms
open Set Function MeasureTheory Topology Filter Ram
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {F F' D D' : Type} [VField F] [VComplete F] [VField F'] [VComplete F'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] [Scaled.Discrete D] {S : Scaling F D} {S' : Scaling F' D'} {Z : Shape D}

theorem Disc.plain_of_profinite (Δ : Disc S) [TotallyDisconnectedSpace (inertia D)] : Δ.Plain := by
  obtain ⟨Z, h, -⟩ := Δ.exists_obeys
  refine h.plain_iff.2 (by_contra fun n => ?_)
  have l : Z.H ≤ .center S3 := (le_center h.image_inertia n).elim (·.trans_le bot_le) le_of_eq
  let Y := Z.comap (inertia D).subtype continuous_subtype_val
  have t (q) : ∃ σ, (σ, q) ∈ Y.graph := let ⟨σ, m, e⟩ := Z.mem_image.1 (h.image_inertia.ge (Subgroup.mem_top q)); ⟨⟨σ, m⟩, e⟩
  obtain ⟨q, n⟩ : ∃ q, q ∉ Z.H := by simpa [Subgroup.eq_top_iff'] using n
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (Y.closed.isOpen_compl.preimage (.prodMk_left q)) n
  have : (Y.image U.toSubgroup).Normal := Subgroup.normalizer_eq_top_iff.1 (top_unique fun p _ => Y.mem_normalizer_image (t p).choose_spec)
  have l : Y.image U.toSubgroup ≤ .center S3 := by
    obtain e | e | e := Spin.normal (Y.image U.toSubgroup)
    exacts [e.trans_le bot_le, e.le, let ⟨σ, m, k⟩ := Y.mem_image.1 (e.ge (Subgroup.mem_top q)); (u m k).elim]
  have : NullSingletonClass (haarOn ⊤) := ⟨haarOn_top_singleton⟩
  simpa using ((finite_iUnion fun σ : inertia D ⧸ U.toSubgroup => toFinite {Y.rot σ.out, -Y.rot σ.out}).subset (t := univ) fun p _ => by
    obtain ⟨σ, m⟩ := t p
    have := Spin.mem_center.1 (l (Y.mem_image.2 ⟨_, QuotientGroup.eq.1 (σ : _ ⧸ U.toSubgroup).out_eq', mul_mem (Y.rot_inv_mem _) m⟩))
    exact mem_iUnion.2 ⟨σ, by simpa [inv_mul_eq_iff_eq_mul] using this⟩).measure_zero (haarOn ⊤)

theorem Disc.plain_iff_crossing (Δ : Disc S) : Δ.Plain ↔ Δ.crossing.restrict {σ | 0 < pos σ} = (haar D).restrict {σ | 0 < pos σ} := by
  obtain ⟨Z, h, -⟩ := Δ.exists_obeys
  conv_rhs => rw [Measure.restrict_congr_mono (fun _ p => p.out.ne') h.crossing, ← withDensity_one (μ := haar D)]
  rw [h.plain_iff, Shape.measure, eqOn_density (isOpen_lt continuous_const continuous_pos) (by fun_prop) continuous_one]
  refine ⟨fun e σ p => by simp [Z.density_of_top _ _ e, expo, p.out.le], fun e => ?_⟩
  obtain ⟨θ, p⟩ := Scaled.exists_pos (D := D)
  obtain ⟨σ, m, g⟩ := Z.mem_image.1 (h.image_inertia.ge (Subgroup.mem_top (Z.rot θ)⁻¹))
  have := e (x := σ * θ) (by simpa [mem_inertia.1 m])
  rw [Z.density_eq, Z.newton_rot (σ := σ * θ) (q := (Z.rot θ)⁻¹ * Z.rot θ) (mul_mem g (Z.rot_mem θ))] at this
  exact eq_top_of_newton_le_one (Real.exp_pos (-pos θ / 2)) (by simp; linarith) (by simpa [mem_inertia.1 m] using this.le)

variable {Δ : Disc S} {Δ' : Disc S'}

theorem Ram.map_inertia {π : ScaledHom D D'} (u : Surjective π) : (inertia D).map (π : D →* D') = inertia D' := by
  rw [← Subgroup.map_comap_eq_self_of_surjective (f := (π : D →* D')) u (inertia D')]; congr; ext; simp

theorem Ram.map_ram_of_gt {π : ScaledHom D D'} (u : Surjective π) (e : Δ'.crossing = (Δ.crossing.map π).restrict {1}ᶜ) {μ : Measure D} [IsFiniteMeasure μ] {a s : ℝ}
    (h : Δ.crossing.restrict (inertia D) = (μ + spread Δ.ram (Ioi a)).restrict {1}ᶜ)
    (k : Δ'.crossing.restrict (inertia D') = (μ.map π + spread Δ'.ram (Ioi a)).restrict {1}ᶜ) (l : a < s) : (Δ.ram s).map (π : D →* D') = Δ'.ram s := by
  have := Scaled.Discrete.map π u
  have m := (MeasurableSet.singleton (1 : D')).compl
  rw [e, Measure.restrict_comm measurableSet_inertia, Measure.restrict_map π.measurable measurableSet_inertia, show π ⁻¹' inertia D' = inertia D by ext; simp, h,
    Measure.restrict_map π.measurable m, Measure.restrict_restrict_of_subset (by simp), ← Measure.restrict_map π.measurable m, Measure.map_add _ _ π.measurable,
    Measure.restrict_add, Measure.restrict_add, Measure.add_right_inj] at k
  have k := (Δ.descends_ram.map_spread (π : D →* D') π.continuous (Ioi a)) ▸ (show (Measure.map (π : D →* D') _).restrict _ = _ from k)
  have d := Δ.descends_ram.map (π : D →* D') π.continuous
  have i (r) := (Subgroup.map_mono (Δ.ram_le r)).trans (map_inertia u).le
  exact le_antisymm (Δ'.descends_ram.le_of_spread d isCompact_inertia Δ'.ram_le i (by simp [Subgroup.normalizer_eq_top]) k l)
    (d.le_of_spread Δ'.descends_ram isCompact_inertia i Δ'.ram_le (fun r => _root_.le_top.trans (Subgroup.normalizer_eq_top_iff.2 (Δ.normal_ram.map _ u)).ge) k.symm l)

theorem PreDisc.Obeys.map_ram (h : Δ.Obeys Z) {π : ScaledHom D D'} {u : Surjective π} (k : Δ'.Obeys (Z.push π u))
    (e : Δ'.crossing = (Δ.crossing.map π).restrict {1}ᶜ) (s : ℝ) : (Δ.ram s).map (π : D →* D') = Δ'.ram s := by
  have := Scaled.Discrete.map π u
  obtain p | p := le_or_gt s 0
  · rw [(Δ.ram_le s).antisymm (Δ.ram_zero ▸ Δ.descends_ram.anti p), (Δ'.ram_le s).antisymm (Δ'.ram_zero ▸ Δ'.descends_ram.anti p), map_inertia u]
  obtain l | l := le_or_gt s 1
  · ext τ
    simp only [Subgroup.mem_map, h.mem_ram_iff p l, k.mem_ram_iff p l, rot_mem_iff, MonoidHom.coe_coe]
    exact ⟨fun ⟨σ, ⟨a, b⟩, e⟩ => ⟨by simpa [← e], (Z.mem_map ..).2 ⟨σ, e, b⟩⟩, fun ⟨a, b⟩ => let ⟨σ, e, b⟩ := (Z.mem_map ..).1 b; ⟨σ, ⟨by simpa [← e] using a, b⟩, e⟩⟩
  refine map_ram_of_gt u e (Ram.crossing_inertia Δ) ?_ l
  rw [k.crossing_inertia, h.mixing_eq, Z.measure_push, Measure.restrict_map π.measurable measurableSet_inertia, show π ⁻¹' inertia D' = inertia D by ext; simp]

namespace PreDisc.Plain
variable (h : Δ.Plain)
include h

theorem crossing_outside : Δ.crossing.restrict {σ | 0 < pos σ} = (haar D).restrict {σ | 0 < pos σ} := Δ.plain_iff_crossing.1 h

theorem quotient (π : ScaledHom D D') (u : Surjective π) (e : Δ'.crossing = (Δ.crossing.map π).restrict {1}ᶜ) :
    Δ'.Plain ∧ ∀ s, (Δ.ram s).map (π : D →* D') = Δ'.ram s := by
  have := Scaled.Discrete.map π u
  have m : MeasurableSet {σ : D' | 0 < pos σ} := measurable_pos measurableSet_Ioi
  have k : Δ'.Plain := Δ'.plain_iff_crossing.2 <| by
    rw [e, Measure.restrict_restrict_of_subset (by simp), ← π.map_haar u]
    simp [Measure.restrict_map π.measurable m, h.crossing_outside]
  refine ⟨k, fun s => (le_or_gt s 1).elim (fun l => by rw [h.ram_eq l, k.ram_eq l, map_inertia u]) fun l => ?_⟩
  exact map_ram_of_gt (μ := 0) u e (by simpa using h.crossing_inertia) (by simpa using k.crossing_inertia) (one_pos.trans l)

theorem subgroup (π : ScaledHom D' D) (o : IsOpenEmbedding π) (e : Δ'.crossing = (π.index : ℝ≥0∞) • Δ.crossing.comap π) :
    Δ'.Plain ∧ ∀ s, (Δ'.ram s).map (π : D' →* D) = Local.up Δ.ram ((inertia D').map (π : D' →* D)) s := by
  have := Scaled.Discrete.comap π
  have m := o.measurableEmbedding
  have e {A} (a : MeasurableSet A) : (Δ'.crossing.restrict (π ⁻¹' A)).map π = (π.index : ℝ≥0∞) • (Δ.crossing.restrict A).restrict (range π) := by
    rw [← m.restrict_map, e, Measure.map_smul _ (by fun_prop), m.map_comap, Measure.restrict_smul, Measure.restrict_comm a]
  have k : Δ'.Plain := Δ'.plain_iff_crossing.2 <| m.map_injective <| by
    have a : MeasurableSet {σ : D | 0 < pos σ} := measurable_pos measurableSet_Ioi
    rw [show {σ : D' | 0 < pos σ} = π ⁻¹' {σ | 0 < pos σ} by simp, e a, h.crossing_outside, ← m.restrict_map, π.map_haar_of_isOpenMap o.isOpenMap,
      Measure.restrict_smul, Measure.restrict_comm a]
  have d := Δ'.descends_ram.map (π : D' →* D) π.continuous
  have i : (inertia D').map (π : D' →* D) = (π : D' →* D).range ⊓ inertia D := by rw [← Subgroup.map_comap_eq]; congr; ext; simp
  have v : IsOpen ((inertia D').map (π : D' →* D) : Set D) := o.isOpenMap _ Scaled.Discrete.isOpen
  refine ⟨k, congrFun (eq_up h.isFiltration v (by simp [i]) ⟨d.anti, fun l => by simp [k.ram_eq l], by rwa [Δ'.ram_zero], d.compact,
    fun s => (Subgroup.map_mono (k.isFiltration.normal s)).trans (Subgroup.le_normalizer_map _), d.left, fun n => ?_⟩ (by simp) ?_)⟩
  · obtain ⟨σ, -, rfl⟩ := n 0
    rw [Δ'.eq_one_of_mem_ram fun s => (Subgroup.mem_map_iff_mem o.injective).1 (n s), map_one]
  have e := e measurableSet_inertia
  rw [show π ⁻¹' inertia D = inertia D' by ext; simp, k.crossing_inertia, show {1}ᶜ = π ⁻¹' {1}ᶜ by ext; simp [map_eq_one_iff π o.injective], ← m.restrict_map,
    ← Measure.restrict_restrict_of_subset (subset_refl (inertia D : Set D)), h.crossing_inertia, Measure.restrict_restrict m.measurableSet_range] at e
  rw [← Δ'.descends_ram.map_spread (π : D' →* D) π.continuous, i, Δ.ram_zero, Subgroup.inf_relIndex_right, Measure.restrict_smul, Measure.restrict_comm (by simp)]
  exact e

end PreDisc.Plain
end QuaternionForms
