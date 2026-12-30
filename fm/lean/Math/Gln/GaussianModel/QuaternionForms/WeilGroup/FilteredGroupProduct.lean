import Gln.GaussianModel.QuaternionForms.WeilGroup.ConnectedGroups
import Gln.GaussianModel.QuaternionForms.Statement.WeilMeasure
import Gln.GaussianModel.QuaternionForms.Disc.Group.Theorems
import Gln.GaussianModel.QuaternionForms.Tree.Herbrand

namespace QuaternionForms.Weil
open Subgroup Local Filter Topology Function MeasureTheory Ram
open WeilGroup (deg ramificationGroup weilToQuaternion)
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {R : ℝ → Subgroup D} {p : ℕ} [prime : Fact p.Prime]

omit [MeasurableSpace D] [Scaled D] in
theorem map_connected [ConnectedSpace D] (f : D →* WeilGroup p) (c : Continuous f) (x) : f x = 1 :=
  (TotallyDisconnectedSpace.eq_of_continuous f c x 1).trans f.map_one

theorem exists_equiv (b : Balanced D) (q : D →* WeilGroup p) (cq : Continuous q) (sq : Surjective q) (d : ∀ σ, pos σ = deg (q σ) * Real.log p)
    (map : ∀ s, (R s).map q = ramificationGroup p s) (u : D →* S3) (cu : Continuous u) (su : ∀ x, ∃ σ ∈ inertia D, u σ = x)
    (plain : ∀ (S : Subgroup D) [S.Normal] [CompactSpace S], (∀ x, ∃ σ ∈ S, u σ = x) → ∃ R', IsFiltration R' ∧ R' 0 = inertia (D ⧸ S) ∧
      (∀ s, (R s).map (QuotientGroup.mk' S) = R' s) ∧ Stepanov R' expo ∧ Square R') : ∃ e : D ≃ₜ* WeilGroup p × S3, ∀ σ, e σ = (q σ, u σ) := by
  obtain ⟨s, cs, us, -, _⟩ := exists_factor isCompact_inertia u cu su
  have : CompactSpace s.range := isCompact_iff_compactSpace.1 (isCompact_range cs)
  have qs (x) : q (s x) = 1 := map_connected (q.comp s) (cq.comp cs) x
  obtain ⟨R', f, z, e, st, square⟩ := plain s.range fun x => ⟨_, ⟨x, rfl⟩, us x⟩
  have h : Over R' (QuotientGroup.lift s.range q fun _ ⟨x, e⟩ => e ▸ qs x) := by
    refine ⟨f, b.map (π := QuotientGroup.mk' _) QuotientGroup.isOpenQuotientMap_mk, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 cq,
      .of_comp (g := QuotientGroup.mk) sq, QuotientGroup.forall_mk.2 fun σ (m : q σ = 1) => by simp [z, d, m, deg],
      fun r => by rw [← e, Subgroup.map_map]; exact map r, ?_, square⟩
    convert st using 1
    refine funext (QuotientGroup.forall_mk.2 fun σ => ?_)
    rw [expo, pos_quotient, d, mul_comm, ← Real.rpow_def_of_pos (mod_cast prime.1.pos), Real.rpow_intCast]; rfl
  have bij : Bijective (q.prod u) := by
    refine ⟨(injective_iff_map_eq_one _).2 fun σ e => ?_, fun ⟨w, x⟩ => ?_⟩
    · obtain ⟨x, rfl⟩ := (QuotientGroup.eq_one_iff σ).1 ((injective_iff_map_eq_one _).1 h.injective σ congr(($e).1))
      rw [show x = 1 from us x ▸ congr(($e).2), map_one]
    · obtain ⟨σ, rfl⟩ := sq w
      exact ⟨σ * s ((u σ)⁻¹ * x), by simp [qs, us]⟩
  have := ((isFiltration_ram p).compact 0).locallyCompactSpace_of_mem_nhds_of_group ((isFiltration_ram p).isOpen.mem_nhds (one_mem _))
  exact ⟨.mk' (IsHomeomorph.homeomorph (q.prod u) ⟨cq.prodMk cu, (q.prod u).isOpenMap_of_sigmaCompact bij.2 (cq.prodMk cu), bij⟩) (q.prod u).map_mul,
    fun _ => rfl⟩

theorem measure_one {μ : Measure D} {J : Set D} (i : J.Infinite) (f : μ J ≠ ⊤) (h : ∀ σ ∈ J, μ.map (σ * ·) = μ) : μ {1} = 0 :=
  not_not.1 fun n => f <| i.meas_eq_top ⟨_, n, fun σ m => by
    conv_rhs => rw [← h σ m, Measure.map_apply (by fun_prop) (by simp)]
    simp⟩

theorem map_eq_measure (c : Scaled.Cyclic D (Real.log p)) (h : Descends R) (e : D ≃ₜ* WeilGroup p × S3) (d : ∀ σ, pos σ = deg (e σ).1 * Real.log p)
    (map : ∀ s > 1, (R s).map (e : D →* WeilGroup p × S3) = (ramificationGroup p s).prod ⊥) :
    (ENNReal.ofReal (Real.log p) • ((haar D).withDensity (fun σ => ‖weilToQuaternion (e σ)‖ₑ ^ 2 / ‖1 - weilToQuaternion (e σ)‖ₑ ^ 2) +
      spread R (Set.Ioi 1)).restrict {1}ᶜ).map e = WeilGroup.measure p := by
  have := e.symm.toHomeomorph.secondCountableTopology
  have := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have m : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have inf (s) (l : 1 < s) : (R s : Set D).Infinite := .of_image (fun σ => (e σ).1) <|
    (Set.infinite_coe_iff.1 (infinite_ram (p := p) s)).mono fun w k =>
      have ⟨σ, a, b⟩ := (map s l).ge (x := (w, 1)) ⟨k, rfl⟩
      ⟨σ, a, congr(($b).1)⟩
  have vol : (haar D).map e = WeilGroup.volume p := by
    have one : (haar D).map e {g | deg g.1 = 0} = 1 := by
      rw [m.map_apply, ← c.haar_inertia]; congr 1; ext; simp [d, c.pos.ne', -Real.log_eq_zero]
    obtain ⟨i, v⟩ : (WeilGroup.volume p).IsHaarMeasure ∧ WeilGroup.volume p {g | deg g.1 = 0} = 1 :=
      Classical.epsilon_spec (p := fun μ : Measure (WeilGroup p × S3) => μ.IsHaarMeasure ∧ μ {g | deg g.1 = 0} = 1) ⟨_, inferInstance, one⟩
    rw [Measure.isMulLeftInvariant_eq_smul ((haar D).map e) (WeilGroup.volume p)] at one ⊢
    simp_all
  rw [Measure.restrict_eq_self_of_ae_mem, Measure.map_smul _ m.measurable.aemeasurable, Measure.map_add _ _ m.measurable, WeilGroup.measure, ← vol]
  · congr 2
    · ext A a
      rw [m.map_apply, withDensity_apply _ a, withDensity_apply _ (m.measurable a), m.restrict_map, m.lintegral_map]
    · refine (h.map_spread (e : D →* WeilGroup p × S3) e.continuous _).trans (Measure.bind_congr_right ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s l using congrArg prob (map s l)
  · rw [eventually_mem_set, compl_mem_ae_iff, Measure.add_apply]
    refine (add_eq_zero.2 ⟨withDensity_absolutelyContinuous _ _
      (measure_one (inf 2 one_lt_two) (h.compact 2).measure_ne_top fun _ _ => map_mul_left_eq_self _ _), ?_⟩)
    exact (h.spread_apply (.singleton 1) _).trans (setLIntegral_eq_zero measurableSet_Ioi fun s l =>
      measure_one (inf s l) (measure_ne_top _ _) fun _ => map_mul_left_prob (h.compact s))

end QuaternionForms.Weil
