import Gln.GaussianModel.QuaternionForms.Cover.Refinement.Defs
import Gln.GaussianModel.QuaternionForms.Cover.Refinement.TowerMeasure

noncomputable section
namespace QuaternionForms.Refine
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology
open scoped ENNReal PowerSeries
set_option linter.unusedSectionVars false

variable {F D D' : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {T : SeriesSpace F} {S : Scaling F D'} {π : ScaledHom D' D}
  {K : Profile D → RIdeal (𝒪 F)⟦X⟧} {α β : Profile D} {P : Profile D'} {V : Set D'}

theorem measure_le {Q : Profile D'} (v : MeasurableSet V) (l : ∀ σ ∈ V, P σ ≤ Q σ) : P.measure V ≤ Q.measure V := by
  simpa only [Profile.measure, withDensity_apply _ v] using setLIntegral_mono' v fun σ m => ENNReal.ofReal_le_ofReal (l σ m)

theorem eq_measure {ν : Measure D'} [IsFiniteMeasure ν] (lo : ∀ c > 0, ∀ V, MeasurableSet V → (∀ σ ∈ V, c ≤ P σ) → .ofReal c * haar D' V ≤ ν V)
    (hi : ∀ c > 0, ∀ V, MeasurableSet V → (∀ σ ∈ V, P σ ≤ c) → ν V ≤ .ofReal c * haar D' V) : ν = P.measure := by
  obtain ⟨g, m, rfl⟩ : ∃ g, Measurable g ∧ (haar D').withDensity g = ν := by
    obtain ⟨c, p, l⟩ := P.exists_bound
    exact ⟨_, ν.measurable_rnDeriv _, ν.withDensity_rnDeriv_eq _ (.mk fun V v e => by simpa [e] using hi c p V v fun σ _ => l σ)⟩
  have t {V} {f g : D' → ℝ≥0∞} (v : MeasurableSet V) (m : Measurable f) (h : ∀ W, MeasurableSet W → W ⊆ V → ∫⁻ σ in W, f σ ∂haar D' ≤ ∫⁻ σ in W, g σ ∂haar D') :
      ∀ᵐ σ ∂haar D', σ ∈ V → f σ ≤ g σ := ae_imp_of_ae_restrict (ae_le_of_forall_setLIntegral_le_of_sigmaFinite m fun W w _ => by
    simpa only [Measure.restrict_restrict w] using h _ (w.inter v) inter_subset_right)
  have k (q : {q : ℚ // (0 : ℝ) < q}) := (t (f := fun _ => .ofReal q.1) (g := g) (measurableSet_le measurable_const P.continuous.measurable) measurable_const
    fun W w l => by simpa [w] using lo _ q.2 W w l).and (t (g := fun _ => .ofReal q.1) (measurableSet_le P.continuous.measurable measurable_const) m
      fun W w l => by simpa [w] using hi _ q.2 W w l)
  refine withDensity_congr_ae ((ae_all_iff.2 k).mono fun σ k => le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)) <;>
    obtain ⟨q, -, a, b⟩ := ENNReal.lt_iff_exists_rat_btwn.1 l <;> have k := k ⟨q, ENNReal.ofReal_pos.1 a.bot_lt⟩
  exacts [b.not_ge (k.2 (ENNReal.ofReal_lt_ofReal_iff'.1 a).1.le), a.not_ge (k.1 (ENNReal.ofReal_lt_ofReal_iff'.1 b).1.le)]

variable (π P) in
structure Below where
  α : Profile D
  V : Set D'
  borel : MeasurableSet V
  le : ∀ σ ∈ V, α (π σ) ≤ P σ

variable (S) in
theorem borel_graph (v : MeasurableSet V) : MeasurableSet (graph S '' V) := (embedding_graph S).measurableSet_image' v

variable (T S π K P) in
def fine : Sub Unit F := ⨅ x : Below π P, part T.pair (graph S '' x.V) (sub (K x.α))

variable (h : T.Coarse S π K)
include h

theorem meas_coarse (α) : meas T.pair (sub (K α)) = (α.comap π).measure.map (graph S) := meas_of_measure S (h.isKernel α) (h.measure α)

theorem meas_image (α) : meas T.pair (sub (K α)) (graph S '' V) = (α.comap π).measure V := by
  rw [meas_coarse h, (embedding_graph S).map_apply, (embedding_graph S).injective.preimage_image]

theorem part_le_part (v : MeasurableSet V) (l : ∀ σ ∈ V, α (π σ) ≤ β (π σ)) : part T.pair (graph S '' V) (sub (K β)) ≤ part T.pair (graph S '' V) (sub (K α)) := by
  rw [(lat (h.isKernel α)).part_eq (lat (h.isKernel (α ⊓ β))) (h.anti inf_le_left) (borel_graph S v)
    (by simpa only [meas_image h] using measure_le v (by simpa))]
  exact (lat (h.isKernel β)).part_mono (h.anti inf_le_right) (borel_graph S v)

theorem le_fine (l : P ≤ β.comap π) : sub (K β) ≤ fine T S π K P :=
  le_iInf fun x => le_part.trans (part_le_part h x.borel fun σ m => (x.le σ m).trans (l σ))

theorem fine_comap : fine T S π K (α.comap π) = sub (K α) := by
  refine le_antisymm (iInf_le_of_le ⟨α, univ, .univ, by simp⟩ ((lat (h.isKernel α)).part_self (borel_graph S .univ) ?_).le) (le_fine h le_rfl)
  simp [meas_coarse h, (embedding_graph S).map_apply]

theorem exists_fine (P) : ∃ L, T.IsKernel L ∧ sub L = fine T S π K P := by
  choose L e c s using fun x : Below π P => exists_part (h.isKernel x.α) (borel_graph S x.borel)
  obtain ⟨β, l⟩ := P.exists_inside_comap π
  exact ⟨_, isKernel_iInf (h.isKernel β) (fun x => sub_le.1 (e x ▸ (le_fine h l.le).trans (iInf_le _ x)))
    (fun x => e x ▸ ((lat (h.isKernel _)).part (borel_graph S x.borel)).saturated) c s, by ext; simp [fine, ← e]⟩

theorem meas_fine : meas T.pair (fine T S π K P) = P.measure.map (graph S) := by
  have k : Lat T.pair (fine T S π K P) := let ⟨_, k, e⟩ := exists_fine h P; e ▸ lat k
  have c (α) := lat (h.isKernel α)
  have e := embedding_graph S
  obtain ⟨β, l⟩ := P.exists_inside_comap π
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mono ((c β).meas_anti k (le_fine h l.le)) (meas_coarse h β ▸ e.ae_map_iff.2 (.of_forall mem_range_self)) :
    ∀ᵐ p ∂meas T.pair (fine T S π K P), p ∈ range (graph S)), ← e.map_comap]
  obtain ⟨γ, one, -, le⟩ := Profile.exists_bump (P.compact.image π.continuous) isOpen_univ (subset_univ _)
  have one {σ} (n : P σ ≠ 0) := one _ (mem_image_of_mem π (subset_tsupport _ n))
  refine congrArg (Measure.map _) (eq_measure (fun r p V v l => ?_) fun r p V v l => ?_) <;> rw [e.comap_apply, ← setLIntegral_const] <;>
    have w := borel_graph S v
  · have one (σ) (m : σ ∈ V) := one (p.trans_le (l σ m)).ne'
    refine le_trans ?_ (k.meas_anti ((c (r • γ)).part w) (iInf_le (fun x : Below π P => _) ⟨r • γ, V, v, fun σ m => by simpa [one σ m, p.le] using l σ m⟩) _)
    rw [(c _).meas_part w, Measure.restrict_apply_self, meas_image h, Profile.measure, withDensity_apply _ v]
    exact setLIntegral_mono' v fun σ m => by simp [one σ m]
  · trans meas T.pair (sub (K (r • γ))) (graph S '' V)
    · rw [← k.rk_part w, ← (c _).rk_part w, k.part_iInf (fun x : Below π P => (c x.α).part (borel_graph S x.borel)) rfl w]
      refine Rk.anti_right (le_iInf fun x => ?_)
      have u := borel_graph S (v.inter x.borel)
      have d := (c x.α).part (borel_graph S x.borel)
      refine ((c _).part_anti (image_mono inter_subset_left) u w).trans ((part_le_part h (v.inter x.borel) fun σ m => (x.le σ m.2).trans ?_).trans
        ((c _).part_le (d.part w) (le_part.trans le_part) u ?_))
      · by_cases n : P σ = 0
        exacts [n ▸ Profile.nonneg .., by simpa [one n, p.le] using l σ m.1]
      · rw [d.meas_part w, (c _).meas_part (borel_graph S x.borel), Measure.restrict_restrict w, ← image_inter e.injective]; exact ae_restrict_mem u
    · rw [meas_image h, Profile.measure, withDensity_apply _ v]
      exact lintegral_mono fun σ => ENNReal.ofReal_le_ofReal (by simp [p.le, p, le])

theorem fine_shift (τ : D') {f} (m : f ∈ fine T S π K P) : (S.int τ).series f ∈ fine T S π K (P.shift τ) := (Submodule.mem_iInf _).2 fun x => by
  obtain ⟨t, s, e⟩ := symm_shift S T τ
  let y : Below π P := ⟨x.α.shift (π τ)⁻¹, (· * τ) ⁻¹' x.V, measurable_mul_const τ x.borel, fun σ m => by simpa using x.le _ m⟩
  refine s.mem_part (lat (h.isKernel y.α)) (lat (h.isKernel _)) (fun f m => ?_) (borel_graph S y.borel) (borel_graph S x.borel)
    (forall_mem_image.2 fun σ m => ⟨_, by simpa [y], (e σ).symm⟩) ((Submodule.mem_iInf _).1 m y)
  have := RIdeal.mem_push (I := K y.α) (S.int τ).series m
  rwa [h.shift, show y.α.shift (π τ) = x.α by ext; simp [y]] at this

theorem exists_family : ∃ L, Family S T L ∧ ∀ α : Profile D, L (α.comap π) = K α := by
  choose L k e using exists_fine h
  have s (τ P) (f) (m : f ∈ sub (L P)) : (S.int τ).series f ∈ sub (L (P.shift τ)) := e _ ▸ fine_shift h τ (e _ ▸ m)
  refine ⟨L, ⟨k, fun P => e P ▸ meas_fine h, fun P Q l => ?_, fun τ P => le_antisymm ((RIdeal.push_le _).2 (s τ P)) fun f m => ?_⟩,
    fun α => have := (e (α.comap π)).trans (fine_comap h); (sub_le.1 this.le).antisymm (sub_le.1 this.ge)⟩
  · rw [← sub_le, e, e]; exact le_iInf fun x => iInf_le_of_le ⟨x.α, x.V, x.borel, fun σ m => (x.le σ m).trans (l σ)⟩ le_rfl
  · have := s τ⁻¹ _ f m
    rw [show (P.shift τ).shift τ⁻¹ = P by ext; simp] at this
    convert RIdeal.mem_push (I := L P) (S.int τ).series this; ext; simp

end QuaternionForms.Refine
