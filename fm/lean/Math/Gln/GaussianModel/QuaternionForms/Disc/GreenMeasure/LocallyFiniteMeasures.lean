import Gln.GaussianModel.QuaternionForms.Disc.Group.Theorems

noncomputable section
namespace QuaternionForms.Green
open Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {D : Type} [TopologicalSpace D] [MeasurableSpace D] {μ ν : Measure D} {P : Profile D} {σ : D} {r : ℝ≥0∞}

def Tame (μ : Measure D) : Prop := ∀ σ, μ {σ} = ∞ ∨ μ.FiniteAtFilter (𝓝 σ)

theorem tame_of_finite [IsLocallyFiniteMeasure μ] : Tame μ := fun σ => .inr (μ.finiteAt_nhds σ)

theorem Tame.smul (h : Tame μ) (t : r ≠ ∞) : Tame (r • μ) := by
  obtain rfl | n := eq_or_ne r 0
  · simp [tame_of_finite]
  exact fun σ => (h σ).imp (by simp +contextual [n]) (Exists.imp fun _ => And.imp_right (ENNReal.mul_lt_top t.lt_top))

variable [Group D] [Scaled D]

theorem Tame.map (h : Tame μ) (f : D ≃ₜ D) : Tame (μ.map f) := f.surjective.forall.2 fun σ => (h σ).imp
  (fun e => by rwa [f.measurableEmbedding.map_apply, ← image_singleton, f.preimage_image])
  fun ⟨V, n, l⟩ => ⟨f '' V, f.isOpenMap.image_mem_nhds n, by rwa [f.measurableEmbedding.map_apply, f.preimage_image]⟩

theorem Tame.withDensity (h : Tame μ) {f : D → ℝ} (c : Continuous f) (p : ∀ σ, 0 < f σ) : Tame (μ.withDensity fun σ => .ofReal (f σ)) := fun σ => by
  refine (h σ).imp (fun e => by simp [e, p]) fun k => ?_
  obtain ⟨V, ⟨n, o⟩, l⟩ := k.exists_mem_basis (compact_basis_nhds σ)
  exact ⟨V, n, by rw [withDensity_apply _ o.measurableSet]; exact setLIntegral_lt_top_of_isCompact l.ne o (by fun_prop)⟩

theorem lintegral_eq_top (h : μ {σ} = ∞) (p : 0 < P σ) : ∫⁻ σ, .ofReal (P σ) ∂μ = ∞ :=
  top_unique (le_trans (by simp [h, p]) (setLIntegral_le_lintegral {σ} _))

theorem Tame.atom_iff (h : Tame μ) : μ {σ} = ∞ ↔ ∀ P : Profile D, 0 < P σ → ∫⁻ σ, .ofReal (P σ) ∂μ = ∞ := by
  refine ⟨fun h _ => lintegral_eq_top h, fun k => (h σ).resolve_right fun f => ?_⟩
  obtain ⟨V, ⟨m, o⟩, l⟩ := f.exists_mem_basis (nhds_basis_opens σ)
  obtain ⟨P, e, s, -⟩ := Profile.exists_bump isCompact_singleton o (singleton_subset_iff.2 m)
  exact (Profile.lintegral_lt_top ((measure_mono s).trans_lt l)).ne (k P (by simp [e]))

theorem Tame.lt_top (h : Tame μ) {K} (c : IsCompact K) (k : ∀ σ ∈ K, μ {σ} ≠ ∞) : μ K < ∞ :=
  c.measure_lt_top_of_nhdsWithin fun σ m => ((h σ).resolve_left (k σ m)).filter_mono nhdsWithin_le_nhds

theorem Tame.ext (h : Tame μ) (k : Tame ν) (e : ∀ P : Profile D, ∫⁻ σ, .ofReal (P σ) ∂μ = ∫⁻ σ, .ofReal (P σ) ∂ν) : μ = ν := by
  have o : IsOpen {σ | ν {σ} ≠ ∞} := isOpen_iff_forall_mem_open.2 fun σ n =>
    let ⟨V, ⟨m, o⟩, l⟩ := ((k σ).resolve_left n).exists_mem_basis (nhds_basis_opens σ)
    ⟨V, fun τ m => ((measure_mono (singleton_subset_iff.2 m)).trans_lt l).ne, o, m⟩
  ext V -
  by_cases! s : ∀ σ ∈ V, ν {σ} ≠ ∞
  · rw [← μ.restrict_eq_self (t := {σ | ν {σ} ≠ ∞}) s, Profile.restrict_eq_restrict o (fun _ s c => k.lt_top c s) fun P _ => e P]
    exact ν.restrict_eq_self s
  obtain ⟨σ, m, t⟩ := s
  rw [measure_mono_top (singleton_subset_iff.2 m) t, measure_mono_top (singleton_subset_iff.2 m) (h.atom_iff.2 (by simpa only [e] using k.atom_iff.1 t))]

theorem le_of_inside {f : Profile D → Profile D} (c : Continuous f) (h : ∀ Q, Q ⋐ P → ∫⁻ σ, .ofReal (f Q σ) ∂μ ≤ r) : ∫⁻ σ, .ofReal (f P σ) ∂μ ≤ r :=
  (((Profile.lowerSemicontinuous_lintegral μ).comp c).isClosed_preimage r).mem_of_frequently_of_tendsto (P.frequently_inside.mono h) tendsto_id

theorem exists_tame {U : Set D} (o : IsOpen U) (L : Profile D → ℝ≥0∞) (add : ∀ P Q, L (P + Q) = L P + L Q) (fin : ∀ P : Profile D, tsupport P ⊆ U → L P ≠ ∞)
    (top : ∀ σ ∉ U, ∀ P : Profile D, 0 < P σ → L P = ∞) (reg : ∀ P r, (∀ Q, Q ⋐ P → L Q ≤ r) → L P ≤ r) :
    ∃ μ, Tame μ ∧ ∀ P : Profile D, ∫⁻ σ, .ofReal (P σ) ∂μ = L P := by
  obtain ⟨μ, -, f, e⟩ := Profile.exists_measure o (fun P => (L P).toReal) (by simp) fun P Q h k => by rw [add, ENNReal.toReal_add (fin P h) (fin Q k)]
  let ν : Measure D := ∞ • Measure.count.restrict Uᶜ
  have z {K} (s : K ⊆ U) : ν K = 0 := measure_mono_null s (by simp [ν, o.measurableSet])
  have t {σ} (n : σ ∉ U) : (μ + ν) {σ} = ∞ := by simp [ν, n]
  have e (P : Profile D) (s : tsupport P ⊆ U) : ∫⁻ σ, .ofReal (P σ) ∂(μ + ν) = L P := by
    obtain ⟨c, -, b⟩ := P.exists_bound
    simp [e P s, fin P s, show ∫⁻ σ, .ofReal (P σ) ∂ν = 0 by simpa [z] using Profile.lintegral_le_measure ν s b]
  refine ⟨μ + ν, fun σ => (em' (σ ∈ U)).imp t fun m => ?_, fun P => ?_⟩
  · obtain ⟨K, n, s, c⟩ := local_compact_nhds (o.mem_nhds m)
    exact ⟨K, n, by simpa [z s] using f K s c⟩
  by_cases! p : ∀ σ, 0 < P σ → σ ∈ U
  · have e Q (l : Q ⋐ P) := e Q fun σ m => p σ (l.pos m)
    refine le_antisymm (le_of_inside continuous_id fun Q l => (e Q l).trans_le ?_) (reg _ _ fun Q l => e Q l ▸ lintegral_mono fun σ => ENNReal.ofReal_le_ofReal (l.le σ))
    obtain ⟨A, rfl⟩ := exists_add_of_le l.le; simp [add]
  obtain ⟨σ, p, n⟩ := p
  rw [top σ n P p, lintegral_eq_top (t n) p]

end QuaternionForms.Green
