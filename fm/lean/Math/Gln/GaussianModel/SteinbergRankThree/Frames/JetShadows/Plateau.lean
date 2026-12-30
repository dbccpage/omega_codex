import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Cell

namespace SteinbergRankThree
open Maass Filter Topology MeasureTheory

variable {G : HaarGroup} {t c : ℝ}

theorem plateau_bounds : ∀ᶠ ψ : Profile G in plateau G t, ψ ≠ 0 ∧ ∀ g, ψ g ≤ t := mem_inf_of_left (mem_inf_of_right (mem_principal_self _))

theorem tendsto_share_plateau : Tendsto (fun ψ : Profile G => volume.real {g | ψ g = t} / volume.real (tsupport ψ)) (plateau G t) (𝓝 1) :=
  tendsto_inf_right tendsto_comap

theorem plateau_ne_zero : ∀ᶠ ψ in plateau G t, ψ ≠ 0 := plateau_bounds.mono fun _ h => h.1

theorem plateau_support {V : Set G} (n : V ∈ 𝓝 1) : ∀ᶠ ψ : Profile G in plateau G t, tsupport ψ ⊆ V :=
  mem_inf_of_left (mem_inf_of_left (tendsto_comap.eventually (eventually_smallSets_subset.2 n)))

theorem plateau_nhdsSet {V : Set G} (n : V ∈ 𝓝 1) : ∀ᶠ ψ : Profile G in plateau G t, V ∈ 𝓝ˢ (tsupport ψ) :=
  (plateau_support (interior_mem_nhds.2 n)).mono fun _ => subset_interior_iff_mem_nhdsSet.1

theorem tendsto_plateau {I : Type*} {l : Filter I} {ψ : I → Profile G} (s : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ i in l, tsupport (ψ i) ⊆ V)
    (b : ∀ᶠ i in l, ∀ g, ψ i g ≤ t) (h : Tendsto (fun i => volume.real {g | ψ i g = t} / volume.real (tsupport (ψ i))) l (𝓝 1)) :
    Tendsto ψ l (plateau G t) := by
  refine tendsto_inf.2 ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_smallSets_iff.2 s), tendsto_principal.2 ?_⟩, tendsto_comap_iff.2 h⟩
  filter_upwards [b, h.eventually_ne one_ne_zero] with i b n
  exact ⟨fun z => n (by simp [z, show tsupport (0 : Profile G) = ∅ from tsupport_eq_empty_iff.2 rfl]), b⟩

theorem plateau_peak : ∀ᶠ ψ : Profile G in plateau G t, ψ.peak = t := by
  filter_upwards [plateau_bounds, tendsto_share_plateau.eventually_ne one_ne_zero] with ψ b n
  obtain ⟨g, h⟩ := nonempty_of_measureReal_ne_zero (div_ne_zero_iff.1 n).1
  exact (Divisor.peak_le.2 b.2).antisymm (h.ge.trans (ψ.le_peak g))

theorem tendsto_area_plateau : Tendsto (fun ψ : Profile G => ψ.area / volume.real (tsupport ψ)) (plateau G t) (𝓝 (t ^ 2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_share_plateau.const_mul (t ^ 2)) tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [plateau_peak] with ψ h
  · grw [← mul_div_assoc, ψ.le_area (V := {g | ψ g = t}) (h ▸ ψ.peak_nonneg) fun _ h => h.ge]
  · exact div_le_of_le_mul₀ measureReal_nonneg (sq_nonneg _) (h ▸ ψ.area_le)

theorem Scaling.tendsto_app_plateau (τ : Scaling G) : Tendsto τ.app (plateau G t) (plateau G (τ.scale * t)) := by
  refine tendsto_plateau (fun V n => ?_) (plateau_bounds.mono fun ψ h g => mul_le_mul_of_nonneg_left (h.2 _) τ.scale_pos.le)
    (tendsto_share_plateau.congr fun ψ => ?_)
  · exact (plateau_support (τ.aut.continuous.tendsto' 1 1 (map_one τ.aut) n)).mono fun ψ h => τ.tsupport_app ψ ▸ Set.image_subset_iff.2 h
  · have h (s : Set G) : volume.real s = volume.real (τ.aut ⁻¹' s) := by
      rw [Measure.real, Measure.real, τ.preserving.measure_preimage_emb τ.aut.toHomeomorph.measurableEmbedding]
    rw [h (tsupport (τ.app ψ)), h {g | τ.app ψ g = _}, τ.tsupport_app, Set.preimage_image_eq _ τ.aut.injective]
    simp [τ.scale_pos.ne']

theorem tendsto_smul_plateau (p : 0 < c) : Tendsto (c • ·) (plateau G t) (plateau G (c * t)) :=
  (Scaling.tendsto_app_plateau ⟨c, .refl _, p, .id _⟩).congr fun ψ => by ext; rw [Divisor.smul_apply, max_eq_left p.le]; rfl

theorem plateau_neBot (p : 0 < t) : (plateau G t).NeBot := by
  obtain ⟨V, b⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose β _ s k o l using fun n : ℕ => (⊥ : Level G).exists_flat (mem_nhdsSet_iff_forall.2 fun _ h => Level.mem_bot.1 h ▸ b.mem n) n.one_div_pos_of_nat
  have sub (n) : {g | β n g = 1} ⊆ tsupport (β n) := fun g h => subset_tsupport _ (h.trans_ne one_ne_zero)
  have fin (n) := (β n).hasCompactSupport.measure_ne_top (μ := volume)
  have pos (n) : 0 < volume.real (tsupport (β n)) := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds _ (mem_of_superset (nhds_le_nhdsSet (Level.mem_bot.2 rfl) (o n)) (sub n))).ne' (fin n)
  have h : Tendsto β atTop (plateau G 1) := by
    refine tendsto_plateau (fun W n => (b.eventually_subset n).mono fun n => (s n).trans) (.of_forall fun n g => k n ▸ (β n).le_peak g) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => (1 + 1 / (n + 1 : ℝ))⁻¹) ?_ tendsto_const_nhds (fun n => ?_)
      fun n => div_le_one_of_le₀ (measureReal_mono (sub n) (fin n)) (pos n).le
    · simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).inv₀ (by simp)
    · exact (le_div_iff₀ (pos n)).2 ((inv_mul_le_iff₀ (by positivity)).2 (l n))
  simpa using ((tendsto_smul_plateau p).comp h).neBot

end SteinbergRankThree
