import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Plateau

namespace SteinbergForms.Wronskian
open Maass Filter Topology MeasureTheory Cell
variable {G : DimGroup} {t : Width} {c : ℝ}

theorem flat_subset (f : Profile G) : {u | f u = 1} ⊆ tsupport f := fun u (e : _ = _) => subset_tsupport _ (by simp [e])

theorem isCompact_flat (f : Profile G) : IsCompact {u | f u = 1} :=
  f.hasCompactSupport.of_isClosed_subset (isClosed_eq f.continuous continuous_const) (flat_subset f)

theorem eventually_flat (z : 0 < c) (l : c < 1) : ∀ᶠ f : Profile G in SteinbergRankThree.plateau G 1, c * volume.real (tsupport f) < volume.real {u | f u = 1} :=
  (SteinbergRankThree.tendsto_share_plateau.eventually_const_lt l).mono fun f h =>
    (lt_div_iff₀ (measureReal_nonneg.lt_of_ne' fun e => by rw [e, div_zero] at h; linarith)).1 h

theorem plateau_inner (p : t.Pos) (z : 0 < c) (l : c < 1) :
    ∀ᶠ ψ : Cell G in G.plateau t, ∃ E, IsCompact E ∧ (∀ u ∈ E, (u, c • t) ∈ ψ) ∧ c * ψ.area ≤ G.vol t * volume.real E := eventually_plateau.2 <| by
  filter_upwards [eventually_flat z l, eventually_plateau.1 (plateau_peak p)] with f h e
  refine ⟨_, isCompact_flat f, fun u (e : _ = _) => (mem_scale_cube p).2 ⟨p.smul z, fun i => by simpa [e, p i]⟩, ?_⟩
  have := G.vol_pos p
  grw [area_le, e, ← h, measureReal_mono ((supp_scale_subset t _).trans (supp_cube_subset f)) f.hasCompactSupport.measure_ne_top, mul_left_comm]

theorem plateau_outer (p : t.Pos) (l : 1 < c) : ∀ᶠ ψ : Cell G in G.plateau t, ∃ E, IsCompact E ∧ volume.real E * G.vol t ≤ c * ψ.area ∧
    ∀ᶠ α : Cell G in G.thin, ∀ u ∈ ψ.supp, ∀ v ∈ α.supp, u / v ∈ E := eventually_plateau.2 <| by
  have z := one_pos.trans l
  filter_upwards [eventually_flat (inv_pos.2 z) (inv_lt_one_of_one_lt₀ l)] with f h
  rw [inv_mul_lt_iff₀ z] at h
  obtain ⟨O, s, o, v⟩ := (tsupport f).exists_isOpen_lt_of_lt (μ := volume) _ ((ENNReal.lt_ofReal_iff_toReal_lt f.hasCompactSupport.measure_ne_top).2 h)
  obtain ⟨E, k, i, e⟩ := exists_compact_between f.hasCompactSupport o s
  obtain ⟨V, n, m⟩ := compact_open_separated_mul_right f.hasCompactSupport isOpen_interior i
  refine ⟨E, k, ?_, (Cell.thin_support (inv_mem_nhds_one _ n)).mono fun α s u a v b => div_eq_mul_inv u v ▸
    interior_subset (m (Set.mul_mem_mul (supp_cube_subset f (supp_scale_subset _ _ a)) (s b)))⟩
  have := G.vol_pos p
  have b := mul_meas_ge_le_integral_of_nonneg (μ := volume) (f := fun u => f u ^ (2 * G.m)) (.of_forall fun u => (even_two_mul _).pow_nonneg _)
    ((f.continuous.pow _).integrable_of_hasCompactSupport (f.hasCompactSupport.comp_left (g := (· ^ (2 * G.m))) (by simp [G.m_pos.ne']))) 1
  grw [area_scale p, area_cube, ← b, Measure.real, ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono e).trans v.le), one_mul, mul_right_comm, mul_assoc]
  gcongr c * (_ * ?_)
  exact measureReal_mono (fun u (e : _ = _) => by simp [e]) (measure_ne_top_of_subset (s := tsupport f) (fun u (l : 1 ≤ f u ^ (2 * G.m)) => subset_tsupport f fun e => by
    norm_num [e, G.m_pos.ne'] at l) f.hasCompactSupport.measure_ne_top)

end SteinbergForms.Wronskian
