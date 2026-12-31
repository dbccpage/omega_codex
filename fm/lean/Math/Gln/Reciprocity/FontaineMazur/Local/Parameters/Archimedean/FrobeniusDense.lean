import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.Reciprocity.FontaineMazur.Local.Towers.CompactGroups
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic

open MeasureTheory Set Filter Topology

namespace FontaineMazurTheory.Local.Parameters.Arch

open Cover

theorem mem_of_eventually_ae {H : Type} [Group H] [SheetGroup H] (law : FrobeniusLaw H) {C : Set H} (closed : IsClosed C)
    {bad : Finset ℕ} (h : ∀ p ∉ bad, ∀ᵐ g ∂law.measure p, g ∈ C) (k : H) : k ∈ C := by
  by_contra out
  obtain ⟨D, one, supp, sub, range⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := (⟨0, k⁻¹⟩ : Pt H)))
    (V := {x | x.u < 1 ∧ x.sheet⁻¹ ∉ C}) ((isOpen_lt Pt.continuous_u continuous_const).and (closed.isOpen_compl.preimage Pt.continuous_sheet.inv))
    (by simpa)
  obtain ⟨u, far, lim⟩ := law.equidistributed
  refine (D.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) supp (fun x => (range x).1)
    ((one rfl).trans_ne one_ne_zero)).ne' (tendsto_nhds_unique (lim D D.continuous supp) (tendsto_const_nhds.congr' ?_))
  filter_upwards [bad.eventually_all.2 fun p _ => far.eventually_ge_atTop (Real.log p + 1)] with n large
  have zero p : ∫ g, D ((Pt.frob p g)⁻¹ * .central (u n)) ∂law.measure p = 0 := by
    refine integral_eq_zero_of_ae ((eventually_imp_distrib_left.2 (h p)).mono fun g mem => image_eq_zero_of_notMem_tsupport (f := D) fun m => ?_)
    have ⟨a, b⟩ := sub m
    exact b (by simpa [Pt.frob, Pt.central] using mem fun k => by simp [Pt.frob, Pt.central] at a; linarith [large p k])
  simp only [frobeniusSum, zero]; simp

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace} {G : Ground Λ}

theorem mem_of_sheets (T : Tower K Ω G) {C : Set K} (closed : IsClosed C) {bad : Finset ℕ}
    (h : ∀ v, (T.prime v).Prime → T.prime v ∉ bad → T.sheet v ∈ C) (k : K) : k ∈ C := by
  let S (N : Level Ω) := {g | k * g ∈ C ∧ T.gal g ∈ N ∧ T.rep g = 1}
  have isClosed N : IsClosed (S N) := (closed.preimage (continuous_const_mul k)).and
    ((N.toOpenSubgroup.isClosed.preimage T.continuous_gal).and (isClosed_eq T.continuous_rep continuous_const))
  have ne N : (S N).Nonempty := by
    obtain ⟨H, _, _, law, π, V, Q, cover, -, ker⟩ := T.jointCover N
    have image := cover.continuous.isClosedMap _ closed
    obtain ⟨c, m, e⟩ := mem_of_eventually_ae law image (bad := bad) (fun p out => by
      by_cases good : law.Good p
      swap; · simp [law.measure_eq_zero good]
      have : ∀ᵐ g ∂law.weighted p, g ∈ π '' C := by
        rw [← cover.map_eq good]
        exact (ae_map_iff (cover.continuous.measurable.comp T.measurable_sheet).aemeasurable image.measurableSet).2 <|
          ae_restrict_of_forall_mem (T.measurable_prime (.singleton p)) fun v (e : _ = _) => ⟨_, h v (e ▸ good.1) (e ▸ out), rfl⟩
      rwa [FrobeniusLaw.weighted, Measure.ae_smul_measure_eq (Real.toNNReal_pos.2 (Real.log_pos (mod_cast good.1.one_lt))).ne'] at this) (π k)
    exact ⟨k⁻¹ * c, by simpa, (ker _).1 (by simp [e])⟩
  obtain ⟨g, m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun N M => ⟨N ⊓ M, fun _ m => ⟨m.1, m.2.1.1, m.2.2⟩, fun _ m => ⟨m.1, m.2.1.2, m.2.2⟩⟩) ne (fun N => (isClosed N).isCompact) isClosed
  rw [mem_iInter] at m
  simpa [T.faithful (Level.eq_one_of_forall_mem fun N => (m N).2.1) (m default).2.2] using (m default).1

end FontaineMazurTheory.Local.Parameters.Arch
