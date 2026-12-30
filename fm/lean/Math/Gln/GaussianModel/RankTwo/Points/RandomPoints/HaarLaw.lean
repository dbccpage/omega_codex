import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Lattices Planes Filter Topology MeasureTheory TopologicalSpace Set
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W)

theorem measurable_limUnder : Measurable fun x : F.I → Lattices.Lat => limUnder F.𝒰 x := by
  have k {U} (o : IsOpen U) : MeasurableSet {x : F.I → Lattices.Lat | ∃ a ∈ U, Tendsto x F.𝒰 (𝓝 a)} := by
    convert MeasurableSet.biUnion ((countable_countableBasis Lattices.Lat).mono (sep_subset _ fun b => ∃ K, IsCompact K ∧ b ⊆ K ∧ K ⊆ U))
      fun b _ => Loeb.measurableSet F.𝒰 fun _ x => x ∈ b
    refine ext fun x => ⟨fun ⟨a, m, t⟩ => ?_, fun m => ?_⟩
    · obtain ⟨K, n, s, c⟩ := local_compact_nhds (o.mem_nhds m)
      obtain ⟨b, h, m, l⟩ := (isBasis_countableBasis _).mem_nhds_iff.1 n
      exact mem_biUnion ⟨h, K, c, l, s⟩ (t ((isOpen_of_mem_countableBasis h).mem_nhds m))
    obtain ⟨b, ⟨-, K, c, l, s⟩, m⟩ := mem_iUnion₂.1 m
    exact (c.ultrafilter_le_nhds' (F.𝒰.map x) (Eventually.mono m fun _ h => l h)).imp fun _ => .imp_left (s ·)
  refine measurable_of_isOpen fun U o => ?_
  convert (k o).union ((k isOpen_univ).compl.inter (.const (Classical.epsilon (fun _ => False) ∈ U)))
  ext x
  by_cases! h : ∃ a, Tendsto x F.𝒰 (𝓝 a)
  · obtain ⟨a, t⟩ := h
    have e b : Tendsto x F.𝒰 (𝓝 b) ↔ a = b := ⟨tendsto_nhds_unique t, (· ▸ t)⟩
    simp [t.limUnder_eq, e]
  have : limUnder F.𝒰 x = Classical.epsilon fun _ => False := congrArg Classical.epsilon (funext fun a => eq_false (h a))
  simp [h, this]

@[fun_prop] theorem measurable_plane : Measurable F.plane :=
  F.measurable_limUnder.comp (Loeb.measurable_map F.𝒰 fun _ (z : G × _) => (z.1 : Lattices.Lat))

theorem prob_lattice {A : Set Lattices.Lat} (m : MeasurableSet A) : F.lattice.prob {x | ∀ᶠ i in F.𝒰, x i ∈ A} = volume.real A :=
  tendsto_nhds_unique (Weight.tendsto_prob_ulim_eventually F.𝒰 _ fun _ x => x ∈ A) (by simp [Weight.prob_ofMeasure m])

theorem lattice_law {φ : Lattices.Lat → ℝ} (m : Measurable φ) (b : Bdd φ) : (F.lattice fun x => φ (limUnder F.𝒰 x)) = ∫ Λ, φ Λ := by
  obtain ⟨ν, _, p, e⟩ := (Weight.isLimit_ultralimit F.𝒰 fun _ => .ofMeasure (volume : Measure Lattices.Lat)).exists_measure
  have : volume = ν.map (limUnder F.𝒰) := by
    refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 fun A m => m.measure_eq_iSup_isCompact volume ▸ iSup₂_le fun K s => iSup_le fun c => ?_)
      (by simp [Measure.map_apply F.measurable_limUnder])
    rw [Measure.map_apply F.measurable_limUnder m, (measureReal_eq_measureReal_iff (by simp) (by simp)).1
      ((F.prob_lattice c.measurableSet).symm.trans (p _ (Loeb.measurableSet F.𝒰 fun _ x => x ∈ K)))]
    exact measure_mono fun x h => let ⟨a, m, t⟩ := c.ultrafilter_le_nhds' (F.𝒰.map x) h; s (mem_of_eq_of_mem (Tendsto.limUnder_eq (g := x) t) m)
  rw [this, integral_map F.measurable_limUnder.aemeasurable m.aestronglyMeasurable]
  exact e _ (m.comp F.measurable_limUnder) (b.comp _)

@[simp] theorem _root_.RankTwoForms.Points.mk_rowBasis' (Λ y) : (rowBasis Λ y : Lattices.Lat) = Λ := (mk_mul_ofInt ..).trans (mk_basis Λ)

theorem plane_law {φ : Lattices.Lat → ℝ} (m : Measurable φ) (b : Bdd φ) : (F.w fun z => φ (F.plane z)) = ∫ Λ, φ Λ := by
  simpa [w_apply, plane, crossing] using F.lattice_law m b

theorem ae_tendsto_lattice : ∀ᶠ x in F.lattice.ae, Tendsto x F.𝒰 (𝓝 (limUnder F.𝒰 x)) := by
  obtain ⟨C, -, h⟩ := volume_altitude
  refine F.lattice.ae_iff.2 <| (Weight.prob_nonneg ..).antisymm' <| ge_of_tendsto ((tendsto_pow_atTop two_ne_zero).const_div_atTop C) <|
    (eventually_gt_atTop 0).mono fun R r => ((F.prob_lattice (by measurability)).trans_le (h R r)).trans' (Weight.prob_mono _ fun x => ?_)
  refine fun n => by_contra fun k => n (tendsto_nhds_limUnder ?_)
  exact ((isCompact_altitude_le R).ultrafilter_le_nhds' (F.𝒰.map x) ((Ultrafilter.eventually_not.2 k).mono fun _ => le_of_not_ge (α := ℝ))).imp fun _ => And.right

theorem ae_tendsto_plane : ∀ᶠ z in F.w.ae, Tendsto (fun i => ((z i).1 : Lattices.Lat)) F.𝒰 (𝓝 (F.plane z)) := by
  have := F.ae_tendsto_lattice
  rw [← F.lattice.prod_fst (F.slope.prod F.slope), Weight.ae_map, eventually_map] at this
  simpa [w, plane, crossing]

theorem ae_plane_translate : ∀ᶠ z in F.w.ae, ∀ g, F.plane (F.translate g z) = g • F.plane z :=
  F.ae_tendsto_plane.mono fun _ t g => (t.const_smul g).limUnder_eq

end RankTwoForms.Points.Far
