import Gln.GaussianModel.SteinbergForms.Variety.Cell.Tiles
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.SpectralGapMixing
import Gln.GaussianModel.MaassForms.Curve.Group

noncomputable section

namespace SteinbergForms.Atom

open Maass Filter Topology MeasureTheory Set Function
open scoped Pointwise NNReal ENNReal

variable {G : DimGroup} {B C M O Ω : Set G}

theorem exists_fresh (b : IsCompact B) (o : IsCompact O) (p : volume O ≠ 0) (m : MeasurableSet Ω) (l : 2 * volume Ω ≤ volume O) :
    ∃ u ∈ O, volume.real B ≤ 2 * volume.real (u • B \ Ω) := by
  have s : MeasurableSet {p : G × G | p.1 * p.2 ∈ Ω} := measurable_mul m
  have e := (Measure.prod_apply (μ := volume) (ν := volume.restrict B) s).symm.trans (Measure.prod_apply_symm s)
  simp only [show ∀ y : G, volume ((·, y) ⁻¹' {p : G × G | p.1 * p.2 ∈ Ω}) = volume Ω from fun y => measure_preimage_mul_right _ y Ω, setLIntegral_const] at e
  obtain ⟨u, i, h⟩ := exists_le_setLAverage p o.measure_ne_top (measurable_measure_prodMk_left (ν := volume.restrict B) s).aemeasurable
  grw [setLAverage_eq, setLIntegral_le_lintegral, e, Measure.restrict_apply' b.measurableSet] at h
  have : 2 * volume (u • B ∩ Ω) ≤ volume B := by
    rw [← measure_smul volume u⁻¹, smul_set_inter, inv_smul_smul, ← preimage_smul, inter_comm]
    refine (mul_le_mul_right h 2).trans ?_
    grw [← mul_div_assoc, ← mul_assoc, l, mul_comm, ENNReal.mul_div_cancel_right p o.measure_ne_top]
  replace this : 2 * volume.real (u • B ∩ Ω) ≤ volume.real B := by simpa [Measure.real] using ENNReal.toReal_mono b.measure_ne_top this
  have k := measureReal_inter_add_sdiff (μ := volume) m (b.smul u).measure_ne_top
  have e : volume.real (u • B) = volume.real B := by simp [Measure.real]
  exact ⟨u, i, by linarith⟩

theorem exists_spread (b : IsCompact B) (q : 0 < volume.real B) (o : IsCompact O) (p : volume O ≠ 0) (k : ℕ) (l : 2 * (k - 1) * volume.real B ≤ volume.real O) :
    ∃ s : Finset G, ↑s ⊆ O ∧ s.card = k ∧ ∀ t ⊆ s, t.card * volume.real B ≤ 2 * volume.real (⋃ u ∈ t, u • B) := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
  simp only [Nat.cast_succ, add_sub_cancel_right] at l
  obtain ⟨s, sub, rfl, h⟩ := ih (by linarith)
  have c (t : Finset G) := t.isCompact_biUnion fun u _ => b.smul u
  obtain ⟨u, m, new⟩ := exists_fresh b o p (c s).measurableSet <| by
    grw [measure_biUnion_finset_le]; have := b.measure_ne_top (μ := volume)
    simp only [measure_smul, Finset.sum_const, nsmul_eq_mul]
    exact (ENNReal.toReal_le_toReal (by finiteness) o.measure_ne_top).1 (by simpa [Measure.real, mul_assoc] using l)
  have out : u ∉ s := fun m => by rw [sdiff_eq_empty.2 (subset_iUnion₂ (s := fun u (_ : u ∈ s) => u • B) u m)] at new; simp at new; linarith
  refine ⟨insert u s, by simp [insert_subset_iff, *], by simp [out], fun t l => ?_⟩
  by_cases i : u ∈ t; swap; · exact h t ((Finset.subset_insert_iff_of_notMem i).1 l)
  rw [Finset.subset_insert_iff] at l
  have x := measureReal_mono (μ := volume) (sdiff_subset_sdiff_right (s := u • B) (biUnion_subset_biUnion_left (t := (· • B)) (Finset.coe_subset.2 l)))
    (measure_ne_top_of_subset sdiff_subset (b.smul u).measure_ne_top)
  rw [← t.insert_erase i, Finset.card_insert_of_notMem (by simp), Finset.set_biUnion_insert, union_comm,
    ← measureReal_add_sdiff (c _).measurableSet (c _).measure_ne_top (b.smul u).measure_ne_top]
  simp only [Finset.mem_coe] at x; push_cast; linarith [h _ l]

open Classical in
theorem exists_sample {Γ : Type} (f : Γ → G) {N : Set Γ} (c : IsCompact C) (p : volume C ≠ 0) (l : C ⊆ f '' N) (m : M ∈ 𝓝 1) :
    ∃ (s : Finset Γ) (w : Γ → ℝ≥0), ↑s ⊆ N ∧ ∑ g ∈ s, w g = 1 ∧
      ∀ Ω ⊆ C, MeasurableSet Ω → volume.real Ω / volume.real C ≤ ∑ g ∈ s, if ∃ x ∈ Ω, x⁻¹ * f g ∈ M then (w g : ℝ) else 0 := by
  let O (g) := {x | x⁻¹ * f g ∈ interior M}
  have o (g) : IsOpen (O g) := isOpen_interior.preimage (by fun_prop)
  obtain ⟨s, sub, fin, cov⟩ := c.elim_finite_subcover_image (b := N) (fun g _ => o g) fun x i =>
    let ⟨g, i, e⟩ := l i; mem_iUnion₂.2 ⟨g, i, by simpa [O, e, mem_interior_iff_mem_nhds]⟩
  lift s to Finset Γ using fin
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite p c.measure_ne_top
  obtain ⟨w, pos, one, h⟩ := Filling.Ergodic.exists_weights (ProbabilityTheory.cond volume C) (O := fun g : s => O g) (fun _ => (o _).measurableSet)
    ((ProbabilityTheory.ae_cond_mem c.measurableSet).mono fun x i => by simpa using cov i)
  replace pos (g) : 0 ≤ w g := pos g
  refine ⟨s, fun g => if i : g ∈ s then (w ⟨g, i⟩).toNNReal else 0, sub, NNReal.eq (by rw [← s.sum_coe_sort]; simpa [pos] using one), fun Ω l k => ?_⟩
  have := h (fun g => 1 - if ∃ x ∈ Ω, x⁻¹ * f g ∈ M then 1 else 0) (Ωᶜ.indicator 1) ((integrable_const _).indicator k.compl) fun g x i => by
    split_ifs with h; exacts [by simp [indicator_nonneg], by simp [show x ∉ Ω from fun j => h ⟨x, j, interior_subset i⟩]]
  rw [integral_indicator_one k.compl, probReal_compl_eq_one_sub k, Measure.real, ProbabilityTheory.cond_apply c.measurableSet, inter_eq_right.2 l] at this
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, one, sub_le_sub_iff_left] at this
  rw [← s.sum_coe_sort]; simpa [pos, Measure.real, div_eq_inv_mul] using this

theorem exists_plateau (b : IsCompact B) (p : 0 < volume.real B) (o : IsOpen O) (l : B⁻¹ ⊆ O) : ∃ ψ : Cell G, ψ.supp ⊆ O ∧ ψ.area ≤ 2 * volume.real B ∧
    ∃ M ∈ 𝓝 1, ∀ g ∈ B * M * M, ∀ u ∈ M, ∀ a : Width, a.Pos → (∀ i, a i < 1) → (u * g⁻¹, a) ∈ ψ := by
  obtain ⟨U, sub, u, small⟩ := B⁻¹.exists_isOpen_lt_add (μ := volume) b.inv.measure_ne_top (ε := volume B) (fun h => by simp [Measure.real, h] at p)
  obtain ⟨C, c, inner, outer⟩ := exists_compact_between b.inv (u.inter o) (subset_inter sub l)
  obtain ⟨f, one, k, supp, mem⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen c (u.inter o) outer
  let F : Profile G := .ofFun f (fun x => (mem x).1) f.continuous k
  have s : (Cell.cube F).supp ⊆ U ∩ O := (Cell.supp_cube_subset F).trans supp
  refine ⟨.cube F, s.trans inter_subset_right, (Cell.area_le _).trans ((mul_le_of_le_one_left (by simp) ?_).trans ?_), ?_⟩
  · exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (Cell.peak_nonneg ..) _) fun i _ =>
      pow_le_one₀ (Cell.peak_nonneg ..) (Cell.peak_apply_le zero_le_one fun u a h => (h.2 i).le.trans (mem u).2)
  · have := b.measure_ne_top (μ := volume)
    have := SteinbergRankThree.Haar.isInvInvariant (volume : Measure G)
    rw [Measure.measure_inv, ← two_mul] at small
    simpa [Measure.real] using ENNReal.toReal_mono (by finiteness) ((measure_mono (s.trans inter_subset_left)).trans small.le)
  have : ∀ᶠ x : G × G × G in 𝓝 1, ∀ g ∈ B, x.1 * (g * x.2.1 * x.2.2)⁻¹ ∈ C := b.eventually_forall_of_forall_eventually fun g m =>
    ContinuousAt.eventually_mem (by fun_prop) (by simpa [mem_interior_iff_mem_nhds] using inner (inv_mem_inv.2 m))
  obtain ⟨M, m, h⟩ := (((𝓝 (1 : G)).basis_sets.prod_same_index (𝓝 (1 : G)).basis_sets.prod_self fun a b =>
    ⟨_, inter_mem a b, inter_subset_left, prod_mono inter_subset_right inter_subset_right⟩).eventually_iff).1 (by simpa only [← nhds_prod_eq] using! this)
  refine ⟨M, m, ?_⟩
  rintro _ ⟨_, ⟨g, i, x, j, rfl⟩, y, k, rfl⟩ u w a p l
  exact ⟨p, fun c => (l c).trans_eq (one (@h (u, x, y) ⟨w, j, k⟩ g i)).symm⟩

end SteinbergForms.Atom
