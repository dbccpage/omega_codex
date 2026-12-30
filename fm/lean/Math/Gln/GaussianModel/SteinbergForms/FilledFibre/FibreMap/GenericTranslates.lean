import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.FilledFibreCovering
import Mathlib.Topology.Metrizable.Urysohn

noncomputable section

namespace SteinbergForms.Cover.Points
open GaussianFoundations Maass RankTwoForms Filter Topology Set MeasureTheory
open Filling (Filled)
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise

variable [Base] [SteinbergRankThree.Datum] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {P : SplitPrime B ℓ} {I O : Type} {𝒰 : Ultrafilter I} {K : Lin} [Tensor K]
  [ValuedField K] {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled (leafLattice P) V out y} {J : Finset ℕ} {δ : ℝ}

theorem isOpen_avoid {C : Set (Pos P)} (c : IsCompact C) : IsOpen {w | ∀ γ ∈ leafLattice P, γ * w ∉ C} := isOpen_iff_mem_nhds.2 fun z h => by
  obtain ⟨N, k, m⟩ := exists_compact_mem_nhds z
  filter_upwards [m, (isLattice_leaf.finite (c.mul k.inv)).eventually_all.2 fun γ _ =>
    ((continuous_const_mul γ.1).tendsto z).eventually_mem (c.isClosed.compl_mem_nhds (h γ γ.2))] with w m e γ i o
  exact e ⟨γ, i⟩ ⟨_, o, _, inv_mem_inv.2 m, mul_inv_cancel_right ..⟩ o

theorem Tubular.thick (h : Tubular Y J) {U : Set Y.Pt} (u : ∀ᵐ z, U ∈ around Y z) (d : 0 < δ) :
    ∀ᶠ r in atTop, ∃ g, (deep Y.toric r).mean.prob {x | ∀ γ ∈ leafLattice P, shift Y γ (Y.toric.move (g, 1) x) ∉ U} ≤ δ := by
  have o : IsOpen {z | U ∈ around Y z} := isOpen_iff_mem_nhds.2 fun _ => eventually_around
  have full : ∀ᵐ z ∂haar P, U ∈ around Y z := (ae_map_iff (map_continuous flip).aemeasurable o.measurableSet).2
    (Measure.ae_smul_measure (ae_restrict_of_ae ((tendsto_ae P flip).eventually u)) _)
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable (Pos P)
  have : (haar P).Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨C, sub, c, small⟩ := o.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top (haar P) _) (ENNReal.ofReal_pos.2 (half_pos d)).ne'
  obtain ⟨C', c', int, sub⟩ := exists_compact_between c o sub
  obtain ⟨N, one, mul⟩ := compact_open_separated_mul_right c isOpen_interior int
  obtain ⟨S, p, p0, sum, walk⟩ := spreads (P := P) _ (inv_mem_nhds_one _ one) _ (half_pos d)
  replace walk := walk _ {w | ∀ γ ∈ leafLattice P, γ * w ∉ C'} (isOpen_avoid c)
    (fun γ i w => ⟨fun h η j => by simpa [mul_assoc] using h _ (mul_mem j (inv_mem i)), fun h η j => mul_assoc η γ w ▸ h _ (mul_mem j i)⟩)
    fun w h u m γ i o => h γ i (interior_subset (mul ⟨_, o, _, m, by simp [mul_assoc]⟩))
  replace small : (haar P).real {w | ∀ γ ∈ leafLattice P, γ * w ∉ C} ≤ δ / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos d).le <|
    (measure_mono_ae (s := {w | ∀ γ ∈ leafLattice P, γ * w ∉ C}) (t := {z | U ∈ around Y z} \ C) (full.mono fun z u h => ⟨u, one_mul z ▸ h 1 (one_mem _)⟩)).trans small.le
  obtain ⟨ε, near, e⟩ := ((near_compact c' sub).and self_mem_nhdsWithin).exists
  filter_upwards [h.eventually_near e] with r h
  have := (deep Y.toric r).mean.mono_ae (g := fun _ => δ)
    (f := fun x => ∑ g ∈ S, p g * {x | ∀ γ ∈ leafLattice P, shift Y γ (Y.toric.move (g, 1) x) ∉ U}.indicator (fun _ => 1) x) <| h.mono fun x ⟨_, w, k⟩ => by
      refine le_trans (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (p0 g)) ((walk w).trans (by linarith))
      have k : Near Y ε (Y.toric.move (g, 1) x) (w * (g, 1)) :=
        ⟨by simpa [pt_move_fst] using k.1.mul_const g, by simpa [pt_move_fst] using k.2, by simpa [pt_move_fst] using k.3⟩
      exact indicator_apply_le' (fun m => by rw [indicator_of_mem]; exact fun γ i o => m γ i (near.self_of_nhdsSet _ o _ (k.shift γ))) fun _ => by simp [indicator_nonneg]
  simp only [Weight.map_sum, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq] at this
  by_contra! lt
  obtain ⟨g, m, z⟩ := Finset.exists_lt_of_sum_lt (s := S) (f := 0) (g := p) (by simp [sum])
  exact (Finset.sum_lt_sum (fun g _ => mul_le_mul_of_nonneg_left (lt g).le (p0 g)) ⟨g, m, mul_lt_mul_of_pos_left (lt g) z⟩).not_ge (by rwa [← Finset.sum_mul, sum])

theorem tubular (big : (10 * n) ^ 6 ≤ ℓ) (ne : J.Nonempty) (kind : ∀ᶠ i in 𝒰, ∀ j ∈ J, HasKind j (Leaf.Roots.up (y (out i))))
    (outer : ∃ N : O → ℕ, Tendsto (fun i => N (out i)) 𝒰 atTop) (bumps : Y.Bumps) : Tubular Y J := ⟨big, ne, kind, outer, bumps, isLattice_leaf, faithful_leaf⟩

end SteinbergForms.Cover.Points
