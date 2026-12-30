import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.CongruenceFarPlaces
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.NearlyIndependentSums

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

variable {r : ℝ}

def _root_.FontaineMazurTheory.Cover.Net.weight (N : Net K r) (κ : K) : ℝ := volume.real (N.cell κ)

structure IsGrading (N : Net K r) (ε : ℝ) (m : K → W.Sub) : Prop where
  sum_le : ∑ κ ∈ N.points, |val (m κ) - N.weight κ| ≤ ε
  span : 1 - ε ≤ val (N.points.sup m)

structure IsFarMarks (X : Scales ℕ) [X.IsFar] (V : Places P law) (N : Net K r) (ε θ ϑ h : ℝ) (m : ℝ → K → W.Sub)
    (far : K → (X.farBundle W).Sub) : Prop where
  depth_pos : 0 < θ
  width_pos : 0 < ϑ
  grading : ∀ u, IsGrading N ε (m u)
  grading_far : IsGrading N ε far
  degGE : ∀ u, ∀ κ ∈ N.points, (m u κ).DegGE (-(h * exp u))
  degGE_far : ∀ κ ∈ N.points, (far κ).DegGE (-h)
  lengthMod_le : ∀ u c, BaseCurve.IsDivisor c → (∀ v, c v ≤ θ) → (∀ v, c v ≠ 0 → |v - u| ≤ ϑ) → ∀ κ ∈ N.points,
    ∀ Ω : Set K, MeasurableSet Ω → ∀ Y, (∀ s ∈ Ω, ∀ κ' ∈ N.points, dist (s * κ') κ ≤ 8 * r → far κ' ≤ Y) →
    lengthMod (X.farDepth V fun y => c y.u * Ω.indicator 1 y.sheet) (X.old (m u κ)) Y ≤
      ε / N.points.card ^ 2 * Weil.deg c

namespace Congruence

theorem sum_mul_indicator (N : Net K r) (f : K → ℝ) (k : K) :
    ∑ κ ∈ N.points, (N.cell κ).indicator 1 k * f κ = f (N.round k) := by
  classical
  simp [indicator_cell, N.round_mem]

theorem integral_round (N : Net K r) (f : K → ℝ) : ∫ κ, f (N.round κ) = ∑ κ ∈ N.points, N.weight κ * f κ := by
  simp only [← sum_mul_indicator N f]
  rw [integral_finsetSum _ fun κ _ => Integrable.mul_const (f := (N.cell κ).indicator 1)
    ((integrable_const 1).indicator (measurableSet_cell N κ)) _]
  simp only [integral_mul_const, integral_indicator_one (measurableSet_cell N _), Net.weight]

theorem sum_weight (N : Net K r) : ∑ κ ∈ N.points, N.weight κ = 1 := by simpa using (integral_round N 1).symm

theorem isGrading_of_le {N : Net K r} {ε ε' : ℝ} {m : K → W.Sub} (nonneg : 0 ≤ ε') (small : 3 * N.points.card * ε' ≤ ε)
    (le : ∀ κ ∈ N.points, val (m κ) ≤ N.weight κ + ε') (span : 1 - ε' ≤ val (N.points.sup m)) : IsGrading N ε m := by
  have one := le_mul_of_one_le_left nonneg (one_le_card N)
  refine ⟨(Finset.sum_le_sum (g := fun κ => N.weight κ - val (m κ) + 2 * ε') fun κ hκ =>
    abs_le.2 ⟨by linarith, by linarith [le κ hκ]⟩).trans ?_, by linarith⟩
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_weight, Finset.sum_const, nsmul_eq_mul]
  linarith [Overlap.val_le N.points m]

end Congruence

theorem eventually_isFarMarks (X : Scales ℕ) [X.IsFar] [law.Along X] (V : Places P law) [IsSpace W] (hr : 0 < r)
    (N : Net K r) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ ε' in 𝓝[>] 0, ∀ {n h} {M : ℝ → K → W.Sub}, IsMarks V univ N ε' n h M →
    ∀ θ > 0, ∃ far, IsFarMarks X V N ε θ (2 * h)⁻¹ (h * θ) (fun u => M (u + log θ)) far := by
  have one := Congruence.one_le_card N
  filter_upwards [Ioc_mem_nhdsGT (show 0 < ε / N.points.card ^ 2 / (3 * N.points.card) by positivity)] with ε' ⟨pos', le⟩ n h M hM θ hθ
  rw [le_div_iff₀' (by positivity)] at le
  have small := le.trans (div_le_self pos.le (one_le_pow₀ one))
  have degGE (u) (κ) (hκ : κ ∈ N.points) : (M (u + log θ) κ).DegGE (-(h * θ * exp u)) := by
    convert hM.degGE (u + log θ) trivial κ hκ using 2
    rw [exp_add, exp_log hθ]; ring
  choose! far lim deg using fun κ (hκ : κ ∈ N.points) => (X.farLimit W).exists_of_degGE (a := -(h * θ))
    (S := fun i => M (log (X.factor i) + log θ) κ) (.of_forall fun i => by
      simpa [exp_log (X.factor_pos i)] using degGE (log (X.factor i)) κ hκ)
  refine ⟨far, hθ, by positivity [hM.one_le], fun u => ?_, ?_, degGE, deg, fun u c hc le' near κ hκ Ω hΩ Y mem => ?_⟩
  · exact Congruence.isGrading_of_le pos'.le small (hM.val_le _ trivial) (hM.span _ trivial)
  · exact Congruence.isGrading_of_le pos'.le small (fun κ hκ => (lim κ hκ).val_le (.of_forall fun _ => hM.val_le _ trivial κ hκ))
      ((Scales.BundleLimit.SubLim.finset_sup _ lim).le_val (.of_forall fun _ => hM.span _ trivial))
  · exact (Congruence.lengthMod_far_le X hM hθ hκ lim hr hc le' near hΩ mem).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg hc.nonneg))

end FontaineMazurTheory.Cover.Sheet
