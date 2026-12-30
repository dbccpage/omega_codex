import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Defs
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

namespace SteinbergRankThree.Gauss
open Filter Topology RankTwoForms Finset

namespace ScaleMean
variable {m : (ℝ → ℝ) →ₗ[ℝ] ℝ} {f : ℝ → ℝ} {t C : ℝ}

def IsLimit (m : (ℝ → ℝ) →ₗ[ℝ] ℝ) : Prop := ∀ f, Bdd f → ∀ c, (∀ᶠ s in atTop, f s ≤ c) → m f ≤ c

def Ignores (m : (ℝ → ℝ) →ₗ[ℝ] ℝ) (t : ℝ) : Prop := ∀ f, Bdd f → m (fun s => f (s * t)) = m f

theorem IsLimit.abs_le (h : IsLimit m) (b : ∀ s, |f s| ≤ C) : |m f| ≤ C :=
  abs_le'.2 ⟨h f ⟨C, b⟩ C (.of_forall fun s => (abs_le'.1 (b s)).1),
    map_neg m f ▸ h (-f) (Bdd.neg ⟨C, b⟩) C (.of_forall fun s => (abs_le'.1 (b s)).2)⟩

theorem exists_cluster {I : Type} (l : Filter I) [l.NeBot] {m : I → (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : ∀ i, IsLimit (m i)) :
    ∃ M, IsLimit M ∧ ∀ t, (∀ f, Bdd f → Tendsto (fun i => m i (fun s => f (s * t)) - m i f) l (𝓝 0)) → Ignores M t :=
  ⟨(ultrafilterLimitMean (.of l)).toLinearMap ∘ₗ .pi m,
    fun f b c e => le_of_tendsto' (tendsto_ultrafilterLimitMean (.of l) (f := fun i => m i f) (b.imp fun _ b i => (h i).abs_le b)) fun i => h i f b c e,
    fun _ e f b => sub_eq_zero.1 <| ((ultrafilterLimitMean (.of l)).map_sub ..).symm.trans (ultrafilterLimitMean_eq ((e f b).mono_left (Ultrafilter.of_le l)))⟩

theorem IsLimit.exists_ignores (h : IsLimit m) (p : 0 < t) : ∃ M, IsLimit M ∧ Ignores M t ∧ ∀ u, Ignores m u → Ignores M u := by
  let a (n : ℕ) := ((n : ℝ) + 1)⁻¹ • ∑ i ∈ range (n + 1), m ∘ₗ LinearMap.funLeft ℝ ℝ (· * t ^ i)
  have e (n f) : a n f = (∑ i ∈ range (n + 1), m fun s => f (s * t ^ i)) / (n + 1) := by
    simp only [a, LinearMap.smul_apply, LinearMap.sum_apply, div_eq_inv_mul]; rfl
  obtain ⟨M, l, g⟩ := exists_cluster atTop (m := a) fun n f b c v => by
    rw [e, div_le_iff₀' (by positivity)]
    exact (sum_le_sum fun i _ => h _ (b.comp _) c ((tendsto_id.atTop_mul_const (pow_pos p i)).eventually v)).trans (by simp)
  refine ⟨M, l, g t fun f ⟨C, b⟩ => ?_, fun u i => g u fun f b => ?_⟩
  · refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_div_atTop_nhds_zero_nat (C + C)).comp (tendsto_add_atTop_nat 1))
    simp only [e, ← sub_div, ← sum_sub_distrib, mul_assoc, ← pow_succ, Function.comp, Nat.cast_succ]
    rw [sum_range_sub fun i => m fun s => f (s * t ^ i), norm_div, Real.norm_of_nonneg (r := n + 1) (by positivity)]
    gcongr
    exact (abs_sub ..).trans (add_le_add (h.abs_le fun _ => b _) (h.abs_le fun _ => b _))
  · simp [e, mul_right_comm _ _ u, fun j : ℕ => i _ (b.comp (· * t ^ j))]

theorem exists_finset (S : Finset ℝ) : ∃ m, IsLimit m ∧ ∀ t ∈ S, 0 < t → Ignores m t := by
  induction S using Finset.induction with
  | empty => exact ⟨(ultrafilterLimitMean (.of atTop)).toLinearMap, fun f b c e => le_of_tendsto (tendsto_ultrafilterLimitMean (Ultrafilter.of (atTop : Filter ℝ)) (f := f) b) (e.filter_mono (Ultrafilter.of_le _)), by simp⟩
  | insert t S _ h =>
    obtain ⟨m, l, h⟩ := h
    by_cases p : 0 < t
    · obtain ⟨M, l, _⟩ := l.exists_ignores p
      exact ⟨M, l, by grind⟩
    · exact ⟨m, l, by grind⟩

end ScaleMean

theorem isScaleMean : IsScaleMean scaleMean := by
  choose m l h using ScaleMean.exists_finset
  obtain ⟨M, l, g⟩ := ScaleMean.exists_cluster atTop l
  exact Classical.epsilon_spec ⟨M, fun f b => ⟨l f b, fun t p => g t (fun f b => tendsto_const_nhds.congr' <|
    (eventually_ge_atTop {t}).mono fun S s => (sub_eq_zero.2 (h S t (s (mem_singleton_self t)) p f b)).symm) f b⟩⟩

end SteinbergRankThree.Gauss
