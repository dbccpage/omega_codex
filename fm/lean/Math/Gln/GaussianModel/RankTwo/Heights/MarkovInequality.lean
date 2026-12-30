import Gln.GaussianModel.RankTwo.Heights.Defs
import Gln.GaussianModel.RankTwo.Foundations.Weights.Measure

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Set ValuedField

variable {a b c η η' t : ℝ} {f g : MainLog → ℝ} {p q : MainLog → Prop} {mean : Weight MainLog}

theorem exists_isUniform_ge (l : a < b) {s : Set MainLog} (h : s ⊆ legBox a b) :
    ∃ mean, IsUniform a b mean ∧ volume.real (closure s) / (b - a) ^ (datum.d + 1) ≤ mean.prob s := by
  have d := pow_pos (sub_pos.2 l) (datum.d + 1)
  have k u : ∃ x : ℕ → MainLog, Tendsto x atTop (𝓝 u) ∧ ∀ n, (u ∈ closure s → x n ∈ s) ∧ (u ∈ legBox a b → x n ∈ legBox a b) := by
    by_cases m : u ∈ closure s
    · exact (mem_closure_iff_seq_limit.1 m).imp fun x k => ⟨k.2, fun n => ⟨fun _ => k.1 n, fun _ => h (k.1 n)⟩⟩
    · exact ⟨fun _ => u, tendsto_const_nhds, fun _ => ⟨(absurd · m), id⟩⟩
  choose x t k using k
  let w := (Weight.ofMeasure (volume.restrict (legBox a b))).scale ((b - a) ^ (datum.d + 1))⁻¹
  have : w.IsMean := ⟨by simp [w, real_legBox l.le, d.ne']⟩
  refine ⟨w.bind fun u => (ultrafilterLimitMean (hyperfilter ℕ)).map (x u), ⟨inferInstance, Weight.ae_bind _ ?_, fun {f} c _ => ?_⟩, ?_⟩
  · filter_upwards [((Weight.ae_le_of_le_scale (w := w) le_rfl).trans Weight.ae_ofMeasure_le) (ae_restrict_mem measurableSet_legBox)] with u m
    simpa only [Weight.ae_map, eventually_map] using Eventually.of_forall fun n => (k u n).2 m
  · have e u : (ultrafilterLimitMean (hyperfilter ℕ) fun n => f (x u n)) = f u := ultrafilterLimitMean_eq (((c.tendsto u).comp (t u)).mono_left Nat.hyperfilter_le_atTop)
    simp only [Weight.bind_apply, Weight.map_apply, e, w, Weight.scale_apply]
    rw [Weight.ofMeasure_apply c.integrableOn_legBox, inv_mul_eq_div]
  · rw [Weight.prob_bind]
    refine le_trans (b := w.prob (closure s)) ?_ (w.mono fun u => ?_)
    · simp [w, Weight.prob_ofMeasure isClosed_closure.measurableSet, inv_mul_eq_div, inter_eq_left.2 (closure_minimal h isClosed_legBox)]
    by_cases m : u ∈ closure s
    · simp [m, show x u ⁻¹' s = univ from eq_univ_of_forall fun n => (k u n).1 m]
    · simp [m]

theorem exists_isUniform (l : a < b) : ∃ mean, IsUniform a b mean := (exists_isUniform_ge l (empty_subset _)).imp fun _ => And.left

theorem IsUniform.le_integral (h : IsUniform a b mean) (c : Continuous g) (k : ∀ u ∈ legBox a b, f u ≤ g u) (d : Bdd f := by fun_prop) :
    mean f ≤ (∫ u in legBox a b, g u) / (b - a) ^ (datum.d + 1) := by
  obtain ⟨C, le⟩ := (isCompact_legBox a b).exists_bound_of_continuousOn c.continuousOn
  have eq u (m : u ∈ legBox a b) : max (-C) (min C (g u)) = g u := by have := abs_le.1 (le u m); grind
  have e : Bdd fun u => max (-C) (min C (g u)) := .of_mem (a := -C) (b := |C|) fun u => by grind
  refine (mean.mono_ae (h.ae.mono fun u m => (k u m).trans (eq u m).ge) d e).trans_eq ?_
  rw [h.eq (by fun_prop) e, setIntegral_congr_fun measurableSet_legBox eq]

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

namespace Legs.Likely

theorem of_forall (h : ∀ u ∈ legBox 𝓛.lo 𝓛.hi, p u) (e : 0 ≤ η := by positivity) : 𝓛.Likely η p := fun w k => (w.ae_iff.1 (k.ae.mono h)).trans_le e

theorem of_one_le (e : 1 ≤ η) : 𝓛.Likely η p := fun w k => have := k.isMean; (w.prob_le_one _).trans e

theorem nonneg (h : 𝓛.Likely η p) : 0 ≤ η := let ⟨w, k⟩ := exists_isUniform 𝓛.lt; (w.prob_nonneg _).trans (h w k)

theorem mono (h : 𝓛.Likely η p) (k : ∀ u, p u → q u) : 𝓛.Likely η q := fun w m => (w.prob_mono fun u n => mt (k u) n).trans (h w m)

theorem of_le (h : 𝓛.Likely η p) (l : η ≤ η') : 𝓛.Likely η' p := fun w m => (h w m).trans l

protected theorem and (h : 𝓛.Likely η p) (k : 𝓛.Likely η' q) : 𝓛.Likely (η + η') fun u => p u ∧ q u := fun w m => by
  simpa only [not_and_or, ofPred_or] using (w.prob_union_le _ _).trans (add_le_add (h w m) (k w m))

theorem mem (h : 𝓛.Likely η p) : 𝓛.Likely η fun u => u ∈ legBox 𝓛.lo 𝓛.hi ∧ p u := ((of_forall (η := 0) fun _ => id).and h).of_le (zero_add _).le

theorem finset {α : Type*} {s : Finset α} {η : α → ℝ} {p : α → MainLog → Prop} (h : ∀ a ∈ s, 𝓛.Likely (η a) (p a)) :
    𝓛.Likely (∑ a ∈ s, η a) fun u => ∀ a ∈ s, p a u := fun w m =>
  (w.prob_mono (by intro; simp)).trans ((w.prob_biUnion_le s _).trans (Finset.sum_le_sum fun a k => h a k w m))

protected theorem all {α : Type*} [Fintype α] {p : α → MainLog → Prop} (h : ∀ a, 𝓛.Likely η (p a)) : 𝓛.Likely (Fintype.card α * η) fun u => ∀ a, p a u := by
  simpa using finset (s := .univ) fun a _ => h a

theorem of_mean (n : ∀ u, 0 ≤ f u) (pos : 0 < t) (h : ∀ mean, IsUniform 𝓛.lo 𝓛.hi mean → mean f ≤ η * t) (d : Bdd f := by fun_prop) :
    𝓛.Likely η fun u => f u ≤ t := fun w m => by simpa using (w.prob_gt_le n pos d).trans ((div_le_iff₀ pos).2 (h w m))

protected theorem «exists» (h : 𝓛.Likely η p) (l : η < 1) : ∃ u ∈ legBox 𝓛.lo 𝓛.hi, p u := by
  obtain ⟨w, m⟩ := exists_isUniform 𝓛.lt
  have k := h.mem w m
  rw [w.prob_not, m.isMean.1] at k
  exact (w.frequently_iff.2 (by linarith)).exists

theorem exists_open (h : 𝓛.Likely η p) : ∃ U ⊆ legBox 𝓛.lo 𝓛.hi, IsOpen U ∧ (∀ u ∈ U, p u) ∧ volume.real (legBox 𝓛.lo 𝓛.hi \ U) ≤ η * 𝓛.vol := by
  let s := legBox 𝓛.lo 𝓛.hi ∩ {u | ¬p u}
  obtain ⟨w, m, k⟩ := exists_isUniform_ge 𝓛.lt (s := s) inter_subset_left
  refine ⟨interior (legBox 𝓛.lo 𝓛.hi) \ closure s, sdiff_subset.trans interior_subset, isOpen_interior.sdiff isClosed_closure,
    fun u k => by_contra fun n => k.2 (subset_closure ⟨interior_subset k.1, n⟩), ?_⟩
  refine le_trans ?_ ((div_le_iff₀ 𝓛.vol_pos).1 (k.trans ((w.prob_mono inter_subset_right).trans (h w m))))
  rw [← measureReal_congr (interior_legBox_ae.diff .rfl)]
  exact measureReal_mono (by simp) (measure_ne_top_of_subset (closure_minimal inter_subset_left isClosed_legBox) volume_legBox_ne)

end Legs.Likely
end RankTwoForms.Heights
