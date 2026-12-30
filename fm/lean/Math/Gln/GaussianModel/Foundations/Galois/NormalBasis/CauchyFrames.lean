import Gln.GaussianModel.Foundations.Galois.NormalBasis.Refinement

noncomputable section
namespace GaussianFoundations.Galois.Action
open Lin.Sub Filter Topology Set Metric MeasureTheory Galois.Normal
variable {L : Lin} [Tensor L] [Complete L] {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] [MeasurableSpace G] [BorelSpace G] {ρ : Action G L}

theorem exists_events (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (f : ρ.Faithful) (r : ρ.fixed.Rich) :
    ∃ E : Set G → L.Sub Unit, ∀ V, Cell μ V →
      rk (E V) = μ.real V ∧ (∀ V', Cell μ V' → E (V ∪ V') = E V ⊔ E V') ∧ ∀ g, ρ g (E V) = E ((· * g⁻¹) ⁻¹' V) := by
  obtain ⟨ε, p, half, lim⟩ : ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n, ε n = 2 * ε (n + 1)) ∧ Tendsto ε atTop (𝓝 0) :=
    ⟨(2⁻¹ ^ ·), fun _ => by positivity, fun _ => by ring, tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num)⟩
  obtain ⟨P, fr, step⟩ : ∃ P : ℕ → L.Sub Unit, (∀ n, ρ.IsFrame μ (ε n) (P n)) ∧
      ∀ n V, exc (ρ.span V (P (n + 1))) (ρ.span (cthickening (ε n) V) (P n)) ≤ 3 * ε n := by
    choose! next fr e using fun n P (h : ρ.IsFrame μ (ε n) P) => h.refine f r (p (n + 1)) (by linarith [p n, half n])
    obtain ⟨P₀, h⟩ := f.exists_frame μ r (p 0)
    have k n : ρ.IsFrame μ (ε n) (Nat.rec P₀ next n) := by induction n; exacts [h, fr _ _ ‹_›]
    exact ⟨_, k, fun n => e n _ (k n)⟩
  have far k : ∀ n V, exc (ρ.span V (P (n + k))) (ρ.span (cthickening (2 * ε n) V) (P n)) ≤ 6 * ε n := by
    induction k with intro n V
    | zero => exact (excess_eq_zero₂.2 (ρ.span_mono (self_subset_cthickening V) le_rfl)).trans_le (by linarith [p n])
    | succ k ih =>
      have a := ih (n + 1) V
      have b := (excess_mono₃ le_rfl (ρ.span_mono (cthickening_cthickening_subset (p n).le (p n).le V) le_rfl)).trans (step n _)
      rw [← half, add_right_comm] at a; rw [← two_mul] at b
      exact ((excess_triangle₄ ..).trans (add_le_add a b)).trans (by linarith [half n])
  have up {V} (c : Cell μ V) (a : ℝ) : Tendsto (fun n => μ.real (cthickening (a * ε n) V) + ε n) atTop (𝓝 (μ.real V)) := by
    simpa using (c.tendsto.comp (by simpa using lim.const_mul a)).add lim
  have rank {V} (c : Cell μ V) : Tendsto (fun n => rk (ρ.span V (P n))) atTop (𝓝 (μ.real V)) := by
    have lo := (lim.const_sub 1).sub (up c.compl 1)
    rw [probReal_compl_eq_one_sub c.1, sub_zero, sub_sub_cancel] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo (up c 1) (fun n => ?_) fun n => by simpa using (fr n).small V
    have := rk_sup_le (ρ.span V (P n)) (ρ.span Vᶜ (P n))
    rw [← span_union, union_compl_self] at this
    simp only [one_mul]; linarith [(fr n).large, (fr n).small Vᶜ]
  have cauchy V (c : Cell μ V) : CauchySeq fun n => ρ.span V (P n) := Metric.cauchySeq_iff.2 fun η q => by
    obtain ⟨n, l⟩ := (((up c 3).add (lim.const_mul 12)).eventually_lt_const (u := μ.real V + η / 2) (by simpa)).exists
    obtain ⟨N, h⟩ := eventually_atTop.1 ((((rank c).add_const _).eventually_const_lt l).and (eventually_ge_atTop n))
    have near m (le : N ≤ m) : dist (ρ.span V (P m)) (ρ.span (cthickening (2 * ε n) V) (P n)) < η / 2 := by
      obtain ⟨k, rfl⟩ := exists_add_of_le (h m le).2
      have := measureReal_mono (μ := μ) (cthickening_cthickening_subset (p n).le (mul_pos two_pos (p n)).le V)
      rw [show ε n + 2 * ε n = 3 * ε n by ring] at this
      rw [dist_eq_two_mul_excess]; linarith [far k n V, (h _ le).1, (fr n).small (cthickening (2 * ε n) V)]
    exact ⟨N, fun a ha b hb => (dist_triangle_right ..).trans_lt ((add_lt_add (near a ha) (near b hb)).trans_eq (add_halves η))⟩
  choose! E t using fun V c => cauchySeq_tendsto_of_complete (cauchy V c)
  exact ⟨E, fun V c => ⟨tendsto_nhds_unique ((continuous_rk.tendsto _).comp (t V c)) (rank c),
    fun V' c' => tendsto_nhds_unique ((t _ (c.union c')).congr fun _ => ρ.span_union) ((t V c).sup_nhds (t V' c')),
    fun g => tendsto_nhds_unique ((((ρ g).continuous.tendsto _).comp (t V c)).congr fun _ => ρ.apply_span) (t _ (c.mul g⁻¹))⟩⟩

end GaussianFoundations.Galois.Action
