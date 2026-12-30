import Mathlib

namespace RankTwoForms.Arithmetic.Sampling
open Filter Topology MeasureTheory Set Metric
open scoped RealInnerProductSpace

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_samples {V : α → E} {q : α → ℝ} {Λ M : ℝ} (pos : 0 < M) (bdd : ∀ a, ‖V a‖ ≤ Λ) (h : ∀ w, ‖w‖ ≤ 1 → ∃ a, ⟪w, V a⟫ ≤ q a) (K : ℕ) :
    ∃ a : Fin K → α, ‖∑ k, V (a k)‖ ≤ M + ∑ k, (q (a k) + Λ ^ 2 / (2 * M)) := by
  suffices ∃ a : Fin K → α, √(M ^ 2 + ‖∑ k, V (a k)‖ ^ 2) ≤ M + ∑ k, (q (a k) + Λ ^ 2 / (2 * M)) from
    this.imp fun _ => (Real.le_sqrt_of_sq_le (by simp [sq_nonneg])).trans
  induction K with
  | zero => exact ⟨![], by simp [pos.le]⟩
  | succ K ih =>
    obtain ⟨a, ih⟩ := ih
    set S := ∑ k, V (a k)
    have sq := Real.sq_sqrt (x := M ^ 2 + ‖S‖ ^ 2) (by positivity)
    set R := √(M ^ 2 + ‖S‖ ^ 2)
    have le : M ≤ R := Real.le_sqrt_of_sq_le (by simp)
    have p := pos.trans_le le
    obtain ⟨c, h⟩ := h (R⁻¹ • S) (by
      rw [norm_smul_of_nonneg (by positivity)]; exact inv_mul_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by simp [sq_nonneg])) p.le)
    rw [real_inner_smul_left, inv_mul_le_iff₀ p, real_inner_comm] at h
    refine ⟨Fin.cons c a, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have : ‖V c‖ ^ 2 ≤ 2 * R * (Λ ^ 2 / (2 * M)) := by grw [← le, bdd c, mul_div_cancel₀ _ (by positivity)]
    refine le_of_mul_le_mul_left ?_ p
    linarith [Real.sq_sqrt (x := M ^ 2 + ‖V c + S‖ ^ 2) (by positivity), norm_add_sq_real (V c) S, sq_nonneg (√(M ^ 2 + ‖V c + S‖ ^ 2) - R),
      mul_le_mul_of_nonneg_left ih p.le]

theorem exists_factor {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {F : G → E} (c : Continuous F)
    (one : ∀ g, ‖F g‖ ≤ 1) {ε : ℝ} (pos : 0 < ε) : ∃ V ∈ 𝓝 (1 : G), ∀ {H : Type} [Group H] [MetricSpace H] (π : G →ₜ* H),
      (∀ g, π g = 1 → g ∈ V) → ∃ F' : C(H, E), (∀ y, ‖F' y‖ ≤ 1) ∧ ∀ g, dist (F' (π g)) (F g) ≤ ε := by
  refine ⟨_, isCompact_univ.eventually_forall_of_forall_eventually (P := fun k g => dist (F (k * g)) (F g) < ε) fun g _ =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa), fun π small => ?_⟩
  obtain ⟨F', h⟩ := exists_continuous_forall_mem_convex_of_local_const (t := fun y => closedBall 0 1 ∩ ⋂ (g) (_ : π g = y), closedBall (F g) ε)
    (fun _ => (convex_closedBall ..).inter (convex_iInter₂ fun _ _ => convex_closedBall ..)) (fun y => by
      by_cases m : y ∈ range π; swap
      · exact ⟨0, eventually_of_mem ((isCompact_range (map_continuous π)).isClosed.compl_mem_nhds m) fun _ n => ⟨by simp, mem_iInter₂.2 fun g e => (n ⟨g, e⟩).elim⟩⟩
      obtain ⟨a, rfl⟩ := m
      use F a
      have k : IsClosed {g | ε ≤ dist (F a) (F g)} := isClosed_le continuous_const (by fun_prop)
      filter_upwards [(k.isCompact.image (map_continuous π)).isClosed.compl_mem_nhds (x := π a) fun ⟨g, m, e⟩ =>
        (small (a * g⁻¹) (by simp [e]) g trivial).not_ge (by simpa using m)] with y h
      exact ⟨by simp [one], mem_iInter₂.2 fun g e => mem_closedBall.2 (le_of_not_ge fun l => h ⟨g, l, e⟩)⟩)
  exact ⟨F', fun y => by simpa using (h y).1, fun g => mem_iInter₂.1 (h _).2 g rfl⟩

theorem measure_eventually_le [MeasurableSpace α] {μ : Measure α} {P : ℕ → α → Prop} {ε} (h : ∀ᶠ n in atTop, μ {a | P n a} ≤ ε) :
    μ {a | ∀ᶠ n in atTop, P n a} ≤ ε := by
  simp only [eventually_atTop, ofPred_exists]
  rw [Monotone.measure_iUnion (s := fun m => {a | ∀ n, m ≤ n → P n a}) fun _ _ l _ h n k => h n (l.trans k)]
  exact iSup_le fun m => let ⟨n, h, l⟩ := (h.and (eventually_ge_atTop m)).exists; le_trans (measure_mono fun _ k => k n l) h

end RankTwoForms.Arithmetic.Sampling
