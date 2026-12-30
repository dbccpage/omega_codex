import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation

open MeasureTheory Set

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {D : Pt K → ℝ} {d : ℝ}

theorem IsDivisor.admissible_induction (hD : IsDivisor D) (d0 : 0 < d) {p : (Pt K → ℝ) → Prop}
    (test : ∀ D, IsTestDivisor D → Admissible d D → p D)
    (sup : ∀ D D', IsDivisor D → IsDivisor D' → p D → p D' → p (D ⊔ D'))
    (closed : ∀ D, IsDivisor D → (∀ ε > 0, ∃ D', IsDivisor D' ∧ p D' ∧ ∫ x, |D x - D' x| ≤ ε) → p D) : p D := by
  refine closed D hD fun ε pos => (hD.exists_test_near pos).imp fun F ⟨hF, near⟩ => ⟨hF.isDivisor, ?_, near⟩
  obtain ⟨C, C0, le⟩ := hF.isBump.exists_le
  obtain ⟨r, r0, small⟩ := exists_pos_mul_lt d0 (2 * C)
  suffices ∃ U, MeasurableSet U ∧ tsupport F ⊆ U ∧ p (U.indicator F) by
    obtain ⟨U, -, sub, h⟩ := this
    rwa [indicator_eq_self.2 ((subset_tsupport F).trans sub)] at h
  refine IsCompact.induction_on hF.hasCompactSupport (p := fun s => ∃ U, MeasurableSet U ∧ s ⊆ U ∧ p (U.indicator F))
    ⟨∅, .empty, subset_rfl, by rw [indicator_empty']; exact test 0 .zero (admissible_zero d0)⟩
    (fun _ _ le ⟨U, m, sub, h⟩ => ⟨U, m, le.trans sub, h⟩)
    (fun _ _ ⟨U, m, sub, h⟩ ⟨U', m', sub', h'⟩ => ⟨_, m.union m', union_subset_union sub sub', ?_⟩)
    fun x _ => ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x r0), _, measurableSet_ball, subset_rfl, ?_⟩
  · convert sup _ _ (hF.isDivisor.indicator m) (hF.isDivisor.indicator m') h h'
    ext x
    by_cases a : x ∈ U <;> by_cases b : x ∈ U' <;> simp [a, b, hF.apply_nonneg]
  · have div := hF.isDivisor.indicator (measurableSet_ball (x := x) (ε := r))
    have lives : LivesNear x.u r ((Metric.ball x r).indicator F) := fun y hy =>
      (Pt.abs_u_sub_le y x).trans (Metric.mem_ball.1 (mem_of_indicator_ne_zero hy)).le
    have adm := lives.admissible (d := d) r0.le (fun y => indicator_apply_le' (fun _ => le y) fun _ => C0.le) (by linarith)
    exact closed _ div fun ε pos =>
      (div.exists_admissible_test_near adm pos).imp fun _ ⟨h, adm, near⟩ => ⟨h.isDivisor, test _ h adm, near⟩

end FontaineMazurTheory.Cover
