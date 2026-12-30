import Gln.Reciprocity.FontaineMazur.Cover.Square.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {F D : Pt K → ℝ} {d ε θ r : ℝ}

namespace Square

theorem exists_below (hF : IsBump F) (pos : 0 < ε) :
    ∃ F', IsBump F' ∧ F' ≤ F ∧ deg F - ε ≤ deg F' ∧ ∃ η > 0, ∀ x, 0 < F' x → F' x + η ≤ F x := by
  have ind := isDivisor_indicator (isClosed_tsupport F).measurableSet hF.hasCompactSupport.isBounded
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (deg ((tsupport F).indicator 1))
  have le : (fun x => max (F x - η) 0) ≤ F := fun x => max_le (by linarith) (hF.nonneg x)
  have bump : IsBump fun x => max (F x - η) 0 := hF.of_le ((hF.continuous.sub continuous_const).max continuous_const) (fun _ => le_max_right ..) le
  refine ⟨_, bump, le, ?_, η, hη, fun x hx => by grind⟩
  have := hF.isDivisor.deg_mono (bump.isDivisor.add (ind.smul hη.le)) fun x => by
    by_cases hx : x ∈ tsupport F
    · simpa [hx] using sub_le_iff_le_add.1 (le_max_left (F x - η) 0)
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  rw [bump.isDivisor.deg_add (ind.smul hη.le), deg_smul] at this
  linarith

variable (K) in
theorem exists_part (pos : 0 < θ) (hr : 0 ≤ r) : ∃ (n : ℕ) (ψ : Pt K → ℝ), IsBump ψ ∧ n * deg ψ = r ∧
    (∀ y, ψ y ≤ θ) ∧ ∀ y, ψ y ≠ 0 → dist y 1 ≤ θ := by
  let χ (y : Pt K) := max (θ - dist y 1) 0
  have near (y) (h : χ y ≠ 0) : dist y 1 ≤ θ := by grind
  have bump : IsBump χ := ⟨fun _ => le_max_right .., by fun_prop,
    .of_support_subset_isCompact (isCompact_closedBall 1 θ) near⟩
  have hχ := bump.deg_pos (x := 1) (by simp [χ, pos])
  obtain ⟨n, hn⟩ := exists_nat_gt (r / deg χ)
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  refine ⟨n, (r / deg χ / n) • χ, bump.smul (by positivity), by rw [deg_smul]; field_simp, fun y => ?_,
    fun y h => near y (right_ne_zero_of_mul h)⟩
  exact (mul_le_of_le_one_left (bump.nonneg y) ((div_le_one n0).2 hn.le)).trans
    (max_le (sub_le_self _ dist_nonneg) pos.le)

theorem induction_admissible (hD : IsBump D) (pos : 0 < d) {p : (Pt K → ℝ) → Prop}
    (small : ∀ A, IsDivisor A → A ≤ D → Admissible d A → p A)
    (sup : ∀ A B, IsDivisor A → IsDivisor B → p A → p B → p (A ⊔ B)) : p D := by
  obtain ⟨C, -, le⟩ := hD.exists_le
  obtain ⟨R, hR, lt⟩ := exists_pos_mul_lt pos (2 * C)
  obtain ⟨A, hA, le, hp, ge⟩ : ∃ A, IsDivisor A ∧ A ≤ D ∧ p A ∧ ∀ x ∈ tsupport D, D x ≤ A x := by
    refine IsCompact.induction_on hD.hasCompactSupport (p := fun s => ∃ A, IsDivisor A ∧ A ≤ D ∧ p A ∧ ∀ x ∈ s, D x ≤ A x)
      ⟨0, .zero, hD.nonneg, small 0 .zero hD.nonneg (admissible_zero pos), by simp⟩
      (fun s t sub ⟨A, a, b, c, e⟩ => ⟨A, a, b, c, fun x hx => e x (sub hx)⟩)
      (fun s t ⟨A, a, b, c, e⟩ ⟨B, a', b', c', e'⟩ => ⟨A ⊔ B, a.sup a', sup_le b b', sup A B a a' c c',
        fun x hx => le_sup_iff.2 (hx.imp (e x) (e' x))⟩) fun x _ => ?_
    have div := hD.isDivisor.indicator (measurableSet_closedBall (x := x) (ε := R))
    have le' : (Metric.closedBall x R).indicator D ≤ D := indicator_le_self' fun y _ => hD.nonneg y
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hR), _, div, le', small _ div le' ?_,
      fun y hy => (indicator_of_mem hy D).ge⟩
    exact LivesNear.admissible (u := x.u) (fun y hy => (Pt.abs_u_sub_le y x).trans
      (Metric.mem_closedBall.1 (mem_of_indicator_ne_zero hy))) hR.le (fun y => (le' y).trans (le y)) (by linarith)
  refine le.antisymm (fun x => ?_) ▸ hp
  by_cases hx : x ∈ tsupport D
  · exact ge x hx
  · exact (image_eq_zero_of_notMem_tsupport hx).trans_le (hA.nonneg x)

end Square

theorem IsBump.exists_fits (hF : IsBump F) (pos : 0 < ε) : ∃ F', IsBump F' ∧ F' ≤ F ∧ deg F - ε ≤ deg F' ∧
    ∃ θ > 0, ∀ x (ψ : Pt K → ℝ), (∀ y, ψ y ≤ θ) → (∀ y, ψ y ≠ 0 → dist y x ≤ θ) → Fits F ψ (left x F') := by
  obtain ⟨F', bump, le, near, η, hη, room⟩ := Square.exists_below hF pos
  obtain ⟨θ, hθ, cont⟩ := Metric.uniformContinuous_iff_le.1 hF.uniformContinuous (η / 2) (by positivity)
  obtain ⟨R, -, lives⟩ := bump.exists_livesNear
  refine ⟨F', bump, le, near, min θ (η / 2 / exp (θ + R)), by positivity, fun x ψ low close a b ha hb => ?_⟩
  have close := (close a ha.ne').trans (min_le_left ..)
  have h₁ := cont (a := a⁻¹ * b) (b := x⁻¹ * b) (by simpa using close)
  have h₂ : a.freq ≤ exp (θ + R) * b.freq := by
    have := (abs_le.1 (lives _ hb.ne')).1
    simp only [Pt.mul_u, Pt.inv_u] at this
    rw [Pt.freq, Pt.freq, ← exp_add, exp_le_exp]
    linarith [le_of_abs_le (Pt.abs_u_sub_le a x)]
  calc _ ≤ exp (θ + R) * b.freq * (η / 2 / exp (θ + R)) + b.freq * left x F' b := by
        gcongr; exact (low a).trans (min_le_right ..)
    _ = b.freq * (η / 2 + F' (x⁻¹ * b)) := by rw [left_apply]; field_simp
    _ ≤ _ := by gcongr; linarith [room _ hb, (abs_le.1 ((Real.dist_eq ..).symm.trans_le h₁)).1]

end FontaineMazurTheory.Cover
