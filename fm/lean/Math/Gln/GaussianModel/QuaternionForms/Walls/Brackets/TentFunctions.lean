import Gln.GaussianModel.QuaternionForms.Walls.Brackets.ConcaveDifferences

namespace QuaternionForms.Walls.Brackets
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] (H : Set (X → ℝ≥0∞)) [Boxed H]

def Wide (B : Set X) (f : X → ℝ) : Prop := ∃ k, Tented H B k ∧ Tented H B (f + k)

def core (f : X → ℝ) : Set X := {y | f =ᶠ[boxes H y] 0}ᶜ

variable {H} {B U : Set X} {f g : X → ℝ} {x : X}

theorem isClosed_core : IsClosed (core H f) := isRegion_interior.isOpen.isClosed_compl
theorem tsupport_subset_core : tsupport f ⊆ core H f := closure_minimal (fun _ n h => n (mem_of_mem_boxes h :)) isClosed_core

theorem concaveAt_of_tented (a : Tented H B f) (b : B ∈ boxes H x) : ConcaveAt H f x := by
  induction a with
  | conc a => exact ⟨B, b, a⟩
  | add _ _ a b => exact concaveAt_add a b
  | inf _ _ a b => exact concaveAt_inf a b
  | @coord t r R m k =>
    refine concaveAt_smul r.2 ?_
    have c : ConcaveAt H (fun _ => (R : ℝ)) x := affineAt_const.concaveAt
    by_cases e : t x = ⊤
    · exact concaveAt_congr c (((tendsto_coord m k).eventually_const_le (u := (R : ℝ≥0∞)) (by simp [e])).mono fun y h => by simp [h])
    · exact concaveAt_congr (concaveAt_inf (affineAt_coord m k e).concaveAt c)
        (((tendsto_coord m k).eventually_ne e).mono fun y h => ENNReal.toReal_min h ENNReal.coe_ne_top)

theorem Wide.diffAt (a : Wide H B f) (b : B ∈ boxes H x) : DiffAt H f x := a.imp fun _ h => ⟨concaveAt_of_tented h.1 b, concaveAt_of_tented h.2 b⟩
theorem DiffAt.continuousAt : DiffAt H f x → ContinuousAt f x := fun ⟨_, a, b⟩ => by simpa using (continuousAt_of_concave b).sub (continuousAt_of_concave a)
theorem wide (a : Tented H B f) : Wide H B f := ⟨0, .conc (affineOn_const (r := 0)).concOn, by simpa⟩
theorem wide_const (r : ℝ) : Wide H B fun _ => r := wide (.conc affineOn_const.concOn)
theorem Wide.neg : Wide H B f → Wide H B (-f) := fun ⟨_, a, b⟩ => ⟨_, b, by simpa⟩
theorem Wide.add : Wide H B f → Wide H B g → Wide H B (f + g) := fun ⟨k, a, b⟩ ⟨l, c, d⟩ => ⟨_, a.add c, add_add_add_comm f k g l ▸ b.add d⟩
theorem Wide.sub (a : Wide H B f) (b : Wide H B g) : Wide H B (f - g) := a.add b.neg

theorem Wide.inf : Wide H B f → Wide H B g → Wide H B (f ⊓ g) := fun ⟨k, a, b⟩ ⟨l, c, d⟩ =>
  ⟨_, a.add c, by rw [inf_add]; convert (b.add c).inf (d.add a) using 2 <;> abel⟩

theorem Wide.sup (a : Wide H B f) (b : Wide H B g) : Wide H B (f ⊔ g) := by simpa [neg_inf] using (a.neg.inf b.neg).neg

theorem eventually_diff (a : DiffAt H f x) : ∀ᶠ B in (boxes H x).smallSets, ∃ k, PolyhedralLimitOn H k B ∧ PolyhedralLimitOn H (f + k) B :=
  a.elim fun k h => ((concaveAt_iff.1 h.1).and (concaveAt_iff.1 h.2)).mono fun _ h => ⟨k, h⟩

theorem eventually_wide (a : DiffAt H f x) : ∀ᶠ B in (boxes H x).smallSets, Wide H B f := (eventually_diff a).mono fun _ ⟨k, a, b⟩ => ⟨k, .conc a, .conc b⟩

theorem exists_truncation {a : ℝ≥0∞} {N} (n : N ∈ 𝓝 a) : ∃ R : ℝ≥0, ∃ δ > 0, ∀ b : ℝ≥0∞, |(min b R).toReal - (min a R).toReal| < δ → b ∈ N := by
  induction a with
  | top =>
    obtain ⟨r, l, s⟩ := ENNReal.nhds_top_basis.mem_iff.1 n
    lift r to ℝ≥0 using l.ne
    refine ⟨r + 1, 1, one_pos, fun b h => s (mem_Ioi.2 (not_le.1 fun l => ?_))⟩
    have := ENNReal.toReal_mono ENNReal.coe_ne_top ((min_le_left b ↑(r + 1)).trans l)
    simp only [min_top_left, ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_one] at h this
    linarith [abs_lt.1 h]
  | coe a =>
    obtain ⟨δ, p, h⟩ := Metric.eventually_nhds_iff.1
      (((ENNReal.continuous_ofReal.tendsto' a a (by simp)).eventually_mem n).and (eventually_lt_nhds (lt_add_one (a : ℝ))))
    refine ⟨a + 1, δ, p, fun b l => ?_⟩
    rw [min_eq_left (a := (a : ℝ≥0∞)) (by simp)] at l
    have := h l
    rcases le_total b ↑(a + 1) with l | l
    · rw [min_eq_left l, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top l)] at this; exact this.1
    · rw [min_eq_right l] at this; exact (lt_irrefl _ this.2).elim

theorem exists_wide_pos_support_subset (m : U ∈ boxes H x) : ∃ σ, (∀ B, Wide H B σ) ∧ 0 < σ x ∧ ∀ y, 0 < σ y → y ∈ U := by
  let F : Filter X :=
    { sets := {U | ∃ σ, (∀ B, Wide H B σ) ∧ 0 < σ x ∧ ∀ y, 0 < σ y → y ∈ U}
      univ_sets := ⟨_, fun _ => wide_const 1, by simp⟩
      sets_of_superset := fun ⟨σ, a, b, c⟩ s => ⟨σ, a, b, fun y h => s (c y h)⟩
      inter_sets := fun ⟨σ, a, b, c⟩ ⟨τ, a', b', c'⟩ => ⟨σ ⊓ τ, fun B => (a B).inf (a' B), lt_min b b', fun y h => (lt_min_iff.1 h).imp (c y) (c' y)⟩ }
  refine (le_iInf₂ fun t m => le_iInf fun k U ⟨N, n, s⟩ => ?_ : F ≤ boxes H x) m
  obtain ⟨R, δ, p, h⟩ := exists_truncation n
  have w B := (wide (B := B) (.coord 1 R m k)).sub (wide_const (min (t x) R).toReal)
  exact ⟨_, fun B => (wide_const δ).sub ((w B).sup (w B).neg), by simpa, fun y l => s (h _ (by simpa [abs_sub_lt_iff] using l))⟩

theorem cut_induction (a : ∀ x, DiffAt H f x) (k : IsCompact (core H f)) (P : (X → ℝ) → Prop) (zero : P 0)
    (add : ∀ F G, (∀ x, DiffAt H F x) → (∀ x, DiffAt H G x) → core H F ⊆ core H f → core H G ⊆ core H f → P F → P G → P (F + G))
    (loc : ∀ x ∈ core H f, ∀ᶠ B in (boxes H x).smallSets, B ∈ boxes H x →
      ∃ K ∈ boxes H x, ∀ F, (∀ x, DiffAt H F x) → Wide H B F → core H F ⊆ core H f → core H F ⊆ K → P F) : P f := by
  let c (σ : X → ℝ) := f ⊓ σ ⊔ -σ
  let A (σ : X → ℝ) := 0 ≤ σ ∧ ∀ B, Wide H B σ
  have A₀ : A 0 := ⟨le_rfl, fun _ => wide_const 0⟩
  have A₁ {σ τ} (s : A σ) (t : A τ) : A (σ + τ) := ⟨add_nonneg s.1 t.1, fun B => (s.2 B).add (t.2 B)⟩
  have w {σ B} (s : A σ) (b : Wide H B f) : Wide H B (c σ) := (b.inf (s.2 B)).sup (s.2 B).neg
  have d {σ} (s : A σ) x : DiffAt H (c σ) x := (exists_compact (eventually_wide (a x))).elim fun B h => (w s h.2.2).diffAt h.1
  have z {σ y} (s : A σ) (e : f =ᶠ[boxes H y] 0) : c σ =ᶠ[boxes H y] 0 := e.mono fun y e => by simp [c, e, show 0 ≤ σ y from s.1 y]
  obtain ⟨σ, s, l, h⟩ : ∃ σ, A σ ∧ (∀ y ∈ core H f, |f y| ≤ σ y) ∧ ∀ τ, A τ → P (c τ) → P (c (τ + σ)) := by
    refine k.induction_on (p := fun T => ∃ σ, A σ ∧ (∀ y ∈ T, |f y| ≤ σ y) ∧ ∀ τ, A τ → P (c τ) → P (c (τ + σ))) ⟨0, A₀, by simp⟩
      (fun _ _ u ⟨σ, s, l, h⟩ => ⟨σ, s, fun y m => l y (u m), h⟩) (fun _ _ ⟨σ, s, l, h⟩ ⟨σ', s', l', h'⟩ => ⟨_, A₁ s s',
        fun y m => m.elim (fun m => le_add_of_le_of_nonneg (l y m) (s'.1 y)) fun m => le_add_of_nonneg_of_le (s.1 y) (l' y m),
        fun τ t p => add_assoc τ σ σ' ▸ h' _ (A₁ t s) (h τ t p)⟩) fun x hx => ?_
    obtain ⟨B, b, -, W, h⟩ := exists_compact ((eventually_wide (a x)).and (loc x hx))
    obtain ⟨U, u, h⟩ := h b
    obtain ⟨K, m, u, -, r⟩ := exists_box u
    obtain ⟨σ, s, p, v⟩ := exists_wide_pos_support_subset m
    obtain ⟨n, l⟩ := exists_lt_nsmul p |f x|
    have s : A (n • (σ ⊔ 0)) := n.rec (by simpa) fun n h => succ_nsmul (σ ⊔ 0) n ▸ A₁ h ⟨le_sup_right, fun B => (s B).sup (wide_const 0)⟩
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((a x).continuousAt.abs.eventually_lt ((s.2 _).diffAt univ_mem).continuousAt (by simpa [p.le] using l)),
      _, s, fun _ h => le_of_lt h, fun τ t p => ?_⟩
    have D y : DiffAt H (c (τ + n • (σ ⊔ 0)) - c τ) y := (d (A₁ t s) y).add (d t y).neg
    have Z : core H (c (τ + n • (σ ⊔ 0)) - c τ) ⊆ core H f := compl_subset_compl.2 fun y e => ((z (A₁ t s) e).sub (z t e)).trans (by simp)
    rw [← add_sub_cancel (c τ) (c (τ + _))]
    refine add _ _ (d t) D (compl_subset_compl.2 fun _ => z t) Z p (h _ D ((w (A₁ t s) W).sub (w t W)) Z (.trans (compl_subset_comm.2 fun y m => ?_) u))
    exact eventually_of_mem (r y m) fun y m => by simp [c, not_lt.1 (mt (v y) m)]
  convert h 0 A₀ (by simpa [c])
  ext y
  have := abs_le.1 ((em (y ∈ core H f)).elim (l y) fun m => by simpa [image_eq_zero_of_notMem_tsupport (mt (tsupport_subset_core ·) m)] using s.1 y)
  simp [c, this]

end QuaternionForms.Walls.Brackets
