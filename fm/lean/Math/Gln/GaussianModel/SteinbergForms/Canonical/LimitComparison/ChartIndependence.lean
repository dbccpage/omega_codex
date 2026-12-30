import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.RationalApproximation
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.Main

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations RankTwoForms Filter Topology Filling

def Chart.Presents {n : ℕ} [NeZero n] (C : Chart n) (Z : C.Pt → Bool) (q W : ℕ) (c : ℝ) (v w : Fin 2 → ℝ) (l k : Filter ℕ) (A : ℕ → C.Pt → C.K.Sub Unit) (x : ℕ × ℕ → ℝ) : Prop :=
  letI := C.datum; ∀ U, ∀ δ > 0, ∀ ε > 0, ∀ᶠ i in l, ∃ (S : _) (F : C.Far Z S q W c) (b : C.Y.Arrow S) (u : _),
    (b.source = C.div v ∧ b.target = C.div (v + w) ∧ C.Y.Integral (C.div w) b.form ∧ (F.G.image b).defect U ≤ δ) ∧
      (C.Y.CutsOut (A i) (δ / 9) u b.form ∧ C.IsForm (fun _ => δ) u) ∧ ∀ᶠ j in k, |x (i, j) - (F.G.image b).number F.F| ≤ ε

theorem ChartLimitComparison.tendsto_numbers (m W : ℕ) [NeZero m] (large : m ≤ W) : ∃ s₀, ∀ {C : Bool → Chart (m + 1)} [∀ p, letI := (C p).datum; HasRationals (C p).K] {Q : Common C} [Q.Full]
    {q : Bool → ℕ} [∀ p, NeZero (q p)] {Z} {c : Bool → ℝ}, Q.rational.Spans → Aligned C q → (∀ p k, s₀ ≤ (C p).scale k) → (C true).scale 0 = (C true).scale 1 → Q.rational.Cuts Z →
      (∀ p, ∃ w s, (C p).Separates (Z p) 1 w s) → (∀ p, 0 < c p) → ∀ v ≥ 0, ∀ w ≥ 0, ∀ {l k} {A : ℕ → Family C Unit} {x : Bool → _},
        (∀ i, Q.Mem (A i) ∧ ∃ r ∈ Set.Icc 0 1, ∀ p y, rk (A i p y) = r) → (∀ p, (C p).Presents (Z p) (q p) W (c p) v w l k (A · p) (x p)) →
          Tendsto (fun j => x true j / (C true).factor (q true) - x false j / (C false).factor (q false)) (l.curry k) (𝓝 0) := by
  refine (Forms.numbers m W large).imp fun _ h C _ Q _ q _ Z c spans aligned big eq cuts sep pos v pv w pw l k A x mem pres => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  obtain ⟨U, η, pη, h⟩ := h spans aligned big eq cuts sep pos v pv w pw (ε / 3) (by positivity)
  obtain ⟨δ, pδ, small⟩ := ((eventually_all.2 fun p =>
    ((tendsto_id (x := 𝓝 0)).div_const |(C p).factor (q p)|).eventually_le_const (u := ε / 3) (by simpa))).exists_gt
  refine eventually_curry_iff.2 ((eventually_all.2 (pres · U η pη δ pδ)).mono fun i H => ?_)
  choose S F b u reg cut near using H
  obtain ⟨mem, r, unit, rank⟩ := mem i
  replace h := h F b (shadows (u := u) mem rank unit (div_pos pη (by norm_num : (0 : ℝ) < 9)) (by linarith) fun p => letI := (C p).datum
    ⟨(cut p).1, (cut p).2, _, (b p).mem⟩) reg
  filter_upwards [eventually_all.2 near] with j near
  have this (p) := (div_le_div_of_nonneg_right (near p) (abs_nonneg _)).trans (small p)
  simp only [← abs_div, sub_div, abs_le] at this h
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]; constructor <;> linarith [this true, this false]

end SteinbergForms.Canonical
