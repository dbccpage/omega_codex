import Gln.GaussianModel.SteinbergForms.Canonical.Forms.SidesMeetInDivisor
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.ChartComparison

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations RankTwoForms Filter Topology Filling

variable (m W : ℕ) [NeZero m]

theorem numbers (large : m ≤ W) : ∃ s₀, ∀ {C : Bool → Chart (m + 1)} [∀ p, letI := (C p).datum; HasRationals (C p).K] {Q : Rational C} {q : Bool → ℕ} [∀ p, NeZero (q p)] {Z}
    {c : Bool → ℝ}, Q.Spans → Aligned C q → (∀ p k, s₀ ≤ (C p).scale k) → (C true).scale 0 = (C true).scale 1 → Q.Cuts Z → (∀ p, ∃ w s, (C p).Separates (Z p) 1 w s) →
    (∀ p, 0 < c p) → ∀ v ≥ 0, ∀ w ≥ 0, ∀ ε > 0, ∃ U : ℕ, ∃ δ > 0, ∀ {S : Bool → Set Site} (F : ∀ p, (C p).Far (Z p) (S p) (q p) W (c p))
      (b : ∀ p, letI := (C p).datum; (C p).Y.Arrow (S p)), Q.Shadows (fun p => letI := (C p).datum; (b p).form) δ →
      (∀ p, letI := (C p).datum; (b p).source = (C p).div v ∧ (b p).target = (C p).div (v + w) ∧ (C p).Y.Integral ((C p).div w) (b p).form ∧ ((F p).G.image (b p)).defect U ≤ δ) →
        letI x p := letI := (C p).datum; ((F p).G.image (b p)).number (F p).F / (C p).factor (q p); |x true - x false| ≤ ε := by
  refine (slices large).imp fun _ h C _ Q q _ Z c spans aligned big equal cuts apart pos v hv w hw ε e => ?_
  obtain ⟨U, δ, d, h⟩ := h spans aligned big equal cuts apart pos v hv w hw (ε / 3) (by positivity)
  obtain ⟨V, near⟩ := exists_slices (m + 1) W U
  obtain ⟨a, a0, ⟨-, a1⟩, a2⟩ := (Eventually.and (Ioo_mem_nhdsGT d) <| eventually_all.2 fun p => small (f := (· / |(C p).factor (q p)|)) (g := fun _ => ε / 3) (by simpa)).pos
  obtain ⟨t, t0, ⟨-, t1⟩, t2⟩ := (Eventually.and (Ioo_mem_nhdsGT d) <| small (f := (V * ·)) (g := fun _ => a) (by simpa)).pos
  refine ⟨V, t, t0, fun {S} F b shadows k => ?_⟩
  choose source target int defect using k
  obtain ⟨θ, shadow, deep, l⟩ := (shadows.and_eventually <| (eventually_ge_atTop 1).and <| eventually_all.2 fun p => letI := (C p).datum
    near (φ := (F p).G.hom (b p)) (F p).long (ChartWithDepth.ranks_image (τ := ⟨1, le_rfl⟩) ⟨C p⟩ (F p).G (b p) (int p) (source p) (target p)).1
      (t2.trans_le' (mul_le_mul_of_nonneg_left (defect p) V.cast_nonneg))).exists
  replace h := h F b θ deep (fun η z => (shadow η z).imp fun f k => ⟨k.1, k.2.1, k.2.2.1, fun p => (k.2.2.2 p).imp fun u k =>
    ⟨⟨ChartWithDepth.integral_mono (τ := ⟨1, le_rfl⟩) ⟨C p⟩ (a := dg t) (fun _ => t1.le) k.1.1, k.1.2⟩, by grw [← t1, k.2.1], by grw [← t1, k.2.2]⟩⟩)
    fun p => ⟨source p, target p, int p, (le_add_of_nonneg_left (abs_nonneg _)).trans ((l p).trans a1).le⟩
  replace l p := (a2 p).trans_le' <| div_le_div_of_nonneg_right
    ((le_add_of_nonneg_right (div_nonneg (Lifting.Nets.defect_nonneg ..) (by linarith))).trans (l p).le) (abs_nonneg _)
  simp only [← abs_div, sub_div, abs_lt] at l
  rw [abs_le] at h ⊢; constructor <;> linarith [l true, l false]

end SteinbergForms.Canonical.Forms
