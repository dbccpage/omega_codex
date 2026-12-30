import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Tower.RandomDivisor
import Gln.GaussianModel.SteinbergRankThree.Frames.Conjugates

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Pads

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}

theorem _root_.SteinbergRankThree.Pads.thin_halves {p : Profile G → Prop} (h : ∀ᶠ α in thin G, p α) : ∀ᶠ α in thin G, ∀ j : ℕ, p ((2 ^ j : ℝ)⁻¹ • α) := by
  obtain ⟨V, m, δ, d, h⟩ := eventually_thin.1 h
  refine eventually_thin.2 ⟨V, m, δ, d, fun α z s l j => h _ ?_ (fun g n => s fun e => n (by simp [e])) fun g => ?_⟩
  · rw [← Divisor.peak_pos] at z ⊢; simpa
  · simpa using (mul_le_of_le_one_left (α.nonneg g) (inv_le_one_of_one_le₀ (one_le_pow₀ (n := j) one_le_two))).trans (l g)

theorem Corrects.has_tower (k : v.Corrects) : ∃ ε₀ > 0, ∃ K : ℕ, ∀ᶠ γ : Profile G in Maass.thin G, ∀ ε > 0, ∀ᶠ r : ℕ in atTop,
    ∀ᶠ β : Profile G in Maass.thin G, ∀ {c : ℝ} {Z : ℝ → Sys Ω} {Y}, 0 < c → (∀ w > 0, v.Has ε₀ (w * c) ((w * c) • γ) (Z w)) →
      v.Has (ε / 4) (c * r) (c • β) Y → ∀ J, v.Has ε (c * (2 ^ J * r / 2)) (c • β) (Pads.tower Z (2 ^ J) (range (J + 1)) (K • (.C r + .X)) * Y) := by
  obtain ⟨ε₁, p₁, a, p, power⟩ := k.power
  obtain ⟨ε₂, p₂, r₀, step⟩ := k.step
  obtain ⟨K, large⟩ := exists_nat_ge (max 1 (1 / a))
  rw [max_le_iff, div_le_iff₀ p] at large
  refine ⟨_, lt_min p₁ p₂, K, ?_⟩
  filter_upwards [power, step] with γ power step ε e
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (power (ε / 4) (by positivity)), eventually_gt_atTop r₀,
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).eventually_le_const (show 0 < ε / 8 by positivity)]
    with r power big small
  filter_upwards [power, thin_halves step, (tendsto_peak_thin.const_mul S.bound).eventually_le_const (show S.bound * 0 < 2⁻¹ by simp)]
    with β power step low c Z Y q z y J
  have narrow {ε w X J} {n : ℕ} (l : r ≤ n) (h : v.Has ε w (c • β) X) : c * (2 ^ J * n / 2) ≤ w → v.Has ε (c * (2 ^ (J : ℕ) * n / 2)) (c • β) X := by
    have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (by omega)
    refine h.narrow k (by positivity) ?_
    grw [Divisor.peak_smul, max_eq_left q.le, mul_left_comm, low, ← n1, ← one_le_pow₀ (n := J) one_le_two]; simp
  suffices ∀ n ≥ r, v.Has (ε / 2 + 4 * 2⁻¹ ^ n) (c * (2 ^ J * n / 2)) (c • β) (Pads.tower Z (2 ^ J) (range (J + 1)) (K • (.C n + .X)) * Y) from
    (this r le_rfl).mono (by linarith)
  induction J with
  | zero =>
    intro n l
    have := narrow (J := 0) l (power (K * n) q (by simpa using (z 1 one_pos).mono (min_le_left ..)) y (by push_cast; grw [← large.1, l, one_mul]))
      (by gcongr; push_cast; nlinarith [n.cast_nonneg (α := ℝ)])
    simpa [Pads.tower] using this.mono (δ := ε / 2 + 4 * 2⁻¹ ^ n) (le_add_of_le_of_nonneg (by linarith) (by positivity))
  | succ J ih =>
    intro n l
    have z := z (2 ^ (J + 1)) (by positivity)
    have same : (2 ^ (J + 1) * c) • (2 ^ (J + 1) : ℝ)⁻¹ • β = c • β := by ext; simp [q.le, show 0 ≤ 2 ^ (J + 1) * c by positivity]; field_simp
    have : 0 ≤ c * 2 ^ J := by positivity
    have n0 := n.cast_nonneg (α := ℝ)
    have h := step (J + 1) n (by omega) (by positivity) (by push_cast; rw [pow_succ]; nlinarith) (z.mono (min_le_right ..)) (same ▸ ih (n + 1) (by omega))
    rw [same] at h
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.one_le_cast.1 large.1)
    convert (narrow (J := J + 1) l h (by push_cast; nlinarith)).mul_left (z.over.pow (K * n)) using 1
    · ring
    · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← add_one_mul, Pads.tower, prod_range_succ', mul_comm (∏ _ ∈ _, _)]
      simp [Pads.tower, pow_succ (2 : ℝ), mul_div_mul_right]; ring_nf

end SteinbergRankThree.Surface.Var
