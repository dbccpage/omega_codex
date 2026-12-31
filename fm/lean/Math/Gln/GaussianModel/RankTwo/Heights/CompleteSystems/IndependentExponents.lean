import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Independence
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product

namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Set intervalIntegral

theorem integral_le_mul {F G : ℝ → ℝ} {t l : ℝ} (f : Monotone F) (g : Monotone G) (a : ∀ s, F s ∈ Icc 0 1) (b : ∀ s, 0 ≤ G s) (p : 0 ≤ t) (q : t ≤ l)
    (h : ∫ s in 0..l, F s ≤ l - t) : (∫ s in 0..l, F s) + ∫ s in 0..t, G s ≤ ∫ s in 0..l, (1 - (1 - F s) * (1 - G s)) := by
  have iF (x y) : IntervalIntegrable F volume x y := f.intervalIntegrable
  have iG (x y) : IntervalIntegrable G volume x y := g.intervalIntegrable
  have i (x y) : IntervalIntegrable (fun s => 1 - (1 - F s) * (1 - G s)) volume x y := by
    convert ((iF x y).add (iG x y)).sub (f.mul g (fun s => (a s).1) b).intervalIntegrable using 2; simp only [Pi.mul_apply]; ring
  have lo := integral_mono_on p (((iF 0 t).mul_const (1 - G t)).add (iG 0 t)) (i 0 t) fun s m => by nlinarith [g m.2, (a s).1]
  have hi := integral_mono_on q (((iF t l).mul_const (1 - G t)).add (intervalIntegrable_const (c := G t))) (i t l) fun s m => by nlinarith [g m.1, (a s).2]
  rw [integral_add ((iF ..).mul_const _) (iG ..), intervalIntegral.integral_mul_const] at lo
  rw [integral_add ((iF ..).mul_const _) intervalIntegrable_const, intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [← integral_add_adjacent_intervals (iF 0 t) (iF t l)] at h ⊢
  rw [← integral_add_adjacent_intervals (i 0 t) (i t l)]; nlinarith [b t]

variable {K : Lin} [Tensor K] [ValuedField K] {I N Y M : K.Mod Unit} {t l : ℝ}

theorem mul_len_le_len_mul (i : I ≤ N) (y : Y ≤ M) (k : twist l N ≤ I) (p : 0 ≤ t) (q : t ≤ l) (n : 0 < frk N) (m : 0 < frk M)
    (h : len I (twist l N) ≤ frk N * (l - t)) (d : Apart (N.prod I) (M.prod Y)) : frk N * len Y (twist t M) ≤ len (N • Y) (I • M) := by
  have a : I • M ≤ N • M := by gcongr
  have b : N • Y ≤ N • M := by gcongr
  have c : twist l (N • M) ≤ I • M := by rw [← twist_smul]; gcongr
  have e := len_sup_eq (N • Y) (I • M) (twist l (N • M))
  rw [sup_of_le_left c, sup_comm, len_twist_eq_intervalIntegral (s := 0) (by rw [twist_zero]; exact sup_le a b) (p.trans q), ← twist_smul, len_smul_left .., fibreRank_smul ..] at e
  simp only [expProb_min n.ne' m.ne' _ (by within : I ≲ N) (by within : Y ≲ M) d] at e
  rw [len_twist_eq_intervalIntegral (s := 0) (by simpa) (p.trans q)] at e h
  rw [len_twist_eq_intervalIntegral (s := 0) (by simpa) p]
  have := integral_le_mul (monotone_expProb N I) (monotone_expProb M Y) (by simp) (by simp) p q (le_of_mul_le_mul_left h n)
  nlinarith [mul_le_mul_of_nonneg_left this (mul_pos n m).le]

open Filter in
theorem eventually_of_spread {α : Type*} {F : Filter α} {σ c x : α → ℝ} {b v d : ℝ} (range : ∀ᶠ p in F, σ p ∈ Icc 0 l ∧ 0 ≤ c p) (pos : 0 < v)
    (ends : ∀ d > 0, ∃ y > 0, ∀ᶠ p in F, x p ≤ y → b - d ≤ c p + v * σ p)
    (step : ∀ S ∈ F, ∀ η > 0, ∀ᶠ p in F, ∃ q ∈ S, ∃ r ∈ S, c q + c r ≤ 2 * c p + η ∧ σ q + σ r ≤ 2 * σ p + η ∧ σ q + x p ≤ σ p + η) (d0 : 0 < d) :
    ∀ᶠ p in F, b - d ≤ c p + v * σ p := by
  obtain ⟨ε, e0, e⟩ := exists_pos_mul_lt (lt_min (half_pos d0) pos) (l ^ 2 + 4 * l)
  obtain ⟨e₁, e₂⟩ := lt_min_iff.1 e
  obtain ⟨y, y0, hy⟩ := ends _ (half_pos d0)
  obtain ⟨G, G0, hG⟩ : ∃ G > 0, ε * (y / 2) ^ 2 = 2 * G := ⟨ε * (y / 2) ^ 2 / 2, by positivity, by ring⟩
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt (lt_min G0 (half_pos y0)) (1 + v)
  obtain ⟨η₁, η₂⟩ := lt_min_iff.1 hη
  have sq {s} (h : s ∈ Icc 0 l) : ε * s ^ 2 ≤ d / 2 := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 2) e0.le, mul_nonneg (h.1.trans h.2) e0.le]
  have main (n : ℕ) : ∀ᶠ p in F, min (b - d) (n * G - d) ≤ c p + v * σ p - ε * σ p ^ 2 := by
    induction n with
    | zero => exact range.mono fun p h => min_le_of_right_le (by push_cast; linarith [sq h.1, h.2, mul_nonneg pos.le h.1.1])
    | succ n ih =>
      rcases le_total (b - d) (n * G - d) with o | o
      · exact ih.mono fun p h => min_le_of_left_le (by rwa [min_eq_left o] at h)
      rw [min_eq_right o] at ih
      filter_upwards [range, hy, step _ (ih.and range) η η0] with p hp hy ⟨q, ⟨hq, q', _⟩, r, ⟨hr, r', _⟩, hc, hσ, hx⟩
      rcases le_total (x p) y with o | o
      · exact min_le_of_left_le (by linarith [hy o, sq hp.1])
      have gain := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos y0).le (by linarith [mul_pos η0 pos] : y / 2 ≤ σ p - σ q) 2) e0.le
      have lo : 0 ≤ ε * (2 * σ p - σ q + σ r) := mul_nonneg e0.le (by linarith [hp.1.1, r'.1, mul_pos η0 pos])
      have hi : ε * (2 * σ p - σ q + σ r) ≤ ε * (4 * l) := by gcongr; linarith [hp.1.2, q'.1, r'.2, r'.1]
      have mono : 0 ≤ (2 * σ p + η - σ q - σ r) * (v - ε * (2 * σ p - σ q + σ r)) :=
        mul_nonneg (by linarith) (by linarith [mul_nonneg e0.le (sq_nonneg l)])
      exact min_le_of_right_le (by push_cast; linarith [mul_nonneg η0.le lo])
  obtain ⟨n, h⟩ := exists_nat_ge (b / G)
  filter_upwards [main n] with p k
  rw [min_eq_left (by linarith [(div_le_iff₀ G0).1 h])] at k; linarith [mul_nonneg e0.le (sq_nonneg (σ p))]

end RankTwoForms.Heights.Complete
