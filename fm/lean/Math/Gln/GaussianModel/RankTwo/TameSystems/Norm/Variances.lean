import Gln.GaussianModel.RankTwo.TameSystems.Norm.Defs
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Moments

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Norms
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y : ∀ n, Sys (Ω n)} {N A A' : ∀ n, (Ω n).Sub Unit} {a : Fin 2 → ℝ} {i : Fin 2} {b c q r u v w ε : ℝ}

theorem SquaresLe.of_le {f} (h : SquaresLe f v) (l : v ≤ w) : SquaresLe f w := fun R p => (h R p).trans l

theorem Rational.isTail_sum (x : 𝓕.Rational X) (s) : IsTail fun u => ∑ i, 𝓕.sideTail s X i u := by simpa using (x.isTail s 0).add (x.isTail s 1)

theorem Rational.isTail_tail (x : 𝓕.Rational X) : IsTail (𝓕.tail X) := ⟨x.tail_nonneg, x.over.tail_anti⟩

theorem Rational.squaresLe_iff (x : 𝓕.Rational X) (s) :
    SquaresLe (fun u => ∑ i, 𝓕.sideTail s X i u) q ↔ ∃ p : Fin 2 → ℝ, (∀ i, Norms.Above (𝓕.sideTail s X i) 0 (p i)) ∧ p 0 + p 1 ≤ q := by
  simp only [Fin.sum_univ_two]
  refine ⟨fun h => ?_, fun ⟨p, h, l⟩ => ((x.isTail s 0).add (x.isTail s 1)).squaresLe_iff.2 (((h 0).add (h 1)).mono l)⟩
  obtain ⟨p, h⟩ := (x.isTail s 0).split (x.isTail s 1) h
  exact ⟨![p, q - p], by simpa using h, by simp⟩

theorem UpperLe.split (x : 𝓕.UpperLe X b) : ∃ p : Fin 2 → ℝ, (∀ i, Norms.Above (𝓕.upper X i) 0 (p i)) ∧ p 0 + p 1 ≤ b ^ 2 := (x.1.squaresLe_iff true).1 x.le
theorem LowerLe.split (x : 𝓕.LowerLe X b) : ∃ p : Fin 2 → ℝ, (∀ i, Norms.Above (𝓕.lower X i) 0 (p i)) ∧ p 0 + p 1 ≤ b ^ 2 := (x.1.squaresLe_iff false).1 x.le

theorem Spread.split (x : 𝓕.Spread X w) : ∃ p : Fin 2 → ℝ, (∀ i, Norms.Above (𝓕.upper X i) 0 (𝓕.deg X i ^ 2 + p i)) ∧ p 0 + p 1 ≤ w := by
  obtain ⟨p, h, l⟩ := (x.1.squaresLe_iff true).1 x.le
  exact ⟨fun i => p i - 𝓕.deg X i ^ 2, fun i => by simpa using h i, by rw [Fin.sum_univ_two] at l; linarith⟩

theorem Rational.above_deg (x : 𝓕.Rational X) (h : Norms.Above (𝓕.upper X i) 0 q) (l : 2 * 𝓕.deg X i ≤ r) :
    Norms.Above (𝓕.upper X i) r (4 / 3 * (q - 𝓕.deg X i ^ 2)) := by
  have p := 𝓕.deg_nonneg X i
  exact (x.moments h r (4 / 3) (-8 / 3 * 𝓕.deg X i) (4 / 3 * 𝓕.deg X i ^ 2) (by linarith) (by norm_num) (fun s => by linarith [sq_nonneg (s - 𝓕.deg X i)])
    fun s => by nlinarith [sq_nonneg (s - 4 * 𝓕.deg X i)]).mono (by linarith)

theorem Rational.deg_sq_le (x : 𝓕.Rational X) (h : Norms.Above (𝓕.upper X i) 0 q) : 𝓕.deg X i ^ 2 ≤ q := by
  have p := mul_nonneg zero_le_two (𝓕.deg_nonneg X i)
  have := x.above_deg h le_rfl 1 one_pos 0
  rw [riemannLowerSum, Finset.sum_range_zero] at this
  linarith [mul_nonneg p (x.upper_nonneg i p)]

theorem Rational.normLe (x : 𝓕.Rational X) (p : 0 ≤ b) (h : SquaresLe (𝓕.tail X) (b ^ 2)) : 𝓕.NormLe X b :=
  have k := fun s => (x.isTail_sum s).squaresLe_iff.2 ((x.isTail_tail.squaresLe_iff.1 h).of_le le_rfl fun _ p => Finset.sum_le_sum fun i _ => x.sideTail_le_sub s i p)
  ⟨x, p, k true, k false⟩

theorem NormLe.squaresLe_tail (x : 𝓕.NormLe X b) : SquaresLe (𝓕.tail X) (2 * b ^ 2) := x.1.isTail_tail.squaresLe_iff.2 <|
  ((((x.1.isTail_sum true).squaresLe_iff.1 x.upper).add ((x.1.isTail_sum false).squaresLe_iff.1 x.lower)).mono (two_mul _).ge).of_le le_rfl fun _ p =>
    (Finset.sum_le_sum fun i _ => x.1.sub_le_upper_add_lower i p).trans_eq Finset.sum_add_distrib

theorem NormLe.mul_tail_le (x : 𝓕.NormLe X b) (p : 0 ≤ u) : u * 𝓕.tail X u ≤ b ^ 2 := by
  linarith [x.squaresLe_tail u p, (x.1.isTail_tail.integral_mem le_rfl p).1]

theorem NormLe.upperLe (x : 𝓕.NormLe X b) : 𝓕.UpperLe X b := ⟨x.1, x.2, x.upper⟩
theorem NormLe.lowerLe (x : 𝓕.NormLe X b) : 𝓕.LowerLe X b := ⟨x.1, x.2, x.lower⟩
theorem UpperLe.normLe (x : 𝓕.UpperLe X b) (y : 𝓕.LowerLe X b) : 𝓕.NormLe X b := ⟨x.1, x.2, x.3, y.3⟩
theorem UpperLe.mono (x : 𝓕.UpperLe X b) (l : b ≤ c) : 𝓕.UpperLe X c := ⟨x.1, x.2.trans l, x.3.of_le (pow_le_pow_left₀ x.2 l 2)⟩
theorem LowerLe.mono (x : 𝓕.LowerLe X b) (l : b ≤ c) : 𝓕.LowerLe X c := ⟨x.1, x.2.trans l, x.3.of_le (pow_le_pow_left₀ x.2 l 2)⟩
theorem NormLe.mono (x : 𝓕.NormLe X b) (l : b ≤ c) : 𝓕.NormLe X c := (x.upperLe.mono l).normLe (x.lowerLe.mono l)

theorem UpperLe.sum_sq_le (x : 𝓕.UpperLe X b) : 𝓕.deg X 0 ^ 2 + 𝓕.deg X 1 ^ 2 ≤ b ^ 2 := by
  obtain ⟨p, h, l⟩ := x.split
  linarith [x.1.deg_sq_le (h 0), x.1.deg_sq_le (h 1)]

theorem UpperLe.deg_le (x : 𝓕.UpperLe X b) (i) : 𝓕.deg X i ≤ b := (abs_le_of_sq_le_sq' (by
  revert i; rw [Fin.forall_fin_two]; constructor <;> linarith [x.sum_sq_le, sq_nonneg (𝓕.deg X 0), sq_nonneg (𝓕.deg X 1)]) x.2).2

theorem UpperLe.spread (x : 𝓕.UpperLe X b) : 𝓕.Spread X (b ^ 2) := ⟨x.1, x.3.of_le (le_add_of_nonneg_left (by positivity))⟩

theorem Spread.nonneg (x : 𝓕.Spread X w) : 0 ≤ w := by
  obtain ⟨p, h, l⟩ := x.split
  linarith [x.1.deg_sq_le (h 0), x.1.deg_sq_le (h 1)]

theorem Spread.mono (x : 𝓕.Spread X w) (l : w ≤ v) : 𝓕.Spread X v := ⟨x.1, x.2.of_le (by gcongr)⟩

theorem Spread.upperLe (x : 𝓕.Spread X w) : 𝓕.UpperLe X √(∑ i, 𝓕.deg X i ^ 2 + w) :=
  ⟨x.1, by positivity, x.2.of_le (Real.sq_sqrt (add_nonneg (by positivity) x.nonneg)).ge⟩

theorem Even.spread (x : 𝓕.Even X a) : 𝓕.Spread X 0 := ⟨x.rational, (x.rational.squaresLe_iff true).2 ⟨fun i => a i ^ 2, fun i δ d n =>
  (riemannSum_mono le_rfl d.le fun _ p => (x.upper_eq i p).le).trans (by simpa [x.nonneg i] using le_of_add_le_of_nonneg_left (riemannSum_posPart_add_sq_le (y := 0) (s := a i) d.le) (sq_nonneg _)),
  by simp [x.deg_eq]⟩⟩

theorem Even.lowerLe (x : 𝓕.Even X a) : 𝓕.LowerLe X 0 := ⟨x.rational, le_rfl, (x.rational.squaresLe_iff false).2 ⟨0, fun i δ d n => by
  simp [riemannLowerSum, fun k : ℕ => x.lower_eq i (mul_pos k.cast_add_one_pos d)], by simp⟩⟩

theorem Even.normLe (x : 𝓕.Even X a) : 𝓕.NormLe X (a 0 + a 1) :=
  have p := add_nonneg (x.nonneg 0) (x.nonneg 1)
  ⟨x.rational, p, x.spread.2.of_le (by rw [Fin.sum_univ_two, x.deg_eq]; linarith [mul_nonneg (x.nonneg 0) (x.nonneg 1)]), (x.lowerLe.mono p).3⟩

theorem Spread.mul (x : 𝓕.Spread X v) (y : 𝓕.Spread Y w) : 𝓕.Spread (X * Y) (v + w) := by
  obtain ⟨p, h, l⟩ := x.split
  obtain ⟨q, k, l'⟩ := y.split
  refine ⟨x.1.mul y.1, ((x.1.mul y.1).squaresLe_iff true).2 ⟨_, fun i => x.1.moments_mul y.1 (h i) (k i), ?_⟩⟩
  simp only [Fin.sum_univ_two, deg_mul x.1 y.1]
  linarith

theorem Spread.pow (x : 𝓕.Spread X w) (m : ℕ) : 𝓕.Spread (X ^ m) (m * w) := by
  induction m with
  | zero => simpa using (Even.one (𝓕 := 𝓕)).spread
  | succ m h => simpa [pow_succ, add_mul] using h.mul x

theorem UpperLe.mul (x : 𝓕.UpperLe X b) (y : 𝓕.UpperLe Y c) : 𝓕.UpperLe (X * Y) (b + c) := by
  obtain ⟨p, h, l⟩ := x.split
  obtain ⟨q, k, l'⟩ := y.split
  refine ⟨x.1.mul y.1, add_nonneg x.2 y.2, ((x.1.mul y.1).squaresLe_iff true).2 ⟨_, fun i => x.1.moments_mul y.1 (h i) (k i), ?_⟩⟩
  have : 𝓕.deg X 0 * 𝓕.deg Y 0 + 𝓕.deg X 1 * 𝓕.deg Y 1 ≤ b * c := (abs_le_of_sq_le_sq' (by
    linarith [mul_le_mul x.sum_sq_le y.sum_sq_le (by positivity) (sq_nonneg b), sq_nonneg (𝓕.deg X 0 * 𝓕.deg Y 1 - 𝓕.deg X 1 * 𝓕.deg Y 0)]) (mul_nonneg x.2 y.2)).2
  linarith

theorem UpperLe.pow (x : 𝓕.UpperLe X b) (m : ℕ) : 𝓕.UpperLe (X ^ m) (m * b) := by
  induction m with
  | zero => simpa using (Even.one (𝓕 := 𝓕)).normLe.upperLe
  | succ m h => simpa [pow_succ, add_mul] using h.mul x

theorem UpperLe.inf (x : 𝓕.UpperLe (fun n => sys (N n) (A n)) b) (y : 𝓕.UpperLe (fun n => sys (N n) (A' n)) c)
    (z : 𝓕.Rational fun n => sys (N n) (A n ⊓ A' n)) : 𝓕.UpperLe (fun n => sys (N n) (A n ⊓ A' n)) √(b ^ 2 + c ^ 2) := by
  obtain ⟨p, h, l⟩ := x.split
  obtain ⟨q, k, l'⟩ := y.split
  exact ⟨z, by positivity, (z.squaresLe_iff true).2 ⟨_, fun i => ((h i).add (k i)).of_le le_rfl fun _ => x.1.upper_inf y.1 z i,
    by rw [Real.sq_sqrt (by positivity)]; linarith⟩⟩

theorem UpperLe.eventually_above (x : 𝓕.UpperLe X b) (e : 0 < ε) :
    ∀ᶠ y in atTop, ∀ i V a, 𝓕.Even V a → 2 * a i ≤ y → Norms.Above (𝓕.upper (V * X) i) y ε := by
  obtain ⟨p, h, -⟩ := x.split
  refine eventually_all.2 fun i => ?_
  have t : IsTail (𝓕.upper X i) := x.1.isTail true i
  let F (R : Set.Ici (0 : ℝ)) := 2 * ∫ u in (0)..R.1, 𝓕.upper X i u
  have le (R) : F R ≤ ⨆ R, F R := le_ciSup ⟨p i, Set.forall_mem_range.2 fun R => t.squaresLe_iff.2 (h i) _ R.2⟩ R
  obtain ⟨⟨r, r0 : 0 ≤ r⟩, near⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ R, F R) (show 0 < ε / 8 by positivity))
  filter_upwards [eventually_ge_atTop (4 * r)] with y g V a v l
  have y0 : 0 ≤ y * 2⁻¹ := by linarith
  have k : Norms.Above (𝓕.upper X i) (y * 2⁻¹) (ε / 4) := fun δ d n => by
    have R : 0 ≤ y * 2⁻¹ + n * δ := by positivity
    have s := le ⟨_, R⟩
    simp only [F] at s near
    rw [← intervalIntegral.integral_add_adjacent_intervals (t.integrable le_rfl y0) (t.integrable y0 R),
      ← intervalIntegral.integral_add_adjacent_intervals (t.integrable le_rfl r0) (t.integrable r0 y0)] at s
    have m : 0 ≤ n * δ := by positivity
    linarith [(t.integral_sub_riemannSum_mem_Icc y0 d.le n).1, (t.integral_mem r0 (q := y * 2⁻¹) (by linarith)).1, (t.integral_mem y0 (le_add_of_nonneg_right m)).1,
      mul_nonneg m (t.nonneg R), mul_le_mul_of_nonneg_right g (t.nonneg y0)]
  refine ((k.scale (by norm_num)).mono (by norm_num; linarith)).of_le (by linarith) fun u g => ?_
  have := v.rational.upper_mul x.1 i (u := u * 2⁻¹) (v := u * 2⁻¹) (by linarith) (by linarith)
  rw [v.upper_eq i (by linarith), max_eq_right (by linarith), show u * 2⁻¹ + u * 2⁻¹ = u by ring] at this
  simpa using this

variable [∀ n, Complete (Ω n)]

theorem Incl.squaresLe (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) (k : SquaresLe (fun u => ∑ i, 𝓕.upper Y i u) q) :
    SquaresLe (fun u => ∑ i, 𝓕.upper X i u) q :=
  ((h.rational x y).squaresLe_iff true).2 (((y.squaresLe_iff true).1 k).imp fun _ k => ⟨fun i => (k.1 i).of_le le_rfl fun _ => h.upper_le x y i, k.2⟩)

theorem Incl.upperLe (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.UpperLe Y b) : 𝓕.UpperLe X b := ⟨h.rational x y.1, y.2, h.squaresLe x y.1 y.3⟩

theorem Incl.spread (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Spread Y w) (d : ∀ i, 𝓕.deg X i = 𝓕.deg Y i) : 𝓕.Spread X w :=
  ⟨h.rational x y.1, by simpa only [d] using h.squaresLe x y.1 y.2⟩

theorem Incl.lowerLe (h : 𝓕.Incl X Y) (x : 𝓕.LowerLe X b) (y : 𝓕.Rational Y) (d : ∀ i, 𝓕.deg X i = 𝓕.deg Y i) : 𝓕.LowerLe Y b :=
  ⟨y, x.2, (y.squaresLe_iff false).2 (x.split.imp fun _ k => ⟨fun i => (k.1 i).of_le le_rfl fun _ p => by simpa [d] using h.lower_le x.1.over y i p, k.2⟩)⟩

end
end Maass.Varieties
