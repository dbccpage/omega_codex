import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.AxisParts
namespace SteinbergRankThree.Isogeny.Limit.Bell
open Finset
open scoped UpperHalfPlane
variable {R H : Type} [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] {τ : Bool → ℍ}
  {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] {N : Numbers ι} {P Q : Submodule ℚ ℂ} {S : Stage R H τ N Q} {x : Bool → ι → ℂ}

theorem sum_value_le (W : ∀ i, S.Piece P i) (e : Bool ↪ ι) {T : ℕ} {y : Bool → Pt → ℂ} (le : P ≤ Q) (hT : 0 < T) (card : Fintype.card Pt = 8 * T)
    (hy : ∀ f j, y f j ∈ P) (ap : ∀ f, Apart (τ f) (y f)) (hx : Over P x) {G : Finset (Fin N.n)} {a b c : Fin N.n → Bool → ℤ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i ∈ G, Exceeds e T u (W i).slope.M (a i) (b i) (c i)) : ∑ i ∈ G, (W i).value e ⟨a i, b i, c i, Pt, y⟩ x ≤
      (S.U (.last _)).value e (base T y) x + 10000 * T ^ 2 * (N.error (axes e) T + T * u * Fintype.card N.Idx) := by
  have : FinMod R H := ⟨⟨by simp [S.dim_eq]⟩⟩
  have : Nonempty Pt := Fintype.card_pos_iff.1 (by omega)
  have k (f k p) := sum_seen e W (d := if k = f then T else 5 * T) le hT card (over_point e hx hy {(f, k)}ᶜ p) (hy f) (ap f)
    (by split_ifs <;> omega) k (2 * (T : ℤ) * y f (p (f, !k)))
  have d (i f k) : realDim (part e (base T y) (W i) x f k) = _ := realDim_onLines_eq_expect (by simp)
  have small (f) : realDim ((S.U (.last _)).axis e (base T y) x f f) - ∑ i, realDim (part e (base T y) (W i) x f f) ≤
      Fintype.card Pt ^ 3 * (N.error (axes e) T / T) := by
    simp only [d, realDim_axis_eq, ← mul_sum, ← mul_sub, ← expect_sum_comm, ← expect_sub_distrib]
    exact mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun p _ => by simpa using (k f f p).1) (by positivity)
  have large (f) : ∑ i ∈ G, (realDim ((W i).axis e ⟨a i, b i, c i, Pt, y⟩ x f !f) - realDim (part e (base T y) (W i) x f !f)) ≤
      Fintype.card Pt ^ 3 * (2 * (N.error (axes e) T / T) + u * Fintype.card N.Idx) := by
    refine (sum_le_sum fun i m => sub_le_sub_right (realDim_axis_le_card_pow_mul e (W i) hx hy hu (h i m) f) _).trans ?_
    have (r : ℝ) (φ : (Bool × Bool → Pt) → ℝ) : r - univ.expect φ = univ.expect (r - φ ·) := by rw [expect_sub_distrib, Fintype.expect_const]
    simp only [d, ← mul_sub, ← mul_sum, this, ← expect_sum_comm]
    refine mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun p _ => ?_) (by positivity)
    refine (sum_le_univ_sum_of_nonneg fun i => sub_nonneg.2 ?_).trans (le_trans ?_ (add_le_add (k f (!f) p).2 le_rfl))
    · refine (realDim_sub_realDim_seen_le (W i) le (over_point e hx hy _ p) (hy f) (ap f) (by simp) _ _).1.trans ?_
      rw [ite_eq_right f.not_ne_self]
      linarith [N.r_nonneg i, mul_nonneg hu (N.r_nonneg i)]
    · rw [ite_eq_right f.not_ne_self, ← N.sum_r, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun _ _ => by linarith
  have l := sum_le_sum fun i m => value_le_score_part_add e (W i) hx hy (h i m)
  have s := (sum_le_univ_sum_of_nonneg (s := G) (f := fun i => score (part e (base T y) (W i) x)) fun _ => excess_nonneg _ _).trans
    (sum_score_part_le e (base T y) W le hx hy)
  rw [sum_add_distrib, sum_comm] at l
  rw [Fintype.sum_bool] at l s
  have n : 0 ≤ N.error (axes e) T / T := le_trans (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg (N.r_nonneg i) (le_max_right _ _)) (N.e_nonneg ..))) (loss_le e (Nat.cast_pos.2 hT) (fun _ => le_rfl) true true)
  rw [← div_mul_cancel₀ (N.error (axes e) T) (Nat.cast_ne_zero.2 hT.ne')]
  generalize N.error (axes e) T / T = E at *
  simp only [card, Nat.cast_mul, Nat.cast_ofNat] at small large
  have : 0 ≤ T ^ 3 * E ∧ 0 ≤ T ^ 3 * u * Fintype.card N.Idx := by constructor <;> positivity
  linarith [small true, small false, large true, large false]
