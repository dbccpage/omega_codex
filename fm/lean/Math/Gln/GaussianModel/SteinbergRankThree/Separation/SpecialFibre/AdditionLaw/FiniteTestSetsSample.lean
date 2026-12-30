import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.BoundedExpressions
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Gaps

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Formula Finset
open scoped BigOperators

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} {ε : ℝ}

theorem mean_expect {I : Type} [Fintype I] (R) (f : I → Addr → ℝ) (c : ∀ i, Continuous (f i)) : mean R (fun t => 𝔼 i, f i t) = 𝔼 i, mean R (f i) := by
  simp only [expect_eq_sum_div_card, mean_div, mean_sum _ c]

namespace Coords

variable (𝒞) in
def translates (P : Val K) (a : 𝒞.A) (y : CMPoint) : Set (Addr → P.L.Res.Sub Unit) := .range fun v u => P.red (𝒞.val a y 0 (u + v))

theorem continuous_expr {P a y n f} (h : Expr (𝒞.translates P a y) n f) : Continuous f := h.continuous (Set.forall_mem_range.2 fun _ => by fun_prop)

theorem Windows.rk_expr (W : 𝒞.Windows good) (a n) (e : 0 < ε) : ∃ R₀, ∀ P y, good P y → ∀ f, Expr (𝒞.translates P a y) n f →
    ∃ r, ∀ R ≥ R₀, ∀ u, |mean R (fun t => rk (f (u + t))) - r| ≤ ε := by
  refine (W.uniform (fun _ : Fin n => a) (half_pos e)).imp fun R₀ h P y g f x => ?_
  obtain ⟨v, X, q⟩ := x.gives
  obtain ⟨r, k⟩ := h P y g v (X.comap .inl)
  obtain ⟨r', k'⟩ := h P y g v (X.map .fst)
  have t (B) : rk (X.relImage B) = exc B (X.comap .inl) - exc B (X.map .fst) + rk (X.comap .inr) := by rw [rk_relImage, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; ring
  refine ⟨r - r' + rk (X.comap .inr), fun R l u => ?_⟩
  simp only [q, t]
  rw [mean_add, mean_sub, mean_const, abs_le]
  constructor <;> linarith [abs_le.1 (k R l u), abs_le.1 (k' R l u)]

theorem Windows.exists_sample (W : 𝒞.Windows good) (a n m) (e : 0 < ε) : ∃ (k : ℕ) (v : Fin (k + 1) → RealAddress) (R₀ : ℝ), ∀ P y, good P y → ∀ f g,
    Expr (𝒞.translates P a y) n f → Expr (𝒞.translates P a y) m g → ∃ r, ∀ u, |𝔼 i, dist (f (u + re (v i))) (g (u + re (v i))) - r| ≤ ε ∧
      ∀ R ≥ R₀, |mean R (fun t => dist (f (u + t)) (g (u + t))) - r| ≤ ε := by
  obtain ⟨R₀, h⟩ := W.rk_expr a (n + m) (ε := ε / 4) (by positivity)
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos e) (n + m)
  obtain ⟨k, v, z, -, s⟩ := exists_finite_mean R₀ (𝒞.eventually_dist_red a d)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero z
  refine ⟨k, v, R₀, fun P y o f g x x' => ?_⟩
  obtain ⟨r, p⟩ := h P y o _ (x.sup x')
  obtain ⟨r', p'⟩ := h P y o _ (x.inf x')
  have := continuous_expr x
  have := continuous_expr x'
  have b (u R) (l : R ≥ R₀) : |mean R (fun t => dist (f (u + t)) (g (u + t))) - (r - r')| ≤ ε / 2 := by
    simp only [dist_eq_rk]; rw [mean_sub, abs_le]; constructor <;> linarith [abs_le.1 (p R l u), abs_le.1 (p' R l u)]
  refine ⟨r - r', fun u => ⟨?_, fun R l => (b u R l).trans (by linarith)⟩⟩
  have c := s (fun t => dist (f (u + t)) (g (u + t))) (ε / 2) (by fun_prop) fun w t i => by
    have q {n f} (x : Expr (𝒞.translates P a y) n f) : dist (f (u + (w + t))) (f (u + w)) ≤ n * δ :=
      x.dist_le d.le (Set.forall_mem_range.2 fun v => by simpa only [← add_assoc, add_right_comm _ t] using i P y 0 (u + w + v))
    grw [← Real.dist_eq, dist_dist_dist_le, q x, q x']; linarith
  rw [expect_eq_sum_div_card, card_fin, abs_le]; constructor <;> linarith [abs_le.1 c, abs_le.1 (b u R₀ le_rfl)]

theorem IsAlgebraic.exists_high (h : 𝒞.IsAlgebraic) (a) {I : Type} [Fintype I] (v : I → Addr) (e : 0 < ε) :
    ∃ (k : ℕ) (w : Fin k → RealAddress), ∀ y, ∃ α j, (∀ u, rk (𝒞.val a y 0 u) ≤ α) ∧ ∀ i, α - ε ≤ rk (𝒞.val a y 0 (v i + re (w j))) := by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (Fintype.card I * 2)
  obtain ⟨R, r⟩ := (h.even a d).exists
  obtain ⟨k, w, n, -, s⟩ := exists_finite_mean R (𝒞.continuous a d)
  have : NeZero k := ⟨n⟩
  refine ⟨k, w, fun y => ⟨⨆ u, rk (𝒞.val a y 0 u), ?_⟩⟩
  have b (u) : rk (𝒞.val a y 0 u) ≤ ⨆ u, rk (𝒞.val a y 0 u) := le_ciSup (f := fun u => rk (𝒞.val a y 0 u)) ⟨1, Set.forall_mem_range.2 fun _ => rk_le_one _⟩ u
  have c (i) (_ : i ∈ univ) : 𝔼 j, ((⨆ u, rk (𝒞.val a y 0 u)) - rk (𝒞.val a y 0 (v i + re (w j)))) ≤ 2 * δ := by
    rw [expect_sub_distrib, Fintype.expect_const, expect_eq_sum_div_card, card_fin]
    linarith [ciSup_le (r y 0 (v i)), abs_le.1 (s (fun t => rk (𝒞.val a y 0 (v i + t))) δ (by fun_prop) fun u t m => by
      rw [← add_assoc]; exact (abs_rk_sub_le ..).trans (m y 0 _))]
  obtain ⟨j, -, q⟩ := exists_le_of_expect_le univ_nonempty ((expect_sum_comm ..).trans_le (sum_le_card_nsmul _ _ _ c))
  refine ⟨j, b, fun i => ?_⟩
  have := (single_le_sum (fun i _ => sub_nonneg.2 (b _)) (mem_univ i)).trans q
  rw [card_univ, nsmul_eq_mul] at this; linarith

end Coords
end SteinbergRankThree.Separation
