import Gln.GaussianModel.SteinbergRankThree.Generation.GridTests.Lagrange
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Cauchy

namespace SteinbergRankThree.CoordinateGeneration.Patch
open Half Submodule
open scoped NNReal

variable [Datum] {𝕜 : Coef} {X G P Q : Type} [Finite G] [Leaf P] [Leaf Q]

theorem taylor_le {R L : ℕ} (hL : 2 * R < L) (u : X → G) {x : X → Q} (hx : ∀ a, x a ∈ region Q R) {w : G → Q → P} (hw : ∀ g, IsFn 𝕜 (w g))
    (mw : ∀ g, Set.MapsTo (w g) (region Q R) (region P R)) {y : X → P} {t : Var P → X → Cl}
    (ht : ∀ i a, ℓ ^ R * coord (y a) i = ℓ ^ R * coord (w (u a) (x a)) i + ℓ ^ L * t i a) {θ : X → ℝ≥0} (tθ : ∀ i a, ‖t i a‖₊ ≤ θ a) (θ1 : θ ≤ 1) (N : ℕ) :
    pull y (Sec 𝕜 (region P R) 1) ≤ choices 𝕜 u * (pull x (Sec 𝕜 (region Q R) 1) * (1 + sp 𝕜 t) ^ N) + Bd 𝕜 .univ (θ ^ N) := by
  rintro _ ⟨f, hf, rfl⟩
  have l0 := ell_ne
  obtain ⟨r, hr⟩ : ∃ r : Cl, r = ℓ ^ (L - R) := ⟨_, rfl⟩
  have small {z} (h : z ∈ region P R) : ‖r‖₊ * height z < 1 := mul_height_lt h <| by
    rw [hr, nnnorm_pow, nnnorm_ell, inv_pow, inv_mul_lt_one₀ (pow_pos ell_pos _)]; exact pow_lt_pow_right₀ one_lt_ell (by omega)
  have e (i a) : coord (y a) i - coord (w (u a) (x a)) i = r * t i a := mul_left_cancel₀ (pow_ne_zero R l0) <| by
    rw [mul_sub, ht, hr, ← pow_sub_mul_pow _ (by omega : R ≤ L)]; ring
  let c (g) (α : Var P →₀ ℕ) (z) := (taylor (w g z) f).coeff α * r ^ α.degree
  have hc (g α) : c g α ∈ Sec 𝕜 (region Q R) 1 := ⟨((hf.1.coeff_taylor α).comp (hw g)).mul (by rw [hr]; is_fn), fun z m => by
    simpa [c] using (hf.1.cauchy (B := 1) (small (mw g m))).1 (fun y h => hf.2 y (disc_subset_region (mw g m) (small (mw g m)) h)) α⟩
  obtain ⟨s, hs⟩ := (Finsupp.finite_of_degree_le (σ := Var P) N).exists_finset
  refine mem_of_eq (add_mem_sup (glue_mem u (f := fun g => ∑ α ∈ s, c g α ∘ x * ∏ i, t i ^ α i) fun g => sum_mem fun α m => ?_)
    (t := fun a => f (y a) - ∑ α ∈ s, c (u a) α (x a) * ∏ i, t i a ^ α i) fun a _ => ?_) (by simp)
  · refine mul_mem_mul ⟨_, hc g α, rfl⟩ (pow_le_pow_right' (a := 1 + sp 𝕜 t) le_self_add ((hs α).1 m) ?_)
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum _ _ (1 + sp 𝕜 t)]
    exact prod_mem_prod fun i _ => pow_mem_pow _ (mem_sup_right (mem_span_family t i)) _
  · have h : HasSum (fun α => c (u a) α (x a) * ∏ i, t i a ^ α i) (f (y a)) := by
      convert hf.1.hasSum_taylor (y := y a) (small (mw (u a) (hx a))) fun i => ?_ using 2
      · simp only [e, c, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, mul_assoc]
      · grw [e, nnnorm_mul, tθ, θ1 a]; simp
    dsimp only; rw [← ((s.hasSum_iff_compl).1 h).tsum_eq]
    refine IsUltrametricDist.nnnorm_tsum_le_of_forall_le fun α => (nnnorm_monomial_le (tθ · a) _ α.1).trans ?_
    exact mul_le_of_le_one_of_le ((hc _ _).2 _ (hx a)) (pow_le_pow_right_of_le_one' (θ1 a) (le_of_not_ge (mt (hs _).2 α.2)))

end SteinbergRankThree.CoordinateGeneration.Patch
