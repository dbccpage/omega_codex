import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.Products

namespace RankTwoForms.Ground
open GaussianFoundations GaussianFoundations.Galois Maass

theorem exists_near {E A : Ground} (f : E.Hom A) (D : A.S.Prim) {ε : ℝ} (e : 0 < ε) : ∃ (n : ℕ) (a : A.k.Sub (Fin n)), ∃ δ > 0,
    ∀ (B : Ground) (σ σ' : A.Hom B), σ.comp f = σ'.comp f → dist (σ.emb a) (σ'.emb a) ≤ δ → dist (σ.prim D) (σ'.prim D) ≤ ε := by
  obtain ⟨n, a, Z, Z', c, C, c0, h⟩ := Algebraicity₂.Gauss.exists_tests_approx_product f f D D (ε := ε ^ 2 / 8) (by positivity)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (pow_pos e 2) (8 * C)
  refine ⟨n, a, δ, d, fun B σ σ' comm near => le_of_sq_le_sq ?_ e.le⟩
  have p := (abs_le.1 (h ⟨B, σ, σ', comm⟩)).1
  have q := (abs_le.1 (h ⟨B, σ', σ', rfl⟩)).2
  have r (Z) : |rk (σ.emb a ⊓ Z) - rk (σ'.emb a ⊓ Z)| ≤ δ := (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans (by simpa))
  simp only [Algebraicity₂.BlindNearClassOrthogonality.Pair.inner, real_inner_self_eq_norm_sq, dist_eq_norm (σ.prim D), norm_sub_sq_real, LinearIsometry.norm_map] at p q ⊢
  linear_combination 2 * (p + q + C * ((abs_le.1 (r (σ'.emb Z))).1 + (abs_le.1 (r (σ'.emb Z'))).2)) + small.le / 2

end RankTwoForms.Ground
