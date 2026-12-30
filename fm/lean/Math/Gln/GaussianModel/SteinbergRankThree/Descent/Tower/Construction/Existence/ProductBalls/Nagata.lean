import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.NagataThicknessOne
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.NagataThicknessOne

namespace RankTwoForms.Hybrid.Origins₃
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology
variable {A A' L : Multi} {n l : ℕ} [NeZero n] {O : Origins₃ A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball} {ξ : NS (A.scaled u n)} {t : ℝ}

namespace Small
variable (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include h ne pos top

theorem steady_sub (x : Steady ξ) (o : ∀ j ∉ s, ∀ i, NS.degree (j, i) ξ = 0) (t0 : 0 ≤ t)
    (big : 2 * s.card * t * Cyc.deg (A.scaled u n) (ξ ^ (2 * s.card - 1) * O.whole u s B * ∏ j ∈ sᶜ, A.pt u j) <
      Cyc.deg (A.scaled u n) (ξ ^ (2 * s.card) * ∏ j ∈ sᶜ, A.pt u j)) : Steady ((A.diag _).ns ξ - t • O.ball u s B) := by
  obtain rfl | p := t0.eq_or_lt
  · simpa using x.map pos (A.diag _)
  replace x := x.smul (inv_nonneg.2 t0)
  replace o (j) (m : j ∉ s) (i) : NS.degree (j, i) (t⁻¹ • ξ) = 0 := by simp [o j m]
  obtain ⟨v, X, R, r⟩ := h.exists_isRoof ne pos top one_pos x o (by
    obtain ⟨m, e⟩ := Nat.exists_eq_add_one.2 (mul_pos two_pos ne.card_pos)
    simp only [e, Nat.add_sub_cancel, NS.coe_smul, smul_pow, smul_mul_assoc, map_smul, smul_eq_mul] at big ⊢
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left big (by positivity))
    rw [pow_succ, Nat.cast_one]; field_simp)
  simpa [smul_sub, p.ne'] using (Count.steady_of_roof₃ h ne pos top o r x).smul t0

end Small
end RankTwoForms.Hybrid.Origins₃
