import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.InteractionBound
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LengthScales

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField Filter MvPolynomial Real

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {p₀ : ℕ} {ψ : AddChar (Adele k) Circle}

theorem geometric_side (hψ : IsChar p₀ ψ) {K N : ℕ} (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ c : ℝ, ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ q : ℕ, exp (D / 2) ≤ q →
      ∀ f : G k N → ℂ, IsTest p₀ ψ (K * D) f → Tame d 1 f →
      (∀ (r m : ℕ) (e : r + (m + 1) = N), 1 ≤ r → r ≤ K → ∀ z h, absDet h ≤ exp (-(9 / 10 * r * D)) →
        ‖flickerIntegral₂ (reduced e f z h)‖ ≤ exp (-d * D)) →
      ‖period (poincare (cut q f)) - κ * flickerIntegral₂ f‖ ≤ exp (-c * D) := by
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨κ, κ', pos, pos', unfold⟩ := period_poincare_cut hψ N0 (δ := (intGen k : k))
    fun x h => (im_intGen_pos k).ne' (emb_im_eq_zero_iff.2 ⟨x, h⟩)
  obtain ⟨C, small⟩ := GeometricSide₂.exists_interaction_le hψ K N0
  refine ⟨κ, pos, fun c => (GeometricSide₂.exists_setting hψ hK hN (c + C * K + 1)).imp fun d H => ?_⟩
  filter_upwards [H, GeometricSide₂.eventually_le_scaleParameter hK hN C, tendsto_exp_atTop.eventually_ge_atTop (κ' * 2)] with D H hC hκ q hq f hf ht per
  have S := H f hf ht per
  have q0 : 0 < q := Nat.cast_pos.1 ((exp_pos _).trans_le hq)
  obtain ⟨int, eq⟩ := unfold q _ f q0 hf
  have le := small f _ _ _ _ S hC q q0.ne' ((div_le_div_of_nonneg_left S.M_pos.le (exp_pos _) hq).trans_eq
    (by simp [GeometricSide₂.ladder, exp_neg, div_eq_mul_inv])) int
  rw [eq, add_sub_cancel_left]
  refine (norm_mul_le_of_le (Complex.norm_of_nonneg pos'.le).le le).trans ?_
  grw [← mul_assoc, hκ]
  rw [← exp_nat_mul, ← exp_add, ← exp_add]
  exact exp_le_exp.2 (le_of_eq (by ring))

end AutomorphicGLn.Family
