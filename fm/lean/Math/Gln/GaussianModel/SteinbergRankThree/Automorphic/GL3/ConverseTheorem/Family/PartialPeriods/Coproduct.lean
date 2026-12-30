import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers

noncomputable section
namespace AutomorphicGLn.Family.Orthogonal
open AutomorphicGLn.Statement AutomorphicGLn.Converse MvPolynomial
export AutomorphicGLn.Converse (Poly)

variable {k : Type} [Field k] [NumberField k] (c : Power k → ℂ) (b : Poly k) (a a' : Power k →₀ ℕ)

def coprod : Poly k →ₐ[ℂ] MvPolynomial (Power k) (Poly k) := aeval fun x => X x + C (C (c x) * X x)

omit [NumberField k] in
theorem map_coprod (τ : Power k → ℂ) : map (eval τ) (coprod c b) = translate (c * τ) b := by
  induction b using MvPolynomial.induction_on with
  | C z => simp [coprod, Converse.translate]
  | add p q hp hq => simp [hp, hq]
  | mul_X p x hp => rw [map_mul, map_mul, hp]; simp [coprod]

omit [NumberField k] in
theorem eval_coeff_coprod (τ : Power k → ℂ) : eval τ ((coprod c b).coeff a) = (translate (c * τ) b).coeff a := by
  rw [← map_coprod, coeff_map]

theorem translate_normal_eq [IsImaginaryQuadratic k] (τ : Power k → ℂ) : translate (c * τ) (normal b) =
    ∑ a ∈ (coprod c b).support, eval τ ((coprod c b).coeff a) • normal (monomial a 1) := by
  rw [translate_normal, ← map_coprod]
  conv_lhs => rw [(coprod c b).as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, map_monomial, smul_monomial, smul_eq_mul, mul_one]

variable {c} in
theorem norm_coeff_coprod {A : ℝ} (hc : ∀ x, 1 + ‖c x‖ ≤ Real.exp (A * deg x)) :
    ‖((coprod c b).coeff a).coeff a'‖ ≤ ‖b.coeff (a + a')‖ * Real.exp (A * monomialDegree (a + a')) := by
  classical
  have mono (μ z) : ∀ a a', ‖((coprod c (monomial μ z)).coeff a).coeff a'‖ ≤
      ‖(monomial μ z).coeff (a + a')‖ * Real.exp (A * monomialDegree (a + a')) := by
    refine induction_on_monomial (motive := fun p : Poly k => ∀ a a', ‖((coprod c p).coeff a).coeff a'‖ ≤
      ‖p.coeff (a + a')‖ * Real.exp (A * monomialDegree (a + a'))) (fun z a a' => ?_) (fun p x hp a a' => ?_) μ z
    · have : coprod c (C z) = C (C z) := by simp [coprod]
      rw [this]
      rcases eq_or_ne 0 a with rfl | h
      · rcases eq_or_ne 0 a' with rfl | h
        · simp
        · simp [coeff_C, h]
      · rw [coeff_C a, ite_eq_right h]; simp; positivity
    · have e : ((coprod c (p * X x)).coeff a).coeff a' =
          ((coprod c p * X x).coeff a).coeff a' + c x * ((coprod c p).coeff a * X x).coeff a' := by
        rw [map_mul, show coprod c (X x) = X x + C (C (c x) * X x) by simp [coprod], mul_add,
          mul_comm _ (C (C (c x) * X x)), AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, coeff_C_mul, mul_assoc, coeff_C_mul, mul_comm (X x)]
      set M := ‖(p * X x).coeff (a + a')‖ * Real.exp (A * monomialDegree (a + a') - A * deg x) with hM
      have h0 : 0 ≤ M := by positivity
      have h1 : ‖((coprod c p * X x).coeff a).coeff a'‖ ≤ M := by
        by_cases h : x ∈ a.support
        · obtain ⟨a, rfl⟩ : ∃ a₀, a = a₀ + Finsupp.single x 1 := ⟨_, (Finsupp.sub_add_single_one_cancel (by simpa using h)).symm⟩
          rw [hM, add_right_comm, coeff_mul_X, coeff_mul_X]
          refine (hp a a').trans_eq ?_
          congr 2; simp; ring
        · rw [coeff_mul_X', ite_eq_right h]; simpa using h0
      have h2 : ‖((coprod c p).coeff a * X x).coeff a'‖ ≤ M := by
        by_cases h : x ∈ a'.support
        · obtain ⟨a', rfl⟩ : ∃ a₀, a' = a₀ + Finsupp.single x 1 := ⟨_, (Finsupp.sub_add_single_one_cancel (by simpa using h)).symm⟩
          rw [hM, ← add_assoc, coeff_mul_X, coeff_mul_X]
          refine (hp a a').trans_eq ?_
          congr 2; simp; ring
        · rw [coeff_mul_X', ite_eq_right h]; simpa using h0
      rw [e]
      calc _ ≤ M + ‖c x‖ * M := (norm_add_le _ _).trans (by rw [norm_mul]; gcongr)
        _ = M * (1 + ‖c x‖) := by ring
        _ ≤ M * Real.exp (A * deg x) := by gcongr; exact hc x
        _ = _ := by rw [hM, mul_assoc, ← Real.exp_add, sub_add_cancel]
  conv_lhs => rw [b.as_sum, map_sum, coeff_sum, coeff_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ => mono μ _ a a').trans_eq ?_)
  rw [← Finset.sum_mul, Finset.sum_eq_single (a + a')] <;> simp +contextual [coeff_monomial]

end AutomorphicGLn.Family.Orthogonal
