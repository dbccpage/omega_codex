import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)

theorem exists_orthonormal_coords {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V)
    {g : ℕ} (hg : Module.finrank ℂ V = g) : ∃ L : V ≃ₗ[ℂ] AppellHumbert₂.E g, ∀ a b, inner ℂ (L a) (L b) = c.inner a b := by
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (cd := c)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  subst hg
  exact ⟨(stdOrthonormalBasis ℂ V).repr.toLinearEquiv, fun a b => (stdOrthonormalBasis ℂ V).repr.inner_map_map a b⟩

theorem exists_coords_of_riemannForm {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {g : ℕ}
    (hg : Module.finrank ℝ V = 2 * g) (J : Module.End ℝ V) (hJ : J * J = -1) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (alt : ∀ a b, B a b = -B b a)
    (skew : ∀ a b, B a (J b) = -B (J a) b) (pos : ∀ a, a ≠ 0 → 0 < B (J a) a) :
    ∃ Ω : V ≃ₗ[ℝ] AppellHumbert₂.E g, (∀ a, Ω (J a) = Complex.I • Ω a) ∧ ∀ a b, inner ℂ (Ω a) (Ω b) = ⟨B (J a) b, B b a⟩ := by
  letI : Module ℂ V := Module.compHom V (Complex.liftAux J hJ).toRingHom
  have sm (z : ℂ) (a : V) : z • a = z.re • a + z.im • J a := rfl
  have JJ (a : V) : J (J a) = -a := LinearMap.congr_fun hJ a
  haveI : IsScalarTower ℝ ℂ V := ⟨fun r z a => by simp [sm, smul_smul]⟩
  haveI : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hg' : Module.finrank ℂ V = g := by
    have := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex, hg] at this
    omega
  let c : InnerProductSpace.Core ℂ V :=
    { inner := fun a b => ⟨B (J a) b, B b a⟩
      conj_inner_symm := fun a b => by
        apply Complex.ext
        · simp only [Complex.conj_re]
          rw [alt (J b) a, skew, neg_neg]
        · simp only [Complex.conj_im]
          rw [alt b a]
      re_inner_nonneg := fun a => by
        change 0 ≤ B (J a) a
        by_cases h : a = 0
        · simp [h]
        · exact (pos a h).le
      add_left := fun a b d => by apply Complex.ext <;> simp
      smul_left := fun a b r => by
        apply Complex.ext
        · simp [sm, JJ, alt a b]
        · simp [sm, alt b (J a)]
      definite := fun a h => by
        by_contra h'
        exact (pos a h').ne' (congrArg Complex.re h) }
  obtain ⟨L, hL⟩ := exists_orthonormal_coords c hg'
  refine ⟨L.restrictScalars ℝ, fun a => ?_, hL⟩
  have : J a = Complex.I • a := by simp [sm]
  rw [this]
  exact L.map_smul _ _

theorem transpose_aeval_mul {ι : Type} [Fintype ι] [DecidableEq ι] {F V ψ : Matrix ι ι ℝ} (h : Fᵀ * ψ = ψ * V) (j : ℝ[X]) :
    (aeval F j)ᵀ * ψ = ψ * aeval V j := by
  have h' : SemiconjBy ψ V Fᵀ := h.symm
  induction j using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, mul_add, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul, Matrix.mul_smul]
    rw [(h'.pow_right n).eq]

theorem commute_aeval {A : Type} [Ring A] [Algebra ℝ A] {a b : A} (h : Commute a b) (j : ℝ[X]) : Commute a (aeval b j) := by
  induction j using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n c => rw [aeval_monomial, ← Algebra.smul_def]; exact (h.pow_right n).smul_right c

theorem adjoint_eq_neg {ι : Type} [Fintype ι] [DecidableEq ι] {J J' ψ : Matrix ι ι ℝ} (alt : ψᵀ = -ψ) (adj : Jᵀ * ψ = ψ * J')
    (c : Commute J J') (sq : J * J = J' * J') (pos : ∀ a, a ≠ 0 → 0 < (J *ᵥ a) ⬝ᵥ ψ *ᵥ a) : J' = -J := by
  have h0 : J * (J + J') = J' * (J + J') := by rw [mul_add, mul_add, sq, c.eq, add_comm]
  have h1 (b : ι → ℝ) : (J + J') *ᵥ b = 0 := by
    by_contra h
    have h2 : J *ᵥ (J + J') *ᵥ b = J' *ᵥ (J + J') *ᵥ b := by rw [mulVec_mulVec, mulVec_mulVec, h0]
    generalize (J + J') *ᵥ b = a at h h2
    have h3 : (J *ᵥ a) ⬝ᵥ ψ *ᵥ a = a ⬝ᵥ ψ *ᵥ J *ᵥ a := by
      rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, adj, ← mulVec_mulVec, ← h2, vecMul_transpose]
    have h4 : a ⬝ᵥ ψ *ᵥ J *ᵥ a = -((J *ᵥ a) ⬝ᵥ ψ *ᵥ a) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, alt, neg_mulVec, neg_dotProduct, dotProduct_comm]
    have := pos a h
    linarith
  have h5 : J + J' = 0 := Matrix.mulVec_injective (funext fun b => by rw [h1, zero_mulVec])
  exact eq_neg_of_add_eq_zero_right h5

theorem aTorus : ATorus := by
  intro g p P j v e D _ hv hj
  set F := intMat ℝ D.F with hF
  set ψ := intMat ℝ D.ψ with hψ
  let m : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ →+* Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ := (Int.castRingHom ℝ).mapMatrix
  have alt : ψᵀ = -ψ := by
    have := congrArg m D.alternating
    rw [map_neg] at this
    exact this
  have sim : Fᵀ * ψ * F = p • ψ := by
    have := congrArg m D.similitude
    rw [map_mul, map_mul, map_nsmul] at this
    exact this
  have dt : IsUnit ψ.det := by
    have := (Int.castRingHom ℝ).map_det D.ψ
    rw [D.principal, map_one] at this
    exact (show (1 : ℝ) = ψ.det from this) ▸ isUnit_one
  have root : aeval F (P.map (Int.castRingHom ℝ)) = 0 := by
    have := congrArg m.toIntAlgHom D.root
    rw [map_zero, ← aeval_algHom_apply] at this
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
    exact this
  have JJ : aeval F j * aeval F j = -1 := by
    obtain ⟨q, hq⟩ := hj.1
    have := congrArg (aeval F) hq
    rw [map_mul, root, zero_mul, map_add, map_pow, map_one, sq] at this
    exact eq_neg_of_add_eq_zero_left this
  have adj : Fᵀ * ψ = ψ * (ψ⁻¹ * (Fᵀ * ψ)) := by rw [mul_nonsing_inv_cancel_left _ _ dt]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hv.prime.ne_zero
  have VF : ((p : ℝ)⁻¹ • (ψ⁻¹ * (Fᵀ * ψ))) * F = 1 := by
    rw [smul_mul, Matrix.mul_assoc, sim, ← Nat.cast_smul_eq_nsmul ℝ, Matrix.mul_smul, nonsing_inv_mul _ dt, smul_smul, inv_mul_cancel₀ hp,
      one_smul]
  generalize ψ⁻¹ * (Fᵀ * ψ) = V at adj VF
  have c : Commute F V := by
    have : Commute F ((p : ℝ)⁻¹ • V) := (mul_eq_one_comm.1 VF).trans VF.symm
    simpa [smul_smul, hp] using this.smul_right (p : ℝ)
  have adj' := transpose_aeval_mul adj j
  have c' : Commute (aeval F j) (aeval V j) := commute_aeval (commute_aeval c.symm j).symm j
  have pos := D.positive
  rw [← hF, ← hψ] at pos
  generalize aeval V j = J' at adj' c'
  generalize aeval F j = J at adj' c' JJ pos
  have JJ' : J' * J' = -1 := by
    have : ψ * (J' * J') = ψ * -1 := by
      rw [← Matrix.mul_assoc, ← adj', Matrix.mul_assoc, ← adj', ← Matrix.mul_assoc, ← transpose_mul, JJ]
      simp
    exact ((isUnit_iff_isUnit_det _).2 dt).mul_left_cancel this
  obtain rfl := adjoint_eq_neg alt adj' c' (JJ.trans JJ'.symm) pos
  obtain ⟨Ω, h1, h2⟩ := exists_coords_of_riemannForm (V := HomologyBasisIndex g → ℝ) (g := g) (by simp [two_mul]) (Matrix.toLin' J)
    (by rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, JJ, map_neg, Matrix.toLin'_one]; rfl) (Matrix.toLinearMap₂' ℝ ψ)
    (fun a b => by
      rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', dotProduct_mulVec, ← mulVec_transpose, alt, neg_mulVec, neg_dotProduct,
        dotProduct_comm])
    (fun a b => by
      rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', Matrix.toLin'_apply, Matrix.toLin'_apply, ← vecMul_transpose J a,
        ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, adj', Matrix.mul_neg, neg_mulVec, dotProduct_neg, neg_neg])
    (fun a ha => by rw [Matrix.toLinearMap₂'_apply']; exact pos a ha)
  refine ⟨Ω, ⟨D.ψᵀ, by rw [det_transpose, D.principal], fun a b => ?_⟩, h1, fun a => ?_⟩
  · rw [h2]
    change Matrix.toLinearMap₂' ℝ ψ b a = a ⬝ᵥ ψᵀ *ᵥ b
    rw [Matrix.toLinearMap₂'_apply', mulVec_transpose, dotProduct_mulVec, dotProduct_comm]
  · rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h2, ← Matrix.toLinearMap₂'_apply']
    rfl

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
