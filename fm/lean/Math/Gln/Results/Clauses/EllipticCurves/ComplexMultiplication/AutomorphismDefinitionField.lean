import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.DefinitionFieldSteps
import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.AutomorphismConjugates

set_option autoImplicit false

noncomputable section

open Matrix Map UpperHalfPlane ModularForm Modular WeierstrassCurve Real
open scoped MatrixGroups Classical

namespace MainClauses.ArithmeticGeometry.Law

open FontaineMazurTheory.Elliptic MainClauses.ArithmeticGeometry.Elliptic

namespace Special

theorem one_sign {A B : Type} [AddCommGroup A] [AddCommGroup B] (p q : A →+ B) (h : ∀ a, p a = q a ∨ p a = -q a) :
    (∀ a, p a = q a) ∨ ∀ a, p a = -q a := by
  by_contra hn
  rw [not_or, not_forall, not_forall] at hn
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hn
  have h1 := (h a).resolve_left ha
  have h2 := (h b).resolve_right hb
  rcases h (a + b) with h3 | h3
  · rw [map_add, map_add, h2] at h3
    exact ha (add_right_cancel h3)
  · rw [map_add, map_add, neg_add, h1] at h3
    exact hb (add_left_cancel h3)

theorem matrices {R A : Type} [CommRing R] [AddCommGroup A] (e : (Fin 2 → R) →+ A) (inj : Function.Injective e) (φ g : A →+ A)
    (G M : Matrix (Fin 2) (Fin 2) R) (hφ : ∀ a, φ (e a) = e (G *ᵥ a) ∨ φ (e a) = -e (G *ᵥ a)) (hM : ∀ a, g (e a) = e (M *ᵥ a)) :
    ((∀ P, g (φ P) = φ (g P)) → M * G = G * M) ∧ ((∀ P, φ (g (φ P)) = g P) → G * (M * G) = M) := by
  have ext : ∀ B C : Matrix (Fin 2) (Fin 2) R, (∀ a, e (B *ᵥ a) = e (C *ᵥ a)) → B = C := fun B C h =>
    Matrix.toLin'.injective (LinearMap.ext fun a => inj (h a))
  have h1 : (∀ a, φ (e a) = e (G *ᵥ a)) ∨ ∀ a, φ (e a) = -e (G *ᵥ a) :=
    one_sign (φ.comp e) (e.comp G.mulVecLin.toAddMonoidHom) hφ
  refine ⟨fun h => ext _ _ fun a => ?_, fun h => ext _ _ fun a => ?_⟩
  all_goals
    have h2 := h (e a)
    rcases h1 with h1 | h1 <;> simpa only [h1, hM, map_neg, neg_neg, neg_inj, mulVec_mulVec] using h2

theorem signs {T : Type} [Ring T] (G M : T) (σ : ℤ) (hG : G * G + σ • G + 1 = 0) :
    (M * G = G * M → M * (G + G + σ • 1) = (G + G + σ • 1) * M) ∧
      (G * (M * G) = M → M * (G + G + σ • 1) = -((G + G + σ • 1) * M)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [mul_add, add_mul, h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · have h1 := congrArg (· * (M * G)) hG
    simp only [add_mul, smul_mul_assoc, one_mul, zero_mul, mul_assoc, h] at h1
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, eq_neg_of_add_eq_zero_right h1]
    abel

variable {F : Type} [Field F] [CharZero F]

theorem curve_ext {V V' : WeierstrassCurve F} (h₁ : V.a₁ = V'.a₁) (h₂ : V.a₂ = V'.a₂) (h₃ : V.a₃ = V'.a₃)
    (h₄ : V.c₄ = V'.c₄) (h₆ : V.c₆ = V'.c₆) : V = V' := by
  simp only [c₄, c₆, b₂, b₄, b₆, h₁, h₂, h₃] at h₄ h₆
  have h : V.a₄ = V'.a₄ := by linear_combination (-1 / 48) * h₄
  rw [h] at h₆
  exact WeierstrassCurve.ext h₁ h₂ h₃ h (by linear_combination (-1 / 864) * h₆)

theorem exists_aut (V : WeierstrassCurve F) {w : F} (hw : w ≠ 0) (h₄ : w ^ 4 * V.c₄ = V.c₄) (h₆ : w ^ 6 * V.c₆ = V.c₆) :
    ∃ φ : V.toAffine.Point ≃+ V.toAffine.Point, ∀ P ≠ 0, 12 * xc (φ P) + V.b₂ = w ^ 2 * (12 * xc P + V.b₂) ∧
      2 * yc (φ P) + V.a₁ * xc (φ P) + V.a₃ = w ^ 3 * (2 * yc P + V.a₁ * xc P + V.a₃) := by
  let γ : VariableChange F := ⟨Units.mk0 w hw, (w ^ 2 - 1) * V.b₂ / 12, (w - 1) * V.a₁ / 2,
    ((w ^ 3 - 1) * V.a₃ - V.a₁ * ((w ^ 2 - 1) * V.b₂ / 12)) / 2⟩
  have hγ : γ • V = V := by
    apply curve_ext
    · simp only [variableChange_a₁, γ, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp
      ring
    · simp only [variableChange_a₂, γ, Units.val_inv_eq_inv_val, Units.val_mk0, b₂]
      field_simp
      ring
    · simp only [variableChange_a₃, γ, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp
      ring
    · simp only [variableChange_c₄, γ, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hw), h₄]
    · simp only [variableChange_c₆, γ, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hw), h₆]
  have h := exists_pointEquiv V γ
  rw [hγ] at h
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun P hP => ?_⟩
  obtain ⟨hx, hy⟩ := hφ P hP
  simp only [γ, Units.val_mk0] at hx hy
  rw [hx, hy]
  constructor <;> ring

theorem point_ext {V : WeierstrassCurve F} {P Q : V.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : 12 * xc P + V.b₂ = 12 * xc Q + V.b₂) (hy : 2 * yc P + V.a₁ * xc P + V.a₃ = 2 * yc Q + V.a₁ * xc Q + V.a₃) : P = Q :=
  pt_ext hP hQ (by linear_combination (1 / 12) * hx) (by linear_combination (1 / 2) * hy - V.a₁ / 24 * hx)

theorem E_fixed {τ : ℍ} {σ : ℤ} (h : (τ : ℂ) ^ 2 + σ * τ + 1 = 0) : (τ : ℂ) ^ 4 * E₄ τ = E₄ τ ∧ (τ : ℂ) ^ 6 * E₆ τ = E₆ τ := by
  have h1 := E₄_smul (specialMat σ) τ
  have h2 := E₆_smul (specialMat σ) τ
  rw [specialMat_smul σ τ h, specialMat_denom] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem level {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (W : WeierstrassCurve K) [W.IsElliptic]
    (τ : ℍ) (hj : jInvariant τ = (W.map (algebraMap K ℂ)).j) (σ : ℤ) (h : (τ : ℂ) ^ 2 + σ * τ + 1 = 0)
    (f : AlgebraicClosure K →ₐ[K] ℂ) (w : AlgebraicClosure K) (hw : f w = τ) (N : ℕ) [NeZero N] :
    Signs W !![-σ, -2; 2, σ] (2 * w + σ) N := by
  obtain ⟨d, hd, h₄, h₆⟩ := exists_E₄_E₆_eq hj
  obtain ⟨e₀, he₀, hx₀⟩ := (W.map (algebraMap K ℂ)).exists_isTorsionBasis τ hd h₄ h₆ N
  obtain ⟨e, he, hf⟩ := IsTorsionBasis.exists_map_eq (W := W) f (e₀ := e₀) he₀
  refine ⟨e, he, fun g M hM => ?_⟩
  have finj : Function.Injective f := f.injective
  have hP : ∀ a, torsionValue N (reduce N (specialMat σ) *ᵥ a) τ = τ ^ 2 * torsionValue N a τ := fun a => by
    have := torsionValue_smul (specialMat σ) a τ
    rwa [specialMat_smul σ τ h, specialMat_denom] at this
  have hu := isUnit_reduce N (specialMat σ)
  have hG : reduce N (specialMat σ) * reduce N (specialMat σ) + σ • reduce N (specialMat σ) + 1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [specialMat, Matrix.mul_apply, Fin.sum_univ_two, -zsmul_eq_mul]
    rw [zsmul_eq_mul]
    ring
  have hX : reduce N !![-σ, -2; 2, σ] = reduce N (specialMat σ) + reduce N (specialMat σ) + σ • 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, zsmul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [specialMat] <;> norm_num
  rw [hX]
  generalize reduce N (specialMat σ) = G at hP hu hG ⊢
  have hw0 : w ≠ 0 := fun h0 => τ.ne_zero (by rw [← hw, h0, map_zero])
  have hww : w ^ 2 + σ * w + 1 = 0 := finj (by
    rw [map_add, map_add, map_mul, map_pow, map_intCast, map_one, map_zero, hw, h])
  obtain ⟨φ, hφ⟩ := exists_aut (W.baseChange (AlgebraicClosure K)) hw0
    (finj (by
      have h1 := (E_fixed h).1
      rw [← h₄, map_c₄, mul_left_comm] at h1
      rw [baseChange, map_c₄, map_mul, map_pow, hw, AlgHom.commutes]
      exact mul_left_cancel₀ (pow_ne_zero _ hd) h1))
    (finj (by
      have h1 := (E_fixed h).2
      rw [← h₆, map_c₆, mul_left_comm] at h1
      rw [baseChange, map_c₆, map_mul, map_pow, hw, AlgHom.commutes]
      exact mul_left_cancel₀ (pow_ne_zero _ hd) h1))
  have b2 : (W.baseChange (AlgebraicClosure K)).b₂ = algebraMap K _ W.b₂ := map_b₂ _ _
  have a1 : (W.baseChange (AlgebraicClosure K)).a₁ = algebraMap K _ W.a₁ := rfl
  have a3 : (W.baseChange (AlgebraicClosure K)).a₃ = algebraMap K _ W.a₃ := rfl
  have φ0 : ∀ P ≠ 0, φ P ≠ 0 := fun P => φ.map_ne_zero_iff.2
  have e0 : ∀ a ≠ 0, e a ≠ 0 := fun a => (map_ne_zero_iff e he.injective).2
  have g0 : ∀ P ≠ 0, ptMap W (g : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) P ≠ 0 := fun P => (map_ne_zero_iff _ (ptMap_injective _)).2
  have Zf : ∀ a ≠ 0, f (12 * xc (e a) + (W.baseChange (AlgebraicClosure K)).b₂) * d ^ 2 = 12 * torsionValue N a τ := fun a ha => by
    obtain ⟨y, hxy, h⟩ := hx₀ a ha
    have hx : f (xc (e a)) = torsionValue N a τ / d ^ 2 - (W.map (algebraMap K ℂ)).b₂ / 12 :=
      (xCoord_ptMap f (e a)).symm.trans (congrArg xc ((hf a).trans h))
    rw [b2, map_add, map_mul, map_ofNat, AlgHom.commutes, hx, map_b₂]
    field_simp
    ring
  have Zg : ∀ P, 12 * xc (ptMap W (g : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) P) + (W.baseChange (AlgebraicClosure K)).b₂ =
      g (12 * xc P + (W.baseChange (AlgebraicClosure K)).b₂) := fun P => by
    rw [xCoord_ptMap, b2, map_add, map_mul, map_ofNat, AlgEquiv.commutes]
    rfl
  have Yg : ∀ P, 2 * yc (ptMap W (g : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) P) + (W.baseChange (AlgebraicClosure K)).a₁ * xc (ptMap W (g : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) P) +
      (W.baseChange (AlgebraicClosure K)).a₃ =
      g (2 * yc P + (W.baseChange (AlgebraicClosure K)).a₁ * xc P + (W.baseChange (AlgebraicClosure K)).a₃) := fun P => by
    rw [xCoord_ptMap, yCoord_ptMap, a1, a3, map_add, map_add, map_mul, map_mul, map_ofNat, AlgEquiv.commutes, AlgEquiv.commutes]
    rfl
  obtain ⟨m1, m2⟩ := matrices e he.injective φ.toAddMonoidHom (ptMap W (g : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)) G M.val (fun a => by
    by_cases ha : a = 0
    · exact .inl (by rw [ha, mulVec_zero, map_zero, map_zero])
    have hGa : G *ᵥ a ≠ 0 := fun h0 => ha (by
      obtain ⟨D, hD⟩ := hu.exists_left_inv
      rw [← one_mulVec a, ← hD, ← mulVec_mulVec, h0, mulVec_zero])
    refine Map.eq_or_eq_neg (φ0 _ (e0 a ha)) (e0 _ hGa) ?_
    have h1 : 12 * xc (φ (e a)) + (W.baseChange (AlgebraicClosure K)).b₂ =
        12 * xc (e (G *ᵥ a)) + (W.baseChange (AlgebraicClosure K)).b₂ := by
      apply finj
      apply mul_right_cancel₀ (pow_ne_zero 2 hd)
      rw [Zf _ hGa, (hφ _ (e0 a ha)).1, map_mul, map_pow, hw, mul_assoc, Zf a ha, hP]
      ring
    change xc (φ (e a)) = _
    linear_combination (1 / 12) * h1) hM
  rw [map_add, map_mul, map_ofNat, map_intCast]
  refine ⟨fun hs => (signs G M.val σ hG).1 (m1 fun P => ?_), fun hs => (signs G M.val σ hG).2 (m2 fun P => ?_)⟩
  · by_cases h0 : P = 0
    · simp only [h0, map_zero]
    have hg : g w = w := by linear_combination (1 / 2) * hs
    change ptMap W _ (φ P) = φ (ptMap W _ P)
    refine point_ext (g0 _ (φ0 P h0)) (φ0 _ (g0 P h0)) ?_ ?_
    · rw [Zg, (hφ _ (g0 P h0)).1, (hφ P h0).1, Zg, map_mul g (w ^ 2), map_pow, hg]
    · rw [Yg, (hφ _ (g0 P h0)).2, (hφ P h0).2, Yg, map_mul g (w ^ 3), map_pow, hg]
  · by_cases h0 : P = 0
    · simp only [h0, map_zero]
    have hg : w * g w = 1 := by linear_combination (w / 2) * hs - hww
    change φ (ptMap W _ (φ P)) = ptMap W _ P
    refine point_ext (φ0 _ (g0 _ (φ0 P h0))) (g0 P h0) ?_ ?_
    · rw [(hφ _ (g0 _ (φ0 P h0))).1, Zg, Zg, (hφ P h0).1, map_mul g (w ^ 2), map_pow, ← mul_assoc, ← mul_pow, hg, one_pow, one_mul]
    · rw [(hφ _ (g0 _ (φ0 P h0))).2, Yg, Yg, (hφ P h0).2, map_mul g (w ^ 3), map_pow, ← mul_assoc, ← mul_pow, hg, one_pow, one_mul]

theorem root (limit : St_limit) {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (e : K →+* ℂ) (α : ℂ)
    (hα : HasComplexMultiplier (W.map e) α) (τ : ℍ) (hj : jInvariant τ = (W.map e).j) (σ : ℤ) (hσ : σ ^ 2 - 4 ≠ 0)
    (h : (τ : ℂ) ^ 2 + σ * τ + 1 = 0) :
    ∃ (D : ℤ) (s : AlgebraicClosure K), D ≠ 0 ∧ s ^ 2 = D ∧ (α ∈ Set.range e ↔ s ∈ Set.range (algebraMap K _)) ∧ Multiplies W D s := by
  obtain ⟨hα, L, hg₂, hg₃, hL⟩ := hα
  let _ : Algebra K ℂ := e.toAlgebra
  let f : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  have finj : Function.Injective f := f.injective
  have fe : ∀ k, f (algebraMap K _ k) = e k := f.commutes
  obtain ⟨d, hd, h₄, h₆⟩ := exists_E₄_E₆_eq hj
  obtain ⟨L', hL', hmem⟩ := exists_isPeriodPair (W.map e) τ hd h₄ h₆
  have hLL : L.lattice = L'.lattice := IsPeriodPair.lattice_eq (W := W.map e) ⟨hg₂, hg₃⟩ hL'
  obtain ⟨X, -, hX⟩ := exists_isIsogeny_of_mul_mem (τ := τ) (τ' := τ) (u := α) (by simpa using hα 0) fun z hz => by
    have := hL _ (hLL ▸ (hmem z).2 hz)
    rw [hLL, mul_left_comm] at this
    exact (hmem _).1 this
  have hc : (X 1 0 : ℂ) ≠ 0 := fun h0 => hα (X 1 1) (by rw [← hX, h0, zero_mul, zero_add])
  obtain ⟨s, hs, hfs⟩ : ∃ s : AlgebraicClosure K, s ^ 2 = ((σ ^ 2 - 4 : ℤ) : AlgebraicClosure K) ∧ f s = 2 * τ + σ := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((σ ^ 2 - 4 : ℤ) : AlgebraicClosure K) two_pos
    have h2 : f s ^ 2 = (2 * τ + σ) ^ 2 := by
      rw [← map_pow, hs, map_intCast]
      push_cast
      linear_combination (-4) * h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact ⟨s, hs, h⟩
    · exact ⟨-s, by rw [neg_sq, hs], by rw [map_neg, h, neg_neg]⟩
  refine ⟨σ ^ 2 - 4, s, hσ, hs, ⟨fun ⟨k, hk⟩ => ⟨2 * ((k - X 1 1) / X 1 0) + σ, finj ?_⟩,
    fun ⟨k, hk⟩ => ⟨X 1 0 * ((k - σ) / 2) + X 1 1, ?_⟩⟩, ?_⟩
  · simp only [fe, hfs, map_add e, map_mul e, map_div₀ e, map_sub e, map_intCast e, map_ofNat e, hk]
    rw [← hX, add_sub_cancel_right, mul_div_cancel_left₀ _ hc]
  · simp only [map_add, map_mul, map_div₀, map_sub, map_intCast, map_ofNat]
    rw [← fe, hk, hfs, ← hX]
    ring
  · have h1 := limit K W !![-σ, -2; 2, σ] (2 * ((s - σ) / 2) + σ) (by simp [Matrix.trace_fin_two])
      (level W τ hj σ h f _ (by rw [map_div₀, map_sub, map_intCast, map_ofNat, hfs]; ring))
    have h2 : -(!![-σ, -2; 2, σ] : Matrix (Fin 2) (Fin 2) ℤ).det = σ ^ 2 - 4 := by
      rw [det_fin_two_of]
      ring
    have h3 : 2 * ((s - σ) / 2) + σ = s := by ring
    rwa [h2, h3] at h1

theorem root_ρ : ((ρ : ℍ) : ℂ) ^ 2 + (1 : ℤ) * (ρ : ℍ) + 1 = 0 := by
  rw [ρ_sq]
  push_cast
  ring

theorem root_I : ((UpperHalfPlane.I : ℍ) : ℂ) ^ 2 + (0 : ℤ) * (UpperHalfPlane.I : ℍ) + 1 = 0 := by
  simp

theorem j_ρ (V : WeierstrassCurve ℂ) [V.IsElliptic] (hV : V.c₄ = 0) : jInvariant ρ = V.j := by
  have hE : E₄ ρ = 0 := by
    have h1 := (E_fixed root_ρ).1.symm
    have h := root_ρ
    push_cast at h
    generalize ((ρ : ℍ) : ℂ) = r at h h1
    linear_combination ((r + 2) / 3) * h1 + (E₄ ρ / 3 * (1 + (r + 2) * r * (r - 1))) * h
  rw [← weierstrassCurve_j, j_eq_zero _ (by rw [weierstrassCurve_c₄, hE]), j_eq_zero _ hV]

theorem j_I (V : WeierstrassCurve ℂ) [V.IsElliptic] (hV : V.c₆ = 0) : jInvariant UpperHalfPlane.I = V.j := by
  have hE : E₆ UpperHalfPlane.I = 0 := by
    have h1 := (E_fixed root_I).2.symm
    have h := root_I
    generalize ((UpperHalfPlane.I : ℍ) : ℂ) = r at h h1
    push_cast at h
    linear_combination (1 / 2) * h1 + (E₆ UpperHalfPlane.I / 2 * (r ^ 4 - r ^ 2 + 1)) * h
  have hjEq1728 : ∀ (V : WeierstrassCurve ℂ) [V.IsElliptic], V.c₆ = 0 → V.j = 1728 := fun V _ hV => by
    have h1 := V.c_relation
    have h2 := V.isUnit_Δ.ne_zero
    rw [hV] at h1
    rw [j_eq, inv_mul_eq_iff_eq_mul₀ h2]
    linear_combination -h1
  rw [← weierstrassCurve_j, hjEq1728 _ (by rw [weierstrassCurve_c₆, hE]), hjEq1728 _ hV]

theorem gaussian : HasComplexMultiplier ⟨0, 0, 0, 1, 0⟩ Complex.I := by
  let V : WeierstrassCurve ℂ := ⟨0, 0, 0, 1, 0⟩
  have : V.IsElliptic := ⟨by
    rw [isUnit_iff_ne_zero]
    norm_num [V, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]⟩
  obtain ⟨d, hd, h₄, h₆⟩ := exists_E₄_E₆_eq (j_I V (by norm_num [V, c₆, b₂, b₄, b₆]))
  obtain ⟨L, hL, hmem⟩ := exists_isPeriodPair V _ hd h₄ h₆
  refine ⟨fun n hn => by simpa using congrArg Complex.im hn, L, hL.1, hL.2, fun ω hω => ?_⟩
  have hc : 2 * (π : ℂ) * d ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 pi_ne_zero)) hd
  rw [← mul_div_cancel₀ ω hc] at hω ⊢
  rw [mul_left_comm]
  exact (hmem _).2 ((mul_mem_lattice_iff Complex.I_ne_zero (E_fixed root_I).1 (E_fixed root_I).2 _).2 ((hmem _).1 hω))

end Special

open Special in
theorem st_special (limit : St_limit) : St_special := by
  refine ⟨gaussian, fun K _ _ W _ e α hα hc => ?_⟩
  rcases hc with hc | hc
  · exact root limit W e α hα ρ (j_ρ _ (by rw [map_c₄, hc, map_zero])) 1 (by norm_num) root_ρ
  · exact root limit W e α hα UpperHalfPlane.I (j_I _ (by rw [map_c₆, hc, map_zero])) 0 (by norm_num) root_I

end MainClauses.ArithmeticGeometry.Law
