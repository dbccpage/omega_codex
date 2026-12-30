import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.SemisimplicitySteps

set_option autoImplicit false

noncomputable section

open Matrix Map UpperHalfPlane ModularForm Modular WeierstrassCurve
open scoped MatrixGroups Classical

namespace MainClauses.ArithmeticGeometry.Elliptic

theorem special_sign {N : ℕ} [NeZero N] {τ : ℍ} {A B : MatMod N} (hA : IsUnit A) (hB : IsUnit B)
    (h : ∀ a, torsionValue N (A *ᵥ a) τ = torsionValue N (B *ᵥ a) τ) : A = B ∨ A = -B := by
  have z : ∀ C : MatMod N, IsUnit C → ∀ a, C *ᵥ a = 0 ↔ a = 0 := fun C hC a => by
    refine ⟨fun h0 => ?_, fun h0 => by rw [h0, mulVec_zero]⟩
    obtain ⟨D, hD⟩ := hC.exists_left_inv
    rw [← one_mulVec a, ← hD, ← mulVec_mulVec, h0, mulVec_zero]
  exact eq_or_eq_neg_of_separates (fun a => (z A hA a).trans (z B hB a).symm)
    (r := fun a b => torsionValue N a τ = torsionValue N b τ)
    (fun a ha b hb hr => (torsionValue_eq_iff ha hb).1 hr) h

theorem special_core {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (W : WeierstrassCurve K) [W.IsElliptic]
    (τ : ℍ) (hj : jInvariant τ = (W.map (algebraMap K ℂ)).j) (γ : SL(2, ℤ)) (u : ℂ) (t : ℤ) (hu : u ^ 2 - t * u + 1 = 0)
    (N : ℕ) [NeZero N] (hP : ∀ a, torsionValue N (reduce N γ *ᵥ a) τ = u * torsionValue N a τ) :
    Normalises W γ N := by
  obtain ⟨d, hd, h₄, h₆⟩ := exists_E₄_E₆_eq hj
  obtain ⟨e₀, he₀, hx₀⟩ := (W.map (algebraMap K ℂ)).exists_isTorsionBasis τ hd h₄ h₆ N
  let f : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  obtain ⟨e, he, hf⟩ := IsTorsionBasis.exists_map_eq (W := W) f (e₀ := e₀) he₀
  refine ⟨e, he, fun g M hM => ?_⟩
  have hG := isUnit_reduce N γ
  generalize reduce N γ = G at hP hG ⊢
  let Z : Pt W (AlgebraicClosure K) → AlgebraicClosure K := fun Q => match Q with
    | .zero => 0
    | .some x _ _ => 12 * x + algebraMap K _ W.b₂
  have Zg : ∀ Q, Z (ptMap W (g : _ →ₐ[K] _) Q) = g (Z Q) := by
    rintro (_ | ⟨x, y, h⟩)
    · exact (map_zero g).symm
    · change 12 * g x + algebraMap K _ W.b₂ = g (12 * x + algebraMap K _ W.b₂)
      rw [map_add, map_mul, map_ofNat, AlgEquiv.commutes]
  have Zf : ∀ a, f (Z (e a)) * d ^ 2 = 12 * torsionValue N a τ := fun a => by
    by_cases ha : a = 0
    · rw [ha, map_zero e, torsionValue_zero]
      change f 0 * _ = _
      simp
    obtain ⟨y, hxy, h⟩ := hx₀ a ha
    have h' := (hf a).trans h
    generalize e a = Q at h'
    rcases Q with _ | ⟨x, y', h''⟩
    · cases h'
    · have hx : f x = torsionValue N a τ / d ^ 2 - (W.map (algebraMap K ℂ)).b₂ / 12 := by
        rw [Affine.Point.map_some] at h'
        injection h'
      change f (12 * x + algebraMap K _ W.b₂) * _ = _
      rw [map_add, map_mul, map_ofNat, AlgHom.commutes, hx, map_b₂]
      field_simp
      ring
  obtain ⟨s, hs, hfs⟩ : ∃ s : AlgebraicClosure K, s ^ 2 = (t : AlgebraicClosure K) ^ 2 - 4 ∧ f s = 2 * u - t := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((t : AlgebraicClosure K) ^ 2 - 4) two_pos
    have h2 : f s ^ 2 = (2 * u - t) ^ 2 := by
      rw [← map_pow, hs, map_sub, map_pow, map_intCast, map_ofNat]
      linear_combination (-4) * hu
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact ⟨s, hs, h⟩
    · exact ⟨-s, by rw [neg_sq, hs], by rw [map_neg, h, neg_neg]⟩
  have hgs : g s = s ∨ g s = -s := sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [← map_pow, hs, map_sub, map_pow, map_intCast, map_ofNat])
  have Zγ : ∀ a, 2 * Z (e (G *ᵥ a)) = (t + s) * Z (e a) := fun a => by
    apply f.injective
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    change f _ * _ = f _ * _
    rw [map_mul, map_mul, map_add, map_intCast, map_ofNat, hfs, mul_assoc, mul_assoc, Zf, Zf, hP]
    ring
  have step : ∀ a, 2 * torsionValue N ((M.val * G) *ᵥ a) τ = (t + f (g s)) * torsionValue N (M.val *ᵥ a) τ := fun a => by
    have h1 := congrArg g (Zγ a)
    rw [map_mul, map_mul, map_add, map_intCast, map_ofNat, ← Zg, ← Zg, hM, hM, mulVec_mulVec] at h1
    have h2 := congrArg f h1
    rw [map_mul, map_mul, map_add, map_intCast, map_ofNat] at h2
    linear_combination (d ^ 2 / 12) * h2 - (1 / 6) * Zf ((M.val * G) *ᵥ a) + ((t + f (g s)) / 12) * Zf (M.val *ᵥ a)
  have hMM : M.val * M⁻¹.val = 1 := M.mul_inv
  rcases hgs with h | h
  · have := special_sign (τ := τ) (M.isUnit.mul hG) (hG.mul M.isUnit) fun a => by
      have h1 := step a
      rw [h, hfs] at h1
      rw [← mulVec_mulVec a G, hP]
      linear_combination (1 / 2) * h1
    rcases this with h1 | h1
    · rw [h1, mul_assoc, hMM, mul_one]
    · rw [h1, neg_mul, mul_assoc, hMM, mul_one]
      exact (Commute.refl G).neg_left
  · have := special_sign (τ := τ) (hG.mul (M.isUnit.mul hG)) M.isUnit fun a => by
      have h1 := step a
      rw [h, map_neg, hfs] at h1
      rw [← mulVec_mulVec a G, hP]
      linear_combination (u / 2) * h1 - torsionValue N (M.val *ᵥ a) τ * hu
    apply hG.mul_left_cancel
    rw [← mul_assoc G (_ * _) G]
    rcases this with h1 | h1
    · rw [← mul_assoc G (M.val * G), h1, hMM, one_mul, mul_one]
    · rw [← mul_assoc G (M.val * G), h1, neg_mul, hMM, neg_mul, mul_neg, one_mul, mul_one]

def specialMat (s : ℤ) : SL(2, ℤ) := ⟨!![-s, -1; 1, 0], by simp [det_fin_two]⟩

theorem specialMat_denom (s : ℤ) (τ : ℍ) : denom (specialMat s) τ = τ := by
  rw [ModularGroup.denom_apply]
  simp [specialMat]

theorem specialMat_smul (s : ℤ) (τ : ℍ) (h : (τ : ℂ) ^ 2 + s * τ + 1 = 0) : specialMat s • τ = τ := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have e00 : specialMat s 0 0 = -s := rfl
  have e01 : specialMat s 0 1 = -1 := rfl
  have e10 : specialMat s 1 0 = 1 := rfl
  have e11 : specialMat s 1 1 = 0 := rfl
  rw [e00, e01, e10, e11, div_eq_iff (by simpa using τ.ne_zero)]
  simp only [eq_intCast]
  push_cast
  linear_combination -h

theorem special_root {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (W : WeierstrassCurve K) [W.IsElliptic]
    (τ : ℍ) (hj : jInvariant τ = (W.map (algebraMap K ℂ)).j) (s : ℤ) (h : (τ : ℂ) ^ 2 + s * τ + 1 = 0)
    (N : ℕ) [NeZero N] : Normalises W (specialMat s) N :=
  special_core W τ hj (specialMat s) ((τ : ℂ) ^ 2) (s ^ 2 - 2)
    (by push_cast; linear_combination ((τ : ℂ) ^ 2 - s * τ + 1) * h) N fun a => by
      have := torsionValue_smul (specialMat s) a τ
      rwa [specialMat_smul s τ h, specialMat_denom] at this

theorem st_special : St_special := by
  intro K _ _ W _ hc
  obtain ⟨ι⟩ : Nonempty (K →+* ℂ) := inferInstance
  let _ : Algebra K ℂ := ι.toAlgebra
  rcases hc with hc | hc
  · have h : ((ρ : ℍ) : ℂ) ^ 2 + (1 : ℤ) * (ρ : ℍ) + 1 = 0 := by
      rw [ρ_sq]; push_cast; ring
    have hE : E₄ ρ = 0 := by
      have h1 := E₄_smul (specialMat 1) ρ
      rw [specialMat_smul 1 ρ h, specialMat_denom] at h1
      push_cast at h
      generalize ((ρ : ℍ) : ℂ) = r at h h1
      linear_combination ((r + 2) / 3) * h1 + (E₄ ρ / 3 * (1 + (r + 2) * r * (r - 1))) * h
    refine ⟨specialMat 1, by simp [specialMat, det_fin_two, Matrix.trace_fin_two], fun N _ => special_root W ρ ?_ 1 h N⟩
    rw [← weierstrassCurve_j, j_eq_zero _ (by rw [weierstrassCurve_c₄, hE]), j_eq_zero _ (by rw [map_c₄, hc, map_zero])]
  · have h : ((UpperHalfPlane.I : ℍ) : ℂ) ^ 2 + (0 : ℤ) * (UpperHalfPlane.I : ℍ) + 1 = 0 := by
      simp
    have hE : E₆ UpperHalfPlane.I = 0 := by
      have h1 := E₆_smul (specialMat 0) UpperHalfPlane.I
      rw [specialMat_smul 0 _ h, specialMat_denom] at h1
      generalize ((UpperHalfPlane.I : ℍ) : ℂ) = r at h h1
      push_cast at h
      linear_combination (1 / 2) * h1 + (E₆ UpperHalfPlane.I / 2 * (r ^ 4 - r ^ 2 + 1)) * h
    have hjEq1728 : ∀ (V : WeierstrassCurve ℂ) [V.IsElliptic], V.c₆ = 0 → V.j = 1728 := fun V _ hV => by
      have h1 := V.c_relation
      have h2 := V.isUnit_Δ.ne_zero
      rw [hV] at h1
      rw [j_eq, inv_mul_eq_iff_eq_mul₀ h2]
      linear_combination -h1
    refine ⟨specialMat 0, by simp [specialMat, det_fin_two, Matrix.trace_fin_two], fun N _ => special_root W UpperHalfPlane.I ?_ 0 h N⟩
    rw [← weierstrassCurve_j, hjEq1728 _ (by rw [weierstrassCurve_c₆, hE]), hjEq1728 _ (by rw [map_c₆, hc, map_zero])]

end MainClauses.ArithmeticGeometry.Elliptic
