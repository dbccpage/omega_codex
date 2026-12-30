import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.HeckeAction
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}

theorem exists_smith {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (A : Matrix (Fin n) (Fin n) R)
    (h : A.det ≠ 0) : ∃ (P Q : GL (Fin n) R) (d : Fin n → R), A = P.1 * Matrix.diagonal d * Q.1 := by
  let b := Pi.basisFun R (Fin n)
  have inj : Function.Injective (Matrix.toLin' A) :=
    (injective_iff_map_eq_zero _).2 fun x hx => Matrix.eq_zero_of_mulVec_eq_zero h hx
  let e := LinearEquiv.ofInjective _ inj
  obtain ⟨b₁, d, b₂, hb⟩ := Submodule.exists_smith_normal_form_of_rank_eq b e.finrank_eq.symm
  let b₃ := b₂.map e.symm
  have hd : LinearMap.toMatrix b₃ b₁ (Matrix.toLin' A) = Matrix.diagonal d := by
    ext i j
    have : Matrix.toLin' A (b₃ j) = d j • b₁ j := (congrArg Subtype.val (e.apply_symm_apply (b₂ j))).trans (hb j)
    rw [LinearMap.toMatrix_apply, this]
    by_cases hij : i = j <;> simp [hij]
  refine ⟨⟨b.toMatrix b₁, b₁.toMatrix b, by simp, by simp⟩, ⟨b₃.toMatrix b, b.toMatrix b₃, by simp, by simp⟩, d, ?_⟩
  rw [← hd, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  simp [b]

theorem exists_transpose_eq {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (A : Matrix (Fin n) (Fin n) R)
    (h : A.det ≠ 0) : ∃ P Q : GL (Fin n) R, Aᵀ = P.1 * A * Q.1 := by
  obtain ⟨P, Q, d, rfl⟩ := exists_smith A h
  have u (P : GL (Fin n) R) : IsUnit P.1ᵀ := (Matrix.isUnit_transpose _).2 P.isUnit
  refine ⟨(u Q).unit * P⁻¹, Q⁻¹ * (u P).unit, ?_⟩
  simp only [Units.val_mul, IsUnit.unit_spec, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left,
    Matrix.transpose_mul, Matrix.diagonal_transpose]

theorem exists_lift (P : GL (Fin n) (v.adicCompletionIntegers k)) :
    ∃ κ ∈ Cong k n {v} 0, (locPart v κ).1 = P.1.map (v.adicCompletionIntegers k).subtype := by
  obtain ⟨κ, h, e⟩ := exists_locPart_eq v (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype P)
  have int (κ : G k n) (P) (e : locPart v κ = Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype P) (i j) :
      Divides v 0 (κ i j) := by
    rw [Divides, ← locPart_apply, e]
    exact (P i j).2
  exact ⟨κ, mem_Cong_single.2 ⟨h, hasOrder_zero_iff.2 ⟨int κ P e, int κ⁻¹ P⁻¹ (by rw [map_inv, e, map_inv])⟩⟩, by rw [e]; rfl⟩

theorem exists_transp_eq {a : G k n} (h : a ∈ orderSet n v j) :
    ∃ κ ∈ Cong k n {v} 0, ∃ κ' ∈ Cong k n {v} 0, transp a = κ * a * κ' := by
  let A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := .of fun i j => ⟨(a i j).2 v, h.2.1 i j⟩
  have hA : A.map (v.adicCompletionIntegers k).subtype = (locPart v a).1 := rfl
  have det : A.det ≠ 0 := fun e => by
    have e1 : a.1.det.2 v = (locPart v a).1.det := (compAt v).map_det a.1
    have e2 := (v.adicCompletionIntegers k).subtype.map_det A
    have := h.2.2
    rw [RingHom.mapMatrix_apply, hA, e, map_zero] at e2
    rw [e1, ← e2, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  obtain ⟨P, Q, e⟩ := exists_transpose_eq A det
  obtain ⟨κ, hκ, eP⟩ := exists_lift P
  obtain ⟨κ', hκ', eQ⟩ := exists_lift Q
  refine ⟨κ, hκ, κ', hκ', ext_agree fun w => ?_⟩
  by_cases hw : w = some v
  · subst hw
    rw [agree_some_iff, map_mul, map_mul, Units.ext_iff, Units.val_mul, Units.val_mul, eP, eQ, ← hA, ← Matrix.map_mul,
      ← Matrix.map_mul, ← e]
    rfl
  · have : κ * a * κ' ∈ SubgroupAtPlaces k n {some v} := mul_mem (mul_mem (mem_Cong_single.1 hκ).1 h.1) (mem_Cong_single.1 hκ').1
    exact (transp_mem_At h.1 w hw).trans (this w hw).symm

end AutomorphicGLn.Family.HeckeAction
