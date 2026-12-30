import Gln.GaussianModel.SteinbergForms.Crossing.GramMatrix
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Main

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Matrix Descent Cyc

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {𝓜 : Model 𝔰} {e : 𝔾c → ℝ} {N : ℕ}

variable (𝔰 N) in
@[simps] def toSym : levelPairs C N →* 𝔰.Sym where
  toFun s := ⟨((1, s.1.1), s.1.2), 𝔰.pair_mem s.2.1 s.2.2.1⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (by simp)

theorem eventually_conj_mem {V : Set LeafGroup} (n : V ∈ 𝓝 1) : ∀ᶠ u in 𝓝 1, ∀ h ∈ steady N, LeafGroup.conj (Full.toAddr h) u ∈ V := by
  refine ((isCompact_level (B := D) (S := ∅) (N := N)).eventually_forall_of_forall_eventually (x₀ := (1 : LeafGroup)) (P := fun u h => LeafGroup.conj (Full.toAddr h) u ∈ V) fun h _ =>
    (LeafGroup.continuous_conj₂.comp (f := fun x : LeafGroup × (Full D)ˣ => (Full.toAddr x.2, x.1)) (by fun_prop)).tendsto' _ _ (map_one _) n).mono ?_
  rintro u l _ ⟨-, z, k, m, rfl⟩
  rw [map_mul, LeafGroup.conj_mul, Model.conj_central]; exact l k m

variable {B : Basis 𝓜 e} {ρ : levelPairs C N →* Matrix (Fin B.r) (Fin B.r) ℝ} (h : B.Represents (toSym 𝔰 N) ρ)

def shrink (s : levelPairs C N) : ℝ := Real.exp (-(3 * m / 2) * C.Z.pos s.1.1)

include h in
theorem transpose_mul_inv (s) : (shrink s • ρ s)ᵀ * B.matrix⁻¹ * (shrink s • ρ s) = B.matrix⁻¹ := by
  have u := B.det_ne.isUnit
  have k : (shrink s • ρ s) * B.matrix * (shrink s • ρ s)ᵀ = B.matrix := by
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, h.multiplies, smul_smul]
    convert one_smul ℝ B.matrix
    simp [shrink, DimGroup.vol, ← Real.exp_nat_mul, ← Real.exp_add]; ring
  generalize shrink s • ρ s = a at k
  refine (inv_eq_right_inv ?_).symm
  rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, ← mul_assoc, k]; exact mul_nonsing_inv _ u

abbrev classes : Classes C N where
  ι := Fin B.r
  dot := Matrix.toLinearMapₛₗ₂' ℂ _ _ (B.matrix⁻¹.map Complex.ofReal)
  ρ := Complex.ofRealHom.mapMatrix.toMonoidHom.comp ⟨⟨fun s => shrink s • ρ s, by simp [shrink]⟩, fun s t => by
    simp [shrink, C.Z.pos_mul, mul_add, Real.exp_add, smul_smul, mul_comm]⟩
  continuous := Continuous.matrix_map (Continuous.smul (by unfold shrink; fun_prop) h.continuous) Complex.continuous_ofReal
  dot_act s v w := by
    have k (M : Matrix _ _ ℂ) (v w : Fin B.r → ℂ) : Matrix.toLinearMapₛₗ₂' ℂ (starRingEnd ℂ) (.id ℂ) M v w = star v ⬝ᵥ M *ᵥ w := by
      simp [toLinearMapₛₗ₂'_apply, dotProduct, mulVec, Finset.mul_sum, mul_comm (w _)]
    rw [k, k, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    conv_rhs => rw [← transpose_mul_inv h s]
    congr 2; ext
    change (((shrink s • ρ s).map Complex.ofReal)ᴴ * B.matrix⁻¹.map Complex.ofReal * (shrink s • ρ s).map Complex.ofReal) _ _ = _
    generalize shrink s • ρ s = a; simp [mul_apply]

theorem classes_dot (v w) : (classes h).dot v w = ∑ a, ∑ b, Star.star (v a) * B.matrix⁻¹ a b * w b := by
  simp [toLinearMapₛₗ₂'_apply, mul_assoc, mul_comm (w _)]

theorem classes_act (s v a) : ((classes h).ρ s *ᵥ v) a = shrink s * ∑ b, ρ s a b * v b := by simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

end SteinbergForms.Crossing
