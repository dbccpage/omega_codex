import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.G PadicHodge.Z PadicHodge.W Matrix

namespace SemistableCompatibility.InvariantBasisMinorOrder
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem invariantMinorsFiltrationBound_holds : SemistableCompatibility.T.InvariantMinorsFiltrationBound p := by
  intro n H ρ M d _ hD hM hd i r c δ
  have hρ := hD.1
  let W : GL (Fin n) (_root_.PadicHodge.Qp p ⊗[ℤ_[p]] _root_.PadicHodge.BdR p) := _root_.Matrix.GeneralLinearGroup.map (coeffTensorMap (_root_.PadicHodge.Qp p) κT).toRingHom d
  have hW : ∀ g ∈ H, act _root_.PadicHodge.σD ρ g W.val = W.val := fun g hg => by
    have := congrArg (·.map (coeffTensorMap (_root_.PadicHodge.Qp p) κT)) (hd g hg)
    simp only [acT, Matrix.map_mul, _root_.Matrix.map_map, Function.comp_def, cmap_tmap_eq_tmap_cmap (κT_σ g), AlgHom.commutes] at this
    exact this
  obtain ⟨γ, N, a, h1, h2⟩ := deRham_exists_diagonal_tU_pow_form hρ W hW δ⁻¹
  rw [inv_inv] at h1
  have h3 := hasHodgeTateWeights_unique (h2.has hρ) (hM δ⁻¹)
  have h4 : d.val.map (evT δ) = N.val.map (dD p) *
      (diagonal (fun l => (tU p ^ a l).val) * γ⁻¹.val.map (fZ p)) := by
    rw [← mul_assoc, ← h1, mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
      mul_one]
    rfl
  have g1 : ∀ k l, (N.val.map (dD p)) k l ∈ (dD p).range := fun k l => ⟨N.val k l, rfl⟩
  have g2 : ∀ k l, (γ⁻¹.val.map (fZ p)) k l ∈ (dD p).range := fun k l => ⟨fD p (γ⁻¹.val k l), rfl⟩
  have g3 : (tU p).val ∈ (dD p).range := ⟨_, (tUnit_bdR_val (p := p)).symm⟩
  obtain ⟨x, ⟨y, rfl⟩, e⟩ := SmallestWeightMinors.minor_shape (dD p).range (tU p) g3 g1 g2 a i r c
  refine ⟨y, ?_⟩
  rw [← h3, ← e, ← h4, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]

end
end SemistableCompatibility.InvariantBasisMinorOrder
