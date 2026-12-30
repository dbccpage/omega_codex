import Gln.ZilberPink.SiegelEffective.PeriodMatrixEstimates.WeightedBounds

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.P
open SiegelZilberPink Matrix Complex
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
variable {g M : ℕ} {w w' : SymmetricCoordinateSpace g → ℝ} {f f' : SymmetricCoordinateSpace g → ℂ} {n n' a b c : ℤ} {F F' : SymmetricCoordinateSpace g → Pt g} {v : SymmetricCoordinateSpace g}

namespace SymmetricMatrixEstimates

variable (tm : TM)
include tm

theorem blocks {D H Ψ : SymmetricCoordinateSpace g → Pt g} (hD : Mx (-15) 0 (-1) D) (hH : Mx (-14) (-1) (-1) H) (hΨ : Mx (-15) 0 0 Ψ) :
    (∀ v ∈ SiegelReducedSet g, (1 + D v).det ≠ 0) ∧ ∀ i j, Tm (fun _ => 4) fun v : SymmetricCoordinateSpace g =>
      ((fromBlocks 1 (sym v) 0 1 : Mat g ℂ) * (fromBlocks 1 0 (H v) 1 : Mat g ℂ) *
        (fromBlocks (1 + D v)⁻¹ 0 0 (1 + D v)ᵀ : Mat g ℂ) * (fromBlocks 1 (-(sym v + Ψ v)) 0 1 : Mat g ℂ)) i j := by
  have N := (nn_real g).2
  obtain ⟨d, A⟩ := (tm g 0 0 0 0).2.2.2 D fun i j => by simpa using ((hD.up tm).le tm : Mx (-1) 0 0 D) i j
  have A' : Mx 1 0 0 fun v => (1 + D v)⁻¹ := fun i j => mono tm (A i j) fun _ _ => by
    simpa using show (2 : ℝ) ≤ nn g by linarith
  have τ : Mx 3 0 1 (sym (g := g)) := .step tm (n := 2) (κ := 3) (by linarith) fun i j => by
    simpa [zpow_ofNat, mul_assoc] using (tm g 0 0 0 0).2.1 i j
  have σ : Mx 4 1 0 fun v => sym v + Ψ v :=
    .add tm (n := 3) (fun i j => by simpa only [transpose_apply, sym_T _ i j] using τ.T i j) ((hΨ.up' tm).le tm)
  have R : Mx (-8) 0 0 _ := A'.mul tm (hD.mul tm σ : Mx (-10) 0 0 _)
  have U : Mx (-10) 0 (-1) _ := τ.mul tm hH
  have H' : Mx (-10) 0 0 H := (hH.up tm).up' tm
  have c₁ : Mx 0 0 0 _ := (U.up tm).mul tm A'
  have c₂ : Mx 0 0 0 _ := (((τ.mul tm hD.T : Mx (-4) 0 0 _).sub tm (hΨ.le tm) : Mx (-3) 0 0 _).sub tm (U.mul tm σ) :
    Mx (-2) 0 0 _).add tm ((R.le tm : Mx (-3) 0 0 _).add tm ((U.up tm).mul tm R))
  have c₃ : Mx 0 0 0 _ := H'.mul tm A'
  have c₄ : Mx 0 0 0 _ := (((hD.T.up' tm).le tm : Mx (-7) 0 0 _).sub tm ((hH.mul tm σ : Mx (-9) (-1) 0 _).up' tm) :
    Mx (-1) 0 0 _).add tm (H'.mul tm R)
  have e : ∀ v ∈ SiegelReducedSet g, ∀ S, (1 + D v)⁻¹ * S = S - (1 + D v)⁻¹ * (D v * S) := fun v hv S => by
    rw [eq_sub_iff_add_eq, ← Matrix.mul_add, ← one_add_mul, nonsing_inv_mul_cancel_left _ _ (Ne.isUnit (d v hv))]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  refine ⟨d, ?_⟩
  rintro (i | i) (j | j)
  · exact congr tm (mono tm (add tm (A i j) (c₁ i j)) fun _ _ => by norm_num) fun v _ => by
      rw [fromBlocks_apply₁₁, one_add_mul, Matrix.add_apply]
  · refine congr tm (mono tm (c₂ i j) fun _ _ => by norm_num) fun v hv => ?_
    rw [fromBlocks_apply₁₂]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (1 + _), e v hv (_ + _), transpose_add, transpose_one]
    noncomm_ring
  · exact mono tm (c₃ i j) fun _ _ => by norm_num
  · refine congr tm (mono tm (add tm (const tm ((1 : Pt g) i j)) (c₄ i j)) fun _ _ => by
      rw [one_apply]; split_ifs <;> norm_num) fun v hv => ?_
    rw [fromBlocks_apply₂₂, ← Matrix.add_apply]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (H v) _ (_ + _), e v hv (_ + _), transpose_add, transpose_one]
    noncomm_ring

end SymmetricMatrixEstimates
end SiegelEffective.P
