import Gln.GaussianModel.RankTwo.Planes.Codes.ColouredCells
import Gln.GaussianModel.RankTwo.Planes.PascalLattice.SublatticePolynomials

noncomputable section
namespace RankTwoForms.Planes.Codes
open Lattices Pascal Matrix
open Letters (Level arch)
open scoped MatrixGroups
variable {P Q : Board}

theorem colour_mul {n} (k : Level n) {u : Level n} {A : Matrix _ _ FldInt} (e : u.1 = A.map Letters.residue) (a) : colour (k * u) a = colour k (A *ᵥ a) := by
  rw [colour, Units.val_mul, ← mulVec_mulVec, colour, e]; congr 1

theorem site_mulVec {A : Matrix _ _ FldInt} (e : Q.axes * A.map (toArch ·) = P.axes) (N a) : site Q N (A *ᵥ a) = site P N a := by
  rw [site, site, ← e, ← mulVec_mulVec]; congr 2; ext1; simp [mulVec, dotProduct]

theorem exists_inverse {A : Matrix _ _ FldInt} (pts : ∀ t ∈ Q.pts, ∃ a ∈ P.pts, A *ᵥ a = t) (ax : Q.axes * A.map (toArch ·) = P.axes) (wt : P.Weights Q A) :
    A.mulVec.Injective ∧ ∃ (k : ℕ) (C : _), Q.Weights P C ∧ ∀ a, C *ᵥ A *ᵥ a = auxMu ^ k • a := by
  have det : A.det ≠ 0 := fun z => (isUnit_axes P).ne_zero <| by
    rw [← ax, det_mul]; exact mul_eq_zero_of_right _ (by rw [det_fin_two] at z ⊢; simp only [map_apply, ← map_mul, ← map_sub, z, map_zero])
  have inj : Function.Injective A.mulVec := fun _ _ e => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero det (by rw [mulVec_sub, e, sub_self]))
  obtain ⟨k, o⟩ := Ample.out (Λ := Q.pts)
  choose C _ E using fun j => pts _ (o (Pi.single j 1))
  replace E : A * (of C)ᵀ = auxMu ^ k • 1 := Matrix.ext fun i j => (congrFun (E j) i).trans (by simp [one_apply, Pi.single_apply])
  exact ⟨inj, k, _, wt.symm det E, fun a => inj (by rw [mulVec_mulVec, E, smul_mulVec, one_mulVec, mulVec_smul])⟩

theorem norm_root_le : ∃ C > 0, ∀ s : Leg, ‖s.root‖ ≤ Real.exp (C * ‖s‖) ∧ ‖s.root - 1‖ ≤ Real.exp (C * ‖s‖) - 1 := by
  obtain ⟨C, p, H⟩ := dil_le_exp
  refine ⟨C + C, by positivity, fun s => ?_⟩
  have : ‖s.root - 1‖ ≤ move (dil s) := by simpa [move, coe_dil] using abs_le_nrm ((dil s).1 - 1) 0 0
  grw [(H s).2] at this
  rw [add_mul, Real.exp_add]
  constructor <;> linarith [sq_nonneg (Real.exp (C * ‖s‖) - 1), norm_sub_norm_le s.root 1, norm_one (α := Adele)]

theorem exists_speed : ∃ C ≥ 0, ∀ {P Q : Board} {v a b} {h r : ℝ} {N x}, ‖a‖ ≤ h → ‖b‖ ≤ h → move v ≤ h → h ≤ 1 → Q.B = v * P.B → Q.area = a * b * P.area → (∀ j, |coord (site P N x) j| ≤ r) →
    ∀ j, |coord (site Q N x) j - coord (site P N x) j| ≤ C * h * r := by
  obtain ⟨C, p, H⟩ := norm_root_le
  have := Adele.cellSize_pos
  refine ⟨Adele.cellSize ^ 2 * (C * 2 + 1) * Real.exp (C * 2), by positivity, fun {P Q v a b h r N x} ka kb kv l eB eA o j => ?_⟩
  have z := (norm_nonneg' _).trans ka
  have k : ‖(a * b)⁻¹‖ ≤ 2 * h := by grw [norm_inv', norm_mul_le', ka, kb, two_mul]
  obtain ⟨c₁, c₂⟩ := H (a * b)⁻¹
  grw [k, ← norm_fst_le, ← mul_assoc] at c₁ c₂
  replace p := mul_pos p two_pos; clear H; generalize C * 2 = C at *
  replace c₂ := c₂.trans (show _ ≤ C * h * Real.exp (C * h) by
    nlinarith [Real.add_one_le_exp (-(C * h)), Real.exp_pos (C * h), show Real.exp (-(C * h)) * Real.exp (C * h) = 1 by simp [← Real.exp_add]])
  grw [show Real.exp (C * h) ≤ Real.exp C by grw [l, mul_one]] at c₁ c₂
  have d : ‖(arch v - 1) *ᵥ site P N x‖ ≤ h * ‖site P N x‖ := by
    grw [Codes.norm_mulVec_le, ← kv, move, nrm]; gcongr with i _ j
    exact le_of_eq_of_le (by by_cases i = j <;> simp [*]) (norm_fst_le _)
  have e : site Q N x - site P N x = ((a * b)⁻¹.root - 1).1 • site P N x + (a * b)⁻¹.root.1 • (arch v - 1) *ᵥ site P N x := by
    rw [sub_mulVec, one_mulVec]; ext1 j
    simp only [site, axes, eA, eB, mul_inv, Leg.root_mul, Matrix.smul_apply, Algebra.smul_def (R := ℝ) (A := Arch), mulVec, dotProduct, Fin.sum_univ_two, mul_entry, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Prod.fst_mul, Prod.fst_add, Prod.fst_sub, Prod.fst_one, Letters.arch_apply]
    ring
  rw [← Pi.sub_apply, ← map_sub, e]
  grw [abs_coord_le, norm_add_le, norm_smul_le, norm_smul_le, c₁, c₂, d, norm_le_of_coord o]
  exact le_of_eq (by ring)

def speed : ℝ := exists_speed.choose

theorem speed_nonneg : 0 ≤ speed := exists_speed.choose_spec.1

end RankTwoForms.Planes.Codes
