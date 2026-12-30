import Gln.GaussianModel.MaassForms.Adelic.Arithmetic
import Gln.GaussianModel.MaassForms.Lamination.Tree.NormsResidueField
noncomputable section
namespace Maass.Lamination
open Adelic
variable {ℓ : ℕ} [Fact ℓ.Prime] {z : ℂ_[ℓ]}

def im (z : ℂ_[ℓ]) : ℝ := Metric.infDist z (Set.range ((↑) : ℚ → ℂ_[ℓ]))

variable (ℓ) in
def 𝔥 : Set ℂ_[ℓ] := {z | 0 < im z}

def num (γ : RationalGLUnitDet ℓ) (z : ℂ_[ℓ]) : ℂ_[ℓ] := (γ.1 0 0 : ℚ) * z + (γ.1 0 1 : ℚ)
def denom (γ : RationalGLUnitDet ℓ) (z : ℂ_[ℓ]) : ℂ_[ℓ] := (γ.1 1 0 : ℚ) * z + (γ.1 1 1 : ℚ)

open Classical in
@[irreducible] def moebius (γ : RationalGLUnitDet ℓ) (z : ℂ_[ℓ]) : ℂ_[ℓ] := if z ∈ 𝔥 ℓ then num γ z / denom γ z else z

theorem im_nonneg (z : ℂ_[ℓ]) : 0 ≤ im z := Metric.infDist_nonneg
theorem im_le (z : ℂ_[ℓ]) (q : ℚ) : im z ≤ ‖z - q‖ := dist_eq_norm z q ▸ Metric.infDist_le_dist_of_mem ⟨q, rfl⟩
theorem Tree.le_im {r} : r ≤ im z ↔ ∀ q : ℚ, r ≤ ‖z - q‖ := by simp [im, Metric.le_infDist (Set.range_nonempty _), dist_eq_norm]
theorem Tree.det_unit (γ : RationalGLUnitDet ℓ) : ‖((γ.1 0 0 : ℚ) * (γ.1 1 1 : ℚ) - (γ.1 0 1 : ℚ) * (γ.1 1 0 : ℚ) : ℂ_[ℓ])‖ = 1 := by
  simpa [Matrix.det_fin_two] using (norm_ratCast _).trans (mem_rationalGLUnitDet.1 γ.2)

theorem Tree.mul_im_le (z : ℂ_[ℓ]) (a b : ℚ) : ‖(a : ℂ_[ℓ])‖ * im z ≤ ‖a * z + b‖ := by
  obtain e | n := eq_or_ne (a : ℂ_[ℓ]) 0
  · simp [e]
  grw [im_le z (-b / a), ← norm_mul]
  exact (congrArg norm (by push_cast; field_simp; ring)).le

theorem Tree.det_mul_im_le (z : ℂ_[ℓ]) (a b c d : ℚ) : ‖(a * d - b * c : ℂ_[ℓ])‖ * im z ≤ ‖a * z + b‖ * ‖c * z + d‖ := by
  have := im_nonneg z
  rw [show (a * d - b * c : ℂ_[ℓ]) = a * (c * z + d) + -(a * z + b) * c by ring]
  grw [IsUltrametricDist.norm_add_le_max (_ * _) (_ * _), max_mul_of_nonneg _ _ this, norm_mul, norm_mul, norm_neg, mul_right_comm, mul_im_le z a b, mul_assoc,
    mul_im_le z c d, max_self]

theorem denom_ne_zero (γ) (h : z ∈ 𝔥 ℓ) : denom γ z ≠ 0 := fun e => by
  have := Tree.det_mul_im_le z (γ.1 0 0) (γ.1 0 1) (γ.1 1 0) (γ.1 1 1)
  rw [Tree.det_unit, ← denom, e] at this
  exact not_le.2 h (by simpa using this)

theorem Tree.le_im_div (γ) (h : z ∈ 𝔥 ℓ) : im z / ‖denom γ z‖ ^ 2 ≤ im (num γ z / denom γ z) := le_im.2 fun q => by
  have n := denom_ne_zero γ h
  rw [div_le_iff₀ (by positivity), sq, ← mul_assoc, ← norm_mul, sub_mul, div_mul_cancel₀ _ n, ← one_mul (im z), ← det_unit γ]
  convert det_mul_im_le z (γ.1 0 0 - q * γ.1 1 0) (γ.1 0 1 - q * γ.1 1 1) (γ.1 1 0) (γ.1 1 1) using 3 <;> simp only [num, denom, Rat.cast_sub, Rat.cast_mul] <;> ring

theorem Tree.div_mem (γ) (h : z ∈ 𝔥 ℓ) : num γ z / denom γ z ∈ 𝔥 ℓ :=
  (div_pos h (pow_pos (norm_pos_iff.2 (denom_ne_zero γ h)) 2)).trans_le (le_im_div γ h)

theorem Tree.num_mul' (γ δ : RationalGLUnitDet ℓ) (z) : num (γ * δ) z = (γ.1 0 0 : ℚ) * num δ z + (γ.1 0 1 : ℚ) * denom δ z := by simp [num, denom, Matrix.mul_apply]; ring
theorem Tree.denom_mul' (γ δ : RationalGLUnitDet ℓ) (z) : denom (γ * δ) z = (γ.1 1 0 : ℚ) * num δ z + (γ.1 1 1 : ℚ) * denom δ z := by simp [num, denom, Matrix.mul_apply]; ring

theorem moebius_one (z : ℂ_[ℓ]) : moebius 1 z = z := by simp [moebius, num, denom]
theorem moebius_mul (γ δ : RationalGLUnitDet ℓ) (z) : moebius (γ * δ) z = moebius γ (moebius δ z) := by
  by_cases h : z ∈ 𝔥 ℓ
  · have := denom_ne_zero δ h
    simp only [moebius, h, Tree.div_mem, ite_true, Tree.num_mul', Tree.denom_mul']
    rw [num.eq_1 γ, denom.eq_1 γ]; field_simp
  · simp [moebius, h]

instance action : MulAction (RationalGLUnitDet ℓ) ℂ_[ℓ] := { smul := moebius, one_smul := moebius_one, mul_smul := moebius_mul }
instance actionSMul : SMul (RationalGLUnitDet ℓ) ℂ_[ℓ] := action.toSMul

variable (ℓ) in
def K (p : Bool) : Subgroup (RationalGLUnitDet ℓ) := stab ℓ p.toInt

variable (ℓ) in
def above (p : Bool) : Set ℂ_[ℓ] := {z | ‖z‖ = ℓ ^ p.toNat ∧ im z = ℓ ^ p.toNat}

def turn (p : Bool) (e : Option (Fin ℓ)) : RationalGLUnitDet ℓ := slToRationalGL (adjacentEdgeMatrix ℓ p e)

def lap (c : Bool → RationalGLUnitDet ℓ → ℝ) (p : Bool) (γ : RationalGLUnitDet ℓ) : ℝ := ∑ e, (c (!p) (γ * turn p e) - c p γ)

def slash (k : ℤ) (f : ℂ_[ℓ] → ℂ_[ℓ]) (γ : RationalGLUnitDet ℓ) (z : ℂ_[ℓ]) : ℂ_[ℓ] := f (γ • z) * denom γ z ^ (-k)

def size (k : ℤ) (f : ℂ_[ℓ] → ℂ_[ℓ]) (z : ℂ_[ℓ]) : ℝ := ‖f z‖ * √(im z) ^ k

def normAt (k : ℤ) (f : ℂ_[ℓ] → ℂ_[ℓ]) (p : Bool) (γ : RationalGLUnitDet ℓ) : ℝ := ⨆ z : above ℓ p, size k f (γ • z.1)

def valAt (k : ℤ) (f : ℂ_[ℓ] → ℂ_[ℓ]) (p : Bool) (γ : RationalGLUnitDet ℓ) : ℝ := -Real.logb ℓ (normAt k f p γ)

def share (x : ℂ_[ℓ]) (p : Bool) (γ : RationalGLUnitDet ℓ) : ℝ := -lap (valAt 0 (· - x)) p γ

def field (α : RationalGLUnitDet ℓ) (z : ℂ_[ℓ]) : ℂ_[ℓ] := z * denom α z - num α z

def depth (α : RationalGLUnitDet ℓ) (p : Bool) (γ : RationalGLUnitDet ℓ) : ℝ := max (valAt (-2) (field α) p γ) 0

end Maass.Lamination
