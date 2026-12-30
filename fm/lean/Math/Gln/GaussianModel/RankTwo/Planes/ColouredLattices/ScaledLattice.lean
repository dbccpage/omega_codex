import Gln.GaussianModel.RankTwo.Planes.Equivalences
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.Colouring

noncomputable section
namespace RankTwoForms.Planes
open Lattices Matrix
open GaussianFoundations.Motives (Qbar)

structure Board where
  B : G
  (s w : Leg)
  α : Qbar
  area : Leg
  ideal : Fin 2 → Ideal FldInt
  aux : ∃ k, ∀ j, auxMu ^ k ∈ ideal j
  volume : archNorm area.val.1 = (∏ j, (ideal j).absNorm : ℕ) * (s * w : ℝ)

namespace Board
variable (P Q : Board)

@[reducible] def free (B : G) (r : Leg) (z : r.cls = 0) : Board := ⟨B, r, 1, 0, r, ⊤, by simp, by simp [Leg.archNorm_val, z, auxNorm]⟩

def pts : Submodule FldInt (Fin 2 → FldInt) := .pi .univ P.ideal

theorem mem_pts {P : Board} {a} : a ∈ P.pts ↔ ∀ j, a j ∈ P.ideal j := by simp [pts]
@[simp] theorem pts_free (B r z) : (free B r z).pts = ⊤ := Submodule.pi_top _

def axes : Matrix (Fin 2) (Fin 2) Arch := P.area⁻¹.root.1 • Letters.arch P.B

def Bound (l : ℝ) : Prop := ∃ (x : Fld) (c : ℝ), x ≠ 0 ∧ 1 ≤ c ∧ (∀ j, ∀ a ∈ P.ideal j, ∃ b : FldInt, x * a = b) ∧
  ‖toArch x * P.area.root.1‖ ≤ c * fldRoot (P.s * P.w) ∧ Problem.Bound ⟨P.B, P.s, P.w, P.α⟩ (l / c)

theorem Bound.pos {P : Board} {l} : P.Bound l → 0 < l := fun ⟨_, _, _, c, _, _, b⟩ => (div_pos_iff_of_pos_right (one_pos.trans_le c)).1 b.pos

theorem Bound.mono {P : Board} {l l'} : P.Bound l → l ≤ l' → P.Bound l' := fun ⟨x, c, n, o, i, z, b⟩ _ => ⟨x, c, n, o, i, z, b.mono (by gcongr)⟩

theorem exists_bound : ∃ l, P.Bound l := by
  obtain ⟨l, b⟩ := Problem.exists_bound ⟨P.B, P.s, P.w, P.α⟩
  refine ⟨l * _, 1, max 1 (‖toArch 1 * P.area.root.1‖ / fldRoot (P.s * P.w)), one_ne_zero, le_sup_left, fun _ a _ => ⟨a, one_mul _⟩,
    (div_le_iff₀ (by positivity)).1 le_sup_right, b.mono (mul_div_cancel_right₀ l ?_).ge⟩
  positivity

theorem norm_root_le (r : Leg) : ‖r.root.1‖ ≤ r.skew * fldRoot r := ArchOf.norm_le_iff.2 fun v => (r.norm_root_apply v).2

theorem bound_free {B r l} (z) (b : Problem.Bound ⟨B, r, 1, 0⟩ l) : (free B r z).Bound (l * r.skew) :=
  ⟨1, r.skew, one_ne_zero, r.one_le_skew, fun _ a _ => ⟨a, one_mul _⟩, by simpa only [map_one, one_mul, Leg.coe_one, mul_one] using norm_root_le r,
    b.mono (mul_div_cancel_right₀ l r.skew_pos.ne').ge⟩

inductive Weights (A : Matrix (Fin 2) (Fin 2) FldInt) : Prop
  | basis : (P.s : ℝ) = Q.s → (P.w : ℝ) = Q.w → (P.w : ℝ) ≤ P.s ∨ A 1 0 = 0 →
    (intEmb (A 1 0) * P.α + intEmb (A 1 1)) * Q.α = intEmb (A 0 0) * P.α + intEmb (A 0 1) → Weights A
  | mirror : (P.s : ℝ) = Q.w → (P.w : ℝ) = Q.s → P.α = 0 → Q.α = 0 → A 0 0 = 0 → A 1 1 = 0 → Weights A
  | flat : (P.s : ℝ) = Q.s → (P.w : ℝ) = Q.w → (P.s : ℝ) ≤ P.w → A 1 0 = 0 → Weights A

end Board
end RankTwoForms.Planes
