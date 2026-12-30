import Gln.GaussianModel.RationalPoints.Elliptic.Defs

noncomputable section
namespace GaussianFoundations.Points
open WeierstrassCurve.Affine
variable {k : Type} [Field k] {α β γ : Type} {x y x' y' : k}

@[simp] theorem curve_a₁ : (curve k).a₁ = 0 := rfl
@[simp] theorem curve_a₂ : (curve k).a₂ = 0 := rfl
@[simp] theorem curve_a₃ : (curve k).a₃ = 0 := rfl
@[simp] theorem curve_a₄ : (curve k).a₄ = -1 := rfl
@[simp] theorem curve_a₆ : (curve k).a₆ = 0 := rfl

theorem curve_equation : (curve k).Equation x y ↔ y ^ 2 = x ^ 3 - x := by simp [equation_iff, sub_eq_add_neg]

@[simp] theorem coord_zero : coord (0 : M k) = ![0, 0, 1, 0] := rfl
@[simp] theorem pencil_zero : pen (0 : M k) = ![0, 1] := rfl

variable [Ground k]

theorem curve_nonsingular : (curve k).Nonsingular x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [← curve_equation, equation_iff_nonsingular_of_Δ_ne_zero]
  convert pow_ne_zero 6 (Ground.two_ne (k := k)) using 1
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]; norm_num

namespace M

def mk (x y : k) (h : y ^ 2 = x ^ 3 - x) : M k := .some x y (curve_nonsingular.2 h)

@[elab_as_elim] protected theorem cases {C : M k → Prop} (zero : C 0) (mk : ∀ x y h, C (mk x y h)) : ∀ p, C p
  | .zero => zero
  | .some x y h => mk x y (curve_nonsingular.1 h)

@[simp] theorem coord_mk (h) : coord (mk x y h) = ![1, x, x ^ 2, y] := rfl
@[simp] theorem pencil_mk (h) : pen (mk x y h) = ![1, x] := rfl
@[simp] theorem mk_ne_zero (h) : mk x y h ≠ 0 := Point.some_ne_zero _
@[simp] theorem mk_inj {h h'} : mk x y h = mk x' y' h' ↔ x = x' ∧ y = y' := (Point.some.injEq ..).to_iff
@[simp] theorem neg_mk (h) : -mk x y h = mk x (-y) (by simpa) := (Point.some.injEq ..).mpr (by simp)

theorem mk_add_mk (h h') (l : k) (e : y - y' = l * (x - x')) (e' : l * (y + y') = x ^ 2 + x * x' + x' ^ 2 - 1) :
    mk x y h + mk x' y' h' = mk (l ^ 2 - x - x') (-(l * (l ^ 2 - x - x' - x) + y)) (by grind) := by
  classical
  have t := Ground.two_ne (k := k)
  have n : ¬(x = x' ∧ y = (curve k).negY x' y') := by
    simp; rintro rfl c
    obtain rfl : y' = 0 := by grind
    obtain rfl : x = 0 := mul_left_cancel₀ t (by grind)
    grind
  have s : (curve k).slope x x' y y' = l := by
    by_cases c : x = x'
    · rw [slope_of_Y_ne c (n ⟨c, ·⟩)]; simp at n ⊢; grind
    · rw [slope_of_X_ne c]; grind
  exact (Point.add_some n).trans ((Point.some.injEq ..).mpr (by simp [s, addY, negAddY]))

theorem exists_slope (h : y ^ 2 = x ^ 3 - x) (h' : y' ^ 2 = x' ^ 3 - x') :
    x' = x ∧ y' = -y ∨ ∃ l, y - y' = l * (x - x') ∧ l * (y + y') = x ^ 2 + x * x' + x' ^ 2 - 1 := by
  by_cases c : x - x' = 0
  · by_cases d : y + y' = 0
    · left; grind
    · exact .inr ⟨(x ^ 2 + x * x' + x' ^ 2 - 1) / (y + y'), by grind, by grind⟩
  · exact .inr ⟨(y - y') / (x - x'), by grind, by grind⟩

private def turnFun : M k → M k
  | .zero => 0
  | .some x y h => mk (-x) (Ground.i * y) (by have := curve_nonsingular.1 h; have := Ground.i_sq (k := k); grind)

private theorem turnFun_mk (h) : turnFun (mk x y h) = mk (-x) (Ground.i * y) (by have := Ground.i_sq (k := k); grind) := rfl

def turn : M k →+ M k := .mk' turnFun fun p q => by
  have z : turnFun (0 : M k) = 0 := rfl
  have i := Ground.i_sq (k := k)
  cases p using M.cases with | zero => simp [z] | mk x y h => ?_
  cases q using M.cases with | zero => simp [z] | mk x' y' h' => ?_
  obtain ⟨rfl, rfl⟩ | ⟨l, e, e'⟩ := exists_slope h h'
  · rw [← neg_mk h, add_neg_cancel, z, eq_comm, ← neg_eq_iff_add_eq_zero]; simp [turnFun_mk]
  · rw [mk_add_mk h h' l e e', turnFun_mk, turnFun_mk, turnFun_mk, mk_add_mk _ _ (-Ground.i * l) (by grind) (by grind), mk_inj]
    clear h h' e e'; grind

@[simp] theorem turn_mk (h) : turn (mk x y h) = mk (-x) (Ground.i * y) (by have := Ground.i_sq (k := k); grind) := rfl

@[simp] theorem turn_turn (p : M k) : turn (turn p) = -p := by
  cases p using M.cases <;> simp [← mul_assoc, ← sq, Ground.i_sq]

instance : Module GaussianInt (M k) :=
  letI : SMul GaussianInt (M k) := ⟨fun a p => a.re • p + a.im • turn p⟩
  have e (a : GaussianInt) (p : M k) : a • p = a.re • p + a.im • turn p := rfl
  .ofMinimalAxioms (by intros; simp [e]; module) (by intros; simp [e]; module) (by intros; simp [e]; module) (by simp [e])

theorem smul_def (a : GaussianInt) (p : M k) : a • p = a.re • p + a.im • turn p := rfl
theorem sqrtd_smul (p : M k) : (Zsqrtd.sqrtd : GaussianInt) • p = turn p := by simp [smul_def]
theorem i_smul (p : M k) : (⟨0, 1⟩ : GaussianInt) • p = turn p := sqrtd_smul p

@[simp] theorem pencil_neg₂ (p : M k) : pen (-p) = pen p := by cases p using M.cases <;> simp
@[simp] theorem pencil_neg (p : M k) : pencil (-p) = pencil p := by simp [pencil]
theorem coord_neg (p : M k) : coord (-p) = ![coord p 0, coord p 1, coord p 2, -coord p 3] := by cases p using M.cases <;> simp
theorem coord_turn (p : M k) : coord (turn p) = ![coord p 0, -coord p 1, coord p 2, Ground.i * coord p 3] := by cases p using M.cases <;> simp

theorem mem_line_neg {p : M k} {v} : v ∈ line (-p) ↔ ![v 0, v 1, v 2, -v 3] ∈ line p := by
  simp [line, Submodule.mem_span_singleton, coord_neg, funext_iff, Fin.forall_fin_succ, neg_eq_iff_eq_neg]

theorem mem_line_turn {p : M k} {v} : v ∈ line p ↔ ![v 0, -v 1, v 2, (Ground.i : k) * v 3] ∈ line (turn p) := by
  have i : (Ground.i : k) ≠ 0 := by have := Ground.i_sq (k := k); grind
  simp [line, Submodule.mem_span_singleton, coord_turn, funext_iff, Fin.forall_fin_succ, mul_left_comm _ (Ground.i : k), i]

theorem pencil_turn (p : M k) : pencil (turn p) = k ∙ ![pen p 0, -pen p 1] := by
  cases p using M.cases
  · rw [← Submodule.span_neg]; simp [pencil]
  · simp [pencil]

theorem mem_pencil_turn {p : M k} {v} : v ∈ pencil (turn p) ↔ ![v 0, -v 1] ∈ pencil p := by
  rw [pencil_turn]; simp [pencil, Submodule.mem_span_singleton, funext_iff, neg_eq_iff_eq_neg]

variable [Fintype α]

def row (a : α → GaussianInt) (p : α → M k) : M k := ∑ j, a j • p j

def rows (A : Matrix β α GaussianInt) (p : α → M k) (b : β) : M k := row (A b) p

variable (a b : α → GaussianInt) (p q : α → M k)

@[simp] theorem zero_row : row 0 p = 0 := by simp [row]
@[simp] theorem add_row : row (a + b) p = row a p + row b p := by simp [row, add_smul, Finset.sum_add_distrib]
@[simp] theorem neg_row : row (-a) p = -row a p := by simp [row]
@[simp] theorem sub_row : row (a - b) p = row a p - row b p := by simp [sub_eq_add_neg]
@[simp] theorem smul_row (c : GaussianInt) : row (c • a) p = c • row a p := by simp [row, mul_smul, Finset.smul_sum]
@[simp] theorem nsmul_row (c : ℕ) : row (c • a) p = c • row a p := by simpa only [Nat.cast_smul_eq_nsmul] using smul_row a p c
@[simp] theorem zsmul_row (c : ℤ) : row (c • a) p = c • row a p := by simpa only [Int.cast_smul_eq_zsmul] using smul_row a p c
@[simp] theorem single_row [DecidableEq α] (j c) : row (Pi.single j c) p = c • p j := by simp [row, Pi.single_apply]
theorem sum_row (s : Finset β) (a : β → α → GaussianInt) : row (∑ b ∈ s, a b) p = ∑ b ∈ s, row (a b) p := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem row_zero : row a (0 : α → M k) = 0 := by simp [row]
@[simp] theorem row_add : row a (p + q) = row a p + row a q := by simp [row, Finset.sum_add_distrib]
@[simp] theorem row_neg : row a (-p) = -row a p := by simp [row]
@[simp] theorem rows_apply (A : Matrix β α GaussianInt) (b) : rows A p b = row (A b) p := rfl
@[simp] theorem rows_one [DecidableEq α] : rows 1 p = p := by ext; simp [row, Matrix.one_apply]

theorem row_rows [Fintype β] (c : β → GaussianInt) (A : Matrix β α GaussianInt) : row c (rows A p) = row (A.vecMul c) p := by
  rw [Matrix.vecMul_eq_sum, sum_row]; simp only [smul_row]; rfl

theorem rows_rows [Fintype β] (B : Matrix γ β GaussianInt) (A : Matrix β α GaussianInt) : rows B (rows A p) = rows (B * A) p :=
  funext fun _ => row_rows ..

end M
end GaussianFoundations.Points
