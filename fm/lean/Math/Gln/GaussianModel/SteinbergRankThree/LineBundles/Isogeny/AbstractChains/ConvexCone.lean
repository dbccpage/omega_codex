import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Instances.Matrix
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
set_option linter.unusedSectionVars false
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]

abbrev Form (ι : Type) := Cls ι →ₗ[ℝ] Cls ι →ₗ[ℝ] ℝ

namespace Cls
variable {Z Z' : Cls ι} {t : ℝ}

theorem Nonneg.add (h : Z.Nonneg) (k : Z'.Nonneg) : (Z + Z').Nonneg := fun f => (h f).add (k f)
theorem Nonneg.smul (h : Z.Nonneg) (k : 0 ≤ t) : (t • Z).Nonneg := fun f => (h f).smul k
theorem Pos.nonneg (h : Z.Pos) : Z.Nonneg := fun f => (h f).posSemidef
theorem Pos.add (h : Z.Pos) (k : Z'.Nonneg) : (Z + Z').Pos := fun f => (h f).add_posSemidef (k f)
theorem Pos.smul (h : Z.Pos) (k : 0 < t) : (t • Z).Pos := fun f => (h f).smul k
theorem nonneg_zero : (0 : Cls ι).Nonneg := fun _ => .zero
theorem pos_one [DecidableEq ι] : (1 : Cls ι).Pos := fun _ => .one
theorem nonneg_one [DecidableEq ι] : (1 : Cls ι).Nonneg := pos_one.nonneg
theorem Nonneg.isSymm (h : Z.Nonneg) (f) : (Z f).IsSymm := by simpa using (h f).1

theorem nonneg_single {A : Matrix ι ι ℝ} (f) (h : A.PosSemidef) : Nonneg (Pi.single f A) := fun g => by
  by_cases e : g = f <;> simp [e, h, PosSemidef.zero]

theorem nonneg_line (f) (s : ι → ℝ) : (line f s).Nonneg := nonneg_single f (by simpa using posSemidef_vecMulVec_self_star s)

theorem Nonneg.push (h : Z.Nonneg) (R : Matrix κ ι ℝ) : (push R Z).Nonneg := fun f => by
  simpa [Cls.push] using (h f).mul_mul_conjTranspose_same R

theorem push_add (R : Matrix κ ι ℝ) (Z Z') : push R (Z + Z') = push R Z + push R Z' := by
  funext f; simp [push, Matrix.mul_add, Matrix.add_mul]

theorem push_smul (R : Matrix κ ι ℝ) (t : ℝ) (Z) : push R (t • Z) = t • push R Z := by funext f; simp [push]

@[simps] def pushLinearMap₂ (R : Matrix κ ι ℝ) : Cls ι →ₗ[ℝ] Cls κ := ⟨⟨push R, push_add R⟩, push_smul R⟩

theorem push_sub (R : Matrix κ ι ℝ) (Z Z') : push R (Z - Z') = push R Z - push R Z' := (pushLinearMap₂ R).map_sub ..

theorem smul_push (R : Matrix κ ι ℝ) (t : ℝ) (Z) : push (t • R) Z = t ^ 2 • push R Z := by funext f; simp [push, sq, mul_smul]

theorem mul_push (R : Matrix α κ ℝ) (A : Matrix κ ι ℝ) (Z) : push (R * A) Z = push R (push A Z) := by
  funext f; simp [push, Matrix.mul_assoc]

theorem one_push [DecidableEq ι] (Z : Cls ι) : push 1 Z = Z := by funext f; simp [push]

theorem push_single (R : Matrix κ ι ℝ) (f A) : push R (Pi.single f A) = Pi.single f (R * A * Rᵀ) := by
  funext g; by_cases e : g = f <;> simp [push, e]

theorem push_line (R : Matrix κ ι ℝ) (f s) : push R (line f s) = line f (R *ᵥ s) := by
  simp [line, push_single, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem line_smul (f) (t : ℝ) (s : ι → ℝ) : line f (t • s) = t ^ 2 • line f s := by simp [line, sq, mul_smul, Pi.single_smul]

@[fun_prop] theorem continuous_push (Z : Cls ι) : Continuous fun R : Matrix κ ι ℝ => push R Z := by unfold push; fun_prop

@[fun_prop] theorem continuous_line (f) : Continuous (line (ι := ι) f) :=
  (continuous_single (A := fun _ => Matrix ι ι ℝ) f).comp (continuous_id.matrix_vecMulVec continuous_id)

@[simps] def degL (M : Cls ι) : Cls ι →ₗ[ℝ] ℝ where
  toFun := M.deg
  map_add' _ _ := by simp only [deg, Pi.add_apply, Matrix.mul_add, trace_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [deg, mul_add]

theorem deg_add (M Z Z' : Cls ι) : M.deg (Z + Z') = M.deg Z + M.deg Z' := M.degL.map_add ..
theorem deg_smul (M Z : Cls ι) (t : ℝ) : M.deg (t • Z) = t * M.deg Z := M.degL.map_smul ..

theorem nonneg_sub [DecidableEq ι] {Ξ : Cls ι} (h : ∀ f, (Ξ f).IsSymm) : ((Fintype.card ι * ‖Ξ‖) • 1 - Ξ).Nonneg := fun f => by
  refine .of_dotProduct_mulVec_nonneg (by simpa using (isSymm_one.smul _).sub (h f)) fun x => ?_
  have (i j : ι) : x i * (Ξ f i j * x j) ≤ ‖Ξ‖ / 2 * (x i * x i + x j * x j) := by
    have := abs_le.1 ((norm_entry_le_entrywise_sup_norm (Ξ f) (i := i) (j := j)).trans (norm_le_pi_norm Ξ f))
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (sq_nonneg (x i - x j)), mul_nonneg (sub_nonneg.2 this.2) (sq_nonneg (x i + x j))]
  have := Finset.sum_le_sum (s := .univ) fun i _ => Finset.sum_le_sum (s := .univ) fun j _ => this i j
  simp only [← sq] at this
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this
  simp [sub_mulVec, smul_mulVec]
  simp only [dotProduct, mulVec, ← sq]
  linarith

end Cls
open Cls

theorem Form.bound (B : Form ι) : ∃ C ≥ 0, ∀ Z Z', |B Z Z'| ≤ C * ‖Z‖ * ‖Z'‖ :=
  let L : Cls ι →L[ℝ] Cls ι →L[ℝ] ℝ := B.toContinuousBilinearMap
  let ⟨C, p, h⟩ := L.isBoundedBilinearMap.bound
  ⟨C, p.le, h⟩

theorem Form.continuous (B : Form ι) {X : Type} [TopologicalSpace X] {u v : X → Cls ι} (h : Continuous u) (k : Continuous v) :
    Continuous fun x => B (u x) (v x) :=
  (B.toContinuousBilinearMap : Cls ι →L[ℝ] Cls ι →L[ℝ] ℝ).isBoundedBilinearMap.continuous.comp (h.prodMk k)

structure IsSublinearSquare (F : Cls ι → ℝ) (B : Form ι) : Prop where
  nonneg {Z : Cls ι} : Z.Nonneg → 0 ≤ F Z
  smul {Z : Cls ι} {t : ℝ} : Z.Nonneg → 0 ≤ t → F (t • Z) = t ^ 2 * F Z
  add {Z Z' : Cls ι} {t : ℝ} : Z.Nonneg → Z'.Nonneg → 0 < t → F (Z + Z') ≤ (1 + t) * F Z + (1 + t⁻¹) * F Z'
  mono {Z Z' : Cls ι} : Z.Nonneg → Z'.Nonneg → F Z ≤ F (Z + Z') + B Z Z'

namespace IsSublinearSquare
variable {F : Cls ι → ℝ} {B : Form ι} (H : IsSublinearSquare F B) {Z W : Cls ι}
include H

theorem convexOn : ConvexOn ℝ {Z | Z.Nonneg} F := by
  refine convexOn_iff_forall_pos.2 ⟨fun x p y q a b u v _ => (Nonneg.smul p u).add (Nonneg.smul q v), fun x p y q a b u v e => ?_⟩
  refine (H.add (Nonneg.smul p u.le) (Nonneg.smul q v.le) (div_pos v u)).trans_eq ?_
  rw [H.smul p u.le, H.smul q v.le, smul_eq_mul, smul_eq_mul]
  field_simp
  linear_combination (a * F x + b * F y) * e

theorem le_smul {t : ℝ} (z : Z.Nonneg) (w : W.Nonneg) (p : 0 ≤ t) (h : (t • W - Z).Nonneg) : F Z ≤ t ^ 2 * F W + B Z (t • W - Z) := by
  simpa only [add_sub_cancel, H.smul w p] using H.mono z h

theorem near [DecidableEq ι] (z : Z.Nonneg) (w : W.Nonneg) : let δ := Fintype.card ι * ‖W - Z‖
    F W ≤ (1 + δ) * (F Z + δ * F 1) + B W (δ • 1 - (W - Z)) := by
  intro δ
  have := H.mono w (nonneg_sub (Ξ := W - Z) fun f => (w.isSymm f).sub (z.isSymm f))
  rw [show W + (δ • 1 - (W - Z)) = Z + δ • 1 by abel] at this
  refine this.trans (add_le_add ?_ le_rfl)
  obtain e | p := (by positivity : 0 ≤ δ).eq_or_lt
  · simp [← e]
  refine (H.add z (nonneg_one.smul p.le) p).trans_eq ?_
  rw [H.smul nonneg_one p.le]
  field_simp
  ring

theorem continuous {X : Type} [TopologicalSpace X] {u : X → Cls ι} (c : Continuous u) (p : ∀ x, (u x).Nonneg) :
    Continuous fun x => F (u x) := by
  classical
  refine continuous_iff_continuousAt.2 fun x => ?_
  let δ y := Fintype.card ι * ‖u y - u x‖
  have d : Continuous δ := continuous_const.mul (continuous_norm.comp (c.sub continuous_const))
  have q y : 0 < 1 + δ y := by positivity
  have a : Continuous fun y => (F (u x) - B (u x) (δ y • 1 - (u x - u y))) / (1 + δ y) - δ y * F 1 :=
    ((continuous_const.sub (B.continuous (by fun_prop) (by fun_prop))).div (by fun_prop) fun y => (q y).ne').sub (by fun_prop)
  have b : Continuous fun y => (1 + δ y) * (F (u x) + δ y * F 1) + B (u y) (δ y • 1 - (u y - u x)) :=
    .add (by fun_prop) (B.continuous c (by fun_prop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (a.tendsto' _ _ (by simp [δ])) (b.tendsto' _ _ (by simp [δ])) (fun y => ?_)
    fun y => H.near (p x) (p y)
  have := H.near (p y) (p x)
  rw [norm_sub_rev] at this
  exact sub_le_iff_le_add.2 ((div_le_iff₀' (q y)).2 (sub_le_iff_le_add.2 this))

end IsSublinearSquare
