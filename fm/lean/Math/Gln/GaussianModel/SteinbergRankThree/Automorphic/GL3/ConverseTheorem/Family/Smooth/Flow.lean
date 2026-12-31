import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory ComplexConjugate Topology Filter
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n r d d' : ℕ} {φ φ' : G k n → ℂ} {A A' : ℝ} {ι : Type*}

namespace Calculus

theorem infPart_flow (X : Lie n) (t : ℝ) : (infPart (flow X t : G k n)).1 = NormedSpace.exp (t • X) := by
  simp [flow]

theorem mul_atInfinity (b : GL (Fin n) ℂ) (a : G k n) : atInfinity b * a = a * atInfinity ((infPart a)⁻¹ * b * infPart a) := by
  have := (commute_atInfinity b (g := a * (atInfinity (infPart a))⁻¹) (by simp)).eq
  rw [← mul_assoc, mul_inv_eq_iff_eq_mul] at this
  simp only [this, map_mul, map_inv, mul_assoc]

open scoped Matrix.Norms.Operator

theorem hasDerivAt_matrix {P : ℝ → Lie n} {X : Lie n} {t : ℝ} :
    HasDerivAt P X t ↔ ∀ i j, HasDerivAt (fun t => P t i j) (X i j) t := by
  have : HasDerivAt P X t ↔ HasDerivAt (F := Fin n → Fin n → ℂ) (fun t i j => P t i j) (fun i j => X i j) t := Iff.rfl
  simp only [this, hasDerivAt_pi]

theorem hasDerivAt_exp (X : Lie n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) (NormedSpace.exp (t • X) * X) t :=
  hasDerivAt_exp_smul_const X t

theorem eq_exp {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {P : ℝ → R} {X : R} (one : P 0 = 1)
    (der : ∀ t, HasDerivAt P (P t * X) t) (t : ℝ) : P t = NormedSpace.exp (t • X) := by
  have h (s : ℝ) : HasDerivAt (fun s => P s * NormedSpace.exp ((t - s) • X)) 0 s := by
    refine ((der s).fun_mul ((hasDerivAt_exp_smul_const' X (t - s)).comp_const_sub t s)).congr_deriv ?_
    simp [mul_assoc]
  simpa [one] using is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

end Calculus
open Calculus

@[simp] theorem flow_zero (X : Lie n) : (flow X 0 : G k n) = 1 := by simp [flow]

theorem flow_add (X : Lie n) (s t : ℝ) : (flow X (s + t) : G k n) = flow X s * flow X t := by
  simp only [flow, ← map_mul]
  refine congrArg _ (Units.ext ?_)
  simpa [add_smul] using Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)

theorem flow_smul (X : Lie n) (s t : ℝ) : (flow (s • X) t : G k n) = flow X (s * t) := by simp only [flow, smul_smul, mul_comm]

open scoped Matrix.Norms.Operator in
theorem continuous_flow (X : Lie n) : Continuous (flow X : ℝ → G k n) :=
  continuous_atInfinity.comp <| (Units.isOpenEmbedding_val (R := Lie n)).continuous_iff.2 <|
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const X t).continuousAt

theorem flow_apply (X : Lie n) (t : ℝ) (i j) :
    (flow X t : G k n) i j = (NormedSpace.exp (t • X) i j, (1 : Matrix _ _ _) i j) := rfl

open scoped Matrix.Norms.Operator in
theorem flow_apply_of_sq {X : Lie n} (h : X * X = 0) (t : ℝ) (i j) :
    (flow X t : G k n) i j = (1 : Matrix _ _ (Adele k)) i j + (t * X i j, 0) := by
  have : 1 + t • X = NormedSpace.exp (t • X) := eq_exp (P := fun t => 1 + t • X) (by simp)
    (fun t => (((hasDerivAt_id t).smul_const X).const_add 1).congr_deriv (by simp [add_mul, h])) t
  rw [flow_apply, ← this]
  by_cases e : i = j <;> simp [Matrix.one_apply, e, Prod.ext_iff]

theorem flow_mul (X : Lie n) (t : ℝ) (a : G k n) : flow X t * a = a * flow (conjLie a X) t := by
  rw [flow, mul_atInfinity, flow]
  refine congrArg _ (congrArg _ (Units.ext ?_))
  simp only [Units.val_mul, IsUnit.unit_spec, ← Matrix.exp_units_conj', conjLie, Matrix.mul_smul, Matrix.smul_mul]

theorem hasDerivAt_flow (X : Lie n) (i j) : HasDerivAt (fun t => ((flow X t : G k n) i j).1) (X i j) 0 := by
  simpa [flow_apply] using hasDerivAt_matrix.1 (hasDerivAt_exp X 0) i j

open scoped Matrix.Norms.Operator in
theorem eq_flow {p : ℝ → G k n} {X : Lie n} (add : ∀ s t, p (s + t) = p s * p t)
    (fin : ∀ t i j, (p t i j).2 = (1 : Matrix _ _ _) i j) (der : ∀ i j, HasDerivAt (fun t => (p t i j).1) (X i j) 0) :
    p = flow X := by
  have one : p 0 = 1 := by simpa using add 0 0
  have h0 : HasDerivAt (fun t => (infPart (p t)).1) X 0 := hasDerivAt_matrix.2 der
  have h (t) : (infPart (p t)).1 = NormedSpace.exp (t • X) := by
    refine eq_exp (P := fun t => (infPart (p t)).1) (by simp [one]) (fun t => ?_) t
    rw [← sub_self t] at h0
    refine ((HasDerivAt.comp_sub_const t t h0).const_mul (infPart (p t)).1).congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [← Units.val_mul, ← map_mul, ← add, add_sub_cancel]
  refine funext fun t => Units.ext (Matrix.ext fun i j => ?_)
  rw [flow_apply, ← h, ← fin t]
  rfl

@[simp] theorem derivs_nil (φ : G k n → ℂ) : derivs [] φ = φ := rfl
theorem derivs_cons (X L) (φ : G k n → ℂ) : derivs (X :: L) φ = derivs [X] (derivs L φ) := rfl

theorem derivs_append (L L') (φ : G k n → ℂ) : derivs (L ++ L') φ = derivs L (derivs L' φ) := by
  induction L with
  | nil => rfl
  | cons X L ih => simp only [List.cons_append, derivs, ih]

theorem derivs_mul_of_fixed (L) {χ : G k n → ℂ} (h : ∀ g a, χ (g * atInfinity a) = χ g) (φ : G k n → ℂ) :
    derivs L (χ * φ) = χ * derivs L φ := by
  induction L with
  | nil => rfl
  | cons X L ih => ext g; simp only [derivs, ih, Pi.mul_apply, flow, h, deriv_const_mul_field]

theorem derivs_smul (L) (c : ℂ) (φ : G k n → ℂ) : derivs L (c • φ) = c • derivs L φ :=
  derivs_mul_of_fixed L (χ := fun _ => c) (fun _ _ => rfl) φ

@[simp] theorem derivs_zero (L) : derivs L (0 : G k n → ℂ) = 0 := by simpa using derivs_smul L 0 (0 : G k n → ℂ)

theorem derivs_comp {p : G k r → G k n} {θ : Lie r → Lie n} (h : ∀ g X t, p (g * flow X t) = p g * flow (θ X) t) (L)
    (φ : G k n → ℂ) : derivs L (fun g => φ (p g)) = fun g => derivs (L.map θ) φ (p g) := by
  induction L with
  | nil => rfl
  | cons X L ih => simp only [derivs, ih, List.map_cons, h]

theorem derivs_left (L) (a : G k n) (φ : G k n → ℂ) : derivs L (fun g => φ (a * g)) = fun g => derivs L φ (a * g) := by
  simpa using derivs_comp (p := (a * ·)) (θ := id) (fun g X t => (mul_assoc _ _ _).symm) L φ

theorem derivs_right (L) (a : G k n) (φ : G k n → ℂ) : derivs L (right a φ) = right a (derivs (L.map (conjLie a)) φ) :=
  derivs_comp (p := (· * a)) (fun g X t => by rw [mul_assoc, flow_mul, mul_assoc]) L φ

theorem derivs_right_of_finite (L) {a : G k n} (ha : infPart a = 1) (φ : G k n → ℂ) :
    derivs L (right a φ) = right a (derivs L φ) := by
  rw [derivs_right, show conjLie a = id from funext fun X => by simp [conjLie, ha], List.map_id]

theorem derivs_left_eq {a : G k n} {c : ℂ} (h : ∀ g, φ (a * g) = c * φ g) (L g) : derivs L φ (a * g) = c * derivs L φ g := by
  rw [← congrFun (derivs_left L a φ) g, show (fun g => φ (a * g)) = c • φ from funext h, derivs_smul]; rfl

theorem derivs_left_invariant {a : G k n} (h : ∀ g, φ (a * g) = φ g) (L g) : derivs L φ (a * g) = derivs L φ g := by
  simpa using derivs_left_eq (c := 1) (by simpa using h) L g

theorem IsWhittaker.derivs {ψ} (h : IsWhittaker ψ φ) (L) : IsWhittaker ψ (derivs L φ) := fun u hu => derivs_left_eq (h u hu) L

theorem _root_.AutomorphicGLn.Statement.Adelic.Fixed.derivs {H : Set (G k n)} (h : Fixed H φ) (hH : ∀ a ∈ H, infPart a = 1) (L) :
    Fixed H (derivs L φ) := fun a ha g => by
  have := derivs_right_of_finite L (hH a ha) φ
  rw [show right a φ = φ from funext (h a ha)] at this
  exact (congrFun this g).symm

theorem _root_.AutomorphicGLn.Statement.Adelic.HasLevel.derivs {e} (h : HasLevel e φ) (L) : HasLevel e (derivs L φ) :=
  Fixed.derivs h (fun _ ha => infPart_of_mem_Cong ha) L

theorem _root_.AutomorphicGLn.Statement.Adelic.IsLocal.derivs {v} (h : IsLocal v φ) (L) : IsLocal v (derivs L φ) := by
  induction L with
  | nil => exact h
  | cons X L ih => exact fun g g' e => congrArg (deriv · 0) (funext fun t => ih _ _ (e.mul .rfl))

theorem derivs_eqOn {U : Set (G k n)} (hU : IsOpen U) (h : U.EqOn φ φ') (L) : U.EqOn (derivs L φ) (derivs L φ') := by
  induction L with
  | nil => exact h
  | cons X L ih =>
    intro g hg
    have : ∀ᶠ t in 𝓝 0, g * flow X t ∈ U := (hU.preimage ((continuous_flow X).const_mul g)).mem_nhds (by simpa)
    exact EventuallyEq.deriv_eq (this.mono fun t ht => ih ht)

theorem support_derivs_subset {C : Set (G k n)} (hC : IsClosed C) (h : Function.support φ ⊆ C) (L) :
    Function.support (derivs L φ) ⊆ C := by
  rw [Function.support_subset_iff'] at h ⊢
  exact fun g hg => by simpa using derivs_eqOn (φ' := 0) hC.isOpen_compl h L hg

theorem derivs_smul_cons (s : ℝ) (X L) (φ : G k n → ℂ) : derivs (s • X :: L) φ = (s : ℂ) • derivs (X :: L) φ := by
  ext g
  simpa [derivs, flow_smul] using deriv_comp_mul_left s (fun t => derivs L φ (g * flow X t)) 0

end AutomorphicGLn.Family
