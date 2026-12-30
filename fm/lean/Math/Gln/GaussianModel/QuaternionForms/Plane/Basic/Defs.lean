import Gln.GaussianModel.QuaternionForms.Plane.Defs.Holomorphic
import Gln.GaussianModel.QuaternionForms.ValuedField.ConvergenceInMeasure.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
variable {E : Type} [VField E] {T : Type*} [MeasurableSpace T] {ι : Type}

namespace Spot

variable (E) in
def of (t : ℝ) : Spot E := ⟨1, t, 0, by simp⟩

def radius (x : Spot E) : ℝ := Real.exp (-x.depth)

open Classical in
def roots (n : ℕ) (y : Spot E) : Finset (Spot E) := if h : {x | x ^ radix E ^ n = y}.Finite then h.toFinset else ∅

end Spot

def torusAt (x : ι → Spot E) : Set (ι → ℂ) := {z | ∀ i, ‖z i‖ = (x i).radius}

def commutingProd [Fintype ι] (f : ι → E) : E := (Finset.univ.toList.map f).prod

def conjLabel (w : Eˣ) (u : Label E T) : Label E T where
  toFun V := w * u V * ↑w⁻¹
  law := u.law
  mul a b := by simp [mul_assoc, ← u.mul a b]
  compl a := by simp [u.compl a, mul_sub, sub_mul]
  rank a := by rw [rank_mul_unit (Units.isUnit _), rank_unit_mul w.isUnit, u.rank a]
  junk a := by simp [u.junk a]

structure HasDirectIntegralInMeasure [MetricSpace T] (u : Label E T) (a : T → E) : Prop where
  compact : IsCompact u.law.support
  bounded : ∃ C : ℝ, ∀ V, C ≤ v (u V)
  cont : ContinuousOn (fun y => toMeas (a y)) u.law.support
  apart : ∀ y ∈ u.law.support, a y ⫫ u

class IsMonomials {κ X : Type*} [AddCommMonoid κ] (m : κ → X → Spot E) : Prop where
  add (n k : κ) (x : X) : m (n + k) x = m n x * m k x

structure IsMatUnits (M : ℕ) (e : ℕ → ℕ → E) : Prop where
  mem (i j : ℕ) : e i j ∈ consts E
  junk {i j : ℕ} : M ≤ i ∨ M ≤ j → e i j = 0
  mul {i j k l : ℕ} : j < M → e i j * e k l = if j = k then e i l else 0
  sum : ∑ i ∈ .range M, e i i = 1

section
variable [HasScalars E]

def rootProj (e : ℕ → ℕ → E) (n : ℕ) (x : Spot E) : E :=
  ((radix E : Scalar E) ^ n)⁻¹ • ∑ i ∈ .range (radix E ^ n), ∑ j ∈ .range (radix E ^ n), (x ^ j / x ^ i).val • e i j

def rootSum (e : ℕ → ℕ → E) (n : ℕ) (a : Spot E → E) (y : Spot E) : E := ∑ x ∈ y.roots n, rootProj e n x * a x

def GradedLine.weightUnit (G : GradedLine E) (t : ℝ) : Eˣ :=
  ⟨G.weight t, G.weight (-t), by simp [← G.weight_add, G.weight_zero], by simp [← G.weight_add, G.weight_zero]⟩

end

variable [HasLimits E]
open HasLimits

variable (E) in
def ultra : Ultrafilter ℕ := (chain (E := E)).ultra

variable (E) in
def stage (L : Stage) : Subring E := ((chain (E := E)).incl L).toRingHom.range

def LimTo (L : Stage) (a : ℕ → E) (x : E) : Prop :=
  ∃ b : ℕ → (chain (E := E)).term L, (∀ n, chain.incl L (b n) = a n) ∧ Tight (ultra E) b ∧ chain.lim L b = x

structure GradedLine.In (G : GradedLine E) (L : Stage) : Prop where
  unit (n i j : ℕ) : G.unit n i j ∈ stage E L
  weight (t : ℝ) : G.weight t ∈ stage E L

namespace Plane
variable (P : Plane E)

structure In (L : Stage) : Prop where
  line : P.line.In L
  pos (x : Spot E) (V : Set ℂ) : P.pos x V ∈ stage E L

def fpos (x : Spot E) : Label E ℂ := conjLabel (P.line.weightUnit x.depth) (P.pos x)

structure Pushes (a : ℂ → E) (x : Spot E) : Prop where
  cont : ContinuousOn (fun z => toMeas (a z)) (Metric.sphere 0 x.radius)
  apart (z : ℂ) : ‖z‖ = x.radius → a z ⫫ P

end Plane

def polyWeight [Fintype ι] (P : ι → Plane E) (t : ι → ℝ) : E := commutingProd fun i => (P i).line.weight (t i)

def polyFpos (P : ι → Plane E) (x : ι → Spot E) : Label E (ι → ℂ) := jointLabel fun i => (P i).fpos (x i)

structure PolyPushes (P : ι → Plane E) (a : (ι → ℂ) → E) (x : ι → Spot E) : Prop where
  pairwise : Pairwise (P · ⫫ P ·)
  cont : ContinuousOn (fun z => toMeas (a z)) (torusAt x)
  apart : ∀ z ∈ torusAt x, ∀ i, a z ⫫ P i

end QuaternionForms
