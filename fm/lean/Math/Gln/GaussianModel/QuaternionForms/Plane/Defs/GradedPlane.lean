import Gln.GaussianModel.QuaternionForms.Plane.Defs.Analysis

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
variable (E : Type) [VField E]

@[ext] structure GradedLine [HasScalars E] where
  unit (n i j : ℕ) : E
  weight (t : ℝ) : E
  unit_mem (n i j : ℕ) : unit n i j ∈ consts E
  unit_eq_zero_of_le {n i j : ℕ} : radix E ^ n ≤ i ∨ radix E ^ n ≤ j → unit n i j = 0
  unit_mul {n i j k l : ℕ} : j < radix E ^ n → unit n i j * unit n k l = if j = k then unit n i l else 0
  unit_zero : unit 0 0 0 = 1
  unit_succ (n i j : ℕ) : unit n i j = ∑ r ∈ .range (radix E), unit (n + 1) (radix E * i + r) (radix E * j + r)
  weight_zero : weight 0 = 1
  weight_add (t t' : ℝ) : weight (t + t') = weight t * weight t'
  weight_unit (t : ℝ) (n i j : ℕ) : weight t * unit n i j = ϖ E ((i - j) / radix E ^ n * t) • (unit n i j * weight t)
  le_v_weight (t : ℝ) (n i : ℕ) : (min (i / radix E ^ n * t) ((i + 1) / radix E ^ n * t) : ℝ) ≤ v (unit n i i * weight t)
  lies_weight : Lies univ weight

namespace GradedLine
variable {E} [HasScalars E] (G : GradedLine E)

def power (n : ℕ) (x : Spot E) : E := ∑ i ∈ .range (radix E ^ n - 1), G.unit n (i + 1) i + x.val • G.unit n 0 (radix E ^ n - 1)

def fibre (t : ℝ) (a : E) : E := G.weight t * a * G.weight (-t)

end GradedLine

def circleLaw (r : ℝ) : Measure ℂ := (volume.restrict (Ioc 0 1)).map fun θ => circleMap 0 r (2 * Real.pi * θ)

def unitArc (α β : ℝ) : Set ℂ := circleMap 0 1 '' Ioo α β

def reLaurent (f : ℤ →₀ ℂ) (z : ℂ) : ℝ := (f.sum fun n c => c * z ^ n).re

open HasLimits in
@[ext] structure Plane [HasLimits E] where
  line : GradedLine E
  pos (x : Spot E) : Label E ℂ
  lies_pos : Lies univ pos
  law_pos (x : Spot E) : (pos x).law = circleLaw (Real.exp (-x.depth))
  integral (x : Spot E) (V : Set ℂ) : 0 ≤ v (line.fibre x.depth (pos x V))
  commute_power (x : Spot E) (V : Set ℂ) (n : ℕ) : Commute (pos x V) (line.power n x)
  angle (g : 𝔖) (l : Spot E) (α β : ℝ) : (line.unit, line.weight, pos) ⫫ g • (line.unit, line.weight, pos) → l.depth = 0 →
    IsAnalytic univ fun x => (pos (l * x)).pair (g • pos x) {z | z.2 / z.1 ∈ unitArc α β}
  harmonic : ∃ L, (∀ n i j, line.unit n i j ∈ range (chain.incl L)) ∧ (∀ t, line.weight t ∈ range (chain.incl L)) ∧
    (∀ x V, pos x V ∈ range (chain.incl L)) ∧ ∀ f, ∃ U, IsAnalytic univ U ∧ ∀ x, U x ∈ range (chain.incl L) ∧
      HasVal (fun V => line.fibre x.depth (pos x V)) (reLaurent f) (line.fibre x.depth (U x))

end QuaternionForms
