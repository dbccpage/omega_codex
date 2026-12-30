import Gln.GaussianModel.QuaternionForms.Statement.WeilGroup
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Defs

noncomputable section
namespace QuaternionForms
open Complex Quaternion
variable {G V : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure IsUnitaryRep (π : Representation ℂ G V) : Prop where
  norm (g x) : ‖π g x‖ = ‖x‖
  continuous (x) : Continuous (π · x)

inductive FactorOf (Basic : (G → ℂ) → (ℂ → ℂ) → Prop) : (G → ℂ) → (ℂ → ℂ) → Prop
  | basic {χ L} : Basic χ L → FactorOf Basic χ L
  | zero : FactorOf Basic 0 1
  | add {χ L ψ M} : FactorOf Basic χ L → FactorOf Basic ψ M → FactorOf Basic (χ + ψ) (L * M)
  | neg {χ L} : FactorOf Basic χ L → FactorOf Basic (-χ) L⁻¹

def WeilReal : Subgroup ℍˣ where
  carrier := {w | w.1.imJ = 0 ∧ w.1.imK = 0 ∨ w.1.re = 0 ∧ w.1.imI = 0}
  one_mem' := by simp
  mul_mem' := by rintro a b (h | h) (k | k) <;> simp [h, k]
  inv_mem' := by rintro a (h | h) <;> simp [Quaternion.inv_def, h]

namespace WeilReal

def pos (w : WeilReal) : ℝ := Real.log (‖w.1.1‖ ^ 2)

def phase (w : WeilReal) : ℂ := (w.1.1.re + w.1.1.imI * I) / ‖w.1.1‖

inductive Basic : (WeilReal → ℂ) → (ℂ → ℂ) → Prop
  | one (β : ℝ) : Basic (fun w => exp (β * pos w * I)) fun s => Gammaℝ (s - β * I)
  | sign (β : ℝ) : Basic (fun w => exp (β * pos w * I) * if phase w = 0 then -1 else 1) fun s => Gammaℝ (s + 1 - β * I)
  | induced (β : ℝ) {n : ℕ} : 0 < n → Basic (fun w => exp (β * pos w * I) * (2 * (phase w ^ n).re)) fun s => Gammaℂ (s + n / 2 - β * I)

end WeilReal

namespace WeilGroup
variable (p : ℕ) [Fact p.Prime]

instance inertia_isNormal : (inertia p).Normal := MonoidHom.normal_ker _

inductive Basic : (WeilGroup p × S3 → ℂ) → (ℂ → ℂ) → Prop
  | mk {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {π : Representation ℂ (WeilGroup p) V} (n : ℕ) {θ} :
    IsUnitaryRep π → deg θ = 1 → Basic (fun g => (π g.1).trace ℂ V * spinChar n g.2)
      fun s => (LinearMap.det (1 - (p : ℂ) ^ (-(s + n / 2)) • π.toInvariants (inertia p) θ))⁻¹

end WeilGroup

def HasEquation (gamma : ℂ → ℂ) (L : Nat.Primes → ℂ → ℂ) (r : ℕ) : Prop := ∃ (Q : ℝ) (η : ℂ) (Ξ : ℂ → ℂ), 0 < Q ∧ ‖η‖ = 1 ∧ Differentiable ℂ Ξ ∧
  (∀ s, Ξ s = 0 → s.re = 1 / 2) ∧ (∀ s, Ξ s = η * star (Ξ (1 - star s))) ∧
    ∀ s : ℂ, 1 < s.re → ∃ P, HasProd (L · s) P ∧ Ξ s = (s * (s - 1)) ^ r * ((Q : ℂ) ^ s * gamma s * P)

end QuaternionForms
