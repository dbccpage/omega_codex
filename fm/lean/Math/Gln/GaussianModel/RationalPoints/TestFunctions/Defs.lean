import Gln.GaussianModel.RationalPoints.ProfileCalculus.Profile
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology MeasureTheory
open Zeros (URep)
open scoped Matrix.Norms.Frobenius
variable {Z : Flow} {α : Type*}

namespace Tests

open Classical in
def faithful (Z : Flow) : URep Z := if h : ∃ σ : URep Z, ∀ z, Z.pos z = 0 → σ.hom z = 1 → z = 1 then h.choose else .one Z

def size (z : Z) : ℝ := |Z.pos z| + ‖(faithful Z).hom z - 1‖

def diff (z : Z) (f : Z → ℝ) (x : Z) : ℝ := f (z * x) - f x

def Below : ℕ → (Z → ℝ) → (Z → ℝ) → Prop
  | 0, f, w => ∀ x, |f x| ≤ w x
  | n + 1, f, w => (∀ x, |f x| ≤ w x) ∧ ∀ z, |Z.pos z| ≤ 1 → Below n (diff z f) (size z • w)

def decay (z : Z) : ℝ := Real.exp (-(Z.pos z / 2) - |Z.pos z|)

def Bounded (l : Filter α) (f : α → Z → ℝ) : Prop := ∀ n, ∃ C : ℝ, ∀ᶠ i in l, Below n (f i) (C • decay)

end Tests

structure Test (f : Z → ℝ) : Prop where
  below (n) : ∃ C : ℝ, Tests.Below n f (C • Tests.decay)

structure Smooth (ψ : Z → ℝ) : Prop where
  test : Test ψ
  nonneg : 0 ≤ ψ

structure Converges (l : Filter α) (f : α → Z → ℝ) (g : Z → ℝ) : Prop where
  test (i) : Test (f i)
  lim : Test g
  bounded : Tests.Bounded l f
  tendsto (z) : Tendsto (f · z) l (𝓝 (g z))

end GaussianFoundations.Points

namespace GaussianFoundations.Zeros
open Filter Topology MeasureTheory Points
open Complex (I)
variable {Z : Flow}

def URep.twist (σ : URep Z) (t : ℝ) : Z →* Matrix σ.ι σ.ι ℂ where
  toFun z := Complex.exp (t * Z.pos z * I) • σ.hom z
  map_one' := by simp
  map_mul' z w := by simp [mul_add, add_mul, Complex.exp_add, smul_smul, mul_comm (Complex.exp (t * Z.pos w * I))]

namespace Spectrum
variable (S : Spectrum Z)

def Zero : Type := {π : (Z → ℂ) × ℝ // S.m π.1 π.2 ≠ 0}

namespace Zero
variable {S} (π : S.Zero)

def char : Z → ℂ := π.1.1
def t : ℝ := π.1.2
def m : ℝ := S.m π.char π.t
def rep : URep Z := (S.irr π.2).choose
def bar : S.Zero := ⟨(star π.char, -π.t), (S.conj _ _).trans_ne π.2⟩

theorem irreducible : π.rep.Irreducible := (S.irr π.2).choose_spec.1
@[simp] theorem char_rep : π.rep.char = π.char := (S.irr π.2).choose_spec.2
theorem one_le_m : 1 ≤ π.m := S.one_le π.2
theorem m_pos : 0 < π.m := one_pos.trans_le π.one_le_m
@[ext] theorem ext {π ρ : S.Zero} (h : π.char = ρ.char) (k : π.t = ρ.t) : π = ρ := Subtype.ext (Prod.ext h k)
@[simp] theorem char_bar : π.bar.char = star π.char := rfl
@[simp] theorem t_bar : π.bar.t = -π.t := rfl
@[simp] theorem m_bar : π.bar.m = π.m := S.conj _ _
@[simp] theorem bar_bar : π.bar.bar = π := ext (by simp) (by simp)

def Slow (k : ℝ) : Prop := ∀ z, |Z.pos z| ≤ 1 → ‖(π.rep.twist π.t z).trace / π.rep.dim - 1‖ ≤ k * Tests.size z

end Zero

class Growth : Prop where
  lie : Z.Lie
  le : ∃ (C : ℝ) (n : ℕ), ∀ k ≥ 1, ∀ F : Finset S.Zero, (∀ π ∈ F, π.Slow k) → ∑ π ∈ F, π.m * π.rep.dim ≤ C * k ^ n

abbrev Mat : Type := ∀ π : S.Zero, Matrix π.rep.ι π.rep.ι ℂ

def unit : Z →* S.Mat := MonoidHom.pi fun π => π.rep.twist π.t

def cls (f : Z → ℝ) : S.Mat := fun π => π.rep.hat (1 / 2 + π.t * I) f

def tr (x : S.Mat) : ℝ := ∑' π, π.m / 2 * (x π).trace.re

def pair (f g : Z → ℝ) : ℝ := S.tr (star (S.cls f) * S.cls g)

def energy (f : Z → ℝ) : ℝ := S.pair f f

def eval (f : Z → ℝ) (z : Z) : ℝ := √(Z.exp z) * S.tr (star (S.cls f) * S.unit z)

structure Principal (f : Z → ℝ) : Prop where
  test : Test f
  cls : S.cls f = 0

structure FinTest (f : Z → ℝ) : Prop where
  test : Test f
  finite : {π | S.cls f π ≠ 0}.Finite

structure Divisor (ψ : Z → ℝ) : Prop where
  fin : S.FinTest ψ
  nonneg : 0 ≤ ψ

def Margin (f : Z → ℝ) (a a' : ℝ) : Prop := ∃ m, Profile m ∧ Rules.mass m ≤ a ∧ Rules.comass m ≤ a' ∧
  ∀ z, ∃ u, Smooth u ∧ u ≤ m ∧ u z = 0 ∧ S.Principal (f + u)

end Spectrum
end GaussianFoundations.Zeros
