import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Measure.AdelicPlane
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.Main
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]

def power (χ : Class F →ₜ* Circle) (s : ℂ) : Class F →* ℂ where
  toFun c := χ c * Complex.exp (-s * pos c)
  map_one' := by simp
  map_mul' a b := by simp only [map_mul, pos_mul, Circle.coe_mul, Complex.ofReal_add, mul_add, Complex.exp_add]; ring

theorem power_apply (χ : Class F →ₜ* Circle) (s c) : power χ s c = χ c * Complex.exp (-s * pos c) := rfl

def poles (τ : ℝ) (s : ℂ) : ℂ := (s - τ * I) * (s - τ * I - 1)

def product (f : Eigenform F) (S : Finset (Place F)) (χ : Class F →ₜ* Circle) (s : ℂ) : ℂ :=
  ∏' v : {v // v ∉ S}, rankinFactor f v.1 (χ (primeClass v.1)) s

def double (S : Finset (Place F)) (χ : Class F →ₜ* Circle) (s : ℂ) : ℂ := ∏' v : {v // v ∉ S}, (1 - power χ s (primeClass v.1) ^ 2)⁻¹

def zeta (H : GA F → ℂ) (χ : Class F →ₜ* Circle) (s : ℂ) (g : GA F) : ℂ := ∫ c : Class F, constTerm H (diagonalGL c.out 1 * g) * power χ (s - 1) c

def pairing (H : GA F → ℂ) (Φ : (Fin 2 → Adele F) → ℂ) (χ : Class F →ₜ* Circle) (s : ℂ) : ℂ := ∫ y, Φ y * zeta H χ s (ofRow y)

def test (h k : mixedSpace F → ℂ) (a b : Idele F) (y : Fin 2 → Adele F) : ℂ :=
  inorm a * Tate.basic h (a.1 * y 0) * (inorm b * Tate.basic k (b.1 * (y 1 - 1)))

structure Decays (H : GA F → ℂ) (C : ℕ → ℝ) : Prop extends IsProjective H where
  continuous : Continuous H
  le (A) (g : GA F) : (∀ i, g.1 1 i ∈ cube F 1) → ‖H g‖ * inorm g.det ^ A ≤ C A

structure Smooth (H : GA F → ℂ) (b : Idele F) (C : ℕ → ℝ) : Prop where
  right (g) {k} : k ∈ congruence ⊤ → (∀ i j, b.1 * (k.1 - 1) i j ∈ integral F) → H (g * k) = H g
  le (N g) (u : mixedSpace F) : ‖(fwdDiff u)^[N] (fun u => H (g * lowerGL (b⁻¹.1 * withArch u 0))) 0‖ ≤ C N * ‖u‖ ^ N

structure Large (S : Finset (Place F)) (b : Idele F) : Prop where
  inv : b⁻¹.1 ∈ cube F 1
  unit (v) : ‖ev v b.1‖ = 1 ↔ v ∉ S

structure Slow (b : Idele F) (χ : Class F →ₜ* Circle) (s : ℂ) : Prop where
  finite (y : Idele F) : (∀ v, ‖ev v y.1‖ = 1) → b.1 * (y.1 - 1) ∈ cube F 0 → χ y = 1
  near (y : Idele F) : (∀ v, ‖ev v y.1‖ = 1) → b.1 * (y.1 - 1) ∈ cube F 1 → ‖power χ (s - 1) y - 1‖ ≤ 1 / 8

structure Plain (S : Finset (Place F)) (Φ : (Fin 2 → Adele F) → ℂ) : Prop where
  support {y} : Φ y ≠ 0 → ∀ v ∉ S, ∀ i, ‖ev v (y i)‖ ≤ 1
  prime (y) {v} : v ∉ S → (∀ i, ‖ev v (y i)‖ ≤ 1) → Φ ((primeIdele v).1 • y) = Φ y

end Automorphic.Rankin
