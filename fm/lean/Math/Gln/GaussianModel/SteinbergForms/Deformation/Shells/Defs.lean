import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Evaluation
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Defs
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.NormDistance

noncomputable section

namespace SteinbergForms.Deform

open MvPowerSeries Abelian SteinbergRankThree.Half Filter
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] [DecidableEq ι] {block : ι → Option (Fin 2)}

def IsFrame (R : ℕ) (h : LocalGL₂) : Prop := ∀ i, ‖(h i).1.det‖₊ ≤ ℓ ^ R ∧ ‖(h i).1.det‖₊⁻¹ ≤ ℓ ^ R

structure Equations (block : ι → Option (Fin 2)) where
  const (k : ℕ) (h : LocalGL₂) (b : ι) : MvPowerSeries ι Cl
  slope (k : ℕ) (h : LocalGL₂) (b : ι) (v : Var (Fin 2 → Hs m)) : MvPowerSeries ι Cl
  inner (k : ℕ) (z : Fin 2 → Hs m) : Set (ι → Cl)
  radius (R : ℕ) : ℝ≥0

namespace Equations

variable (E : Equations block)

def eqn (k : ℕ) (h : LocalGL₂) (z : Fin 2 → Hs m) (b : ι) : MvPowerSeries ι Cl := E.const k h b + ∑ v, coord z v • E.slope k h b v

def tube (k : ℕ) (h : LocalGL₂) (z : Fin 2 → Hs m) (ρ : Option (Fin 2) → ℝ≥0) : Set (ι → Cl) :=
  {x ∈ E.inner k (h • z) | ∀ b, ‖ev (E.eqn k h z b) x‖₊ ≤ ρ (block b)}

structure Selects (R k : ℕ) (h : LocalGL₂) (z : Fin 2 → Hs m) (c : ℝ≥0) (u : Finset (MvPolynomial ι Cl)) : Prop where
  mem (x : ι → Cl) : (∀ p ∈ u, ‖p.eval x‖₊ ≤ 1) → (∀ b, ‖ev (E.eqn k h z b) x‖₊ ≤ E.radius R) → x ∈ E.inner k (h • z)
  le : ∀ x ∈ E.tube k h z fun _ => E.radius R, ∀ p ∈ u, ‖p.eval x‖₊ ≤ c

structure Carries (ψ : Germ ι ι Cl) (A : Matrix ι ι Cl) (g h : LocalGL₂) (z : Fin 2 → Hs m) (R j k : ℕ) (ε : ℝ≥0) : Prop where
  eqn (b) : GaussLe 1 ε (ψ.pull (E.eqn k h z b) - ∑ c, A b c • E.eqn (k + j) g z c)
  tube {ρ : Option (Fin 2) → ℝ≥0} : (∀ b, ρ b ∈ Set.Icc ε (E.radius R)) → ∀ x, ‖x‖₊ < 1 → (ψ.ev x ∈ E.tube k h z ρ ↔ x ∈ E.tube (k + j) g z ρ)

end Equations

variable (block) in
structure Tubes (q : ℕ) (φ log : Germ ι ι Cl) (Lifts : Γ → ℕ → Germ ι ι Cl → Prop) extends Equations block where
  field : Coef
  const_mem (k h b) : const k h b ∈ Over ι field
  slope_mem (k h b v) : slope k h b v ∈ Over ι field
  slope_eq_zero (k h b) (v : Var (Fin 2 → Hs m)) : block b ≠ some v.1 → slope k h b v = 0
  const_analytic (k h b) : const k h b ∈ analytic ι
  slope_analytic (k h b v) : slope k h b v ∈ analytic ι
  const_zero (k h b) : constantCoeff (const k h b) = 0
  slope_zero (k h b v) : constantCoeff (slope k h b v) = 0
  zero_mem (k z) : 0 ∈ inner k z
  lt_one (k z) : ∀ x ∈ inner k z, ‖x‖₊ < 1
  radius_pos (R) : 0 < radius R
  locally : ∃ δ > 0, ∀ R, ∃ C : ℝ≥0, ∀ h, IsFrame R h → ∀ᶠ k in atTop, ∃ M > 0, ∀ z₀ ∈ region (Fin 2 → Hs m) R,
    ∃ c < 1, ∃ u : Finset (MvPolynomial ι Cl), (∀ i, (ℓ : Cl)⁻¹ • .X i ^ M ∈ u) ∧ (∀ p ∈ u, ∀ d, p.coeff d ∈ field) ∧
      (∀ x, (∀ p ∈ u, ‖p.eval x‖₊ ≤ 1) → ∀ b, ‖ev (const k h b) x‖₊ ≤ C ∧ ∀ v, ‖ev (slope k h b v) x‖₊ ≤ C) ∧
      ∀ z ∈ region (Fin 2 → Hs m) R, (∀ j, Lam.spread (z j) (z₀ j) ≤ 1 + δ) → toEquations.Selects R k h z c u
  change (a : LocalGL₂) (z : Fin 2 → Hs m) : Matrix ι ι Cl
  eqn_mul (k h a z b) : toEquations.eqn k (h * a) z b = ∑ c, change a z b c • toEquations.eqn k h (a • z) c
  change_inv (a : LocalGL₂) (z : Fin 2 → Hs m) : change a⁻¹ (a • z) * change a z = 1
  change_mem (a z b c) {𝕜 : Coef} : 𝕜.Has z → change a z b c ∈ 𝕜
  change_eq_zero (a z b c) : block b ≠ block c → change a z b c = 0
  change_scalar (a : LocalGL₂) (z b c) {t : ℚ_[ℓ]} : (∀ i ∈ block b, (a i).1 = t • 1) → change a z b c = (block b).elim 1 ![t⁻¹, t] • (1 : Matrix ι ι Cl) b c
  change_le (a : LocalGL₂) (z : Fin 2 → Hs m) (b c) {i} {K : ℝ≥0} : block b = some i → (∀ j k, ‖(a i).1 j k‖₊ ≤ K ∧ ‖(a i)⁻¹.1 j k‖₊ ≤ K) →
    ‖change a z b c‖₊ ≤ K * height (z i)
  carries (γ j) : ∃ A : GL ι Cl, (∀ b c, A.1 b c ∈ field.int ∧ A⁻¹.1 b c ∈ field.int) ∧ (∀ b c, block b ≠ none ∨ block c ≠ none → A.1 b c = (1 : Matrix ι ι Cl) b c) ∧
    ∀ R h, IsFrame R h → ∀ ε > 0, ∀ᶠ k in atTop, ∀ ψ, Lifts γ j ψ → ∀ z ∈ region (Fin 2 → Hs m) R, toEquations.Carries ψ A (unitMat γ.1 * h) h z R j k ε
  carries_iterate (R h) : IsFrame R h → ∀ ε > 0, ∀ᶠ k in atTop, ∀ j, ∀ z ∈ region (Fin 2 → Hs m) R, toEquations.Carries (φ.iterate j) 1 h h z R j k ε
  special : Fin 2 → Hs m
  special_mem : special ∈ region (Fin 2 → Hs m) 0
  smul_special (γ : D'ˣ) (x : M) : γ.1 = ofM x → unitMat γ • special = special
  eqn_special : ∃ A : GL ι Cl, (∀ b c, block b ≠ block c → A.1 b c = 0) ∧ ∀ k b, toEquations.eqn k 1 special b = ∑ c, A.1 b c • (φ.iterate k).pull (log c)
  iterate_le : ∃ C, ∀ᶠ k in atTop, ∀ ρ ≤ radius 0, ∀ x ∈ toEquations.tube k 1 special fun _ => ρ, ‖(φ.iterate k).ev x‖₊ ≤ C * ρ
  mem_inner : ∃ r > 0, ∀ᶠ k in atTop, ∀ x, ‖x‖₊ < 1 → ‖(φ.iterate k).ev x‖₊ ≤ r → x ∈ inner k special

end SteinbergForms.Deform
