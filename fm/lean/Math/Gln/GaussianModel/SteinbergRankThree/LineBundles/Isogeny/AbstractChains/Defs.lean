import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Real
noncomputable section
namespace SteinbergRankThree.Isogeny
open MeasureTheory ProbabilityTheory Matrix Filter Topology

structure Law (α : Type) where
  Ω : Type
  [fin : Fintype Ω]
  w : Ω → ℝ
  val : Ω → α
  nonneg (i) : 0 ≤ w i
  total : ∑ i, w i = 1

attribute [instance] Law.fin

def Law.mean {α : Type} (X : Law α) (φ : α → ℝ) : ℝ := ∑ i, X.w i * φ (X.val i)

abbrev Cls (ι : Type) := Bool → Matrix ι ι ℝ

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Cls

def Nonneg (Z : Cls ι) : Prop := ∀ f, (Z f).PosSemidef

def Pos (Z : Cls ι) : Prop := ∀ f, (Z f).PosDef

def deg (M Z : Cls ι) : ℝ := ∑ f, (M f * Z f).trace

def line (f : Bool) (s : ι → ℝ) : Cls ι := Pi.single f (vecMulVec s s)

def push (R : Matrix ι κ ℝ) (Z : Cls κ) : Cls ι := fun f => R * Z f * Rᵀ

end Cls

def Law.form (g : Law (Cls ι)) (Z Z' : Cls ι) : ℝ := g.mean fun M => M.deg Z * M.deg Z'

def Law.bracket (g : Law (Cls ι)) (Z Z' : Cls ι) : ℝ := g.mean fun M => ∑ f, (M f * Z f * M f * Z' f).trace

structure Chains (ι : Type) where
  M : Law (Cls ι)
  Chain : Type
  [order : Preorder Chain]
  g : Chain → Law (Cls ι)
  (σ σ₀ : Chain → Cls ι → ℝ)
  gap : Chain → Bool → (ι → ℝ) → ℝ
  mix : Chain → (ι → ℝ) → ℝ

attribute [instance] Chains.order

open Cls

structure Chains.Lawful (S : Chains ι) : Prop where
  M_symm (i f) : (S.M.val i f).IsSymm
  g_symm (c i f) : ((S.g c).val i f).IsSymm
  σ_nonneg (c) {Z : Cls ι} : Z.Nonneg → 0 ≤ S.σ c Z
  σ_add (c) {Z Z' : Cls ι} : Z.Nonneg → Z'.Nonneg → S.σ c (Z + Z') ≤ S.σ c Z + S.σ c Z'
  σ_smul (c) {Z : Cls ι} {t : ℝ} : Z.Nonneg → 0 ≤ t → S.σ c (t • Z) ≤ t * S.σ c Z
  σ_sq (c) {Z : Cls ι} : Z.Nonneg → S.σ c Z ^ 2 = S.σ₀ c Z ^ 2 + (S.g c).form Z Z
  le_σ (c) {Z : Cls ι} : Z.Nonneg → S.M.form Z Z ≤ S.σ c Z ^ 2
  σ_mono {c c'} {Z : Cls ι} : c ≤ c' → Z.Nonneg → S.σ c Z ≤ S.σ c' Z
  g_mono {c c'} (Ξ : Cls ι) : c ≤ c' → (S.g c).form Ξ Ξ ≤ (S.g c').form Ξ Ξ
  refine (c) {Z : Cls ι} {ε : ℝ} : Z.Pos → 0 < ε → ∃ c', c ≤ c' ∧ S.σ c' Z ≤ S.σ c Z ∧ S.σ₀ c' Z ^ 2 ≤ ε ∧
    ∀ Z' : Cls ι, Z'.Nonneg → (S.g c').form Z Z' ≤ (S.g c).form Z Z' + S.σ₀ c Z * S.σ₀ c Z'
  bogomolov (c) {Z Z' : Cls ι} : Z.Nonneg → Z'.Nonneg →
    S.M.form Z Z' - S.M.bracket Z Z' + (S.g c).bracket Z Z' ≤ (S.σ c (Z + Z') ^ 2 - S.σ c Z ^ 2) / 2
  gap_sq (c f s) : S.gap c f s ^ 2 ≤
    (S.g c).form (line f s) (line f s) - S.M.form (line f s) (line f s) + 2 * S.σ₀ c (line f s) * √(S.M.form (line f s) (line f s))
  tail (c f s) {T : ℝ} : 0 < T → (S.g c).mean (fun M => max (|M.deg (line f s)| - T) 0 ^ 2) ≤
    2 * S.gap c f s ^ 2 + 2 * S.M.mean (fun M => M.deg (line f s) ^ 4) / T ^ 2
  mix_le {c c'} (s) : c ≤ c' →
    S.mix c s ≤ √((S.g c').form (line true s + line false s) (line true s + line false s)) + S.gap c' true s + S.gap c' false s

abbrev gauss (ι : Type) [Fintype ι] : Measure (ι → ℝ) := .pi fun _ => gaussianReal 0 1

structure Chains.GaussianMixingBounds [DecidableEq ι] (S : Chains ι) (c : S.Chain) (r β C ε : ℝ) : Prop where
  large : 1 ≤ ε * Fintype.card ι
  small : Fintype.card ι * r ^ 2 ≤ ε
  traceless (i) : (S.M.val i true).trace = 0
  sigmaSqLe : S.σ c (r ^ 2 • 1) ≤ ε
  opposite : ∫ s, S.M.mean (fun M => M.deg (line true (r • s) + line false (r • s)) ^ 2) ∂gauss ι ≤ ε
  moment (f) : ∫ s, S.M.mean (fun M => M.deg (line f (r • s)) ^ 4) ∂gauss ι ≤ C
  mixes : β ≤ ∫ s, S.mix c (r • s) ∂gauss ι

structure Ensemble (S : Chains ι) (κ : Type) [Fintype κ] where
  law : Law (S.Chain × Matrix ι κ ℤ)
  d : ℕ
  pos : 0 < d
  injective (i) : Function.Injective (law.val i).2.mulVec

def Ensemble.mean {S : Chains ι} (E : Ensemble S κ) (φ : S.Chain → Matrix ι κ ℝ → ℝ) : ℝ :=
  E.law.mean fun x => φ x.1 ((E.d : ℝ)⁻¹ • x.2.map (↑))

structure Forget {N : ℕ → Type} [∀ n, Fintype (N n)] {S : ∀ n, Chains (N n)} (E : ∀ n, Ensemble (S n) κ) (β : ℝ) : Prop where
  length (s : κ → ℤ) : Tendsto (fun n => (E n).mean fun _ R => (R *ᵥ fun i => s i) ⬝ᵥ (R *ᵥ fun i => s i)) atTop (𝓝 0)
  σ₀ (f) (s : κ → ℤ) : Tendsto (fun n => (E n).mean fun c R => (S n).σ₀ c (line f (R *ᵥ fun i => s i)) ^ 2) atTop (𝓝 0)
  tail (f) (s : κ → ℤ) : ∃ C : ℝ, ∀ T > 0, ∀ ε > 0, ∀ᶠ n in atTop,
    ((E n).mean fun c R => ((S n).g c).mean fun M => max (|M.deg (line f (R *ᵥ fun i => s i))| - T) 0 ^ 2) ≤ C / T ^ 2 + ε
  moment (f) (s : κ → ℤ) : ∃ C, ∀ n, ((E n).mean fun _ R => (S n).M.mean fun M => M.deg (line f (R *ᵥ fun i => s i)) ^ 4) ≤ C
  form (Ξ Ξ' : Cls κ) : (∀ f, (Ξ f).IsSymm) → (∀ f, (Ξ' f).IsSymm) →
    Tendsto (fun n => (E n).mean fun c R => ((S n).g c).form (push R Ξ) (push R Ξ') - (S n).M.form (push R Ξ) (push R Ξ')) atTop
      (𝓝 (β * ∑ f, (Ξ f * Ξ' (!f)).trace))
