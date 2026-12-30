import Gln.GaussianModel.SteinbergRankThree.Lamination.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.Ordinary

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ : Type} [Leaf P]

def level (z : P) : ℕ := sInf {R | z ∈ region P R}

theorem level_le {z : P} {R} : level z ≤ R ↔ z ∈ region P R :=
  ⟨fun h => region_mono h (Nat.sInf_mem (exists_region z)), fun h => Nat.sInf_le h⟩

def stair (b : ℕ → ℝ) (i : σ) (_ : H) (z : P) : ℝ≥0 := size (b (level z)) i

namespace Jets

variable (J : Jets K P)

def Bdd (R : ℕ) (t : ℝ) (s : P → Bop K) : Prop := J.In (fun i => Sec ⊥ (region P R) fun _ => size t i) s

def Off (a : Bop K) : Prop := ∀ q, Commute (ordOp K J.chart q) a

end Jets

variable (σ P H κ) in
structure Shadow where
  g : σ → H
  f : σ → κ → P → Cl

variable [TopologicalSpace H] [MeasureSpace H]

namespace Cuts

variable (L : Cuts K P H)

open Classical in
inductive Models : ((κ → L.Fun) → L.Fun) → (σ → H → (κ → P → Cl) → P → Cl) → Prop
  | var (k : κ) : Models (fun s => s k) fun _ _ f => f k
  | zero : Models (fun _ => 0) fun _ _ _ => 0
  | add {Φ Ψ A B} : Models Φ A → Models Ψ B → Models (fun s => Φ s + Ψ s) fun i g f => A i g f + B i g f
  | app {Φ A B} : Models Φ A → IsOper B → Models (fun s => L.app B (Φ s)) fun i g f => B i (A i g f)
  | only {Φ A Z} : Models Φ A → MeasurableSet Z → Models (fun s => L.only Z (Φ s)) fun i g f => if g ∈ Z then A i g f else 0

def shadow (𝕜 : Coef) (s : κ → L.Fun) (ρ : κ → σ → H → P → ℝ≥0) : Filter (Shadow σ P H κ) :=
  𝓟 {x | (∀ i, x.g i ∈ L.window) ∧ (∀ i k, IsFn 𝕜 (x.f i k)) ∧ ∀ k R, ∀ᶠ i in σ.𝒰, x.f i k ∈ Sec 𝕜 (region P R) (ρ k i (x.g i))} ⊓
    countableGenerate {X | ∃ Φ A τ, L.Models Φ A ∧ (∀ᶠ i in σ.𝒰, ∀ g f, (∀ k, IsFn 𝕜 (f k)) → IsFn 𝕜 (A i g f)) ∧ IsWeight τ ∧
      L.LeOver 𝕜 (Φ s) τ ∧ X = {x | ∀ R t, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖A i (x.g i) (x.f i) z‖₊ ≤ τ i (x.g i) z ⊔ size t i}}

instance (𝕜) (s : κ → L.Fun) (ρ) : CountableInterFilter (L.shadow 𝕜 s ρ) := countableInterFilter_inf _ _

end Cuts

end SteinbergRankThree.Lam
