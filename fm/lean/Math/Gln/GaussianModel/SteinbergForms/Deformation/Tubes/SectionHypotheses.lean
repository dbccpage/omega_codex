import Gln.GaussianModel.SteinbergForms.Deformation.Defs
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Evaluation

noncomputable section

namespace SteinbergForms.Deform

open MvPowerSeries Abelian SteinbergRankThree.Half Filter Topology Maass
open Fintype (card)
open Submodule (span)

section

variable [SteinbergRankThree.Datum] {ι κ α : Type} {𝕜 : Coef}

variable (ι) in
def integralSeries₃ (𝕜 : Coef) : Subalgebra 𝕜.int (MvPowerSeries ι Cl) where
  carrier := {f | ∀ d, coeff d f ∈ 𝕜.int}
  mul_mem' a b d := by classical rw [coeff_mul]; exact sum_mem fun p _ => mul_mem (a _) (b _)
  add_mem' a b d := add_mem (a d) (b d)
  algebraMap_mem' c d := by
    classical
    rw [MvPowerSeries.algebraMap_apply, coeff_C]; split_ifs; exacts [c.2, zero_mem _]

theorem mem_integralSeries {f} : f ∈ integralSeries₃ ι 𝕜 ↔ ∀ d, coeff d f ∈ 𝕜.int := .rfl

variable [Fintype ι] [Fintype κ]

variable (𝕜) in
structure IsBasis (ψ : Germ ι ι Cl) (e : κ → MvPowerSeries ι Cl) : Prop where
  germ (i : ι) : ψ i ∈ integralSeries₃ ι 𝕜
  mem (j : κ) : e j ∈ integralSeries₃ ι 𝕜
  onto : ∀ f ∈ integralSeries₃ ι 𝕜, ∃ c : κ → MvPowerSeries ι Cl, (∀ j, c j ∈ integralSeries₃ ι 𝕜) ∧ ∑ j, e j * ψ.pull (c j) = f
  indep (c : κ → MvPowerSeries ι Cl) : (∀ j, c j ∈ integralSeries₃ ι 𝕜) → ∑ j, e j * ψ.pull (c j) = 0 → c = 0

variable (𝕜) in
def Copies (ψ : α → Germ ι ι Cl) (r D : ℕ) (m : ℝ) (Θ Θ' : Set (α → MvPowerSeries ι Cl)) : Prop :=
  ∃ (e : Fin r → α → MvPowerSeries ι Cl) (s : Finset (α → MvPowerSeries ι Cl)),
    (∀ a, IsBasis 𝕜 (ψ a) (e · a)) ∧ (∀ f ∈ s, ∀ a, f a ∈ integralSeries₃ ι 𝕜) ∧ s.card ≤ m ∧
    ∀ Z : Submodule 𝕜.int (α → MvPowerSeries ι Cl), (∀ f ∈ s, f ∈ Z) → (∀ f : α → MvPowerSeries ι Cl, (∀ a, f a ∈ integralSeries₃ ι 𝕜) → (ℓ : 𝕜.int) ^ D • f ∈ Z) →
      span 𝕜.int (⋃ j, (fun f a => e j a * (ψ a).pull (f a)) '' Θ) ⊔ Z = span 𝕜.int Θ' ⊔ Z

variable (ι α) in
structure Series where
  field : Coef
  set (k : ℕ) (t : ℝ) : Set (α → MvPowerSeries ι Cl)
  mem (k : ℕ) (t : ℝ) : ∀ f ∈ set k t, ∀ a, f a ∈ integralSeries₃ ι field

structure Series.IsPlain [DecidableEq α] (x : Series ι α) {σ : Scale} (p : Fibre σ (Option α)) (χ : Germ ι ι Cl) (w : ι → ℝ) (ν : α → ℝ) (t u : ℝ) : Prop where
  free : IsEmpty p.Rel
  size : Tendsto (fun i => card (p.Row i) / (u * σ.N i ^ card ι)) σ.𝒰 (𝓝 p.size)
  gen : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i in σ.𝒰, ∃ e : p.Row i ≃ Σ a, {d : ι →₀ ℕ // d.weight w < ν a * σ.N i}, ∀ b,
    𝕜.columns (p.gen b i) = span 𝕜.int ((fun f j => if ∀ a ∈ b, a = (e j).1 then coeff (e j).2.1 (χ.pull (f (e j).1)) else 0) '' x.set 0 (t * σ.N i))

end

namespace Series

variable [Datum] {ι α : Type} [Fintype ι] (q : ℕ) (φ : Germ ι ι Cl) (Lifts : Γ → ℕ → Germ ι ι Cl → Prop) (x x' : Series ι α)

def Moves (𝕜 : Coef) (γ : Γ) (ε : ℝ) : Prop := ∃ j, ∀ c : ℝ, ∀ᶠ k in atTop, ∃ ψ : α → Germ ι ι Cl, (∀ a, Lifts γ j (ψ a)) ∧ ∀ᶠ t : ℝ in atTop,
  Copies 𝕜 ψ ((q ^ j) ^ card ι) ⌊c * t⌋₊ (ε * (q ^ (k + j) * t) ^ card ι) (x.set k t) (x'.set (k + j) t)

structure Rules : Prop where
  q_pos : 0 < q
  level : ∀ᶠ 𝕜 : Coef in atTop, ∀ (k j : ℕ) (c : ℝ), ∀ ε > 0, ∀ᶠ t : ℝ in atTop,
    Copies 𝕜 (fun _ => φ.iterate j) ((q ^ j) ^ card ι) ⌊c * t⌋₊ (ε * t ^ card ι) (x.set k t) (x.set (k + j) t)
  small : ∃ N > 0, ∃ C > 0, ∀ᶠ 𝕜 : Coef in atTop, ∀ ε ∈ Set.Ioc (0 : ℝ) C⁻¹, ∀ γ : Γ, (addr γ.1.1 - 1 : Addr) ∈ Addr.small N ε → Moves q Lifts x x 𝕜 γ (C * ε)

def Takes (u : G) : Prop := ∀ ε > 0, ∃ᶠ γ in comap Γ.toG (𝓝 u), ∀ᶠ 𝕜 : Coef in atTop, Moves q Lifts x x' 𝕜 γ ε

end Series

end SteinbergForms.Deform
