import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.NefWeights
import Gln.GaussianModel.MaassForms.AdicConstants.Scale

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology
open scoped NNReal

variable {σ : Scale} {H P : Type} {α : Type*}

structure IsExponent (n : ℝ → σ → ℕ) : Prop where
  of_nonpos {t} : t ≤ 0 → n t = 0
  tendsto {t} : 0 ≤ t → Tendsto (fun i => (n t i / σ.N i : ℝ)) σ.𝒰 (𝓝 t)
  add {s t} : 0 ≤ s → 0 ≤ t → ∀ᶠ i in σ.𝒰, n (s + t) i = n s i + n t i
  dvd (t) {m : ℕ} : m ≠ 0 → ∀ᶠ i in σ.𝒰, m ∣ n t i
  square : ∀ᶠ i in σ.𝒰, IsSquare (n 1 i)

@[irreducible] def expo : ℝ → σ → ℕ := Classical.epsilon IsExponent

def IsCount (n : σ → ℕ) : Prop := ∃ c : ℕ, ∀ᶠ i in σ.𝒰, n i ≤ c * σ.N i

def IsStep [TopologicalSpace H] [MeasurableSpace H] (f : H → α) : Prop :=
  ∀ C, IsCompact C → ∃ S : Finset (Set H), (∀ Z ∈ S, MeasurableSet Z) ∧ ∀ g ∈ C, ∀ g' ∈ C, (∀ Z ∈ S, g ∈ Z ↔ g' ∈ Z) → f g = f g'

variable [Datum] [Leaf P]

def size (t : ℝ) (i : σ) : ℝ≥0 := (ℓ : ℝ≥0) ^ (t * σ.N i)

inductive NefSeq (𝕜 : Coef) (Y : Set P) : (σ → P → ℝ≥0) → Prop
  | power {τ n} : NefOn 𝕜 Y τ → IsCount n → NefSeq 𝕜 Y fun i z => τ z ^ n i
  | protected mul {ρ τ} : NefSeq 𝕜 Y ρ → NefSeq 𝕜 Y τ → NefSeq 𝕜 Y fun i z => ρ i z * τ i z
  | protected congr {ρ τ} : NefSeq 𝕜 Y ρ → (∀ᶠ i in σ.𝒰, Set.EqOn (ρ i) (τ i) Y) → NefSeq 𝕜 Y τ

section

variable [TopologicalSpace H] [MeasurableSpace H]

structure IsWeight (ρ : σ → H → P → ℝ≥0) : Prop where
  step (R) : IsStep fun g (i : σ) (z : region P R) => ρ i g z
  le (R g) : ∃ t, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ρ i g z ≤ size t i

structure IsMetric (ρ : σ → H → P → ℝ≥0) : Prop extends IsWeight ρ where
  ge (R g) : ∃ t, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, size t i ≤ ρ i g z

structure IsNef (ρ : σ → H → P → ℝ≥0) : Prop extends IsWeight ρ where
  seq : ∃ 𝕜, ∀ R g, NefSeq 𝕜 (region P R) (ρ · g)

structure IsWide (ω : P → ℝ≥0) (ρ : σ → H → P → ℝ≥0) : Prop extends IsWeight ρ where
  out : ∃ ε > 0, IsNef fun i g z => ρ i g z / ω z ^ expo ε i

end

structure IsMult (f : σ → P → Cl) : Prop where
  isFn : ∃ 𝕜, ∀ᶠ i in σ.𝒰, IsFn 𝕜 (f i)
  le (R) : ∃ t, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i z‖₊ ≤ size t i

def IsNull (f : σ → P → Cl) : Prop := ∀ R t, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i z‖₊ ≤ size t i

structure IsLinear (𝕜 : Coef) (A : (P → Cl) → P → Cl) : Prop where
  isFn {f} : IsFn 𝕜 f → IsFn 𝕜 (A f)
  add {f g} : IsFn 𝕜 f → IsFn 𝕜 g → A (f + g) = A f + A g
  smul {c : Cl} {f} : c ∈ 𝕜 → IsFn 𝕜 f → A (c • f) = c • A f

structure IsOper (A : σ → (P → Cl) → P → Cl) : Prop where
  linear : ∃ 𝕜₀, ∀ᶠ i in σ.𝒰, ∀ 𝕜 ≥ 𝕜₀, IsLinear 𝕜 (A i)
  le (R) : ∃ R' t, ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region P R') 1, ∀ z ∈ region P R, ‖A i f z‖₊ ≤ size t i

structure IsProjection (A : σ → (P → Cl) → P → Cl) (r : ℝ) : Prop where
  isOper : IsOper A
  le : ∃ R', ∀ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region P R') 1, ∀ z ∈ region P R, ‖A i f z‖₊ ≤ size t i
  basis : ∃ (𝕜 : Coef) (B : σ → Type) (_ : ∀ i, Fintype (B i)) (b : ∀ i, B i → P → Cl),
    Tendsto (fun i => (Fintype.card (B i) / σ.N i ^ Fintype.card (Var P) : ℝ)) σ.𝒰 (𝓝 r) ∧ ∀ᶠ i in σ.𝒰, LinearIndependent Cl (b i) ∧
      (∀ u, IsFn 𝕜 (b i u) ∧ A i (b i u) = b i u) ∧ ∀ 𝕜' f, IsFn 𝕜' f → A i f ∈ Submodule.span Cl (Set.range (b i))

theorem IsProjection.uniform {A : σ → (P → Cl) → P → Cl} {r} (h : IsProjection A r) :
    ∀ᶠ 𝕜 : Coef in atTop, ∃ R', ∀ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region P R') 1, ∀ z ∈ region P R, ‖A i f z‖₊ ≤ size t i :=
  .of_forall fun 𝕜 => h.le.imp fun _ h R => (h R).imp fun _ h => h.mono fun _ h => h 𝕜

variable {Γ : Type} [Group Γ] [MulAction Γ P]

variable (σ Γ P) in
@[ext] structure Cocycle where
  toFun : Γ → σ → P → Cl
  isFn (γ i) : IsFn ⊥ (toFun γ i)
  isMult (γ) : IsMult (toFun γ)
  one (i z) : toFun 1 i z = 1
  mul (γ δ : Γ) (i z) : toFun (γ * δ) i z = toFun γ i z * toFun δ i (γ⁻¹ • z)

instance : CoeFun (Cocycle σ P Γ) fun _ => Γ → σ → P → Cl := ⟨Cocycle.toFun⟩

def Cocycle.Keeps [MulAction Γ H] (j : Cocycle σ P Γ) (ρ : σ → H → P → ℝ≥0) : Prop :=
  ∀ γ : Γ, ∀ᶠ i in σ.𝒰, ∀ g z, ‖j γ i z‖₊ * ρ i (γ⁻¹ • g) (γ⁻¹ • z) = ρ i g z

variable (Γ P) in
structure Polarisation where
  ω : P → ℝ≥0
  ample : Ample ω
  factor : Γ → P → Cl
  isFn (γ) : IsFn ⊥ (factor γ)
  one (z) : factor 1 z = 1
  mul (γ δ : Γ) (z) : factor (γ * δ) z = factor γ z * factor δ (γ⁻¹ • z)
  keeps (γ : Γ) (z) : ‖factor γ z‖₊ * ω (γ⁻¹ • z) = ω z

end SteinbergRankThree.Lam
