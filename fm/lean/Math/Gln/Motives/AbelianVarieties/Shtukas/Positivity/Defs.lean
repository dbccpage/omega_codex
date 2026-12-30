import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Statement
import Gln.Motives.AbelianVarieties.Shtukas.Average.MarkingDefs
import Gln.Motives.AbelianVarieties.Flags
import Gln.Motives.AbelianVarieties.CompactMetricGroups
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology
open AbelianMotives (QGroup)

def windowLaw (W : HeightedPlaceSystem) (x : ℝ) : Measure W.Place := volume.withDensity fun ω =>
  if W.char ω ∈ Galois.window ∅ x then .ofReal (Real.log (W.char ω) / W.char ω) else 0

structure Colours (W : HeightedPlaceSystem) where
  G : QGroup
  g : W.Place → G
  measurable : Measurable g
  S : Finset ℕ
  q₀ : ℕ
  lt : ∀ q ∈ S, q < q₀
  hn {Ω : Type} : (W.Place → W.Flag Ω) → W.Flag Ω

namespace Colours
variable {W : HeightedPlaceSystem} (X : Colours W) {α : Type*}

abbrev Γ : Type := X.G × GalQ

def lab (ω : W.Place) : X.Γ := (X.g ω, W.frob ω)

structure Simple (N : Subgroup GalQ) (C : X.Γ → α) : Prop where
  normal : N.Normal
  isOpen : IsOpen (N : Set GalQ)
  unram (v : AlgebraicPrime) (σ : GalQ) : v.p ∉ X.S → v.IsInertia σ → σ ∈ N
  level (γ σ) : ∀ τ ∈ N, C (γ, σ * τ) = C (γ, σ)
  finite : (Set.range C).Finite
  measurable (σ a) : MeasurableSet {γ | C (γ, σ) = a}

def Step [Zero α] (f : W.Place → α) : Prop := ∃ (T : Finset ℕ) (N : Subgroup GalQ) (C : ℕ → X.Γ → α),
  (∀ q ∈ T, q.Prime ∧ X.q₀ ≤ q) ∧ (∀ q, X.Simple N (C q)) ∧
  ∀ ω, f ω = if W.char ω ∈ T then C (W.char ω) (X.lab ω) else 0

structure Means : Prop where
  harderNarasimhan_prime {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → W.Flag Ω} : AlgebraicPrime.Simple C → X.Step (fun ω => C (W.pri ω)) →
    X.hn (fun ω => C (W.pri ω)) = W.hn C
  harderNarasimhan_move {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') {C : W.Place → W.Flag Ω} : X.Step C →
    X.hn (fun ω => W.move e (C ω)) = W.move e (X.hn C)
  harderNarasimhan_mono {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : W.Place → W.Flag Ω} : X.Step C → X.Step C' →
    (∀ᵐ ω, C ω ≤ C' ω) → X.hn C ≤ X.hn C'
  length_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C : W.Place → W.Flag Ω} : X.Step C → GaussianFoundations.Flag.mean (X.hn C) = ∫ ω, GaussianFoundations.Flag.mean (C ω)
  harderNarasimhan_shift {Ω : Type} [Finite Ω] [Nonempty Ω] {C : W.Place → W.Flag Ω} {c : W.Place → ℝ} : X.Step C → X.Step c →
    X.hn (fun ω => GaussianFoundations.Flag.shift (C ω) (c ω)) = GaussianFoundations.Flag.shift (X.hn C) (∫ ω, c ω)
  harderNarasimhan_oplus {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {C : W.Place → W.Flag Ω}
      {C' : W.Place → W.Flag Ω'} : X.Step C → X.Step C' →
    X.hn (fun ω => W.oplus (C ω) (C' ω)) = W.oplus (X.hn C) (X.hn C')
  le_pair_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C : W.Place → W.Flag Ω} (z : W.Flag Ω) : X.Step C →
    ENNReal.ofReal ((∫ ω, GaussianFoundations.Flag.pair (C ω) z) - GaussianFoundations.Flag.pair (X.hn C) z) ≤ W.height z
  height_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C : W.Place → W.Flag Ω} {b : W.Place → ℝ} : X.Step C → X.Step b →
    (∀ ω, (C ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω)))) → W.height (X.hn C) ≤ .ofReal (4 * (∫ ω, b ω) ^ 2)
  distOne_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : W.Place → W.Flag Ω} {b : W.Place → ℝ} : X.Step C → X.Step C' →
    X.Step b → (∀ ω, (C ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω)))) → (∀ ω, (C' ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω)))) →
    dist₁ (X.hn C) (X.hn C') ≤ 100 * √((∫ ω, b ω) *
      ∫ ω, dist₁ ((W.red ω (2 * b ω)).flag (C ω)) ((W.red ω (2 * b ω)).flag (C' ω)))

def mean {Ω : Type} (x s : ℝ) (C : ℝ → X.Γ → W.Flag Ω) : W.Flag Ω := @HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul s⁻¹ <| X.hn fun ω =>
  if W.char ω ∈ Galois.window ∅ x then ((s * (Real.log (W.char ω) / W.char ω) : ℝ) • C (W.char ω / x) (X.lab ω)) else 0

def graph {Ω : Type} (x s : ℝ) (C : ℝ → X.Γ → W.Flag Ω) (ν : ℝ) (γ : X.Γ) : W.Flag Ω :=
  X.mean (ν * x) (ν * s) fun u θ => C u (θ * γ⁻¹)

def horizontal {Ω : Type} (x s : ℝ) (C : ℝ → X.Γ → W.Flag Ω) (γ : X.Γ) : W.Flag Ω :=
  X.mean x s fun u θ => C u (γ * θ * γ⁻¹)

variable {I : Index} {Ω : I → Type}

structure Regular (μ : ℝ) (C : ∀ i, ℝ → X.Γ → W.Flag (Ω i)) : Prop where
  pos : 0 < μ
  simple : ∃ N : I → Subgroup GalQ, (∀ i u, X.Simple (N i) (C i u)) ∧ I.Poly fun i => Real.log (N i).index
  tame (u : I → ℝ) (z : I → X.Γ) : I.Tame fun i => C i (u i) (z i)
  close (u u' : I → ℝ) (γ γ' : I → X.G) (σ : I → GalQ) :
    (∀ᶠ i in I.𝒰, |u i - u' i| + dist (γ i) (γ' i) ≤ Real.exp (-μ * I.U i)) →
    (W.generic I).Same (fun i => C i (u i) (γ i, σ i)) fun i => C i (u' i) (γ' i, σ i)

def Graphs (K : ℝ) : Prop := ∀ {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {C : ∀ i, ℝ → X.Γ → W.Flag (Ω i)} {μ a a' : ℝ} {x x' s : I → ℝ} {j : ℕ}, X.Regular μ C → (∀ i u z, W.height (C i u z) = 0) →
  I.HasSize x a → I.HasSize x' a' → K * μ ≤ a → K * μ ≤ a' → (∀ i, 0 < s i) → 1 ≤ j →
  ∀ᶠ ω in I.nearly fun i => windowLaw W (x' i), ∃ (ν : I → ℝ) (γ : I → X.Γ),
    (∀ i, 1 ≤ ν i) ∧ Tendsto ν I.𝒰 (𝓝 1) ∧ Tendsto γ I.𝒰 (𝓝 1) ∧
    (W.fibre I ω fun i => s i * Real.exp (-(K * μ / 4) * I.U i)).Same (fun i => X.graph (x i) (s i) (C i) (ν i) (γ i))
      fun i => X.graph (x i) (s i) (C i) ((W.char (ω i) : ℝ) ^ j * ν i) (γ i * X.lab (ω i) ^ j)

def Periodic (K : ℝ) (p : ℕ) (c : W.Place → ℕ → X.G) : Prop := ∀ {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)]
    [∀ i, Nonempty (Ω i)] {C : ∀ i, ℝ → X.Γ → W.Flag (Ω i)} {μ a : ℝ} {x s : I → ℝ}, X.Regular μ C →
  (∀ i u z, W.height (C i u z) = 0) → I.HasSize x a → K * μ ≤ a → (∀ i, 0 < s i) → I.Moderate s →
  ∃ Δ : I → ℝ, (∀ i, 0 < Δ i) ∧ I.SizeLE (fun i => min (s i) 1 / Δ i) (K * a) ∧
  ∀ᶠ ω in I.nearly fun _ => W.above p, ∀ j : I → ℕ, (∀ i, 1 ≤ j i) → ∃ γ : I → X.Γ, Tendsto γ I.𝒰 (𝓝 1) ∧
    (W.fibre I ω Δ).Same (fun i => X.horizontal (x i) (s i) (C i) (γ i))
      fun i => X.horizontal (x i) ((p : ℝ) ^ j i * s i) (C i) (γ i * (c (ω i) (j i), W.frob (ω i) ^ j i))

def Local (K : ℝ) (p : ℕ) : Prop := ∀ {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {C : ∀ i, ℝ → X.Γ → W.Flag (Ω i)} {μ a : ℝ} {x s Δ : I → ℝ}, X.Regular μ C →
  (∀ (u : I → ℝ) (z : I → X.Γ), W.HeightLE (fun i => C i (u i) (z i)) fun i => Δ i / I.U i ^ 10) →
  I.HasSize x a → K * μ ≤ a → (∀ i, 0 < s i) → (∀ i, 0 < Δ i) → I.HasSize (s / Δ) (a / 2) →
  ∀ᶠ ω in I.nearly fun _ => W.above p, ∀ e : ∀ i, Equiv.Perm (Ω i),
    (∀ (u : I → ℝ) (z : I → X.Γ), (W.fibre I ω Δ).Same (fun i => W.move (e i) (C i (u i) (z i))) fun i => C i (u i) (z i)) →
    ∃ (ν : I → ℝ) (γ : I → X.Γ),
    (∀ i, 1 ≤ ν i) ∧ Tendsto ν I.𝒰 (𝓝 1) ∧ Tendsto γ I.𝒰 (𝓝 1) ∧
    (W.fibre I ω 0).Same (fun i => W.move (e i) (X.graph (x i) (s i) (C i) (ν i) (γ i)))
      fun i => X.graph (x i) (s i) (C i) (ν i) (γ i)

def Wild (K : ℝ) (p : ℕ) : Prop := ∃ ε > 0, ∀ {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {C : ∀ i, ℝ → X.Γ → W.Flag (Ω i)} {μ a : ℝ} {x : I → ℝ} {j : ℕ}, X.Regular μ C → (∀ i u z, W.height (C i u z) = 0) →
  I.HasSize x a → K * μ ≤ a → 1 ≤ j → ∃ Δ : I → ℝ, (∀ i, 0 < Δ i) ∧ I.SizeLE (fun i => (Δ i)⁻¹) (K * a) ∧
  ∃ᶠ ω in I.nearly fun _ => W.above p, ∃ (c : I → X.G) (ν : I → ℝ) (γ : I → X.Γ),
    (∀ i, 1 ≤ ν i) ∧ Tendsto ν I.𝒰 (𝓝 1) ∧ Tendsto γ I.𝒰 (𝓝 1) ∧
    (∀ᶠ i in I.𝒰, ε ≤ dist (c i) 1) ∧
    (W.fibre I ω Δ).Same (fun i => X.graph (x i) 1 (C i) (ν i) (γ i))
      fun i => X.graph (x i) 1 (C i) ((p : ℝ) ^ j * ν i) (γ i * (c i, W.frob (ω i) ^ j))

def Sees (H : Subgroup X.G) (A : Subgroup GalQ) : Prop := IsOpen (H : Set X.G) ∧
  ∀ᶠ q in atTop, ∀ᵐ ω ∂W.above q, (X.g ω ∈ H ↔ W.frob ω ∈ A)

structure IsCover (K : ℝ) : Prop extends X.Means where
  one_le : 1 ≤ K
  dense {A : Set X.G} : IsOpen A → A.Nonempty → ∃ c > 0, ∀ᶠ x in atTop, c ≤ (windowLaw W x).real {ω | X.g ω ∈ A}
  graphs : X.Graphs K
  prime {p : ℕ} : p.Prime → p ∉ X.S → X.Wild K p ∨ X.Local K p ∧ ∃ c, X.Periodic K p c ∧
    ∀ (H) (A : Subgroup GalQ), X.Sees H A → IsOpen (A : Set GalQ) → (∀ (v : AlgebraicPrime) σ, v.p ∉ X.S → v.IsInertia σ → σ ∈ A) →
      ∃ f ≥ 1, ∀ᵐ ω ∂W.above p, ∀ j ≥ 1, c ω (f * j) ∈ H

structure RealForm {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] (V : GalRep R O) (tr : O →ₗ[R] R) where
  d : ℕ
  H : Subgroup X.G
  π : X.G → Matrix (Fin d) (Fin d) ℝ
  ramified : V.S = X.S
  sees : X.Sees H V.G
  map_mul : ∀ γ ∈ H, ∀ γ' ∈ H, π (γ * γ') = π γ * π γ'
  orthogonal (γ) : (π γ).transpose * π γ = 1
  lipschitz : ∃ C : ℝ, ∀ γ γ' k l, |π γ k l - π γ' k l| ≤ C * dist γ γ'
  frob : ∀ᶠ q : ℕ in atTop, ∀ᵐ ω ∂W.above q, W.frob ω ∈ V.G →
    (∃ u : ℤ, tr (V.ρ (W.frob ω)) = u ∧ q * (π (X.g ω)).trace = 2 * u) ∧
    ∃ Q : Polynomial ℤ, ((q : ℝ) • π (X.g ω)).charpoly = Q.map (Int.castRingHom ℝ) ∧
      Polynomial.aeval (V.ρ (W.frob ω)) Q = 0

structure RealForm.Full {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] {V : GalRep R O} {tr : O →ₗ[R] R}
    {X : Colours W} (F : X.RealForm V tr) : Prop where
  galois : V.G = ⊤
  real : F.H = ⊤
  injective : Function.Injective F.π
  existsPrimePowFraction {p : ℕ} : p.Prime → p ∉ X.S → ∀ ε > 0, ∃ j ≥ 1, ∃ u : ℤ, F.d - ε ≤ 2 * u / (p : ℝ) ^ j ∧
    ∀ ω, W.char ω = p → tr (V.ρ (W.frob ω) ^ j) = u

end Colours

def Covered (W : HeightedPlaceSystem) (m : Motive) : Prop := ∃ (X : Colours W) (K : ℝ), X.IsCover K ∧ Nonempty (X.RealForm m.V m.tr) ∧
  ∃ (m' : Motive) (F : X.RealForm m'.V m'.tr), F.Full

end ShtukaTheory.Positive
