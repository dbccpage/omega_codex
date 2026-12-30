import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.FiniteTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.FiniteTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.RowModule

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Set Covers
open Summit.Model (dim)
open Transport (Dom ground IsAmple)

noncomputable section

variable {P I : Type} [Divisors P] {d J : ℕ} {X : Summit.Model P d} {H : (convex P).Convex}

variable (X) in
structure Factor where
  Q : ℕ → P → ℝ
  (𝓦 bases : Set (P → ℝ))
  moves : Filter (P → P)
  (base letters : Set X.F)
  slack : ℝ

variable (I H) in
structure Scale where
  l : Filter I
  [countable : l.IsCountablyGenerated]
  N : I → ℝ
  top : Tendsto N l atTop
  𝒵 : I → Set (P → ℝ)
  t : I → Transport.Test H

open Transport Frame in
def Decide {J : Type} (𝓕 : ℝ → Filter X.F) (p Q Z : Deg H) (𝒵 : Set (P → ℝ)) (τ : Test H) (δ θ α : ℝ) (ω : ℝ → ℝ) (𝓣 : Finset ℚ) (t : J → ℚ × ℚ) (f : J → X.F) (s : ℝ := 1) : Prop :=
  ∀ ⦃Y : X.Over⦄ ⦃E : Bool → Y.Cx H⦄ ⦃R⦄ ⦃sites taken : Site ↪ Site⦄, Disjoint (range sites) (range taken) →
    (∀ j, IsFine 𝒵 p (E j) ∧ Transport.size p (E j) ≤ s ∧ ∀ x ∈ Ioc 0 1, thinAt p x (E j) ≤ ω x) → Alike p Q Z 𝓕 sites ((↑) '' (𝓣 : Set ℚ)) (Icc 0 1) δ (rowsOf <| E ·) R →
    (∀ k, ∀ b ∈ Icc (0 : ℝ) 1, Respects p R θ δ (((t k).1 : ℝ) • Q + b • Z) (((t k).2 : ℝ) • Q + b • Z) (move taken (f k))) → |τ (E true).obj.chi - τ (E false).obj.chi| ≤ α

namespace Factor

variable (F : Factor X) (S : Scale I H) (Q h Z : Deg H)

def near (D : P → ℝ) : Filter X.F := comap X.self.embed (X.self.nearby D) ⊓ 𝓟 F.base

structure IsBounded (t : I → Transport.Test H) (a Δ : ℝ) : Prop where
  deep : Transport.Deep X S.l t S.𝒵 (fun i => h + S.N i • Z) a
  boundary : ∀ W ∈ F.𝓦, ∀ y > (0 : ℝ), ∀ u : Deg H, IsConvex u.1 → IsConvex (u.1 - F.slack • y • W) →
    Transport.Deep X S.l t (fun i => insert (y • W) (S.𝒵 i)) (fun i => h + u + S.N i • Z) Δ

structure IsGood (β : Set (P → P)) (a Δ ε : ℝ) : Prop where
  small : ∀ᶠ i in S.l, (S.𝒵 i).Finite ∧ Transport.AreSmall X.self (S.𝒵 i) ((ε * S.N i) • Z)
  full : ∃ b, ExactTestTheory.HasFull X S.l (fun i => h + S.N i • Z) S.t b
  own : F.IsBounded S h Z S.t a Δ
  moved : ∀ ρ ∈ β, F.IsBounded S (ExactTestTheory.relabel ρ h) Z (fun i => ExactTestTheory.moved ρ (S.t i)) a Δ
  steady : ∀ ρ ∈ β, Transport.Deep X S.l (fun i => S.t i - ExactTestTheory.moved ρ (S.t i)) S.𝒵 (fun i => h + ExactTestTheory.relabel ρ h + S.N i • Z) ε
  whole : ∀ᶠ i in S.l, ∃ n : ℕ, S.N i = n
  few : ∃ n : ℕ, ∀ᶠ i in S.l, (S.𝒵 i).encard ≤ n ∧ ∀ g ∈ S.𝒵 i, (ε * S.N i) • Z.1 - g ∈ F.bases
  finite (X' : Summit.Model P d) [NeZero d] ⦃u : Deg H⦄ ⦃ν : I → ℝ⦄ ⦃c : ℝ⦄ : IsAmple (X.self.all.rich H) u → Diagonal.IsLarge u.1 → 0 < c → (∀ᶠ i in S.l, c * S.N i ≤ ν i) →
    Diagonal.NearlyFinite X' F.moves S.l (u + ν · • Z) S.t

def HasStableTests {X₁ : Summit.Model P d} (G : Factor X₁) (labels : Set (P → P)) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ s > 0, ∀ (m a : ℝ), ∀ α > 0, ∃ ε > 0, ∀ β ∈ F.moves, ∃ (J : ℕ) (𝓣 : Finset ℚ),
  (∀ t ∈ 𝓣, (t : ℝ) ∈ Icc 0 1) ∧ ∃ δ > 0, ∀ᶠ j in atTop, ∀ᶠ H in Summit.Fibres.polars P, ∀ ⦃Q h Z₀ : Deg H⦄, X.IsBig H →
  majorant ≤ H.1 → (∀ ρ ∈ labels, SameDegrees H H ρ) → Q.1 = F.Q j → IsAmple (X.self.all.rich H) h →
  Diagonal.IsLarge h.1 → h.1 ∈ Icc 0 (m • majorant) → Z₀.1 ∈ F.bases → ∀ᶠ c : ℝ in 𝓝[>] 0, ∃ Δ > 0,
  ∀ ⦃Z : Deg H⦄, Z.1 ∈ F.bases → Z₀.1 ≤ Z.1 → ∀ ⦃I : Type⦄ (S : Scale I H), G.IsGood S h Z β a Δ ε →
  ∀ z : I → Deg H, (∀ i, S.𝒵 i = {(z i).1}) → (∀ᶠ i in S.l, Transport.AreSmall X.self (S.𝒵 i) (δ • S.N i • Z)) →
  ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ θ in 𝓝[>] 0, ∃ (t : Fin J → ℚ × ℚ) (f : Fin J → X.F), letI K : ℝ := K; letI p (N : ℝ) := K • (Q + c • h + N • Z)
    (∀ k, t k ∈ 𝓣 ×ˢ 𝓣 ∧ f k ∈ F.letters ∧ ∃ N e σ q, IsRatio (p N) θ (((t k).2 - (t k).1 : ℝ) • K • Q) e (ground X.self (f k)) σ q) ∧
    ∀ᶠ i in S.l, letI Z := K • S.N i • Z; Decide (fun e => F.near (e • Z.1)) (p (S.N i)) (K • Q) Z (S.𝒵 i) (S.t i) δ θ α ω 𝓣 t f s

end Factor

end

end FormsAsCovers.Summit.Robustness
