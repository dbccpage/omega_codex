import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.InvariantDeficiency
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} (K : Rounding F.first)
  (ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ) (D : ι → Deg H)

variable (F) in
def Cancels (τ : ι → Transport.Test H) : Prop := ∀ h : Point, h.Pos → ∀ ε > 0, ∀ᶠ n in F.𝒰, ∀ ⦃Y : X.Over⦄ ⦃O : Y.Cx H⦄, Transport.IsThick O → LiesOn (D n) O →
  |τ n (lifted (ν true n) O - lifted (ν false n) O)| ≤ ε * Transport.size (F.deg h n) O

def TestIndistinguishable {E : Stage F} (w g : Point) (Z : Bool → E.Sub) (γ : ℝ) : Prop :=
  (∀ σ, quotientIrregularity w g (Z σ) ≤ γ) ∧ ∀ ⦃τ A⦄, F.Bounds w τ A → Cancels F ν D τ → |test τ w g (Z true) - test τ w g (Z false)| ≤ A * γ

structure FirstSliceChain (E₀ : Stage F) (W : Finset Point) (g : Point) (T : Finset ℚ≥0) (k : ℕ) (ω γ : ℝ) where
  E : Stage F
  π (σ : Bool) (n : ι) : Shifted (E.M n) 0
  isProj (σ : Bool) : IsProj (π σ)
  breadth (σ : Bool) (n : ι) {a : Deg H} : IsConvex a.1 → breadth (π σ) n a = lifted (ν σ n) (E₀.sheaf n).cx a / E₀.unit n
  slope : ℕ → ℝ
  slope_mem : ∀ j ≤ k, slope j ∈ Set.Icc (steep d)⁻¹ (steep d)
  slope_succ : ∀ j < k, slope (j + 1) - slope j ∈ Set.Icc 0 (2 * ω)
  J : Bool → ℕ → (K.on E).Part
  isDef (σ : Bool) (j : ℕ) : (K.family E).Def g (J σ j)
  mono (σ : Bool) : Monotone (J σ)
  zero (σ : Bool) : J σ 0 = (K.family E).bot
  last (σ : Bool) : ∀ j ≥ k, J σ j = crown K (π σ)
  Z : Bool → ℕ → (K.on E).Sub
  inside (σ : Bool) : ∀ j ≤ k, ∀ e, Sits (g + e) (principal (part K (π σ) ⊓ K.rel E)) (principal (Z σ j)) ∧ Sits (g + e) (principal (Z σ j)) (principal (part K (π σ)))
  agree (σ : Bool) : ∀ j ≤ k, ∀ e : Point, e .round = 0 → e .rest = 0 → Agree (g + e) (principal (Z σ j) ⊔ (K.family E).bot) ((K.family E).span e (J σ j))
  flaw (σ : Bool) : ∀ w ∈ W, ∀ j ≤ k, ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ t ∈ T, quotientIrregularity w (g + Dir.one.by a + Dir.two.by t) (Z σ j) ≤ γ
  test {τ : ι → Transport.Test H} {A : ℝ} : ∀ w ∈ W, F.Bounds w τ A → Cancels F ν D τ → ∀ j ≤ k, ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ t ∈ T,
    |test τ w (g + Dir.one.by a + Dir.two.by t) (Z true j) - test τ w (g + Dir.one.by a + Dir.two.by t) (Z false j)| ≤ A * γ

variable {K ν D} in
def FirstSliceChain.Stay {E₀ w g T k ω γ} (S : FirstSliceChain K ν D E₀ w g T k ω γ) (Δ : Deform F) : Prop :=
  ∀ σ, ∀ j ≤ k, ∀ t ∈ T, Stays K Δ (g + Dir.two.by t) (S.slope j) (crown K (S.π σ)) ((K.family S.E).span (Dir.two.by t) (S.J σ j)) γ

def AreRound (K' : Rounding F.second) (Λ : ℚ≥0) (W : Finset Point) (g : Point) (T : Finset ℚ≥0) {E : Stage F} (Z : Bool → (K.on E).Sub) (γ : ℝ) : Prop :=
  ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ t ∈ T, (∀ σ, ∀ᶠ n in F.𝒰, Rough.IsNear (GradedSubmodules.quot (Z σ n)) (F.deg (Λ • ray) n) {F.deg (g + Dir.one.by a + Dir.two.by t) n} (γ * (K.on E).unit n)) ∧
    ∀ w ∈ W, TestIndistinguishable ν D w (g + Dir.one.by a + Dir.two.by (t + K'.ℓ)) (fun σ => (Z σ).inner K'.toMult ⊔ (K.both K' E).base) γ

def HasFirstSliceChains (K' : Rounding F.second) (Λ : ℚ≥0) (e : ℕ) (C : ℚ≥0 → ℝ) (a b : ℚ≥0) (W : Finset Point) (T : Finset ℚ≥0) : Prop := ∀ (k : ℕ) ω, k * ω = steep d - (steep d)⁻¹ → ∀ γ > 0,
  ∀ᶠ δ in 𝓝[>] 0, ∀ E₀ : Stage F, IsCone E₀ e C δ → ∀ D : ι → Deg H,
    (∀ n, 0 ≤ (D n).1 ∧ Model.Over.Kills (E₀.M n) (D n) ∧ Transport.Dom (X.self.all.rich H) (F.deg ray n) (D n)) →
    ∀ (𝓢 : Profiles) (Δ : 𝓢.Ψ → Deform F) [∀ ψ E, (Δ ψ).Fits (K.family E)], (∀ ⦃E g I⦄, (K.family E).Def g I → 𝓢.Concave fun ψ => (Δ ψ).φ (K.family E) g I) →
      ∀ q, 𝓢.Slice (1 / 2) q → ∀ β > 0, ∃ S : FirstSliceChain K ν D E₀ W (apex a 1 + b • ray) T k ω γ, (∀ j ≤ k, AreRound K ν D K' Λ W (apex a 1 + b • ray) T (S.Z · j) γ) ∧
        𝓢.Slice β fun ψ => q ψ ∧ S.Stay (Δ ψ)

end FormsAsCovers.Summit.Products.First
