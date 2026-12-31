import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ColumnModules

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms
open Grand.Variety (ev od)
open scoped ENNReal

variable {R R₂ Ω : Type} [Sections R] [OpField R₂]

structure Space₂ (𝒮 : ℝ × ℝ → AddSubgroup R₂) where
  Λ : Type
  [ring : Ring Λ]
  G : Gauge Λ
  Amb : Type
  [group : AddCommGroup Amb]
  [left : Module R₂ Amb]
  [right : Module Λ Amb]
  [comm : SMulCommClass R₂ Λ Amb]
  Γ : ℝ × ℝ → Submodule Λ Amb
  smul_mem {D D' : ℝ × ℝ} {s : R₂} {ξ : Amb} : s ∈ 𝒮 D → ξ ∈ Γ D' → s • ξ ∈ Γ (D + D')
  finite (D : ℝ × ℝ) : G (Γ D) ⊥ ≠ ∞

attribute [instance] Space₂.ring Space₂.group Space₂.left Space₂.right Space₂.comm

variable {𝒮 : ℝ × ℝ → AddSubgroup R₂} (B : Space₂ 𝒮) (Y : Space R) (x : R →ₒ R₂)

structure IsImage (t c : ℝ) (𝓓 : Set ℝ) (𝓢 : Set ((ℝ × ℝ) × R₂)) (Φ : ℝ × ℝ → R₂ → R) : Prop where
  const : Φ 0 1 ∈ consts R
  idem : Φ 0 1 * Φ 0 1 = Φ 0 1
  one_mul (D : ℝ × ℝ) (f : R₂) : Φ 0 1 * Φ D f = Φ D f
  zero (D : ℝ × ℝ) : Φ D 0 = 0
  mem {D : ℝ × ℝ} {f : R₂} : (D, f) ∈ 𝓢 → Φ D f ∈ sec R D.2
  len {κ Ω : Type} [Finite κ] [Finite Ω] {D : κ → ℝ × ℝ} {f : κ → Ω → R₂} {b : κ → ℝ} {s : κ → R} {T : ℝ} : T ∈ 𝓓 → (∀ k, b k ∈ 𝓓) →
    (∀ k ω, (D k, f k ω) ∈ 𝓢) → (∀ k, s k ∈ sec R (b k)) →
    B.G (⨆ k, (B.Γ (t - (D k).1, T - (D k).2 - b k)).map (column B.Λ B.Amb fun ω => ev (f k ω) * od (x (s k)))) ⊥ =
      .ofReal c * Y.G (⨆ k, (Y.Γ (T - (D k).2 - b k)).map (column Y.Λ Y.Amb fun ω => ev (Φ (D k) (f k ω)) * od (s k))) ⊥

structure HasImage : Prop where
  mul_mem {D D' : ℝ × ℝ} {f f' : R₂} : f ∈ 𝒮 D → f' ∈ 𝒮 D' → f * f' ∈ 𝒮 (D + D')
  copy_mem (g : 𝔖) {D : ℝ × ℝ} {f : R₂} : f ∈ 𝒮 D → g • f ∈ 𝒮 D
  nonneg {D : ℝ × ℝ} {f : R₂} : f ∈ 𝒮 D → f ≠ 0 → 0 ≤ D.1
  generate {a T : ℝ} : 0 ≤ a → 0 < T → Y.G (Y.Γ (a + T)) (⨆ s : sec R a, Y.im s T) = 0
  empty {t : ℝ} (T : ℝ) : t ≤ 0 → B.Γ (t, T) = ⊥
  snd_mem {b : ℝ} {s : R} : s ∈ sec R b → x s ∈ 𝒮 (0, b)
  swaps (g : 𝔖) (f : ℕ → R₂) : ∃ θ : (consts R)ˣ, ∀ n, x θ.1 * f n = g • f n * x θ.1
  image {t : ℝ} : 0 < t → ∃ c > 0, ∀ (𝓓 : Set ℝ) (𝓢 : Set ((ℝ × ℝ) × R₂)), 𝓓.Countable → 𝓢.Countable → (∀ p ∈ 𝓢, 0 ≤ p.1.1 ∧ p.2 ∈ 𝒮 p.1) →
    ∃ Φ, IsImage B Y x t c 𝓓 𝓢 Φ

structure Space₂.Keeps (γ : R₂ →+* R₂) : Prop where
  mem {D : ℝ × ℝ} {f : R₂} : f ∈ 𝒮 D → γ f ∈ 𝒮 D
  len {κ : Type} [Fintype κ] {f : κ → R₂} {D : κ → ℝ × ℝ} (T : ℝ × ℝ) : (∀ k, f k ∈ 𝒮 (D k)) →
    B.G (⨆ k, (B.Γ (T - D k)).map (DistribSMul.toLinearMap B.Λ B.Amb (γ (f k)))) ⊥ = B.G (⨆ k, (B.Γ (T - D k)).map (DistribSMul.toLinearMap B.Λ B.Amb (f k))) ⊥

abbrev Space₂.swap : Space₂ fun D => 𝒮 D.swap := { B with Γ := fun D => B.Γ D.swap, smul_mem := B.smul_mem, finite := fun _ => B.finite _ }

end FormsAsCovers.Blur.Image
