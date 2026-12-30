import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Defs

namespace FormsAsCovers.Blur.Diagonal.Square
open Grand GaussianFoundations GaussianFoundations.Laurent Filter

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n)

def IsSlight (A : Set (Label n)) (δ ε : ℝ) (B : Set S.R) : Prop := ∃ b ∈ S.poly, S.Nearly A δ ε b ∧ ∀ x ∈ B, ∃ p ∈ S.poly, S.Nearly A δ 0 (x - b * p)

def LayersAt (β : Set (Label n)) (t₁ : ℝ) : Prop := ∀ ε > (0 : ℝ), ∃ ε' > 0, ∀ᶠ T : ℝ in atTop, ∀ δ > (0 : ℝ), ∀ θ ≥ (0 : ℝ), θ + δ ≤ 1 →
  ∀ (D : ℝ × ℝ) (B F : Finset S.R), ↑B ⊆ (S.sec D : Set S.R) → S.IsSlight β δ ε' B → ↑F ⊆ S.eqns β θ (θ • (t₁, T)) → (∀ f ∈ F, ∀ x ∈ B, f ⫫ x) →
    ∀ t ≥ 2 * t₁, ∃ (F' : Finset S.R) (E : Finset ((ℝ × ℝ) × S.R)), ↑F' ⊆ S.eqns β (θ + δ) ((θ + δ) • (t₁, T)) ∧ (∀ e ∈ E, e.2 ∈ S.eqns β 1 e.1) ∧
      ∀ᶠ t' : ℝ in atTop, S.G (⨆ f ∈ F, ⨆ x ∈ B, S.im (f * x) ((t, t') - (θ • (t₁, T) + D)))
        ((⨆ f ∈ F', S.im f ((t, t') - (θ + δ) • (t₁, T))) ⊔ ⨆ e ∈ E, S.im e.2 ((t, t') - e.1)) ≤ .ofReal (ε * δ * t' ^ S.d)

def HasLayers (β : Set (Label n)) : Prop := ∃ t₁ > (0 : ℝ), S.LayersAt β t₁

def steps (β : Set (Label n)) (θ δ : ℝ) (D E : ℝ × ℝ) : Set S.R :=
  S.eqns β 1 E ∪ {z | ∃ f ∈ S.eqns β θ (θ • D), ∃ g ∈ S.eqns β δ (E - θ • D), f * g = z}

def IsReduced (β : Set (Label n)) (t₁ : ℝ) : Prop := ∀ᶠ T : ℝ in atTop, ∀ ε > (0 : ℝ), ∃ ε' > 0, ∀ δ > (0 : ℝ), ∀ θ ≥ (0 : ℝ), θ + δ ≤ 1 →
  ∀ (D : ℝ × ℝ) (B F : Finset S.R), ↑B ⊆ (S.sec D : Set S.R) → S.IsSlight β δ ε' B → ↑F ⊆ S.eqns β θ (θ • (t₁, T)) → (∀ f ∈ F, ∀ x ∈ B, f ⫫ x) →
    ∀ t ≥ 2 * t₁, ∃ E : Finset ((ℝ × ℝ) × S.R), (∀ e ∈ E, e.2 ∈ S.steps β θ δ (t₁, T) e.1) ∧
      ∀ᶠ t' : ℝ in atTop, S.G (⨆ f ∈ F, ⨆ x ∈ B, S.im (f * x) ((t, t') - (θ • (t₁, T) + D))) (⨆ e ∈ E, S.im e.2 ((t, t') - e.1)) ≤ .ofReal (ε * δ * t' ^ S.d)

end FormsAsCovers.Blur.Diagonal.Square
