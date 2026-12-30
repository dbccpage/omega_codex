import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Defs
import Gln.Reciprocity.FontaineMazur.Registers.Equivariant
import Gln.Reciprocity.FontaineMazur.Marks.FrobeniusLaw

noncomputable section

open Real Filter Set Discrete

namespace FontaineMazurTheory.DeRham.Moving

open Cover Registers

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {E B : Bundle Λ}

structure IsGaloisCurve [Registers G] {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    (V : PlaceDepths P (Primes.ramified F) (Primes.law F)) (Q : Form Gal(F/ℚ)) (γ : ℝ)
    (t : Tensor E G.toBundle B) (S : (Pt Gal(F/ℚ) → ℝ) → E.Sub) : Prop where
  hasCurve : G.HasCurve V.toPlaces Q
  isCurve : IsCurve V.toPlaces Q 4 S
  two_le : 2 ≤ γ
  ramified_le : ∀ p ∈ Primes.ramified F, (p : ℝ) ≤ γ
  discr_le : NumberField.logRootDiscr F ≤ γ
  apart : ∀ p : ℕ, p.Prime → p ∉ Primes.ramified F → IsLoss t S 4 (P p) 0 0
  perm : ∀ g, ∃ T : Embedding B B, (∀ A, T.sub (t.left A) = t.left A) ∧
    ∀ Y, T.sub (t.right Y) = t.right ((G.perm g).sub Y)

variable {K : Type} [Fintype K] [Group K] {bad : Finset ℕ} {law : ℕ → K → ℝ} (V : PlaceDepths P bad law)

def MeanDefectLE (s : Finset ℕ) (δ ε : ℝ) (y y' : ℕ → K → RealFiltration G.Sub) : Prop :=
  ∑ q ∈ s, ∑ g, defect ((δ / q) • V q g) (y q g) (y' q g) ≤ ε * (δ * Traces.weight s)

variable [Registers G] (ρ : K →* LocalPerm) (t : Tensor E G.toBundle B) (S : (Pt K → ℝ) → E.Sub)

def marks (x : RealFiltration G.Sub) (κ : K) : RealFiltration G.Sub :=
  (((ρ κ)⁻¹ • x).truncate 1).translate (-1)

structure HasBoundedSectionHeights (H b : ℝ) (x : RealFiltration G.Sub) : Prop where
  htLE : HtLE (x.truncate 1) (b * H)
  degGE : ∀ u, u + 1 / 2 ≤ log b → (sections t S (Ico u (u + 1 / 2)) (marks ρ x)).DegGE (-(b * H))

structure AreFibres (ε θ H ω b₀ : ℝ) (Φ : ℝ → RealFiltration G.Sub → RealFiltration G.Sub) : Prop where
  isBounded : ∀ {b x}, b₀ ≤ b → HasBoundedSectionHeights ρ t S H b x → (Φ b x).IsBounded 1
  htLE : ∀ {b x}, b₀ ≤ b → HasBoundedSectionHeights ρ t S H b x → HtLE (Φ b x) (b * H / θ)
  agree : ∀ {b x}, b₀ ≤ b → HasBoundedSectionHeights ρ t S H b x → ∃ δ, ∀ᶠ p : ℕ in atTop, p.Prime →
    Agree V ρ p 1 δ ε (Φ b x) (markEta V ρ (x.truncate 1) 1 b (p * (ω / b)))
  congruent : ∀ {b σ : ℝ} {x} {s : Finset ℕ} {x' : ℕ → RealFiltration G.Sub} {τ : ℕ → K → LocalPerm},
    b₀ ≤ b → HasBoundedSectionHeights ρ t S H b x → (∀ q ∈ s, q.Prime ∧ q ∉ bad ∧ b₀ ≤ b / q ∧ HasBoundedSectionHeights ρ t S H (b / q) (x' q)) →
    (∀ q ∈ s, ∀ g κ, Commute (τ q g) (ρ κ)) → 0 < σ → σ ≤ 1 →
    H * (1 + ∑ q ∈ s, (q : ℝ)⁻¹) ≤ θ * σ * Traces.weight s →
    MeanDefectLE V s (σ * b) θ (fun _ g => (ρ g)⁻¹ • x) (fun q g => τ q g • x' q) →
    MeanDefectLE V s (θ * (σ * b)) ε (fun _ _ => Φ b x) fun q g => τ q g • Φ (b / q) (x' q)

end FontaineMazurTheory.DeRham.Moving
