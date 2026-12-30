import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Statement

noncomputable section

namespace DeRhamLocal

open WittVector Finset

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
abbrev BdR : Type := FractionRing (DeRhamPeriodRingPlus p)

def IsAdmissible {d : Type} [Fintype d] [DecidableEq d] (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) : Prop :=
  ∃ M N : Matrix d d (BdR p), M * N = 1 ∧ ∀ (g : PadicAbsoluteGaloisGroup₃ p) (φ : BdR p →+* BdR p),
    (∀ a, φ (algebraMap _ _ (iota p a)) = algebraMap _ _ (iota p (galoisAinf g a))) →
    (∀ x ∈ filOne p, ∃ y ∈ filOne p, φ (algebraMap _ _ x) = algebraMap _ _ y) →
    (ρ g).map (fun c => algebraMap (DeRhamPeriodRingPlus p) (BdR p) (iota p (zW p c))) * M.map φ = M

def IsThin (K j : ℕ) (u : Ainf p) : Prop :=
  IsSmall u ∧ ∃ z, IsSmall z ∧ teichmuller p (rt j (pF p)) - u * z ∈ modulus p K

variable (p) in
def Loc : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]), Continuous ρ → ¬ IsAdmissible ρ →
  ∀ C m₀ : ℕ, ∃ (P Q : ℕ) (ε₀ : ℝ) (K₀ : ℕ), C < Q ∧ 0 < ε₀ ∧ ε₀ < 1 / Q ∧
  ∀ K i κ : ℕ, K₀ ≤ K → i = ⌊ε₀ * K⌋₊ → κ = ⌈(K : ℝ) ^ (1 / 3 : ℝ)⌉₊ →
  ∃ (n : ℕ) (Ψ : ℕ → Matrix d d (Ainf p)) (s : ℕ → Ainf p) (h R : ℕ → Matrix (Option d) d (Ainf p)),
    1 ≤ n ∧ n + i ≤ K ∧
    (∀ a, (∀ e e', IsSmall (Ψ a e e')) ∧ IsSmall (s a) ∧ ∀ e e', IsSmall (h a e e') ∧ IsSmall (R a e e')) ∧
    (∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (3 * K) → ∀ a,
      (∀ e e', (twistedActionAinf ρ g (Ψ a) - Ψ a) e e' ∈ modulus p K) ∧ galoisAinf g (s a) - s a ∈ modulus p K) ∧
    ∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ n → ∀ A A' : Matrix (Option d) d (Ainf p),
      A = ∑ a ∈ range (P + 1), h a * twistedActionAinf ρ g (Ψ a) → A' = ∑ a ∈ range (P + 1), galoisAinf g (s a) • R a →
      (∃ u, IsThin K (i + κ) u ∧ ∀ e e',
        A (some e) e' - (p : Ainf p) ^ (K - Q * i) * u * (1 : Matrix d d (Ainf p)) e e' ∈ modulus p K ∧
        A' (some e) e' - (p : Ainf p) ^ (K - Q * i) * u * (1 : Matrix d d (Ainf p)) e e' ∈ modulus p K) ∧
      (‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (n + i) → ∀ e, A none e - A' none e ∈ modulus p K) ∧
      (∀ e, (p : Ainf p) ^ (Q * i) * (A none e - A' none e) ∈ modulus p K) ∧
      (¬ ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (n + m₀) → ∃ (ω : d → ℤ) (u f : Ainf p) (j : ℕ), IsThin K (i + κ) u ∧
        IsSmall (f - (p : Ainf p) ^ j) ∧ j + (C + 1) * i ≤ K ∧
        ∑ e, (A none e - A' none e) * (ω e : Ainf p) - u * f ∈ modulus p K)

end DeRhamLocal
