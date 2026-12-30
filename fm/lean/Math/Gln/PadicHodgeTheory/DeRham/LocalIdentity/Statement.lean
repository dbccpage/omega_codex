import Gln.PadicHodgeTheory.DeRham.Tilt.Theta

noncomputable section

namespace DeRhamLocal

open WittVector Finset

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {d : Type} [Fintype d] [DecidableEq d]

def twist (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) (a : ℕ) : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p] where
  toFun g := ((chi p g)⁻¹ ^ a : ℤ_[p]ˣ) • ρ g
  map_one' := by simp
  map_mul' g h := by simp [mul_pow, smul_smul, mul_comm]

def IsDeRhamRepresentation (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) : Prop := ∃ a w, HasWeightsIn (twist ρ a) w

variable (p) in
def xi (j : ℕ) : Ainf p := p - teichmuller p (rt j (pF p))

variable (p) in
def XiProduct (P Δ i : ℕ) : Ainf p := (∏ j ∈ Icc 1 i, xi p j ^ (P - Δ)) * ∏ j ∈ Icc (i + 1) (2 * i), xi p j ^ P

variable (p) in
def modulus (K : ℕ) : Ideal (Ainf p) := Ideal.span {(p : Ainf p) ^ K, teichmuller p (pF p)}

def IsSmall (a : Ainf p) : Prop := ∀ n, ¬ IsUnit (a.coeff n)

def galoisAinf (g : PadicAbsoluteGaloisGroup₃ p) : Ainf p →+* Ainf p := WittVector.map (flatMap g)

def twistedActionAinf (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) (g : PadicAbsoluteGaloisGroup₃ p) (Ψ : Matrix d d (Ainf p)) : Matrix d d (Ainf p) :=
  Ψ.map (galoisAinf g) * (ρ g⁻¹).map (zW p)

variable (p) in
def LocalIdentity : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]), Continuous ρ → ¬ IsDeRhamRepresentation ρ → ∀ C₀ : ℕ,
  ∃ (P Δ : ℕ) (ε₁ : ℝ), Δ ≤ P ∧ Fintype.card d * C₀ < Δ ∧ 0 < ε₁ ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε₁ →
  ∃ K₀ : ℕ, ∀ K i : ℕ, K₀ ≤ K → i = ⌊ε₀ * K⌋₊ → ∀ σ : Ainf p, σ = teichmuller p (rt (3 * i / 2) (epsF p) - 1) →
  ∃ (n v : ℕ) (k : d) (R : d → Ainf p) (Ψ : ℕ → Matrix d d (Ainf p)) (s : ℕ → Ainf p)
    (h R' : ℕ → Matrix (Option d) d (Ainf p)),
    1 ≤ n ∧ P * (n + i) ≤ K ∧ (P + C₀) * i ≤ K ∧ IsSmall (R k - (p : Ainf p) ^ v) ∧
    Fintype.card d * v + Δ * i ≤ Fintype.card d * (Δ * i) ∧
    (∀ a, (∀ e e', IsSmall (Ψ a e e')) ∧ IsSmall (s a) ∧ ∀ e e', IsSmall (h a e e') ∧ IsSmall (R' a e e')) ∧
    (∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (3 * K) → ∀ a,
      (∀ e e', (twistedActionAinf ρ g (Ψ a) - Ψ a) e e' ∈ modulus p K) ∧ galoisAinf g (s a) - s a ∈ modulus p K) ∧
    ∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ n → ∀ A A' : Matrix (Option d) d (Ainf p),
      A = ∑ a ∈ range (P + 1), h a * twistedActionAinf ρ g (Ψ a) → A' = ∑ a ∈ range (P + 1), galoisAinf g (s a) • R' a →
      (∀ e e', A (some e) e' - (p : Ainf p) ^ (K - (P + C₀) * i) * σ * galoisAinf g σ * (1 : Matrix d d (Ainf p)) e e' ∈ modulus p K ∧
        A' (some e) e' - (p : Ainf p) ^ (K - (P + C₀) * i) * σ * galoisAinf g σ * (1 : Matrix d d (Ainf p)) e e' ∈ modulus p K) ∧
      ∀ e, A none e - A' none e -
        (p : Ainf p) ^ (K - P * (n + i)) * zW p ((chi p g : ℤ_[p]) - 1) ^ P * σ * galoisAinf g σ * XiProduct p P Δ i * R e ∈ modulus p K

end DeRhamLocal
