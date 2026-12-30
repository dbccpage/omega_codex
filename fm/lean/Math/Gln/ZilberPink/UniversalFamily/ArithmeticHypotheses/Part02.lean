import Gln.ZilberPink.MumfordTateComplexity.DescentStatements
import Gln.ZilberPink.UniversalFamily.Arithmetic.Part02

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1.AR
open Matrix Complex NumberField
open MumfordTateComplexity (ee om nsq zv fr Tr IsNormalThetaFunction Hol Quartic half Through Dual)

section
variable {κ : Type} [Fintype κ]
def PH (v : κ → ℂ) (t : ℝ) : Prop := ∃ (K : Fld) (_ : NumberField K) (x : κ → K) (s : ℂ), s ≠ 0 ∧ x ≠ 0 ∧
  (∀ i, v i = s * x i) ∧ Height.logHeight x = t * Module.finrank ℚ K
def Alg (v : κ → ℂ) : Prop := ∃ t, PH v t
def pht (v : κ → ℂ) : ℝ := sInf {t | PH v t}
end
def H0 : Prop := (∀ (κ : Type) [Fintype κ] (v : κ → ℂ), (∀ t, PH v t → pht v = t ∧ 0 ≤ t) ∧
    (Alg v ↔ v ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (v i / v j)) ∧ (∀ σ : ℂ ≃+* ℂ, pht (fun i => σ (v i)) = pht v) ∧
    ∀ (k : Fld) [NumberField k] (y : κ × κ → k), v ≠ 0 → (∀ i, (y i : ℂ) = rt v i) →
      pht v ≤ ht y ∧ ht y ≤ Fintype.card κ ^ 2 * pht v) ∧
  ∀ (K : Fld) [NumberField K] (ι : Type) [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (x : ∀ i, κ i → K) (a : ι → ℤ)
    (c : ℝ), (∀ i, x i ≠ 0) → (∀ v : AbsoluteValue K ℝ, ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ c) →
    (∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ 0) →
      ∑ i, a i * pht (fun j => (x i j : ℂ)) ≤ c

structure Sl {𝔸 Λ Γ : Type} [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
    (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ) : Prop where
  one : 1 ≤ K ∧ 1 ≤ lam
  even : ∀ a, φ (-a) = φ a
  riem : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m, φ a * φ b * φ c * φ d ≤
    K * (φ (a + y + H • j m) * φ (b + y + H • j m) * φ (c + y + H • j m) * φ (d + y + H • j m))
  le : ∀ a m, φ (a + j m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + j m) = ψ a
  up : ψ 0 ≤ lam
  cls : ∀ m, ∃ m', 1 ≤ lam * φ (j (m + (2 : ℤ) • m'))
def TR : Prop := ∃ e : ℕ, ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), Sl j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def cl (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (P : ι → ℝ) (a : ι → Fin N) : ℂ :=
  Tr E (fr N fun i => ((a i : ℕ) : ℤ)) θ P
def N0 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, IsNormalThetaFunction E J θ → Quartic g E θ →
  (∀ P, ∃ c, Tr E (half c) θ P ≠ 0) ∧ ∀ (M : ℕ) (b : ℝ), 4 ∣ M → 0 < M → 1 ≤ b →
    (∀ a a', cl E θ M 0 a ≠ 0 → ‖cl E θ M 0 a'‖ ≤ b * ‖cl E θ M 0 a‖) →
    ∀ P x, ∃ c, ‖θ x‖ ≤ (2 ^ Fintype.card ι * b) ^ 100 * ‖Tr E (half c) θ P‖
def N1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ (E : Matrix ι ι ℤ) J θ g,
  IsNormalThetaFunction E J θ → Quartic g E θ → g ≤ Fintype.card ι → Alg (cl E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ Alg (cl E θ M P)) ∧ (∀ a, zv a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → Alg (cl E θ N P) ∧
      pht (cl E θ N P) ≤ pht (cl E θ M P) + c * (pht (cl E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |pht (cl E θ M (P + Q)) + pht (cl E θ M (P - Q)) - 2 * pht (cl E θ M P) - 2 * pht (cl E θ M Q)| ≤
        c * (pht (cl E θ M 0) + 1)
def N2 : Prop := ∀ (A : Type) [AddCommGroup A] [Module ℚ A] (h : A → ℝ) (C : ℝ), (∀ x, 0 ≤ h x) →
  (∀ x y, |h (x + y) + h (x - y) - 2 * h x - 2 * h y| ≤ C) → ∃ B : A →ₗ[ℚ] A →ₗ[ℚ] ℝ, (∀ x y, B x y = B y x) ∧
    ∀ x, 0 ≤ B x x ∧ |B x x - h x| ≤ C
def N3 : Prop := ∀ g (A : SiegelZilberPink.Mat g ℤ) (D : ℕ), 0 < D → Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ →
  ∀ τ ∈ SiegelZilberPink.siegel g, ∀ τ' ∈ SiegelZilberPink.siegel g, SiegelZilberPink.toR (SiegelZilberPink.toQ A) * SiegelZilberPink.cx τ = SiegelZilberPink.cx τ' * SiegelZilberPink.toR (SiegelZilberPink.toQ A) →
  ∃ (s : ℂ) (n : (SiegelZilberPink.SymplecticIndex g → Fin (2 * D)) → ℤ) (x : (SiegelZilberPink.SymplecticIndex g → Fin (2 * D)) → SiegelZilberPink.SymplecticIndex g → ℤ), s ≠ 0 ∧ ∀ y,
    s * SiegelZilberPink.MumfordTateComplexityBound.thR τ' ((D : ℝ)⁻¹ • SiegelZilberPink.toR (SiegelZilberPink.toQ A) *ᵥ y) =
      ∑ m, ee (n m / (8 * D ^ 4)) * Tr (-J (Fin g) ℤ) (fr (2 * D ^ 2) (x m)) (SiegelZilberPink.MumfordTateComplexityBound.thR τ) y
def N4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒜 : Submodule ℚ (ι → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ)
  (f f' : 𝒜 →ₗ[ℚ] 𝒜) (φ φ' : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ), (∀ x y, B x y = B y x) → (∀ x, 0 ≤ B x x) →
  (∀ x, (f x : ι → ℝ) = MumfordTateComplexity.qr φ *ᵥ x ∧ (f' x : ι → ℝ) = MumfordTateComplexity.qr φ' *ᵥ x) → (∀ x y, B x (f y) = B (f' x) y) →
  Q.PosDef → (MumfordTateComplexity.qr φ)ᵀ * Q = Q * MumfordTateComplexity.qr φ' → ∀ x, B (f x) (f x) ≤ ((φ' * φ).trace : ℚ) * B x x
def NH : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ τ ∈ SiegelZilberPink.siegel g, Alg (SiegelZilberPink.thetaNull₂ M τ) →
  ∃ (𝒜 : Submodule ℚ (SiegelZilberPink.SymplecticIndex g → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ), (∀ P, P ∈ 𝒜 ↔ Alg (xc M τ P)) ∧ (∀ x y, B x y = B y x) ∧
    (∀ a, ∃ h : zv a ∈ 𝒜, B ⟨_, h⟩ ⟨_, h⟩ = 0) ∧ ∀ x : 𝒜, 0 ≤ B x x ∧ B x x ≤ pht (xc M τ x) + c * (pht (SiegelZilberPink.thetaNull₂ M τ) + 1) ∧
      (∀ N, 0 < N → M ∣ N → Alg (xc N τ x) ∧ pht (xc N τ x) ≤ B x x + c * (pht (SiegelZilberPink.thetaNull₂ M τ) + 1)) ∧
      ∀ φ : SiegelZilberPink.Mat g ℤ, SiegelZilberPink.cx τ * SiegelZilberPink.toR (SiegelZilberPink.toQ φ) = SiegelZilberPink.toR (SiegelZilberPink.toQ φ) * SiegelZilberPink.cx τ → ∃ y : 𝒜,
        (y : SiegelZilberPink.SymplecticIndex g → ℝ) = SiegelZilberPink.toR (SiegelZilberPink.toQ φ) *ᵥ x ∧ B y y ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * B x x

def P1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (f : (ι → ℝ) → ℂ) (β a : ℝ) (q w : ι → ℝ) (R : ℕ),
  Hol E J f → (∀ x, ‖f x‖ ≤ β) → 0 ≤ nsq E J w → 60 * R * nsq E J w ≤ 1 →
  (∀ j : ℤ, |a + j| ≤ R → f (q + (a + j) • w) = 0) → ∀ t : ℝ, |t| ≤ R → ‖f (q + t • w)‖ ≤ β * Real.exp (-(R / 2))
def P2 : Prop := ∀ (K : Fld) [NumberField K] [IsGalois ℚ K] (G R : Type) [Group G] [Fintype G] [Fintype R]
  (s : G →* (K ≃ₐ[ℚ] K)) (d r : ℕ) (x : Fin r → R → K) (A : Matrix (Fin r) (Fin r) K) (η : ℝ) (γ : G → ℝ),
  Module.finrank ℚ K ≤ d * Nat.card s.range → A.det ≠ 0 → 0 ≤ η →
  (∀ i j (v : AbsoluteValue K ℝ), v (A i j) ≤ ⨆ a, v (x j a)) → (∀ j, pht (fun a => (x j a : ℂ)) ≤ η) →
  (∀ σ, ‖(s σ A.det : ℂ)‖ ≤ r ^ r * Real.exp (-γ σ) * ∏ j, ⨆ a, ‖(s σ (x j a) : ℂ)‖) →
    ∑ σ, γ σ ≤ d * Nat.card G * (r * (η + Real.log r))
def CompP (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) (w : ι → ℝ) (c : ι → ℤ) : Prop :=
  (∀ j : ℤ, ∃ s : ℂ, ∀ a, σ (Tr E (fr N a) θ (((j : ℝ) / N) • w)) =
    s * Tr E (fr N (u *ᵥ a)) θ (((j : ℝ) / N) • (w + zv c))) ∧
  ∀ a b, σ (ee (om E (fr N a) (fr N b) / 2)) = ee (om E (fr N (u *ᵥ a)) (fr N (u *ᵥ b)) / 2)
def P3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : Fld) [NumberField k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℝ), IsNormalThetaFunction E J θ → 0 < N' → 1 ≤ η →
  (∀ a : ι → ℤ, N' • a ∈ L) → (∀ i, Dual E L (y i)) → 60 * R * nsq E J w ≤ 1 →
  (∀ σ : ℂ ≃+* ℂ, (∀ x ∈ k, σ x = x) → ∀ N, 0 < N → ∃ u, ∃ b ∈ L, CompP E θ N σ u w b ∧ ∀ a ∈ L, u *ᵥ a ∈ L) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → Alg (cl E θ N ((t : ℝ) • w)) ∧ pht (cl E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ h, ‖θ x‖ ≤ Real.exp η * ‖Tr E (half h) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a ∈ L, ∑ i, ξ i * Tr E (y i) θ (((j : ℝ) / 2 ^ n) • w + zv a) = 0
def P4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
  (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) W, 0 < N → (∀ a : ι → ℤ, N • a ∈ L) → (∀ i, Hol E J (f i)) →
  IsLeast (Through J w) W → (∀ n : ℕ, ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L,
    ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + zv a) = 0) → ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ x ∈ W, ∑ i, ξ i * f i x = 0
def REL : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def DOB : Prop := ∃ c : ℕ, ∀ (k : Fld) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
def ArithmeticHypothesesDef4 : Prop := SiegelZilberPink.ThetaBaseExists → SiegelZilberPink.SiegelReductionExists → SiegelZilberPink.MumfordTateComplexityBound.G1 → SiegelZilberPink.MumfordTateComplexityBound.G3 → SiegelZilberPink.MumfordTateComplexityBound.G5 → MumfordTateComplexity.E1 → MumfordTateComplexity.C5 → ArithmeticDef4 → H0 → N0 → NH → P3 → P4 → NT

end HypothesesPart1.AR
