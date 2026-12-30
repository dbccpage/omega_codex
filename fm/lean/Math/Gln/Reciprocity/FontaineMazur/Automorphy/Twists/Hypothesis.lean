import Gln.Reciprocity.FontaineMazur.Automorphy.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements

noncomputable section

open NumberField

namespace FontaineMazurTheory.Automorphy

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n r : ℕ}

def ConductorLE {w : Place E} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)) (c : ℕ) : Prop :=
  ∀ (χ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 1) w)) P Pd ε, χ.Good → (∀ g y, χ.π g y = y) →
    AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ χ (WeilDeligneTheory.psi (WeilDeligneTheory.ptV E w)) P Pd ε → ∃ C : ℂ, ∃ k ≤ (c : ℤ), ε = fun s : ℂ => C * (SymplecticTransfer.qv w : ℂ) ^ (-(k * s))

variable [IsCMField E]

variable (E) in
structure AreBadPrimes (M p : ℕ) : Prop where
  unramified : UnitaryLift.Unr E
  pos : 0 < M
  two_dvd : 2 ∣ M
  discr_dvd : (discr E).natAbs ∣ M
  prime : p.Prime
  not_dvd : ¬p ∣ M
  split : ∀ w : Place E, Divides w (M * p) → UnitaryLift.cP w ≠ w

structure IsTwist (M p c : ℕ) (τ₀ τ : AutomorphicRepresentationsGL.Cusp E (Fin (2 * r + 1))) (t : Place E → Fin (2 * r + 1) → ℂ) : Prop where
  unitary : τ.Unitary
  selfDual : τ.cj (IsCMField.complexConj E).toRingEquiv = τ.dual
  regular : ∀ w : AutomorphicRepresentationsGL.CP E, ∃ a, ∃ k ≥ 2, τ.inf w.1.embedding = AutomorphicRepresentationsGL.ms (UnitaryLift.apL r a k) ∧
    τ.inf (ComplexEmbedding.conjugate w.1.embedding) = AutomorphicRepresentationsGL.ms (-UnitaryLift.apL r a k)
  inf_eq : ∀ φ, τ.inf φ = τ₀.inf φ
  supercuspidal : ∃ w : Place E, Divides w M ∧ AutomorphicRepresentationsGL.SC (τ.loc w)
  iso : ∀ w : Place E, Divides w M → AutomorphicRepresentationsGL.IsIsomorphicRep (τ.loc w) (τ₀.loc w)
  satake : ∀ w : Place E, ¬Divides w (M * p) → AutomorphicRepresentationsGL.HeckeM (τ.loc w) (t w)
  conductor : ∀ w : Place E, Divides w p → ConductorLE (τ.loc w) c

def TwistBound (a : Place E → Fin n → ℂ) (M p r ν : ℕ) : Prop :=
  ∀ (τ₀ : AutomorphicRepresentationsGL.Cusp E (Fin (2 * r + 1))) c₀ t₀, IsTwist M p c₀ τ₀ τ₀ t₀ →
    ∃ Γ : ℂ → ℂ, DifferentiableOn ℂ Γ {s | 1 < s.re} ∧ Γ 2 ≠ 0 ∧ ∀ A : ℕ, 2 ≤ A → ∃ C : ℝ,
      (∀ s : ℂ, 2 ≤ s.re → s.re ≤ A → ‖Γ s‖ ≤ C * Real.exp (s.im ^ 2 / 2)) ∧
      ∀ c τ t, IsTwist M p c τ₀ τ t → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, 2 ≤ s.re → F s = Γ s * ∏' w, (∏ i, (1 - tensor (off (M * p) a) t w i * (RamanujanSelberg.q w : ℂ) ^ (-s)))⁻¹) ∧
        ∀ s : ℂ, |s.re| ≤ A → ‖F s‖ ≤ C * p ^ (ν * c * A) * Real.exp (s.im ^ 2 / 2)

end FontaineMazurTheory.Automorphy
