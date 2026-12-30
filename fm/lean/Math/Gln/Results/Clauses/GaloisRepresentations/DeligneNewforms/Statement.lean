import Gln.Results.Clauses.AutomorphicForms.Newforms.Statement
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.Statement

set_option autoImplicit false

open NumberField Filter Complex Polynomial

noncomputable section
namespace MainClauses.ArithmeticGeometry.Deligne
open GeneralLinearForms.MainStatements₂.Classical2 ReciprocityAllWeights.GaloisAwayFromEll ReciprocityAllWeights.LocalGlobalCompatibility
open CharactersWithLocalConditions (Fld Qb)

variable {k : Fld} [NumberField k] (κ : Kind) (w : ℕ) {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (e : ℕ) (η : ℂ) (D : LocalFactors k)
  {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure k/k) →* GL (Fin 2) (PadicAlgCl ℓ)) (R : Gal(Qb/k) →* GL (Fin 2) (PadicAlgCl ℓ))

def IsAlgebraic : Prop := κ = .hol w ∨ κ = .maass 0 ∧ w = 0
def coefficient (n : ℕ) : ℂ := b n * rt n ^ w
def heckePolynomial (p : ℕ) : ℂ[X] := X ^ 2 - C (coefficient w b p) * X + C (χ p * p ^ w)
def HasEigenvalues : Prop := ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure k)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
  ∀ g : Gal(AlgebraicClosure k/k), (∀ x : 𝓞 (AlgebraicClosure k), g • x - x ^ nm v ∈ 𝔓) → (ρ g⁻¹).val.charpoly.map σ.toRingHom = heckePolynomial w χ b (nm v)
def IsOdd : Prop := ∀ (ι : Qb →+* ℂ) (c : Gal(Qb/k)), ComplexEmbedding.IsConj ι c → (R c).val.det = -1

structure IsHeckeFactors : Prop where
  euler : ∀ v s, D.linv v s = 1 - coefficient w b (nm v) * (nm v : ℂ) ^ (-s) + χ (nm v) * nm v ^ w * ((nm v : ℂ) ^ (-s)) ^ 2
  gamma : (κ = .hol w → D.gamma w = Gammaℂ) ∧ (κ = .maass 0 → ∀ s, D.gamma w s = Gammaℝ (s + e) ^ 2)
  completed : ∃ Λ, IsCompleted D w 0 N (sign κ e η) Λ

structure IsAttached : Prop where
  weights : ∀ ι h, HasWeights R ι h ↔ h = {0, (w : ℤ)}
  odd : IsOdd R ↔ κ = .hol w
  even : κ = .maass 0 → ∀ (ι : Qb →+* ℂ) (c : Gal(Qb/k)), ComplexEmbedding.IsConj ι c → (R c).val = (-1) ^ e
  unramified : ∀ v : AutomorphicTensorProduct.Pl k, nm v ≠ ℓ → ∀ 𝔓 : Ideal (𝓞 Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    (¬nm v ∣ N ↔ ∀ g ∈ 𝔓.inertia Gal(Qb/k), R g = 1) ∧ (¬nm v ∣ N → ∀ g : Gal(Qb/k), (∀ x : 𝓞 Qb, g • x - x ^ nm v ∈ 𝔓) →
      (R g⁻¹).val.charpoly.map σ.toRingHom = heckePolynomial w χ b (nm v))
  crystalline : ∀ ι, IsCrystalline R ι ↔ ¬ℓ ∣ N
  factors : IsSerreFactors σ R D w
  conductor : HasArtinConductor σ R N
  artin : w = 0 → (Set.range R).Finite

structure IsSystem (𝒮 : CompatibleSystem k 2) : Prop where
  ramified : ∀ v, v ∈ 𝒮.S ↔ nm v ∣ N
  polynomial : ∀ v ∉ 𝒮.S, 𝒮.P v = heckePolynomial w χ b (nm v)
  field : ∀ p : ℕ, p.Prime → coefficient w b p ∈ 𝒮.E ∧ χ p ∈ 𝒮.E
  integral : ∀ p : ℕ, p.Prime → IsIntegral ℤ (coefficient w b p)

variable (i : Qb ≃ₐ[k] AlgebraicClosure k) in
structure Over : Prop where
  galois (κ : Kind) (w N : ℕ) (χ : DirichletCharacter ℂ N) (f b e η : _) : IsAlgebraic κ w → Normal κ χ f b e η →
    ∃ (D : LocalFactors k) (𝒮 : CompatibleSystem k 2), IsHeckeFactors κ w χ b e η D ∧ IsSystem w χ b 𝒮 ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ),
        (∃ ρ, IsIrreducibleGeometric ρ ∧ 𝒮.IsMember i σ ρ ∧
          ∀ ρ₁ : Gal(AlgebraicClosure k/k) →* GL (Fin 2) (PadicAlgCl ℓ), Continuous ρ₁ → (HasEigenvalues w χ b σ ρ₁ ↔ Isomorphic ρ ρ₁)) ∧
        ∀ ρ, IsIrreducibleGeometric ρ → HasEigenvalues w χ b σ ρ → IsAttached κ w χ b e D σ (ρ.comp i.autCongr.toMonoidHom) ∧
          ∃ P : AutomorphicRepresentationsGL.Cusp k (Fin 2), ReciprocityAllWeights.GaloisAwayFromEll.Matches σ ρ P ∧ ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ (ρ.comp i.autCongr.toMonoidHom) P w
  unique (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure k/k) →* GL (Fin 2) (PadicAlgCl ℓ)) (κ κ' : Kind) (w w' N N' : ℕ)
    (χ : DirichletCharacter ℂ N) (χ' : DirichletCharacter ℂ N') (f b e η f' b' e' η' : _) : IsIrreducibleGeometric ρ → IsAlgebraic κ w → Normal κ χ f b e η → HasEigenvalues w χ b σ ρ →
      IsAlgebraic κ' w' → Normal κ' χ' f' b' e' η' → HasEigenvalues w' χ' b' σ ρ → κ = κ' ∧ N = N' ∧ f = f'
  modular (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure k/k) →* GL (Fin 2) (PadicAlgCl ℓ)) : IsIrreducibleGeometric ρ →
    ∃ (m : ℤ), ∃ ρ₀ κ w N, ∃ χ : DirichletCharacter ℂ N, ∃ f b e η, IsAlgebraic κ w ∧ Normal κ χ f b e η ∧ IsIrreducibleGeometric ρ₀ ∧ HasEigenvalues w χ b σ ρ₀ ∧
      IsTwist m (ρ₀.comp i.autCongr.toMonoidHom) (ρ.comp i.autCongr.toMonoidHom) ∧
      (∀ ι h, HasWeights (ρ.comp i.autCongr.toMonoidHom) ι h ↔ h = {m, m + w}) ∧
      (IsOdd (ρ.comp i.autCongr.toMonoidHom) ↔ κ = .hol w) ∧ (w ≠ 0 → IsOdd (ρ.comp i.autCongr.toMonoidHom))

def Newforms : Prop := (∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* ℚ)) ∧ (∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ)) ∧
  (∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b η, Normal (.hol 11) χ f b 0 η) ∧
  ∀ (k : Fld) [NumberField k], Nonempty (k ≃+* ℚ) → Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧
    (∃ (ι : Qb →+* ℂ) (c : Gal(Qb/k)), ComplexEmbedding.IsConj ι c) ∧ ∀ i : Qb ≃ₐ[k] AlgebraicClosure k, Over i

end MainClauses.ArithmeticGeometry.Deligne
