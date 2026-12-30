import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.TorusStatements
import Gln.ZilberPink.MumfordTateComplexity.DescentStatements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame chg)
open CanonicalThetaHeight (CanonicalThetaHeightLE shift val)
open scoped Real
open MumfordTateComplexity (IsNormalThetaFunction Dom Compat CommEnd Cong Quartic Tr Pol RationalEndomorphisms zq)

def jm {g : ℕ} (Ω : Period g) : Mx g ℝ := of fun i j => Ω.symm (Complex.I • Ω (Pi.single j 1)) i

def StandardPeriodDictionary : Prop := ∀ g : ℕ, MumfordTateComplexity.Std (-J (Fin g) ℤ) ∧ ∀ Ω : Period g, SiegelFamily.Std Ω →
  (∀ Y : ℝ, (∀ j, ‖lat Ω (Pi.single j 1)‖ ≤ Y) → ∀ i j, |jm Ω i j| ≤ Y ^ 2) ∧ (∀ f, f ∈ ends Ω ↔ zq f ∈ RationalEndomorphisms (jm Ω)) ∧
  (∀ φ y, un Ω (shift 1 (Ω y) φ) = Tr (-J (Fin g) ℤ) y (un Ω φ)) ∧
  (∀ x y, MumfordTateComplexity.om (-J (Fin g) ℤ) x y = -(inner ℂ (Ω x) (Ω y)).im) ∧
  ∀ χ φ, Even Ω χ φ → IsNormalThetaFunction (-J (Fin g) ℤ) (jm Ω) (un Ω φ)

def GaloisSpanPolynomialGenerators : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ κ : ℕ, ∀ (E : Matrix ι ι ℤ) (j : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) (k : Fld)
  (η X : ℝ) (R : Aut → ℕ → Matrix ι ι ℤ → Prop), FiniteDimensional ℚ k → IsNormalThetaFunction E j θ → Dom k θ η → MumfordTateComplexity.Std E → 0 ≤ X → (∀ a b, |j a b| ≤ X) →
  (∀ σ N, Fix k σ → 0 < N → ∃ u, Compat E θ N σ u ∧ R σ N u) → (∀ N, R 1 N 1) →
  (∀ σ (N : ℕ) u u', 0 < N → R σ N u → Cong N u u' → R σ N u') → (∀ σ N N' u, 0 < N' → N ∣ N' → R σ N' u → R σ N u) →
  (∀ σ τ N u v, R σ N u → R τ N v → R (σ * τ) N (u * v)) → (∀ σ (N : ℕ) u, Fix k σ → 0 < N → R σ N u → CommEnd j N u) →
  ∃ c : ι × ι → Matrix ι ι ℤ, (∀ p a b, (|c p a b| : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ κ) ∧
    Core (fun N => {u | ∃ σ : {σ // Fix k σ}, R σ.1 N u}) c ∧ ∀ f, zq f ∈ RationalEndomorphisms j ↔ ∀ p, Commute (c p) f

def GaloisSpanPeriodTheoremOfGenerators : Prop := SiegelZilberPink.MumfordTateComplexityBound.D2 → MumfordTateComplexity.D0 → MumfordTateComplexity.D3 → TorsionTateModuleGaloisAction → LValues → EndomorphismsOverFourTorsionField → StandardPeriodDictionary → GaloisSpanPolynomialGenerators → GaloisSpanPeriodTheorem

end AbelianMotives.ClassicalResults₂.PeriodTheorem
