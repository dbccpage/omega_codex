import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.HeightBound.ShortGeneratorStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def EffectiveChainAvoidingPunctures : Prop := ∀ R₀ : ℕ, SiegelEffective.Big R₀ → ∃ C : ℕ, C ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → IsSeparatedBounded P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ thick P ρ → C * Y ^ 2 ≤ k → Steps (IsShortStepOff P) k t 0
def EffectiveShortBound : Prop := ∀ R₀ : ℕ, SiegelEffective.Big R₀ → ∃ C : ℕ, C ≤ SiegelEffective.E 2 R₀ ∧
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)) (b o : d → ℂ) (ρ Y : ℝ), IsCov h S Γ → InSiegelHalfSpace S → (zer h b o).Finite →
  (zer h b o).Nonempty → IsSeparatedBounded (zer h b o) ρ → 1 ≤ Y → ((zer h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  FibreOrbitsLe Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (partOverLine S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : El g) (k : ℕ), a.ok ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | Steps Adj k a (a.map (actV γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', Steps Adj k a a' ∧ a'.β a'.c = actV γ q.1

end SiegelZilberPink.SiegelHeightBound
