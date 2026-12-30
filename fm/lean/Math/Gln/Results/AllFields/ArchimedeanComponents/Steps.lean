import Gln.Results.AllFields.ArchimedeanComponents.Statement
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.CyclicSubspaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Steps

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
open SymplecticTransfer (URep)
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open LocalHarmonicAnalysis.NumberFieldFlath (KFiniteVectorSpace DL cf)
open LocalHarmonicAnalysis.Lr (MatrixCoefficientModule Adm)
open AutomorphicRepresentation (Rep UnitaryMatrices rt HasExponentRealPart)
open RamanujanSelberg (lie RationalTimesCentre)
open MainClauses.ArithmeticGeometry.Eigen (IsAlmostSquareIntegrable IsAlmostSquareIntegrableOnSL)

def ForAllArchimedeanGroups (P : ∀ (𝕜 : Type) [RCLike 𝕜] (_ : ℕ), Prop) : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), 0 < n → P 𝕜 n

def St_bridge : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => ∀ σ : URep (GL (Fin n) 𝕜), finite σ = (KFiniteVectorSpace σ : Set σ.E) ∧ (∀ X (u : KFiniteVectorSpace σ) u', Acts σ X u.1 u' ↔ u' = (DL σ X u).1) ∧
  ∀ a : σ.E, a ≠ 0 → ∀ P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ),
    (∀ T, MapFrom σ P T → ∃ T', AutomorphicRepresentationsGL.IsGKModuleMap (.id _) P (MatrixCoefficientModule σ a) T' ∧ ∀ f ∈ P, ∃ u : KFiniteVectorSpace σ, T f = u.1 ∧ T' f = cf σ 1 a u) ∧
    (∀ T', AutomorphicRepresentationsGL.IsGKModuleMap (.id _) P (MatrixCoefficientModule σ a) T' → ∃ T, MapFrom σ P T ∧ ∀ f ∈ P, ∃ u : KFiniteVectorSpace σ, T f = u.1 ∧ T' f = cf σ 1 a u) ∧
    (Receives σ P ↔ AutomorphicRepresentationsGL.Maps (.id _) P (MatrixCoefficientModule σ a))
def St_module : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => ∀ σ : URep (GL (Fin n) 𝕜), HarishChandra σ ∧ CyclicBaseChange.V.AdR (LocalHarmonicAnalysis.ur σ)
def St_xi : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => HarishChandraFunction 𝕜 n
def St_trivial : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => 2 ≤ n → ∃ σ : URep (GL (Fin n) 𝕜), ¬ ∃ u, u ≠ 0 ∧ IsAlmostSquareIntegrableOnSL (σ.co u u)
def St_all : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => ∀ σ : URep (GL (Fin n) 𝕜), ((∀ u v, IsAlmostSquareIntegrableOnSL (σ.co u v)) ↔ ∀ u v, IsAlmostSquareIntegrable (σ.co u v)) ∧ (BoundedByXi σ → ∀ u v, IsAlmostSquareIntegrableOnSL (σ.co u v))
def St_one : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => ∀ (σ : URep (GL (Fin n) 𝕜)) u v, σ.co u v ≠ 0 → IsAlmostSquareIntegrable (σ.co u v) → ∃ w, w ≠ 0 ∧ IsAlmostSquareIntegrableOnSL (σ.co w w)
def St_decay : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => ∀ (σ : URep (GL (Fin n) 𝕜)) χ ν (P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) S, Adm χ ν P S → Receives σ P →
  ((∃ u, u ≠ 0 ∧ IsAlmostSquareIntegrableOnSL (σ.co u u)) → ν = 0) ∧ (ν = 0 → BoundedByXi σ)

section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def WeakMap (σ : URep (GL (Fin n) 𝕜)) (R : UnitaryContinuousRep (GL (Fin n) 𝕜)) (T : σ.E →ₗ[ℂ] R.E) : Prop := ∀ u ∈ finite σ, (∀ k ∈ UnitaryMatrices n 𝕜, T (σ.ρ k u) = R.ρ k (T u)) ∧
  ∀ X u', Acts σ X u u' → ∀ y, HasDerivAt (fun t : ℝ => ⟪y, R.ρ (AutomorphicRepresentationsGL.matrixExpGL X t) (T u)⟫_ℂ) ⟪y, T u'⟫_ℂ 0
structure Unitarised {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (V : Submodule ℂ (H → ℂ)) (R : UnitaryContinuousRep (GL (Fin n) 𝕜)) (i : (H → ℂ) →ₗ[ℂ] R.E) : Prop where
  ne : V ≠ ⊥
  inj : ∀ φ ∈ V, i φ = 0 → φ = 0
  compact : ∀ φ ∈ V, ∀ k ∈ UnitaryMatrices n 𝕜, i (rt (j k) φ) = R.ρ k (i φ)
  der : ∀ φ ∈ V, ∀ X y, HasDerivAt (fun t : ℝ => ⟪y, R.ρ (AutomorphicRepresentationsGL.matrixExpGL X t) (i φ)⟫_ℂ) ⟪y, i (lie j X φ)⟫_ℂ 0
end
def St_extend : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => ∀ (σ : URep (GL (Fin n) 𝕜)) (R : UnitaryContinuousRep (GL (Fin n) 𝕜)) T, WeakMap σ R T →
  ∃ S : σ.E →L[ℂ] R.E, (∀ g u, S (σ.ρ g u) = R.ρ g (S u)) ∧ ∀ u ∈ finite σ, S u = T u
def St_schur : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => ∀ σ : URep (GL (Fin n) 𝕜), (∀ S : σ.E →L[ℂ] σ.E, (∀ g u, S (σ.ρ g u) = σ.ρ g (S u)) → ∃ c : ℂ, ∀ u, S u = c • u) ∧
  ∀ (σ' : URep (GL (Fin n) 𝕜)) (S : σ.E →L[ℂ] σ'.E), (∀ g u, S (σ.ρ g u) = σ'.ρ g (S u)) → S ≠ 0 → Equivalent σ σ'
def St_component : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) V R i (σ : URep (GL (Fin n) 𝕜)), Unitarised j V R i → Spans σ j V →
  (∀ σ', Spans σ' j V ↔ Equivalent σ σ') ∧
  (∀ T T', MapTo σ j V T → MapTo σ j V T' → ∃ c : ℂ, ∀ u ∈ finite σ, ∀ v ∈ finite σ, ∀ g, ⟪i (T' v), R.ρ g (i (T u))⟫_ℂ = c * σ.co u v g) ∧
  ∀ M : Set (GL (Fin n) 𝕜 → ℂ), (∃ T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (H → ℂ), (∃ f ∈ M, T f ≠ 0) ∧ ∀ f ∈ M, T f ∈ V ∧
    (∀ k ∈ UnitaryMatrices n 𝕜, T (rt k f) = rt (j k) (T f)) ∧ ∀ X, T (lie (.id _) X f) = lie j X (T f)) ↔ Receives σ M
def St_global : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (π : Rep F n), π.Cuspidal → π.Unitary →
  (∃! μ : Measure (RamanujanSelberg.G F n ⧸ RationalTimesCentre F n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (RamanujanSelberg.G F n) _ μ) ∧
  AutomorphicRepresentation.AtInf fun _ _ j => (∃ σ, Spans σ j π.V) ∧ ∃ R i, Unitarised j π.V R i ∧
    ∀ μ : Measure (RamanujanSelberg.G F n ⧸ RationalTimesCentre F n), IsProbabilityMeasure μ → SMulInvariantMeasure (RamanujanSelberg.G F n) _ μ → ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ φ ∈ π.V, ∀ ψ ∈ π.V, ∀ g, ∫ y, φ (y.out⁻¹ * j g) * star (ψ y.out⁻¹) ∂μ = κ * ⟪i ψ, R.ρ g (i φ)⟫_ℂ

structure Standard {F : Type} [Field F] [NumberField F] {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {τ : F →+* ℂ}
    (rc : (Set (GL (Fin n) 𝕜 → ℂ) → Prop) → Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ) → Prop) : Prop where
  module (R a) : rc R a ↔ ∃ M, R M ∧ rc (· = M) a
  data (a M) : rc (· = M) a → ∃ χ ν, ∃ P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ), ∃ S, M = ↑P ∧ Adm χ ν P S ∧ (HasExponentRealPart a 0 ↔ ν = 0) ∧ (HasExponentRealPart a 0 → InducedModule.Simp P)
  quotient (a M) : rc (· = M) a → LanglandsQuotient.OneQuot M ∧ ∀ M', rc (· = M') a → LanglandsQuotient.IsQuot M' M
  bounded (a M) : rc (· = M) a → (HasExponentRealPart a 0 ↔ ∃ C : ℝ, ∀ x y, ‖a x y‖ ≤ C * ‖y‖)
  parameter (σ : URep (GL (Fin n) 𝕜)) : ∃ a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ), ∀ b, rc (Receives σ) b ↔ Nonempty (a.Equiv b)
def St_standard : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (τ : F →+* ℂ), 0 < n →
  (ComplexEmbedding.IsReal τ → Standard (n := n) (τ := τ) ArchimedeanLanglandsParameter.IsRealParameterOf) ∧ (¬ ComplexEmbedding.IsReal τ → Standard (n := n) (τ := τ) ArchimedeanLanglandsParameter.IsComplexParameterOf)

def Contained {Γ : Type} [Group Γ] [MeasurableSpace Γ] (m : Measure Γ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : Γ →* H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ f : Γ → ℂ, Integrable f m → ∀ C : ℝ, (∀ φ ψ : Lp ℂ 2 m, ‖∫ s, f s * ∫ x, φ (s⁻¹ * x) * star (ψ x) ∂m ∂m‖ ≤ C * ‖φ‖ * ‖ψ‖) →
    ∀ u v, ‖∫ s, f s * ⟪v, U s u⟫_ℂ ∂m‖ ≤ C * ‖u‖ * ‖v‖
def St_weak : Prop := GeneralLinearForms.KunzeStein.AnyGroup fun {Γ} _ _ _ m => ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : Γ →* H ≃ₗᵢ[ℂ] H),
  (∀ u, Continuous fun s => U s u) → (∀ u v, ∀ q > (2 : ℝ), MemLp (fun s => ⟪v, U s u⟫_ℂ) (.ofReal q) m) → Contained m U
def St_back : Prop := GeneralLinearForms.KunzeStein.AnyGroup fun {Γ} _ _ _ m => ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : Γ →* H ≃ₗᵢ[ℂ] H),
  (∀ u, Continuous fun s => U s u) → Contained m U → ∀ u v, ∀ q > (2 : ℝ), MemLp (fun s => ⟪v, U s u⟫_ℂ) (.ofReal q) m
def St_regular : Prop := ForAllArchimedeanGroups fun 𝕜 _ n => ∀ σ : URep (GL (Fin n) 𝕜), WeaklyRegular σ ↔ ∀ u v, IsAlmostSquareIntegrableOnSL (σ.co u v)

end MainClauses.ArithmeticGeometry.Infinity
