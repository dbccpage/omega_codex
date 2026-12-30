import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Defs
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth

set_option autoImplicit false

open NumberField Matrix MeasureTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
open SymplecticTransfer (URep)
open AutomorphicRepresentation (Rep UnitaryMatrices rt HasExponentRealPart)
open RamanujanSelberg (lie infinitePlaceEmbedding RationalTimesCentre)
open RamanujanSelberg.HarishChandraXiIntegrability (HarishChandraXi₃ SLn)
open MainClauses.ArithmeticGeometry.Eigen (IsAlmostSquareIntegrable IsAlmostSquareIntegrableOnSL)

section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))

def finite : Set σ.E := {u | σ.IsKFiniteVector (UnitaryMatrices n 𝕜) u}
def Acts (X : Matrix (Fin n) (Fin n) 𝕜) (u u' : σ.E) : Prop := HasDerivAt (fun t : ℝ => σ.ρ (AutomorphicRepresentationsGL.matrixExpGL X t) u) u' 0
def Equivalent (σ' : URep (GL (Fin n) 𝕜)) : Prop := ∃ e : σ.E ≃ₗᵢ[ℂ] σ'.E, ∀ g u, e (σ.ρ g u) = σ'.ρ g (e u)

structure HarishChandra : Prop where
  dense : Dense (finite σ)
  subspace : ∃ U : Submodule ℂ σ.E, finite σ = U
  stable : ∀ u ∈ finite σ, (∀ k ∈ UnitaryMatrices n 𝕜, σ.ρ k u ∈ finite σ) ∧ ∀ X, ∃ u' ∈ finite σ, Acts σ X u u'
  irreducible (U : Submodule ℂ σ.E) : ↑U ⊆ finite σ → (∀ u ∈ U, (∀ k ∈ UnitaryMatrices n 𝕜, σ.ρ k u ∈ U) ∧ ∀ X u', Acts σ X u u' → u' ∈ U) → U = ⊥ ∨ ↑U = finite σ
  admissible (d : ℕ) (r : GL (Fin n) 𝕜 → Matrix (Fin d) (Fin d) ℂ) : ∃ U : Submodule ℂ σ.E, FiniteDimensional ℂ U ∧
    ∀ T : (Fin d → ℂ) →ₗ[ℂ] σ.E, (∀ k ∈ UnitaryMatrices n 𝕜, ∀ y, T (r k *ᵥ y) = σ.ρ k (T y)) → ∀ y, T y ∈ U
  centre (z : 𝕜ˣ) : ∃ c : ℂ, ∀ u, σ.ρ (GeneralLinearGroup.scalar (Fin n) z) u = c • u

def Laws : Prop := ∀ u ∈ finite σ, ∀ X Y a b, Acts σ X u a → Acts σ Y u b → (∀ r : ℝ, Acts σ (X + r • Y) u (a + r • b)) ∧
  (∀ a' b', Acts σ Y a a' → Acts σ X b b' → Acts σ (X * Y - Y * X) u (b' - a')) ∧ ∀ k ∈ UnitaryMatrices n 𝕜, Acts σ (k.val * X * k⁻¹.val) (σ.ρ k u) (σ.ρ k a)

def MapFrom (M : Set (GL (Fin n) 𝕜 → ℂ)) (T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] σ.E) : Prop :=
  ∀ f ∈ M, T f ∈ finite σ ∧ (∀ k ∈ UnitaryMatrices n 𝕜, T (rt k f) = σ.ρ k (T f)) ∧ ∀ X, Acts σ X (T f) (T (lie (.id _) X f))
def Receives (M : Set (GL (Fin n) 𝕜 → ℂ)) : Prop := ∃ T, MapFrom σ M T ∧ ∃ f ∈ M, T f ≠ 0
def IsLanglandsQuotient (M : Set (GL (Fin n) 𝕜 → ℂ)) : Prop := ∃ T, MapFrom σ M T ∧ T '' M = finite σ ∧
  ∀ N : Submodule ℂ (GL (Fin n) 𝕜 → ℂ), (N : Set _) ⊂ M → LanglandsQuotient.IsGKSubmodule N → ∀ f ∈ N, T f = 0
def IsModel (M : Set (GL (Fin n) 𝕜 → ℂ)) : Prop := ∃ T, MapFrom σ M T ∧ Set.BijOn T M (finite σ)
def MapTo {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (V : Submodule ℂ (H → ℂ)) (T : σ.E →ₗ[ℂ] (H → ℂ)) : Prop :=
  ∀ u ∈ finite σ, T u ∈ V ∧ (∀ k ∈ UnitaryMatrices n 𝕜, T (σ.ρ k u) = rt (j k) (T u)) ∧ ∀ X u', Acts σ X u u' → T u' = lie j X (T u)
def Spans {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (V : Submodule ℂ (H → ℂ)) : Prop :=
  V ≤ Submodule.span ℂ {φ | ∃ T, MapTo σ j V T ∧ φ ∈ T '' finite σ}

def WeaklyRegular : Prop :=
  letI : MeasurableSpace (SLn 𝕜 n) := borel _
  (∃ ν : Measure (SLn 𝕜 n), ν.IsHaarMeasure) ∧ ∀ ν : Measure (SLn 𝕜 n), ν.IsHaarMeasure → ∀ f : SLn 𝕜 n → ℂ, Integrable f ν → ∀ C : ℝ,
    (∀ φ ψ : Lp ℂ 2 ν, ‖∫ s, f s * ∫ x, φ (s⁻¹ * x) * star (ψ x) ∂ν ∂ν‖ ≤ C * ‖φ‖ * ‖ψ‖) → ∀ u v, ‖∫ s, f s * σ.co u v s ∂ν‖ ≤ C * ‖u‖ * ‖v‖
def BoundedByXi : Prop := ∀ u ∈ finite σ, ∀ v ∈ finite σ, ∃ C : ℝ, ∀ g, ‖σ.co u v g‖ ≤ C * HarishChandraXi₃ g

variable (𝕜 n) in
def HarishChandraFunction : Prop := (LocalHarmonicAnalysis.Lr.MaximalCompactGL 𝕜 n : Set _) = UnitaryMatrices n 𝕜 ∧ (LocalHarmonicAnalysis.Lr.hm (LocalHarmonicAnalysis.Lr.MaximalCompactGL 𝕜 n)).IsHaarMeasure ∧ IsProbabilityMeasure (LocalHarmonicAnalysis.Lr.hm (LocalHarmonicAnalysis.Lr.MaximalCompactGL 𝕜 n)) ∧
  (∃ f ∈ ArchimedeanLanglandsParameter.principalSeries fun (_ : Fin n) (_ : 𝕜) => 1, (∀ k ∈ UnitaryMatrices n 𝕜, f k = 1) ∧ ∀ g : GL (Fin n) 𝕜, (HarishChandraXi₃ g : ℂ) = ∫ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL 𝕜 n, f (k.1 * g) ∂LocalHarmonicAnalysis.Lr.hm _) ∧
  IsAlmostSquareIntegrable fun g : GL (Fin n) 𝕜 => (HarishChandraXi₃ g : ℂ)
end

variable {F : Type} [Field F] [NumberField F] {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {τ : F →+* ℂ}
  (rec : (Set (GL (Fin n) 𝕜 → ℂ) → Prop) → Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ) → Prop)

def senses (σ : URep (GL (Fin n) 𝕜)) (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) : List Prop :=
  [HasExponentRealPart a 0, ∃ C : ℝ, ∀ x y, ‖a x y‖ ≤ C * ‖y‖, ∃ b, HasExponentRealPart b 0 ∧ rec (IsModel σ) b,
    ∃ u, u ≠ 0 ∧ IsAlmostSquareIntegrableOnSL (σ.co u u), ∃ u v, σ.co u v ≠ 0 ∧ IsAlmostSquareIntegrable (σ.co u v), ∀ u v, IsAlmostSquareIntegrable (σ.co u v), BoundedByXi σ, WeaklyRegular σ]

structure Local : Prop where
  xi : HarishChandraFunction 𝕜 n
  module (σ : URep (GL (Fin n) 𝕜)) : HarishChandra σ ∧ Laws σ
  parameter (σ) : ∃ a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ), ∀ b, rec (Receives σ) b ↔ Nonempty (a.Equiv b)
  determines (σ σ' a) : rec (Receives σ) a → (rec (Receives σ') a ↔ Equivalent σ σ')
  quotient (σ a M) : rec (Receives σ) a → rec (· = M) a → IsLanglandsQuotient σ M ∧ (HasExponentRealPart a 0 → IsModel σ M)
  agree (σ a) : rec (Receives σ) a → (senses rec σ a).TFAE
  examples : (∃ σ : URep (GL (Fin n) 𝕜), WeaklyRegular σ) ∧ (2 ≤ n → ∃ σ : URep (GL (Fin n) 𝕜), ¬ WeaklyRegular σ)

structure Component (π : Rep F n) (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G F n) (σ : URep (GL (Fin n) 𝕜)) : Prop where
  unique (σ') : Spans σ' j π.V ↔ Equivalent σ σ'
  petersson : (∃! μ : Measure (RamanujanSelberg.G F n ⧸ RationalTimesCentre F n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (RamanujanSelberg.G F n) _ μ) ∧
    ∀ μ : Measure (RamanujanSelberg.G F n ⧸ RationalTimesCentre F n), IsProbabilityMeasure μ → SMulInvariantMeasure (RamanujanSelberg.G F n) _ μ → ∀ T T', MapTo σ j π.V T → MapTo σ j π.V T' →
      ∃ c : ℂ, (T = T' → c = 0 → ∀ u ∈ finite σ, T u = 0) ∧
        ∀ u ∈ finite σ, ∀ v ∈ finite σ, ∀ g, ∫ y, T u (y.out⁻¹ * j g) * star (T' v y.out⁻¹) ∂μ = c * σ.co u v g
  receives (M) : π.Receives j M ↔ Receives σ M
  parameter (a) : π.RecAt τ a ↔ rec (Receives σ) a
  tempered (a) : π.RecAt τ a → ∀ p ∈ senses rec σ a, p

variable (F) in
def Result : Prop := ∀ (n : ℕ) (τ : F →+* ℂ), 0 < n → (∃ π : Rep F n, π.Cuspidal ∧ π.Unitary) ∧
  (ComplexEmbedding.IsReal τ → Local (n := n) (τ := τ) ArchimedeanLanglandsParameter.IsRealParameterOf ∧ Nonempty ((InfinitePlace.mk τ).Completion ≃+* ℝ) ∧
    ∀ (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (π : Rep F n), π.Cuspidal → π.Unitary → ∃ σ, Component (τ := τ) ArchimedeanLanglandsParameter.IsRealParameterOf π (infinitePlaceEmbedding _ e) σ) ∧
  (¬ ComplexEmbedding.IsReal τ → Local (n := n) (τ := τ) ArchimedeanLanglandsParameter.IsComplexParameterOf ∧
    (∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ ∀ y : F, e (algebraMap F _ y) = τ y) ∧
    ∀ (e : (InfinitePlace.mk τ).Completion ≃+* ℂ) (π : Rep F n), Continuous e → (∀ y : F, e (algebraMap F _ y) = τ y) → π.Cuspidal → π.Unitary →
      ∃ σ, Component (τ := τ) ArchimedeanLanglandsParameter.IsComplexParameterOf π (infinitePlaceEmbedding _ e) σ)

end MainClauses.ArithmeticGeometry.Infinity
