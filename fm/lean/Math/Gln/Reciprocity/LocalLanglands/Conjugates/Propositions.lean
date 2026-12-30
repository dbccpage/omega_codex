import Gln.Reciprocity.LocalLanglands.Conjugates.Statement
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.SupercuspidalConjugation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement

set_option autoImplicit false

open NumberField IsDedekindDomain Filter MeasureTheory

noncomputable section
namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open WeilDeligneTheory (Pt Par WeilDeligneRep₂ ptV GoodPsi)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp IsAutC rationalityField)
open ReciprocityAllWeights.GaloisAwayFromEll (IsLAlgebraic)
open ReciprocityAllWeights.GaloisConjugates (IsConjugate)

def St_integral : Prop :=
  (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G),
    IsCompact (K : Set G) → IsOpen (K : Set G) → μ K = 1 → ∀ (γ : ℂ ≃+* ℂ) (f : G → ℂ), IsLocallyConstant f → HasCompactSupport f → ∫ g, γ (f g) ∂μ = γ (∫ g, f g ∂μ)) ∧
  ∀ (G : Type) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] (K : AddSubgroup G),
    IsCompact (K : Set G) → IsOpen (K : Set G) → μ K = 1 → ∀ (γ : ℂ ≃+* ℂ) (f : G → ℂ), IsLocallyConstant f → HasCompactSupport f → ∫ g, γ (f g) ∂μ = γ (∫ g, f g ∂μ)

def IsConjAddChar {x : Pt} (γ : ℂ ≃+* ℂ) (ψ ψ' : AddChar x.K Circle) : Prop := ∀ y, (ψ' y : ℂ) = γ (ψ y)
def St_psi : Prop := ∀ (x : Pt) (γ : ℂ ≃+* ℂ), ∃ ψ ψ', GoodPsi x ψ ∧ GoodPsi x ψ' ∧ IsConjAddChar γ ψ ψ' ∧ AutomorphicRepresentationsGL.selfDualVolume₂ (v := x.v) ψ = 1 ∧
  (WeilDeligneTheory.sd x ψ).IsAddHaarMeasure ∧ (WeilDeligneTheory.sd x ψ).real x.O = 1 ∧ WeilDeligneTheory.sd x ψ' = WeilDeligneTheory.sd x ψ
def St_epsilon : Prop := ∀ (x : Pt) (γ : ℂ ≃+* ℂ) ψ ψ' (dx : Measure x.K) n θ, GoodPsi x ψ → IsConjAddChar γ ψ ψ' → dx.IsAddHaarMeasure → dx.real x.O = 1 → WeilDeligneTheory.IsCh x.k x.P n θ →
  WeilDeligneTheory.deligneEpsilon x ψ' dx (γ ∘ θ) = γ (WeilDeligneTheory.deligneEpsilon x ψ dx θ)
def St_pairs : Prop := ∀ (x : Pt) (γ : ℂ ≃+* ℂ) ψ ψ' (n m : ℕ) (ρ ρ' : Rp (GLv (Fin n) x.v)) (τ τ' : Rp (GLv (Fin m) x.v)) P Pd ε P' Pd' ε' (s s' : ℂ),
  GoodPsi x ψ → GoodPsi x ψ' → IsConjAddChar γ ψ ψ' → AutomorphicRepresentationsGL.selfDualVolume₂ (v := x.v) ψ = 1 → m < n → AutomorphicRepresentationsGL.SC ρ → AutomorphicRepresentationsGL.SC τ → IsAutC γ ρ ρ' → IsAutC γ τ τ' →
  AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ τ ψ P Pd ε → AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ' τ' ψ' P' Pd' ε' → (x.q : ℂ) ^ (s' - ((n : ℂ) - m) / 2) = γ ((x.q : ℂ) ^ (s - ((n : ℂ) - m) / 2)) → ε' s' = γ (ε s)
def St_induction : Prop := ∀ (x : Pt) (γ : ℂ ≃+* ℂ) (n : ℕ) (β : SymplecticTransfer.Blocks n) (π π' : ∀ i, Rp (GLv (β.B i) x.v)) (z z' : Fin β.r → ℂ) (ρ ρ' : Rp (GLv (Fin n) x.v)),
  (∀ i, IsAutC γ ((π i).tw (z i + ((n : ℂ) - Fintype.card (β.B i)) / 2)) ((π' i).tw (z' i + ((n : ℂ) - Fintype.card (β.B i)) / 2))) →
  IsAutC γ ρ ρ' → AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π z) ρ → AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π' z') ρ'

def top {x : Pt} (φ : Multiset (WeilDeligneTheory.IrrF x × ℝ)) (j : ℕ) : CharactersWithLocalConditions.G → ℂ :=
  (φ.map fun a => if a.1.2 = j then a.1.1.1 * WeilDeligneTheory.nrm x.k x.P (a.2 + (j : ℂ) / 2) else 0).sum
def IsConjParameter {x : Pt} (γ : ℂ ≃+* ℂ) (φ φ' : Par x) : Prop := ∀ j, top φ' j = γ ∘ top φ j
def St_parameters : Prop := ∀ (x : Pt), (∀ (γ : ℂ ≃+* ℂ) n (V : WeilDeligneRep₂ x.k x.P ℂ n), IsConjParameter (x := x) γ V.par (V.map γ.toRingHom).par) ∧
  (∀ φ φ' : Par x, (∀ j, top φ j = top φ' j) → φ = φ') ∧ ∀ φ : Par x, ∃ V : WeilDeligneRep₂ x.k x.P ℂ (SymmetricPowerDeduction.Loc.parameterDim φ), V.par = φ
def St_all : Prop := ∀ (x : Pt) (γ : ℂ ≃+* ℂ) (n : ℕ) (ρ ρ' : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good → IsAutC γ ρ ρ' → IsConjParameter γ (recTateNormalised x ρ) (recTateNormalised x ρ')

def IsLine {H : Type} [Group H] (ρ : Rp H) (K : Subgroup H) (Φ : H → ℂ) : Prop := ∃ (y : ρ.Y) (l : ρ.Y →ₗ[ℂ] ℂ), l y = 1 ∧
  (∀ z, (∀ k ∈ K, ρ.π k z = z) ↔ ∃ c : ℂ, z = c • y) ∧ (∀ l' : ρ.Y →ₗ[ℂ] ℂ, (∀ k ∈ K, ∀ z, l' (ρ.π k z) = l' z) ↔ ∃ c : ℂ, l' = c • l) ∧ ∀ g, Φ g = l (ρ.π g y)
def St_line : Prop := ∀ (H : Type) [Group H] (ρ : Rp H) (K : Subgroup H) Φ, SymplecticTransfer.Irred ρ.π → IsLine ρ K Φ → (∀ Φ', IsLine ρ K Φ' → Φ' = Φ) ∧
  (∀ (γ : ℂ ≃+* ℂ) (ρ' : Rp H), SymplecticTransfer.Irred ρ'.π → (IsAutC γ ρ ρ' ↔ IsLine ρ' K (γ ∘ Φ))) ∧ IsDefinedOver ρ (rationalityField ρ)
def St_newVector : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good →
  (AutomorphicRepresentationsGL.Generic ρ (WeilDeligneTheory.psi x) → ∃ K ≤ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), IsOpen (K : Set (GLv (Fin n) x.v)) ∧ ∃ Φ, IsLine ρ K Φ) ∧ (ρ.Sph → ∃ Φ, IsLine ρ (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) Φ)
def St_finitePart : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (r : ℕ) (Q : Cusp F (Fin r)), 0 < r → (∀ v, AutomorphicRepresentationsGL.Generic (Q.loc v) (WeilDeligneTheory.psi (ptV F v))) ∧ ∀ ρ, Q.IsFin ρ →
  (∀ γ (Q' : Cusp F (Fin r)) ρ', Q'.IsFin ρ' → (∀ v, IsAutC γ (Q.loc v) (Q'.loc v)) → IsAutC γ ρ ρ') ∧
  (∀ γ, IsAutC γ ρ ρ → ∀ v, IsAutC γ (Q.loc v) (Q.loc v)) ∧ IsDefinedOver ρ (rationalityField ρ)
def St_choices : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (r : ℕ) (Q : Cusp F (Fin r)), 0 < r → Choices Q
def St_infinity : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (r : ℕ) (γ : ℂ ≃+* ℂ) (Q Q' : Cusp F (Fin r)), 0 < r → IsCAlgebraic Q → IsConjugate γ (lTwist Q) (lTwist Q') →
  (∀ e : F →+* ℂ, Q'.parameterAtEmbedding (γ.toRingHom.comp e) = Q.parameterAtEmbedding e ∧ Q'.inf (γ.toRingHom.comp e) = Q.inf e) ∧ (∀ v, signature Q' v = signature Q v) ∧
  ∀ (v : AutomorphicRepresentationsGL.RP F) φ, AutomorphicRepresentationsGL.restrictRealParameterToComplex φ = Q.parameterAtEmbedding (γ.symm.toRingHom.comp v.1.embedding) → (φ.map FontaineMazurTheory.Automorphy.CMFields.traceOfJ).sum = signature Q v → φ = Q'.parR v
def St_pure : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (r : ℕ) (P : Cusp F (Fin r)), 0 < r → IsLAlgebraic P →
  ∃ w : ℤ, (∀ e : F →+* ℂ, ∀ a ∈ P.parameterAtEmbedding e, a.2 = -(w : ℂ) / 2) ∧ ∀ v, (∀ a ∈ Cusp.par (ptV F v) P, a.2 = -(w : ℝ) / 2) ∧
    ∀ V : WeilDeligneRep₂ F (ptV F v).P ℂ r, V.par = Cusp.par (ptV F v) P → ∀ Φ : (ptV F v).W, WeilDeligneTheory.deg F (ptV F v).P Φ = -1 → ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal) w

end LocalLanglandsTheory.ConjugatesUnderAutComplex
