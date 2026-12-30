import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement
import Gln.Results.Clauses.AbelianVarieties.Statements.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial
open scoped ComplexConjugate Classical

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

def WeilOfWeightOne {m : ℕ} (t : Rep K ℓ m) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (ψ : M →+* PadicAlgCl ℓ) (P : RamanujanSelberg.Pl K → (𝓞 M)[X]), ∀ᶠ v in cofinite,
    HasPolynomial t v ((P v).map (ψ.comp (algebraMap _ M))) ∧
    ∀ c : M →+* ℂ, ∀ z ∈ ((P v).map (c.comp (algebraMap _ M))).roots, ‖z‖ = √(RamanujanSelberg.q v)
def IsSum {m r : ℕ} (t : Rep K ℓ m) (P : Fin r → Pair K (PadicAlgCl ℓ)) : Prop :=
  ∃ (n d : Fin r → ℕ) (s : ∀ i, Rep K ℓ (n i)) (j : (Fin m → PadicAlgCl ℓ) ≃ₗ[PadicAlgCl ℓ] ∀ i, Fin (n i) → PadicAlgCl ℓ),
    (∀ i, Constituent (P i).A (P i).φ (d i) (s i)) ∧ ∀ σ x i, j ((t σ).val *ᵥ x) i = (s i σ).val *ᵥ j x i

variable (K ℓ) in
structure GaloisForm : Prop where
  sum (m : ℕ) (t : Rep K ℓ m) : Semisimple t ∧ WeilOfWeightOne t ↔ ∃ (r : ℕ) (P : Fin r → Pair K (PadicAlgCl ℓ)), IsSum t P
  unique (m r r' : ℕ) (t : Rep K ℓ m) (P : Fin r → Pair K (PadicAlgCl ℓ)) (P' : Fin r' → Pair K (PadicAlgCl ℓ)) :
    IsSum t P → IsSum t P' → ∃ e : Fin r ≃ Fin r', ∀ i, (P i).Isogenous (P' (e i))
  constituent (P : Pair K (PadicAlgCl ℓ)) : ∃ (n d : ℕ) (t : Rep K ℓ n), Constituent P.A P.φ d t

def GaloisFormAllNumberFields : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], GaloisForm K ℓ

variable (K) in
structure WeightForm where
  f : RamanujanSelberg.Form K
  α : RamanujanSelberg.Pl K → Multiset ℂ
  l : (K →+* ℂ) → Multiset ℂ
  sat : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (α v)
  inf (τ) : RamanujanSelberg.HasInfinitesimalCharacter τ f.φ (l τ) ∧ ∀ z ∈ l τ, z = 1 / 2 ∨ z = -1 / 2

def Matches (P : Pair K ℂ) (π : WeightForm K) : Prop := MatchesSystem P π.α

variable (K) in
structure CorrespondenceFinite : Prop where
  equivalence : Equivalence (Pair.Isogenous (K := K) (k := ℂ))
  bijection : ∃ e : Quot (Pair.Isogenous (K := K) (k := ℂ)) ≃ Quot fun π π' : WeightForm K => π.α =ᶠ[cofinite] π'.α,
    ∀ P π, e (Quot.mk _ P) = Quot.mk _ π ↔ Matches P π
  index (P : Pair K ℂ) : ∃ d, P.Index d
  compatible (P : Pair K ℂ) : ∃ Q : RamanujanSelberg.Pl K → P.E[X], ∀ᶠ v in cofinite, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∉ v.asIdeal →
    ∀ (ψ : P.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n), Constituent P.A (fun e => ψ (P.toImageField e)) d t → HasPolynomial t v ((Q v).map ψ)
  rank (P : Pair K ℂ) (π d) : Matches P π → P.Index d → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ) (n d' : ℕ) (t : Rep K ℓ n),
    Constituent P.A (fun e => ψ (P.toImageField e)) d' t → n = π.f.n ∧ d' = d
  traces (P : Pair K ℂ) (π) : Matches P π → ∀ F : Subfield ℂ, (∀ᶠ v in cofinite, (√(RamanujanSelberg.q v) : ℂ) * (π.α v).sum ∈ F) ↔ P.E ≤ F
  centre (P : Pair K ℂ) : NumberField P.E ∧ (IsTotallyReal P.E ∨ IsCMField P.E)
  dimension (P : Pair K ℂ) (π d) : Matches P π → P.Index d →
    d ∣ π.f.n ∧ ∃ g : ℕ, topologicalKrullDim P.A.X.left = g ∧ 2 * g = π.f.n * d * Module.finrank ℚ P.E
  dual (P : Pair K ℂ) (π π') : Matches P π → Matches P.bar π' → ∀ᶠ v in cofinite, π'.α v = (π.α v).map (·⁻¹)

variable (K) in
structure Correspondence : Prop extends CorrespondenceFinite K where
  realPlace (P : Pair K ℂ) (π d) (τ : K →+* ℂ) : ComplexEmbedding.IsReal τ → Matches P π → P.Index d → 2 * d ∣ π.f.n ∧
    ∃ (c : GaloisGroup K) (κ : AlgebraicClosure K →+* ℂ), κ.comp (algebraMap K _) = τ ∧ ∀ x, κ (c x) = conj (κ x)
  real (P : Pair K ℂ) (π d) (c : GaloisGroup K) : Matches P π → P.Index d → IsConjugation c → 2 * d ∣ π.f.n ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ) (n d' : ℕ) (t : Rep K ℓ n), Constituent P.A (fun e => ψ (P.toImageField e)) d' t → (t c).val.trace = 0
  hodge (P : Pair K ℂ) (π d τ) : Matches P π → P.Index d → P.LieDim τ (d * (π.l τ).count (-1 / 2))

def CorrespondenceFiniteAllNumberFields : Prop := ∀ (K : Type) [Field K] [NumberField K], CorrespondenceFinite K
def CorrespondenceAllNumberFields : Prop := ∀ (K : Type) [Field K] [NumberField K], Correspondence K

def WeightsZeroOneIffAbelianVarieties : Prop := GaloisFormAllNumberFields ∧ CorrespondenceAllNumberFields

end MainClauses.AbelianCuspForms
