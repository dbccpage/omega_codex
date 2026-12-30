import Mathlib
import Gln.ZilberPink.UniversalFamily.CoversAndMonodromy.Covers
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace HypothesesPart1.AS
open Matrix Complex Filter Topology Metric SiegelZilberPink SiegelZilberPink.AxSchanuelOnArc
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def coef {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* Sp g) : Subalgebra ℚ (Γ → ℚ) :=
  Algebra.adjoin ℚ (Set.range fun (x : NN g × NN g) γ => ((π γ).1 x.1 x.2 : ℚ))
def Mean {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* Sp g) : Prop := ∀ 𝓕 : Set (Γ → ℚ), 𝓕.Finite → 𝓕 ⊆ coef π →
  ∃ (s : Finset Γ) (t : Γ → ℚ), ∑ δ ∈ s, t δ = 1 ∧ ∀ f ∈ 𝓕, ∀ γ, ∑ δ ∈ s, t δ * f (γ * δ) = ∑ δ ∈ s, t δ * f δ
def Span2 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* Sp g) (R : Type) [Field R] (a : Mat g R) : Prop :=
  ∃ (s : Finset Γ) (t : Γ → R), a = ∑ γ ∈ s, t γ • (spR R (π γ) - 1) ∧
    ∀ b : Mat g R, a * b - b * a = ∑ γ ∈ s, t γ • (AdR R (π γ) b - b)
def Hv {g : ℕ} (v : SymmetricCoordinateSpace g) : Mat g ℝ := -(Matrix.J (Fin g) ℝ * SiegelComplexStructureOfCoords v)
def zr {p : Type} (A : Matrix p p ℤ) : Matrix p p ℝ := A.map (Int.cast : ℤ → ℝ)

def HV : Prop := ∀ g : ℕ, (∃ R : HRep g (NN g), (∀ γ, R.ρ γ = γ.1) ∧ (∀ a, R.dρ a = a) ∧ ∀ v, polM R.Hp (SiegelComplexStructureOfCoords v) = Hv v) ∧
  ∃ R : HRep g Unit, (∀ γ, R.ρ γ = 1) ∧ ∀ a, R.dρ a = 0
def CoversAndMonodromyDef16 : Prop := U1 → J1 → J3 → J4 → HV
def HT : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] (R : HRep g p),
  (∀ R' : HRep g q, (∃ Z : HRep g (p ⊕ q), (∀ γ, Z.ρ γ = fromBlocks (R.ρ γ) 0 0 (R'.ρ γ)) ∧
      ∀ a, Z.dρ a = fromBlocks (R.dρ a) 0 0 (R'.dρ a)) ∧
    ∃ Z : HRep g (p × q), ∀ γ, Z.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R'.ρ γ)) ∧
  ∃ Z : HRep g (p × q), (∀ γ, Z.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧ (∀ a, Z.dρ a = blockDiagonal fun _ => R.dρ a) ∧
    ∀ A, polM Z.Hp A = blockDiagonal fun _ => polM R.Hp A
def HT_of : Prop := J3 → HT
def REP : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* Sp g) (𝓕 : Set (Γ → ℚ)), 𝓕.Finite → 𝓕 ⊆ coef π →
  ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : HRep g p), ∀ f ∈ 𝓕, ∃ a : p → p → ℚ,
    ∀ γ, f γ = ∑ i, ∑ j, a i j * (R.ρ (π γ) i j : ℚ)
def CoversAndMonodromyDef37 : Prop := HV → HT → REP
def DZ : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → IsPreconnected S → ∀ φ : Tot G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → Tot G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def CoversAndMonodromyDef7 : Prop := C2c → DZ
def SS : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → IsConnected S → ∀ (g : ℕ) (X : Per S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : HRep g p) (K : Submodule ℚ (p → ℚ)),
    (∀ γ : Γ, ∀ x ∈ K, (R.ρ (X.π γ)).map (Int.cast : ℤ → ℚ) *ᵥ x ∈ K) → ∃ P : Matrix p p ℝ, P * P = P ∧
      (∀ y, P *ᵥ y = y ↔ y ∈ Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ)))) ∧
      (∀ q ∈ S, (polM R.Hp (SiegelComplexStructureOfCoords (X.pr q.2.1)) * P).IsSymm) ∧ ∀ γ : Γ, P * zr (R.ρ (X.π γ)) = zr (R.ρ (X.π γ)) * P
def CoversAndMonodromyDef40 : Prop := U1 → U2 → J3 → K4a → K4 → DZ → SS
def CoversAndMonodromyDef25 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → IsConnected S → ∀ (g : ℕ) (X : Per S Γ g), Mean X.π
def CoversAndMonodromyDef26 : Prop := HT → REP → SS → CoversAndMonodromyDef25
def K5g : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → IsConnected S → ∀ (g : ℕ) (X : Per S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : HRep g p), ∀ q ∈ S, ∀ q' ∈ S, R.dρ (SiegelComplexStructureOfCoords (X.pr q.2.1) - SiegelComplexStructureOfCoords (X.pr q'.2.1)) ∈
      Submodule.span ℝ (Set.range fun γ : Γ => zr (R.ρ (X.π γ)) - 1)
def K5g_of : Prop := HV → HT → K4 → K5g
def SP2 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → IsConnected S → ∀ (g : ℕ) (X : Per S Γ g),
    (∀ q ∈ S, ∀ q' ∈ S, Span2 X.π ℝ (SiegelComplexStructureOfCoords (X.pr q.2.1) - SiegelComplexStructureOfCoords (X.pr q'.2.1))) ∧
    ∀ 𝔫, IsMon ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → ∀ a ∈ 𝔫, Span2 X.π ℚ a
def SP2_of : Prop := HAd → HV → HT → MemRealSpanIffRationalDuals → K5g → SP2
def CO : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* Sp g), ∀ f ∈ coef π, (fun γ => f γ⁻¹) ∈ coef π ∧
  (∀ δ δ', (fun γ => f (δ * γ * δ')) ∈ coef π) ∧ ∃ (n : ℕ) (u w : Fin n → Γ → ℚ),
    (∀ k, u k ∈ coef π ∧ w k ∈ coef π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ
def HOPF : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* Sp g) (𝒩 : Submodule ℚ (Γ → ℚ)) (ι : Type) [Fintype ι]
  (m t : ι → Γ → ℚ), (∀ f ∈ coef π, ∀ n ∈ 𝒩, f * n ∈ 𝒩) → (∀ n ∈ 𝒩, ∀ δ, (fun γ => n (γ * δ)) ∈ 𝒩) →
    (∀ a, m a ∈ coef π ∧ ∀ δ, (fun γ => t a (γ * δ) - t a γ) ∈ 𝒩) → (fun γ => ∑ a, m a γ * t a γ) ∈ 𝒩 →
    ∀ δ, (fun γ => ∑ a, m a δ * t a γ) ∈ 𝒩
def HopfCoversAndMonodromyDef15 : Prop := CO → HOPF
def CoversAndMonodromyDef34 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → IsConnected S → ∀ (g : ℕ) (X : Per S Γ g) 𝔫,
    IsMon ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → (∀ a ∈ 𝔫, a ∈ commutatorSpan (𝔫 : Set (Mat g ℚ))) ∧
      ∀ γ : Γ, ∀ a ∈ 𝔫, AdR ℚ (X.π γ) a ∈ 𝔫
def CoversAndMonodromyDef35 : Prop := J1 → J3 → A1d → A3 → TightIdealNormalised → CoversAndMonodromyDef34

end HypothesesPart1.AS
