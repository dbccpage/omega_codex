import Mathlib
import Gln.ZilberPink.UniversalFamily.CoversAndMonodromy.Representations
import Gln.ZilberPink.UniversalFamily.Hypotheses.Part02
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace HypothesesPart1.AS
open Matrix Complex Filter Topology Metric SiegelZilberPink SiegelZilberPink.AxSchanuelOnArc
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure Coc {Γ : Type} [Group Γ] (π : Γ →* Sp g) (b : Γ → Vr g r ℚ) (c : Γ → Sq r ℚ) : Prop where
  sy : ∀ γ, (c γ).IsSymm
  bmul : ∀ γ δ, b (γ * δ) = b γ + spR ℚ (π γ) * b δ
  cmul : ∀ γ δ, c (γ * δ) = c γ + c δ + (2 : ℚ)⁻¹ • bk (b γ) (spR ℚ (π γ) * b δ)
def nrm2 (H : Mat g ℝ) (x y : Vr g r ℝ) : ℝ := (xᵀ * H * y).trace
structure MPer (h : MvPolynomial d ℂ) (S : Set (Tot G d e)) (Γ : Subgroup (Sp G)) (g r : ℕ) extends Per S Γ g where
  v : SymmetricCoordinateSpace G → Vr g r ℝ
  s₁ : SymmetricCoordinateSpace G → Sq r ℝ
  s₂ : SymmetricCoordinateSpace G → Sq r ℝ
  b : Γ → Vr g r ℚ
  c : Γ → Sq r ℚ
  coc : Coc π b c
  ran : ∀ p ∈ S, MatrixAnalyticOnNhd ℝ v {p.2.1} ∧ MatrixAnalyticOnNhd ℝ s₁ {p.2.1} ∧ MatrixAnalyticOnNhd ℝ s₂ {p.2.1} ∧ (s₁ p.2.1).IsSymm ∧ (s₂ p.2.1).IsSymm
  law : ∀ γ : Γ, ∀ p ∈ S, v (actV γ.1 p.2.1) = spR ℝ (π γ) * v p.2.1 + qr (b γ) ∧ s₂ (actV γ.1 p.2.1) = s₂ p.2.1 ∧
    s₁ (actV γ.1 p.2.1) = s₁ p.2.1 + qr (c γ) + (2 : ℝ)⁻¹ • bk (qr (b γ)) (spR ℝ (π γ) * v p.2.1)
  cr : ∀ p ∈ S, ∀ z, entrywiseDirectionalDeriv ℝ v p.2.1 (I • z) = -(SiegelComplexStructureOfCoords (pr p.2.1) * entrywiseDirectionalDeriv ℝ v p.2.1 z) ∧
    entrywiseDirectionalDeriv ℝ s₂ p.2.1 (I • z) = entrywiseDirectionalDeriv ℝ s₁ p.2.1 z - (2 : ℝ)⁻¹ • bk (v p.2.1) (entrywiseDirectionalDeriv ℝ v p.2.1 z)
  grow : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, nrm2 (Hv (pr (β u).2.1)) (v (β u).2.1) (v (β u).2.1) ≤ C * kap u ∧
    ∀ i j, |s₂ (β u).2.1 i j| ≤ C * (1 + u.im)
def Stab {Γ : Type} [Group Γ] (π : Γ →* Sp g) (B : Submodule ℚ (Vr g r ℚ)) : Prop := ∀ γ, ∀ x ∈ B, spR ℚ (π γ) * x ∈ B
def Deg0 {Γ : Type} [Group Γ] (π : Γ →* Sp g) (b : Γ → Vr g r ℚ) (B : Submodule ℚ (Vr g r ℚ)) : Prop :=
  ∀ μ : Vr g r ℚ →ₗ[ℚ] ℚ, (fun γ => μ (b γ)) ∈ coef π → ∀ x ∈ B, μ x = 0
def Deg2 {Γ : Type} (b : Γ → Vr g r ℚ) (c : Γ → Sq r ℚ) (B : Submodule ℚ (Vr g r ℚ)) (L : Sub r) : Prop :=
  ∀ (l : Sq r ℚ →ₗ[ℚ] ℚ) (μ : Vr g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ y ∈ B, l (bk x y) = 0) →
    (∀ γ, l (c γ) + μ (b γ) = 0) → ∀ A ∈ L, l A = 0
structure GrA {Γ : Type} [Group Γ] (π : Γ →* Sp g) (b : Γ → Vr g r ℚ) (c : Γ → Sq r ℚ)
    (B : Submodule ℚ (Vr g r ℚ)) (L : Sub r) : Prop where
  coc : Coc π b c
  mean : Mean π
  stab : Stab π B
  mem : ∀ γ, b γ ∈ B ∧ c γ ∈ L
  deg0 : Deg0 π b B
  deg2 : Deg2 b c B L
variable {h : MvPolynomial d ℂ} {S : Set (Tot G d e)} {Γ : Subgroup (Sp G)}
structure Wt1 (X : MPer h S Γ g r) (B : Submodule ℚ (Vr g r ℚ)) (y : Vr g r ℝ) : Prop where
  stab : Stab X.π B
  mem : ∀ γ, X.b γ ∈ B
  deg0 : Deg0 X.π X.b B
  inv : ∀ γ, spR ℝ (X.π γ) * y = y
  pt : ∀ p ∈ S, X.v p.2.1 - y ∈ sK ℝ B ∧ ∀ x ∈ sK ℝ B, SiegelComplexStructureOfCoords (X.pr p.2.1) * x ∈ sK ℝ B
def Tr (X Y : MPer h S Γ g r) (v₀ : Vr g r ℚ) : Prop := Y.toPer = X.toPer ∧ (∀ x, Y.v x = X.v x - qr v₀ ∧
    Y.s₁ x = X.s₁ x - (2 : ℝ)⁻¹ • bk (qr v₀) (X.v x) ∧ Y.s₂ x = X.s₂ x) ∧
  ∀ γ, Y.b γ = X.b γ + spR ℚ (X.π γ) * v₀ - v₀ ∧ Y.c γ = X.c γ + (2 : ℚ)⁻¹ • bk (X.b γ) (spR ℚ (X.π γ) * v₀) -
    (2 : ℚ)⁻¹ • bk v₀ (X.b γ + spR ℚ (X.π γ) * v₀)
structure Grd (X : MPer h S Γ g r) (𝔫 : Lie g) (B : Submodule ℚ (Vr g r ℚ)) (L : Sub r) : Prop where
  mon : IsMon ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
  tri : Tri 𝔫 B L
  gra : GrA X.π X.b X.c B L
  dif : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ sK ℝ B ∧ X.s₁ p.2.1 - X.s₁ q.2.1 ∈ sK ℝ L ∧
    X.s₂ p.2.1 - X.s₂ q.2.1 ∈ sK ℝ L
  nor : ∀ p ∈ S, (∀ x ∈ B, SiegelComplexStructureOfCoords (X.pr p.2.1) * qr x ∈ sK ℝ B ∧ bk (X.v p.2.1) (qr x) ∈ sK ℝ L) ∧
    ∀ a ∈ 𝔫, toR a * X.v p.2.1 ∈ sK ℝ B
end
def OnM (P : ∀ {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (Tot G d e)}
    {Γ : Subgroup (Sp G)}, MPer h S Γ g r → Prop) : Prop :=
  ∀ (G g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
    (Γ : Subgroup (Sp G)), IsCov h S Γ → IsConnected S → ∀ X : MPer h S Γ g r, P X

def RQ : Prop := ∀ (m n : Type) [Fintype m] [Fintype n],
  (∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), x ∈ sK ℝ K ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) ∧
  ∀ N : Submodule ℝ (Matrix m n ℝ), (∀ μ : Matrix m n ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    ∀ x ∈ N, ((qr (μ.map l))ᵀ * x).trace = 0) → ∃ K : Submodule ℚ (Matrix m n ℚ), sK ℝ K = N
def TRL : Prop := OnM fun X => ∀ v₀, ∃ Y, Tr X Y v₀
def CoversAndMonodromyDef46 : Prop := J1 → K3s → TRL
def SSV : Prop := OnM fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → ∃ P : Vr g r ℝ →ₗ[ℝ] Vr g r ℝ,
  (∀ x, P x ∈ sK ℝ K) ∧ (∀ x ∈ sK ℝ K, P x = x) ∧ (∀ γ x, P (spR ℝ (X.π γ) * x) = spR ℝ (X.π γ) * P x) ∧
    ∀ p ∈ S, ∀ x y, nrm2 (Hv (X.pr p.2.1)) (P x) y = nrm2 (Hv (X.pr p.2.1)) x (P y)
def CoversAndMonodromyDef39 : Prop := HV → HT → SS → SSV
def CoversAndMonodromyDef12 : Prop := OnM fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → (∀ γ, X.b γ ∈ K) →
  ∃ y : Vr g r ℝ, (∀ γ, spR ℝ (X.π γ) * y = y) ∧ ∀ p ∈ S, X.v p.2.1 - y ∈ sK ℝ K
def CoversAndMonodromyDef13 : Prop := U1 → J1 → J3 → J4 → CoversAndMonodromyDef23 → SQ → DZ → SSV → CoversAndMonodromyDef12
def COB : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* Sp g) (b : Γ → Vr g r ℚ) (K : Submodule ℚ (Vr g r ℚ)),
  Mean π → (∀ γ δ, b (γ * δ) = b γ + spR ℚ (π γ) * b δ) →
    (∀ μ : Vr g r ℚ →ₗ[ℚ] ℚ, (∀ x ∈ K, μ x = 0) → (fun γ => μ (b γ)) ∈ coef π) →
    ∃ v₀ : Vr g r ℚ, ∀ γ, b γ + spR ℚ (π γ) * v₀ - v₀ ∈ K
def D0 : Prop := OnM fun {_ g r _ _ _ _ _ S _} X =>
  (∀ μ : Vr g r ℚ, (fun γ => (μᵀ * X.b γ).trace) ∈ coef X.π →
    ∀ p ∈ S, ∀ q ∈ S, ((qr μ)ᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) ∧
  ∀ μ : Vr g r ℝ, (∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    (fun γ => ((μ.map l)ᵀ * X.b γ).trace) ∈ coef X.π
def D0_of : Prop := CO → CoversAndMonodromyDef25 → COB → TRL → CoversAndMonodromyDef12 → D0
def JST : Prop := OnM fun {_ _ _ _ _ _ _ _ S _} X =>
  ∀ x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1},
    (∀ γ, spR ℝ (X.π γ) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}) ∧
    ∀ p ∈ S, SiegelComplexStructureOfCoords (X.pr p.2.1) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}
def CoversAndMonodromyDef19 : Prop := DZ → SP2 → JST
def W1 : Prop := OnM fun X => ∃ v₀ Y B y, Tr X Y v₀ ∧ Wt1 Y B y
def W1_of : Prop := CoversAndMonodromyDef25 → RQ → COB → TRL → CoversAndMonodromyDef12 → D0 → JST → W1
def CoversAndMonodromyDef17 : Prop := OnM fun {_ g r _ _ _ _ _ S _} X => ∀ B, Stab X.π B → ∀ χ : Vr g r ℝ →ₗ[ℝ] ℝ,
  (∀ γ, ∀ x ∈ sK ℝ B, χ (spR ℝ (X.π γ) * x) = χ x) →
    ∃ C : ℝ, ∀ p ∈ S, ∀ x ∈ sK ℝ B, χ x ^ 2 ≤ C * nrm2 (Hv (X.pr p.2.1)) x x
def CoversAndMonodromyDef18 : Prop := J1 → SP2 → SSV → CoversAndMonodromyDef17
def HOL : Prop := OnM fun {_ g r _ _ _ _ _ S _} X => ∀ B y, Wt1 X B y → ∀ (l : Sq r ℝ →ₗ[ℝ] ℝ) (χ : Vr g r ℝ →ₗ[ℝ] ℝ),
  (∀ x ∈ sK ℝ B, ∀ x' ∈ sK ℝ B, l (bk x x') = 0) → (∀ γ, l (qr (X.c γ) + bk (qr (X.b γ)) y) = χ (qr (X.b γ))) →
    (∀ x ∈ sK ℝ B, χ x = 0) ∧ ∀ p ∈ S, ∀ q ∈ S, l (X.s₂ p.2.1 - X.s₂ q.2.1) = 0 ∧
      l (X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • bk (X.v p.2.1 - X.v q.2.1) y) = 0
def CoversAndMonodromyDef14 : Prop := U1 → J1 → J3 → K3s → CoversAndMonodromyDef23 → JUL → DZ → SP2 → CoversAndMonodromyDef17 → HOL
def W2 : Prop := OnM fun {_ _ _ _ _ _ _ _ S _} X => ∀ B y, Wt1 X B y →
  ∀ 𝔫, IsMon ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∃ v₁ Y L, Tr X Y v₁ ∧ Grd Y 𝔫 B L ∧ ∀ γ, spR ℚ (X.π γ) * v₁ = v₁
def W2_of : Prop := CoversAndMonodromyDef25 → SP2 → RQ → TRL → HOL → W2
def DEG : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* Sp g) (b : Γ → Vr g r ℚ) c B L, GrA π b c B L →
  ∀ (l : Γ → Sq r ℚ →ₗ[ℚ] ℚ) (q : Γ → Vr g r ℚ →ₗ[ℚ] Vr g r ℚ →ₗ[ℚ] ℚ) (μ : Γ → Vr g r ℚ →ₗ[ℚ] ℚ) (m : Γ → ℚ),
    (∀ A, (fun γ => l γ A) ∈ coef π) → (∀ x y, (fun γ => q γ x y) ∈ coef π) → (∀ x, (fun γ => μ γ x) ∈ coef π) →
    m ∈ coef π → (∀ γ, l γ (c γ) + q γ (b γ) (b γ) + μ γ (b γ) + m γ = 0) →
    ∀ γ, (∀ A ∈ L, l γ A = 0) ∧ (∀ x ∈ B, q γ x x = 0 ∧ μ γ x = 0) ∧ m γ = 0
def CoversAndMonodromyDef6 : Prop := CO → HOPF → DEG
def SPAN : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* Sp g) (b : Γ → Vr g r ℚ) c B L, GrA π b c B L →
  ∀ a, IsSymplecticLie a → Span2 π ℚ a → ∀ x ∈ B, ∀ A ∈ L, ∃ (s : Finset Γ) (t : Γ → ℚ), ∀ Y : Mat (g + r) ℚ, IsPar Y →
    el 0 a x A * Y - Y * el 0 a x A =
      ∑ γ ∈ s, t γ • (grp (spR ℚ (π γ)) (b γ) (c γ) * Y * (grp (spR ℚ (π γ)) (b γ) (c γ))⁻¹ - Y)
def CoversAndMonodromyDef38 : Prop := ML1 → ML2 → CO → DEG → SPAN

end HypothesesPart1.AS
