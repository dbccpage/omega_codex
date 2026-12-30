import Mathlib
import Gln.ZilberPink.UniversalFamily.CoversAndMonodromy.Monodromy
import Gln.ZilberPink.Siegel.AlgebraicityStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace HypothesesPart1.AS
open Matrix Complex Filter Topology Metric SiegelZilberPink SiegelZilberPink.AxSchanuelOnArc
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure MCov (h : MvPolynomial d ℂ) (S : Set (Tot (g + r) d e)) (Γ : Subgroup (Sp (g + r))) : Prop where
  cov : IsCov h S Γ
  conn : IsConnected S
  inP : ∀ γ ∈ Γ, InP γ
  mem : ∀ p ∈ S, sym p.2.1 ∈ mixed g r
  grow : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, ∀ i j, |(ss (sym (β u).2.1) i j).im| ≤ C * (1 + u.im)
def Taut {h : MvPolynomial d ℂ} {S : Set (Tot (g + r) d e)} {Γ : Subgroup (Sp (g + r))} (X : MPer h S Γ g r) : Prop :=
  (∀ x, X.pr x = upperTriangleCoords (tau (sym x)) ∧ X.v x = vv (sym x) ∧ X.s₁ x = (ss (sym x)).map re ∧ X.s₂ x = (ss (sym x)).map im) ∧
  ∀ γ : Γ, (X.π γ).1 = pur γ.1.1 ∧ toQ γ.1.1 = grp (spR ℚ (X.π γ)) (X.b γ) (X.c γ)
def AdS (Γ : Subgroup (Sp (g + r))) (A : Mat (g + r) ℚ) : Prop := ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → Sp (g + r)),
  (∀ i, γ i ∈ Γ) ∧ ∀ Y, IsPar Y → A * Y - Y * A = ∑ i, c i • (toQ (γ i).1 * Y * toQ (γ i)⁻¹.1 - Y)
structure MMon (B : Set (Pt (g + r))) (Γ : Subgroup (Sp (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g) : Prop where
  nor : ∀ T ∈ B, HypothesesPart1.Nor 𝔩 T ∧ B ⊆ HypothesesPart1.ws 𝔩 T ∧ Tight 𝔫 (tau T) ∧ ∀ T' ∈ B, tau T' ∈ SiegelZilberPink.ws 𝔫 (tau T)
  span : ∀ A ∈ 𝔩, AdS Γ A
  shape : ∃ (v₀ : Vr g r ℚ) (s₀ : Sq r ℚ) (B₁ : Submodule ℚ (Vr g r ℚ)) (L : Sub r), s₀.IsSymm ∧ Tri 𝔫 B₁ L ∧
    IsConjugateLieAlgebra (grp 1 v₀ s₀) (mk false 𝔫 B₁ L) 𝔩
  perf : ∀ a ∈ 𝔫, a ∈ commutatorSpan (𝔫 : Set (Mat g ℚ))
  stable : ∀ γ ∈ Γ, InP γ ∧ (∀ T ∈ B, act γ.1 T ∈ B) ∧ IsConjugateLieAlgebra (toQ (pur γ.1)) 𝔫 𝔫
  least : ∀ 𝔪 : Lie g, (∀ T ∈ B, ∀ T' ∈ B, cx (tau T') - cx (tau T) ∈ rs 𝔪) → 𝔫 ≤ 𝔪
def Cst {G : ℕ} (Γ : Subgroup (Sp G)) (𝒵 : Set (Mat G ℂ × ℂ)) : Prop :=
  ∀ (k : ℕ) (Φ : MvPolynomial (NN G × NN G) ℂ), Φ.IsHomogeneous (2 * k) →
    (∀ z ∈ 𝒵, ∀ γ ∈ Γ, MvPolynomial.eval (fun x => (z.1 * spR ℂ γ) x.1 x.2) Φ = MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ) →
    ∀ z ∈ 𝒵, MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ =
      z.2 ^ (2 * k) * MvPolynomial.eval (fun x => (1 : Mat G ℂ) x.1 x.2) Φ
def Dns {n : Type} (c : (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) : Prop := ∀ ψ : (d → ℂ) → ℂ, AnalyticAt ℂ ψ a →
  (∃ D ∈ 𝓝 a, Nash D ψ) → (∀ᶠ w in 𝓝 a, ∀ z, entrywiseDirectionalDeriv ℂ c w z = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def Fx (γ : Mat g ℂ) (𝔫 : Lie g) : Prop := (∀ z : Mat g ℚ, (∀ a ∈ 𝔫, z * a = a * z) → γ * HypothesesPart1.toC z = HypothesesPart1.toC z * γ) ∧
  ∀ a ∈ HypothesesPart1.cs 𝔫, γ * a * γ⁻¹ ∈ HypothesesPart1.cs 𝔫
def UpG (𝔫 : Lie g) (c : Mat (g + r) ℂ) : Prop := c ∈ symplecticGroup (Fin (g + r)) ℂ ∧
  (∀ j, c *ᵥ low ℂ g j = low ℂ g j ∨ c *ᵥ low ℂ g j = -low ℂ g j) ∧ Fx (pur c) 𝔫
def Up (𝔫 : Lie g) (A : Mat (g + r) ℂ) : Prop := ∃ a v S, IsSymplecticLie a ∧ S.IsSymm ∧ A = el 0 a v S ∧
  (∀ z : Mat g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * HypothesesPart1.toC z = HypothesesPart1.toC z * a) ∧ ∀ b ∈ HypothesesPart1.cs 𝔫, a * b - b * a ∈ HypothesesPart1.cs 𝔫
end

def MPa : Prop := ∀ (g r : ℕ) (x : SymmetricCoordinateSpace (g + r)), sym x ∈ mixed g r → AnalyticAt ℂ (fun y => upperTriangleCoords (tau (sym y))) x ∧
  MatrixAnalyticOnNhd ℝ (fun y => vv (sym y)) {x} ∧ MatrixAnalyticOnNhd ℝ (fun y => (ss (sym y)).map re) {x} ∧ MatrixAnalyticOnNhd ℝ (fun y => (ss (sym y)).map im) {x} ∧
  ∀ z, entrywiseDirectionalDeriv ℝ (fun y => vv (sym y)) x (I • z) = -(cx (tau (sym x)) * entrywiseDirectionalDeriv ℝ (fun y => vv (sym y)) x z) ∧
    entrywiseDirectionalDeriv ℝ (fun y => (ss (sym y)).map im) x (I • z) = entrywiseDirectionalDeriv ℝ (fun y => (ss (sym y)).map re) x z -
      (2 : ℝ)⁻¹ • bk (vv (sym x)) (entrywiseDirectionalDeriv ℝ (fun y => vv (sym y)) x z)
def MPa_of : Prop := U1 → U2 → MPa
def MPb : Prop := ∀ (g r : ℕ), ∀ T ∈ siegel (g + r),
  nrm2 (qf (tau T)) (vv T) (vv T) ≤ -((cx T).toBlocks₁₂).trace
def MPT : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot (g + r) d e)) Γ,
  MCov h S Γ → ∃ X : MPer h S Γ g r, Taut X
def CoversAndMonodromyDef29 : Prop := L2 → ML2 → ML3 → J2g → K3s → MPa → MPb → MPT
def CoversAndMonodromyDef27 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot (g + r) d e)) Γ,
  MCov h S Γ → ∃ 𝔩 𝔫, MMon ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫
def CoversAndMonodromyDef28 : Prop := L2 → LieTransportOfStructure → ML1 → ML2 → ML3 → ML4 → ML6 → ML7 → J2g → MonodromyAlgebraOfCovering → TightIdealNormalised → SP2 → CoversAndMonodromyDef34 → MPT → W1 → W2 →
  SPAN → CoversAndMonodromyDef27
def CoversAndMonodromyDef21 : Prop := ∀ (g r : ℕ) (B : Set (Pt (g + r))) Γ 𝔩 𝔫, MMon B Γ 𝔩 𝔫 → ∀ T ∈ B, ∀ 𝔩', B ⊆ HypothesesPart1.ws 𝔩' T → 𝔩 ≤ 𝔩'
def CoversAndMonodromyDef22 : Prop := L2 → L3 → LieTransportOfStructure → ML1 → ML2 → ML4 → ML6 → ML7 → CoversAndMonodromyDef21
def CoversAndMonodromyDef10 : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (T : Pt (g + r)),
  (∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot (g + r) d e)) Γ, MCov h S Γ →
    (∃ w0 σ, ContinuousAt σ w0 ∧ ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧ sym (σ w).1 ∈ HypothesesPart1.ws 𝔩 T) →
      ∀ q ∈ S, sym q.2.1 ∈ HypothesesPart1.ws 𝔩 T) ∧
  ∀ (α : ℂ → SymmetricCoordinateSpace (g + r)) (Δ : Set ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ α Δ → (∀ u ∈ Δ, sym (α u) ∈ mixed g r) →
    ∀ u ∈ Δ, (∀ᶠ t in 𝓝 u, sym (α t) ∈ HypothesesPart1.ws 𝔩 T) → ∀ t ∈ Δ, sym (α t) ∈ HypothesesPart1.ws 𝔩 T
def CoversAndMonodromyDef11 : Prop := J3 → C2c → ML4 → MPa → CoversAndMonodromyDef10
def TAN : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (α : ℂ → SymmetricCoordinateSpace (g + r)), AnalyticAt ℂ α 0 →
  (∀ᶠ t in 𝓝 0, sym (α t) ∈ HypothesesPart1.ws 𝔩 (sym (α 0))) → sym (deriv α 0) ∈ evs 𝔩 (sym (α 0))
def CoversAndMonodromyDef42 : Prop := J3 → ML4 → MPa → TAN
def FIX : Prop := ∀ (g r : ℕ) (B : Set (Pt (g + r))) Γ 𝔩 𝔫, MMon B Γ 𝔩 𝔫 → B.Nonempty → ∀ γ ∈ Γ,
  Cong 4 (pur γ.1) 1 ∨ Cong 4 (pur γ.1) (-1) → Fx (pur (spR ℂ γ)) 𝔫
def CoversAndMonodromyDef9 : Prop := L2 → L9 → LieTransportOfStructure → SiegelZilberPink.C2 → ML2 → ML3 → FIX
def UP1 : Prop := ∀ (G : ℕ) (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (S : Set (Tot G d (NN G × NN G))) Γ
  (Gt : SymmetricCoordinateSpace G → Mat G ℂ) (s : (d → ℂ) → SymmetricCoordinateSpace G) (gm : (d → ℂ) → Mat G ℂ) (a : d → ℂ), IsCov h S Γ → IsPreconnected S →
    (∀ p ∈ S, MatrixAnalyticOnNhd ℂ Gt {p.2.1} ∧ ∀ γ ∈ Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ Gt (actV γ p.2.1) = ε • (spR ℂ γ * Gt p.2.1)) →
    (∀ β, Lift h S β → ∀ i j, Expo (fun u => Gt (β u).2.1 i j) ∧ Expo fun u => (β u).2.2 (i, j)) →
    AnalyticAt ℂ s a → MatrixAnalyticOnNhd ℂ gm {a} → gm a = Gt (s a) → (gm a).det ≠ 0 →
    (∀ᶠ w in 𝓝 a, (w, s w, fun x : NN G × NN G => gm w x.1 x.2) ∈ S) → Dns (fun w => gm w * (Gt (s w))⁻¹) a →
    Cst Γ ((fun p : Tot G d (NN G × NN G) => ((of fun i j => p.2.2 (i, j)) * (Gt p.2.1).adjugate, (Gt p.2.1).det)) '' S)
def UP1_of : Prop := U1 → N0 → C2c → NashCoversAndMonodromyDef31 → UP1
def UP2 : Prop := ∀ (g r : ℕ) (Γ : Subgroup (Sp (g + r))) 𝒵 (𝔫 : Lie g) τ, Cst Γ 𝒵 → SiegelZilberPink.Nor 𝔫 τ →
  (∀ γ ∈ Γ, InP γ ∧ Fx (pur (spR ℂ γ)) 𝔫) → ∀ z ∈ 𝒵, z.2 ≠ 0 → UpG 𝔫 (z.2⁻¹ • z.1)
def UP2_of : Prop := L3 → L5 → ML2 → UP2
def UP3 : Prop := ∀ (g r : ℕ) (d : Type) [Fintype d] [DecidableEq d] (𝔫 : Lie g) (c : (d → ℂ) → Mat (g + r) ℂ) a,
  MatrixAnalyticOnNhd ℂ c {a} → c a = 1 → (∀ᶠ w in 𝓝 a, UpG 𝔫 (c w)) → ∀ A ∈ Submodule.span ℂ (Set.range fun i => om c i a), Up 𝔫 A
def UP3_of : Prop := U1 → U2 → ML1 → UP3
def SPL : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) τ (N : Submodule ℂ (Vr g r ℂ)) (x : Vr g r ℂ), SiegelZilberPink.Nor 𝔫 τ →
  (∀ a ∈ HypothesesPart1.cs 𝔫, a * x ∈ N ∧ ∀ y ∈ N, a * y ∈ N) → ∃ y, x - y ∈ N ∧ ∀ a ∈ HypothesesPart1.cs 𝔫, a * y = 0
def SPL_of : Prop := L1 → L5 → SPL
def ZET : Prop := ∀ (g : ℕ) (𝔫 : Lie g) τ (a : Mat g ℂ), SiegelZilberPink.Nor 𝔫 τ → IsSymplecticLie a →
  (∀ z : Mat g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * HypothesesPart1.toC z = HypothesesPart1.toC z * a) → (∀ b ∈ HypothesesPart1.cs 𝔫, a * b - b * a ∈ HypothesesPart1.cs 𝔫) →
    ∃ ζ, a - ζ ∈ HypothesesPart1.cs 𝔫 ∧ IsSymplecticLie ζ ∧ ζ * rc (cx τ) = rc (cx τ) * ζ ∧ (∀ b ∈ HypothesesPart1.cs 𝔫, ζ * b = b * ζ) ∧
      (∀ z, (∀ b ∈ HypothesesPart1.cs 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧ ∀ y, (∀ b ∈ HypothesesPart1.cs 𝔫, b *ᵥ y = 0) → ζ *ᵥ y = 0
def CoversAndMonodromyDef53 : Prop := L3 → L5 → ZET
def CoversAndMonodromyDef44 : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) (B : Submodule ℚ (Vr g r ℚ)) (L : Sub r) (T : Pt (g + r))
  (H : Submodule ℂ (Mat (g + r) ℂ)), Tri 𝔫 B L → HypothesesPart1.Nor (mk false 𝔫 B L) T → (∀ a ∈ 𝔫, a ∈ commutatorSpan (𝔫 : Set (Mat g ℚ))) →
    LieCl H → (∀ A ∈ H, Up 𝔫 A) → (∀ A ∈ mk false 𝔫 B L, ∀ (V : Submodule ℂ (Mat (g + r) ℂ)) t a v S, IsSymplecticLie a → S.IsSymm →
      (∀ x ∈ H, ∀ z ∈ V, x * z - z * x ∈ V) → (∀ x ∈ H, x * el t a v S - el t a v S * x ∈ V) →
      HypothesesPart1.toC A * el t a v S - el t a v S * HypothesesPart1.toC A ∈ V) →
    ∀ A ∈ mk false 𝔫 B L, ∃ x ∈ H, ev T (HypothesesPart1.toC A) = ev T x
def CoversAndMonodromyDef45 : Prop := ML1 → ML4 → ML7 → SPL → ZET → CoversAndMonodromyDef44
def TOP : Prop := ∀ (g r : ℕ) (B : Set (Pt (g + r))) Γ 𝔩 𝔫 (H : Submodule ℂ (Mat (g + r) ℂ)), MMon B Γ 𝔩 𝔫 →
  LieCl H → (∀ γ ∈ Γ, Mov H (AdR ℂ γ)) → (∀ A ∈ H, Up 𝔫 A) → ∀ T ∈ B, ∀ A ∈ 𝔩, ∃ x ∈ H, ev T (HypothesesPart1.toC A) = ev T x
def CoversAndMonodromyDef43 : Prop := ML1 → ML2 → ML4 → ML6 → CoversAndMonodromyDef44 → TOP

end HypothesesPart1.AS
