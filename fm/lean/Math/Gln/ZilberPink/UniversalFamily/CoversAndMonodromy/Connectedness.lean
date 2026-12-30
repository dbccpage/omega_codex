import Mathlib
import Gln.ZilberPink.UniversalFamily.CoversAndMonodromy.Topology
import Gln.ZilberPink.UniversalFamily.Hypotheses.Part01
import Gln.ZilberPink.Siegel.AxSchanuel.Statements.Part06
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace HypothesesPart1.AS
open Matrix Complex Filter Topology Metric SiegelZilberPink SiegelZilberPink.AxSchanuelOnArc
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {m : Type} [Fintype m]
def XL (U : Unif G m) (β : ℂ → SymmetricCoordinateSpace G) : Prop := AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ ∧ Set.MapsTo β UpperHalfPlaneSet₃ U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def Tame (U : Unif G m) (φ : SymmetricCoordinateSpace G → ℂ) : Prop := ∀ β, XL U β → Expo fun u => φ (β u)
def Zcl (U : Unif G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def Sep (U : Unif G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = actV γ v
structure MU (U : Unif (g + r) m) : Prop where
  inP : ∀ γ ∈ U.Γ, InP γ ∧ (Cong 4 (pur γ.1) 1 ∨ Cong 4 (pur γ.1) (-1))
  mem : ∀ v ∈ U.Ω, sym v ∈ mixed g r
  grow : ∃ C : ℝ, ∀ v ∈ U.Ω, ∀ i j, |(ss (sym v) i j).im| ≤ C * Real.log (2 + ‖U.x v‖)
  sep : Sep U
  conn : IsPreconnected U.Ω
structure Full (U : Unif G m) {v1 : SymmetricCoordinateSpace G} (C : Conn U v1) : Prop where
  all : C.W = U.Ω ∧ C.μ = 1
  sign : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.Gt (actV γ v) = ε • (spR ℂ γ * C.Gt v)
  tame : ∀ i j, Tame U fun v => C.Gt v i j
  crd : ∀ k i j, ∃ n, ∀ v ∈ U.Ω, C.B k v i j = U.x v n
def HX (g r : ℕ) : Set (SymmetricCoordinateSpace (g + r)) := {v | sym v ∈ mixed g r}
def MSz (v : SymmetricCoordinateSpace (g + r)) (X : ℝ) : Prop := SiegelZilberPink.AxSchanuelOnArc.IsSiegelSizeBounded (upperTriangleCoords (tau (sym v))) X ∧ (∀ p, ‖v p‖ ≤ X) ∧
  ∀ i j, Real.exp |(ss (sym v) i j).im| ≤ X
def ModX (F : SymmetricCoordinateSpace (g + r) → ℂ) : Prop := AnalyticOnNhd ℂ F (HX g r) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ HX g r, ∀ X : ℝ, 1 ≤ X → MSz v X → ‖F v‖ ≤ C * X ^ n
def Omx {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ) : Set A := {T ∈ X | ∏ k ∈ 𝒰, θ T k ≠ 0}
def xco {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (𝒰 : Finset κ) (T : A) (j : Option κ) : ℂ :=
  j.elim (θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k) (F.rat θ c₀ T)
def Big {M : ℕ} (𝒯 : Finset (Finset (LevelCharacteristic g M))) (𝒰 : Finset (Kx g r M)) : Prop :=
  (∃ T ∈ 𝒯, ∀ c ∈ T, (none, c) ∈ 𝒰) ∧ ∀ o, ∃ c, (o, c) ∈ 𝒰
def IsCo {M : ℕ} (U : Unif (g + r) (Option (Kx g r M))) (c₀ : Kx g r M) (𝒰 : Finset (Kx g r M)) : Prop :=
  U.Γ = stb g r M ∧ U.Ω = sym ⁻¹' Omx (mixed g r) (co M) 𝒰 ∧ U.x = fun v => xco (co M) c₀ 𝒰 (sym v)
structure Cht (g r M L : ℕ) (c₀ : Kx g r M) where
  n : ℕ
  U : Unif (g + r) (Fin n)
  v1 : SymmetricCoordinateSpace (g + r)
  C : Conn U v1
  P : Ideal (MvPolynomial (Fin n) ℂ)
  ι : Kx g r M → Fin n
  mu : MU U
  full : Full U C
  zcl : Zcl U P
  gam : U.Γ = stb g r L
  rat : ∀ v ∈ U.Ω, co M (sym v) c₀ ≠ 0 ∧ ∀ k, U.x v (ι k) = F.rat (co M) c₀ (sym v) k
  cf : ∀ p, ∃ k, C.f p = ι k
end

def ROOT : Prop := ∀ (G : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Unif G m) (Q : SeparableEquationSystem d (m ⊕ e))
  (S : Set (Tot G d e)) β, (∀ p ∈ S, Sol U Q p.1 p.2) → Lift Q.h S β →
    XL U (fun u => (β u).2.1) ∧ ∀ j, Expo fun u => (β u).2.2 j
def CoversAndMonodromyDef5 : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (f : (κ → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  AnalyticOnNhd ℂ f D → IsPreconnected {v ∈ D | f v ≠ 0}
def F6g : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ), ∀ c₀ ∈ 𝒰,
  (∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.fm θ, ∀ T ∈ X,
    (Φ T ≠ 0 ↔ T ∈ Omx X θ 𝒰 ∧ MvPolynomial.eval (xco θ c₀ 𝒰 T) f ≠ 0)) ∧
  ((∀ x : κ → ℂ, ∏ k ∈ 𝒰, x k ≠ 0 → (∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      (∀ T ∈ X, MvPolynomial.eval (θ T) P = 0) → MvPolynomial.eval x P = 0) → ∃ T ∈ X, Par (θ T) x) →
    ∀ W, F.Subvariety X (F.fm θ) W → (W ∩ Omx X θ 𝒰).Nonempty → ∃ P : Ideal (MvPolynomial (Option κ) ℂ), P.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P ⊆ xco θ c₀ 𝒰 '' Omx X θ 𝒰 ∧
      ∀ T ∈ Omx X θ 𝒰, (xco θ c₀ 𝒰 T ∈ MvPolynomial.zeroLocus ℂ P ↔ T ∈ W))
def MX : Prop := ∀ g r : ℕ, IsOpen (HX g r) ∧ Convex ℝ (HX g r) ∧ ∃ 𝓗 : Subalgebra ℂ (SymmetricCoordinateSpace (g + r) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ ModX F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧
    (∀ M k, (fun v => co M (sym v) k) ∈ 𝓗) ∧ ∀ F : SymmetricCoordinateSpace g → ℂ, IsHolomorphicModerateGrowth F → (fun v => F (upperTriangleCoords (tau (sym v)))) ∈ 𝓗
def CoversAndMonodromyDef30 : Prop := J3 → HypothesesPart1.B1 → MX
def UM : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → (∀ c₀, ∀ v ∈ HX g r, co M (sym v) c₀ ≠ 0 → ∃ f : UpperTriangleIndex (g + r) → Kx g r M,
    Function.Injective (fderiv ℂ (fun y p => F.rat (co M) c₀ (sym y) (f p)) v)) ∧
  ∀ 𝒰, Big 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : Unif (g + r) (Option (Kx g r M)), IsCo U c₀ 𝒰 ∧ MU U ∧ (U.Ω.Nonempty → ∃ P, Zcl U P)
def CoversAndMonodromyDef50 : Prop := L2 → ML2 → ML3 → ML4 → ML5 → J2g → MB → CL → CoversAndMonodromyDef5 → F6g → MX → UM
def NLB : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∃ (C : ℝ) (n : ℕ), ∀ v ∈ HS g, ∀ X : ℝ, 1 ≤ X → SiegelZilberPink.AxSchanuelOnArc.IsSiegelSizeBounded v X →
  ‖thetaNull₂ M (sym v)‖⁻¹ ≤ C * X ^ n
def CoversAndMonodromyDef33 : Prop := SiegelZilberPink.A2 → J2 → J2g → NLB
def TAM : Prop := ∀ (g r : ℕ) (m : Type) [Fintype m] (U : Unif (g + r) m), MU U → ∀ β, XL U β →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → MSz (β u) (C * Real.exp (C * u.im))
def CoversAndMonodromyDef41 : Prop := ML3 → K3s → TAM
def CoversAndMonodromyDef1 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : Unif G m) P (f : UpperTriangleIndex G → m), Zcl U P → IsPreconnected U.Ω →
  (∀ j, AlgOn U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) ∧
  ∀ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ φ, AnalyticOnNhd ℂ φ U.Ω →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (actV γ v) = φ v) → Tame U φ → AlgOn U.Ω (fun v p => U.x v (f p)) φ
def CoversAndMonodromyDef2 : Prop := N3a → N3b → C0i → SiegelZilberPink.AxSchanuelOnArc.C1 → F1 → F2 → F3 → ROOT → NashCoversAndMonodromyDef31 → CoversAndMonodromyDef1
def M7m : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ 𝒰, Big 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∀ U : Unif (g + r) (Option (Kx g r M)),
  IsCo U c₀ 𝒰 → MU U → ∃ 𝓜 : Subalgebra ℂ (SymmetricCoordinateSpace (g + r) → ℂ), (∀ F, ModX F → F ∈ 𝓜) ∧
    (∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜) ∧ (∀ φ ∈ 𝓜, Tame U φ ∧ IsPreconnected {v ∈ U.Ω | φ v ≠ 0}) ∧
    ∀ P (f : UpperTriangleIndex (g + r) → Kx g r M), Zcl U P → (∃ v1 ∈ U.Ω, Function.Injective
      (fderiv ℂ (fun y p => U.x y (some (f p))) v1)) → DifferentialFunctionAlgebra U (fun p => some (f p)) 𝓜
def M7m_of : Prop := HypothesesPart1.B1 → CoversAndMonodromyDef5 → MX → NLB → TAM → CoversAndMonodromyDef1 → M7m
def M1e : Prop := ∀ g M, 0 < M → 2 ∣ M → (∀ v ∈ HS g, ∃ y : Fin g → LevelCharacteristic g M,
    (of fun j a => thetaFirstMoment (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0) ∧
  ∀ (γ : Sp g) (ε : ℤ), ε = 1 ∨ ε = -1 → Cong (2 * M ^ 2) γ.1 (ε • 1) → ∀ v ∈ HS g, ∀ c₀ c : LevelCharacteristic g M,
    thetaNull₂ M (sym v) c₀ • thetaFirstMoment (sym (actV γ v)) (fun i => ((c i : ℕ) : ℂ) / M) =
      (ε * thetaNull₂ M (sym (actV γ v)) c₀) • (den γ.1 (sym v) *ᵥ thetaFirstMoment (sym v) fun i => ((c i : ℕ) : ℂ) / M)
def M1e_of : Prop := FIB → M0b → M1a → M1b → M1e
def Wm {g r : ℕ} (M : ℕ) (c₀ : LevelCharacteristic g M) (y : Fin g → LevelCharacteristic g M) (c : Fin r → LevelCharacteristic g M) (v : SymmetricCoordinateSpace (g + r)) : Pt (g + r) :=
  of fun a => Fin.addCases
    (fun b => Fin.addCases (fun j => thetaFirstMoment (tau (sym v)) (fun i => ((y b i : ℕ) : ℂ) / M) j / thetaNull₂ M (tau (sym v)) c₀)
      (fun _ => 0) a)
    fun i => fderiv ℂ (fun x => F.rat (co M) (none, c₀) (sym x) (some ⟨(i, i), le_rfl⟩, c i)) v
      (upperTriangleCoords (single a (Fin.natAdd g i) 1 + single (Fin.natAdd g i) a 1))
def WM : Prop := ∀ g r M L c 𝒯, Good g L c 𝒯 → 0 < M → 2 ∣ M → M ^ 2 ∣ L → ∀ c₀ y (k : Fin r → LevelCharacteristic g M),
  (∀ γ ∈ stb g r L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ HX g r, thetaNull₂ M (tau (sym v)) c₀ ≠ 0 →
    Wm M c₀ y k (actV γ v) = ε • (den γ.1 (sym v) * Wm M c₀ y k v)) ∧
  (∀ v ∈ HX g r, thetaNull₂ M (tau (sym v)) c₀ ≠ 0 → (∀ i, co M (sym v) (some ⟨(i, i), le_rfl⟩, k i) ≠ 0) →
    (of fun j a => thetaFirstMoment (tau (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 → (Wm M c₀ y k v).det ≠ 0) ∧
  ∃ n, 0 < n ∧ ∀ γ ∈ stb g r L, ∀ v ∈ HX g r,
    thetaNull₂ M (tau (sym (actV γ v))) c₀ ^ (2 * n) = (den γ.1 (sym v)).det ^ n * thetaNull₂ M (tau (sym v)) c₀ ^ (2 * n)
def CoversAndMonodromyDef51 : Prop := L2 → ML2 → ML3 → J2g → M6a → HypothesesPart1.B1 → MB → MX → M1e → WM
def M6d : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : Unif G m) (f : UpperTriangleIndex G → m) 𝓜, DifferentialFunctionAlgebra U f 𝓜 →
  ∀ (W : SymmetricCoordinateSpace G → Pt G) (ι : SymmetricCoordinateSpace G → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (actV γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (actV γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ δ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ (actV γ v) = δ v) ∧ (∀ v ∈ U.Ω, (W v).det ≠ 0 → ι v ≠ 0 →
      Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → δ v ≠ 0) ∧
      ∀ v1 ∈ U.Ω, δ v1 ≠ 0 → ∃ C : Conn U v1, C.f = f ∧ C.μ = 1 ∧ C.W = {v ∈ U.Ω | δ v ≠ 0} ∧
        (∀ i j, (fun v => C.Gt v i j) ∈ 𝓜) ∧ ∀ γ ∈ U.Γ, (∀ v ∈ C.W, ∀ k, C.B k (actV γ v) = C.B k v) ∧
          ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.Gt (actV γ v) = ε • (spR ℂ γ * C.Gt v)
def M6d_of : Prop := J2g → M6a → N0 → M6d
def CoversAndMonodromyDef47 : Prop := ∀ (G : ℕ) (m κ : Type) [Fintype m] [Fintype κ] (U : Unif G m) (δ : SymmetricCoordinateSpace G → ℂ) (ψ : SymmetricCoordinateSpace G → κ → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → AnalyticOnNhd ℂ ψ {v ∈ U.Ω | δ v ≠ 0} →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ v ≠ 0 → δ (actV γ v) = δ v ∧ ψ (actV γ v) = ψ v) →
    ∃ U' : Unif G (m ⊕ Option κ), U'.Γ = U.Γ ∧ U'.Ω = {v ∈ U.Ω | δ v ≠ 0} ∧
      U'.x = fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
def OSG : Prop := ∀ (κ : Type) [Fintype κ] (f : (κ → ℂ) → ℂ) (D : Set (κ → ℂ)), IsOpen D → DifferentiableOn ℂ f D →
  AnalyticOnNhd ℂ f D
def CoversAndMonodromyDef48 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : Unif G m) v1 (C : Conn U v1) (δ : SymmetricCoordinateSpace G → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → C.W = {v ∈ U.Ω | δ v ≠ 0} → AlgOn C.W (fun v p => U.x v (C.f p)) δ →
    (∀ γ ∈ U.Γ, ∀ v ∈ C.W, δ (actV γ v) = δ v ∧ ∀ k, C.B k (actV γ v) = C.B k v) →
    ∃ (n : ℕ) (U' : Unif G (Fin n)) (C' : Conn U' v1) (ι : m → Fin n), U'.Γ = U.Γ ∧ U'.Ω = C.W ∧ C'.W = C.W ∧
      C'.μ = C.μ ∧ C'.Gt = C.Gt ∧ C'.f = ι ∘ C.f ∧ (∀ v j, U'.x v (ι j) = U.x v j) ∧
      ∀ k i j, ∃ l, ∀ v, C'.B k v i j = U'.x v l
def CoversAndMonodromyDef49 : Prop := N0 → CoversAndMonodromyDef47 → CoversAndMonodromyDef48
def ZCL : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : Unif G m) (f : UpperTriangleIndex G → m), IsPreconnected U.Ω →
  (∃ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) →
    (∀ j, AlgOn U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) → ∃ P, Zcl U P
def CoversAndMonodromyDef52 : Prop := ImmersedSubsetFillsVariety → C0i → F2 → ZCL
def CoversAndMonodromyDef3 : Prop := ∀ g, Lev fun M => ∀ r (c₀ : Kx g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (Cht g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ HX g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω
def CoversAndMonodromyDef4 : Prop := GOOD → HypothesesPart1.B1 → MB → M0c → MX → UM → M7m → M1e → WM → M6d → CoversAndMonodromyDef48 → ZCL → CoversAndMonodromyDef3

end HypothesesPart1.AS
