import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open CategoryTheory AlgebraicGeometry Matrix Polynomial GoodReductionJacobian
open ShtukaTheory.Abelian (Same Ordinary HomologyBasisIndex Qbar GalQ intMat Family IsPrimeOver IsFrob DeligneModule)
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange law homAsPoint h0 specAlong)
open VersalFamily (AV Fibre Univ Witness Framed OfType sp toAbelianScheme E)
open ComplexMultiplication (Mx Sep Tor cls act point Induces Carries Conj IsCM FrobLift Transport)
open SiegelFamily (Pts Frames)
open scoped Real

abbrev HomogeneousSquareMatrix (n : ℕ) (R : Type) := Matrix (Fin (n + 1)) (Fin (n + 1)) R

def IsRing (v : AbsoluteValue Qbar ℝ) (O : ValuationSubring Qbar) : Prop := ∀ a, a ∈ O ↔ v a ≤ 1

def IsType (v : AbsoluteValue Qbar ℝ) (e : Qbar →+* ℂ) (P : ℤ[X]) (j : ℝ[X]) : Prop :=
  P.map (Int.castRingHom ℝ) ∣ j ^ 2 + 1 ∧ ∀ a : Qbar, aeval a P = 0 → (aeval (e a) j = Complex.I ↔ v a < 1)

structure Rules {g n : ℕ} {R : Type} [CommRing R] (T : Tor g → HomogeneousSquareMatrix n R) : Prop where
  zero : T 0 = 1
  mul (c c') : 3 • c = 0 → 3 • c' = 0 → ∃ ω : R, ω ^ 6 = 1 ∧ T c * T c' = ω • T (c + c')
  comm (c) : 3 • c = 0 → c ≠ 0 → ∃ (c' : Tor g) (ω : R), 3 • c' = 0 ∧ ω ^ 2 + ω + 1 = 0 ∧ T c * T c' = ω • (T c' * T c)

def OrdinaryCMTypeExistence : Prop := ∀ p v P (e : Qbar →+* ℂ), IsPrimeOver p v → Ordinary p P → ∃ j, IsType v e P j

def ATorus : Prop := ∀ (g p : ℕ) (P : ℤ[X]) (j : ℝ[X]) v e (D : DeligneModule g p P j), Ordinary p P → IsPrimeOver p v → IsType v e P j →
  ∃ Ω : AppellHumbert₂.Period g, AppellHumbert₂.Principal Ω ∧ (∀ a, Ω (aeval (intMat ℝ D.F) j *ᵥ a) = Complex.I • Ω a) ∧
    ∀ a, ‖Ω a‖ ^ 2 = (aeval (intMat ℝ D.F) j *ᵥ a) ⬝ᵥ intMat ℝ D.ψ *ᵥ a

def DyeFixedQuadraticForm : Prop := ∀ (g p : ℕ) (F ψ : Mx g ℤ), Odd p → ψᵀ = -ψ → IsUnit ψ → Fᵀ * ψ * F = p • ψ →
  ∃ q : (HomologyBasisIndex g → ℤ) → ZMod 2, (∀ a b, q (a + b) = q a + q b + (a ⬝ᵥ ψ *ᵥ b : ℤ)) ∧ ∀ a, q (F *ᵥ a) = q a

def AOrbit : Prop := ∀ (e : Qbar →+* ℂ) (z : ℂ), {w | ∃ τ : ℂ →+* ℂ, τ.comp e = e ∧ τ z = w}.Countable → z ∈ Set.range e

def ThetaGroupResidueIrreducible : Prop := ∀ (g n : ℕ) (O : Type) [CommRing O] [IsLocalRing O] (T : Tor g → HomogeneousSquareMatrix n O) (P : Fin (n + 1) → O), n + 1 = 3 ^ g →
  IsUnit (3 : O) → Rules T → (∃ i, IsUnit (P i)) → ∃ c : Fin (n + 1) → Tor g, (∀ k, 3 • c k = 0) ∧ IsUnit (of fun i k => (T (c k) *ᵥ P) i)

def AResolvent : Prop := ∀ p v (O : ValuationSubring Qbar) (n m : ℕ) (w : ℕ → HomogeneousSquareMatrix n O), IsPrimeOver p v → IsRing v O → 0 < m → IsUnit (w 0) →
  w m = w 0 → ∃ B : HomogeneousSquareMatrix n O, IsUnit B ∧ ∀ (σ : GalQ) (γ : HomogeneousSquareMatrix n Qbar), IsFrob v p σ →
      (∀ l, γ * (w l).map (fun a => σ a) = (w (l + 1)).map (↑)) → γ * B.map (fun a => σ a) = B.map (↑)

def AbelianAdicRepresentationUnramified (ℓ : ℕ) [Fact ℓ.Prime] : Prop := ∀ (g p : ℕ) v (H : Subgroup GalQ) (ρ : H →* Mx g ℤ_[ℓ]), IsPrimeOver p v → p ≠ ℓ → IsOpen (H : Set GalQ) →
  (∀ σ σ', Commute (ρ σ) (ρ σ')) → (∀ j : ℕ, ∀ᶠ σ in nhds (1 : H), ∃ w, ρ σ = 1 + ℓ ^ j • w) → (∀ σ, ∃ w, ρ σ = 1 + ℓ ^ 2 • w) →
  ∀ σ : H, IsFrob v 1 σ → ρ σ = 1

def AInertia : Prop := ∀ p v (O : ValuationSubring Qbar) (K : IntermediateField ℚ Qbar), IsPrimeOver p v → IsRing v O → FiniteDimensional ℚ K →
  ∃ L : IntermediateField ℚ Qbar, K ≤ L ∧ (∀ σ ∈ L.fixingSubgroup, IsFrob v 1 σ) ∧ IsDiscreteValuationRing (O.comap (algebraMap L Qbar)) ∧
    HenselianLocalRing (O.comap (algebraMap L Qbar)) ∧ IsAlgClosed (IsLocalRing.ResidueField (O.comap (algebraMap L Qbar)))

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} (X : Family ℓ g)

def IsPt (z : Fin X.m → ℂ) (t : Tor g) (P : Fin (X.n + 1) → ℂ) : Prop := ∃ a, cls a = t ∧ Same P (point X z a)

structure Moves (z z' : Fin X.m → ℂ) (γ : HomogeneousSquareMatrix X.n ℂ) (b : HomologyBasisIndex g → ℝ) (s : Mx g ℤ) : Prop where
  unit : IsUnit s
  frame : IsUnit γ
  linear : ∃ L, Induces X z z' s L
  same (a) : Same (γ *ᵥ X.theta z (X.period z (a + b))) (X.theta z' (X.period z' (intMat ℝ s *ᵥ a)))

structure Heis (z : Fin X.m → ℂ) (ι : HomogeneousSquareMatrix X.n ℂ) (T : Tor g → HomogeneousSquareMatrix X.n ℂ) : Prop where
  neg (t P) : IsPt X z t P → IsPt X z (-t) (ι *ᵥ P)
  fix (P) : IsPt X z 0 P → ι *ᵥ P = P
  add (c t P) : 3 • c = 0 → IsPt X z t P → IsPt X z (t + c) (T c *ᵥ P)
  cube (c) : 3 • c = 0 → T c ^ 3 = 1
  symm (c) : 3 • c = 0 → ι * T c * ι * T c = 1

def Slide : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (h : K →+* ℂ) (x : Fin X.m → K) (γ : HomogeneousSquareMatrix X.n O)
  (P : Fin (X.n + 1) → K), X.IsPointOfBase x → (∀ i, x i ∈ O) → IsUnit γ → IsPt X (h ∘ x) 0 (h ∘ P) → ∃ x', X.IsPointOfBase x' ∧ (∀ i, x' i ∈ O) ∧
    (∀ τ : ℂ →+* ℂ, ∃ s, Moves X (τ ∘ h ∘ x) (τ ∘ h ∘ x') (γ.map fun a => τ (h a)) 0 s) ∧
    ∀ (τ τ' : ℂ →+* ℂ) s, Moves X (τ ∘ h ∘ x') (τ' ∘ h ∘ x') 1 0 s → τ ∘ h ∘ x' = τ' ∘ h ∘ x'

def Unram (v : AbsoluteValue Qbar ℝ) (x : Fin X.m → Qbar) : Prop := ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ (∀ i, x i ∈ K) ∧
  ∀ σ ∈ K.fixingSubgroup, IsFrob v 1 σ → X.gal σ x = 1

def GoodRed : Prop := ∀ p v x (e : Qbar →+* ℂ), IsPrimeOver p v → X.p₀ ≤ p → X.IsPointOfBase x → Unram X v x →
  ∃ x' γ s, X.IsPointOfBase x' ∧ (∀ i, v (x' i) ≤ 1) ∧ Moves X (e ∘ x) (e ∘ x') γ 0 s

def Shift : Prop := ∀ z γ b, X.IsPointOfBase z → IsUnit γ → ∃ z' s, X.IsPointOfBase z' ∧ Moves X z z' γ b s

def Member : Prop := ∀ Ω : AppellHumbert₂.Period g, AppellHumbert₂.Principal Ω →
  ∃ (z : Pts X) (T : Mx g ℤ) (L : E g ≃ₗᵢ[ℂ] E g), IsUnit T ∧ ∀ a, SiegelFamily.chg (X.period z) T a = L (Ω a)

variable {X} {p : ℕ} {P : ℤ[X]} {j : ℝ[X]}

structure Pre (Φ : Frames X 3) (D : DeligneModule g p P j) (z : Pts X) (f : Mx g ℤ) : Prop where
  unit : IsUnit f
  complex (a) : X.period z (intMat ℝ f *ᵥ aeval (intMat ℝ D.F) j *ᵥ a) = Complex.I • X.period z (intMat ℝ f *ᵥ a)
  length (a) : ‖X.period z (intMat ℝ f *ᵥ a)‖ ^ 2 = (aeval (intMat ℝ D.F) j *ᵥ a) ⬝ᵥ intMat ℝ D.ψ *ᵥ a
  symm (a) : (Φ.fr z).χ a ^ 2 = 1
  fixed (a) : (Φ.fr z).χ (f *ᵥ D.F *ᵥ a) = (Φ.fr z).χ (f *ᵥ a)

def PreQ (Φ : Frames X 3) (D : DeligneModule g p P j) (e : Qbar →+* ℂ) (x : Fin X.m → Qbar) (f : Mx g ℤ) : Prop :=
  X.IsPointOfBase x ∧ ∃ z : Pts X, z.1 = e ∘ x ∧ Pre Φ D z f

structure Lift (D : DeligneModule g p P j) (v : AbsoluteValue Qbar ℝ) (e : Qbar →+* ℂ) (x : Fin X.m → Qbar) (f : Mx g ℤ) : Prop where
  cm : IsCM X D e x f
  integral (i) : v (x i) ≤ 1
  frob (σ : GalQ) : IsFrob v p σ → σ ∘ x = x ∧ X.gal σ x * X.betti x e * intMat ℤ_[ℓ] f = X.betti x e * intMat ℤ_[ℓ] (f * D.F)
end

def All (q : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}, Frames X 3 → Prop) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ) (X : Family ℓ g) (Φ : Frames X 3), q Φ

def FMoves : Prop := All fun {_ _ _ X} Φ => ∀ (z z' : Pts X) γ b s, Moves X z z' γ b s →
  (∀ a, ‖X.period z' (intMat ℝ s *ᵥ a)‖ = ‖X.period z a‖) ∧
  (∀ a, (Φ.fr z').χ (s *ᵥ a) = (Φ.fr z).χ a * Complex.exp (6 * π * Complex.I * (inner ℂ (AppellHumbert₂.lat (X.period z) a) (X.period z b)).im)) ∧
  ∃ C : ℂ, C ≠ 0 ∧ ∀ a, (Φ.fr z').θ (X.period z' (intMat ℝ s *ᵥ a)) =
    (C * Complex.exp (-(3 * π * inner ℂ (X.period z b) (X.period z a)))) • γ *ᵥ (Φ.fr z).θ (X.period z (a + b))

def FConverse : Prop := All fun {_ _ g X} Φ => ∀ (z z' : Pts X) (s : Mx g ℤ) L, IsUnit s → Induces X z z' s L → (∀ w, ‖L w‖ = ‖w‖) →
  (∀ a, (Φ.fr z').χ (s *ᵥ a) = (Φ.fr z).χ a) → ∃ γ, Moves X z z' γ 0 s

structure Calc {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} (X : Family ℓ g) : Prop where
  ex (z t) : X.IsPointOfBase z → ∃ P, IsPt X z t P
  ne {z t P} : IsPt X z t P → P ≠ 0
  same {z t t' P P'} : X.IsPointOfBase z → IsPt X z t P → IsPt X z t' P' → (Same P P' ↔ t = t')
  smul {z t P} {c : ℂ} : IsPt X z t P → c ≠ 0 → IsPt X z t (c • P)
  span {z} (l : Fin (X.n + 1) → ℂ) : X.IsPointOfBase z → (∀ t P, IsPt X z t P → l ⬝ᵥ P = 0) → l = 0
  conj {z τ κ t P} : Carries X τ z κ → IsPt X z t P → IsPt X (τ ∘ z) (κ t) (τ ∘ P)
  moves {z z' γ s L} (b : HomologyBasisIndex g → ℚ) : X.IsPointOfBase z → X.IsPointOfBase z' → IsUnit s → IsUnit γ → Induces X z z' s L →
    (Moves X z z' γ (fun i => b i) s ↔ ∀ t P, IsPt X z (t + cls b) P → IsPt X z' (act s t) (γ *ᵥ P))
  comp {z z' z'' γ γ' s s'} : Moves X z z' γ 0 s → Moves X z' z'' γ' 0 s' → Moves X z z'' (γ' * γ) 0 (s' * s)
  inv {z z' γ s} : Moves X z z' γ 0 s → Moves X z' z γ⁻¹ 0 s⁻¹
  scale {z z' γ b s} {c : ℂ} : Moves X z z' γ b s → c ≠ 0 → Moves X z z' (c • γ) b s
  unique {z z' γ s s'} : X.IsPointOfBase z' → Moves X z z' γ 0 s → Moves X z z' γ 0 s' → s = s'
  heis_conj {z τ κ ι T} : X.IsPointOfBase z → Carries X τ z κ → Heis X z ι T → Heis X (τ ∘ z) (ι.map τ) fun c => (T (κ.symm c)).map τ
  heis_move {z z' γ s ι T} : X.IsPointOfBase z → X.IsPointOfBase z' → Moves X z z' γ 0 s → Heis X z ι T →
    Heis X z' (γ * ι * γ⁻¹) fun c => γ * T (act s⁻¹ c) * γ⁻¹

def TorsionPointCalculus : Prop := All fun {_ _ _ X} _ => Calc X

def SymmetricBundleHeisenbergGroup : Prop := All fun {_ _ g X} Φ => ∀ z : Pts X, ((∀ a, (Φ.fr z).χ a ^ 2 = 1) → ∃ ι T, Heis X z ι T ∧ Rules T) ∧
  ∀ ι T, Heis X z ι T → (∀ a, (Φ.fr z).χ a ^ 2 = 1) ∧ Rules T ∧
    (∀ (a : HomologyBasisIndex g → ℤ) P, IsPt X z (cls fun i => a i / 2) P → ι *ᵥ P = (Φ.fr z).χ a • P) ∧
    ∀ ι' T', Heis X z ι' T' → ι' = ι ∧ ∀ c, 3 • c = 0 → T' c = T c

def ShiftAndSlideOfConjugation : Prop := All fun {_ _ _ X} Φ => CanonicalThetaHeight.Slices Φ → Conj X → Shift X ∧ Slide X

def ForAllDeligneModules (q : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g} {p : ℕ} {P : ℤ[X]} {j : ℝ[X]}, Frames X 3 → DeligneModule g p P j →
    AbsoluteValue Qbar ℝ → (Qbar →+* ℂ) → Prop) : Prop :=
  All fun {ℓ _ g _} Φ => ∀ p P j (D : DeligneModule g p P j) v e, IsPrimeOver p v → 3 < p → p ≠ ℓ → Ordinary p P → IsType v e P j → q Φ D v e

def DeligneModuleMemberExistence : Prop := ForAllDeligneModules fun {_ _ _ X _ _ _} Φ D _ e => (Member X → Shift X → ∃ z f, Pre Φ D z f) ∧
  (∀ (z z' : Pts X) γ s f, Moves X z z' γ 0 s → Pre Φ D z f → Pre Φ D z' (s * f)) ∧ ∀ x f, PreQ Φ D e x f → IsCM X D e x f

def FAlgebraic : Prop := ForAllDeligneModules fun {_ _ _ X _ _ _} Φ D _ e => ∀ z f, Conj X → Slide X → Pre Φ D z f → ∃ x f', PreQ Φ D e x f'

def FUnram (ℓ : ℕ) [Fact ℓ.Prime] : Prop := ∀ (g p : ℕ) (X : Family ℓ g) P j (D : DeligneModule g p P j) e x f r w, Basic' X → Transport X → Sep P →
  IsCM X D e x f → IsPrimeOver r w → r ≠ ℓ → Unram X w x

def FIntegral : Prop := All fun {_ _ g X} Φ => ∀ (O : ValuationSubring Qbar) (x) (e : Qbar →+* ℂ) ι T,
  Conj X → CanonicalThetaHeight.Lin Φ → X.IsPointOfBase x → (∀ i, x i ∈ O) → Heis X (e ∘ x) ι T → ∃ (T₀ : Tor g → HomogeneousSquareMatrix X.n O) (P₀ : Fin (X.n + 1) → O), Rules T₀ ∧
    (∀ c, 3 • c = 0 → T c = (T₀ c).map fun a => e a) ∧ (∃ i, IsUnit (P₀ i)) ∧ IsPt X (e ∘ x) 0 fun i => e (P₀ i)

def DescentDatumMatrix : Prop := ForAllDeligneModules fun {ℓ _ g X p _ _} Φ D v e => ∀ x f (F₁ : Mx g ℤ) ι T P (σ : GalQ) (τ : ℂ →+* ℂ) κ, FrobLift ℓ X → PreQ Φ D e x f →
  (∀ i, v (x i) ≤ 1) → F₁ * f = f * D.F → Heis X (e ∘ x) ι T → IsPt X (e ∘ x) 0 P → IsFrob v p σ → (∀ a, τ (e a) = e (σ a)) →
  Carries X τ (e ∘ x) κ → ∃ γ u, Moves X (τ ∘ e ∘ x) (e ∘ x) γ 0 u ∧ γ *ᵥ (τ ∘ P) = P ∧
    (∀ c, 3 • c = 0 → γ * (T c).map τ = T (act F₁ c) * γ) ∧ ∀ (t) (m : ℕ), ¬ p ∣ m → m • t = 0 → act u (κ t) = act F₁ t

def FDescend : Prop := ForAllDeligneModules fun {ℓ _ _ X _ _ _} Φ D v e => ∀ x f, Conj X → CanonicalThetaHeight.Lin Φ → Slide X → FrobLift ℓ X → PreQ Φ D e x f →
  (∀ i, v (x i) ≤ 1) → ∃ x' f', Lift (X := X) D v e x' f'

def SCount : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Scheme.{0}) (f : G ⟶ Spec (.of k)) [IsSeparated f] [QuasiCompact f]
  [ConnectedSpace G] (L : RelativeGroupLaw k f) (g n : ℕ) [SmoothOfRelativeDimension g f], L.IsCommutative → (n : k) ≠ 0 → ¬ IsProper f →
  {x | L.nsmul (𝟙 _) n x = L.one (𝟙 _)}.encard * n ≤ n ^ (2 * g)

open MonObj in
def NeronOggShafarevichCriterion : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] (A : AV K) (g ℓ : ℕ), 1 < ℓ → IsUnit (ℓ : R) →
  SmoothOfRelativeDimension g A.X.hom → (∀ j : ℕ, Nat.card {y : A.Pt // y ^ ℓ ^ j = 1} = (ℓ ^ j) ^ (2 * g)) →
  ∃ (𝒜 : AbelianScheme R) (pr : A.X.left ⟶ 𝒜.X.left), IsBaseChange (algebraMap R K) 𝒜.X A.X pr ∧ SmoothOfRelativeDimension g 𝒜.X.hom

def Cube {k : Type} [Field k] (B : AV k) (𝓛 : B.X.left.Modules) : Prop := ∃ 𝓜 : B.X.left.Modules, Scheme.Modules.IsInvertible 𝓜 ∧
  Polarisation.KernelTrivial B.X.hom (law B.X) 𝓜 ∧ 0 < h0 B 𝓜 ∧ Nonempty (𝓛 ≅ 𝓜.tensorPow 3)

open MonObj in
def LineBundleRoots : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (B : AV k) (𝓛 : B.X.left.Modules), (6 : k) ≠ 0 → Scheme.Modules.IsInvertible 𝓛 →
  (∀ x : B.Pt, x ^ 3 = 1 → Nonempty ((Scheme.Modules.pullback (RiemannForm.translation B.X.hom (law B.X) (homAsPoint x))).obj 𝓛 ≅ 𝓛)) →
  (Polarisation.kernelPts B.X.hom (law B.X) 𝓛).Finite →
  ∃ 𝓜 : B.X.left.Modules, Scheme.Modules.IsInvertible 𝓜 ∧ Nonempty (𝓛 ≅ 𝓜.tensorPow 3)

def SExtend : Prop := ∀ (R Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field Ω] [IsAlgClosed Ω] (𝒜 : AbelianScheme R)
  (𝓛 : 𝒜.X.left.Modules) (g : ℕ) (φ : R →+* Ω) (F : Fibre 𝒜 φ), IsUnit (6 : R) → SmoothOfRelativeDimension g 𝒜.X.hom →
  Scheme.Modules.IsInvertible 𝓛 → Function.Injective φ → OfType F.B (F.pull 𝓛) g 3 →
  ∀ (k : Type) [Field k] [IsAlgClosed k] (ψ : R →+* k) (F' : Fibre 𝒜 ψ), Cube F'.B (F'.pull 𝓛)

def SFrame : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (𝒜 : AbelianScheme R) (𝓛 : 𝒜.X.left.Modules) (g N : ℕ),
  N + 1 = 3 ^ g → IsUnit (6 : R) → SmoothOfRelativeDimension g 𝒜.X.hom → Scheme.Modules.IsInvertible 𝓛 →
  (∀ (k : Type) [Field k] [IsAlgClosed k] (ψ : R →+* k) (F : Fibre 𝒜 ψ), Cube F.B (F.pull 𝓛)) →
  ∃ (Y : Framed g N R) (i : (toAbelianScheme Y).X ≅ 𝒜.X), VersalFamily.Good 3 Y ∧ IsMonHom i.hom ∧ Nonempty ((Scheme.Modules.pullback i.hom.left).obj 𝓛 ≅ Y.pol)

variable (ℓ : ℕ) [Fact ℓ.Prime]

def FibreIsomorphismFrameChange : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g : ℕ) (φ φ' : (W.U g).R →+* ℂ) (i : ((W.D g).fc φ).B.X ≅ ((W.D g).fc φ').B.X), IsMonHom i.hom →
  Nonempty ((Scheme.Modules.pullback i.hom.left).obj (((W.D g).fc φ').pull (W.U g).𝒜.pol) ≅ ((W.D g).fc φ).pull (W.U g).𝒜.pol) →
  ∃ γ s, Moves (W.family g) ((W.U g).co φ) ((W.U g).co φ') γ 0 s

def HGoodRed : Prop := ∀ (W : Witness ℓ 3) (g : ℕ), GoodRed (W.family g)

def CanonicalLiftExistence : Prop := ∀ (W : Witness ℓ 3) p v P (e : Qbar →+* ℂ), IsPrimeOver p v → Ordinary p P → ∃ j, IsType v e P j ∧ ∀ g, 0 < g →
  Basic' (W.family g) → (W.family g).p₀ ≤ p → ∀ D : DeligneModule g p P j, ∃ x f, (W.family g).IsLift D v e x f

theorem hLift_of (a : OrdinaryCMTypeExistence) (fr : SiegelFamily.SFrames) (ant : SiegelFamily.PrincipalTorusInLevelThreeFamily) (li : CanonicalThetaHeight.SiegelFamilyLinearity) (sl : CanonicalThetaHeight.SSlices) (sh : ShiftAndSlideOfConjugation) (pre : DeligneModuleMemberExistence)
    (alg : FAlgebraic) (un : FUnram ℓ) (de : FDescend) (gr : HGoodRed ℓ) (tr : ComplexMultiplication.FTransport ℓ) (cj : ComplexMultiplication.ComplexMultiplicationConjugate ℓ)
    (fl : ComplexMultiplication.HFrobLift ℓ) (cm : ComplexMultiplication.HConjugate ℓ) : CanonicalLiftExistence ℓ := by
  intro W p v P e hv o
  obtain ⟨j, hj⟩ := a p v P e hv o
  refine ⟨j, hj, fun g hg B le D => ?_⟩
  have le' : ℓ + 3 + 1 ≤ p := le
  obtain ⟨Φ, ⟨L⟩⟩ := fr ℓ g 3 _ _ _ (W.D g) (by norm_num) W.sign
  obtain ⟨S, S'⟩ := sh ℓ g _ Φ (sl ℓ g 3 _ _ _ _ Φ (W.versal g) L).some (cj 3 W g)
  have h3 : 3 < p := by omega
  have ne : p ≠ ℓ := by omega
  obtain ⟨ex, mv, is⟩ := pre ℓ g _ Φ p P j D v e hv h3 ne o hj
  obtain ⟨z, f, h⟩ := ex (ant ℓ g 3 _ _ _ _ Φ (W.versal g) L rfl) S
  obtain ⟨x, f, h⟩ := alg ℓ g _ Φ p P j D v e hv h3 ne o hj z f (cj 3 W g) S' h
  obtain ⟨y, γ, s, on, int, m⟩ := gr W g p v x e hv le h.1
    (un g p _ P j D e x f p v B ((tr g _ B).2.2 (cj 3 W g)) o.separable (is x f h) hv ne)
  obtain ⟨-, z, hz, h⟩ := h
  have on' : (W.family g).IsPointOfBase (e ∘ y) := fun q hq => by
    have := congrArg e.toRatAlgHom (on q hq)
    rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at this
    exact this
  obtain ⟨x, f, l⟩ := de ℓ g _ Φ p P j D v e hv h3 ne o hj y (s * f) (cj 3 W g) (li ℓ g 3 _ _ _ _ Φ (W.versal g) L) S' (fl 3 W g hg B)
    ⟨on, ⟨_, on'⟩, rfl, mv z ⟨_, on'⟩ γ s f (hz ▸ m) h⟩ int
  exact ⟨x, f, ComplexMultiplication.isLift_of l.cm (cm 3 W g p P j D e x f hg (by omega) B o.separable l.cm) l.integral l.frob⟩

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
