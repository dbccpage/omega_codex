import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.LocalisedLattice
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.CountingDivisibility
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated SH IsProEt)
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
open UniformisedCompactification (Cor CorrespondenceBaseChange₃ Contr IsRingBaseChange IsAct invariantSubring₂ IsAffineBasicOpenCover ForAllCorrespondenceData LocalSectionFamily₂ IsRat sectionsStructureHom FibreCompactificationProperty Cpt)
structure CovOf {Y Z : SmallScheme₂} (π : Y ⟶ Z) (U₀ : Z.Opens) : Prop where
  et : Etale π
  rng : π ⁻¹ᵁ U₀ = ⊤
  fin : IsFinite (π ∣_ U₀)
def CoverCompatibleWithCorrespondence {l : ℕ} {R κ : Type} [CommRing R] [CommRing κ] {X Z Y : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} (c : Cor l f ω)
    (ρ : R →+* κ) (h : Z ⟶ Sp κ) (a : Z ⟶ X) (π : Y ⟶ Z) : Prop :=
  ∀ y : CorrespondenceBaseChange₃ c ρ h a, ∃ (P : SmallScheme₂) (e : P ⟶ y.Y) (ψ₁ ψ₂ : P ⟶ Y), IsPullback ψ₁ e π y.q₁ ∧ IsPullback ψ₂ e π y.q₂ ∧
    ∀ δ ∈ c.Δ', ∀ τ : P ⟶ P, τ ≫ e = e ≫ y.σ δ → τ ≫ ψ₁ = ψ₁ → τ ≫ ψ₂ = ψ₂
def VanCov (l n : ℕ) {Y Z : SmallScheme₂} (π : Y ⟶ Z) (U₀ : Z.Opens) : Prop :=
  ∃ (Z' : SmallScheme₂) (ν : Z' ⟶ Z) (i : Y ⟶ Z'), IsFinite ν ∧ IsOpenImmersion i ∧ i ≫ ν = π ∧
    Set.range i = ν ⁻¹' (U₀ : Set Z) ∧ ∀ (Λ : Type) [Field Λ] [EtaleCohomologyTheory.Coef Λ l 1] ⦃J : EtaleCohomologyTheory.D Λ Z'⦄
      (ι : EtaleCohomologyTheory.DerivedArrowOver (𝟙 Z') 0 (EtaleCohomologyTheory.done Λ Z') J), EtaleCohomologyTheory.IsSub (Set.range i)ᶜ ι → ∀ b : ℤ, b < n → Subsingleton (EtaleCohomologyTheory.EtaleHypercohomology J b)
def AssembleY : Prop := ∀ (l n : ℕ) (R : Type) [CommRing R] (X : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp R)
  [SmoothOfRelativeDimension n f] (ω : Coc X) (𝒞 : Type) (c : 𝒞 → Cor l f ω) (κ : Type) [Field κ] [IsAlgClosed κ]
  (ρ : R →+* κ) (Z : SmallScheme₂) (h : Z ⟶ Sp κ) (a : Z ⟶ X), (l : κ) ≠ 0 → IsPullback a h f (specMapOfRingHom₂ ρ) → FibreCompactificationProperty c ρ h a →
  ∀ (m : ℕ) (s : LocalSectionFamily₂ ω a), 0 < m → ω.Sec a m s → (∀ x, (c x).Compat h a m s) →
  ∀ (Y : SmallScheme₂) (π : Y ⟶ Z), CovOf π (ω.nz a s) → (∀ x, CoverCompatibleWithCorrespondence (c x) ρ h a π) → VanCov l n π (ω.nz a s)
section rings
variable {A D T E : Type} [CommRing A] [CommRing D] [CommRing T] [CommRing E]
def IsPushoutAwayFrom (π : A →+* D) (u : A →+* T) (e : T →+* E) (d : D →+* E) (g : A) : Prop :=
  d.comp π = e.comp u ∧ ∀ (E₂ : Type) [CommRing E₂] (e₂ : T →+* E₂) (d₂ : D →+* E₂), IsRingBaseChange u π e₂ d₂ →
    ∀ θ : E₂ →+* E, θ.comp e₂ = e → θ.comp d₂ = d →
      (∀ y, ∃ (N : ℕ) (x : E₂), θ x = e (u g) ^ N * y) ∧ ∀ x, θ x = 0 → ∃ N : ℕ, e₂ (u g) ^ N * x = 0
def HasCocartesianLift (π : A →+* D) (G : Finset A) (u₁ u₂ : A →+* T) : Prop :=
  ∃ (E : Type) (_ : CommRing E) (e : T →+* E) (d₁ d₂ : D →+* E), IsRingBaseChange u₁ π e d₁ ∧ d₂.comp π = e.comp u₂ ∧
    ∀ g ∈ G, IsPushoutAwayFrom π u₂ e d₂ g
def IsSeparatedForCover (π : A →+* D) (G : Finset A) : Prop := ∀ y : D, (∀ g ∈ G, ∃ N : ℕ, π g ^ N * y = 0) → y = 0
def HasFractionGluing (π : A →+* D) (G : Finset A) : Prop := ∀ (N : ℕ) (y : A → D),
  (∀ g ∈ G, ∀ g' ∈ G, ∃ M : ℕ, (π g * π g') ^ M * (π g' ^ N * y g - π g ^ N * y g') = 0) →
  ∃ x : D, ∀ g ∈ G, ∃ M : ℕ, π g ^ M * (π g ^ N * x - y g) = 0
def icl (π : A →+* D) : Subring D := letI := π.toAlgebra; (integralClosure A D).toSubring
def toIntegralClosure₂ (π : A →+* D) : A →+* icl π := π.codRestrict _ fun a => by
  let _ := π.toAlgebra
  exact (integralClosure A D).algebraMap_mem a
end rings
def HypCoreL (l : ℕ) {κ A D : Type} [Field κ] [CommRing A] [CommRing D] (π : A →+* D) (G : Finset A) (I : Ideal A)
    (h : A) (χ : A →+* κ) : Prop :=
  ∃ (a₁ a₂ : A) (B : Type) (_ : CommRing B) (p₂ : A →+* B) (b : B) (p₁ : A →+* Localization.Away b)
    (z : Localization.Away b →+* κ) (Γ : Type) (_ : Group Γ) (_ : Finite Γ) (C : SmallScheme₂) (q : C ⟶ Sp B) (σ : Γ → (C ⟶ C)),
    HasCocartesianLift π G p₁ ((algebraMap B (Localization.Away b)).comp p₂) ∧
    a₁ ∈ I ∧ a₂ ∈ I ∧ IsSMulRegular A a₁ ∧ IsSMulRegular (A ⧸ Ideal.span {a₁}) a₂ ∧
    p₂.Finite ∧ p₁.Etale ∧ z.comp p₁ = (z.comp (algebraMap B _)).comp p₂ ∧ z.comp p₁ = χ ∧
    (∀ a ∈ I, EtaleDuality.IsIntegralOverIdealPow (I.map p₁) 2 (algebraMap B _ (p₂ a))) ∧
    I.map p₁ ≤ (I.map ((algebraMap B (Localization.Away b)).comp p₂)).radical ∧
    Associated (algebraMap B _ (p₂ h)) (p₁ h) ∧ ¬ l ∣ Nat.card Γ ∧
    Set.range q = (PrimeSpectrum.zeroLocus (I.map p₂))ᶜ ∧ (∀ γ, σ γ ≫ q ≫ specMapOfRingHom₂ p₂ = q ≫ specMapOfRingHom₂ p₂) ∧
    σ 1 = 𝟙 C ∧ (∀ γ γ', σ (γ * γ') = σ γ' ≫ σ γ) ∧
    (∀ (y : GPt C) (y' : Sp y.Ω ⟶ C), y' ≫ q ≫ specMapOfRingHom₂ p₂ = y.x ≫ q ≫ specMapOfRingHom₂ p₂ → ∃! γ, y.x ≫ σ γ = y') ∧
    ∀ W : (Sp A).Opens, (W : Set (Sp A)) = (PrimeSpectrum.zeroLocus I)ᶜ →
      Etale (specMapOfRingHom₂ p₂ ∣_ W) ∧ Etale ((q ≫ specMapOfRingHom₂ p₂) ∣_ W) ∧ IsFinite ((q ≫ specMapOfRingHom₂ p₂) ∣_ W)
structure HenselianContraction (l : ℕ) {R : Type} [CommRing R] (J : Ideal R) (h : R) (φ : R →+* R) : Prop where
  int : ∀ a ∈ J, EtaleDuality.IsIntegralOverIdealPow J 2 (φ a)
  rad : J ≤ (J.map φ).radical
  ass : Associated (φ h) h
  etp : EtaleDuality.EtP l (specMapOfRingHom₂ φ) (PrimeSpectrum.zeroLocus (J : Set R))ᶜ
  cst : ∀ y y' : GPt (Sp R), y.pt ∈ (PrimeSpectrum.zeroLocus (J : Set R))ᶜ → y'.pt ∈ (PrimeSpectrum.zeroLocus (J : Set R))ᶜ →
    Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ φ = y.x} = Nat.card {z : Sp y'.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ φ = y'.x}
def HenselianRingHypothesis (l : ℕ) {κ A : Type} [Field κ] [CommRing A] (I : Ideal A) (h : A) (χ : A →+* κ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : SH R) (s : A →+* R) (φ : R →+* R) (r : IsLocalRing.ResidueField R →+* κ),
    IsProEt (specMapOfRingHom₂ s) ∧ (r.comp (IsLocalRing.residue R)).comp s = χ ∧ HenselianContraction l (I.map s) (s h) φ
def LiftDescendsToInvariants : Prop := ∀ (Δ A D T C F : Type) [Group Δ] [Finite Δ] [CommRing A] [CommRing D] [CommRing T] [CommRing C]
  [CommRing F] (H : Subgroup Δ) (aC : Δ → C →+* C) (aF : Δ → F →+* F) (π : A →+* D) (G : Finset A) (p₁ p₂ : A →+* T)
  (ι : T →+* C) (c : C →+* F) (f₁ f₂ : D →+* F), Function.Injective ι → ι.range = invariantSubring₂ H aC →
  (∀ δ ∈ H, (aF δ).comp c = c.comp (aC δ) ∧ (aF δ).comp f₁ = f₁ ∧ (aF δ).comp f₂ = f₂) → p₁.Flat →
  (∀ g ∈ G, (Localization.awayMap π g).Flat) → IsSeparatedForCover π G → HasFractionGluing π G → IsSeparatedForCover (c.comp (ι.comp p₁)) G →
  f₁.comp π = c.comp (ι.comp p₁) → f₂.comp π = c.comp (ι.comp p₂) →
  (∀ g ∈ G, IsPushoutAwayFrom π (ι.comp p₁) c f₁ g ∧ IsPushoutAwayFrom π (ι.comp p₂) c f₂ g) → HasCocartesianLift π G p₁ p₂
def LiftPassesToIntegralClosure : Prop := ∀ (A D T : Type) [CommRing A] [CommRing D] [CommRing T] (π : A →+* D) (G : Finset A)
  (u₁ u₂ : A →+* T), u₁.Etale → (∀ g ∈ G, (Localization.awayMap u₂ g).Etale) → HasCocartesianLift π G u₁ u₂ → HasCocartesianLift (toIntegralClosure₂ π) G u₁ u₂
def RBase : Prop := ∀ (A D T T' : Type) [CommRing A] [CommRing D] [CommRing T] [CommRing T'] (π : A →+* D)
  (G : Finset A) (u₁ u₂ : A →+* T) (t : T →+* T'), HasCocartesianLift π G u₁ u₂ → HasCocartesianLift π G (t.comp u₁) (t.comp u₂)
def ContractionIterates : Prop := ∀ (l : ℕ) (R : Type) [CommRing R] (J : Ideal R) (h : R) (φ : R →+* R), l.Prime → HenselianContraction l J h φ →
  ∀ m : ℕ, 0 < m → HenselianContraction l J h (φ ^ m)
def ContractionLiftsToLocalFactor : Prop := ∀ (l : ℕ) (κ A D R : Type) [Field κ] [IsAlgClosed κ] [CommRing A] [CommRing D] [CommRing R] [SH R]
  (π : A →+* D) (G : Finset A) (h : A) (s : A →+* R) (φ : R →+* R) (r : IsLocalRing.ResidueField R →+* κ)
  (χ' : D →+* κ), l.Prime → π.Finite → IsProEt (specMapOfRingHom₂ s) → χ'.comp π = (r.comp (IsLocalRing.residue R)).comp s →
  HenselianContraction l ((Ideal.span (G : Set A)).map s) (s h) φ → HasCocartesianLift π G s (φ.comp s) →
  HenselianRingHypothesis l ((Ideal.span (G : Set A)).map π) (π h) χ'
def KzL : Prop := ∀ (l : ℕ) (κ A D : Type) [Field κ] [IsAlgClosed κ] [CommRing A] [CommRing D] (π : A →+* D)
  (G : Finset A) (h : A) (χ : A →+* κ) (χ' : icl π →+* κ), l.Prime → (toIntegralClosure₂ π).Finite → χ'.comp (toIntegralClosure₂ π) = χ →
  HypCoreL l π G (Ideal.span (G : Set A)) h χ → HenselianRingHypothesis l ((Ideal.span (G : Set A)).map (toIntegralClosure₂ π)) (toIntegralClosure₂ π h) χ'
def LocalisedInvariantsComparison : Prop := ∀ (Δ A E₁ E₂ C κ : Type) [Group Δ] [Finite Δ] [CommRing A] [CommRing E₁] [CommRing E₂]
  [CommRing C] [Field κ] (H : Subgroup Δ) (a₁ : Δ → E₁ →+* E₁) (a₂ : Δ → E₂ →+* E₂) (aC : Δ → C →+* C)
  (p₁ : A →+* E₁) (p₂ : A →+* E₂) (p₂' : A →+* invariantSubring₂ H a₂) [Algebra E₁ C] [Algebra E₂ C] (b₁ : E₁) (b₂ : E₂)
  [IsLocalization.Away b₁ C] [IsLocalization.Away b₂ C] (d : C →+* κ) (I : Ideal A) (η : A) (β u : C)
  (k : κ →+* A), ((d.comp (algebraMap E₁ C)).comp p₁).comp k = RingHom.id κ → IsAct ⊤ a₁ → IsAct H a₂ → IsAct H aC →
  b₁ ∈ invariantSubring₂ H a₁ → b₂ ∈ invariantSubring₂ H a₂ →
  (∀ δ ∈ H, (aC δ).comp (algebraMap E₁ C) = (algebraMap E₁ C).comp (a₁ δ)) →
  (∀ δ ∈ H, (aC δ).comp (algebraMap E₂ C) = (algebraMap E₂ C).comp (a₂ δ)) →
  Function.Injective p₁ → p₁.range = invariantSubring₂ ⊤ a₁ → (invariantSubring₂ H a₂).subtype.comp p₂' = p₂ →
  (∀ δ, δ ∉ H → (d.comp (algebraMap E₁ C)).comp (a₁ δ) ≠ d.comp (algebraMap E₁ C)) →
  (d.comp (algebraMap E₁ C)).comp p₁ = (d.comp (algebraMap E₂ C)).comp p₂ → d β ≠ 0 →
  (∀ x ∈ I, EtaleDuality.IsIntegralOverIdealPow (I.map ((algebraMap E₁ C).comp p₁)) 2 (β * algebraMap E₂ C (p₂ x))) →
  I.map ((algebraMap E₁ C).comp p₁) ≤ (I.map ((algebraMap E₂ C).comp p₂)).radical →
  IsUnit u → algebraMap E₁ C (p₁ η) = u * algebraMap E₂ C (p₂ η) →
  ∃ (b : invariantSubring₂ H a₂) (p : A →+* Localization.Away b) (z : Localization.Away b →+* κ), p.Etale ∧
    z.comp p = (z.comp (algebraMap _ _)).comp p₂' ∧ z.comp p = (d.comp (algebraMap E₁ C)).comp p₁ ∧
    (∀ x ∈ I, EtaleDuality.IsIntegralOverIdealPow (I.map p) 2 (algebraMap _ _ (p₂' x))) ∧
    I.map p ≤ (I.map ((algebraMap _ (Localization.Away b)).comp p₂')).radical ∧
    Associated (algebraMap _ _ (p₂' (η ^ Nat.card H))) (p (η ^ Nat.card H)) ∧
    ∀ (C' : Type) [CommRing C'] [Algebra C C'] [IsLocalization.Away (algebraMap E₂ C b.1) C'] (aC' : Δ → C' →+* C'),
      (∀ δ ∈ H, (aC' δ).comp (algebraMap C C') = (algebraMap C C').comp (aC δ)) →
      ∃ ι : Localization.Away b →+* C', Function.Injective ι ∧ ι.range = invariantSubring₂ H aC' ∧
        ι.comp (algebraMap _ _) = ((algebraMap C C').comp (algebraMap E₂ C)).comp (invariantSubring₂ H a₂).subtype ∧
        ι.comp p = ((algebraMap C C').comp (algebraMap E₁ C)).comp p₁
def FiniteEtaleDegreeConstant : Prop := ∀ (S S' : SmallScheme₂) (f : S' ⟶ S) [IsFinite f] (U : S.Opens), Etale (f ∣_ U) →
  (∀ e : Γ(S, U), IsIdempotentElem e → e = 0 ∨ e = 1) → ∀ y y' : GPt S, y.pt ∈ U → y'.pt ∈ U →
  Nat.card {z : Sp y.Ω ⟶ S' // z ≫ f = y.x} = Nat.card {z : Sp y'.Ω ⟶ S' // z ≫ f = y'.x}
def CoverFunctionRing : Prop := ∀ (Z Y : SmallScheme₂) [IsQuasiCompactSeparated Z] (π : Y ⟶ Z) (U₀ U : Z.Opens) (G : Finset Γ(Z, U)) (η : Γ(Z, U)),
  CovOf π U₀ → IsAffineBasicOpenCover U G → Z.basicOpen η = U ⊓ U₀ →
  (∀ g ∈ G, (Localization.awayMap (π.app U).hom g).Flat) ∧ IsSeparatedForCover (π.app U).hom G ∧ HasFractionGluing (π.app U).hom G ∧
  ∀ (W P : SmallScheme₂) (q : W ⟶ Z) [IsFinite q] (e : P ⟶ W) (ψ : P ⟶ Y), IsPullback ψ e π q →
    ∀ (V : W.Opens) (β : Γ(W, q ⁻¹ᵁ U)) (le : V ≤ q ⁻¹ᵁ U) (le' : e ⁻¹ᵁ V ≤ ψ ⁻¹ᵁ (π ⁻¹ᵁ U)), W.basicOpen β = V →
      IsSeparatedForCover ((e.app V).hom.comp (q.appLE U V le).hom) G ∧
      ∀ g ∈ G, IsPushoutAwayFrom (π.app U).hom (q.appLE U V le).hom (e.app V).hom (ψ.appLE _ _ le').hom g
def CoverIntegralClosureFinite : Prop := ∀ (κ : Type) [Field κ] (Z Y : SmallScheme₂) [IsQuasiCompactSeparated Z] (h : Z ⟶ Sp κ) [Smooth h] (π : Y ⟶ Z) (U₀ U : Z.Opens)
  (G : Finset Γ(Z, U)), CovOf π U₀ → IsAffineBasicOpenCover U G → IsNoetherianRing Γ(Z, U) → (toIntegralClosure₂ (π.app U).hom).Finite
def ACoreL : Prop := ForAllCorrespondenceData fun l R _ X f ω _ c => ∀ (κ : Type) [Field κ] (ρ : R →+* κ) (Z : SmallScheme₂) (h : Z ⟶ Sp κ)
  (a : Z ⟶ X) (k m : ℕ) (s t : LocalSectionFamily₂ ω a) (η : Γ(Z, ω.nz a s)) (G : Finset Γ(Z, ω.nz a s)) (U₀ : Z.Opens) (Y : SmallScheme₂)
  (π : Y ⟶ Z), IsPullback a h f (specMapOfRingHom₂ ρ) → ω.Sec a k s → ω.Sec a m t → (∀ x, (c x).Compat h a m t) →
  IsRat ω a s (fun i => t i ^ k) m η → IsAffineBasicOpenCover _ G → IsNoetherianRing Γ(Z, ω.nz a s) → Contr c ρ h a _ G →
  CovOf π U₀ → Z.basicOpen η = ω.nz a s ⊓ U₀ → (∀ x, CoverCompatibleWithCorrespondence (c x) ρ h a π) →
  ∀ χ : Γ(Z, ω.nz a s) →+* κ, χ.comp (sectionsStructureHom h _) = RingHom.id κ → (∀ g ∈ G, χ g = 0) →
    ∃ e : ℕ, 0 < e ∧ HypCoreL l (π.app (ω.nz a s)).hom G (Ideal.span (G : Set Γ(Z, ω.nz a s))) (η ^ e) χ
def RelativeNormalisationCharts : Prop := ∀ (Xb Y : SmallScheme₂) (f : Y ⟶ Xb) [QuasiCompact f] [QuasiSeparated f] (O : Xb.Opens) (M : Type)
  (Ub : M → Xb.Opens), f ⁻¹ᵁ O = ⊤ → IsFinite (f ∣_ O) → (∀ i, IsAffineOpen (Ub i)) → ⨆ i, Ub i = ⊤ →
  (∀ i, (toIntegralClosure₂ (f.app (Ub i)).hom).Finite) →
  ∃ (X' : SmallScheme₂) (ν : X' ⟶ Xb) (i : Y ⟶ X') (w : i ≫ ν = f), IsFinite ν ∧ IsOpenImmersion i ∧
    Set.range i = ν ⁻¹' (O : Set Xb) ∧ ∀ U : Xb.Opens, IsAffineOpen U →
      ∃ ε : Γ(X', ν ⁻¹ᵁ U) ≃+* icl (f.app U).hom, ε.toRingHom.comp (ν.app U).hom = toIntegralClosure₂ (f.app U).hom
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix
open UnitaryShimuraModels (Coc)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
open UniformisedCompactification (Cor IsFibreCompactification)
def VanPush (l n : ℕ) {Y Z : SmallScheme₂} (U₀ : Z.Opens) (π₀ : Y ⟶ U₀.toScheme) : Prop :=
  ∀ (Λ : Type) [Field Λ] [EtaleCohomologyTheory.Coef Λ l 1] (P : EtaleCohomologyTheory.D Λ U₀.toScheme) (φ : EtaleCohomologyTheory.DerivedArrowOver π₀ 0 (EtaleCohomologyTheory.done Λ Y) P), φ.IsPush →
    ∀ (J : EtaleCohomologyTheory.D Λ Z) (e : EtaleCohomologyTheory.DerivedArrowOver U₀.ι 0 P J), e.IsExt0 → ∀ b : ℤ, b < n → Subsingleton (EtaleCohomologyTheory.EtaleHypercohomology J b)
def YConv : Prop := ∀ (l n : ℕ) (Y Z : SmallScheme₂) [IsQuasiCompactSeparated Z] [IsLocallyNoetherian Z] (U₀ : Z.Opens) (π₀ : Y ⟶ U₀.toScheme) [IsFinite π₀] [Etale π₀],
  VanCov l n (π₀ ≫ U₀.ι) U₀ → VanPush l n U₀ π₀
variable [IwahoriModel.Rank]
def MainCov : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (l : ℕ) (R : Type) [CommRing R]
  [IsDomain R] [IsNoetherianRing R] [Algebra R ℂ] [FaithfulSMul R ℂ] (X XC : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp R)
  [SmoothOfRelativeDimension (unitaryDomainDim F) f] (ω : Coc X) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ X) (u : Unif F fC ω b)
  (𝒞 : Type) (c : 𝒞 → Cor l f ω), Codim F → IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ)) →
  (∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∃ G₀ 𝔖, IsSieg Γ G₀ 𝔖) →
  (∀ (j : u.J) (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T₀ : ℕ), IsUni g → ∃ (g' : GL BlockIndex₅ F) (T : ℕ) (x : 𝒞), IsUni g' ∧
    cuspSubspace g' one = cuspSubspace g one ∧ T₀ ≤ T ∧ (c x).AdaptedR u j g' one T) →
  ∃ r : R, r ≠ 0 ∧ ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ), ρ r ≠ 0 →
    ∀ (Z : SmallScheme₂) (h : Z ⟶ Sp κ) (a : Z ⟶ X), IsPullback a h f (specMapOfRingHom₂ ρ) →
    ∀ (m : ℕ) (s : ∀ i, Γ(Z, a ⁻¹ᵁ ω.U i)), 0 < m → ω.Sec a m s → (∀ x, (c x).Compat h a m s) →
      IsFibreCompactification l (unitaryDomainDim F) h (ω.nz a s) ∧ ((l : κ) ≠ 0 →
        ∀ (Y : SmallScheme₂) (π₀ : Y ⟶ (ω.nz a s).toScheme) [IsFinite π₀] [Etale π₀],
          (∀ x, CoverCompatibleWithCorrespondence (c x) ρ h a (π₀ ≫ (ω.nz a s).ι)) → VanPush l (unitaryDomainDim F) (ω.nz a s) π₀)
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LocalisedAdaptedBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem cast_nsmul_mem {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (n : ℕ) {x : BlockIndex₅ → F} (hx : x ∈ Λ) : (n : F) • x ∈ Λ := by
  rw [Nat.cast_smul_eq_nsmul]
  exact Submodule.smul_of_tower_mem Λ n hx
theorem scale_mem {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {s m T : ℕ} (hT : T = 1 + s ^ 2 * m)
    {A B M : Matrix BlockIndex₅ BlockIndex₅ F} (hM : M = 1 + ((T : F) ^ 2 - 1) • A + ((T : F) - 1) • B)
    (hA : ∀ v ∈ Λ, s • (A *ᵥ v) ∈ Λ) (hB : ∀ v ∈ Λ, s • (B *ᵥ v) ∈ Λ) {v : BlockIndex₅ → F} (hv : v ∈ Λ) :
    M *ᵥ v ∈ Λ := by
  have hTF : (T : F) = 1 + (s : F) ^ 2 * m := by
    rw [hT]
    push_cast
    ring
  have e1 : (T : F) ^ 2 - 1 = ((s * (m * (T + 1)) : ℕ) : F) * s := by
    push_cast
    linear_combination ((T : F) + 1) * hTF
  have e2 : (T : F) - 1 = ((s * m : ℕ) : F) * s := by
    push_cast
    linear_combination hTF
  have h1 : M *ᵥ v = v + ((s * (m * (T + 1)) : ℕ) : F) • (s • (A *ᵥ v)) + ((s * m : ℕ) : F) • (s • (B *ᵥ v)) := by
    rw [hM, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, e1, e2, mul_smul, mul_smul,
      Nat.cast_smul_eq_nsmul F s, Nat.cast_smul_eq_nsmul F s]
  rw [h1]
  exact Λ.add_mem (Λ.add_mem hv (cast_nsmul_mem _ (hA v hv))) (cast_nsmul_mem _ (hB v hv))
theorem term_mem {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {s n : ℕ} {A B G : Matrix BlockIndex₅ BlockIndex₅ F}
    (hA : ∀ v ∈ Λ, s • (A *ᵥ v) ∈ Λ) (hB : ∀ v ∈ Λ, s • (B *ᵥ v) ∈ Λ)
    (hG : ∀ v ∈ Λ, ∃ v' ∈ Λ, G *ᵥ v = n • v') {v : BlockIndex₅ → F} (hv : v ∈ Λ) :
    ∃ x ∈ Λ, ((s : F) ^ 2) • ((A * G * B) *ᵥ v) = n • x := by
  obtain ⟨v', hv', h⟩ := hG _ (hB v hv)
  refine ⟨_, hA v' hv', ?_⟩
  have h' : (s : F) • (G *ᵥ (B *ᵥ v)) = n • v' := by
    rw [← mulVec_smul, Nat.cast_smul_eq_nsmul]
    exact h
  rw [← mulVec_mulVec, ← mulVec_mulVec, pow_two, mul_smul, ← mulVec_smul A (s : F), h', mulVec_smul,
    Nat.cast_smul_eq_nsmul, smul_comm]
theorem final_T {s m T : ℕ} (hm : T = 1 + s ^ 2 * m) (hT : T ≠ 0) {g : GL BlockIndex₅ F} (hg : IsUni g)
    {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {one : Fin IwahoriModel.Rank.r}
    (hE : ∀ w : ℤ, (w = 1 ∨ w = 0 ∨ w = -1) → ∀ v ∈ Λ, s • (weightProjector g one w *ᵥ v) ∈ Λ) :
    ∃ a : GL BlockIndex₅ F, IsUni a ∧ a.val = cuspLeviElement g one T ∧
      (∀ v ∈ Λ, T • (a.val *ᵥ v) ∈ Λ ∧ T • (a⁻¹.val *ᵥ v) ∈ Λ) ∧
      ∀ (n : ℕ) (γ : GL BlockIndex₅ F), IsUni γ → (∀ v, γ.val *ᵥ v ∈ cuspSubspace g one ↔ v ∈ cuspSubspace g one) →
        (∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v') → ∀ v ∈ Λ, ∃ v' ∈ Λ, (a * γ * a⁻¹).val *ᵥ v - v = n • v' := by
  have hTF : (T : F) ≠ 0 := by exact_mod_cast hT
  have hE1 := hE 1 (Or.inl rfl)
  have hE0 := hE 0 (Or.inr (Or.inl rfl))
  have hEm := hE (-1) (Or.inr (Or.inr rfl))
  have hsum := weightProjector_sum g one
  have mat : ∀ (M : Matrix BlockIndex₅ BlockIndex₅ F) (v : BlockIndex₅ → F), T • (M *ᵥ v) = ((T : F) • M) *ᵥ v := fun M v => by
    rw [smul_mulVec, Nat.cast_smul_eq_nsmul]
  refine ⟨levUnit g one T hT, uni_mul (uni_mul hg (diagonal_weight_element_unitary one T hT)) (uni_inv hg), levUnit_val _ _ _ _,
    fun v hv => ⟨?_, ?_⟩, ?_⟩
  · rw [mat]
    refine scale_mem hm (A := weightProjector g one 1) (B := weightProjector g one 0) ?_ hE1 hE0 hv
    rw [levUnit_val, cuspLeviElement_eq, ← hsum]
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hTF, one_smul]
    module
  · rw [mat]
    refine scale_mem hm (A := weightProjector g one (-1)) (B := weightProjector g one 0) ?_ hEm hE0 hv
    rw [levUnit_inv_eq, ← hsum]
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hTF, one_smul]
    module
  · intro n γ hγ hst hl v hv
    have hG : ∀ v ∈ Λ, ∃ v' ∈ Λ, (γ.val - 1) *ᵥ v = n • v' := fun v hv => by
      simpa [sub_mulVec] using hl v hv
    obtain ⟨v0, hv0, e0⟩ := hG v hv
    obtain ⟨x1, hx1, e1⟩ := term_mem hE1 hE0 hG hv
    obtain ⟨x2, hx2, e2⟩ := term_mem hE0 hEm hG hv
    obtain ⟨x3, hx3, e3⟩ := term_mem hE1 hEm hG hv
    have hTs : (T : F) = 1 + (s : F) ^ 2 * m := by
      rw [hm]
      push_cast
      ring
    have hc : (T : F) - 1 = (m : F) * (s : F) ^ 2 := by linear_combination hTs
    have hd : (T : F) ^ 2 - 1 = ((m * (T + 1) : ℕ) : F) * (s : F) ^ 2 := by
      push_cast
      linear_combination ((T : F) + 1) * hTs
    have key : ∀ (d : F) (k : ℕ) (p x : BlockIndex₅ → F), d = (k : F) * (s : F) ^ 2 → ((s : F) ^ 2) • p = n • x →
        d • p = n • (k • x) := by
      intro d k p x h1 h2
      rw [h1, mul_smul, h2, Nat.cast_smul_eq_nsmul, smul_comm]
    refine ⟨v0 + m • x1 + m • x2 + (m * (T + 1)) • x3, ?_, ?_⟩
    · have hn : ∀ (k : ℕ) {x : BlockIndex₅ → F}, x ∈ Λ → k • x ∈ Λ := fun k x hx => Submodule.smul_of_tower_mem Λ k hx
      exact Λ.add_mem (Λ.add_mem (Λ.add_mem hv0 (hn _ hx1)) (hn _ hx2)) (hn _ hx3)
    · rw [conj_val hg hγ hst T hT]
      simp only [add_mulVec, one_mulVec, smul_mulVec]
      rw [e0, key _ _ _ _ hc e1, key _ _ _ _ hc e2, key _ _ _ _ hd e3]
      simp only [smul_add]
      abel
theorem final_core {t s : ℕ} (ht : t.Prime) (hs : s.Coprime t) {g : GL BlockIndex₅ F} (hg : IsUni g)
    {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {one : Fin IwahoriModel.Rank.r}
    (hE : ∀ w : ℤ, (w = 1 ∨ w = 0 ∨ w = -1) → ∀ v ∈ Λ, s • (weightProjector g one w *ᵥ v) ∈ Λ) (T₀ : ℕ) :
    ∃ (a : GL BlockIndex₅ F) (r : ℕ), IsUni a ∧ T₀ ≤ t ^ r ∧ a.val = cuspLeviElement g one (t ^ r) ∧
      (∀ v ∈ Λ, (t ^ r) • (a.val *ᵥ v) ∈ Λ ∧ (t ^ r) • (a⁻¹.val *ᵥ v) ∈ Λ) ∧
      ∀ (n : ℕ) (γ : GL BlockIndex₅ F), IsUni γ → (∀ v, γ.val *ᵥ v ∈ cuspSubspace g one ↔ v ∈ cuspSubspace g one) →
        (∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v') → ∀ v ∈ Λ, ∃ v' ∈ Λ, (a * γ * a⁻¹).val *ᵥ v - v = n • v' := by
  obtain ⟨r, m, hr, hm⟩ := choose_r hs ht T₀
  obtain ⟨a, h1, h2, h3, h4⟩ := final_T hm (pow_ne_zero _ ht.ne_zero) hg hE
  exact ⟨a, r, h1, hr, h2, h3, h4⟩
end LocalisedAdaptedBasis
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LocalisedAdaptedBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {c : F}
theorem dual_data (h : SelfDual t Λ c) (hc : c ≠ 0) (ht : t ≠ 2) (hfg : Λ.FG)
    (hspan : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤) {ρ : ℕ} (w z : Fin ρ → BlockIndex₅ → F)
    (hwz : ∀ i j, hermitianProduct (w i) (z j) = if i = j then 1 else 0) (hww : ∀ i j, hermitianProduct (w i) (w j) = 0) :
    ∃ (u y : Fin ρ → BlockIndex₅ → F) (B C : Matrix (Fin ρ) (Fin ρ) F), (∀ i, u i ∈ localisedLattice t Λ) ∧ (∀ i, y i ∈ localisedLattice t Λ) ∧
      (∀ i j, c * hermitianProduct (u i) (y j) = if i = j then 1 else 0) ∧ (∀ i j, hermitianProduct (u i) (u j) = 0) ∧
      (∀ i j, hermitianProduct (y i) (y j) = 0) ∧ (∀ i, u i = ∑ j, B i j • w j) ∧ ∀ i, w i = ∑ j, C i j • u j := by
  obtain ⟨u, y, B, C, hu, hy, huy, hB, hC⟩ := pairing h hc hfg hspan w z hwz
  have huu : ∀ i j, hermitianProduct (u i) (u j) = 0 := by
    intro i j
    simp [hB, hermitianProduct_sum_left, hermitianProduct_sum_right, hermitianProduct_smul_left, hermitianForm_smul_right, hww]
  obtain ⟨y', hy', huy', hyy⟩ := isotropic h hc ht u y hu hy huy huu
  exact ⟨u, y', B, C, hu, hy', huy', huu, hyy, hB, hC⟩
theorem loc_a (h : SelfDual t Λ c) {u y v : BlockIndex₅ → F} (hu : u ∈ localisedLattice t Λ) (hy : y ∈ localisedLattice t Λ) (hv : v ∈ localisedLattice t Λ) :
    hermitianProduct (c • y) v • u ∈ localisedLattice t Λ := by
  rw [hermitianProduct_smul_left]
  exact Submodule.smul_mem (localisedLattice t Λ) (⟨_, pair_conj_mem h hy hv⟩ : coprimeDenominatorRing F t) hu
theorem loc_b (h : SelfDual t Λ c) {u y v : BlockIndex₅ → F} (hu : u ∈ localisedLattice t Λ) (hy : y ∈ localisedLattice t Λ) (hv : v ∈ localisedLattice t Λ) :
    hermitianProduct u v • (c • y) ∈ localisedLattice t Λ := by
  rw [smul_smul, mul_comm]
  exact Submodule.smul_mem (localisedLattice t Λ) (⟨_, pair_mem h hu hv⟩ : coprimeDenominatorRing F t) hy
theorem cusp_le (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (N : Submodule F (BlockIndex₅ → F))
    (h : ∀ l, wtW one l = 1 → glColumn g l ∈ N) : cuspSubspace g one ≤ N := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro x ⟨i, hi, rfl⟩
  exact h (Sum.inl i) (by simp [wtW, hi])
theorem wt_one {one : Fin IwahoriModel.Rank.r} {l : BlockIndex₅} (h : wtW one l = 1) : ∃ i, i ≤ one ∧ l = Sum.inl i := by
  rcases l with i | i
  · refine ⟨i, ?_, rfl⟩
    by_contra hi
    simp [wtW, hi] at h
  · exfalso
    simp only [wtW] at h
    split_ifs at h <;> norm_num at h
theorem wt_ne {one : Fin IwahoriModel.Rank.r} {k : BlockIndex₅} (h : wtW one k ≠ 0) :
    ∃ i, i ≤ one ∧ (k = Sum.inl i ∨ k = Sum.inr i) := by
  rcases k with i | i
  · refine ⟨i, ?_, Or.inl rfl⟩
    by_contra hi
    simp [wtW, hi] at h
  · refine ⟨i, ?_, Or.inr rfl⟩
    by_contra hi
    simp [wtW, hi] at h
def toR (one : Fin IwahoriModel.Rank.r) (j : Fin (one.val + 1)) : Fin IwahoriModel.Rank.r :=
  ⟨j.val, lt_of_le_of_lt (Nat.lt_succ_iff.1 j.isLt) one.isLt⟩
def isotropicIndexOfLe (one : Fin IwahoriModel.Rank.r) (i : Fin IwahoriModel.Rank.r) (h : i ≤ one) : Fin (one.val + 1) :=
  ⟨i.val, Nat.lt_succ_of_le h⟩
theorem isotropicIndexInclusion_le (one : Fin IwahoriModel.Rank.r) (j : Fin (one.val + 1)) : toR one j ≤ one := by
  rw [Fin.le_iff_val_le_val]
  exact Nat.lt_succ_iff.1 j.isLt
theorem isotropicIndexInclusion_isotropicIndexOfLe (one : Fin IwahoriModel.Rank.r) (i : Fin IwahoriModel.Rank.r) (h : i ≤ one) : toR one (isotropicIndexOfLe one i h) = i := Fin.ext rfl
theorem isotropicIndexOfLe_isotropicIndexInclusion (one : Fin IwahoriModel.Rank.r) (j : Fin (one.val + 1)) (h : toR one j ≤ one) : isotropicIndexOfLe one (toR one j) h = j :=
  Fin.ext rfl
def orthogonalToHyperbolicPart {ρ : ℕ} (u d : Fin ρ → BlockIndex₅ → F) (x : BlockIndex₅ → F) : BlockIndex₅ → F := x - ∑ j, hermitianProduct (d j) x • u j
theorem mid_all {ρ : ℕ} {u d : Fin ρ → BlockIndex₅ → F} (huu : ∀ i j, hermitianProduct (u i) (u j) = 0)
    (hdu : ∀ i j, hermitianProduct (d i) (u j) = if i = j then 1 else 0) {x : BlockIndex₅ → F} (hx : ∀ a, hermitianProduct (u a) x = 0) :
    ∀ a, hermitianProduct (u a) (orthogonalToHyperbolicPart u d x) = 0 ∧ hermitianProduct (d a) (orthogonalToHyperbolicPart u d x) = 0 ∧ hermitianProduct (orthogonalToHyperbolicPart u d x) (u a) = 0 ∧
      hermitianProduct (orthogonalToHyperbolicPart u d x) (d a) = 0 := by
  have h1 : ∀ a, hermitianProduct (u a) (orthogonalToHyperbolicPart u d x) = 0 := fun a => by
    simp [orthogonalToHyperbolicPart, hermitianProduct_sub_right, hermitianProduct_sum_right, hermitianForm_smul_right, huu, hx]
  have h2 : ∀ a, hermitianProduct (d a) (orthogonalToHyperbolicPart u d x) = 0 := fun a => by
    simp [orthogonalToHyperbolicPart, hermitianProduct_sub_right, hermitianProduct_sum_right, hermitianForm_smul_right, hdu]
  intro a
  refine ⟨h1 a, h2 a, ?_, ?_⟩
  · rw [← conj_hermitianProduct, h1, map_zero]
  · rw [← conj_hermitianProduct, h2, map_zero]
theorem mid_mid {ρ : ℕ} {u d : Fin ρ → BlockIndex₅ → F} (huu : ∀ i j, hermitianProduct (u i) (u j) = 0)
    (hdu : ∀ i j, hermitianProduct (d i) (u j) = if i = j then 1 else 0) {x y : BlockIndex₅ → F} (hx : ∀ a, hermitianProduct (u a) x = 0)
    (hy : ∀ a, hermitianProduct (u a) y = 0) : hermitianProduct (orthogonalToHyperbolicPart u d x) (orthogonalToHyperbolicPart u d y) = hermitianProduct x y := by
  have hxu : ∀ a, hermitianProduct x (u a) = 0 := fun a => by rw [← conj_hermitianProduct, hx, map_zero]
  have h1 : ∀ a, hermitianProduct (u a) (orthogonalToHyperbolicPart u d y) = 0 := fun a => (mid_all huu hdu hy a).1
  have h2 : hermitianProduct (orthogonalToHyperbolicPart u d x) (orthogonalToHyperbolicPart u d y) = hermitianProduct x (orthogonalToHyperbolicPart u d y) := by
    rw [orthogonalToHyperbolicPart, hermitianProduct_sub_left, hermitianProduct_sum_left]
    simp only [hermitianProduct_smul_left, h1, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [h2]
  simp [orthogonalToHyperbolicPart, hermitianProduct_sub_right, hermitianProduct_sum_right, hermitianForm_smul_right, hxu]
def hyperbolicAdaptedBasis (one : Fin IwahoriModel.Rank.r) (g : GL BlockIndex₅ F) (u d : Fin (one.val + 1) → BlockIndex₅ → F) : BlockIndex₅ → BlockIndex₅ → F
  | Sum.inl i => if h : i ≤ one then u (isotropicIndexOfLe one i h) else orthogonalToHyperbolicPart u d (glColumn g (Sum.inl i))
  | Sum.inr i => if h : i ≤ one then d (isotropicIndexOfLe one i h) else orthogonalToHyperbolicPart u d (glColumn g (Sum.inr i))
theorem gram_hyperbolicAdaptedBasis {one : Fin IwahoriModel.Rank.r} {g : GL BlockIndex₅ F} (hg : IsUni g) {u d : Fin (one.val + 1) → BlockIndex₅ → F}
    (huu : ∀ i j, hermitianProduct (u i) (u j) = 0) (hud : ∀ i j, hermitianProduct (u i) (d j) = if i = j then 1 else 0)
    (hdd : ∀ i j, hermitianProduct (d i) (d j) = 0)
    (hout : ∀ j, ¬ j ≤ one → (∀ a, hermitianProduct (u a) (glColumn g (Sum.inl j)) = 0) ∧ ∀ a, hermitianProduct (u a) (glColumn g (Sum.inr j)) = 0)
    (k l : BlockIndex₅) : hermitianProduct (hyperbolicAdaptedBasis one g u d k) (hyperbolicAdaptedBasis one g u d l) = Sfm F k l := by
  have hdu : ∀ i j, hermitianProduct (d i) (u j) = if i = j then 1 else 0 := fun i j => by
    rw [← conj_hermitianProduct, hud]
    by_cases h1 : j = i
    · simp [h1]
    · simp [h1, Ne.symm h1]
  have hix : ∀ i j (hi : i ≤ one) (hj : j ≤ one), isotropicIndexOfLe one i hi = isotropicIndexOfLe one j hj ↔ i = j := fun i j _ _ => by
    simp [isotropicIndexOfLe, Fin.ext_iff]
  rcases k with i | i <;> rcases l with j | j <;> by_cases hi : i ≤ one <;> by_cases hj : j ≤ one
  · simp [hyperbolicAdaptedBasis, hi, hj, huu, Sfm_apply]
  · simp [hyperbolicAdaptedBasis, hi, hj, mid_all huu hdu (hout j hj).1, Sfm_apply]
  · simp [hyperbolicAdaptedBasis, hi, hj, mid_all huu hdu (hout i hi).1, Sfm_apply]
  · simp only [hyperbolicAdaptedBasis, hi, hj, dif_neg, not_false_eq_true]
    rw [mid_mid huu hdu (hout i hi).1 (hout j hj).1, gram hg]
  · simp [hyperbolicAdaptedBasis, hi, hj, hud, hix, Sfm_apply]
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [hyperbolicAdaptedBasis, hi, hj, mid_all huu hdu (hout j hj).2, Sfm_apply, hij]
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hyperbolicAdaptedBasis, hi, hj, mid_all huu hdu (hout i hi).1, Sfm_apply, hij]
  · simp only [hyperbolicAdaptedBasis, hi, hj, dif_neg, not_false_eq_true]
    rw [mid_mid huu hdu (hout i hi).1 (hout j hj).2, gram hg]
  · simp [hyperbolicAdaptedBasis, hi, hj, hdu, hix, Sfm_apply]
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [hyperbolicAdaptedBasis, hi, hj, mid_all huu hdu (hout j hj).1, Sfm_apply, hij]
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hyperbolicAdaptedBasis, hi, hj, mid_all huu hdu (hout i hi).2, Sfm_apply, hij]
  · simp only [hyperbolicAdaptedBasis, hi, hj, dif_neg, not_false_eq_true]
    rw [mid_mid huu hdu (hout i hi).2 (hout j hj).1, gram hg]
  · simp [hyperbolicAdaptedBasis, hi, hj, hdd, Sfm_apply]
  · simp [hyperbolicAdaptedBasis, hi, hj, mid_all huu hdu (hout j hj).2, Sfm_apply]
  · simp [hyperbolicAdaptedBasis, hi, hj, mid_all huu hdu (hout i hi).2, Sfm_apply]
  · simp only [hyperbolicAdaptedBasis, hi, hj, dif_neg, not_false_eq_true]
    rw [mid_mid huu hdu (hout i hi).2 (hout j hj).2, gram hg]
theorem adapted (h : SelfDual t Λ c) (hc : c ≠ 0) (ht : t ≠ 2) (hfg : Λ.FG)
    (hspan : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤) {g : GL BlockIndex₅ F} (hg : IsUni g) (one : Fin IwahoriModel.Rank.r) :
    ∃ g' : GL BlockIndex₅ F, IsUni g' ∧ cuspSubspace g' one = cuspSubspace g one ∧
      ∀ k, wtW one k ≠ 0 → ∀ v ∈ localisedLattice t Λ, hermitianProduct (glColumn g' k.swap) v • glColumn g' k ∈ localisedLattice t Λ := by
  obtain ⟨u, y, B, C, hu, hy, huy, huu, hyy, hB, hC⟩ := dual_data h hc ht hfg hspan
    (fun i : Fin (one.val + 1) => glColumn g (Sum.inl (toR one i))) (fun i => glColumn g (Sum.inr (toR one i)))
    (fun i j => by simp [gram hg, Sfm_apply, toR, Fin.ext_iff]) (fun i j => by simp [gram hg, Sfm_apply])
  have hud : ∀ i j, hermitianProduct (u i) (c • y j) = if i = j then 1 else 0 := fun i j => by
    rw [hermitianForm_smul_right, huy]
  have hdd : ∀ i j, hermitianProduct (c • y i) (c • y j) = 0 := fun i j => by
    simp [hermitianProduct_smul_left, hermitianForm_smul_right, hyy]
  have hout : ∀ j, ¬ j ≤ one → (∀ a, hermitianProduct (u a) (glColumn g (Sum.inl j)) = 0) ∧
      ∀ a, hermitianProduct (u a) (glColumn g (Sum.inr j)) = 0 := by
    intro j hj
    have hne : ∀ m : Fin (one.val + 1), toR one m ≠ j := fun m hm => hj (hm ▸ isotropicIndexInclusion_le one m)
    constructor <;> intro a <;> simp [hB a, hermitianProduct_sum_left, hermitianProduct_smul_left, gram hg, Sfm_apply, hne]
  obtain ⟨g', hg', hcol⟩ := of_gram (hyperbolicAdaptedBasis one g u fun i => c • y i) (gram_hyperbolicAdaptedBasis hg huu hud hdd hout)
  have e1 : ∀ i (hi : i ≤ one), glColumn g' (Sum.inl i) = u (isotropicIndexOfLe one i hi) := fun i hi => by
    rw [hcol]
    simp [hyperbolicAdaptedBasis, hi]
  have e2 : ∀ i (hi : i ≤ one), glColumn g' (Sum.inr i) = c • y (isotropicIndexOfLe one i hi) := fun i hi => by
    rw [hcol]
    simp [hyperbolicAdaptedBasis, hi]
  have wl : ∀ j : Fin (one.val + 1), wtW one (Sum.inl (toR one j)) = 1 := fun j => by
    simp [wtW, isotropicIndexInclusion_le]
  refine ⟨g', hg', le_antisymm ?_ ?_, ?_⟩
  · refine cusp_le _ _ _ fun l hl => ?_
    obtain ⟨i, hi, rfl⟩ := wt_one hl
    rw [e1 i hi, hB]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (col_mem g (wl j))
  · refine cusp_le _ _ _ fun l hl => ?_
    obtain ⟨i, hi, rfl⟩ := wt_one hl
    have h3 := hC (isotropicIndexOfLe one i hi)
    simp only [isotropicIndexInclusion_isotropicIndexOfLe] at h3
    rw [h3]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have h4 := col_mem g' (wl j)
    rwa [e1 _ (isotropicIndexInclusion_le one j), isotropicIndexOfLe_isotropicIndexInclusion] at h4
  · intro k hk v hv
    obtain ⟨i, hi, rfl | rfl⟩ := wt_ne hk
    · simpa [e1 i hi, e2 i hi] using loc_a h (hu (isotropicIndexOfLe one i hi)) (hy (isotropicIndexOfLe one i hi)) hv
    · simpa [e1 i hi, e2 i hi] using loc_b h (hu (isotropicIndexOfLe one i hi)) (hy (isotropicIndexOfLe one i hi)) hv
end LocalisedAdaptedBasis
theorem adaptBasis : AdaptBasis := by
  intro F _ _ _ Λ t g one T₀ hfg hspan ht ht2 hU hg
  have : Fact t.Prime := ⟨ht⟩
  obtain ⟨c, hc, hSD⟩ := hU
  have hSD' : LocalisedAdaptedBasis.SelfDual t Λ c := hSD
  obtain ⟨g', hg', hW, hloc⟩ : ∃ g' : GL BlockIndex₅ F, IsUni g' ∧ cuspSubspace g' one = cuspSubspace g one ∧
      ∀ k, wtW one k ≠ 0 → ∀ v ∈ LocalisedAdaptedBasis.localisedLattice t Λ,
        hermitianProduct (LocalisedAdaptedBasis.glColumn g' k.swap) v • LocalisedAdaptedBasis.glColumn g' k ∈ LocalisedAdaptedBasis.localisedLattice t Λ := by
    exact LocalisedAdaptedBasis.adapted hSD' hc ht2 hfg hspan hg one
  have hM : ∀ w : ℤ, (w = 1 ∨ w = 0 ∨ w = -1) → ∀ v ∈ Λ, LocalisedAdaptedBasis.weightProjector g' one w *ᵥ v ∈ LocalisedAdaptedBasis.localisedLattice t Λ :=
    fun w hw v hv => LocalisedAdaptedBasis.weightProjector_mulVec_mem hg' one _ hloc hw (LocalisedAdaptedBasis.mem_localisedLattice_of_mem hv)
  obtain ⟨s₁, h₁, e₁⟩ := LocalisedAdaptedBasis.den_one hfg _ (hM 1 (Or.inl rfl))
  obtain ⟨s₂, h₂, e₂⟩ := LocalisedAdaptedBasis.den_one hfg _ (hM 0 (Or.inr (Or.inl rfl)))
  obtain ⟨s₃, h₃, e₃⟩ := LocalisedAdaptedBasis.den_one hfg _ (hM (-1) (Or.inr (Or.inr rfl)))
  have hE : ∀ w : ℤ, (w = 1 ∨ w = 0 ∨ w = -1) → ∀ v ∈ Λ, (s₁ * s₂ * s₃) • (LocalisedAdaptedBasis.weightProjector g' one w *ᵥ v) ∈ Λ := by
    rintro w (rfl | rfl | rfl) v hv
    · rw [show s₁ * s₂ * s₃ = (s₂ * s₃) * s₁ by ring, mul_smul]
      exact Submodule.smul_of_tower_mem Λ _ (e₁ v hv)
    · rw [show s₁ * s₂ * s₃ = (s₁ * s₃) * s₂ by ring, mul_smul]
      exact Submodule.smul_of_tower_mem Λ _ (e₂ v hv)
    · rw [mul_smul]
      exact Submodule.smul_of_tower_mem Λ _ (e₃ v hv)
  obtain ⟨a, r, k₁, k₂, k₃, k₄, k₅⟩ := LocalisedAdaptedBasis.final_core ht
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left h₁ h₂) h₃) hg' hE T₀
  refine ⟨g', a, r, hg', k₁, hW, k₂, k₃, k₄, ?_⟩
  rw [← hW]
  exact k₅
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology Opposite
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor IsRat ChartLocalData CharactersAndPoints IdealIntegralDependenceProperties restrictSection₂)
namespace ContractionRestriction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem eval_congr {X : SmallScheme₂} {T : Type} [CommRing T] {p p' : Sp T ⟶ X} (e : p = p') (U : X.Opens)
    (h : ⊤ ≤ p ⁻¹ᵁ U) (h' : ⊤ ≤ p' ⁻¹ᵁ U) (s : Γ(X, U)) : evalAt p U h s = evalAt p' U h' s := by
  subst e; rfl

theorem res_res {X : SmallScheme₂} {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (s : Γ(X, U)) :
    restrictSection₂ h₁ (restrictSection₂ h₂ s) = restrictSection₂ (h₁.trans h₂) s := by
  have := X.presheaf.map_comp (homOfLE h₂).op (homOfLE h₁).op
  exact (congr($(this).hom s)).symm

theorem res_appLE {Y Z : SmallScheme₂} (q : Y ⟶ Z) {U : Z.Opens} {V V' : Y.Opens} (le : V ≤ q ⁻¹ᵁ U) (h : V' ≤ V)
    (s : Γ(Z, U)) : restrictSection₂ h (q.appLE U V le s) = q.appLE U V' (h.trans le) s := by
  have := Scheme.Hom.appLE_map q le (homOfLE h).op
  exact congr($(this).hom s)

theorem res_mul {X : SmallScheme₂} {U V : X.Opens} (h : V ≤ U) (a b : Γ(X, U)) :
    restrictSection₂ h (a * b) = restrictSection₂ h a * restrictSection₂ h b := map_mul _ _ _

theorem res_pow {X : SmallScheme₂} {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) (n : ℕ) :
    restrictSection₂ h (a ^ n) = restrictSection₂ h a ^ n := map_pow _ _ _

theorem int_move (hV : IdealIntegralDependenceProperties) {B B₁ B₂ : Type} [CommRing B] [CommRing B₁] [CommRing B₂] (I : Ideal B)
    (pull : B →+* B₁) (ρ : B₁ →+* B₂) (b z w : B₁) (m e : ℕ) (a : B₂) (hb : IsUnit (ρ b)) (hw : IsUnit (ρ w))
    (hz : ρ z = ρ w ^ e * a) (hI : EtaleDuality.IsIntegralOverIdealPow (I.map pull) 2 (b ^ m * z)) :
    EtaleDuality.IsIntegralOverIdealPow (I.map (ρ.comp pull)) 2 a := by
  have h1 := hV.1 _ _ ρ _ 2 _ hI
  rw [Ideal.map_map] at h1
  obtain ⟨u, hu⟩ := (hb.pow m).mul (hw.pow e)
  have h2 := hV.2.1 _ _ 2 _ (↑u⁻¹ : B₂) h1
  have h3 : (↑u⁻¹ : B₂) * ρ (b ^ m * z) = a := by
    have : ρ (b ^ m * z) = (u : B₂) * a := by
      rw [hu, map_mul, map_pow, hz, mul_assoc]
    rw [this, Units.inv_mul_cancel_left]
  rwa [h3] at h2

variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}

theorem exists_localData (hV : IdealIntegralDependenceProperties) (hT : CharactersAndPoints) (y : AdaptedSituation x c) [IsQuasiCompactSeparated y.y.Y] [LocallyOfFiniteType y.y.g]
    (w β β₁ : Γ(y.y.Y, y.U₁)) (hw : y.IsSectionRatio₃ w) (hwd : w ∣ β₁) (hβd : β ∣ β₁)
    (hσ : ∀ δ, δ ∉ c.Δ' → ∃ t, (y.sig δ t - t) ∣ β₁)
    (hz : ∀ g ∈ x.G x.i, ∃ (m e : ℕ) (z : Γ(y.y.Y, y.U₁)), y.IsTwistedPullback w e g z ∧
      EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (x.G x.i : Set Γ(x.XC, x.U))).map (y.y.q₁.appLE x.U y.U₁ le_rfl).hom) 2 (β ^ m * z)) :
    ∃ D : ChartLocalData y.y x.U (x.G x.i), D.β₁ = β₁ := by
  obtain ⟨-, -, h3, -, -, h6⟩ := hT y.y.Y y.y.g y.U₁
  obtain ⟨hw₁, -, w₂, hw₂⟩ := hw
  have le₁ : y.y.Y.basicOpen β₁ ≤ y.U₁ := Scheme.basicOpen_le _ _
  have dv : ∀ a, a ∣ β₁ → y.y.Y.basicOpen β₁ ≤ y.y.Y.basicOpen a := by
    rintro a ⟨b, hb⟩
    rw [hb, Scheme.basicOpen_mul]
    exact inf_le_left
  have leI : y.y.Y.basicOpen β₁ ≤ y.U₁ ⊓ y.U₂ := (dv w hwd).trans hw₁.le
  have le₂ : y.y.Y.basicOpen β₁ ≤ y.U₂ := leI.trans inf_le_right
  have hu : IsUnit (restrictSection₂ le₁ β₁) := (h3 β₁ _ le₁ rfl).2.2
  have un : ∀ a, a ∣ β₁ → IsUnit (restrictSection₂ le₁ a) := fun a h =>
    isUnit_of_dvd_unit (map_dvd (y.y.Y.presheaf.map (homOfLE le₁).op).hom h) hu
  obtain ⟨β₂, hβ₂⟩ := h6 y.U₂ β₁ w₂ (by rw [hw₂]; exact leI) (by rw [hw₂]; exact inf_le_left)
  refine ⟨⟨_, le₁, le₂, β₁, β₂, rfl, hβ₂, ?_, ?_⟩, rfl⟩
  · intro g hg
    obtain ⟨m, e, z, hZ, hI⟩ := hz g hg
    have hcomp : (y.y.Y.presheaf.map (homOfLE le₁).op).hom.comp (y.y.q₁.appLE x.U y.U₁ le_rfl).hom =
        (y.y.q₁.appLE x.U _ le₁).hom := RingHom.ext fun s => res_appLE y.y.q₁ le_rfl le₁ s
    have := int_move hV _ _ (y.y.Y.presheaf.map (homOfLE le₁).op).hom β z w m e
      (y.y.q₂.appLE x.U _ le₂ g) (un β hβd) (un w hwd) ?_ hI
    · rwa [hcomp] at this
    · have h := congrArg (restrictSection₂ leI) hZ
      rw [res_mul, res_pow, res_res, res_res, res_appLE] at h
      exact h
  · intro δ hδ
    obtain ⟨t, ht⟩ := hσ δ hδ
    exact ⟨t, un _ ht⟩

theorem good_of (hV : IdealIntegralDependenceProperties) (hT : CharactersAndPoints) (hA : BoundaryEquationsFromCuspForms) (y : AdaptedSituation x c) [IsQuasiCompactSeparated y.y.Y] [LocallyOfFiniteType y.y.g]
    (w : Γ(y.y.Y, y.U₁)) (hw : y.IsSectionRatio₃ w)
    (hzf : ∀ e t g (τ : x.u.J → InfiniteFrame F → ℂ), x.ω.Sec x.b (x.k * e) t → IsRat x.ω x.b (x.s x.i) t e g →
      x.u.Rep (x.k * e) t τ → ∃ z, y.IsTwistedPullback w e g z ∧ y.IsVal e (τ (y.ι y.j')) z ∧
      ∀ γ ∈ y.u'.Γ y.j', ∀ Z, IsNeg Z → τ (y.ι y.j') (actF y.lev (actF γ.val Z)) = τ (y.ι y.j') (actF y.lev Z))
    (β : Γ(y.y.Y, y.U₁))
    (E : ∀ e τ z, IsUnitaryModularForm (x.u.Γ (y.ι y.j')) (2 * x.k * e) τ → IsCusp τ →
      (∃ C : ℝ, ∀ Z, IsNeg Z → ‖τ Z‖ ≤ C * familySupNorm (fun i => x.φ i (y.ι y.j')) Z ^ e) →
      (∀ γ ∈ y.u'.Γ y.j', ∀ Z, IsNeg Z → τ (actF y.lev (actF γ.val Z)) = τ (actF y.lev Z)) →
      y.IsVal e τ z → ∃ m₀ : ℕ,
      EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (x.G x.i : Set Γ(x.XC, x.U))).map (y.y.q₁.appLE x.U y.U₁ le_rfl).hom) 2 (β ^ m₀ * z))
    (d : Γ(y.y.Y, y.U₁) →+* ℂ) (dw : d w ≠ 0) (dβ : d β ≠ 0)
    (dσ : ∀ σ, σ ∉ c.Δ' → ∃ t, d (y.sig σ t - t) ≠ 0) :
    ∃ β₁, (∃ D : ChartLocalData y.y x.U (x.G x.i), D.β₁ = β₁) ∧ d β₁ ≠ 0 := by
  classical
  have : Fintype c.Δ := Fintype.ofFinite _
  choose! t ht using dσ
  let P : Γ(y.y.Y, y.U₁) := ∏ σ ∈ Finset.univ.filter (· ∉ c.Δ'), (y.sig σ (t σ) - t σ)
  refine ⟨w * β * P, exists_localData hV hT y w β _ hw ⟨β * P, by ring⟩ ⟨w * P, by ring⟩ ?_ ?_, ?_⟩
  · intro δ hδ
    refine ⟨t δ, Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ ?_) _⟩
    simpa using hδ
  · intro g hg
    obtain ⟨e, s, τ, hsec, hrat, hrep, hj⟩ := hA F x g hg
    obtain ⟨z, hZ, hval, hinv⟩ := hzf e s g τ hsec hrat hrep
    obtain ⟨hmf, hc, hb⟩ := hj (y.ι y.j')
    obtain ⟨m₀, h⟩ := E e (τ (y.ι y.j')) z hmf hc hb hinv hval
    exact ⟨m₀, e, z, hZ, h⟩
  · rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero dw dβ) ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun σ hσ => ht σ ?_
    simpa using hσ
end ContractionRestriction
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology Opposite
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Contr Cor ChartLocalData CharactersAndPoints restrictSection₂ sectionsStructureHom)
namespace ContractionRestriction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {x : BaseVarietyData F} {l : ℕ}

theorem one_step (hT : CharactersAndPoints) {c : Cor l x.f x.ω} (y : AdaptedSituation x c) [IsQuasiCompactSeparated y.y.Y] [LocallyOfFiniteType y.y.g]
    (D : ChartLocalData y.y x.U (x.G x.i)) (χ : Γ(x.XC, x.U) →+* ℂ) (d : Γ(y.y.Y, y.U₁) →+* ℂ)
    (h1 : d.comp (y.y.q₁.appLE x.U y.U₁ le_rfl).hom = χ) (hdb : d D.β₁ ≠ 0)
    (h3 : ∀ d' : Γ(y.y.Y, y.U₁ ⊓ y.U₂) →+* ℂ, (∀ t, d' (restrictSection₂ inf_le_left t) = d t) →
      ∀ t, d' (y.y.q₂.appLE x.U _ inf_le_right t) = χ t) :
    ∃ χ' : Γ(y.y.Y, D.V) →+* ℂ, χ'.comp (y.y.q₁.appLE x.U _ D.le₁).hom = χ ∧
      χ'.comp (y.y.q₂.appLE x.U _ D.le₂).hom = χ := by
  obtain ⟨-, -, h3', -, -, -⟩ := hT y.y.Y y.y.g y.U₁
  obtain ⟨χ', hχ'⟩ := (h3' D.β₁ _ D.le₁ D.e₁).1 d hdb
  refine ⟨χ', ?_, ?_⟩
  · refine RingHom.ext fun t => ?_
    have e1 := res_appLE y.y.q₁ (le_rfl : y.U₁ ≤ _) D.le₁ t
    have e2 := hχ' (y.y.q₁.appLE x.U y.U₁ le_rfl t)
    rw [e1] at e2
    exact e2.trans congr($h1 t)
  · have leI : D.V ≤ y.U₁ ⊓ y.U₂ := le_inf D.le₁ D.le₂
    have e3 := h3 (χ'.comp (y.y.Y.presheaf.map (homOfLE leI).op).hom) (fun t => by
      have e4 := res_res leI (inf_le_left : y.U₁ ⊓ y.U₂ ≤ y.U₁) t
      have e5 := hχ' t
      exact (congrArg χ' e4).trans e5)
    refine RingHom.ext fun t => ?_
    have e6 := res_appLE y.y.q₂ (inf_le_right : y.U₁ ⊓ y.U₂ ≤ _) leI t
    have e7 := e3 t
    exact (congrArg χ' e6.symm).trans e7

theorem contr_pack (hT : CharactersAndPoints) {𝒞 : Type} (c : 𝒞 → Cor l x.f x.ω) {P : Type} [Finite P] (cc : P → 𝒞)
    (y : ∀ p, AdaptedSituation x (c (cc p))) [∀ p, IsQuasiCompactSeparated (y p).y.Y] [∀ p, LocallyOfFiniteType (y p).y.g]
    (noeth : ∀ p, IsNoetherianRing Γ((y p).y.Y, (y p).U₁))
    (h : ∀ χ : Γ(x.XC, x.U) →+* ℂ, χ.comp (sectionsStructureHom x.fC x.U) = RingHom.id ℂ → (∀ g ∈ x.G x.i, χ g = 0) →
      ∃ (p : P) (d : Γ((y p).y.Y, (y p).U₁) →+* ℂ),
        d.comp ((y p).y.q₁.appLE x.U (y p).U₁ le_rfl).hom = χ ∧
        (∃ β₁, (∃ D : ChartLocalData (y p).y x.U (x.G x.i), D.β₁ = β₁) ∧ d β₁ ≠ 0) ∧
        ∀ d' : Γ((y p).y.Y, (y p).U₁ ⊓ (y p).U₂) →+* ℂ, (∀ t, d' (restrictSection₂ inf_le_left t) = d t) →
          ∀ t, d' ((y p).y.q₂.appLE x.U _ inf_le_right t) = χ t) :
    Contr c (algebraMap x.R ℂ) x.fC x.b x.U (x.G x.i) := by
  classical
  let S : ∀ p, Set Γ((y p).y.Y, (y p).U₁) := fun p => {β₁ | ∃ D : ChartLocalData (y p).y x.U (x.G x.i), D.β₁ = β₁}
  have fg : ∀ p, ∃ s : Finset Γ((y p).y.Y, (y p).U₁), (s : Set _) ⊆ S p ∧ Ideal.span (S p) = Ideal.span (s : Set _) :=
    fun p => (Submodule.fg_span_iff_fg_span_finset_subset _).1 ((noeth p).noetherian _)
  choose s hs hspan using fg
  have loc : ∀ (p) (b : s p), ∃ D : ChartLocalData (y p).y x.U (x.G x.i), D.β₁ = b.1 := fun p b => hs p b.2
  choose D hD using loc
  refine ⟨Σ p, s p, inferInstance, fun ν => cc ν.1, fun ν => (y ν.1).y, fun ν => D ν.1 ν.2, ?_⟩
  intro χ hχ hG
  obtain ⟨p, d, h1, ⟨β₁, hβ, hd⟩, h3⟩ := h χ hχ hG
  have hex : ∃ b ∈ s p, d b ≠ 0 := by
    by_contra hc
    push Not at hc
    have hle : Ideal.span (s p : Set _) ≤ RingHom.ker d := Ideal.span_le.2 fun b hb => hc b hb
    have hm : β₁ ∈ Ideal.span (S p) := Ideal.subset_span hβ
    rw [hspan] at hm
    exact hd (hle hm)
  obtain ⟨b, hb, hdb⟩ := hex
  have hdD : d (D p ⟨b, hb⟩).β₁ ≠ 0 := by rw [hD]; exact hdb
  obtain ⟨χ', e1, e2⟩ := one_step hT (y p) (D p ⟨b, hb⟩) χ d h1 hdD h3
  exact ⟨⟨p, ⟨b, hb⟩⟩, χ', e1, e2⟩

theorem exists_standardSequence_tendsto_character (hB : BoundaryCharactersAreLimits) (x : BaseVarietyData F) [IsQuasiCompactSeparated x.XC] [SmoothOfRelativeDimension (unitaryDomainDim F) x.fC] [IsAffineHom x.b]
    (hFT : Algebra.FiniteType ℂ x.B) (G₀ : x.u.J → Finset (GL BlockIndex₅ F)) (𝔖 : x.u.J → Set (PlacewiseMatrix F))
    (hG₀ : ∀ j, IsSieg (x.u.Γ j) (G₀ j) (𝔖 j)) (χ : Γ(x.XC, x.U) →+* ℂ)
    (hχ : χ.comp (sectionsStructureHom x.fC x.U) = RingHom.id ℂ) (hG : ∀ g ∈ x.G x.i, χ g = 0) :
    ∃ j, ∃ g ∈ G₀ j, ∃ (ζ : ℕ → PlacewiseMatrix F) (δ : CuspBoundaryDatum F) (h : ∀ m, ⊤ ≤ x.u.π j (actF g.val (standardFrame (ζ m))) ⁻¹ᵁ x.U),
      IsStandardBoundarySequence ζ δ ∧ ∀ t : Γ(x.XC, x.U), Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t)) := by
  letI : Algebra ℂ Γ(x.XC, x.U) := (sectionsStructureHom x.fC x.U).toAlgebra
  let χa : Γ(x.XC, x.U) →ₐ[ℂ] ℂ := { χ with commutes' := fun r => congr($hχ r) }
  have hF : Algebra.FiniteType ℂ Γ(x.XC, x.U) := hFT
  have hTop : Algebra.FiniteType ℂ (⊤ : Subalgebra ℂ Γ(x.XC, x.U)) :=
    Algebra.FiniteType.equiv hF Subalgebra.topEquiv.symm
  obtain ⟨j, g, hg, ζ, δ, h, hs, ht⟩ := hB F x.X x.XC x.fC x.ω x.b x.u x.k x.M x.s x.φ x.fam G₀ 𝔖 hG₀ x.i
    (x.r x.i) (x.G x.i) (fun j => x.good.rat x.i j) (x.good.aff x.i) (x.good.sup x.i) ⊤ hTop
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ => ⟨0, trivial⟩) (χa.comp (⊤ : Subalgebra ℂ _).val)
    (fun t ht => hG _ ht)
  exact ⟨j, g, hg, ζ, δ, h, hs, fun t => ht ⟨t, trivial⟩⟩

theorem std_dom {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) (m : ℕ) : InDom (ζ m) := h.dom m

theorem act_unit (Z : InfiniteFrame F) : actF (1 : GL BlockIndex₅ F).val Z = Z := by
  funext w
  simp [actF]

theorem move_std (hA : StandardSequenceProperties) (x : BaseVarietyData F) {j j' : x.u.J} (e : j' = j) {g g' : GL BlockIndex₅ F} (hg : IsUni g)
    (hg' : IsUni g') {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : ∀ m, ⊤ ≤ x.u.π j (actF g.val (standardFrame (ζ m))) ⁻¹ᵁ x.U)
    (hs : IsStandardBoundarySequence ζ δ) (hc : cuspSubspace g' δ.1 = cuspSubspace g δ.1) (χ : Γ(x.XC, x.U) → ℂ)
    (ht : ∀ t : Γ(x.XC, x.U), Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t))) :
    ∃ (ζ' : ℕ → PlacewiseMatrix F) (δ' : CuspBoundaryDatum F) (h' : ∀ m, ⊤ ≤ x.u.π j' (actF g'.val (standardFrame (ζ' m))) ⁻¹ᵁ x.U),
      δ'.1 = δ.1 ∧ IsStandardBoundarySequence ζ' δ' ∧
      ∀ t : Γ(x.XC, x.U), Tendsto (fun m => evalAt _ _ (h' m) t) atTop (𝓝 (χ t)) := by
  subst e
  obtain ⟨n₁, -, -, n₄, -⟩ := hA F
  obtain ⟨ζ', δ', hh, hsome, hs', hm⟩ := n₄ g g' ζ δ hg hg' hs hc
  have eq : ∀ m, x.u.π j' (actF g'.val (standardFrame (ζ' m))) = x.u.π j' (actF g.val (standardFrame (ζ m))) := fun m =>
    (x.u.eq_iff j' j' _ _ (n₁ _ (std_dom hs' m) g' hg') (n₁ _ (std_dom hs m) g hg)).2
      ⟨rfl, 1, one_mem _, hh m, (hm m).1, by rw [act_unit]; exact (hm m).2⟩
  have h' : ∀ m, ⊤ ≤ x.u.π j' (actF g'.val (standardFrame (ζ' m))) ⁻¹ᵁ x.U := fun m => by
    rw [eq m]; exact h m
  refine ⟨ζ', δ', h', hsome, hs', fun t => ?_⟩
  have := ht t
  refine this.congr fun m => ?_
  exact eval_congr (eq m).symm _ _ _ _
end ContractionRestriction
end UnitaryCusps
end
end
section
open CategoryTheory Limits
noncomputable section
namespace UnitaryCusps
namespace PushoutKernelContraction
variable {P E₂ E E' : Type} [CommRing P] [CommRing E₂] [CommRing E] [CommRing E']

theorem surj_push (r : P →+* E₂) (θ₀ : P →+* E) (θ : E₂ →+* E') (s : E →+* E')
    (H : IsPushout (CommRingCat.ofHom r) (CommRingCat.ofHom θ₀) (CommRingCat.ofHom θ) (CommRingCat.ofHom s))
    (c : P) (hS : ∀ y, ∃ (N : ℕ) (x : P), θ₀ x = θ₀ c ^ N * y) :
    ∀ y, ∃ (N : ℕ) (x : E₂), θ x = θ (r c) ^ N * y := by
  have hw : ∀ x, θ (r x) = s (θ₀ x) := fun x => by
    have := congrArg (fun f => f.hom x) H.w
    simpa using this
  let Sb : Subring E' :=
    { carrier := {y | ∃ (N : ℕ) (x : E₂), θ x = θ (r c) ^ N * y}
      mul_mem' := by
        rintro a b ⟨N, x, hx⟩ ⟨M, z, hz⟩
        exact ⟨N + M, x * z, by rw [map_mul, hx, hz, pow_add]; ring⟩
      one_mem' := ⟨0, 1, by simp⟩
      add_mem' := by
        rintro a b ⟨N, x, hx⟩ ⟨M, z, hz⟩
        refine ⟨N + M, r c ^ M * x + r c ^ N * z, ?_⟩
        simp only [map_add, map_mul, map_pow, hx, hz, pow_add]
        ring
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro a ⟨N, x, hx⟩
        exact ⟨N, -x, by rw [map_neg, hx]; ring⟩ }
  have h1 : ∀ x, θ x ∈ Sb := fun x => ⟨0, x, by simp⟩
  have h2 : ∀ y, s y ∈ Sb := fun y => by
    obtain ⟨N, x, hx⟩ := hS y
    exact ⟨N, r x, by rw [hw, hx, map_mul, map_pow, hw]⟩
  let δ := H.desc (CommRingCat.ofHom (θ.codRestrict Sb h1)) (CommRingCat.ofHom (s.codRestrict Sb h2))
    (by ext x; simpa using hw x)
  have hid : δ ≫ CommRingCat.ofHom Sb.subtype = 𝟙 _ := by
    apply H.hom_ext
    · rw [← Category.assoc, H.inl_desc]; ext x; rfl
    · rw [← Category.assoc, H.inr_desc]; ext x; rfl
  intro y
  have e : ((δ.hom y : Sb) : E') = y := by
    have := congrArg (fun f => f.hom y) hid
    simpa using this
  obtain ⟨N, x, hx⟩ := (δ.hom y).2
  exact ⟨N, x, by rw [hx, e]⟩

theorem ker_push (r : P →+* E₂) (θ₀ : P →+* E) (θ : E₂ →+* E') (s : E →+* E')
    (H : IsPushout (CommRingCat.ofHom r) (CommRingCat.ofHom θ₀) (CommRingCat.ofHom θ) (CommRingCat.ofHom s))
    (c : P) (hS : ∀ y, ∃ (N : ℕ) (x : P), θ₀ x = θ₀ c ^ N * y)
    (hK : ∀ x, θ₀ x = 0 → ∃ N : ℕ, c ^ N * x = 0) :
    ∀ x, θ x = 0 → ∃ N : ℕ, r c ^ N * x = 0 := by
  have hw : ∀ x, θ (r x) = s (θ₀ x) := fun x => by
    have := congrArg (fun f => f.hom x) H.w
    simpa using this
  let j : Localization.Away c →+* Localization.Away (θ₀ c) := Localization.awayMap θ₀ c
  have hjm : ∀ (a : P) (k : ℕ), j (IsLocalization.mk' _ a (⟨c ^ k, k, rfl⟩ : Submonoid.powers c)) =
      IsLocalization.mk' _ (θ₀ a) (⟨θ₀ c ^ k, k, rfl⟩ : Submonoid.powers (θ₀ c)) := by
    intro a k
    simp only [j, IsLocalization.Away.map, IsLocalization.map_mk']
    congr 1
    ext
    simp
  have hinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun z hz => ?_
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) z
    rw [hjm] at hz
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.mk'_eq_zero_iff _ _).1 hz
    obtain ⟨N, hN⟩ := hK (c ^ n * a) (by simpa using hn)
    refine (IsLocalization.mk'_eq_zero_iff _ _).2 ⟨⟨c ^ (N + n), N + n, rfl⟩, ?_⟩
    simp only [pow_add, mul_assoc]
    exact hN
  have hsurj : Function.Surjective j := by
    intro z
    obtain ⟨⟨y, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (θ₀ c)) z
    obtain ⟨N, x, hx⟩ := hS y
    refine ⟨IsLocalization.mk' _ x (⟨c ^ (N + k), N + k, rfl⟩ : Submonoid.powers c), ?_⟩
    rw [hjm, IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [hx, pow_add]
    ring
  let eq := RingEquiv.ofBijective j ⟨hinj, hsurj⟩
  let m : Localization.Away c →+* Localization.Away (r c) := Localization.awayMap r c
  let σ : E →+* Localization.Away (r c) :=
    m.comp (eq.symm.toRingHom.comp (algebraMap E (Localization.Away (θ₀ c))))
  have hσ : ∀ x, σ (θ₀ x) = algebraMap E₂ (Localization.Away (r c)) (r x) := by
    intro x
    have h3 : algebraMap E (Localization.Away (θ₀ c)) (θ₀ x) = eq (algebraMap P _ x) := by
      change _ = j _
      simp [j, IsLocalization.Away.map, IsLocalization.map_eq]
    simp only [σ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h3,
      RingEquiv.symm_apply_apply]
    simp [m, IsLocalization.Away.map, IsLocalization.map_eq]
  let ψ := H.desc (CommRingCat.ofHom (algebraMap E₂ (Localization.Away (r c)))) (CommRingCat.ofHom σ)
    (by ext x; simpa using (hσ x).symm)
  intro x hx
  have h4 : algebraMap E₂ (Localization.Away (r c)) x = 0 := by
    have := congrArg (fun f => f.hom x) (H.inl_desc _ _ _ : CommRingCat.ofHom θ ≫ ψ = _)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, hx, map_zero] at this
    exact this.symm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (r c)) _ x).1 h4
  exact ⟨n, hn⟩

end PushoutKernelContraction

open CommRingCat in
theorem rBase : RBase := by
  intro A D T T' _ _ _ _ π G u₁ u₂ t hl
  obtain ⟨E, _, e, d₁, d₂, hB, hc, hL⟩ := hl
  let f₁ := ofHom t
  let f₂ := ofHom e
  let e' : T' →+* (pushout f₁ f₂ : CommRingCat) := (pushout.inl f₁ f₂).hom
  let s : E →+* (pushout f₁ f₂ : CommRingCat) := (pushout.inr f₁ f₂).hom
  have hP : IsPushout (ofHom t) (ofHom e) (ofHom e') (ofHom s) := IsPushout.of_hasPushout f₁ f₂
  have hts : ∀ x, e' (t x) = s (e x) := fun x => by
    have := congrArg (fun f => f.hom x) hP.w
    simpa using this
  have hcomm : (s.comp d₂).comp π = e'.comp (t.comp u₂) := by
    ext x
    have := congrArg (fun f => f x) hc
    simp only [RingHom.comp_apply] at this ⊢
    rw [this, hts]
  refine ⟨(pushout f₁ f₂ : CommRingCat), inferInstance, e', s.comp d₁, s.comp d₂, ?_, hcomm, fun g hg => ?_⟩
  · rw [UniformisedCompactification.IsRingBaseChange, ofHom_comp, ofHom_comp]
    exact hB.paste_horiz hP
  refine ⟨hcomm, fun E₂ _ e₂ d₂₂ hB₂ θ hθe hθd => ?_⟩
  let P := pushout (ofHom u₂) (ofHom π)
  let p₁ : T →+* P := (pushout.inl (ofHom u₂) (ofHom π)).hom
  let p₂ : D →+* P := (pushout.inr (ofHom u₂) (ofHom π)).hom
  have hPP : IsPushout (ofHom u₂) (ofHom π) (ofHom p₁) (ofHom p₂) := IsPushout.of_hasPushout _ _
  have w₀ : ofHom u₂ ≫ ofHom e = ofHom π ≫ ofHom d₂ := by rw [← ofHom_comp, ← ofHom_comp, hc]
  let θ₀ : P →+* E := (hPP.desc (ofHom e) (ofHom d₂) w₀).hom
  have hθ₀₁ : θ₀.comp p₁ = e := congrArg Hom.hom (hPP.inl_desc _ _ w₀)
  have hθ₀₂ : θ₀.comp p₂ = d₂ := congrArg Hom.hom (hPP.inr_desc _ _ w₀)
  obtain ⟨hS₀, hK₀⟩ := (hL g hg).2 P p₁ p₂ hPP θ₀ hθ₀₁ hθ₀₂
  have w₁ : ofHom u₂ ≫ ofHom (e₂.comp t) = ofHom π ≫ ofHom d₂₂ := by
    rw [ofHom_comp, ← Category.assoc, ← ofHom_comp]
    exact hB₂.w
  let r : P →+* E₂ := (hPP.desc (ofHom (e₂.comp t)) (ofHom d₂₂) w₁).hom
  have hr₁ : r.comp p₁ = e₂.comp t := congrArg Hom.hom (hPP.inl_desc _ _ w₁)
  have hr₂ : r.comp p₂ = d₂₂ := congrArg Hom.hom (hPP.inr_desc _ _ w₁)
  have Q₁ : IsPushout (ofHom t) (ofHom p₁) (ofHom e₂) (ofHom r) := by
    refine IsPushout.of_left (h₁₁ := ofHom u₂) (v₁₁ := ofHom π) (h₂₁ := ofHom p₂) ?_ ?_ hPP
    · rw [← ofHom_comp, ← ofHom_comp, hr₂]
      exact hB₂
    · rw [← ofHom_comp, ← ofHom_comp, hr₁]
  have Q₂ : IsPushout (ofHom r) (ofHom θ₀) (ofHom θ) (ofHom s) := by
    refine IsPushout.of_top ?_ ?_ Q₁
    · rw [← ofHom_comp, ← ofHom_comp, hθ₀₁, hθe]
      exact hP
    · rw [← ofHom_comp, ← ofHom_comp]
      refine hPP.hom_ext ?_ ?_
      · rw [← ofHom_comp, ← ofHom_comp, RingHom.comp_assoc, hr₁, RingHom.comp_assoc, hθ₀₁,
          ← RingHom.comp_assoc, hθe]
        ext x
        exact hts x
      · rw [← ofHom_comp, ← ofHom_comp, RingHom.comp_assoc, hr₂, RingHom.comp_assoc, hθ₀₂, hθd]
  have hc₀ : θ₀ (p₁ (u₂ g)) = e (u₂ g) := by rw [← RingHom.comp_apply, hθ₀₁]
  have hc₁ : r (p₁ (u₂ g)) = e₂ (t (u₂ g)) := by rw [← RingHom.comp_apply, hr₁, RingHom.comp_apply]
  have hc₂ : θ (e₂ (t (u₂ g))) = e' (t (u₂ g)) := by rw [← RingHom.comp_apply, hθe]
  have hS : ∀ y, ∃ (N : ℕ) (x : P), θ₀ x = θ₀ (p₁ (u₂ g)) ^ N * y := by rw [hc₀]; exact hS₀
  have hK : ∀ x, θ₀ x = 0 → ∃ N : ℕ, p₁ (u₂ g) ^ N * x = 0 := hK₀
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨N, x, hx⟩ := PushoutKernelContraction.surj_push r θ₀ θ s Q₂ _ hS y
    rw [hc₁, hc₂] at hx
    exact ⟨N, x, hx⟩
  · obtain ⟨N, hN⟩ := PushoutKernelContraction.ker_push r θ₀ θ s Q₂ _ hS hK x hx
    rw [hc₁] at hN
    exact ⟨N, hN⟩

end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt)
noncomputable section
namespace UnitaryCusps
namespace PushoutKernelContraction
variable {R : Type} [CommRing R]

theorem preim_eq {J : Ideal R} {φ : R →+* R} (hi : ∀ a ∈ J, EtaleDuality.IsIntegralOverIdealPow J 2 (φ a)) (hr : J ≤ (J.map φ).radical)
    (p : PrimeSpectrum R) : PrimeSpectrum.comap φ p ∈ (PrimeSpectrum.zeroLocus (J : Set R))ᶜ ↔
      p ∈ (PrimeSpectrum.zeroLocus (J : Set R))ᶜ := by
  rw [Set.mem_compl_iff, Set.mem_compl_iff, not_iff_not]
  simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  have hp : p.asIdeal.IsPrime := p.2
  constructor
  · intro h
    have h1 : J.map φ ≤ p.asIdeal := Ideal.map_le_iff_le_comap.2 h
    exact hr.trans ((Ideal.radical_mono h1).trans (hp.radical_le_iff.2 le_rfl))
  · intro h a ha
    have h1 := EtaleDuality.IntegralDependenceIteration.rad_int J 2 (φ a) (by norm_num) (hi a ha)
    exact hp.radical_le_iff.2 h h1

theorem card_comp {S₁ S₂ S₃ : SmallScheme₂} (g : S₁ ⟶ S₂) (f : S₂ ⟶ S₃) {T : SmallScheme₂} (x : T ⟶ S₃) (c : ℕ)
    (hf : Finite {w : T ⟶ S₂ // w ≫ f = x})
    (hc : ∀ w : {w : T ⟶ S₂ // w ≫ f = x}, Nat.card {z : T ⟶ S₁ // z ≫ g = w.1} = c) (hc0 : c ≠ 0) :
    Nat.card {z : T ⟶ S₁ // z ≫ g ≫ f = x} = Nat.card {w : T ⟶ S₂ // w ≫ f = x} * c := by
  have e : {z : T ⟶ S₁ // z ≫ g ≫ f = x} ≃
      Σ w : {w : T ⟶ S₂ // w ≫ f = x}, {z : T ⟶ S₁ // z ≫ g = w.1} :=
    { toFun := fun z => ⟨⟨z.1 ≫ g, by rw [Category.assoc]; exact z.2⟩, ⟨z.1, rfl⟩⟩
      invFun := fun s => ⟨s.2.1, by rw [← Category.assoc, s.2.2]; exact s.1.2⟩
      left_inv := fun z => rfl
      right_inv := by
        rintro ⟨⟨w, hw⟩, ⟨z, hz⟩⟩
        dsimp only at hz
        subst hz
        rfl }
  have hfin : ∀ w : {w : T ⟶ S₂ // w ≫ f = x}, Finite {z : T ⟶ S₁ // z ≫ g = w.1} := fun w =>
    Nat.finite_of_card_ne_zero (by rw [hc w]; exact hc0)
  have := Fintype.ofFinite {w : T ⟶ S₂ // w ≫ f = x}
  have := fun w => Fintype.ofFinite {z : T ⟶ S₁ // z ≫ g = (w : {w : T ⟶ S₂ // w ≫ f = x}).1}
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem henselianContraction_comp {l : ℕ} (hl : l.Prime) {J : Ideal R} {h : R} {φ ψ : R →+* R} (h₁ : HenselianContraction l J h φ) (h₂ : HenselianContraction l J h ψ) :
    HenselianContraction l J h (ψ.comp φ) := by
  have hpre := preim_eq h₁.int h₁.rad
  have hs : specMapOfRingHom₂ (ψ.comp φ) = specMapOfRingHom₂ ψ ≫ specMapOfRingHom₂ φ := by
    simp [specMapOfRingHom₂, CommRingCat.ofHom_comp, Spec.map_comp]
  have hpt : ∀ (y : GPt (Sp R)) (w : Sp y.Ω ⟶ Sp R), w ≫ specMapOfRingHom₂ φ = y.x →
      y.pt ∈ (PrimeSpectrum.zeroLocus (J : Set R))ᶜ →
      (GPt.mk (Ω := y.Ω) w).pt ∈ (PrimeSpectrum.zeroLocus (J : Set R))ᶜ := by
    intro y w hw hy
    refine (hpre _).1 ?_
    have : y.pt = PrimeSpectrum.comap φ (w (IsLocalRing.closedPoint y.Ω)) := by
      simp only [GPt.pt, ← hw]; rfl
    change PrimeSpectrum.comap φ (w (IsLocalRing.closedPoint y.Ω)) ∈ _
    rw [← this]; exact hy
  have key : ∀ y : GPt (Sp R), y.pt ∈ (PrimeSpectrum.zeroLocus (J : Set R))ᶜ →
      ¬ l ∣ Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ ψ = y.x} →
      ¬ l ∣ Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ φ = y.x} →
      Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ (ψ.comp φ) = y.x} =
        Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ φ = y.x} * Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ ψ = y.x} := by
    intro y hy n₂ n₁
    have c₂ : Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ ψ = y.x} ≠ 0 := fun e => n₂ (e ▸ dvd_zero l)
    have c₁ : Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ φ = y.x} ≠ 0 := fun e => n₁ (e ▸ dvd_zero l)
    rw [hs]
    exact card_comp _ _ _ _ (Nat.finite_of_card_ne_zero c₁)
      (fun w => h₂.cst (GPt.mk (Ω := y.Ω) w.1) y (hpt y w.1 w.2 hy) hy) c₂
  have hW : ∃ W : (Sp R).Opens, (W : Set (Sp R)) = (PrimeSpectrum.zeroLocus (J : Set R))ᶜ :=
    ⟨⟨_, (PrimeSpectrum.isClosed_zeroLocus (J : Set R)).isOpen_compl⟩, rfl⟩
  obtain ⟨W₀, hW₀⟩ := hW
  have nd : ∀ (θ : R →+* R), HenselianContraction l J h θ → ∀ y : GPt (Sp R), y.pt ∈ (PrimeSpectrum.zeroLocus (J : Set R))ᶜ →
      ¬ l ∣ Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ θ = y.x} := fun θ c y hy =>
    (c.etp.2 W₀ hW₀).2 y (by rw [SetLike.mem_coe.symm, hW₀]; exact hy)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hJ : ∀ x ∈ J.map ψ, EtaleDuality.IsIntegralOverIdealPow J 2 x := by
      refine EtaleDuality.IntegralClosureOfIdeal.span J 2 _ ?_
      rintro _ ⟨b, hb, rfl⟩
      exact h₂.int b hb
    have h3 := EtaleDuality.IntegralDependenceIteration.trans hJ _ _ (EtaleDuality.IntegralClosureOfIdeal.map_int ψ J _ _ _ le_rfl (h₁.int a ha))
    exact EtaleDuality.IntegralClosureOfIdeal.anti J _ 2 _ (by norm_num) h3
  · rw [← Ideal.map_map]
    refine h₂.rad.trans (Ideal.radical_le_radical_iff.2 ?_)
    refine (Ideal.map_mono h₁.rad).trans ((Ideal.map_radical_le ψ).trans ?_)
    exact le_rfl
  · exact (h₁.ass.map ψ).trans h₂.ass
  · have f₁ := h₁.etp.1
    have f₂ := h₂.etp.1
    refine ⟨by rw [hs]; infer_instance, fun W hWU => ?_⟩
    refine ⟨?_, fun y hy => ?_⟩
    · have e₁ := (h₁.etp.2 W hWU).1
      have hW' : ((specMapOfRingHom₂ φ ⁻¹ᵁ W : (Sp R).Opens) : Set (Sp R)) = (PrimeSpectrum.zeroLocus (J : Set R))ᶜ := by
        ext p
        change (specMapOfRingHom₂ φ) p ∈ (W : Set (Sp R)) ↔ _
        rw [hWU]
        exact hpre p
      have e₂ := (h₂.etp.2 _ hW').1
      rw [hs, morphismRestrict_comp]
      exact @Etale.etale_comp _ _ _ _ _ e₂ e₁
    · have hy' : y.pt ∈ (PrimeSpectrum.zeroLocus (J : Set R))ᶜ := by
        have h4 : y.pt ∈ (W : Set (Sp R)) := hy
        rw [hWU] at h4; exact h4
      rw [key y hy' (nd ψ h₂ y hy') (nd φ h₁ y hy')]
      intro hd
      rcases (Nat.Prime.dvd_mul hl).1 hd with h3 | h3
      · exact nd φ h₁ y hy' h3
      · exact nd ψ h₂ y hy' h3
  · intro y y' hy hy'
    rw [key y hy (nd ψ h₂ y hy) (nd φ h₁ y hy), key y' hy' (nd ψ h₂ y' hy') (nd φ h₁ y' hy'),
      h₁.cst y y' hy hy', h₂.cst y y' hy hy']

end PushoutKernelContraction

theorem rPow : ContractionIterates := by
  intro l R _ J h φ hl hc m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using hc
  | succ k _ ih =>
    have := PushoutKernelContraction.henselianContraction_comp hl hc ih
    rwa [pow_succ]

end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp GPt)
noncomputable section
namespace UnitaryCusps
namespace CoverFibreEquiv

theorem range_sub {S : SmallScheme₂} (U : S.Opens) (y : GPt S) (h : y.pt ∈ U) :
    Set.range y.x ⊆ Set.range U.ι := by
  rintro _ ⟨t, rfl⟩
  rw [EtaleDuality.GeometricFibreCardinality.spec_field_eq_closedPoint₂ t, U.range_ι]
  exact h

def fibEquiv {S S' : SmallScheme₂} (f : S' ⟶ S) (U : S.Opens) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ S)
    (v : Sp Ω ⟶ U.toScheme) (hv : v ≫ U.ι = x) :
    {z : Sp Ω ⟶ S' // z ≫ f = x} ≃ {z : Sp Ω ⟶ (f ⁻¹ᵁ U).toScheme // z ≫ (f ∣_ U) = v} :=
  have h := isPullback_morphismRestrict f U
  { toFun := fun z => ⟨h.lift v z.1 (by rw [hv, z.2]), h.lift_fst _ _ _⟩
    invFun := fun w => ⟨w.1 ≫ (f ⁻¹ᵁ U).ι, by
      rw [Category.assoc, ← h.w, ← Category.assoc, w.2, hv]⟩
    left_inv := fun z => Subtype.ext (h.lift_snd _ _ _)
    right_inv := fun w => Subtype.ext (h.hom_ext (by rw [h.lift_fst, w.2]) (h.lift_snd _ _ _)) }

end CoverFibreEquiv

theorem sCst : FiniteEtaleDegreeConstant := by
  intro S S' f _ U he hI y y' hy hy'
  have : Etale (f ∣_ U) := he
  have : PreconnectedSpace U.toScheme := EtaleDuality.PreconnectedOfIdempotents.preconnectedSpace_of_idempotent_trivial U hI
  have e := CoverFibreEquiv.fibEquiv f U y.x (IsOpenImmersion.lift U.ι y.x (CoverFibreEquiv.range_sub U y hy))
    (IsOpenImmersion.lift_fac _ _ _)
  have e' := CoverFibreEquiv.fibEquiv f U y'.x (IsOpenImmersion.lift U.ι y'.x (CoverFibreEquiv.range_sub U y' hy'))
    (IsOpenImmersion.lift_fac _ _ _)
  rw [Nat.card_congr e, Nat.card_congr e']
  exact EtaleDuality.GeometricFibreCardinality.fib_card_eq _ _ _

end UnitaryCusps
end
end
section
open TensorProduct
noncomputable section
namespace UnitaryCusps
namespace SeparationGluingBaseChange
section mods
variable {A D D' L M N : Type} [CommRing A] [AddCommGroup D] [Module A D] [AddCommGroup D'] [Module A D']
  [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

theorem kerLoc [Module.Flat A D'] (φ : D →ₗ[A] D') (g : A) [IsLocalizedModule (Submonoid.powers g) φ]
    {u : L →ₗ[A] M} {V : M →ₗ[A] N} (hex : Function.Exact u V) (x : D ⊗[A] M) (hx : V.lTensor D x = 0) :
    ∃ (n : ℕ) (y : D ⊗[A] L), g ^ n • x = u.lTensor D y := by
  have ex := Module.Flat.lTensor_exact D' hex
  have h1 : V.lTensor D' (φ.rTensor M x) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, hx, map_zero]
  obtain ⟨y', hy'⟩ := (ex _).1 h1
  have inst : IsLocalizedModule (Submonoid.powers g) (φ.rTensor L) :=
    inferInstanceAs (IsLocalizedModule (Submonoid.powers g) (AlgebraTensorModule.rTensor A L φ))
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers g) (φ.rTensor L) y'
  simp only [Submonoid.smul_def] at hs
  have h2 : φ.rTensor M ((s : A) • x) = φ.rTensor M (u.lTensor D y) := by
    rw [← LinearMap.comp_apply (φ.rTensor M), LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply, ← hs, map_smul, map_smul, hy']
  have inst2 : IsLocalizedModule (Submonoid.powers g) (φ.rTensor M) :=
    inferInstanceAs (IsLocalizedModule (Submonoid.powers g) (AlgebraTensorModule.rTensor A M φ))
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers g) h2
  obtain ⟨n, hn⟩ := (c * s).2
  refine ⟨n, (c : A) • y, ?_⟩
  simp only [Submonoid.smul_def] at hc
  rw [map_smul, ← hc, smul_smul, ← Submonoid.coe_mul, ← hn]

theorem lTensor_pi_eq_zero {T ι : Type} [AddCommGroup T] [Module A T] [Fintype ι] [DecidableEq ι] (V : ι → M →ₗ[A] N)
    (x : T ⊗[A] M) (h : ∀ i, (V i).lTensor T x = 0) : (LinearMap.pi V).lTensor T x = 0 := by
  apply (TensorProduct.piRight A A T (fun _ : ι => N)).injective
  have key : ∀ y : T ⊗[A] M, TensorProduct.piRight A A T (fun _ : ι => N) ((LinearMap.pi V).lTensor T y) =
      fun i => (V i).lTensor T y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => funext i; simp
    | tmul a b => funext i; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]; funext i; simp
  rw [key, map_zero]
  funext i
  exact h i
end mods

theorem locFlat {A D : Type} [CommRing A] [CommRing D] [Algebra A D] (g : A)
    (h : (Localization.awayMap (algebraMap A D) g).Flat) :
    Module.Flat A (Localization.Away (algebraMap A D g)) ∧
      IsLocalizedModule (Submonoid.powers g)
        (IsScalarTower.toAlgHom A D (Localization.Away (algebraMap A D g))).toLinearMap := by
  constructor
  · have h0 : (algebraMap A (Localization.Away g)).Flat :=
      RingHom.Flat.holdsForLocalizationAway _ g
    have h1 := RingHom.Flat.comp h0 h
    have h2 : (Localization.awayMap (algebraMap A D) g).comp (algebraMap A (Localization.Away g)) =
        algebraMap A (Localization.Away (algebraMap A D g)) := by
      rw [IsScalarTower.algebraMap_eq A D (Localization.Away (algebraMap A D g))]
      exact IsLocalization.map_comp _
    rw [h2] at h1
    exact RingHom.flat_algebraMap_iff.mp h1
  · rw [isLocalizedModule_iff_isLocalization]
    have : Algebra.algebraMapSubmonoid D (Submonoid.powers g) = Submonoid.powers (algebraMap A D g) :=
      Submonoid.map_powers _ _
    rw [this]
    infer_instance

section push
open CategoryTheory
variable {S X Y P Q : Type} [CommRing S] [CommRing X] [CommRing Y] [CommRing P] [CommRing Q]
  {u : S →+* X} {v : S →+* Y} {i : X →+* P} {j : Y →+* P}

theorem baseChangeRing_hom_ext (h : UniformisedCompactification.IsRingBaseChange u v i j) {α β : P →+* Q} (h1 : α.comp i = β.comp i) (h2 : α.comp j = β.comp j) :
    α = β := by
  have : CommRingCat.ofHom α = CommRingCat.ofHom β := IsPushout.hom_ext h
    (by ext x; exact congrArg (fun φ : X →+* Q => φ x) h1) (by ext x; exact congrArg (fun φ : Y →+* Q => φ x) h2)
  exact congrArg CommRingCat.Hom.hom this

theorem baseChangeRing_exists_desc (h : UniformisedCompactification.IsRingBaseChange u v i j) (α : X →+* Q) (β : Y →+* Q) (w : α.comp u = β.comp v) :
    ∃ τ : P →+* Q, τ.comp i = α ∧ τ.comp j = β := by
  refine ⟨(h.desc (CommRingCat.ofHom α) (CommRingCat.ofHom β) (by ext x; exact congrArg (fun φ : S →+* Q => φ x) w)).hom,
    ?_, ?_⟩
  · exact congrArg CommRingCat.Hom.hom (h.inl_desc _ _ _)
  · exact congrArg CommRingCat.Hom.hom (h.inr_desc _ _ _)

theorem baseChangeRing_exists_equiv {P' : Type} [CommRing P'] {i' : X →+* P'} {j' : Y →+* P'} (h : UniformisedCompactification.IsRingBaseChange u v i j)
    (h' : UniformisedCompactification.IsRingBaseChange u v i' j') : ∃ ψ : P ≃+* P', ψ.toRingHom.comp i = i' ∧ ψ.toRingHom.comp j = j' := by
  let e := h.isoPushout ≪≫ h'.isoPushout.symm
  refine ⟨e.commRingCatIsoToRingEquiv, ?_, ?_⟩
  · have : CommRingCat.ofHom i ≫ e.hom = CommRingCat.ofHom i' := by
      simp only [e, Iso.trans_hom, Iso.symm_hom]
      rw [← Category.assoc, IsPushout.inl_isoPushout_hom h, IsPushout.inl_isoPushout_inv h']
    exact congrArg CommRingCat.Hom.hom this
  · have : CommRingCat.ofHom j ≫ e.hom = CommRingCat.ofHom j' := by
      simp only [e, Iso.trans_hom, Iso.symm_hom]
      rw [← Category.assoc, IsPushout.inr_isoPushout_hom h, IsPushout.inr_isoPushout_inv h']
    exact congrArg CommRingCat.Hom.hom this
end push

theorem baseChangeRing_tensorProduct (A D C : Type) [CommRing A] [CommRing D] [CommRing C] [Algebra A D] [Algebra A C] :
    UniformisedCompactification.IsRingBaseChange (algebraMap A C) (algebraMap A D) (Algebra.TensorProduct.includeRight : C →ₐ[A] D ⊗[A] C).toRingHom
      Algebra.TensorProduct.includeLeftRingHom :=
  (CommRingCat.isPushout_tensorProduct A D C).flip
end SeparationGluingBaseChange
end UnitaryCusps
end
end
section
open TensorProduct
noncomputable section
namespace UnitaryCusps
namespace SeparationGluingBaseChange
open UniformisedCompactification (IsRingBaseChange invariantSubring₂)

theorem memInv {Δ E : Type} [Group Δ] [CommRing E] {H : Subgroup Δ} {a : Δ → E →+* E} {x : E} :
    x ∈ invariantSubring₂ H a ↔ ∀ δ ∈ H, a δ x = x := by
  simp [UniformisedCompactification.invariantSubring₂, Subring.mem_iInf, RingHom.mem_eqLocus]

theorem locInv {Δ A D T C F E : Type} [Group Δ] [Finite Δ] [CommRing A] [CommRing D] [CommRing T] [CommRing C]
    [CommRing F] [CommRing E] (H : Subgroup Δ) (aC : Δ → C →+* C) (aF : Δ → F →+* F) (π : A →+* D)
    (p : A →+* T) (ι : T →+* C) (c : C →+* F) (f : D →+* F) (g : A) (hι : Function.Injective ι)
    (hr : ι.range = invariantSubring₂ H aC) (hH : ∀ δ ∈ H, (aF δ).comp c = c.comp (aC δ) ∧ (aF δ).comp f = f)
    (hfl : (Localization.awayMap π g).Flat) (hf : f.comp π = c.comp (ι.comp p)) (hL : IsPushoutAwayFrom π (ι.comp p) c f g)
    (e : T →+* E) (d : D →+* E) (hE : IsRingBaseChange p π e d) (θ : E →+* F) (θe : θ.comp e = c.comp ι)
    (θd : θ.comp d = f) :
    (∀ x, θ x = 0 → ∃ N : ℕ, e (p g) ^ N * x = 0) ∧
      ∀ y, (∀ δ ∈ H, aF δ y = y) → ∃ (N : ℕ) (x : E), θ x = c (ι (p g)) ^ N * y := by
  letI : Algebra A D := π.toAlgebra
  letI : Algebra A T := p.toAlgebra
  letI : Algebra A C := (ι.comp p).toAlgebra
  obtain ⟨hF1, hF2⟩ := locFlat (A := A) (D := D) g hfl
  let ιA : T →ₐ[A] C := { ι with commutes' := fun _ => rfl }
  obtain ⟨ψ, ψe, ψd⟩ := baseChangeRing_exists_equiv (baseChangeRing_tensorProduct A D T) hE
  obtain ⟨θc, θcr, θcl⟩ := baseChangeRing_exists_desc (baseChangeRing_tensorProduct A D C) c f hf.symm
  let iR : C →ₐ[A] D ⊗[A] C := Algebra.TensorProduct.includeRight
  let iT : T →ₐ[A] D ⊗[A] T := Algebra.TensorProduct.includeRight
  let j : D ⊗[A] T →ₐ[A] D ⊗[A] C := Algebra.TensorProduct.map (AlgHom.id A D) ιA
  have hj : ∀ z, j z = ιA.toLinearMap.lTensor D z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hθ : θ.comp ψ.toRingHom = θc.comp j.toRingHom := by
    apply baseChangeRing_hom_ext (baseChangeRing_tensorProduct A D T)
    · ext z
      have h1 : θc (iR (ι z)) = c (ι z) := RingHom.congr_fun θcr (ι z)
      have h2 : θ (e z) = c (ι z) := RingHom.congr_fun θe z
      have h3 : ψ (iT z) = e z := RingHom.congr_fun ψe z
      show θ (ψ (iT z)) = θc (j (iT z))
      rw [h3, h2, ← h1]
      rfl
    · ext z
      have h1 : θc (z ⊗ₜ 1) = f z := RingHom.congr_fun θcl z
      have h2 : θ (d z) = f z := RingHom.congr_fun θd z
      have h3 : ψ (z ⊗ₜ 1) = d z := RingHom.congr_fun ψd z
      show θ (ψ (z ⊗ₜ 1)) = θc (j (z ⊗ₜ 1))
      rw [h3, h2, ← h1]
      simp [j]
  have smulE : ∀ (n : ℕ) (z : D ⊗[A] T), ψ (g ^ n • z) = e (p g) ^ n * ψ z := by
    intro n z
    rw [Algebra.smul_def, map_mul, map_pow, ← iT.commutes g]
    have h3 : ψ (iT (p g)) = e (p g) := RingHom.congr_fun ψe (p g)
    rw [map_pow]
    exact congrArg (· ^ n * ψ z) h3
  have smulC' : ∀ (n : ℕ) (z : D ⊗[A] C), g ^ n • z = iR (ι (p g)) ^ n * z := by
    intro n z
    rw [Algebra.smul_def, map_pow, ← iR.commutes]
    rfl
  have smulC : ∀ (n : ℕ) (z : D ⊗[A] C), θc (g ^ n • z) = c (ι (p g)) ^ n * θc z := by
    intro n z
    rw [smulC', map_mul, map_pow]
    have h1 : θc (iR (ι (p g))) = c (ι (p g)) := RingHom.congr_fun θcr _
    rw [h1]
  have LP := hL.2 (D ⊗[A] C) _ _ (baseChangeRing_tensorProduct A D C) θc θcr θcl
  constructor
  · intro x hx
    obtain ⟨x₀, rfl⟩ := ψ.surjective x
    have h1 : θc (j x₀) = 0 := by
      rw [← hx]
      exact (RingHom.congr_fun hθ x₀).symm
    obtain ⟨N, hN⟩ := LP.2 _ h1
    have h2 : ιA.toLinearMap.lTensor D (g ^ N • x₀) = 0 := by
      rw [← hj, map_smul, smulC']
      exact hN
    obtain ⟨n, y, hy⟩ := kerLoc (IsScalarTower.toAlgHom A D (Localization.Away (algebraMap A D g))).toLinearMap g
      ((LinearMap.exact_zero_iff_injective PUnit ιA.toLinearMap).2 hι) _ h2
    refine ⟨n + N, ?_⟩
    rw [← smulE, pow_add, mul_smul, hy]
    simp
  · intro y hy
    obtain ⟨N, xc, hxc⟩ := LP.1 y
    have fixT : ∀ δ ∈ H, ∀ t : T, aC δ (ι t) = ι t := fun δ hδ t => memInv.1 (hr ▸ ⟨t, rfl⟩) δ hδ
    let aA : H → C →ₐ[A] C := fun δ => { aC δ with commutes' := fun a => fixT δ δ.2 (p a) }
    let aT : H → D ⊗[A] C →ₐ[A] D ⊗[A] C := fun δ => Algebra.TensorProduct.map (AlgHom.id A D) (aA δ)
    have hT : ∀ δ z, aT δ z = (aA δ).toLinearMap.lTensor D z := by
      intro δ z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    have eqv : ∀ δ : H, ∀ z, θc (aT δ z) = aF δ (θc z) := by
      intro δ
      have : θc.comp (aT δ).toRingHom = (aF δ).comp θc := by
        apply baseChangeRing_hom_ext (baseChangeRing_tensorProduct A D C)
        · ext z
          have h1 : ∀ w, θc (iR w) = c w := RingHom.congr_fun θcr
          show θc (aT δ (iR z)) = aF δ (θc (iR z))
          have : aT δ (iR z) = iR (aC δ z) := by simp [aT, iR, aA]
          rw [this, h1, h1]
          exact (RingHom.congr_fun (hH δ δ.2).1 z).symm
        · ext z
          have h1 : θc (z ⊗ₜ 1) = f z := RingHom.congr_fun θcl z
          show θc (aT δ (z ⊗ₜ 1)) = aF δ (θc (z ⊗ₜ 1))
          have : aT δ (z ⊗ₜ 1) = z ⊗ₜ 1 := by simp [aT]
          rw [this, h1]
          exact (RingHom.congr_fun (hH δ δ.2).2 z).symm
      exact RingHom.congr_fun this
    have cg : ∀ δ ∈ H, aF δ (c (ι (p g))) = c (ι (p g)) := fun δ hδ => by
      rw [← RingHom.comp_apply, (hH δ hδ).1, RingHom.comp_apply, fixT δ hδ]
    have kill : ∀ δ : H, ∃ M : ℕ, iR (ι (p g)) ^ M * (aT δ xc - xc) = 0 := by
      intro δ
      apply LP.2
      rw [map_sub, eqv, hxc, map_mul, map_pow, RingHom.comp_apply, cg δ δ.2, hy δ δ.2, sub_self]
    choose M hM using kill
    haveI : Fintype H := Fintype.ofFinite H
    classical
    obtain ⟨x', hx'⟩ : ∃ x', x' = (g ^ (∑ δ, M δ)) • xc := ⟨_, rfl⟩
    have fix : ∀ δ, aT δ x' = x' := by
      intro δ
      have hle : M δ ≤ ∑ δ, M δ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ δ)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have h0 : g ^ (∑ δ, M δ) • (aT δ xc - xc) = 0 := by
        rw [hk, pow_add, mul_comm, mul_smul, smulC' (M δ), hM δ, smul_zero]
      rw [smul_sub, sub_eq_zero] at h0
      rw [hx', map_smul]
      exact h0
    let V : H → C →ₗ[A] C := fun δ => (aA δ).toLinearMap - LinearMap.id
    have hV : (LinearMap.pi V).lTensor D x' = 0 := lTensor_pi_eq_zero V x' fun δ => by
      rw [LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply, ← hT, fix, LinearMap.id_apply, sub_self]
    have hex : Function.Exact ιA.toLinearMap (LinearMap.pi V) := by
      intro z
      constructor
      · intro hz
        have hz' : z ∈ invariantSubring₂ H aC := memInv.2 fun δ hδ => by
          have := congrFun hz ⟨δ, hδ⟩
          simpa [V, sub_eq_zero, aA] using this
        rw [← hr] at hz'
        obtain ⟨t, ht⟩ := hz'
        exact ⟨t, ht⟩
      · rintro ⟨t, rfl⟩
        funext δ
        simp [V, aA, ιA, fixT δ δ.2]
    obtain ⟨n, y₀, hy₀⟩ := kerLoc (IsScalarTower.toAlgHom A D (Localization.Away (algebraMap A D g))).toLinearMap g
      hex x' hV
    refine ⟨n + (∑ δ, M δ) + N, ψ y₀, ?_⟩
    have : θ (ψ y₀) = θc (j y₀) := RingHom.congr_fun hθ y₀
    rw [this, hj, ← hy₀, hx', smulC, smulC, hxc, RingHom.comp_apply]
    ring
end SeparationGluingBaseChange
end UnitaryCusps
end
end
section
open TensorProduct
noncomputable section
namespace UnitaryCusps
namespace SeparationGluingBaseChange

theorem piRapp {A T N ι : Type} [CommRing A] [AddCommGroup T] [Module A T] [AddCommGroup N] [Module A N]
    [Fintype ι] [DecidableEq ι] (z : T ⊗[A] (ι → N)) (i : ι) :
    TensorProduct.piRight A A T (fun _ : ι => N) z i = (LinearMap.proj i : (ι → N) →ₗ[A] N).lTensor T z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

section flat
variable {A T D : Type} [CommRing A] [CommRing T] [CommRing D] [Algebra A T] [Algebra A D] [Module.Flat A T]

theorem isSeparatedForCover_tensorProduct (G : Finset A) (h : IsSeparatedForCover (algebraMap A D) G) : IsSeparatedForCover (algebraMap A (T ⊗[A] D)) G := by
  intro y hy
  classical
  choose! N hN using hy
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = ∑ g ∈ G, N g := ⟨_, rfl⟩
  have hk : ∀ g ∈ G, g ^ N₀ • y = 0 := by
    intro g hg
    have hle : N g ≤ N₀ := hN₀ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add, mul_comm, mul_smul, Algebra.smul_def (g ^ N g), map_pow, hN g hg, smul_zero]
  let V : G → D →ₗ[A] D := fun g => ((g : A) ^ N₀) • LinearMap.id
  have hinj : Function.Injective (LinearMap.pi V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    apply h z
    intro g hg
    refine ⟨N₀, ?_⟩
    have := congrFun hz ⟨g, hg⟩
    rw [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, map_pow] at this
    exact this
  have hV : (LinearMap.pi V).lTensor T y = 0 := lTensor_pi_eq_zero V y fun g => by
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply]
    exact hk g g.2
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact T ((LinearMap.exact_zero_iff_injective PUnit _).2 hinj) y).1 hV
  rw [← hw]
  simp

theorem hasFractionGluing_tensorProduct (G : Finset A) (h : HasFractionGluing (algebraMap A D) G) : HasFractionGluing (algebraMap A (T ⊗[A] D)) G := by
  intro N y hy
  classical
  have hy' : ∀ q : G × G, ∃ M : ℕ,
      ((q.1 : A) * q.2) ^ M • ((q.2 : A) ^ N • y q.1 - (q.1 : A) ^ N • y q.2) = 0 := by
    intro q
    obtain ⟨M, hM⟩ := hy q.1 q.1.2 q.2 q.2.2
    exact ⟨M, by simpa [Algebra.smul_def, map_mul, map_pow] using hM⟩
  choose M hM using hy'
  obtain ⟨M₀, hM₀d⟩ : ∃ M₀, M₀ = ∑ q, M q := ⟨_, rfl⟩
  have hM₀ : ∀ q : G × G, ((q.1 : A) * q.2) ^ M₀ • ((q.2 : A) ^ N • y q.1 - (q.1 : A) ^ N • y q.2) = 0 := by
    intro q
    have hle : M q ≤ M₀ := hM₀d ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add, mul_comm, mul_smul, hM q, smul_zero]
  let W : G × G → (G → D) →ₗ[A] D := fun q => ((q.1 : A) * q.2) ^ M₀ •
    (((q.2 : A) ^ N) • LinearMap.proj q.1 - ((q.1 : A) ^ N) • LinearMap.proj q.2)
  let z := (TensorProduct.piRight A A T (fun _ : G => D)).symm (fun g => y g)
  have hz : ∀ g : G, (LinearMap.proj g : (G → D) →ₗ[A] D).lTensor T z = y g := by
    intro g
    rw [← piRapp]
    simp [z]
  have hW : (LinearMap.pi W).lTensor T z = 0 := lTensor_pi_eq_zero W z fun q => by
    simp only [W, LinearMap.lTensor_smul, LinearMap.lTensor_sub, LinearMap.smul_apply, LinearMap.sub_apply, hz]
    exact hM₀ q
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map (LinearMap.pi W)) z).1 hW
  have key : ∀ w : T ⊗[A] (LinearMap.ker (LinearMap.pi W)), ∃ x : T ⊗[A] D, ∀ g : G, ∃ M : ℕ,
      (g : A) ^ M • ((g : A) ^ N • x -
        ((LinearMap.proj g : (G → D) →ₗ[A] D) ∘ₗ (LinearMap.ker (LinearMap.pi W)).subtype).lTensor T w) = 0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, fun g => ⟨0, by simp⟩⟩
    | tmul t k =>
      have hk : ∀ q : G × G, W q k = 0 := fun q => congrFun (LinearMap.mem_ker.1 k.2) q
      obtain ⟨x, hx⟩ := h N (fun a => if ha : a ∈ G then (k : G → D) ⟨a, ha⟩ else 0) (by
        intro g hg g' hg'
        refine ⟨M₀, ?_⟩
        have := hk (⟨g, hg⟩, ⟨g', hg'⟩)
        simp only [W, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply, Algebra.smul_def,
          map_mul, map_pow] at this
        simpa [hg, hg'] using this)
      refine ⟨t ⊗ₜ x, fun g => ?_⟩
      obtain ⟨M, hM⟩ := hx g g.2
      refine ⟨M, ?_⟩
      have h2 : (g : A) ^ M • ((g : A) ^ N • x - (k : G → D) g) = 0 := by
        simpa [Algebra.smul_def, g.2] using hM
      simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply]
      rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_smul, h2,
        TensorProduct.tmul_zero]
    | add a b ha hb =>
      obtain ⟨xa, hxa⟩ := ha
      obtain ⟨xb, hxb⟩ := hb
      refine ⟨xa + xb, fun g => ?_⟩
      obtain ⟨Ma, hMa⟩ := hxa g
      obtain ⟨Mb, hMb⟩ := hxb g
      refine ⟨Ma + Mb, ?_⟩
      rw [map_add, smul_add, add_sub_add_comm, smul_add]
      have e1 : (g : A) ^ (Ma + Mb) • ((g : A) ^ N • xa -
          ((LinearMap.proj g : (G → D) →ₗ[A] D) ∘ₗ (LinearMap.ker (LinearMap.pi W)).subtype).lTensor T a) = 0 := by
        rw [pow_add, mul_comm, mul_smul, hMa, smul_zero]
      have e2 : (g : A) ^ (Ma + Mb) • ((g : A) ^ N • xb -
          ((LinearMap.proj g : (G → D) →ₗ[A] D) ∘ₗ (LinearMap.ker (LinearMap.pi W)).subtype).lTensor T b) = 0 := by
        rw [pow_add, mul_smul, hMb, smul_zero]
      rw [e1, e2, add_zero]
  obtain ⟨x, hx⟩ := key w
  refine ⟨x, fun g hg => ?_⟩
  obtain ⟨M, hM⟩ := hx ⟨g, hg⟩
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hw, hz] at hM
  refine ⟨M, ?_⟩
  simpa [Algebra.smul_def] using hM
end flat
end SeparationGluingBaseChange
end UnitaryCusps
end
end
