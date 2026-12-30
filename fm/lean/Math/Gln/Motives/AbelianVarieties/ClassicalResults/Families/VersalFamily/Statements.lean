import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawTranslation

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ Same HaveSameReduction Near intMat Family IsPrimeOver IsFrob)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange IsForm IsRootSystem Ample Analytic law homAsPoint specAlongRingHom IsPowerMap)
open scoped ComplexConjugate

attribute [local instance] MvPolynomial.gradedAlgebra

def LCoords : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (n : ℕ),
  (∀ y : Spec (.of S) ⟶ PP R n, IsLocalRing S → ∃ P, IsCoords y P) ∧
  (∀ (T : Type) [CommRing T] (h : S →+* T) (y : Spec (.of S) ⟶ PP R n) P, IsCoords y P → IsCoords (sp h ≫ y) (h ∘ P)) ∧
  (∀ (φ : R →+* S) (P : Fin (n + 1) → S), (∃ i, IsUnit (P i)) → ∃ y : Spec (.of S) ⟶ PP R n, y ≫ ProjSpace.π R n = sp φ ∧ IsCoords y P) ∧
  ∀ (y y' : Spec (.of S) ⟶ PP R n) P P', IsCoords y P → IsCoords y' P' → y ≫ ProjSpace.π R n = y' ≫ ProjSpace.π R n →
    (y = y' ↔ ∃ c : Sˣ, P = (c : S) • P')

def PuncturedConeMap : Prop := ∀ (W : Type) [CommRing W] (n : ℕ) (x : Fin (n + 1) → W), Ideal.span (Set.range x) = ⊤ →
  ∃ c : Spec (.of W) ⟶ PP ℤ n, ∀ (S : Type) [CommRing S] [IsLocalRing S] (φ : W →+* S), IsCoords (sp φ ≫ c) (φ ∘ x)

def LOpenProj : Prop := ∀ (n : ℕ) (V : (PP ℤ n).Opens), ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin (n + 1)) ℤ),
  (∃ k, 0 < k ∧ ∀ i, (f i).IsHomogeneous k) ∧ ∀ (S : Type) [CommRing S] [IsLocalRing S] (y : Spec (.of S) ⟶ PP ℤ n) x, IsCoords y x →
    (⊤ ≤ y ⁻¹ᵁ V ↔ ∃ i, IsUnit (MvPolynomial.aeval x (f i)))

def LCover : Prop := ∀ (H : Scheme.{0}) (n : ℕ) (em : H ⟶ PP ℤ n) (V : H.Opens), IsImmersion em →
  ∃ (r m : ℕ) (f : Fin r → MvPolynomial (Fin (n + 1)) ℤ) (e : Fin (n + 1) ⊕ Fin r ≃ Fin m) (I : Ideal (MvPolynomial (Fin m) ℤ))
    (q : Spec (.of (MvPolynomial (Fin m) ℤ ⧸ I)) ⟶ H), ⊤ ≤ q ⁻¹ᵁ V ∧ IsCover em V f e I q

def AbelianSchemeFibreProperties : Prop := ∀ (g N : ℕ) (S : Type) [CommRing S] (X : Framed g N S), IsCommMonObj (toAbelianScheme X).X ∧ law (toAbelianScheme X).X = X.L ∧
  ∀ (k : Type) [Field k] (φ : S →+* k), Nonempty (Fibre (toAbelianScheme X) φ) ∧ ∀ F : Fibre (toAbelianScheme X) φ, SmoothOfRelativeDimension g F.B.X.hom ∧
    Ample F.B (F.pull X.pol) ∧ (F.pull X.pol).ClosedImmersionBySections F.B.X.hom ∧ (IsAlgClosed k → MainClauses.AbelianCuspForms.h0 F.B (F.pull X.pol) = N + 1 ∧
      ∀ (x : F.B.Pt) (y : SchemeHomOver (sp φ) X.f), y.1 = F.pt x → (Polarisation.MemKernel X.f X.L X.pol (sp φ) y ↔
        Nonempty ((Scheme.Modules.pullback (RiemannForm.translation F.B.X.hom (law F.B.X) (homAsPoint x))).obj (F.pull X.pol) ≅ F.pull X.pol)))

def LKernelCard : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (B : AV k) (𝓛 : B.X.left.Modules), Ample B 𝓛 → (MainClauses.AbelianCuspForms.h0 B 𝓛 : k) ≠ 0 →
  ∃ K : Subgroup B.Pt, Nat.card K = MainClauses.AbelianCuspForms.h0 B 𝓛 ^ 2 ∧
    ∀ x, x ∈ K ↔ Nonempty ((Scheme.Modules.pullback (RiemannForm.translation B.X.hom (law B.X) (homAsPoint x))).obj 𝓛 ≅ 𝓛)

def LType : Prop := ∀ (g N d : ℕ) (S k : Type) [CommRing S] [Field k] [IsAlgClosed k] (X : Framed g N S) (φ : S →+* k), N + 1 = d ^ g → (d : k) ≠ 0 →
  GoodAt (d ^ (2 * g)) X φ ∧ (∀ F : Fibre (toAbelianScheme X) φ, GoodAt d X φ ↔ OfType F.B (F.pull X.pol) g d) ∧
  (GoodAt d X φ ↔ ∀ y : SchemeHomOver (sp φ) X.f, X.L.nsmul (sp φ) d y = X.L.one (sp φ) → Polarisation.MemKernel X.f X.L X.pol (sp φ) y)

def GoodLocusOpen₂ : Prop := ∀ (g N d : ℕ) (S : Type) [CommRing S] [IsNoetherianRing S] (X : Framed g N S), N + 1 = d ^ g → IsUnit (d : S) → 0 < d →
  ∃ V : (Spec (.of S)).Opens, ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : S →+* k), ⊤ ≤ sp φ ⁻¹ᵁ V ↔ GoodAt d X φ

def LInvariant : Prop := ∀ (g N d : ℕ) (S : Type) [CommRing S] (X : Framed g N S),
  (∀ (T k : Type) [CommRing T] [Field k] (h : S →+* T) (Y : Framed g N T) (φ : T →+* k), FramedPolarisedAbelianScheme.IsPullback h X Y →
    (GoodAt d Y φ ↔ GoodAt d X (φ.comp h))) ∧
  (∀ (k : Type) [Field k] (X' : Framed g N S) (φ : S →+* k), X.Iso X' → GoodAt d X φ → GoodAt d X' φ) ∧
  ∀ (T : Type) [CommRing T] [IsLocalRing T] (h : S →+* T) (Y Y' : Framed g N T), FramedPolarisedAbelianScheme.IsPullback h X Y → Y'.Iso Y →
    FramedPolarisedAbelianScheme.IsPullback h X Y'

def LLocus : Prop := ∀ (g N d : ℕ) (H : Scheme.{0}) (π : H ⟶ Spec (.of ℤ)) (pt : PtMap g N π), N + 1 = d ^ g → 0 < d →
  FramedPolarisedAbelianScheme.IsFineModuli g N 1 H π pt → LocallyOfFinitePresentation π →
  ∃ V : H.Opens, ∀ (S : Type) [CommRing S] (X : Framed g N S), ⊤ ≤ pt.cl X ⁻¹ᵁ V ↔ Good d X

def VersalFamilyExists : Prop := ∀ g d : ℕ, 0 < d → ∃ U : Univ g d, Nonempty (Versal U)

def LVersal : Prop := ∀ (g d : ℕ) (U : Univ g d), Versal U → ∀ (S : Type) [CommRing S] [IsLocalRing S] (X : Framed g U.N S),
  (Good d X → ∃ φ : U.R →+* S, FramedPolarisedAbelianScheme.IsPullback φ U.𝒜 X) ∧
  ∀ (T : Type) [CommRing T] [Nontrivial T] (h : S →+* T) (Y : Framed g U.N T), Function.Surjective h →
    FramedPolarisedAbelianScheme.IsPullback h X Y → (Good d Y → Good d X) ∧ ∀ φ₀ : U.R →+* T, FramedPolarisedAbelianScheme.IsPullback φ₀ U.𝒜 Y →
    ∃ φ : U.R →+* S, h.comp φ = φ₀ ∧ FramedPolarisedAbelianScheme.IsPullback φ U.𝒜 X

def LOn : Prop := ∀ (g d : ℕ) (U : Univ g d), (∀ (S : Type) [CommRing S], Function.Injective (U.co : (U.R →+* S) → _)) ∧
  ∀ (K : Type) [Field K] [CharZero K], (∀ x : Fin U.m → K, (∀ f ∈ U.base, MvPolynomial.aeval x f = 0) ↔ ∃ φ : U.R →+* K, U.co φ = x) ∧
    ∀ (O : ValuationSubring K) (φ : U.R →+* K), (∀ i, U.co φ i ∈ O) → ∃ φ' : U.R →+* O, O.subtype.comp φ' = φ

def IsLevelPairingValueOverRing {O : Type} [CommRing O] (𝒳 : AbelianScheme O) (𝓛 : 𝒳.X.left.Modules) (n : ℕ) (x y : SchemeHomOver (𝟙 (Spec (.of O))) 𝒳.X.hom) (c : O) : Prop :=
  ∃ (hx : (law 𝒳.X).translate x ≫ (law 𝒳.X).schemeNsmul n = (law 𝒳.X).schemeNsmul n)
    (β : (Scheme.Modules.pullback ((law 𝒳.X).schemeNsmul n)).obj ((Scheme.Modules.pullback ((law 𝒳.X).translate y)).obj 𝓛) ≅
      (Scheme.Modules.pullback ((law 𝒳.X).schemeNsmul n)).obj 𝓛), ∀ (V : 𝒳.X.left.Opens) (s),
    (β.symm ≪≫ (RiemannForm.transportIso hx ((Scheme.Modules.pullback ((law 𝒳.X).translate y)).obj 𝓛)).symm ≪≫
        (Scheme.Modules.pullback ((law 𝒳.X).translate x)).mapIso β ≪≫ RiemannForm.transportIso hx 𝓛).hom.app V s =
      (𝒳.X.left.presheaf.map (homOfLE (le_top (a := V))).op (𝒳.X.hom.appTop ((Scheme.ΓSpecIso (.of O)).inv c))) • s

def LPairExists : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (𝒳 : AbelianScheme O) (𝓛 : 𝒳.X.left.Modules) (n : ℕ) x y,
  IsCommMonObj 𝒳.X → Scheme.Modules.IsInvertible 𝓛 → (law 𝒳.X).nsmul _ n x = (law 𝒳.X).one _ → (law 𝒳.X).nsmul _ n y = (law 𝒳.X).one _ →
  ∃ c, IsLevelPairingValueOverRing 𝒳 𝓛 n x y c

def LPairBase : Prop := ∀ (O k : Type) [CommRing O] [Field k] (𝒳 : AbelianScheme O) (𝓛 : 𝒳.X.left.Modules) (n : ℕ) x y c (h : O →+* k)
  (F : Fibre 𝒳 h) (x' y' : F.B.Pt), Scheme.Modules.IsInvertible 𝓛 → IsLevelPairingValueOverRing 𝒳 𝓛 n x y c → F.pt x' = sp h ≫ x.1 → F.pt y' = sp h ≫ y.1 →
  RiemannForm.IsLevelPairingValue F.B.X.hom (law F.B.X) (F.pull 𝓛) n (homAsPoint x') (homAsPoint y') (h c)

def WeilPairingValuePasses : Prop := ∀ (R O : Type) [CommRing R] [CommRing O] [IsDomain O] [IsLocalRing O] (𝒳 : AbelianScheme R) (𝓛 : 𝒳.X.left.Modules) (φ : R →+* O)
  (n : ℕ) (x y : specAlongRingHom φ ⟶ 𝒳.X), IsCommMonObj 𝒳.X → Scheme.Modules.IsInvertible 𝓛 → x ^ n = 1 → y ^ n = 1 →
  ∃ c : O, ∀ (k : Type) [Field k] (h : O →+* k) (ψ : R →+* k) (F : Fibre 𝒳 ψ) (x' y' : F.B.Pt), ψ = h.comp φ →
    F.pt x' = sp h ≫ x.left → F.pt y' = sp h ≫ y.left →
    RiemannForm.IsLevelPairingValue F.B.X.hom (law F.B.X) (F.pull 𝓛) n (homAsPoint x') (homAsPoint y') (h c)

variable (ℓ : ℕ) [Fact ℓ.Prime]

def LFormMove : Prop := ∀ (g : ℕ) (R O k k' : Type) [CommRing R] [CommRing O] [IsDomain O] [IsLocalRing O] [Field k] [IsAlgClosed k] [Field k']
  (𝒳 : AbelianScheme R) (𝓛 : 𝒳.X.left.Modules) (φ : R →+* O) (h : O →+* k) (h' : O →+* k') (ψ : R →+* k) (ψ' : R →+* k')
  (F : Fibre 𝒳 ψ) (F' : Fibre 𝒳 ψ') (S : Coord ℓ (g + g) F.B.Pt) (S' : Coord ℓ (g + g) F'.B.Pt) (ζ : ℕ → O) Ψ,
  IsCommMonObj 𝒳.X → Scheme.Modules.IsInvertible 𝓛 → Function.Injective h → (ℓ : k) ≠ 0 → ψ = h.comp φ → ψ' = h'.comp φ →
  Moves φ h h' F F' S S' → Form F.B S (F.pull 𝓛) (h ∘ ζ) Ψ → Form F'.B S' (F'.pull 𝓛) (h' ∘ ζ) Ψ

def HomomorphismMatrix : Prop := ∀ (g : ℕ) (M : Type) [Group M] (S : Coord ℓ (g + g) M), (∀ a b, cpt S (a + b) = cpt S a * cpt S b) ∧
  (∀ a b, cpt S a = cpt S b ↔ ‖a - b‖ ≤ 1) ∧ (∀ y, (∃ a, cpt S a = y) ↔ ∃ m : ℕ, y ^ ℓ ^ m = 1) ∧
  (∀ F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ], IsUnit F → ∃ T : Coord ℓ (g + g) M, ∀ a, cpt T a = cpt S (F.map (↑) *ᵥ a)) ∧
  (∀ (g' : ℕ) (F F' : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g') ℤ_[ℓ]), (∀ (a : HomologyBasisIndex g' → ℤ) (j : ℕ),
    cpt S (F.map (↑) *ᵥ fun i => a i / ℓ ^ j) = cpt S (F'.map (↑) *ᵥ fun i => a i / ℓ ^ j)) → F = F') ∧
  ∀ (g' : ℕ) (M' : Type) [Group M'] (T : Coord ℓ (g' + g') M') (u : M →* M'),
    ∃ F : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ_[ℓ], ∀ a, cpt T (F.map (↑) *ᵥ a) = u (cpt S a)

def LFormChange : Prop := ∀ (g : ℕ) (k : Type) [Field k] [IsAlgClosed k] (B : AV k) (S : Coord ℓ (g + g) B.Pt) (𝓛 : B.X.left.Modules) (ζ : ℕ → k),
  (ℓ : k) ≠ 0 → Scheme.Modules.IsInvertible 𝓛 → IsRootSystem ℓ ζ → (∃! Ψ, Form B S 𝓛 ζ Ψ) ∧ ∀ Ψ, Form B S 𝓛 ζ Ψ → Ψᵀ = -Ψ ∧
    (∀ (T : Coord ℓ (g + g) B.Pt) (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]), (∀ a, cpt T a = cpt S (F.map (↑) *ᵥ a)) → Form B T 𝓛 ζ (Fᵀ * Ψ * F)) ∧
    ∀ (ζ' : ℕ → k) (c : ℤ_[ℓ]), IsRootSystem ℓ ζ' → (∀ m, ζ m = ζ' m ^ c.appr m) → Form B S 𝓛 ζ' (c • Ψ)

def LSymplectic : Prop := ∀ (g : ℕ) (Ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]), Ψᵀ = -Ψ → IsUnit Ψ →
  ∃ F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ], IsUnit F ∧ Fᵀ * Ψ * F = J (Fin g) ℤ_[ℓ]

def TateModuleSymplecticBasis₂ : Prop := ∀ (g d : ℕ) (k : Type) [Field k] [IsAlgClosed k] (B : AV k) (𝓛 : B.X.left.Modules) (ζ : ℕ → k), (ℓ : k) ≠ 0 → ¬ ℓ ∣ d →
  OfType B 𝓛 g d → IsRootSystem ℓ ζ → ∃ S : Coord ℓ (g + g) B.Pt, Form B S 𝓛 ζ (J (Fin g) ℤ_[ℓ])

def LSpecial : Prop := ∀ (g : ℕ) (R O k k' : Type) [CommRing R] [CommRing O] [IsDomain O] [ValuationRing O] [Field k] [Algebra O k] [IsFractionRing O k]
  [Field k'] [IsAlgClosed k'] (𝒳 : AbelianScheme R) (φ : R →+* O) (h' : O →+* k') (ψ : R →+* k) (ψ' : R →+* k')
  (F : Fibre 𝒳 ψ) (F' : Fibre 𝒳 ψ') (S : Coord ℓ (g + g) F.B.Pt), IsCommMonObj 𝒳.X → SmoothOfRelativeDimension g F'.B.X.hom → IsUnit (ℓ : O) →
  ψ = (algebraMap O k).comp φ → ψ' = h'.comp φ → ∃ S' : Coord ℓ (g + g) F'.B.Pt, Moves φ (algebraMap O k) h' F F' S S'

def LVal : Prop := ∀ p v, IsPrimeOver p v → ∃ O : ValuationSubring Qbar, (∀ a, a ∈ O ↔ v a ≤ 1) ∧
  (∀ a : O, a ∈ IsLocalRing.maximalIdeal O ↔ v a < 1) ∧ (∀ n : ℕ, ¬ p ∣ n → IsUnit (n : O)) ∧
  (∀ (q : ℕ) (σ : GalQ), IsFrob v q σ → ∃ s : O →+* O, ∀ a, (s a : Qbar) = σ a ∧ s a - a ^ q ∈ IsLocalRing.maximalIdeal O) ∧
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p], ∃ h : O →+* k, RingHom.ker h = IsLocalRing.maximalIdeal O

def MeetIffSameReduction : Prop := ∀ (g d : ℕ) (U : Univ g d) p v (φ φ' : U.R →+* Qbar) (s t : Spec (.of Qbar) ⟶ U.𝒜.A) P Q, IsPrimeOver p v →
  Near v (U.co φ) (U.co φ') → s ≫ U.𝒜.f = sp φ → t ≫ U.𝒜.f = sp φ' → IsCoords (s ≫ U.𝒜.frame.toProj) P → IsCoords (t ≫ U.𝒜.frame.toProj) Q →
  (HaveSameReduction v P Q ↔ SameRed v s t)

def SpecialisationMatrixExists : Prop := ∀ (g d : ℕ) (U : Univ g d) ζ ε (C : Choice ℓ U ζ ε) p v (φ φ' : U.R →+* Qbar), IsRootSystem ℓ ζ → IsPrimeOver p v → p ≠ ℓ →
  Near v (U.co φ) (U.co φ') → ∃ F, C.IsRed v φ φ' F ∧ F ∈ symplecticGroup (Fin g) ℤ_[ℓ]

def LLinear : Prop := ∀ (g g' : ℕ) (B B' : AV ℂ) (u : Unif B g) (u' : Unif B' g') (Φ : B.X ⟶ B'.X), SmoothOfRelativeDimension g B.X.hom →
  SmoothOfRelativeDimension g' B'.X.hom → IsMonHom Φ → ∃ (f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) (L : E g →L[ℂ] E g'),
    (∀ a, L (u.period a) = u'.period (intMat ℝ f *ᵥ a)) ∧ ∀ w, u'.e (.ofAdd (L w)) = u.e (.ofAdd w) ≫ Φ

def ChowLatticeMapIsHomomorphism : Prop := ∀ (g g' : ℕ) (B B' : AV ℂ) (u : Unif B g) (u' : Unif B' g') (f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) (L : E g →L[ℂ] E g'),
  SmoothOfRelativeDimension g B.X.hom → SmoothOfRelativeDimension g' B'.X.hom → (∀ a, L (u.period a) = u'.period (intMat ℝ f *ᵥ a)) →
  ∃ Φ : B.X ⟶ B'.X, IsMonHom Φ ∧ ∀ w, u'.e (.ofAdd (L w)) = u.e (.ofAdd w) ≫ Φ

def ConjugateUniformisation₂ : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] (𝒳 : AbelianScheme R) (φ φ' : R →+* ℂ) (F : Fibre 𝒳 φ) (F' : Fibre 𝒳 φ') (u : Unif F.B g),
  φ' = (starRingEnd ℂ).comp φ → ∃ u' : Unif F'.B g, ∀ a, (∀ i, u'.period a i = conj (u.period a i)) ∧
    F'.pt (u'.e (.ofAdd (u'.period a))) = sp (starRingEnd ℂ) ≫ F.pt (u.e (.ofAdd (u.period a)))

def EmbeddingsDifferByEndomorphism : Prop := ∀ e e' : Qbar →+* ℂ, ∃ τ : ℂ →+* ℂ, τ.comp e = e'

def LBettiCoord : Prop := ∀ (g : ℕ) (B : AV ℂ) (u : Unif B g), ∃ S : Coord ℓ (g + g) B.Pt,
  (∀ (a : HomologyBasisIndex g → ℤ) (j : ℕ), cpt S (fun i => a i / ℓ ^ j) = u.e (.ofAdd (u.period fun i => a i / ℓ ^ j))) ∧
  ∀ (𝓛 : B.X.left.Modules) (d : ℕ) (ε : ℤ) (ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ), u.Normal 𝓛 d ε →
    (∀ a b, (inner ℂ (u.period a) (u.period b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) →
    Form B S 𝓛 (fun m => Complex.exp (2 * Real.pi * Complex.I / ℓ ^ m)) ((ε * d : ℤ_[ℓ]) • intMat ℤ_[ℓ] ψ)

def LGalBetti : Prop := ∀ (g d : ℕ) (U : Univ g d) ζ ε (C : Choice ℓ U ζ ε) (φ : U.R →+* Qbar),
  (∀ σ, ∃ F, C.IsGal σ φ F) ∧ ∀ e, ∃ F, C.IsBetti φ e F

def FrobeniusSemisimple₂ : Prop := ∀ (k : Type) [Field k] [Finite k] (A₀ : AV k) (B : AV (AlgebraicClosure k)) (pr : B.X.left ⟶ A₀.X.left) (π₀ : A₀.X ⟶ A₀.X)
  (π : B.X ⟶ B.X), IsBaseChange (algebraMap _ _) A₀.X B.X pr → IsPowerMap A₀ π₀ (Nat.card k) → π.left ≫ pr = pr ≫ π₀.left →
  ∀ (n : ℕ) (S : Coord ℓ n B.Pt) (F : Matrix (Fin n) (Fin n) ℚ_[ℓ]), (ℓ : AlgebraicClosure k) ≠ 0 → S.Induces S (· ≫ π) F →
  Module.End.IsSemisimple (Matrix.toLin' F)

def LWeilFinite : Prop := ∀ (g : ℕ) (R k : Type) [CommRing R] [Field k] [Finite k] (𝒳 : AbelianScheme R) (ψ : R →+* AlgebraicClosure k) (F : Fibre 𝒳 ψ)
  (S : Coord ℓ (g + g) F.B.Pt) (τ : AlgebraicClosure k →+* AlgebraicClosure k) (M : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]), (ℓ : k) ≠ 0 →
  (∀ x, τ x = x ^ Nat.card k) → τ.comp ψ = ψ → (∀ a, F.pt (cpt S (M.map (↑) *ᵥ a)) = sp τ ≫ F.pt (cpt S a)) →
  Module.End.IsSemisimple (toLin' (M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))) ∧
    ∃ P : ℤ[X], M.charpoly = P.map (Int.castRingHom _) ∧ ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = Nat.card k

def HWitness : Prop := ∀ d : ℕ, ¬ ℓ ∣ d → AppellHumbertWeilPairing d → Nonempty (Witness ℓ d)

def HThetaConj : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g : ℕ) (z), 0 < d → (W.family g).IsPointOfBase z → ∃ S : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ∀ a,
  ‖(W.family g).period (conj ∘ z) (intMat ℝ S *ᵥ a)‖ = ‖(W.family g).period z a‖ ∧
  Same (conj ∘ (W.family g).theta z ((W.family g).period z a))
    ((W.family g).theta (conj ∘ z) ((W.family g).period (conj ∘ z) (intMat ℝ S *ᵥ a)))

def HBasic : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g : ℕ), 0 < d →
  Algebra.Smooth ℚ (MvPolynomial (Fin (W.family g).m) ℚ ⧸ (W.family g).base) → Basic' (W.family g)

def WeilFrobeniusTheorems : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g : ℕ) p v x (f : ℕ) (σ : GalQ), IsPrimeOver p v → (W.family g).p₀ ≤ p → (W.family g).IsPointOfBase x →
  (∀ i, v (x i) ≤ 1) → IsFrob v (p ^ f) σ → σ ∘ x = x →
  Module.End.IsSemisimple (toLin' (((W.family g).gal σ x).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))) ∧
    ∃ P : ℤ[X], ((W.family g).gal σ x).charpoly = P.map (Int.castRingHom _) ∧ ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = p ^ f

def HRigid : Prop := ∀ (d : ℕ) (W : Witness ℓ d), Rigid' W.family

def HPairing : Prop := ∀ (d : ℕ) (W : Witness ℓ d), Pairing' W.family

def HAlgebraic : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g : ℕ) (K : Type) [Field K] [NumberField K] [Algebra K Qbar] (x : Fin (W.family g).m → K),
  (W.family g).IsPointOfBase x → ∃ (A : ShtukaTheory.Abelian.AbelianVariety K) (ρ : Representation ℚ_[ℓ] Gal(Qbar/K) (HomologyBasisIndex g → ℚ_[ℓ])),
    Nonempty (ShtukaTheory.Abelian.TateModule A ρ) ∧ ∀ (σ : Gal(Qbar/K)) (τ : GalQ), (∀ a, σ a = τ a) →
      ρ σ = toLin' (((W.family g).gal τ (algebraMap K Qbar ∘ x)).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))

variable {ℓ} in
structure Left {d : ℕ} (W : Witness ℓ d) : Prop where
  smooth (g) : 0 < g → Algebra.Smooth ℚ (MvPolynomial (Fin (W.family g).m) ℚ ⧸ (W.family g).base)
  level (g) : 0 < g → Family.Level (W.family g)
  masserWustholz (g) : 0 < g → ∃ C : ℕ, ∀ (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (x), (W.family g).IsPointOfBase x → (∀ i, x i ∈ K) →
    ∃ b : ℕ, 0 < b ∧ b ≤ C * (Module.finrank ℚ K * ShtukaTheory.Abelian.height x) ^ C ∧ ∀ (j : ℕ) (u : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]),
      (∀ σ ∈ K.fixingSubgroup, ∃ w, (W.family g).gal σ x * u - u * (W.family g).gal σ x = ℓ ^ j • w) →
      ∃ w, ∀ σ ∈ K.fixingSubgroup, Commute ((W.family g).gal σ x) (b • u + ℓ ^ j • w)
  lifts : ∃ bound : ℕ → ℕ → ℝ, (∀ (g : ℕ) {ε : ℝ}, 0 < ε → ∀ᶠ p : ℕ in Filter.atTop, bound g p ≤ (p : ℝ) ^ ε) ∧
    ∀ {p v P} (e : Qbar →+* ℂ), IsPrimeOver p v → ShtukaTheory.Abelian.Ordinary p P →
      ∃ j : ℝ[X], P.map (Int.castRingHom ℝ) ∣ j ^ 2 + 1 ∧ ∀ g, 0 < g → (W.family g).p₀ ≤ p →
        ∀ D : ShtukaTheory.Abelian.DeligneModule g p P j, ∃ x f, (W.family g).IsLift D v e x f ∧ ShtukaTheory.Abelian.height x ≤ bound g p
  curves (g) : 0 < g → (W.family g).HasCurves

theorem moduli'_of (h₁ : HBasic ℓ) (h₂ : WeilFrobeniusTheorems ℓ) (h₃ : HRigid ℓ) (h₄ : HPairing ℓ) (h₅ : HAlgebraic ℓ) {d : ℕ} (hd : 0 < d)
    (W : Witness ℓ d) (h : Left W) : ∃ M : Moduli' ℓ, M.HasCurves := by
  obtain ⟨bound, hb, hD⟩ := h.lifts
  exact ⟨⟨W.family, fun hg => h₁ d W _ hd (h.smooth _ hg), fun hg => h.level _ hg,
    fun hg => ⟨fun a b c e f k => h₂ d W _ _ _ _ _ _ a b c e f k, h.masserWustholz _ hg⟩, h₃ d W, h₄ d W,
    fun K _ _ _ x _ hx => h₅ d W _ K x hx, bound, hb, hD⟩, h.curves⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
