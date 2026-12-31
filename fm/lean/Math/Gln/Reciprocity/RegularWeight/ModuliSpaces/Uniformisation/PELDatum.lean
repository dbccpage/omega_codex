import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS)
open _root_.UnitaryShimuraModels.AbS
noncomputable section
namespace IwahoriModel
structure UnitaryPELSetting (F : Type) [Field F] [NumberField F] [IsCMField F] : Type 1 where
  k : Type
  [fk : Field k]
  [nk : NumberField k]
  D : IwahoriModel.SG.Dat k
  eO : D.O ≃+* 𝓞 F
  orderEquiv_star : ∀ b, ((eO (star b) : 𝓞 F) : F) = star ((eO b : 𝓞 F) : F)
  eV : D.V ≃+ (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  eV_lin : ∀ (b : D.O) y, eV (b • y) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (eO b : F) • eV y
  eG : D.G ≃* GUa F
  groupEquiv_smul : ∀ (δ : D.G) y, eV (δ • y) = ((eG δ).1.val *ᵥ eV y)
  ξ : F
  ξ_star : star ξ = -ξ
  ξ_im : ∀ w : InfinitePlace F, 0 < (w.embedding ξ).im
  χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt
  χ_rat : ∀ a : F, χ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a) = ((Algebra.trace ℚ F a : ℚ) : UnitaryShimuraModels.RatModInt)
  χ_int : ∀ z : AutomorphicRepresentationsGL.FiniteAdeles₄ F, (∀ v, Valued.v (z v) ≤ 1) → χ z = 0
  ψ_eq : ∀ y y', D.ψ y y' = χ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ξ * (star (eV y) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ eV y')))
  Λ_open : IsOpen (eV '' (D.Λ : Set D.V))
  Λ_cpt : IsCompact (eV '' (D.Λ : Set D.V))
  sC : 𝓞 k →+* ℂ
  sC_inj : Function.Injective sC
  emb : D.I ≃ (F →+* ℂ)
  emb_eq : ∀ j (b : D.O), sC (D.τ j b) = emb j ((eO b : 𝓞 F) : F)
attribute [instance] UnitaryPELSetting.fk UnitaryPELSetting.nk
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def rationalToAdelicVector (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F := fun i => algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (y i)
def archimedeanEmbeddingVector (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ := fun w i => w.embedding (y i)
def FrameComplexStructure₂ (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ :=
  I • ((2 : ℂ) • (Z w * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ) - 1)
def IsUniformisedBy (c : UnitaryPELSetting F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) : Prop :=
  ∃ (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : _) (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)),
    UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e ∧ (∀ v, jR (fun w => FrameComplexStructure₂ Z w *ᵥ v w) = -(I • jR v)) ∧
    (∀ y, jR (archimedeanEmbeddingVector y) ∈ Γ ↔ c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y) ∈ c.D.Λ) ∧ (∀ z ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector y) = z) ∧
    ∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y))).1 = (e.symm (jR (archimedeanEmbeddingVector y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1
abbrev rationalToAdelicGL₂ (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ
def PtOf (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (S : IwahoriModel.SG.Sh i c.sC) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F)
    (y : Sp ℂ ⟶ S.X) : Prop := y ≫ S.f = 𝟙 _ ∧
  ∃ (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (o : IwahoriModel.SG.NaiveModuliObject i ℂ), IwahoriModel.SG.IsImageAtLevel i p o ∧ IsUniformisedBy c p Z x ∧ y ≫ S.c = S.pt (RingHom.id ℂ) o
def UnitarySettingExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F →
  (∃ a : 𝓞 F, (a : F) + star (a : F) = 1 ∧ ∃ m : ℤ, (a : F) * star (a : F) = m) → Nonempty (UnitaryPELSetting F)
def ComplexPointsUniformised : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC),
  UnitaryLift.Unr F → ∃ Z x, UnitaryCusps.IsNeg Z ∧ IsUniformisedBy c p Z x
def UniformisationSurjective : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F),
  UnitaryCusps.IsNeg Z → ∃ p, IsUniformisedBy c p Z x
def UnIff : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (p p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC)
  (Z Z' : UnitaryCusps.InfiniteFrame F) (x x' : GUa F) (δ : c.D.G), UnitaryCusps.IsNeg Z → UnitaryCusps.IsNeg Z' → IsUniformisedBy c p Z x → IsUniformisedBy c p' Z' x' →
  (IwahoriModel.SG.Rel δ p p' ↔ ∃ γ ∈ GUq F, (∃ h : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct h ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h) ∧
    x'.1 = rationalToAdelicGL₂ γ * x.1 * (c.eG δ).1)
def UniformisationHolomorphicLift : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D)
  (S : IwahoriModel.SG.Sh i c.sC) (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ)
  [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T] (y : Sp T ⟶ S.X) (σ₀ : T →ₐ[ℂ] ℂ),
  y ≫ S.f = specMapOfRingHom₂ (algebraMap ℂ T) → UnitaryLift.Unr F → ∃ (ch : UnitaryShimuraModels.Chart T e σ₀) (x : GUa F) (v : (Fin e → ℂ) → UnitaryCusps.InfiniteFrame F),
    DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
    ∀ z ∈ Metric.ball 0 ch.r, UnitaryCusps.IsNeg (v z) ∧ PtOf c i S (v z) x (specMapOfRingHom₂ (ch.σ z).toRingHom ≫ y)
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable (F) in
abbrev HermitianDomain : Type := {ζ : UnitaryCusps.PlacewiseMatrix F // UnitaryCusps.InDom ζ}
def moebiusAction (g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (ζ : UnitaryCusps.PlacewiseMatrix F) : UnitaryCusps.PlacewiseMatrix F := fun w =>
  ((g.map w.embedding).toBlocks₁₁ * ζ w + (g.map w.embedding).toBlocks₁₂) *
    ((g.map w.embedding).toBlocks₂₁ * ζ w + (g.map w.embedding).toBlocks₂₂)⁻¹
def Kof (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) : Subgroup (GUa F) := (i.K).map c.eG.toMonoidHom
def UniformisationQuotientInputs : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D)
  (S : IwahoriModel.SG.Sh i c.sC), UnitaryLift.Unr F →
  ∃ (_ : MulAction (GUq F) (HermitianDomain F)) (_ : MulAction (GUq F) (GUa F ⧸ Kof c i))
    (u : HermitianDomain F → (GUa F ⧸ Kof c i) → UniformisedCohomology.Pts S.f),
    UniformisedCohomology.Unif S.f (GUq F) (HermitianDomain F) (GUa F ⧸ Kof c i) u ∧ UniformisedCohomology.Orient (GUq F) (HermitianDomain F) ∧
    (∀ (γ : GUq F) (ζ : HermitianDomain F), (γ • ζ).1 = moebiusAction γ.1.val ζ.1) ∧
    (∀ (γ : GUq F) (x : GUa F), ∃ h : rationalToAdelicGL₂ γ.1 * x.1 ∈ GUa F, γ • (x : GUa F ⧸ Kof c i) = ((⟨_, h⟩ : GUa F) : GUa F ⧸ Kof c i)) ∧
    ∀ ζ (x : GUa F), PtOf c i S (UnitaryCusps.standardFrame ζ.1) x (u ζ x).1
def HkU : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i i' : IwahoriModel.SG.Lev c.D)
  (S : IwahoriModel.SG.Sh i c.sC) (S' : IwahoriModel.SG.Sh i' c.sC) (δ : c.D.G) (a : S'.X ⟶ S.X),
  (∀ (p p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (o : IwahoriModel.SG.NaiveModuliObject i' ℂ) (o' : IwahoriModel.SG.NaiveModuliObject i ℂ) (y : Sp ℂ ⟶ S'.X), IwahoriModel.SG.Rel δ p p' →
    IwahoriModel.SG.IsImageAtLevel i' p o → IwahoriModel.SG.IsImageAtLevel i p' o' → y ≫ S'.c = S'.pt (RingHom.id ℂ) o → y ≫ a ≫ S.c = S.pt (RingHom.id ℂ) o') →
  IwahoriModel.SG.Entry → ∀ Z (x : GUa F) y, UnitaryCusps.IsNeg Z → PtOf c i' S' Z x y → PtOf c i S Z (x * c.eG δ) (y ≫ a)
def SmU : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D)
  (S : IwahoriModel.SG.Sh i c.sC), UnitaryLift.Unr F → SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) S.f
def IsUniformisedPoint (c : UnitaryPELSetting F) {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R] {s₀ : 𝓞 c.k →+* R} (S : IwahoriModel.SG.Sh i s₀)
    (ψ : R →+* ℂ) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (y : Sp ℂ ⟶ S.X) : Prop := y ≫ S.f = specMapOfRingHom₂ ψ ∧
  ∃ (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (o : IwahoriModel.SG.NaiveModuliObject i ℂ), IwahoriModel.SG.IsImageAtLevel i p o ∧ IsUniformisedBy c p Z x ∧ y ≫ S.c = S.pt ψ o
def UniformisationAutomorphyFactor : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (R : Type)
  [CommRing R] [IsDedekindDomain R] (s₀ : 𝓞 c.k →+* R) (ψ : R →+* ℂ) (S : IwahoriModel.SG.Sh i s₀) (ω : UnitaryShimuraModels.Coc S.X)
  (_ : IwahoriModel.SG.HodgeBundleLieFrames S ω) (XC : EtaleCohomologyTheory.SmallScheme₂) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ S.X), UnitaryLift.Unr F → Function.Injective s₀ →
  Function.Injective ψ → ψ.comp s₀ = c.sC → i.Ok s₀ → 4 * Rank.r + 10 ≤ i.n → i.r = 0 → IsPullback b fC S.f (specMapOfRingHom₂ ψ) →
  ∃ (u : UnitaryCusps.Unif F fC ω b) (xj : u.J → GUa F), (∀ j Z, UnitaryCusps.IsNeg Z → IsUniformisedPoint c S ψ Z (xj j) (u.π j Z ≫ b)) ∧
    ∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F), γ ∈ u.Γ j ↔ γ ∈ GUq F ∧ ∃ k ∈ Kof c i, rationalToAdelicGL₂ γ * (xj j).1 = (xj j).1 * k.1
def IsReps (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) {J : Type} (x : J → GUa F) : Prop :=
  (∀ g : GUa F, ∃ j, ∃ γ ∈ GUq F, ∃ k ∈ Kof c i, g.1 = rationalToAdelicGL₂ γ * (x j).1 * k.1) ∧
  ∀ j j', ∀ γ ∈ GUq F, ∀ k ∈ Kof c i, (x j).1 = rationalToAdelicGL₂ γ * (x j').1 * k.1 → j = j'
def rationalLatticeSet (c : UnitaryPELSetting F) (x : GUa F) : Set (UnitaryLift.EvenUnitaryIndex Rank.r → F) := {y | c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y) ∈ c.D.Λ}
def coFr (Z : UnitaryCusps.InfiniteFrame F) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) : InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r → ℂ
  | (w, Sum.inl r) => ((fun s => v w (Sum.inl s)) -
      ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹) *ᵥ fun s => v w (Sum.inr s)) r
  | (w, Sum.inr r) => ((Z w)ᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star (v w))) r
def PhiAt (c : UnitaryPELSetting F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R]
    {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (a : ω.I) (y : Sp ℂ ⟶ S.X)
    (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (φ : ℂ) : Prop :=
  ∀ (χ : Γ(S.X, ω.U a) →+* ℂ) (v : IwahoriModel.SG.NaiveModuliObject i ℂ) (e₁ : v.X.Lie) (g : v.X.A ⟶ (o.u a).X.A)
    (bs : Fin c.D.g → e₁.V) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (t : UnitaryShimuraModels.AbS.Hom p.X v.X) (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : _)
    (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (d : p.X.Lie) (ℓ : d.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
    (Dt : d.V →ₗ[ℂ] e₁.V) (bs' : Fin c.D.g → d.V),
    y = specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec → (o.u a).IsNaiveObjectBaseChange χ v g → UnitaryShimuraModels.IsTangentBaseChange χ (o.d a) e₁ g (o.f a) bs → IwahoriModel.SG.IsLevelImageBy i p v t →
    UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e → (∀ z, jR (fun w => FrameComplexStructure₂ Z w *ᵥ z w) = -(I • jR z)) →
    (∀ z, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z))).1 =
      (e.symm (jR (archimedeanEmbeddingVector z) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) →
    UnitaryShimuraModels.IsLieDifferentialOfUniformization d Γ e ℓ → UnitaryShimuraModels.AbS.Lie.IsDifferentialOf d e₁ t Dt → (∀ r, Dt (bs' r) = bs r) →
    φ = (∏ w, ((Z w).toRows₂).det) * (Matrix.of fun r r' => coFr Z (jR.symm (ℓ (bs' r))) (ε r')).det
def CoverUniformisation : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i i' : IwahoriModel.SG.Lev c.D) (R : Type)
  [CommRing R] [IsDedekindDomain R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : IwahoriModel.SG.Sh i s₀) (S' : IwahoriModel.SG.Sh i' s₀)
  (p : S'.X ⟶ S.X) (ω : UnitaryShimuraModels.Coc S.X) (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (XC : EtaleCohomologyTheory.SmallScheme₂) (gC : XC ⟶ Sp ℂ) (b' : XC ⟶ S'.X)
  (J : Type) [Fintype J] (x : J → GUa F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r), UnitaryLift.Unr F → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) →
  (algebraMap R ℂ).comp s₀ = c.sC → i.Ok s₀ → i'.Ok s₀ → 4 * Rank.r + 10 ≤ i.n → 4 * Rank.r + 10 ≤ i'.n → i.r = 0 →
  i'.K ≤ i.K → IwahoriModel.SG.HeckePointDescription S S' 1 p → IsPullback b' gC S'.f (specMapOfRingHom₂ (algebraMap R ℂ)) → IsReps c i' x →
  ∃ (u : UnitaryCusps.Unif F gC ω (b' ≫ p)) (e : u.J ≃ J), (∀ j Z, UnitaryCusps.IsNeg Z → IsUniformisedPoint c S' (algebraMap R ℂ) Z (x (e j)) (u.π j Z ≫ b')) ∧
    (∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F), γ ∈ u.Γ j ↔ γ ∈ GUq F ∧ ∃ k ∈ Kof c i', rationalToAdelicGL₂ γ * (x (e j)).1 = (x (e j)).1 * k.1) ∧
    (∀ a j Z, UnitaryCusps.IsNeg Z → PhiAt c ε o a (u.π j Z ≫ b' ≫ p) Z (x (e j)) (u.φ a j Z)) ∧
    ∀ a j Z, UnitaryCusps.IsNeg Z → ¬ (⊤ ≤ (u.π j Z ≫ b' ≫ p) ⁻¹ᵁ ω.U a) → u.φ a j Z = 0
def AdaptU : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i i' : IwahoriModel.SG.Lev c.D)
  (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : IwahoriModel.SG.Sh i s₀)
  (S' : IwahoriModel.SG.Sh i' s₀) (ω : UnitaryShimuraModels.Coc S.X) (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (l : ℕ) (cor : UniformisedCompactification.Cor l S.f ω) (e : cor.Y ≅ S'.X)
  (π : i.K →* cor.Δ) (δ : c.D.G) (XC : EtaleCohomologyTheory.SmallScheme₂) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ S.X) (u : UnitaryCusps.Unif F fC ω b)
  (xj : u.J → GUa F) (j : u.J) (g' a : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (one : Fin Rank.r) (T : ℕ)
  (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r),
  UnitaryLift.Unr F → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) → (algebraMap R ℂ).comp s₀ = c.sC → i.Ok s₀ → i'.Ok s₀ →
  4 * Rank.r + 10 ≤ i.n → 4 * Rank.r + 10 ≤ i'.n → i.r = 0 → IsPullback b fC S.f (specMapOfRingHom₂ (algebraMap R ℂ)) →
  IsReps c i xj → (∀ j Z, UnitaryCusps.IsNeg Z → IsUniformisedPoint c S (algebraMap R ℂ) Z (xj j) (u.π j Z ≫ b)) →
  (∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F), γ ∈ u.Γ j ↔ γ ∈ GUq F ∧ ∃ k ∈ Kof c i, rationalToAdelicGL₂ γ * (xj j).1 = (xj j).1 * k.1) →
  (∀ a j Z, UnitaryCusps.IsNeg Z → PhiAt c ε o a (u.π j Z ≫ b) Z (xj j) (u.φ a j Z)) →
  (∀ a j Z, UnitaryCusps.IsNeg Z → ¬ (⊤ ≤ (u.π j Z ≫ b) ⁻¹ᵁ ω.U a) → u.φ a j Z = 0) →
  i'.K ≤ i.K → (∀ k ∈ i'.K, δ⁻¹ * k * δ ∈ i.K) →
  IwahoriModel.SG.HeckePointDescription S S' 1 (e.inv ≫ cor.p₁) → IwahoriModel.SG.HeckePointDescription S S' δ (e.inv ≫ cor.p₂) → Function.Surjective π →
  (∀ x, π x = 1 ↔ x.1 ∈ i'.K) → (∀ x : i.K, IwahoriModel.SG.HeckePointDescription S' S' (x.1⁻¹) (e.inv ≫ cor.σ (π x) ≫ e.hom)) →
  (∀ x : i.K, δ⁻¹ * x.1 * δ ∈ i.K → π x ∈ cor.Δ') → IwahoriModel.SG.ThetaDet o cor.p₁ cor.p₂ cor.θ → IwahoriModel.SG.ThetaRel S' o e cor.p₁ cor.p₂ cor.θ δ →
  UnitaryCusps.IsUni a → a.val = UnitaryCusps.cuspLeviElement g' one T → (c.eG δ).1 = ((xj j).1)⁻¹ * rationalToAdelicGL₂ a⁻¹ * (xj j).1 →
  (∀ γ ∈ u.Γ j, (∀ v, γ.val *ᵥ v ∈ UnitaryCusps.cuspSubspace g' one ↔ v ∈ UnitaryCusps.cuspSubspace g' one) →
    ∃ k ∈ Kof c i, rationalToAdelicGL₂ (a * γ * a⁻¹) * (xj j).1 = (xj j).1 * k.1) →
  cor.AdaptedR u j g' one T
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace «un-hol»
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem embStar (φ : F →+* ℂ) (a : F) : φ (star a) = (starRingEnd ℂ) (φ a) :=
  IsCMField.complexEmbedding_complexConj F φ a
theorem mapConjTranspose (φ : F →+* ℂ) {m n : Type} (A : Matrix m n F) : (A.map φ)ᴴ = Aᴴ.map φ := by
  ext i j; simp [conjTranspose_apply, embStar]
theorem map_standard_form (φ : F →+* ℂ) : (UnitaryCusps.Sfm F).map φ = UnitaryCusps.Sfm ℂ := by
  simp [UnitaryCusps.Sfm, fromBlocks_map]
theorem formMap (φ : F →+* ℂ) {g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F} {c : ℚ} (hc : gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * g = (c : F) • UnitaryLift.EvenFormMatrix Rank.r F) :
    (g.map φ)ᴴ * UnitaryCusps.Sfm ℂ * g.map φ = (c : ℂ) • UnitaryCusps.Sfm ℂ := by
  rw [mapConjTranspose, ← map_standard_form φ, ← Matrix.map_mul, ← Matrix.map_mul]
  change (gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * g).map φ = _
  rw [hc]; ext a b; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ratCast]; rfl
theorem frameComplexStructure_changeFrame (Z : UnitaryCusps.InfiniteFrame F) (h : UnitaryCusps.PlacewiseMatrix F) (w : InfinitePlace F) (hh : IsUnit (h w).det) :
    FrameComplexStructure₂ (UnitaryCusps.changeFrame₂ Z h) w = FrameComplexStructure₂ Z w := by
  simp only [FrameComplexStructure₂, UnitaryCusps.changeFrame₂]
  congr 3
  set A := Z w
  set H := h w
  have u1 : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ hh
  have u2 : (Hᴴ)⁻¹ * Hᴴ = 1 := Matrix.nonsing_inv_mul _ (by rw [det_conjTranspose]; exact hh.star)
  rw [conjTranspose_mul, show Hᴴ * Aᴴ * UnitaryCusps.Sfm ℂ * (A * H) = Hᴴ * (Aᴴ * UnitaryCusps.Sfm ℂ * A) * H by
    simp only [Matrix.mul_assoc], Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    show A * H * (H⁻¹ * ((Aᴴ * UnitaryCusps.Sfm ℂ * A)⁻¹ * (Hᴴ)⁻¹)) * (Hᴴ * Aᴴ) * UnitaryCusps.Sfm ℂ =
      A * (H * H⁻¹) * (Aᴴ * UnitaryCusps.Sfm ℂ * A)⁻¹ * ((Hᴴ)⁻¹ * Hᴴ) * Aᴴ * UnitaryCusps.Sfm ℂ by simp only [Matrix.mul_assoc],
    u1, u2, Matrix.mul_one, Matrix.mul_one]
theorem complexStructure_smul_eq_conj (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) {g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F} {c : ℚ} (hc0 : c ≠ 0)
    (hc : gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * g = (c : F) • UnitaryLift.EvenFormMatrix Rank.r F) (hg : IsUnit (g.map w.embedding).det)
    (hM : IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det) :
    FrameComplexStructure₂ (UnitaryCusps.actF g Z) w = g.map w.embedding * FrameComplexStructure₂ Z w * (g.map w.embedding)⁻¹ := by
  simp only [FrameComplexStructure₂, UnitaryCusps.actF]
  set G := g.map w.embedding
  set A := Z w
  set S := UnitaryCusps.Sfm ℂ
  set M := Aᴴ * S * A
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  have hGG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hg
  have e1 : (G * A)ᴴ * S * (G * A) = (c : ℂ) • M := by
    rw [conjTranspose_mul, show Aᴴ * Gᴴ * S * (G * A) = Aᴴ * (Gᴴ * S * G) * A by simp only [Matrix.mul_assoc],
      formMap _ hc, Matrix.mul_smul, Matrix.smul_mul]
  have e2 : Gᴴ * S = (c : ℂ) • (S * G⁻¹) := by
    calc Gᴴ * S = (Gᴴ * S * G) * G⁻¹ := by rw [Matrix.mul_assoc _ G, hGG, Matrix.mul_one]
      _ = _ := by rw [formMap _ hc, Matrix.smul_mul]
  have e3 : ((c : ℂ) • M)⁻¹ = (c : ℂ)⁻¹ • M⁻¹ := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc', one_smul, Matrix.nonsing_inv_mul _ hM])
  have key : G * A * ((c : ℂ) • M)⁻¹ * (G * A)ᴴ * S = G * (A * M⁻¹ * Aᴴ * S) * G⁻¹ := by
    rw [e3, conjTranspose_mul]
    calc _ = (c : ℂ)⁻¹ • (G * A * M⁻¹ * Aᴴ * (Gᴴ * S)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc', one_smul]; simp only [Matrix.mul_assoc]
  rw [e1, key]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hGG]
theorem isUnitForm {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (w : InfinitePlace F) :
    IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det := by
  have := (hZ w).det_pos.ne'
  rw [det_neg, Fintype.card_fin] at this
  exact isUnit_iff_ne_zero.2 fun h => this (by rw [h, mul_zero])
theorem negAct {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hγ : γ ∈ GUq F) {h : UnitaryCusps.PlacewiseMatrix F}
    (hh : ∀ w, IsUnit (h w).det) : UnitaryCusps.IsNeg (UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h) := by
  obtain ⟨c, hc0, hc⟩ := hγ
  intro w
  simp only [UnitaryCusps.changeFrame₂, UnitaryCusps.actF]
  rw [conjTranspose_mul, conjTranspose_mul, show (h w)ᴴ * ((Z w)ᴴ * (γ.val.map w.embedding)ᴴ) * UnitaryCusps.Sfm ℂ *
    (γ.val.map w.embedding * Z w * h w) = (h w)ᴴ * ((Z w)ᴴ * ((γ.val.map w.embedding)ᴴ * UnitaryCusps.Sfm ℂ *
    γ.val.map w.embedding) * Z w) * h w by simp only [Matrix.mul_assoc], formMap _ hc, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, show -((h w)ᴴ * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w) * h w) =
    (h w)ᴴ * -((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w) * h w by simp]
  exact ((hZ w).conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (hh w)))).smul
    (by rw [← Complex.ofReal_ratCast]; exact Complex.zero_lt_real.2 (by exact_mod_cast hc0))
end «un-hol»
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def arithmeticStabilizer (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (x : GUa F) : Subgroup (GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) where
  carrier := {γ | γ ∈ GUq F ∧ ∃ k ∈ Kof c i, rationalToAdelicGL₂ γ * x.1 = x.1 * k.1}
  one_mem' := ⟨(GUq F).one_mem, 1, (Kof c i).one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, k, hk, e⟩ ⟨hb, l, hl, f⟩
    refine ⟨(GUq F).mul_mem ha hb, k * l, (Kof c i).mul_mem hk hl, ?_⟩
    rw [show rationalToAdelicGL₂ (a * b) = rationalToAdelicGL₂ a * rationalToAdelicGL₂ b from map_mul _ a b, Subgroup.coe_mul, mul_assoc, f, ← mul_assoc, e, mul_assoc]
  inv_mem' := by
    rintro a ⟨ha, k, hk, e⟩
    refine ⟨(GUq F).inv_mem ha, k⁻¹, (Kof c i).inv_mem hk, ?_⟩
    rw [show rationalToAdelicGL₂ a⁻¹ = (rationalToAdelicGL₂ a)⁻¹ from map_inv _ a, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
def rationalLatticeModule (c : UnitaryPELSetting F) (x : GUa F) : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex Rank.r → F) := Submodule.span (𝓞 F) (rationalLatticeSet c x)
def StabiliserIsCongruence : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (x : GUa F),
  UnitaryLift.Unr F → 4 * Rank.r + 10 ≤ i.n → i.r = 0 → UnitaryCusps.Arith (arithmeticStabilizer c i x) (rationalLatticeModule c x) i.n
def StabiliserIsCongruenceTorsion : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (x : GUa F),
  UnitaryLift.Unr F → 4 * Rank.r + 10 ≤ i.n → UnitaryCusps.Arith (arithmeticStabilizer c i x) (rationalLatticeModule c x) i.n
namespace UniformizedPointChoice
open Classical in
def pick {α : Sort*} (P : α → Prop) (d : α) : α := if h : ∃ a, P a then h.choose else d
theorem pick_spec {α : Sort*} {P : α → Prop} (d : α) (h : ∃ a, P a) : P (pick P d) := by
  unfold pick; rw [dif_pos h]; exact h.choose_spec
variable {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R] {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀}
  {ψ : R →+* ℂ}
theorem isUnit_discriminant_of_comp (hψ : ψ.comp s₀ = c.sC) (ok : i.Ok s₀) : IsUnit (c.sC c.D.dis) := by
  rw [← hψ]; exact ok.2.2.map ψ
theorem pt_eq (ui : UnIff) (lc : IwahoriModel.SG.LevelStructureCalculus) (hd : IsUnit (c.sC c.D.dis)) {Z Z' : UnitaryCusps.InfiniteFrame F} {x x' : GUa F}
    {y y' : Sp ℂ ⟶ S.X} (hZ : UnitaryCusps.IsNeg Z) (hZ' : UnitaryCusps.IsNeg Z') (hy : IsUniformisedPoint c S ψ Z x y) (hy' : IsUniformisedPoint c S ψ Z' x' y')
    (h : ∃ γ ∈ GUq F, (∃ h : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct h ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h) ∧
      ∃ k ∈ Kof c i, x'.1 = rationalToAdelicGL₂ γ * x.1 * k.1) : y = y' := by
  obtain ⟨-, p, o, hl, hu, hc⟩ := hy
  obtain ⟨-, p', o', hl', hu', hc'⟩ := hy'
  obtain ⟨γ, hγ, hZh, k, hk, hx⟩ := h
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 hk
  have hr := (ui F c p p' Z Z' x x' a hZ hZ' hu hu').2 ⟨γ, hγ, hZh, hx⟩
  have hi := ((lc _ c.D ℂ c.sC i hd).2.2 p p' o o' hl hl').2 ⟨a, ha, hr⟩
  have := S.cl
  rw [← cancel_mono S.c, hc, hc']
  exact (S.pt_iff ψ o o').2 hi
theorem rel_of_pt (ui : UnIff) (lc : IwahoriModel.SG.LevelStructureCalculus) (hd : IsUnit (c.sC c.D.dis)) {Z Z' : UnitaryCusps.InfiniteFrame F} {x x' : GUa F}
    {y : Sp ℂ ⟶ S.X} (hZ : UnitaryCusps.IsNeg Z) (hZ' : UnitaryCusps.IsNeg Z') (hy : IsUniformisedPoint c S ψ Z x y) (hy' : IsUniformisedPoint c S ψ Z' x' y) :
    ∃ γ ∈ GUq F, (∃ h : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct h ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h) ∧
      ∃ k ∈ Kof c i, x'.1 = rationalToAdelicGL₂ γ * x.1 * k.1 := by
  obtain ⟨-, p, o, hl, hu, hc⟩ := hy
  obtain ⟨-, p', o', hl', hu', hc'⟩ := hy'
  have hi : o.Iso o' := (S.pt_iff ψ o o').1 (hc.symm.trans hc')
  obtain ⟨a, ha, hr⟩ := ((lc _ c.D ℂ c.sC i hd).2.2 p p' o o' hl hl').1 hi
  obtain ⟨γ, hγ, hZh, hx⟩ := (ui F c p p' Z Z' x x' a hZ hZ' hu hu').1 hr
  exact ⟨γ, hγ, hZh, c.eG a, Subgroup.mem_map_of_mem _ ha, hx⟩
theorem pt_ex (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (hψ : ψ.comp s₀ = c.sC)
    (hi : Function.Injective ψ) (hd : IsUnit (c.sC c.D.dis)) {Z : UnitaryCusps.InfiniteFrame F} (x : GUa F) (hZ : UnitaryCusps.IsNeg Z) :
    ∃ y, IsUniformisedPoint c S ψ Z x y := by
  obtain ⟨p, hu⟩ := us F c Z x hZ
  obtain ⟨o, hl⟩ := en _ c.D ℂ c.sC i p
  have ha : o.Adm (ψ.comp s₀) := by rw [hψ]; exact ((lc _ c.D ℂ c.sC i hd).1 o).2 ⟨p, hl⟩
  obtain ⟨y, hy⟩ := (S.adm ψ o hi).2 ha
  refine ⟨y, ?_, p, o, hl, hu, hy⟩
  show y ≫ S.c ≫ S.π = _
  rw [← Category.assoc, hy, S.pt_over]
end UniformizedPointChoice
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
noncomputable section
namespace IwahoriModel
def PhiIn : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i i' : IwahoriModel.SG.Lev c.D) (R : Type)
  [CommRing R] [IsDedekindDomain R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : IwahoriModel.SG.Sh i s₀) (S' : IwahoriModel.SG.Sh i' s₀)
  (p : S'.X ⟶ S.X) (ω : UnitaryShimuraModels.Coc S.X) (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (XC : EtaleCohomologyTheory.SmallScheme₂) (gC : XC ⟶ Sp ℂ) (b' : XC ⟶ S'.X)
  (J : Type) [Fintype J] (x : J → GUa F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) (π : J → UnitaryCusps.InfiniteFrame F → (Sp ℂ ⟶ XC)),
  UnitaryLift.Unr F → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) →
  (algebraMap R ℂ).comp s₀ = c.sC → i.Ok s₀ → i'.Ok s₀ → 4 * Rank.r + 10 ≤ i.n → 4 * Rank.r + 10 ≤ i'.n → i.r = 0 →
  i'.K ≤ i.K → IwahoriModel.SG.HeckePointDescription S S' 1 p → IsPullback b' gC S'.f (specMapOfRingHom₂ (algebraMap R ℂ)) → IsReps c i' x →
  (∀ j Z, UnitaryCusps.IsNeg Z → π j Z ≫ gC = 𝟙 _ ∧ IsUniformisedPoint c S' (algebraMap R ℂ) Z (x j) (π j Z ≫ b')) →
  (∀ j j' Z Z', UnitaryCusps.IsNeg Z → UnitaryCusps.IsNeg Z' → (π j Z = π j' Z' ↔
    j = j' ∧ ∃ γ ∈ arithmeticStabilizer c i' (x j), ∃ h, UnitaryCusps.placeDetProduct h ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h)) →
  ∃ φ : ω.I → J → UnitaryCusps.InfiniteFrame F → ℂ,
    (∀ a j Z, UnitaryCusps.IsNeg Z → PhiAt c ε o a (π j Z ≫ b' ≫ p) Z (x j) (φ a j Z)) ∧
    (∀ a j Z, UnitaryCusps.IsNeg Z → ¬ (⊤ ≤ (π j Z ≫ b' ≫ p) ⁻¹ᵁ ω.U a) → φ a j Z = 0) ∧
    (∀ a j Z, UnitaryCusps.IsNeg Z → ⊤ ≤ (π j Z ≫ b' ≫ p) ⁻¹ᵁ ω.U a → φ a j Z ≠ 0) ∧
    (∀ a j Z h, UnitaryCusps.IsNeg Z → UnitaryCusps.placeDetProduct h ≠ 0 → φ a j (UnitaryCusps.changeFrame₂ Z h) = UnitaryCusps.placeDetProduct h ^ 2 * φ a j Z) ∧
    (∀ a j Z, UnitaryCusps.IsNeg Z → ∀ γ ∈ arithmeticStabilizer c i' (x j), φ a j (UnitaryCusps.actF γ.val Z) = φ a j Z) ∧
    (∀ a a' j Z (h : ⊤ ≤ (π j Z ≫ b' ≫ p) ⁻¹ᵁ (ω.U a ⊓ ω.U a')), UnitaryCusps.IsNeg Z →
      φ a j Z = evalAt _ _ h (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a')) * φ a' j Z) ∧
    (∀ (a : ω.I) (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ)
      [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T] (y : Sp T ⟶ XC) (σ₀ : T →ₐ[ℂ] ℂ),
      y ≫ gC = specMapOfRingHom₂ (algebraMap ℂ T) → ⊤ ≤ (y ≫ b' ≫ p) ⁻¹ᵁ ω.U a →
      ∃ (ch : UnitaryShimuraModels.Chart T e σ₀) (j : J) (v : (Fin e → ℂ) → UnitaryCusps.InfiniteFrame F), DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
        DifferentiableOn ℂ (fun z => φ a j (v z)) (Metric.ball 0 ch.r) ∧
        ∀ z ∈ Metric.ball 0 ch.r, UnitaryCusps.IsNeg (v z) ∧ π j (v z) = specMapOfRingHom₂ (ch.σ z).toRingHom ≫ y) ∧
    ∀ a, ∃ (c₀ : Γ(XC, (b' ≫ p) ⁻¹ᵁ ω.U a)) (T : Finset Γ(XC, (b' ≫ p) ⁻¹ᵁ ω.U a)) (N : ℕ) (C : ℝ),
      c₀ ∈ nonZeroDivisors Γ(XC, (b' ≫ p) ⁻¹ᵁ ω.U a) ∧ ∀ j Z (h : ⊤ ≤ π j Z ⁻¹ᵁ ((b' ≫ p) ⁻¹ᵁ ω.U a)), UnitaryCusps.IsNeg Z →
        ‖φ a j Z‖ * ‖evalAt _ _ h c₀‖ ^ N ≤ C * (1 + ∑ s ∈ T, ‖evalAt _ _ h s‖) ^ N * UnitaryCusps.petF Z
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
noncomputable section
namespace IwahoriModel
namespace CoframeChangeOfFrame
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem rows₁_mul {m : Type} [Fintype m] (A : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) m ℂ) (B : Matrix m (Fin Rank.r) ℂ) :
    (A * B).toRows₁ = A.toRows₁ * B := by
  ext i j; simp [Matrix.toRows₁, Matrix.mul_apply]
theorem rows₂_mul {m : Type} [Fintype m] (A : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) m ℂ) (B : Matrix m (Fin Rank.r) ℂ) :
    (A * B).toRows₂ = A.toRows₂ * B := by
  ext i j; simp [Matrix.toRows₂, Matrix.mul_apply]
theorem coFr_inl {Z : UnitaryCusps.InfiniteFrame F} {h : UnitaryCusps.PlacewiseMatrix F} {w : InfinitePlace F} (hh : IsUnit (h w).det)
    (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (r : Fin Rank.r) : coFr (UnitaryCusps.changeFrame₂ Z h) v (w, Sum.inl r) = coFr Z v (w, Sum.inl r) := by
  have key : (Z w * h w).toRows₁ * ((Z w * h w).toRows₂)⁻¹ = (Z w).toRows₁ * ((Z w).toRows₂)⁻¹ := by
    rw [rows₁_mul, rows₂_mul, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (h w),
      mul_nonsing_inv _ hh, Matrix.one_mul]
  simp only [coFr, UnitaryCusps.changeFrame₂, key]
theorem coFr_inr (Z : UnitaryCusps.InfiniteFrame F) (h : UnitaryCusps.PlacewiseMatrix F) (w : InfinitePlace F) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ)
    (r : Fin Rank.r) : coFr (UnitaryCusps.changeFrame₂ Z h) v (w, Sum.inr r) = ∑ s, coFr Z v (w, Sum.inr s) * h w s r := by
  simp only [coFr, UnitaryCusps.changeFrame₂, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _
def placeBlockMatrix {n : ℕ} (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) (h : UnitaryCusps.PlacewiseMatrix F) : Matrix (Fin n) (Fin n) ℂ :=
  (blockDiagonal fun w => fromBlocks (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) 0 0 (h w)).submatrix
    (ε.trans (Equiv.prodComm _ _)) (ε.trans (Equiv.prodComm _ _))
theorem det_placeBlockMatrix {n : ℕ} (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) (h : UnitaryCusps.PlacewiseMatrix F) : (placeBlockMatrix ε h).det = UnitaryCusps.placeDetProduct h := by
  rw [placeBlockMatrix, det_submatrix_equiv_self, det_blockDiagonal, UnitaryCusps.placeDetProduct]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [det_fromBlocks_zero₂₁, det_one, one_mul]
theorem coFr_mat {n : ℕ} (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) {Z : UnitaryCusps.InfiniteFrame F} {h : UnitaryCusps.PlacewiseMatrix F}
    (hh : ∀ w, IsUnit (h w).det) (V : Fin n → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    (Matrix.of fun r r' => coFr (UnitaryCusps.changeFrame₂ Z h) (V r) (ε r')) = (Matrix.of fun r r' => coFr Z (V r) (ε r')) * placeBlockMatrix ε h := by
  ext r r'
  simp only [Matrix.of_apply, Matrix.mul_apply, placeBlockMatrix, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodComm_apply]
  rw [Fintype.sum_equiv ε _ (fun q => coFr Z (V r) q * blockDiagonal (fun w => fromBlocks (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) 0 0 (h w))
    q.swap (ε r').swap) (fun _ => rfl)]
  generalize ε r' = q
  obtain ⟨w', b⟩ := q
  rw [Fintype.sum_prod_type_right]
  simp only [Prod.swap_prod_mk, blockDiagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rcases b with b | b
  · rw [coFr_inl (hh w')]
    simp [Fintype.sum_sum_type, Matrix.one_apply]
  · rw [coFr_inr]
    simp [Fintype.sum_sum_type]
theorem coframe_det_change_weight {n : ℕ} (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) {Z : UnitaryCusps.InfiniteFrame F} {h : UnitaryCusps.PlacewiseMatrix F}
    (hd : UnitaryCusps.placeDetProduct h ≠ 0) (V : Fin n → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    (∏ w, ((UnitaryCusps.changeFrame₂ Z h w).toRows₂).det) * (Matrix.of fun r r' => coFr (UnitaryCusps.changeFrame₂ Z h) (V r) (ε r')).det =
      UnitaryCusps.placeDetProduct h ^ 2 * ((∏ w, ((Z w).toRows₂).det) * (Matrix.of fun r r' => coFr Z (V r) (ε r')).det) := by
  have hh : ∀ w, IsUnit (h w).det := fun w =>
    isUnit_iff_ne_zero.2 fun e => hd (Finset.prod_eq_zero (Finset.mem_univ w) e)
  rw [coFr_mat ε hh, det_mul, det_placeBlockMatrix]
  simp only [UnitaryCusps.changeFrame₂, rows₂_mul, det_mul, Finset.prod_mul_distrib, UnitaryCusps.placeDetProduct]
  ring
end CoframeChangeOfFrame
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open Classical in
def phiValue (c : UnitaryPELSetting F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R]
    {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (a : ω.I) (y : Sp ℂ ⟶ S.X)
    (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) : ℂ :=
  if PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1 then 0 else Classical.epsilon (PhiAt c ε o a y Z x)
namespace PhiValueChangeOfFrame
variable {c : UnitaryPELSetting F} {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r} {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} {o : IwahoriModel.SG.HodgeBundleLieFrames S ω} {a : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F}
theorem phiAt_of_zero_and_one (h : PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1) (φ : ℂ) : PhiAt c ε o a y Z x φ := by
  intro χ v e₁ g bs p t Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact absurd ((h.1 χ v e₁ g bs p t Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).trans
    (h.2 χ v e₁ g bs p t Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).symm) zero_ne_one
theorem phi_uniq (h : ¬ (PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1)) {φ φ' : ℂ} (h₁ : PhiAt c ε o a y Z x φ)
    (h₂ : PhiAt c ε o a y Z x φ') : φ = φ' := by
  by_contra hne
  have key : ∀ t, PhiAt c ε o a y Z x t := by
    intro t χ v e₁ g bs p t' Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact absurd ((h₁ χ v e₁ g bs p t' Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).trans
      (h₂ χ v e₁ g bs p t' Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).symm) hne
  exact h ⟨key 0, key 1⟩
theorem phiValue_spec (wd : ∃ φ, PhiAt c ε o a y Z x φ) : PhiAt c ε o a y Z x (phiValue c ε o a y Z x) := by
  unfold phiValue
  split_ifs with h
  · exact h.1
  · exact Classical.epsilon_spec wd
theorem top_of_fac {X : EtaleCohomologyTheory.SmallScheme₂} {U : X.Opens} (hU : IsAffineOpen U) {T : Type} [CommRing T] (χ : Γ(X, U) →+* T)
    {y : Sp T ⟶ X} (h : y = specMapOfRingHom₂ χ ≫ hU.fromSpec) : ⊤ ≤ y ⁻¹ᵁ U := by
  subst h
  intro z _
  have : hU.fromSpec ((specMapOfRingHom₂ χ) z) ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
  rw [hU.range_fromSpec] at this
  exact this
theorem phiValue_eq_zero_of_not_le (hn : ¬ (⊤ ≤ y ⁻¹ᵁ ω.U a)) : phiValue c ε o a y Z x = 0 := by
  have v : ∀ t, PhiAt c ε o a y Z x t := fun t χ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 =>
    (hn (top_of_fac (ω.aff a) χ h1)).elim
  unfold phiValue
  rw [if_pos ⟨v 0, v 1⟩]
theorem phiAt_chg {h : UnitaryCusps.PlacewiseMatrix F} (hd : UnitaryCusps.placeDetProduct h ≠ 0) (φ : ℂ) :
    PhiAt c ε o a y (UnitaryCusps.changeFrame₂ Z h) x (UnitaryCusps.placeDetProduct h ^ 2 * φ) ↔ PhiAt c ε o a y Z x φ := by
  have hh : ∀ w, IsUnit (h w).det := fun w =>
    isUnit_iff_ne_zero.2 fun e => hd (Finset.prod_eq_zero (Finset.mem_univ w) e)
  have hJ := fun w => «un-hol».frameComplexStructure_changeFrame Z h w (hh w)
  have hm : ∀ u v : ℂ, UnitaryCusps.placeDetProduct h ^ 2 * u = UnitaryCusps.placeDetProduct h ^ 2 * v ↔ u = v :=
    fun u v => mul_right_inj' (pow_ne_zero 2 hd)
  unfold PhiAt
  simp only [hJ, CoframeChangeOfFrame.coframe_det_change_weight ε hd, hm]
theorem phiValue_change_frame {h : UnitaryCusps.PlacewiseMatrix F} (hd : UnitaryCusps.placeDetProduct h ≠ 0) (wd : ∃ φ, PhiAt c ε o a y Z x φ) :
    phiValue c ε o a y (UnitaryCusps.changeFrame₂ Z h) x = UnitaryCusps.placeDetProduct h ^ 2 * phiValue c ε o a y Z x := by
  by_cases hv : PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1
  · have e0 : PhiAt c ε o a y (UnitaryCusps.changeFrame₂ Z h) x 0 := by simpa using (phiAt_chg (o := o) (a := a) (y := y) (x := x) hd 0).2 hv.1
    have e1 : PhiAt c ε o a y (UnitaryCusps.changeFrame₂ Z h) x 1 := by
      have := (phiAt_chg (o := o) (a := a) (y := y) (x := x) hd (UnitaryCusps.placeDetProduct h ^ 2)⁻¹).2 (phiAt_of_zero_and_one hv _)
      rwa [mul_inv_cancel₀ (pow_ne_zero 2 hd)] at this
    unfold phiValue
    rw [if_pos ⟨e0, e1⟩, if_pos hv, mul_zero]
  · have hv' : ¬ (PhiAt c ε o a y (UnitaryCusps.changeFrame₂ Z h) x 0 ∧ PhiAt c ε o a y (UnitaryCusps.changeFrame₂ Z h) x 1) := fun h' =>
      hv ⟨(phiAt_chg hd 0).1 (phiAt_of_zero_and_one h' _), (phiAt_chg hd 1).1 (phiAt_of_zero_and_one h' _)⟩
    obtain ⟨φ, hφ⟩ := wd
    exact phi_uniq hv' (phiValue_spec ⟨_, (phiAt_chg hd φ).2 hφ⟩) ((phiAt_chg hd _).2 (phiValue_spec ⟨φ, hφ⟩))
end PhiValueChangeOfFrame
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
def HeckeUniformisationNegative : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i i' : IwahoriModel.SG.Lev c.D)
  (S : IwahoriModel.SG.Sh i c.sC) (S' : IwahoriModel.SG.Sh i' c.sC) (δ : c.D.G) (a : S'.X ⟶ S.X),
  (∀ (p p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (o : IwahoriModel.SG.NaiveModuliObject i' ℂ) (o' : IwahoriModel.SG.NaiveModuliObject i ℂ) (y : Sp ℂ ⟶ S'.X), IwahoriModel.SG.Rel δ p p' →
    IwahoriModel.SG.IsImageAtLevel i' p o → IwahoriModel.SG.IsImageAtLevel i p' o' → y ≫ S'.c = S'.pt (RingHom.id ℂ) o → y ≫ a ≫ S.c = S.pt (RingHom.id ℂ) o') →
  ∀ Z (x : GUa F) y, UnitaryCusps.IsNeg Z → PtOf c i' S' Z x y → PtOf c i S Z (x * c.eG δ) (y ≫ a)
namespace RelOfUniformization
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem rel_of_translate (ui : UnIff) (c : UnitaryPELSetting F) {p p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC} {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F} (δ : c.D.G)
    (hZ : UnitaryCusps.IsNeg Z) (h : IsUniformisedBy c p Z x) (h' : IsUniformisedBy c p' Z (x * c.eG δ)) : IwahoriModel.SG.Rel δ p p' := by
  refine (ui F c p p' Z Z x (x * c.eG δ) δ hZ hZ h h').2 ⟨1, (GUq F).one_mem, ⟨fun _ => 1, ?_, ?_⟩, ?_⟩
  · simp [UnitaryCusps.placeDetProduct]
  · funext w
    simp [UnitaryCusps.changeFrame₂, UnitaryCusps.actF]
  · simp [rationalToAdelicGL₂]
end RelOfUniformization
theorem hkU (ui : UnIff) (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) : HeckeUniformisationNegative := by
  intro F _ _ _ c i i' S S' δ a ha Z x y hZ ⟨_, p, o, hl, hu, hy⟩
  obtain ⟨p', hu'⟩ := us F c Z (x * c.eG δ) hZ
  obtain ⟨o', hl'⟩ := en _ c.D ℂ c.sC i p'
  have e := ha p p' o o' y (RelOfUniformization.rel_of_translate ui c δ hZ hu hu') hl hl' hy
  refine ⟨?_, p', o', hl', hu', by rw [Category.assoc]; exact e⟩
  show (y ≫ a) ≫ S.c ≫ S.π = _
  rw [show (y ≫ a) ≫ S.c ≫ S.π = (y ≫ a ≫ S.c) ≫ S.π by simp only [Category.assoc], e, S.pt_over]
  simp
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace IwahoriModel.SG
variable [Rank]
def principalLevel₃ {k : Type} [Field k] [NumberField k] (D : Dat k) (n t : ℕ) (hn : 3 ≤ n) (ht : 4 ≤ t) : Lev D where
  n := n
  t := t
  r := 0
  m := 1
  x := Fin.elim0
  hn := hn
  ht := ht
  hm := Nat.one_pos
  hx := fun s => Fin.elim0 s
def V4All : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F → UnitaryCusps.Codim F → ∀ (c : IwahoriModel.UnitaryPELSetting F)
  (sQ : 𝓞 c.k →+* AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ →+* ℂ), σ.comp sQ = c.sC → ∀ p : ℕ, p.Prime →
  ∃ t : ℕ, ∃ ht : 4 ≤ t, ∃ m : ℕ, 0 < m ∧ ∀ (n : ℕ) (hn : 4 * Rank.r + 10 ≤ n), m ∣ n →
    SmoothModelData (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) p c.D (principalLevel₃ c.D n t (by omega) ht) sQ σ
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
namespace LocalizationAwayDedekind
theorem dim_eq (F : Type) [Field F] [NumberField F] [IsCMField F] :
    Rank.r ^ 2 * Fintype.card (InfinitePlace F) = UnitaryCusps.unitaryDomainDim F := by
  rfl
variable {A : Type} [CommRing A] [IsDedekindDomain A] {L : Type} [Field L]
theorem away_dedekind {N : A} (hN : N ≠ 0) : IsDedekindDomain (Localization.Away N) :=
  have := Localization.Away.isDomain hN
  IsLocalization.isDedekindDomain A (powers_le_nonZeroDivisors_of_noZeroDivisors hN) _
theorem away_fintype (N : A) (h : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A)) :
    @Algebra.FiniteType ℤ (Localization.Away N) _ _ (Ring.toIntAlgebra _) :=
  letI := Ring.toIntAlgebra A
  letI := Ring.toIntAlgebra (Localization.Away N)
  Algebra.FiniteType.trans (S := A) h inferInstance
def awayLift (χ : A →+* L) (hχ : Function.Injective χ) {N : A} (hN : N ≠ 0) : Localization.Away N →+* L :=
  IsLocalization.lift (M := Submonoid.powers N) (g := χ) fun y => by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    obtain ⟨m, hm⟩ := y.2
    have : χ (N ^ m) ≠ 0 := (map_ne_zero_iff χ hχ).2 (pow_ne_zero _ hN)
    exact this (by rw [show N ^ m = (y : A) from hm]; exact h)
theorem awayLift_comp (χ : A →+* L) (hχ : Function.Injective χ) {N : A} (hN : N ≠ 0) :
    (awayLift χ hχ hN).comp (algebraMap A (Localization.Away N)) = χ :=
  IsLocalization.lift_comp _
theorem awayLift_inj (χ : A →+* L) (hχ : Function.Injective χ) {N : A} (hN : N ≠ 0) :
    Function.Injective (awayLift χ hχ hN) := by
  rw [awayLift, IsLocalization.lift_injective_iff]
  intro x y
  rw [(IsLocalization.injective (Localization.Away N) (powers_le_nonZeroDivisors_of_noZeroDivisors hN)).eq_iff,
    hχ.eq_iff]
end LocalizationAwayDedekind
end IwahoriModel.SG
end
end
