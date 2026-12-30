import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.Statement
import Gln.Results.Clauses.AbelianVarieties.Statements.GeometricSteps
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField NeronModelInfra GoodReductionJacobian MainClauses.AbelianCuspForms

abbrev spA (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))

structure DenseExtension (R K : Type) [CommRing R] [Field K] [Algebra R K] where
  R' : Type
  K' : Type
  [ring : CommRing R']
  [domain : IsDomain R']
  [isDiscreteValuationRing₉ : IsDiscreteValuationRing R']
  [hensel : HenselianLocalRing R']
  [field : Field K']
  [alg₁ : Algebra R R']
  [alg₂ : Algebra R' K']
  [alg₃ : Algebra K K']
  [alg₄ : Algebra R K']
  [tower₁ : IsScalarTower R R' K']
  [tower₂ : IsScalarTower R K K']
  [frac : IsFractionRing R' K']
  [flat : Module.FaithfullyFlat R R']
  [push : Algebra.IsPushout R R' K K']
  approx (r : R) (x : R') : r ≠ 0 → ∃ (a : R) (y : R'), x = algebraMap R R' a + algebraMap R R' r * y
  dvd (x : R') : x ≠ 0 → ∃ r : R, r ≠ 0 ∧ x ∣ algebraMap R R' r
attribute [instance] DenseExtension.ring DenseExtension.domain DenseExtension.isDiscreteValuationRing₉ DenseExtension.hensel DenseExtension.field DenseExtension.alg₁
  DenseExtension.alg₂ DenseExtension.alg₃ DenseExtension.alg₄ DenseExtension.tower₁ DenseExtension.tower₂ DenseExtension.frac DenseExtension.flat
  DenseExtension.push

def AllDVR (P : ∀ (R K : Type) [CommRing R] [IsLocalRing R] [Field K] [Algebra R K], Prop) : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K], P R K

def HasModel (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (A : AbelianVariety K) : Prop :=
  ∃ (𝒜 : AbelianScheme R) (pr : A.X.left ⟶ 𝒜.X.left), IsBaseChange (algebraMap R K) 𝒜.X A.X pr

def Split (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (A : AbelianVariety K) (n N : ℕ) : Prop :=
  ∃ (S L : Type) (_ : CommRing S) (_ : Field L) (_ : Algebra R S) (_ : Algebra S L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R S L)
    (_ : IsScalarTower R K L), Algebra.Etale R S ∧ Module.FaithfullyFlat R S ∧ Algebra.IsPushout R S K L ∧
      (N : ℕ∞) ≤ {y : specOver K L ⟶ A.X | y ^ n = 1}.encard

def GeomAmple {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) (M : X.Modules) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (ψ : R →+* k) (Y : Scheme.{0}) (f' : Y ⟶ Spec (.of k)) (c : Y ⟶ X),
    IsPullback c f' f (Spec.map (CommRingCat.ofHom ψ)) → ((Scheme.Modules.pullback c).obj M).FiniteBySections f'

def LComplete : Prop := AllDVR fun R K => Nonempty (DenseExtension R K)

def LEtale : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Place K) (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
  [IsGalois K L] [Algebra (ringAt v) L] [IsScalarTower (ringAt v) K L], (∀ σ, IsInertiaAt v σ → σ ∈ L.fixingSubgroup) →
  Algebra.Etale (ringAt v) (integralClosure (ringAt v) L)

def LSplit : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (v : Place K) (g n : ℕ), SmoothOfRelativeDimension g A.X.hom → n ≠ 0 →
  TorsionUnramifiedAt A n v → Split (ringAt v) A n (n ^ (2 * g))

def LInject : Prop := AllDVR fun R K => ∀ (D : DenseExtension R K) (A : AbelianVariety K) (A' : AbelianVariety D.K') (q : A'.X.left ⟶ A.X.left)
  (X : Over (Spec (.of D.R'))) [GrpObj X] (p : A'.X.left ⟶ X.left) (n N : ℕ), IsBaseChange (algebraMap K D.K') A.X A'.X q →
  IsBaseChange (algebraMap D.R' D.K') X A'.X p → NeronModelPropertyBundle D.R' D.K' X.hom → (law X).IsCommutative → IsUnit (n : R) → Split R A n N →
  (N : ℕ∞) ≤ {x : specAlongRingHom ((algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField D.R'))).comp (IsLocalRing.residue D.R')) ⟶ X | x ^ n = 1}.encard

def LHensel : Prop := AllDVR fun R K => ∀ (D : DenseExtension R K) (A : AbelianVariety K) (A' : AbelianVariety D.K') (q : A'.X.left ⟶ A.X.left) (g : ℕ),
  IsBaseChange (algebraMap K D.K') A.X A'.X q → SmoothOfRelativeDimension g A.X.hom →
  (∀ c : ℕ, ∃ n : ℕ, c < n ∧ IsUnit (n : R) ∧ Split R A n (n ^ (2 * g))) → HasModel D.R' A'

def LAmple : Prop := ∀ (K : Type) [Field K] (A : AbelianVariety K), ∃ 𝓛 : A.X.left.Modules, 𝓛.IsInvertible ∧ GeomAmple A.X.hom 𝓛

def LSpecial : Prop := AllDVR fun R K => ∀ (A : AbelianVariety K) (𝒜 : AbelianScheme R) (p : A.X.left ⟶ 𝒜.X.left) (𝓛 : A.X.left.Modules),
  IsBaseChange (algebraMap R K) 𝒜.X A.X p → 𝓛.IsInvertible → GeomAmple A.X.hom 𝓛 →
  ∃ 𝓝 : 𝒜.X.left.Modules, 𝓝.IsInvertible ∧ GeomAmple 𝒜.X.hom 𝓝 ∧ Nonempty ((Scheme.Modules.pullback p).obj 𝓝 ≅ 𝓛.tensorPow 3)

def LGenerate : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (𝒜 : AbelianScheme R) (𝓝 : 𝒜.X.left.Modules), 𝓝.IsInvertible →
  GeomAmple 𝒜.X.hom 𝓝 → ∃ N, Nonempty (𝓝.ProjPresentation 𝒜.X.hom N)

def LFinite : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) (f : X ⟶ Spec (.of R)) [IsProper f] (𝓝 : X.Modules) (N : ℕ)
  (𝔓 : 𝓝.ProjPresentation f N), 𝓝.IsInvertible → GeomAmple f 𝓝 → IsFinite 𝔓.toProj

def LRational : Prop := AllDVR fun R K => ∀ (D : DenseExtension R K) (X X' Y : Scheme.{0}) (f : X ⟶ Spec (.of K)) (f' : X' ⟶ Spec (.of D.K'))
  (h : Y ⟶ Spec (.of D.R')) [IsProper f] [IsProper h] (q : X' ⟶ X) (p : X' ⟶ Y) (𝓛 : X.Modules) (𝓝 : Y.Modules),
  IsPullback q f' f (spA K D.K') → IsPullback p f' h (spA D.R' D.K') → 𝓛.IsInvertible → 𝓝.IsInvertible →
  Nonempty ((Scheme.Modules.pullback q).obj 𝓛 ≅ (Scheme.Modules.pullback p).obj 𝓝) → (∃ N, Nonempty (𝓝.ProjPresentation h N)) →
  ∃ (N : ℕ) (𝔓 : 𝓛.ProjPresentation f N) (𝔔 : 𝓝.ProjPresentation h N), q ≫ 𝔓.toProj ≫ ProjSpace.map R K N = p ≫ 𝔔.toProj ≫ ProjSpace.map R D.R' N

def LIntegral : Prop := AllDVR fun R K => ∀ (D : DenseExtension R K) (P P' C : Type) [CommRing P] [CommRing P'] [CommRing C] [Algebra R P] [Algebra P P']
  [Algebra D.R' P'] [Algebra R P'] [IsScalarTower R P P'] [IsScalarTower R D.R' P'] [Algebra.IsPushout R D.R' P P'] [Algebra P C],
  (∀ c : C, ∃ r : R, r ≠ 0 ∧ IsIntegral P (algebraMap R P r • c)) → Function.Bijective (TensorProduct.toIntegralClosure P P' C)

def LNormal : Prop := AllDVR fun R K => ∀ (D : DenseExtension R K) (P P₀ P' X : Scheme.{0}) (π : P ⟶ Spec (.of R)) (π₀ : P₀ ⟶ Spec (.of K))
  (π' : P' ⟶ Spec (.of D.R')) (a : P₀ ⟶ P) (b : P' ⟶ P) (j : X ⟶ P₀) [IsFinite j] [QuasiCompact (j ≫ a)] [QuasiSeparated (j ≫ a)],
  IsPullback a π₀ π (spA R K) → IsPullback b π' π (spA R D.R') → IsIso ((j ≫ a).normalizationPullback b)

def LPatch : Prop := AllDVR fun R K => ∀ (D : DenseExtension R K) (P P₀ P' X X' Y : Scheme.{0}) (π : P ⟶ Spec (.of R)) (π₀ : P₀ ⟶ Spec (.of K))
  (π' : P' ⟶ Spec (.of D.R')) (a : P₀ ⟶ P) (b : P' ⟶ P) (j : X ⟶ P₀) (j' : Y ⟶ P') [IsFinite j] [IsFinite j'] [Smooth (j' ≫ π')]
  (f' : X' ⟶ Spec (.of D.K')) (q : X' ⟶ X) (p : X' ⟶ Y), IsPullback a π₀ π (spA R K) → IsPullback b π' π (spA R D.R') →
  IsPullback q f' (j ≫ π₀) (spA K D.K') → IsPullback p f' (j' ≫ π') (spA D.R' D.K') → q ≫ j ≫ a = p ≫ j' ≫ b →
  ∃ (Z : Scheme.{0}) (s : Z ⟶ Spec (.of R)) (u : X ⟶ Z) (w : Y ⟶ Z), IsPullback u (j ≫ π₀) s (spA R K) ∧ IsPullback w (j' ≫ π') s (spA R D.R') ∧
    q ≫ u = p ≫ w

def LGroup : Prop := AllDVR fun R K => ∀ (D : DenseExtension R K) (A : AbelianVariety K) (A' : AbelianVariety D.K') (𝒜 : AbelianScheme D.R')
  (q : A'.X.left ⟶ A.X.left) (p : A'.X.left ⟶ 𝒜.X.left) (Z : Scheme.{0}) (s : Z ⟶ Spec (.of R)) (u : A.X.left ⟶ Z) (w : 𝒜.X.left ⟶ Z),
  IsBaseChange (algebraMap K D.K') A.X A'.X q → IsBaseChange (algebraMap D.R' D.K') 𝒜.X A'.X p → IsPullback u A.X.hom s (spA R K) →
  IsPullback w 𝒜.X.hom s (spA R D.R') → q ≫ u = p ≫ w → HasModel R A

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
