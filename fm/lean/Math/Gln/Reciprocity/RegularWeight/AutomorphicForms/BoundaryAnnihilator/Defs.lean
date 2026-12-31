import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LevelComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.FixedPoints
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.EigensystemUniqueness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.DualComplex
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.MapAdditivity
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.Projection
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.CupInjective
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Vandermonde
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeQuotient
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.TwistedBasis
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace VectorRepresentationStatements
section abs
variable {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N] {d : ℕ}
def vectorTensorRep {K : Type} [Group K] (W₀ : K →* Matrix (Fin d) (Fin d) Λ) (κ₀ : Representation Λ K N) : Representation Λ K (Fin d → N) where
  toFun u := (matrixActionEnd (W₀ u)).comp (LinearMap.compLeft (κ₀ u) (Fin d))
  map_one' := by
    ext1 i; ext1 y; funext a; simp [matrixActionEnd, Matrix.one_apply]
  map_mul' a b := LinearMap.ext fun y => funext fun i => by
    show ∑ j, W₀ (a * b) i j • κ₀ (a * b) (y j) = ∑ j, W₀ a i j • κ₀ a (∑ l, W₀ b j l • κ₀ b (y l))
    simp only [map_mul, Matrix.mul_apply, Finset.sum_smul, map_sum, map_smul, Finset.smul_sum, smul_smul, Module.End.mul_apply]
    exact Finset.sum_comm
theorem vrep_apply₂ {K : Type} [Group K] (W₀ : K →* Matrix (Fin d) (Fin d) Λ) (κ₀ : Representation Λ K N) (u : K) (y : Fin d → N) :
    vectorTensorRep W₀ κ₀ u y = matrixActionEnd (W₀ u) fun i => κ₀ u (y i) := rfl
def ActsByMatrixKernel (𝓜 : Rep.{0} T Γ) (ev : 𝓜.V →+ (𝒢 → Fin d → N)) (t : T) (Z : 𝒢 →₀ Matrix (Fin d) (Fin d) Λ) : Prop :=
  ∀ x g, ev (t • x) g = Z.sum fun h A => matrixActionEnd A (ev x (g * h))
structure PolynomialRingModel {Y : Type} (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (W₀ : K →* Matrix (Fin d) (Fin d) Λ) (κ₀ : Representation Λ K N)
    (Z : Y → 𝒢 →₀ Matrix (Fin d) (Fin d) Λ) (𝓜 : Rep.{0} (MvPolynomial Y Λ) Γ) (ev : 𝓜.V →+ (𝒢 → Fin d → N)) : Prop where
  ind : IsInducedFunctionModule ι K (vectorTensorRep W₀ κ₀) 𝓜 ev
  ops : ∀ y, ActsByMatrixKernel 𝓜 ev (MvPolynomial.X y) (Z y)
end abs
def ExA : Prop := ∀ (Λ Q Γ 𝒢 N Y : Type) [CommRing Λ] [CommRing Q] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N] (d : ℕ)
  (f : Λ →+* Q) (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (e : 𝒢 →* 𝒢) (W : 𝒢 →* Matrix (Fin d) (Fin d) Q) (W₀ : K →* Matrix (Fin d) (Fin d) Λ)
  (κ₀ : Representation Λ K N) (o : Y → MonoidAlgebra Q 𝒢) (Z : Y → 𝒢 →₀ Matrix (Fin d) (Fin d) Λ),
  Function.Injective f → (∀ g, e (e g) = e g) → (∀ g h, e h = 1 → e g * h = h * e g) → (∀ k ∈ K, e k ∈ K) → (∀ g, W (e g) = 1) →
  (∀ k : K, (W₀ k).map f = W k.1) → (∀ k : K, e k.1 = 1 → κ₀ k = 1) → (∀ y, ∀ g ∈ (o y).coeff.support, e g = 1) →
  (∀ y, o y ∈ (Level.triv Q K).hecke) → (∀ y y', o y * o y' - o y' * o y ∈ (Level.triv Q K).ideal) →
  (∀ y g, (Z y g).map f = (o y).coeff g • W g) → ∃ 𝓜 ev, PolynomialRingModel ι K W₀ κ₀ Z 𝓜 ev
def ForAllModelData (P : ∀ (Λ Γ 𝒢 Y : Type) [CommRing Λ] [Group Γ] [Group 𝒢] (d : ℕ) (ι : Γ →* 𝒢) (K : Subgroup 𝒢)
    (W₀ : K →* Matrix (Fin d) (Fin d) Λ) (Z : Y → 𝒢 →₀ Matrix (Fin d) (Fin d) Λ), Prop) : Prop :=
  ∀ (Λ Γ 𝒢 Y : Type) [CommRing Λ] [Group Γ] [Group 𝒢] d ι K W₀ Z, P Λ Γ 𝒢 Y d ι K W₀ Z
def ModelFunctoriality₂ : Prop := ForAllModelData fun Λ Γ 𝒢 Y _ _ _ d ι K W₀ Z => ∀ (N N' : Type) [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
  (κ : Representation Λ K N) (κ' : Representation Λ K N') 𝓜 ev 𝓜' ev' (φ : N →ₗ[Λ] N'), PolynomialRingModel ι K W₀ κ Z 𝓜 ev → PolynomialRingModel ι K W₀ κ' Z 𝓜' ev' →
  (∀ k y, φ (κ k y) = κ' k (φ y)) → ∃ u : 𝓜 ⟶ 𝓜', ∀ x g i, ev' (u.hom x) g i = φ (ev x g i)
def ModelExactness : Prop := ForAllModelData fun Λ Γ 𝒢 Y _ _ _ d ι K W₀ Z => ∀ (N N' N'' : Type) [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
  [AddCommGroup N''] [Module Λ N''] (κ : Representation Λ K N) (κ' : Representation Λ K N') (κ'' : Representation Λ K N'')
  (𝓜 𝓜' 𝓜'' : Rep.{0} (MvPolynomial Y Λ) Γ) ev ev' ev'' (φ : N →ₗ[Λ] N') (ψ : N' →ₗ[Λ] N'') (u : 𝓜 ⟶ 𝓜') (u' : 𝓜' ⟶ 𝓜''),
  PolynomialRingModel ι K W₀ κ Z 𝓜 ev → PolynomialRingModel ι K W₀ κ' Z 𝓜' ev' → PolynomialRingModel ι K W₀ κ'' Z 𝓜'' ev'' →
  (∀ k y, φ (κ k y) = κ' k (φ y)) → (∀ k y, ψ (κ' k y) = κ'' k (ψ y)) → (∀ x g i, ev' (u.hom x) g i = φ (ev x g i)) →
  (∀ x g i, ev'' (u'.hom x) g i = ψ (ev' x g i)) → Function.Injective φ → Function.Exact φ ψ → Function.Surjective ψ →
  ∃ h : u ≫ u' = 0, (ShortComplex.mk u u' h).ShortExact
def ClassZeroOfComponentsZero : Prop := ∀ (T Γ J : Type) [CommRing T] [Group Γ] [Fintype J] (M : Rep.{0} T Γ) (M' : J → Rep.{0} T Γ) (p : ∀ j, M ⟶ M' j)
  (s : ∀ j, M' j ⟶ M), (∀ x, ∑ j, (s j).hom ((p j).hom x) = x) → ∀ n (y : groupCohomology M n),
  (∀ j, (groupCohomology.map (MonoidHom.id Γ) (p j) n).hom y = 0) → y = 0
def IndMap : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (M M' : Rep.{0} T Γ) (u : M ⟶ M') (n : ℕ),
  Induces (MonoidHom.id Γ) M M' u.hom.toLinearMap.toAddMonoidHom n (groupCohomology.map (MonoidHom.id Γ) u n).hom.toAddMonoidHom
def InteriorClassLifting : Prop := ∀ (T Γ Y : Type) [CommRing T] [Group Γ] [MulAction Γ Y] (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (X : ShortComplex (Rep.{0} T Γ)) (n : ℕ) (t : T),
  Nonempty Y → X.ShortExact → (∀ x : Hcs 𝒮 X.X₁ (n + 1), t • x = 0) → ∀ y ∈ InteriorCohomology 𝒮 X.X₃ n,
  ∃ y' : groupCohomology X.X₂ n, (groupCohomology.map (MonoidHom.id Γ) X.g n).hom y' = t • y
def LiftAOf : Prop := IntegralDuality.RelativeLongExactSequence → IntegralDuality.CoefficientLongExactSequence → IntegralDuality.MapLaw → IntegralDuality.Cmp → InteriorClassLifting
def JointKernelTorsion : Prop := ∀ (Λ T T' Γ 𝒢 N Y I : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [Algebra Λ ℂ] [CommRing T'] [Algebra ℂ T'] [Group Γ]
  [Group 𝒢] [AddCommGroup N] [Module Λ N] [Fintype I] (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, Module Λ (V i)] [∀ i, IsScalarTower Λ ℂ (V i)] (ι : Γ →* 𝒢) (K Kp : Subgroup 𝒢) (Γ' : Subgroup Γ) [MulAction Γ Y] (e : 𝒢 →* 𝒢)
  (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (n : ℕ) (κ : Representation Λ K N) (𝓜 : Rep.{0} T Γ) ev (L : I → Level ℂ 𝒢) (a : ∀ i, (L i).Act T')
  (σ : ∀ i, Representation ℂ Γ (V i)) (u : N →ₗ[Λ] ∀ i, V i) (b : ∀ i, 𝓜.V →+ ArithmeticGroupCohomology.Fn (a i) (V i)) (k : ℕ)
  (β : ∀ i, groupCohomology 𝓜 k →+ coefficientCohomology (a i) (σ i) ι k),
  IntegralDuality.SPartProjection ι K Kp Γ' e → (∀ g, ∃ γ, e (ι γ * g) ∈ K) → IntegralDuality.HasGeo ι K 𝒮 n → Module.Flat Λ ℂ → IsBaseChange ℂ u → Module.Free Λ N →
  Module.Finite Λ N → IsInducedFunctionModule ι K κ 𝓜 ev → (∀ x : K, e x.1 = 1 → κ x = 1) → (∀ i, (L i).K = K) →
  (∀ i (x : (L i).K), e x.1 = 1 → (L i).χ x = 1) →
  (∀ i (γ : Γ) (h : e (ι γ) ∈ (L i).K) (h' : e (ι γ) ∈ K) y, u (κ ⟨_, h'⟩ y) i = (((L i).χ ⟨_, h⟩)⁻¹ : ℂˣ) • σ i γ (u y i)) →
  (∀ i x g, e g = 1 → (b i x).val g = u (ev x g) i) →
  (∀ i, Induces (MonoidHom.id Γ) 𝓜 (coefficientModule (a i) (σ i) ι) (b i) k (β i)) →
  ∀ y, (∀ i, β i y = 0) → ∃ c : Λ, c ≠ 0 ∧ algebraMap Λ T c • y = 0
def AbstractComparisonOfInputs : Prop := ShK → IntegralDuality.BaseCh → IntegralDuality.GeometricDatumSLevel → ClassZeroOfComponentsZero → IndMap → JointKernelTorsion
def KernelIsIntegralDoubleCoset : Prop := ∀ (Λ Q H 𝒢 N : Type) [CommRing Λ] [CommRing Q] [Group H] [Group 𝒢] [AddCommGroup N] [Module Λ N] (d : ℕ) (f : Λ →+* Q)
  (j : H →* 𝒢) (Kw : Subgroup H) (δ : H) (Z : 𝒢 →₀ Matrix (Fin d) (Fin d) Λ), Function.Injective f → CharZero Q → Function.Injective j →
  (∀ g, (Z g).map f = (MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl Q (MonoidHom.id _) Kw δ)).coeff g • (1 : Matrix (Fin d) (Fin d) Q)) →
  ∀ (F : 𝒢 → Fin d → N) g, (Z.sum fun h A => matrixActionEnd A (F (g * h))) = ArithmeticGroupCohomology.transl (Fin d → N) (ArithmeticGroupCohomology.dbl ℤ j Kw δ) F g
end VectorRepresentationStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace VectorRepresentationStatements
variable [Rank]
section defs
variable {E : Fld} [NumberField E] [IsCMField E]
abbrev dbL (Q : Type) [CommRing Q] (w : Pl E) (i : ℕ) : MonoidAlgebra Q (GLv (Fin (2 * Rank.r)) w) :=
  ArithmeticGroupCohomology.dbl Q (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)
section
variable {Λ T M : Type} [CommRing Λ] [CommRing T] [AddCommGroup M] [Module Λ M]
def IsGenericElementAction (𝓜 : Rep.{0} T (UUq E)) (ev : 𝓜.V →+ (UUa E → M)) (ℓ : ℕ) (g : T) : Prop := ∃ t : Pl E → ℕ → T,
  g = ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t w) ∧ ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → t w 0 = 1 ∧
    ∀ i, 1 ≤ i → i ≤ 2 * Rank.r → ∃ j, IsLocalUnitaryEmbedding w j ∧
      ∀ x, ev (t w i • x) = ArithmeticGroupCohomology.transl M (ArithmeticGroupCohomology.dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (ev x)
def Thru (S₀ : Finset (Pl E)) {K : Subgroup (UUa E)} (κ : Representation Λ K M) : Prop :=
  ∀ k : K, (∀ w ∈ S₀, unitaryLocalComponent w k.1 = 1) → κ k = 1
def IsTrivialOnCongruenceLevel (S₀ : Finset (Pl E)) {K : Subgroup (UUa E)} (κ : Representation Λ K M) : Prop :=
  ∃ m, ∀ k : K, (∀ w ∈ S₀, unitaryLocalComponent w k.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ k = 1
def IsPadicallyContinuousRep (p : ℕ) {K : Subgroup (UUa E)} (κ : Representation Λ K M) : Prop :=
  ∀ s : ℕ, ∃ m, ∀ k : K, (∀ w ∈ UnitaryTraceFormula.ovP E p, unitaryLocalComponent w k.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → ∀ y, ∃ y', κ k y - y = p ^ s • y'
end
variable {p : ℕ} [Fact p.Prime]
def OpC {Λ : Type} [CommRing Λ] [Algebra Λ (Ol p)] {v : Pl E} {d : ℕ} (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p))
    (w : Pl E) (z : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w)) (Z : UUa E →₀ Matrix (Fin d) (Fin d) Λ) : Prop :=
  (w = v ∨ w ∉ UnitaryTraceFormula.ovP E p) ∧ cP w ≠ w ∧ ∃ j, IsLocalUnitaryEmbedding w j ∧
    ∀ g, (Z g).map (toQ (p := p)) = (MonoidAlgebra.mapDomain j z).coeff g • W (unitaryLocalComponent v g)
def HkF {Q X : Type} [CommRing Q] (L : Level Q (UUa E)) (pl : X → Pl E) (z : ∀ x, MonoidAlgebra Q (GLv (Fin (2 * Rank.r)) (pl x))) : Prop :=
  ∀ x j, IsLocalUnitaryEmbedding (pl x) j → MonoidAlgebra.mapDomain j (z x) ∈ L.hecke ∧ ∀ x' j', IsLocalUnitaryEmbedding (pl x') j' →
    MonoidAlgebra.mapDomain j (z x) * MonoidAlgebra.mapDomain j' (z x') - MonoidAlgebra.mapDomain j' (z x') * MonoidAlgebra.mapDomain j (z x) ∈
      L.ideal
variable (E) in
abbrev IxL (ℓ : ℕ) : Type := {q : Pl E × ℕ // (ℓ : 𝓞 E) ∈ q.1.asIdeal ∧ 1 ≤ q.2 ∧ q.2 ≤ 2 * Rank.r}
def plS {X : Type} (ℓ : ℕ) (pl : X → Pl E) : X ⊕ IxL E ℓ → Pl E
  | .inl x => pl x
  | .inr q => q.1.1
def auxiliaryPlacePolynomial {Q X : Type} [CommRing Q] (ℓ : ℕ) {pl : X → Pl E} (z : ∀ x, MonoidAlgebra Q (GLv (Fin (2 * Rank.r)) (pl x))) :
    ∀ y, MonoidAlgebra Q (GLv (Fin (2 * Rank.r)) (plS ℓ pl y))
  | .inl x => z x
  | .inr q => dbL Q q.1.1 q.1.2
variable (E) in
def tU (Λ X : Type) [CommRing Λ] (ℓ : ℕ) (w : Pl E) (i : ℕ) : MvPolynomial (X ⊕ IxL E ℓ) Λ :=
  if h : (ℓ : 𝓞 E) ∈ w.asIdeal ∧ 1 ≤ i ∧ i ≤ 2 * Rank.r then MvPolynomial.X (.inr ⟨(w, i), h⟩) else 1
variable (E) in
def polynomialGenericElement (Λ X : Type) [CommRing Λ] (ℓ : ℕ) : MvPolynomial (X ⊕ IxL E ℓ) Λ :=
  ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (tU E Λ X ℓ w)
variable (ι : Ql p ≃+* ℂ)
structure CharacterDecomposition {K₀ : Subgroup (UUa E)} {N : Type} [AddCommGroup N] [Module (Ol p) N] (κ : Representation (Ol p) K₀ N) (I : Type) [Fintype I]
    (L : I → Level ℂ (UUa E)) (u : I → N →ₛₗ[toC ι] ℂ) : Prop where
  K : ∀ i, (L i).K = K₀
  eqv : ∀ i (k : K₀) (h : k.1 ∈ (L i).K) y, u i (κ k y) = (((L i).χ ⟨k.1, h⟩)⁻¹ : ℂˣ) • u i y
  bc : ∀ (m : ℕ) (b : Module.Basis (Fin m) (Ol p) N), LinearIndependent ℂ (fun j i => u i (b j)) ∧
    Submodule.span ℂ (Set.range fun j i => u i (b j)) = ⊤
structure WeightCharacterDecomposition (S₀ : Finset (Pl E)) {J : LocalLevelFamily E} {N : Type} [AddCommGroup N] [Module (Ol p) N] (κ : Representation (Ol p) (unitaryProductLevel₂ J) N)
    (I : Type) [Fintype I] (l : UnitaryWeight E) (L : I → Level ℂ (UUa E)) (u : I → N →ₛₗ[toC ι] ((∀ c, Fin (l.d c)) → ℂ)) : Prop where
  K : ∀ i, (L i).K = unitaryProductLevel₂ J
  off : ∀ i (k : (L i).K), (∀ w ∈ S₀, unitaryLocalComponent w k.1 = 1) → (L i).χ k = 1
  eqv : ∀ i (γ : UUq E) (k : unitaryProductLevel₂ J) (h : k.1 ∈ (L i).K), (∀ w ∈ S₀, unitaryLocalComponent w k.1 = unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ)) → ∀ y,
    u i (κ k y) = (((L i).χ ⟨k.1, h⟩)⁻¹ : ℂˣ) • (l.ρ γ *ᵥ u i y)
  bc : ∀ (m : ℕ) (b : Module.Basis (Fin m) (Ol p) N), LinearIndependent ℂ (fun j i => u i (b j)) ∧
    Submodule.span ℂ (Set.range fun j i => u i (b j)) = ⊤
structure FintzenShinSetting (S₀ : Finset (Pl E)) (J : LocalLevelFamily E) (v w₀ : Pl E) (l : UnitaryWeight E) {d : ℕ} (k : ℕ)
    (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (Ol p))
    (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (ℓ : ℕ) {X : Type} (pl : X → Pl E)
    (z : ∀ x, MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) (pl x))) (Z : X ⊕ IxL E ℓ → UUa E →₀ Matrix (Fin d) (Fin d) (Ol p)) : Prop where
  ov : (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p
  hv : v ∈ S₀
  hw : w₀ ∈ S₀
  ne : w₀ ≠ v
  ne' : w₀ ≠ cP v
  wt : WeightComponentContinuity ι l v W
  w0 : ∀ u : unitaryProductLevel₂ J, (W₀ u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)
  fs : ∃ r₀ X₀, IsCuspidalType p k r₀ (J w₀) lam X₀
  cj : ∀ x ∈ J w₀, ∀ j, IsLocalUnitaryEmbedding w₀ j → unitaryLocalComponent (cP w₀) (j x) ∈ J (cP w₀)
  op : ∀ y, OpC W (plS ℓ pl y) (auxiliaryPlacePolynomial ℓ z y) (Z y)
  hk : HkF (Level.triv (Ql p) (unitaryProductLevel₂ J)) (plS ℓ pl) (auxiliaryPlacePolynomial ℓ z)
def Out (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (v : Pl E) (l : UnitaryWeight E) {X Λ : Type} [CommRing Λ] (f : Λ →+* ℂ) (pl : X → Pl E)
    (z : ∀ x, MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) (pl x))) (P : MvPolynomial X Λ → Prop) : Prop :=
  ∃ (m : ℕ) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh l.a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, (w = v ∨ w ∉ S₀) → cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) e ((Pi j).loc w) y) ∧
    ∀ (c : Fin m → X → ℂ) (Q : MvPolynomial X Λ),
      (∀ j x e y, IsLocalUnitaryEmbedding (pl x) e → IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) e ((Pi j).loc (pl x)) y →
        ((Pi j).loc (pl x)).π.asAlgebraHom (complexGroupAlgebraImage ι (z x)) y = c j x • y) → (∀ j, MvPolynomial.eval₂ f (c j) Q = 0) → P Q
end defs
def ForAllCMFieldsPrimes (P : ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime], Prop) : Prop :=
  ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime], P E p
def GenericElementCompatibility : Prop := ∀ (E : Fld) [NumberField E] (T T' V V' : Type) [CommRing T] [CommRing T'] [AddCommGroup V] [Module T V] [AddCommGroup V']
  [Module T' V'] (b : V →+ V') (N ℓ : ℕ) (t : Pl E → ℕ → T) (t' : Pl E → ℕ → T'), ℓ.Prime →
  (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → ∀ i ≤ N, ∀ x, b (t w i • x) = t' w i • b x) → ∀ x,
  b ((∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement N ℓ (t w)) • x) =
    (∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement N ℓ (t' w)) • b x
def RestrictionRespectsGenericElement : Prop := ForAllCMFieldsPrimes fun E _ _ p _ => ∀ (S₀ : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ) (Λ T T' M : Type) [CommRing Λ] [CommRing T] [CommRing T']
  [Algebra Λ T'] [AddCommGroup M] [Module Λ M] (𝓜 : Rep.{0} T (UUq E)) (ev : 𝓜.V →+ (UUa E → M)) (g : T)
  (a : (unitaryLevelAwayFrom Λ S₀ J).Act T') (g' : T') (e : UUa E →* UUa E) (b : 𝓜.V →+ ArithmeticGroupCohomology.Fn a M), ℓ.Prime →
  (∀ w ∈ S₀, (ℓ : 𝓞 E) ∉ w.asIdeal) → (∀ w, cP w ∈ S₀ ↔ w ∈ S₀) → (∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1) →
  IsGenericElementAction 𝓜 ev ℓ g → IsGen a ℓ g' → (∀ x g, (b x).val g = ev x ((e g)⁻¹ * g)) → ∀ x, b (g • x) = g' • b x
def PairGOf : Prop := IwahoriModel.VH.LocalUnitaryEmbeddingUnique → RestrictionRespectsGenericElement
def VanishingInModel : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ (T N : Type) [CommRing T] [Algebra (Ol p) T] [AddCommGroup N] [Module (Ol p) N]
  (κ : Representation (Ol p) (unitaryProductLevel₂ J) N) (𝓜 : Rep.{0} T (UUq E)) ev (g : T), IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev → Thru S₀ κ → IsPadicallyContinuousRep p κ →
  Module.Free (Ol p) N → Module.Finite (Ol p) N → IsGenericElementAction 𝓜 ev ℓ g →
  (∀ x ∈ powerTorsionSubmodule (algebraMap (Ol p) T p) (groupCohomology 𝓜 (middleDegree E)), g ^ N₁ • x = 0) ∧
  ∀ b, middleDegree E < b → ∀ x : Hcs (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily 𝓜 b, g ^ N₁ • x = 0
def VanKOf : Prop := LatticeCoefficientVanishingStatement → ShK → RestrictionRespectsGenericElement → IntegralDuality.UnitarySPartExists → IntegralDuality.Semi → VanishingInModel
def TorsionCoefficientKernel (same : Bool) : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (J' : LocalLevelFamily E) (Λ T M Λ' T' M' : Type)
  [CommRing Λ] [CommRing T] [Algebra Λ T] [AddCommGroup M] [Module Λ M] [CommRing Λ'] [CommRing T'] [Algebra Λ' T'] [AddCommGroup M']
  [Module Λ' M'] (κ : Representation Λ (unitaryProductLevel₂ J) M) (κ' : Representation Λ' (unitaryProductLevel₂ J') M') (𝓜 : Rep.{0} T (UUq E)) ev
  (𝓜' : Rep.{0} T' (UUq E)) ev' (g : T) (φ : M →+ M') (b : 𝓜.V →+ 𝓜'.V) β (s : ℕ), (same = true → J' = J) → IsLev J' → (∀ w, J' w ≤ J w) →
  (∀ w ∉ S₀, J' w = J w) → IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev → IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J') κ' 𝓜' ev' → IsGenericElementAction 𝓜 ev ℓ g → IsTrivialOnCongruenceLevel S₀ κ' →
  (∀ y : M', p ^ s • y = 0) → Function.Injective φ → (∀ (k : unitaryProductLevel₂ J') h y, φ (κ ⟨k.1, h⟩ y) = κ' k (φ y)) →
  (∀ x g, ev' (b x) g = φ (ev x g)) → Induces (MonoidHom.id _) 𝓜 𝓜' b (middleDegree E) β → ∀ y, β y = 0 → g ^ N₁ • y = 0
def KerKOf : Prop := TorsionCoefficientVanishingStatement → ShK → RestrictionRespectsGenericElement → IntegralDuality.UnitarySPartExists → IndMap → TorsionCoefficientKernel true
def KerLOf : Prop := TorsionCoefficientKernel true → TorsionCoefficientKernel false
end VectorRepresentationStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace VectorRepresentationStatements
variable [Rank]
def OpZ : Prop := ForAllCMFieldsPrimes fun E _ _ p _ => ∀ (Λ T N : Type) [CommRing Λ] [Algebra Λ (Ol p)] [CommRing T] [Algebra Λ T] [AddCommGroup N]
  [Module Λ N] (v : Pl E) (d : ℕ) (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (𝓜 : Rep.{0} T (UUq E))
  (ev : 𝓜.V →+ (UUa E → Fin d → N)), Function.Injective (algebraMap Λ (Ol p)) →
  (∀ w z t, OpV (Λ := Λ) W 𝓜 ev w z t → ∃ Z : UUa E →₀ Matrix (Fin d) (Fin d) Λ, OpC W w z Z ∧ ActsByMatrixKernel 𝓜 ev t Z) ∧
  ∀ w i t (Z : UUa E →₀ Matrix (Fin d) (Fin d) Λ), w ≠ v → w ≠ cP v → OpC W w (dbL (Ql p) w i) Z → ActsByMatrixKernel 𝓜 ev t Z → ∃ j, IsLocalUnitaryEmbedding w j ∧
    ∀ x, ev (t • x) = ArithmeticGroupCohomology.transl (Fin d → N) (ArithmeticGroupCohomology.dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (ev x)
def MatrixKernelOperatorImplication : Prop := KernelIsIntegralDoubleCoset → OpZ
def PaV : Prop := ForAllCMFieldsPrimes fun E _ _ p _ => ∀ (ι : Ql p ≃+* ℂ) (S₀ : Finset (Pl E)) (K : Subgroup (UUa E)) (v : Pl E) (l : UnitaryWeight E) (d : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (W₀ : K →* Matrix (Fin d) (Fin d) (Ol p)) (N : Type) [AddCommGroup N]
  [Module (Ol p) N] (κ₀ : Representation (Ol p) K N), (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → v ∈ S₀ → WeightComponentContinuity ι l v W →
  (∀ u : K, (W₀ u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (Thru S₀ κ₀ → Thru S₀ (vectorTensorRep W₀ κ₀)) ∧ (IsTrivialOnCongruenceLevel S₀ κ₀ → IsPadicallyContinuousRep p (vectorTensorRep W₀ κ₀)) ∧
  (IsTrivialOnCongruenceLevel S₀ κ₀ → ∀ s : ℕ, (∀ y : N, p ^ s • y = 0) → IsTrivialOnCongruenceLevel S₀ (vectorTensorRep W₀ κ₀))
def HkExt : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (Q X : Type) [CommRing Q] (J : LocalLevelFamily E) (ℓ : ℕ) (pl : X → Pl E)
  (z : ∀ x, MonoidAlgebra Q (GLv (Fin (2 * Rank.r)) (pl x))), ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ →
  (∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) → (∀ x, cP (pl x) ≠ pl x) →
  (∀ x, (ℓ : 𝓞 E) ∈ (pl x).asIdeal → ∃ i ≤ 2 * Rank.r, z x = dbL Q (pl x) i) → HkF (Level.triv Q (unitaryProductLevel₂ J)) pl z →
  HkF (Level.triv Q (unitaryProductLevel₂ J)) (plS ℓ pl) (auxiliaryPlacePolynomial ℓ z)
def SphericalExtensionOfLocal : Prop := IwahoriModel.VH.LocalUnitaryEmbeddingUnique → HkExt
def HeckeLevelAndRingChange : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (Q Q' X : Type) [CommRing Q] [CommRing Q'] (f : Q →+* Q') (J J' : LocalLevelFamily E)
  (R : Finset (Pl E)) (L : Level Q' (UUa E)) (pl : X → Pl E) (z : ∀ x, MonoidAlgebra Q (GLv (Fin (2 * Rank.r)) (pl x))),
  (∀ w, cP w ∈ R ↔ w ∈ R) → (∀ w ∉ R, J' w = J w) → L.K = unitaryProductLevel₂ J' → (∀ k : L.K, (∀ w ∈ R, unitaryLocalComponent w k.1 = 1) → L.χ k = 1) →
  (∀ x, pl x ∉ R ∧ cP (pl x) ≠ pl x) → HkF (Level.triv Q (unitaryProductLevel₂ J)) pl z →
  HkF L pl (fun x => MonoidAlgebra.mapRingHom _ f (z x)) ∧
  ∃ a : L.Act (MvPolynomial X Q'), ∀ x, LocOp a (pl x) (MonoidAlgebra.mapRingHom _ f (z x)) (MvPolynomial.X x)
def HeckeLevelChangeOfInputs : Prop := IntegralDuality.UnitarySPartExists → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → HeckeLevelAndRingChange
def CoefficientCharacterDecomposition : Prop := ForAllCMFieldsPrimes fun E _ _ p _ => ∀ (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ι : Ql p ≃+* ℂ) (k r₀ : ℕ) (w₀ : Pl E)
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) X (lam' : unitaryProductLevel₂ J →* Multiplicative (ZMod (p ^ k)))
  (κ : Representation (Ol p) (unitaryProductLevel₂ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))), LevelShape p S₀ S J → w₀ ∈ UnitaryTraceFormula.ovP E p → IsCuspidalType p k r₀ (J w₀) lam X →
  (∀ x ∈ J w₀, ∀ j, IsLocalUnitaryEmbedding w₀ j → unitaryLocalComponent (cP w₀) (j x) ∈ J (cP w₀)) → (∀ u h, lam' u = lam ⟨unitaryLocalComponent w₀ u.1, h⟩) → WeightedShifting.IsARep p k lam' κ →
  Module.Free (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) ∧ Module.Finite (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) ∧ IsTrivialOnCongruenceLevel S₀ κ ∧
  (∀ u, unitaryLocalComponent w₀ u.1 = 1 → κ u = 1) ∧ ∃ (I : Type) (_ : Fintype I) (L : I → Level ℂ (UUa E)), ∃ u, CharacterDecomposition ι κ I L u ∧
    ∀ i, UnitaryProductLevel (L i) S ∧ TypeAt (L i) w₀ ∧ ∀ x : (L i).K, unitaryLocalComponent w₀ x.1 = 1 → (L i).χ x = 1
def DecAOf : Prop := IwahoriModel.VH.LocalUnitaryEmbeddingUnique → CoefficientCharacterDecomposition
def CoefficientShortExactSequence : Prop := WeightedShifting.ARepEx ∧ ∀ (p k : ℕ) [Fact p.Prime], ∃ ψ : ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k) →ₗ[Ol p] WeightedShifting.Ok p k,
  Function.Injective (LinearMap.mulLeft (Ol p) (AdjoinRoot.root _ - 1 : ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))) ∧
  Function.Exact (LinearMap.mulLeft (Ol p) (AdjoinRoot.root _ - 1 : ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))) ψ ∧ Function.Surjective ψ ∧
  ∀ y, ψ (AdjoinRoot.root _ * y) = ψ y
def TwK : Prop := ForAllCMFieldsPrimes fun E _ _ p _ => ∀ (ι : Ql p ≃+* ℂ) (S₀ : Finset (Pl E)) (J : LocalLevelFamily E) (v : Pl E) (l : UnitaryWeight E) (d : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (Ol p)) (N Y I : Type)
  [AddCommGroup N] [Module (Ol p) N] [Fintype I] (κ₀ : Representation (Ol p) (unitaryProductLevel₂ J) N) (L : I → Level ℂ (UUa E)) u₀ (pl : Y → Pl E)
  (z : ∀ y, MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) (pl y))) (Z : Y → UUa E →₀ Matrix (Fin d) (Fin d) (Ol p))
  (𝓜 : Rep.{0} (MvPolynomial Y (Ol p)) (UUq E)) ev (a : ∀ i, (L i).Act (MvPolynomial Y ℂ)), v ∈ S₀ → WeightComponentContinuity ι l v W →
  (∀ u : unitaryProductLevel₂ J, (W₀ u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) → Module.Free (Ol p) N → Module.Finite (Ol p) N → CharacterDecomposition ι κ₀ I L u₀ →
  (∀ i (k : (L i).K), (∀ w ∈ S₀, unitaryLocalComponent w k.1 = 1) → (L i).χ k = 1) → (∀ y, OpC W (pl y) (z y) (Z y)) →
  PolynomialRingModel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ κ₀ Z 𝓜 ev → (∀ i y, LocOp (a i) (pl y) (complexGroupAlgebraImage ι (z y)) (MvPolynomial.X y)) →
  ∃ (u : I → (Fin d → N) →ₛₗ[toC ι] ((∀ c, Fin (l.d c)) → ℂ)) (b : ∀ i, 𝓜.V →+ ArithmeticGroupCohomology.Fn (a i) ((∀ c, Fin (l.d c)) → ℂ)),
    WeightCharacterDecomposition ι S₀ (vectorTensorRep W₀ κ₀) I l L u ∧ (∀ i x g, unitaryLocalComponent v g = 1 → (b i x).val g = u i (ev x g)) ∧
    (∀ i γ x, b i (𝓜.ρ γ x) = (coefficientModule (a i) (matRep l.ρ) (rationalToAdelicUnitary₂ E)).ρ γ (b i x)) ∧
    ∀ i (Q : MvPolynomial Y (Ol p)) x, b i (Q • x) = MvPolynomial.map (toC ι) Q • b i x
def TwistingImplication : Prop := IwahoriModel.VH.LocalUnitaryEmbeddingUnique → TwK
def BrK : Prop := ForAllCMFieldsPrimes fun E _ _ p _ => ∀ (ι : Ql p ≃+* ℂ) (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (l : UnitaryWeight E) (T T' N I : Type) [CommRing T]
  [Algebra (Ol p) T] [CommRing T'] [Algebra ℂ T'] [AddCommGroup N] [Module (Ol p) N] [Fintype I] (κ : Representation (Ol p) (unitaryProductLevel₂ J) N)
  (L : I → Level ℂ (UUa E)) u (𝓜 : Rep.{0} T (UUq E)) ev (a : ∀ i, (L i).Act T') (b : ∀ i, 𝓜.V →+ ArithmeticGroupCohomology.Fn (a i) ((∀ c, Fin (l.d c)) → ℂ))
  (k : ℕ) (β : ∀ i, groupCohomology 𝓜 k →+ coefficientCohomology (a i) (matRep l.ρ) (rationalToAdelicUnitary₂ E) k), UnitaryLift.Unr E → LevelShape p S₀ S J → Module.Free (Ol p) N →
  Module.Finite (Ol p) N → Thru S₀ κ → IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev → WeightCharacterDecomposition ι S₀ κ I l L u →
  (∀ i x g, (∀ w ∈ S₀, unitaryLocalComponent w g = 1) → (b i x).val g = u i (ev x g)) →
  (∀ i, Induces (MonoidHom.id _) 𝓜 (coefficientModule (a i) (matRep l.ρ) (rationalToAdelicUnitary₂ E)) (b i) k (β i)) →
  ∀ y, (∀ i, β i y = 0) → y ∈ powerTorsionSubmodule (algebraMap (Ol p) T p) (groupCohomology 𝓜 k)
def LevelComparisonOfInputs : Prop := JointKernelTorsion → IntegralDuality.UnitarySPartExists → IntegralDuality.UnitaryGeometricData → BrK
def GenericClassesCuspidal : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ (ι : Ql p ≃+* ℂ) (l : UnitaryWeight E) (T' N I : Type) [CommRing T'] [Algebra ℂ T']
  [AddCommGroup N] [Module (Ol p) N] [Fintype I] (κ : Representation (Ol p) (unitaryProductLevel₂ J) N) (L : I → Level ℂ (UUa E)) u (i : I)
  (a : (L i).Act T') (g : T'), Module.Free (Ol p) N → Module.Finite (Ol p) N → IsPadicallyContinuousRep p κ → WeightCharacterDecomposition ι S₀ κ I l L u → UnitaryProductLevel (L i) S →
  (∃ w ∈ S, TypeAt (L i) w) → IsGen a ℓ g → ∃ s : Finset (coefficientCohomology a (matRep l.ρ) (rationalToAdelicUnitary₂ E) (middleDegree E)),
    (∀ x, ∃ z : coefficientCohomology a (matRep l.ρ) (rationalToAdelicUnitary₂ E) (middleDegree E) → ℂ, x = ∑ y ∈ s, algebraMap ℂ T' (z y) • y) ∧ ∀ x ∈ s, g • x ≠ 0 →
      ∃ Pi : Cusp E (Fin (2 * Rank.r)), UnitaryTraceFormula.Coh l.a Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ SphericalOperatorEigenvalues.Loc a S x Pi.loc
def ChrKOf : Prop := LatticeCoefficientVanishingStatement → UnitaryCohomologyFiniteSpanning → CharZeroLiftStatements.BrU → IntegralDuality.UnitarySPartExists → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → GenericClassesCuspidal
def ForAllFintzenShinSettings (P : ∀ (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ)
    (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : UnitaryWeight E) (d k : ℕ) (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (Ol p))
    (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : Type) (pl : X → Pl E) (z : ∀ x, MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) (pl x)))
    (Z : X ⊕ IxL E ℓ → UUa E →₀ Matrix (Fin d) (Fin d) (Ol p)), Prop) : Prop :=
  ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ ι v w₀ l d k W W₀ lam X pl z Z, FintzenShinSetting ι S₀ J v w₀ l k W W₀ lam ℓ pl z Z →
    P N₁ E p S₀ S J ℓ ι v w₀ l d k W₀ lam X pl z Z
def ModTorsionCoefficientProperty : Prop := ForAllFintzenShinSettings fun N₁ E _ _ p _ S₀ S J ℓ ι v w₀ l d k W₀ lam X pl z Z => ∀ (lam' : unitaryProductLevel₂ J →* Multiplicative (ZMod (p ^ k)))
  (κ : Representation (Ol p) (unitaryProductLevel₂ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))) 𝓜 ev, (∀ u h, lam' u = lam ⟨unitaryLocalComponent w₀ u.1, h⟩) → WeightedShifting.IsARep p k lam' κ →
  PolynomialRingModel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ κ Z 𝓜 ev → Out ι S₀ S J v l (toC ι) pl z fun Q => ∀ y : groupCohomology 𝓜 (middleDegree E),
    (polynomialGenericElement E (Ol p) X ℓ * MvPolynomial.rename Sum.inl Q) • y ∈
      powerTorsionSubmodule (algebraMap (Ol p) (MvPolynomial (X ⊕ IxL E ℓ) (Ol p)) p) (groupCohomology 𝓜 (middleDegree E))
def ModTorsionPropertyOfInputs : Prop := CoefficientCharacterDecomposition → TwK → BrK → GenericClassesCuspidal → HeckeLevelAndRingChange → PaV → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → ModTorsionCoefficientProperty
def ExU : Prop := ForAllCMFieldsPrimes fun E _ _ p _ => ∀ (S₀ : Finset (Pl E)) (J : LocalLevelFamily E) (ℓ : ℕ) ι v w₀ l (d k : ℕ) W W₀ lam (X : Type) (pl : X → Pl E) z Z
  (N : Type) [AddCommGroup N] [Module (Ol p) N] (κ₀ : Representation (Ol p) (unitaryProductLevel₂ J) N), (∀ w, cP w ∈ S₀ ↔ w ∈ S₀) →
  FintzenShinSetting (d := d) ι S₀ J v w₀ l k W W₀ lam ℓ pl z Z → (∀ u, unitaryLocalComponent w₀ u.1 = 1 → κ₀ u = 1) → ∃ 𝓜 ev, PolynomialRingModel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ κ₀ Z 𝓜 ev
def UnitaryModelExistenceImplication : Prop := ExA → IntegralDuality.UnitarySPartExists → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → ExU
def TorsionCoefficientProperty : Prop := ForAllFintzenShinSettings fun N₁ E _ _ p _ S₀ S J ℓ ι v w₀ l d k W₀ lam X pl z Z => ∀ (r : ℕ) 𝓜 ev,
  PolynomialRingModel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ (1 : Representation (Ol p) (unitaryProductLevel₂ J) (Fin r → WeightedShifting.Ok p k)) Z 𝓜 ev →
  Out ι S₀ S J v l (toC ι) pl z fun Q => ∀ y ∈ InteriorCohomology (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily 𝓜 (middleDegree E),
    (polynomialGenericElement E (Ol p) X ℓ ^ N₁ * MvPolynomial.rename Sum.inl Q) • y = 0
def TorsionPropertyOfInputs : Prop := ModTorsionCoefficientProperty → VanishingInModel → ExU → ModelFunctoriality₂ → ModelExactness → ClassZeroOfComponentsZero → IndMap → InteriorClassLifting → CoefficientShortExactSequence → CoefficientCharacterDecomposition → PaV → OpZ → IntegralDuality.InteriorMapNaturality → TorsionCoefficientProperty
def FintzenShinLevelExists : Prop := ForAllCMFieldsPrimes fun E _ _ p _ => ∀ (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (v w₀ : Pl E) (k m : ℕ), LevelShape p S₀ S J →
  (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → ∃ (J' : LocalLevelFamily E) (lam : J' w₀ →* Multiplicative (ZMod (p ^ k))),
  LevelShape p S₀ S J' ∧ (∀ w, J' w ≤ J w) ∧ (∀ w, w ∉ S₀ ∨ w = v ∨ w = cP v → J' w = J w) ∧
  (∀ w ∈ S₀, w ≠ v → w ≠ cP v → J' w ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) ∧ (∃ r₀ X₀, IsCuspidalType p k r₀ (J' w₀) lam X₀) ∧
  ∀ x ∈ J' w₀, ∀ j, IsLocalUnitaryEmbedding w₀ j → unitaryLocalComponent (cP w₀) (j x) ∈ J' (cP w₀)
def LevFSOf : Prop := FSEx → FintzenShinLevelExists
def TopOf : Prop := TorsionCoefficientProperty → TorsionCoefficientKernel false → ExU → FintzenShinLevelExists → HkExt → HeckeLevelAndRingChange → OpZ → PaV → GenericElementCompatibility → IntegralDuality.InteriorMapNaturality → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → MaximalLevelStatement
end VectorRepresentationStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace VectorRepresentationStatements
variable [Rank]
def OutA {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (S₀ S : Finset (Pl E)) (J : LocalLevelFamily E) (v : Pl E)
    (l : UnitaryWeight E) {X Λ : Type} [CommRing Λ] (f : Λ →+* Ql p) (pl : X → Pl E)
    (z : ∀ x, MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) (pl x))) (P : MvPolynomial X Λ → Prop) : Prop :=
  ∃ (m : ℕ) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh l.a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, (w = v ∨ w ∉ S₀) → cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) e ((Pi j).loc w) y) ∧
    ∀ (jx : ∀ x, GLv (Fin (2 * Rank.r)) (pl x) →* UUa E) (Q : MvPolynomial X Λ), (∀ x, IsLocalUnitaryEmbedding (pl x) (jx x)) →
      (∀ j, MvPolynomial.map f Q ∈ Ideal.span {R : MvPolynomial X (Ql p) |
        ∃ w e, ∃ z' : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w), (w = v ∨ w ∉ S₀) ∧ cP w ≠ w ∧ IsLocalUnitaryEmbedding w e ∧
          ArithmeticGroupCohomology.polyOp (fun x => MonoidAlgebra.mapDomain (jx x) (z x)) R - MonoidAlgebra.mapDomain e z' ∈ (Level.triv (Ql p) (unitaryProductLevel₂ J)).ideal ∧
          ∀ y, IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) e ((Pi j).loc w) y → ((Pi j).loc w).π.asAlgebraHom (complexGroupAlgebraImage ι z') y = 0}) → P Q
def ModTorsionCoefficientLevelChange : Prop := ForAllFintzenShinSettings fun N₁ E _ _ p _ S₀ S J ℓ ι v w₀ l d k W₀ lam X pl z Z => ∀ (lam' : unitaryProductLevel₂ J →* Multiplicative (ZMod (p ^ k)))
  (κ : Representation (Ol p) (unitaryProductLevel₂ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))) 𝓜 ev (J₁ : LocalLevelFamily E), (∀ w, w ∉ S₀ ∨ w = v ∨ w = cP v → J w = J₁ w) →
  (∀ u h, lam' u = lam ⟨unitaryLocalComponent w₀ u.1, h⟩) → WeightedShifting.IsARep p k lam' κ →
  PolynomialRingModel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ κ Z 𝓜 ev → OutA ι S₀ S J₁ v l (algebraMap (Ol p) (Ql p)) pl z fun Q => ∀ y : groupCohomology 𝓜 (middleDegree E),
    (polynomialGenericElement E (Ol p) X ℓ * MvPolynomial.rename Sum.inl Q) • y ∈
      powerTorsionSubmodule (algebraMap (Ol p) (MvPolynomial (X ⊕ IxL E ℓ) (Ol p)) p) (groupCohomology 𝓜 (middleDegree E))
def AnnihilatorBaseCaseOfInputs : Prop := CoefficientCharacterDecomposition → TwK → BrK → GenericClassesCuspidal → HeckeLevelAndRingChange → PaV → IntegralDuality.UnitarySPartExists → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → ModTorsionCoefficientLevelChange
def TorsionCoefficientLevelChange : Prop := ForAllFintzenShinSettings fun N₁ E _ _ p _ S₀ S J ℓ ι v w₀ l d k W₀ lam X pl z Z => ∀ (r : ℕ) 𝓜 ev (J₁ : LocalLevelFamily E),
  (∀ w, w ∉ S₀ ∨ w = v ∨ w = cP v → J w = J₁ w) →
  PolynomialRingModel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ (1 : Representation (Ol p) (unitaryProductLevel₂ J) (Fin r → WeightedShifting.Ok p k)) Z 𝓜 ev →
  OutA ι S₀ S J₁ v l (algebraMap (Ol p) (Ql p)) pl z fun Q => ∀ y ∈ InteriorCohomology (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily 𝓜 (middleDegree E),
    (polynomialGenericElement E (Ol p) X ℓ ^ N₁ * MvPolynomial.rename Sum.inl Q) • y = 0
def AnnihilatorSecondStepOfInputs : Prop := ModTorsionCoefficientLevelChange → VanishingInModel → ExU → ModelFunctoriality₂ → ModelExactness → ClassZeroOfComponentsZero → IndMap → VectorRepresentationStatements.InteriorClassLifting → CoefficientShortExactSequence → CoefficientCharacterDecomposition → PaV → OpZ → IntegralDuality.InteriorMapNaturality → TorsionCoefficientLevelChange
def TopAOf : Prop := TorsionCoefficientLevelChange → TorsionCoefficientKernel false → ExU → FintzenShinLevelExists → HkExt → HeckeLevelAndRingChange → OpZ → PaV → GenericElementCompatibility → IntegralDuality.InteriorMapNaturality → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → MaximalLevelAnnihilatorForm
theorem asmA (exA : ExA) (morA : ModelFunctoriality₂) (sesA : ModelExactness) (sumH : ClassZeroOfComponentsZero) (indMap : IndMap) (liftA : VectorRepresentationStatements.LiftAOf) (brA : AbstractComparisonOfInputs)
    (dblZ : KernelIsIntegralDoubleCoset) (pairT : GenericElementCompatibility) (pairG : PairGOf) (vanK : VanKOf) (kerK : KerKOf) (kerL : KerLOf) (opZ : MatrixKernelOperatorImplication) (paV : PaV)
    (hkExt : SphericalExtensionOfLocal) (hkDn : HeckeLevelChangeOfInputs) (decA : DecAOf) (aSes : CoefficientShortExactSequence) (twK : TwistingImplication) (brK : LevelComparisonOfInputs) (chrK : ChrKOf) (gd0 : AnnihilatorBaseCaseOfInputs)
    (exU : UnitaryModelExistenceImplication) (gd1 : AnnihilatorSecondStepOfInputs) (fintzenShinLevelImplication_holds : LevFSOf) (top : TopAOf) : AnnihilatorFormOfInputs :=
  fun vT vO chr fs sh bc shp pU gU pS lR lM mL i1 sm _ cm lu ci =>
    top (gd1 (gd0 (decA lu) (twK lu) (brK (brA sh bc pS sumH indMap) pU gU)
        (chrK vO chr (unitaryBridgeImplication_holds (AbstractCohomologyComparison.bridgeOf bc shp ci) pU gU pS) pU lu) (hkDn pU lu) paV pU lu)
      (vanK vO sh (pairG lu) pU sm) (exU exA pU lu) morA sesA sumH indMap (liftA lR lM mL cm) aSes (decA lu) paV (opZ dblZ) i1)
      (kerL (kerK vT sh (pairG lu) pU indMap)) (exU exA pU lu) (fintzenShinLevelImplication_holds fs) (hkExt lu) (hkDn pU lu) (opZ dblZ) paV pairT i1 lu
end VectorRepresentationStatements
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace OperatorModelHypotheses
open MonoidAlgebra CosetSumOperators VectorRepresentationStatements
section
variable {Λ Q 𝒢 N Y : Type} [CommRing Λ] [CommRing Q] [Group 𝒢] [AddCommGroup N] [Module Λ N] {d : ℕ}
structure Hyp (f : Λ →+* Q) (K : Subgroup 𝒢) (e : 𝒢 →* 𝒢) (W : 𝒢 →* Matrix (Fin d) (Fin d) Q)
    (W₀ : K →* Matrix (Fin d) (Fin d) Λ) (κ₀ : Representation Λ K N) (o : Y → MonoidAlgebra Q 𝒢)
    (Z : Y → 𝒢 →₀ Matrix (Fin d) (Fin d) Λ) : Prop where
  inj : Function.Injective f
  idem : ∀ g, e (e g) = e g
  comm : ∀ g h, e h = 1 → e g * h = h * e g
  memK : ∀ k ∈ K, e k ∈ K
  WeightMapEqOne : ∀ g, W (e g) = 1
  W0 : ∀ k : K, (W₀ k).map f = W k.1
  ka : ∀ k : K, e k.1 = 1 → κ₀ k = 1
  eq_one_of_mem_support : ∀ y, ∀ g ∈ (o y).coeff.support, e g = 1
  hk : ∀ y, o y ∈ (ArithmeticGroupCohomology.Level.triv Q K).hecke
  cm : ∀ y y', o y * o y' - o y' * o y ∈ (ArithmeticGroupCohomology.Level.triv Q K).ideal
  mapEqCoeffSmul : ∀ y g, (Z y g).map f = (o y).coeff g • W g
def EquivariantVectorFunctions {K : Subgroup 𝒢} (W₀ : K →* Matrix (Fin d) (Fin d) Λ) (κ₀ : Representation Λ K N) : Submodule Λ (𝒢 → Fin d → N) where
  carrier := {F | ∀ (k : K) g, F (g * k) = vectorTensorRep W₀ κ₀ k⁻¹ (F g)}
  add_mem' ha hb k g := by simp [ha k g, hb k g]
  zero_mem' k g := by simp
  smul_mem' c F hF k g := by simp [hF k g]
theorem mem_equivariantVectorFunctions {K : Subgroup 𝒢} {W₀ : K →* Matrix (Fin d) (Fin d) Λ} {κ₀ : Representation Λ K N} {F : 𝒢 → Fin d → N} :
    F ∈ EquivariantVectorFunctions W₀ κ₀ ↔ ∀ (k : K) g, F (g * k) = vectorTensorRep W₀ κ₀ k⁻¹ (F g) := Iff.rfl
theorem matrixActionEnd_apply (A : Matrix (Fin d) (Fin d) Λ) (y : Fin d → N) : (matrixActionEnd A : Module.End Λ (Fin d → N)) y = mE A y := rfl
theorem mE_comp_linearMap (φ : N →ₗ[Λ] N) (A : Matrix (Fin d) (Fin d) Λ) (v : Fin d → N) :
    mE A (fun i => φ (v i)) = fun i => φ (mE A v i) := by
  funext i; simp [mE, map_sum, map_smul]
theorem mE_map_smul (c : Λ) (A : Matrix (Fin d) (Fin d) Λ) (v : Fin d → N) : mE A (c • v) = c • mE A v := by
  funext i; simp [mE, Finset.smul_sum, smul_comm c]
theorem kernelOperator_smul (x : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) 𝒢) (c : Λ) (F : 𝒢 → Fin d → N) :
    opM x (c • F) = c • opM x F := by
  funext g
  simp only [opM, Pi.smul_apply, mE_map_smul, Finsupp.smul_sum]
theorem kernelOperator_sub (x x' : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) 𝒢) (F : 𝒢 → Fin d → N) :
    opM (x - x') F = opM x F - opM x' F := by
  rw [eq_sub_iff_add_eq, ← kernelOperator_add₂, sub_add_cancel]
variable {f : Λ →+* Q} {K : Subgroup 𝒢} {e : 𝒢 →* 𝒢} {W : 𝒢 →* Matrix (Fin d) (Fin d) Q}
  {W₀ : K →* Matrix (Fin d) (Fin d) Λ} {κ₀ : Representation Λ K N} {o : Y → MonoidAlgebra Q 𝒢}
  {Z : Y → 𝒢 →₀ Matrix (Fin d) (Fin d) Λ}
theorem weightMatrix_eq_one_of_fixed (h : Hyp f K e W W₀ κ₀ o Z) (k : K) (hk : (k : 𝒢) = e k) : W₀ k = 1 := by
  apply Matrix.map_injective h.inj
  beta_reduce
  rw [h.W0, Matrix.map_one _ (map_zero f) (map_one f), hk, h.WeightMapEqOne]
theorem vrep_of_coe_eq_e (h : Hyp f K e W W₀ κ₀ o Z) (k : K) (hk : (k : 𝒢) = e k) (y : Fin d → N) :
    vectorTensorRep W₀ κ₀ k y = fun i => κ₀ k (y i) := by
  rw [vrep_apply₂, weightMatrix_eq_one_of_fixed h k hk, matrixActionEnd_apply, matrixAction_one₂]
theorem vrep_of_e_eq_one (h : Hyp f K e W W₀ κ₀ o Z) (k : K) (hk : e k = 1) (y : Fin d → N) : vectorTensorRep W₀ κ₀ k y = mE (W₀ k) y := by
  rw [vrep_apply₂, h.ka k hk]; rfl
theorem eq_one_of_mem_matrix_support (h : Hyp f K e W W₀ κ₀ o Z) (y : Y) (g : 𝒢) (hg : g ∈ (Z y).support) : e g = 1 := by
  apply h.eq_one_of_mem_support y g
  rw [Finsupp.mem_support_iff] at hg ⊢
  intro h0; apply hg; apply Matrix.map_injective h.inj
  beta_reduce
  rw [h.mapEqCoeffSmul, h0, zero_smul, Matrix.map_zero _ (map_zero f)]
theorem coeff_mul_map_eq_smul (z z' : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) 𝒢) (x x' : MonoidAlgebra Q 𝒢)
    (hz : ∀ g, (z.coeff g).map f = x.coeff g • W g) (hz' : ∀ g, (z'.coeff g).map f = x'.coeff g • W g) (g : 𝒢) :
    ((z * z').coeff g).map f = (x * x').coeff g • W g := by
  have hm : ∀ A : Matrix (Fin d) (Fin d) Λ, A.map f = f.mapMatrix A := fun _ => rfl
  rw [coeff_mul_apply_left, coeff_mul_apply_left, hm,
    Finsupp.sum_of_support_subset z.coeff (Finset.subset_union_left (s₂ := x.coeff.support)) (fun h r => r * z'.coeff (h⁻¹ * g)) (fun _ _ => zero_mul _),
    Finsupp.sum_of_support_subset x.coeff (Finset.subset_union_right (s₁ := z.coeff.support)) (fun h r => r * x'.coeff (h⁻¹ * g)) (fun _ _ => zero_mul _),
    map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_mul, ← hm, ← hm, hz, hz', Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul W, mul_inv_cancel_left]
end
end OperatorModelHypotheses
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GenericTorsionPair
theorem map_genericElement {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (N ℓ : ℕ) (t : ℕ → T) :
    f (WeightedShifting.heckeResultantGenericElement N ℓ t) = WeightedShifting.heckeResultantGenericElement N ℓ fun i => f (t i) := by
  unfold WeightedShifting.heckeResultantGenericElement
  rw [map_mul, map_prod]
  congr 1
  · simp
  · induction UnitarySimilitudeShimura.CC.Pres N ℓ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p x hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
theorem finite_places_over_prime (E : Fld) [NumberField E] {ℓ : ℕ} (h : ℓ.Prime) : {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}.Finite := by
  have : (Ideal.span {(ℓ : 𝓞 E)} : Ideal (𝓞 E)) ≠ 0 := by simpa using h.ne_zero
  refine (Ideal.finite_factors this).subset fun w hw => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)
theorem genericElementCompatibility_holds [Rank] : VectorRepresentationStatements.GenericElementCompatibility := by
  intro E _ T T' V V' _ _ _ _ _ _ b N ℓ t t' hℓ h
  let R : Subring (T × T') :=
    { carrier := {q | ∀ x, b (q.1 • x) = q.2 • b x}
      mul_mem' := fun ha hb x => by simp only [Prod.fst_mul, Prod.snd_mul, mul_smul]; rw [ha, hb]
      one_mem' := fun x => by simp
      add_mem' := fun ha hb x => by simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; rw [ha, hb]
      zero_mem' := fun x => by simp
      neg_mem' := fun ha x => by simp only [Prod.fst_neg, Prod.snd_neg, neg_smul, map_neg]; rw [ha] }
  have hf := finite_places_over_prime E hℓ
  have key : (∏ w ∈ hf.toFinset, WeightedShifting.heckeResultantGenericElement N ℓ fun i => (t w i, t' w i)) ∈ R :=
    prod_mem fun w hw => small_holds.2.1 _ R N ℓ _ fun i hi => h w (hf.mem_toFinset.1 hw) i hi
  intro x
  have := key x
  rw [finprod_mem_eq_finite_toFinset_prod _ hf, finprod_mem_eq_finite_toFinset_prod _ hf]
  rw [Prod.fst_prod, Prod.snd_prod] at this
  have e1 : ∀ w, (WeightedShifting.heckeResultantGenericElement N ℓ fun i => (t w i, t' w i)).1 = WeightedShifting.heckeResultantGenericElement N ℓ (t w) := fun w => map_genericElement (RingHom.fst T T') N ℓ _
  have e2 : ∀ w, (WeightedShifting.heckeResultantGenericElement N ℓ fun i => (t w i, t' w i)).2 = WeightedShifting.heckeResultantGenericElement N ℓ (t' w) := fun w => map_genericElement (RingHom.snd T T') N ℓ _
  simpa only [e1, e2] using this
end GenericTorsionPair
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IntegralDoubleCoset
theorem matrixActionEnd_intCast {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] {d : ℕ} (c : ℤ) (x : Fin d → N) :
    matrixActionEnd (M' := N) ((c : Λ) • (1 : Matrix (Fin d) (Fin d) Λ)) x = c • x := by
  funext i
  simp [matrixActionEnd, Matrix.smul_apply, Matrix.one_apply, ite_smul, Int.cast_smul_eq_zsmul]
theorem dblZ : VectorRepresentationStatements.KernelIsIntegralDoubleCoset := by
  classical
  intro Λ Q H 𝒢 N _ _ _ _ _ _ d f j Kw δ Z hf hQ hj hZ F g
  haveI := hQ
  have hZ' : ∀ h, Z h = (((ArithmeticGroupCohomology.dbl ℤ j Kw δ).coeff h : ℤ) : Λ) • (1 : Matrix (Fin d) (Fin d) Λ) := by
    intro h; ext a b
    apply hf
    have := congrArg (fun M => M a b) (hZ h)
    simp only [Matrix.map_apply, DoubleCosetCoefficients.dbl_coeff Q j hj] at this
    rw [this]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [DoubleCosetCoefficients.transl_apply]
  calc (Z.sum fun h A => matrixActionEnd A (F (g * h)))
      = ∑ h ∈ Z.support ∪ (ArithmeticGroupCohomology.dbl ℤ j Kw δ).coeff.support, matrixActionEnd (M' := N) (Z h) (F (g * h)) :=
        Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => by funext k; simp [matrixActionEnd])
    _ = ∑ h ∈ Z.support ∪ (ArithmeticGroupCohomology.dbl ℤ j Kw δ).coeff.support, (ArithmeticGroupCohomology.dbl ℤ j Kw δ).coeff h • F (g * h) :=
        Finset.sum_congr rfl fun h _ => by rw [hZ' h, matrixActionEnd_intCast]
    _ = _ := (Finsupp.sum_of_support_subset (ArithmeticGroupCohomology.dbl ℤ j Kw δ).coeff Finset.subset_union_right (fun h c => c • F (g * h))
        (fun _ _ => zero_smul ℤ _)).symm
end IntegralDoubleCoset
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IntegralMatrixOperators
open VectorRepresentationStatements
variable [Rank]
theorem matrixActionEnd_add {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] {d : ℕ} (A B : Matrix (Fin d) (Fin d) Λ) (y : Fin d → N) :
    matrixActionEnd (M' := N) (A + B) y = matrixActionEnd A y + matrixActionEnd B y := by
  funext i; simp [matrixActionEnd, add_smul, Finset.sum_add_distrib]
theorem matrixActionEnd_zero {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] {d : ℕ} (y : Fin d → N) :
    matrixActionEnd (M' := N) (0 : Matrix (Fin d) (Fin d) Λ) y = 0 := by
  funext i; simp [matrixActionEnd]
theorem part1 {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {Λ T N : Type} [CommRing Λ] [Algebra Λ (Ol p)]
    [CommRing T] [Algebra Λ T] [AddCommGroup N] [Module Λ N] {v : Pl E} {d : ℕ}
    (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (𝓜 : Rep.{0} T (UUq E)) (ev : 𝓜.V →+ (UUa E → Fin d → N))
    (w : Pl E) (z : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w)) (t : T) (h : OpV (Λ := Λ) W 𝓜 ev w z t) :
    ∃ Z : UUa E →₀ Matrix (Fin d) (Fin d) Λ, OpC W w z Z ∧ ActsByMatrixKernel 𝓜 ev t Z := by
  classical
  obtain ⟨h1, h2, j, hj, A, hA, hK⟩ := h
  have jinj : Function.Injective j := fun a b e => by rw [← hj.self a, ← hj.self b, e]
  refine ⟨∑ x ∈ z.coeff.support, Finsupp.single (j x) (A x), ⟨h1, h2, j, hj, fun g => ?_⟩, fun x g => ?_⟩
  · by_cases hg : ∃ a, j a = g
    · obtain ⟨a, rfl⟩ := hg
      have e1 : (∑ x ∈ z.coeff.support, Finsupp.single (j x) (A x)) (j a) = if a ∈ z.coeff.support then A a else 0 := by
        rw [Finsupp.finset_sum_apply]
        simp only [Finsupp.single_apply, jinj.eq_iff]
        exact Finset.sum_ite_eq' _ _ _
      have e2 : (MonoidAlgebra.mapDomain j z).coeff (j a) = z.coeff a := by
        simp only [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff]
        exact Finsupp.mapDomain_apply_of_injective jinj _ _
      rw [e1, e2]
      split_ifs with ha
      · exact hA a ha
      · rw [Finsupp.notMem_support_iff.1 ha, zero_smul]
        ext; simp [toQ]
    · simp only [not_exists] at hg
      have e1 : (∑ x ∈ z.coeff.support, Finsupp.single (j x) (A x)) g = 0 := by
        rw [Finsupp.finset_sum_apply]
        exact Finset.sum_eq_zero fun x _ => by simp [hg x]
      have e2 : (MonoidAlgebra.mapDomain j z).coeff g = 0 := by
        simp only [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff]
        exact Finsupp.mapDomain_notin_range _ _ (by rintro ⟨a, rfl⟩; exact hg a rfl)
      rw [e1, e2, zero_smul]
      ext; simp [toQ]
  · rw [hK x g, ← Finsupp.sum_finsetSum_index (h := fun h (A : Module.End Λ (Fin d → N)) => A (ev x (g * h)))
      (fun _ => LinearMap.zero_apply _) (fun _ _ _ => LinearMap.add_apply _ _ _),
      ← Finsupp.sum_finsetSum_index (h := fun h (B : Matrix (Fin d) (Fin d) Λ) => matrixActionEnd (M' := N) B (ev x (g * h)))
      (fun _ => matrixActionEnd_zero (Λ := Λ) _) (fun _ B C => matrixActionEnd_add B C _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_single_index (h := fun h (B : Module.End Λ (Fin d → N)) => B (ev x (g * h))) (LinearMap.zero_apply _),
      Finsupp.sum_single_index (h := fun h (B : Matrix (Fin d) (Fin d) Λ) => matrixActionEnd (M' := N) B (ev x (g * h))) (matrixActionEnd_zero (Λ := Λ) _)]
theorem part2 {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {Λ T N : Type} [CommRing Λ] [Algebra Λ (Ol p)]
    [CommRing T] [Algebra Λ T] [AddCommGroup N] [Module Λ N] {v : Pl E} {d : ℕ}
    (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (𝓜 : Rep.{0} T (UUq E)) (ev : 𝓜.V →+ (UUa E → Fin d → N))
    (hΛ : Function.Injective (algebraMap Λ (Ol p))) (w : Pl E) (i : ℕ) (t : T) (Z : UUa E →₀ Matrix (Fin d) (Fin d) Λ)
    (hw : w ≠ v) (hw' : w ≠ cP v) (hC : OpC W w (dbL (Ql p) w i) Z) (hA : ActsByMatrixKernel 𝓜 ev t Z) : ∃ j, IsLocalUnitaryEmbedding w j ∧
      ∀ x, ev (t • x) = ArithmeticGroupCohomology.transl (Fin d → N) (ArithmeticGroupCohomology.dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (ev x) := by
  classical
  obtain ⟨h1, h2, j, hj, hZ⟩ := hC
  have jinj : Function.Injective j := fun a b e => by rw [← hj.self a, ← hj.self b, e]
  have hvw : v ≠ cP w := fun e => hw' (by rw [e, UnitaryLift.conjPlace_conjPlace₆])
  refine ⟨j, hj, fun x => funext fun g => ?_⟩
  rw [hA x g]
  refine IntegralDoubleCoset.dblZ Λ (Ql p) _ (UUa E) N d ((Ol p).subtype.comp (algebraMap Λ (Ol p))) j _ _ Z
    (Subtype.val_injective.comp hΛ) inferInstance jinj (fun g => ?_) (ev x) g
  have e := hZ g
  by_cases hg : ∃ a, j a = g
  · obtain ⟨a, rfl⟩ := hg
    rw [hj.other a v (Ne.symm hw) hvw, map_one] at e
    exact e
  · simp only [not_exists] at hg
    have e2 : (MonoidAlgebra.mapDomain j (dbL (Ql p) w i)).coeff g = 0 := by
      simp only [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff]
      exact Finsupp.mapDomain_notin_range _ _ (by rintro ⟨a, rfl⟩; exact hg a rfl)
    rw [e2, zero_smul] at e
    rw [e2, zero_smul]
    exact e
theorem opZ : OpZ := by
  intro E _ _ p _ Λ T N _ _ _ _ _ _ v d W 𝓜 ev hΛ
  exact ⟨fun w z t h => part1 W 𝓜 ev w z t h, fun w i t Z hw hw' hC hA => part2 W 𝓜 ev hΛ w i t Z hw hw' hC hA⟩
end IntegralMatrixOperators
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace OperatorPreservesModel
open MonoidAlgebra CosetSumOperators VectorRepresentationStatements OperatorModelHypotheses
section
variable {Λ Q 𝒢 N Y : Type} [CommRing Λ] [CommRing Q] [Group 𝒢] [AddCommGroup N] [Module Λ N] {d : ℕ}
  {f : Λ →+* Q} {K : Subgroup 𝒢} {e : 𝒢 →* 𝒢} {W : 𝒢 →* Matrix (Fin d) (Fin d) Q}
  {W₀ : K →* Matrix (Fin d) (Fin d) Λ} {κ₀ : Representation Λ K N} {o : Y → MonoidAlgebra Q 𝒢}
  {Z : Y → 𝒢 →₀ Matrix (Fin d) (Fin d) Λ}
theorem kernelOperator_equivariant_of_fixed (h : Hyp f K e W W₀ κ₀ o Z) (y : Y) (F : 𝒢 → Fin d → N) (hF : F ∈ EquivariantVectorFunctions W₀ κ₀) (c : K) (hc0 : (c : 𝒢) = e c)
    (g : 𝒢) : opM (ofCoeff (Z y)) F (g * c) = vectorTensorRep W₀ κ₀ c⁻¹ (opM (ofCoeff (Z y)) F g) := by
  have hc : ((c⁻¹ : K) : 𝒢) = e ((c⁻¹ : K) : 𝒢) := by rw [Subgroup.coe_inv, map_inv, ← hc0]
  have hterm : ∀ h' ∈ (Z y).support, mE (Z y h') (F (g * c * h')) = fun i => κ₀ c⁻¹ (mE (Z y h') (F (g * h')) i) := by
    intro h' hh
    have hcomm : (c : 𝒢) * h' = h' * c := by rw [hc0]; exact h.comm _ _ (eq_one_of_mem_matrix_support h y h' hh)
    rw [mul_assoc, hcomm, ← mul_assoc, (mem_equivariantVectorFunctions.1 hF) c (g * h'), vrep_of_coe_eq_e h _ hc, mE_comp_linearMap]
  rw [vrep_of_coe_eq_e h _ hc]
  simp only [opM, coeff_ofCoeff, Finsupp.sum]
  rw [Finset.sum_congr rfl hterm]
  funext i
  simp only [Finset.sum_apply, map_sum]
theorem kernelOperator_equivariant_of_ker (h : Hyp f K e W W₀ κ₀ o Z) (y : Y) (F : 𝒢 → Fin d → N) (hF : F ∈ EquivariantVectorFunctions W₀ κ₀) (k : K) (hk : e k = 1)
    (g : 𝒢) : opM (ofCoeff (Z y)) F (g * k) = vectorTensorRep W₀ κ₀ k⁻¹ (opM (ofCoeff (Z y)) F g) := by
  have hki : e ((k⁻¹ : K) : 𝒢) = 1 := by simp [hk]
  rw [vrep_of_e_eq_one h _ hki]
  have hF' : ∀ (k' : K) g, e k' = 1 → F (g * k') = mE (W₀ k'⁻¹) (F g) := fun k' g hk' => by
    rw [(mem_equivariantVectorFunctions.1 hF) k' g, vrep_of_e_eq_one h _ (by simp [hk'])]
  have hI : single (k : 𝒢) (1 : Q) * o y - o y ∈ (ArithmeticGroupCohomology.Level.triv Q K).ideal := by
    have hg : single (k : 𝒢) (1 : Q) - single 1 (1 : Q) ∈ (ArithmeticGroupCohomology.Level.triv Q K).ideal := Ideal.subset_span ⟨k, rfl⟩
    have := h.hk y _ hg
    rwa [sub_mul, ← one_def, one_mul] at this
  have hS : ∀ g' ∈ (single (k : 𝒢) (1 : Q) * o y - o y).coeff.support, e g' = 1 := by
    intro g' hg'
    rw [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply, coeff_single_mul_apply, one_mul] at hg'
    by_cases h0 : (o y).coeff g' = 0
    · rw [h0, sub_zero] at hg'
      have := h.eq_one_of_mem_support y _ (Finsupp.mem_support_iff.2 hg')
      rw [map_mul, map_inv, hk, inv_one, one_mul] at this; exact this
    · exact h.eq_one_of_mem_support y _ (Finsupp.mem_support_iff.2 h0)
  have hZ : ∀ g', ((single (k : 𝒢) (1 : Matrix (Fin d) (Fin d) Λ) * ofCoeff (Z y) -
      single 1 (W₀ k⁻¹) * ofCoeff (Z y)).coeff g').map f = W ((k : 𝒢)⁻¹) * ((single (k : 𝒢) (1 : Q) * o y - o y).coeff g' • W g') := by
    intro g'
    have hm : ∀ A : Matrix (Fin d) (Fin d) Λ, A.map f = f.mapMatrix A := fun _ => rfl
    simp only [coeff_sub, Finsupp.sub_apply, coeff_single_mul_apply, one_mul, inv_one, coeff_ofCoeff]
    rw [hm, map_sub f.mapMatrix, map_mul f.mapMatrix, ← hm, ← hm, ← hm, h.mapEqCoeffSmul, h.mapEqCoeffSmul, h.W0, Subgroup.coe_inv, map_mul W]
    simp only [sub_smul, Matrix.mul_sub, Matrix.mul_smul]
  have hkill := congrFun (CosetSumAnnihilation.kill f h.inj K e W W₀ h.W0 (W ((k : 𝒢)⁻¹)) _ hI hS _ hZ F hF') g
  rw [kernelOperator_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hkill
  have h1 : opM (ofCoeff (Z y)) F (g * k) = opM (single (k : 𝒢) 1 * ofCoeff (Z y)) F g := by
    rw [kernelOperator_mul, kernelOperator_single, matrixAction_one₂]
  have h2 : mE (W₀ k⁻¹) (opM (ofCoeff (Z y)) F g) = opM (single 1 (W₀ k⁻¹) * ofCoeff (Z y)) F g := by
    rw [kernelOperator_mul, kernelOperator_single, mul_one]
  rw [h1, h2, hkill]
theorem operator_mem_equivariant_space (h : Hyp f K e W W₀ κ₀ o Z) (y : Y) (F : 𝒢 → Fin d → N) (hF : F ∈ EquivariantVectorFunctions W₀ κ₀) :
    opM (ofCoeff (Z y)) F ∈ EquivariantVectorFunctions W₀ κ₀ := by
  rw [mem_equivariantVectorFunctions]
  intro k g
  set c : K := ⟨e k, h.memK k k.2⟩ with hcdef
  have hc0 : (c : 𝒢) = e c := by show e k = e (e k); rw [h.idem]
  have hk' : e ((c⁻¹ * k : K) : 𝒢) = 1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, ← hc0]; exact inv_mul_cancel _
  have hkk : (k : 𝒢) = c * ((c⁻¹ * k : K) : 𝒢) := by rw [← Subgroup.coe_mul, mul_inv_cancel_left]
  rw [hkk, ← mul_assoc, kernelOperator_equivariant_of_ker h y F hF _ hk', kernelOperator_equivariant_of_fixed h y F hF c hc0, ← Module.End.mul_apply, ← map_mul,
    show (c⁻¹ * k)⁻¹ * c⁻¹ = k⁻¹ by group]
end
end OperatorPreservesModel
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace ModelOperatorAlgebra
open MonoidAlgebra CosetSumOperators VectorRepresentationStatements OperatorModelHypotheses OperatorPreservesModel
section
variable {Λ Q Γ 𝒢 N Y : Type} [CommRing Λ] [CommRing Q] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N] {d : ℕ}
  {f : Λ →+* Q} {K : Subgroup 𝒢} {e : 𝒢 →* 𝒢} {W : 𝒢 →* Matrix (Fin d) (Fin d) Q}
  {W₀ : K →* Matrix (Fin d) (Fin d) Λ} {κ₀ : Representation Λ K N} {o : Y → MonoidAlgebra Q 𝒢}
  {Z : Y → 𝒢 →₀ Matrix (Fin d) (Fin d) Λ}
theorem eq_one_of_mem_support_mul (x x' : MonoidAlgebra Q 𝒢) (hx : ∀ g ∈ x.coeff.support, e g = 1)
    (hx' : ∀ g ∈ x'.coeff.support, e g = 1) : ∀ g ∈ (x * x').coeff.support, e g = 1 := by
  intro g hg
  by_contra hne
  apply Finsupp.mem_support_iff.1 hg
  rw [coeff_mul_apply_left, Finsupp.sum]
  refine Finset.sum_eq_zero fun h hh => ?_
  have h0 : x'.coeff (h⁻¹ * g) = 0 := by
    by_contra h1
    apply hne
    have := hx' _ (Finsupp.mem_support_iff.2 h1)
    rw [map_mul, map_inv, hx h hh, inv_one, one_mul] at this; exact this
  rw [h0, mul_zero]
theorem eq_one_of_mem_support_sub (x x' : MonoidAlgebra Q 𝒢) (hx : ∀ g ∈ x.coeff.support, e g = 1)
    (hx' : ∀ g ∈ x'.coeff.support, e g = 1) : ∀ g ∈ (x - x').coeff.support, e g = 1 := by
  intro g hg
  rw [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply] at hg
  by_cases h0 : x.coeff g = 0
  · rw [h0, zero_sub, neg_ne_zero] at hg; exact hx' g (Finsupp.mem_support_iff.2 hg)
  · exact hx g (Finsupp.mem_support_iff.2 h0)
def opV (h : Hyp f K e W W₀ κ₀ o Z) (y : Y) : Module.End Λ (EquivariantVectorFunctions W₀ κ₀) where
  toFun F := ⟨opM (ofCoeff (Z y)) F.1, operator_mem_equivariant_space h y F.1 F.2⟩
  map_add' F F' := Subtype.ext (kernelOperator_add_right _ _ _)
  map_smul' c F := Subtype.ext (kernelOperator_smul _ _ _)
theorem coe_equivariantOperator (h : Hyp f K e W W₀ κ₀ o Z) (y : Y) (F : EquivariantVectorFunctions W₀ κ₀) :
    ((opV h y F : EquivariantVectorFunctions W₀ κ₀) : 𝒢 → Fin d → N) = opM (ofCoeff (Z y)) F.1 := rfl
theorem equivariantOperator_comm (h : Hyp f K e W W₀ κ₀ o Z) (y y' : Y) : opV h y * opV h y' = opV h y' * opV h y := by
  refine LinearMap.ext fun F => Subtype.ext ?_
  simp only [Module.End.mul_apply, coe_equivariantOperator]
  rw [← kernelOperator_mul, ← kernelOperator_mul, ← sub_eq_zero, ← kernelOperator_sub]
  have hm : ∀ A : Matrix (Fin d) (Fin d) Λ, A.map f = f.mapMatrix A := fun _ => rfl
  have hz : ∀ y g, ((ofCoeff (Z y)).coeff g).map f = (o y).coeff g • W g := fun y g => h.mapEqCoeffSmul y g
  refine CosetSumAnnihilation.kill f h.inj K e W W₀ h.W0 1 _ (h.cm y y')
    (eq_one_of_mem_support_sub _ _ (eq_one_of_mem_support_mul _ _ (h.eq_one_of_mem_support y) (h.eq_one_of_mem_support y')) (eq_one_of_mem_support_mul _ _ (h.eq_one_of_mem_support y') (h.eq_one_of_mem_support y))) _ ?_ F.1 ?_
  · intro g
    rw [one_mul, coeff_sub, Finsupp.sub_apply, coeff_sub, Finsupp.sub_apply, sub_smul, hm, map_sub f.mapMatrix, ← hm, ← hm,
      coeff_mul_map_eq_smul _ _ _ _ (hz y) (hz y'), coeff_mul_map_eq_smul _ _ _ _ (hz y') (hz y)]
  · intro k g hk
    rw [(mem_equivariantVectorFunctions.1 F.2) k g, vrep_of_e_eq_one h _ (by simp [hk])]
def tr (ι : Γ →* 𝒢) (γ : Γ) : Module.End Λ (EquivariantVectorFunctions W₀ κ₀) where
  toFun F := ⟨fun g => F.1 ((ι γ)⁻¹ * g), fun k g => by
    show F.1 ((ι γ)⁻¹ * (g * k)) = vectorTensorRep W₀ κ₀ k⁻¹ (F.1 ((ι γ)⁻¹ * g))
    rw [← mul_assoc]; exact (mem_equivariantVectorFunctions.1 F.2) k _⟩
  map_add' F F' := rfl
  map_smul' c F := rfl
theorem tr_comm (h : Hyp f K e W W₀ κ₀ o Z) (ι : Γ →* 𝒢) (γ : Γ) (y : Y) : tr ι γ * opV h y = opV h y * tr ι γ := by
  refine LinearMap.ext fun F => Subtype.ext ?_
  funext g
  simp only [Module.End.mul_apply, coe_equivariantOperator]
  show opM (ofCoeff (Z y)) F.1 ((ι γ)⁻¹ * g) = opM (ofCoeff (Z y)) (fun g => F.1 ((ι γ)⁻¹ * g)) g
  simp only [opM, mul_assoc]
def phi (h : Hyp f K e W W₀ κ₀ o Z) : MvPolynomial Y Λ →ₐ[Λ] Module.End Λ (EquivariantVectorFunctions W₀ κ₀) :=
  letI : CommRing (Algebra.adjoin Λ (Set.range (opV h))) :=
    Algebra.adjoinCommRingOfComm Λ (s := Set.range (opV h)) (by rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ -; exact equivariantOperator_comm h y y')
  (Algebra.adjoin Λ (Set.range (opV h))).val.comp (MvPolynomial.aeval fun y => ⟨opV h y, Algebra.subset_adjoin ⟨y, rfl⟩⟩)
theorem phi_X (h : Hyp f K e W W₀ κ₀ o Z) (y : Y) : phi h (MvPolynomial.X y) = opV h y := by
  simp [phi]
theorem phi_mem (h : Hyp f K e W W₀ κ₀ o Z) (p : MvPolynomial Y Λ) : phi h p ∈ Algebra.adjoin Λ (Set.range (opV h)) := by
  simp only [phi, AlgHom.comp_apply, Subalgebra.coe_val]
  exact Subtype.prop _
theorem tr_phi (h : Hyp f K e W W₀ κ₀ o Z) (ι : Γ →* 𝒢) (γ : Γ) (p : MvPolynomial Y Λ) :
    tr ι γ * phi h p = phi h p * tr ι γ := by
  have hle : Algebra.adjoin Λ (Set.range (opV h)) ≤ Subalgebra.centralizer Λ {tr ι γ} := Algebra.adjoin_le (by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro b hb
    rw [Set.mem_singleton_iff.1 hb]
    exact tr_comm h ι γ y)
  have := hle (phi_mem h p)
  rw [Subalgebra.mem_centralizer_iff] at this
  exact this _ rfl
end
end ModelOperatorAlgebra
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace ModelModuleStructure
open MonoidAlgebra CosetSumOperators VectorRepresentationStatements OperatorModelHypotheses OperatorPreservesModel ModelOperatorAlgebra
section
variable {Λ Q Γ 𝒢 N Y : Type} [CommRing Λ] [CommRing Q] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N] {d : ℕ}
  {f : Λ →+* Q} {K : Subgroup 𝒢} {e : 𝒢 →* 𝒢} {W : 𝒢 →* Matrix (Fin d) (Fin d) Q}
  {W₀ : K →* Matrix (Fin d) (Fin d) Λ} {κ₀ : Representation Λ K N} {o : Y → MonoidAlgebra Q 𝒢}
  {Z : Y → 𝒢 →₀ Matrix (Fin d) (Fin d) Λ}
def EquivariantFunctionModel (h : Hyp f K e W W₀ κ₀ o Z) : Type := EquivariantVectorFunctions W₀ κ₀
instance instAddCommGroupModel (h : Hyp f K e W W₀ κ₀ o Z) : AddCommGroup (EquivariantFunctionModel h) := inferInstanceAs (AddCommGroup (EquivariantVectorFunctions W₀ κ₀))
instance instModuleModel (h : Hyp f K e W W₀ κ₀ o Z) : Module (MvPolynomial Y Λ) (EquivariantFunctionModel h) :=
  Module.compHom (EquivariantVectorFunctions W₀ κ₀) (phi h).toRingHom
def toV (h : Hyp f K e W W₀ κ₀ o Z) (x : EquivariantFunctionModel h) : EquivariantVectorFunctions W₀ κ₀ := x
def ofV (h : Hyp f K e W W₀ κ₀ o Z) (x : EquivariantVectorFunctions W₀ κ₀) : EquivariantFunctionModel h := x
theorem equivariantFunctionModel_smul (h : Hyp f K e W W₀ κ₀ o Z) (p : MvPolynomial Y Λ) (x : EquivariantFunctionModel h) :
    toV h (p • x) = phi h p (toV h x) := rfl
def leftTranslationModelRep (h : Hyp f K e W W₀ κ₀ o Z) (ι : Γ →* 𝒢) : Representation (MvPolynomial Y Λ) Γ (EquivariantFunctionModel h) where
  toFun γ :=
    { toFun := fun F => ofV h (tr ι γ (toV h F))
      map_add' := fun F F' => map_add (tr ι γ) (toV h F) (toV h F')
      map_smul' := fun p F => by
        show tr ι γ (phi h p (toV h F)) = phi h p (tr ι γ (toV h F))
        rw [← Module.End.mul_apply, tr_phi, Module.End.mul_apply] }
  map_one' := by
    refine LinearMap.ext fun F => ?_
    show tr ι 1 (toV h F) = toV h F
    refine Subtype.ext (funext fun g => ?_)
    show (toV h F).1 ((ι 1)⁻¹ * g) = (toV h F).1 g
    rw [map_one, inv_one, one_mul]
  map_mul' a b := by
    refine LinearMap.ext fun F => ?_
    show tr ι (a * b) (toV h F) = tr ι a (tr ι b (toV h F))
    refine Subtype.ext (funext fun g => ?_)
    show (toV h F).1 ((ι (a * b))⁻¹ * g) = (toV h F).1 ((ι b)⁻¹ * ((ι a)⁻¹ * g))
    rw [map_mul, mul_inv_rev, mul_assoc]
def evV (h : Hyp f K e W W₀ κ₀ o Z) : EquivariantFunctionModel h →+ (𝒢 → Fin d → N) where
  toFun F := (toV h F).1
  map_zero' := rfl
  map_add' _ _ := rfl
theorem exA : ExA := by
  intro Λ Q Γ 𝒢 N Y _ _ _ _ _ _ d f ι K e W W₀ κ₀ o Z hf hi hc hK hW hW0 hk ho hh hcm hz
  have h : Hyp f K e W W₀ κ₀ o Z := ⟨hf, hi, hc, hK, hW, hW0, hk, ho, hh, hcm, hz⟩
  refine ⟨Rep.of (leftTranslationModelRep h ι), evV h, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro x x' hxx
    exact (Subtype.ext hxx : toV h x = toV h x')
  · intro F
    refine ⟨?_, fun hF => ⟨ofV h ⟨F, hF⟩, rfl⟩⟩
    rintro ⟨x, rfl⟩
    exact (toV h x).2
  · intro γ x g
    show (toV h (ofV h (tr ι γ (toV h x)))).1 g = (toV h x).1 ((ι γ)⁻¹ * g)
    rfl
  · intro c x
    show (phi h (algebraMap Λ (MvPolynomial Y Λ) c) (toV h x)).1 = c • (toV h x).1
    rw [AlgHom.commutes]
    rfl
  · intro y x g
    show (phi h (MvPolynomial.X y) (toV h x)).1 g = _
    rw [phi_X]
    rfl
end
end ModelModuleStructure
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
namespace ModelExistence
theorem modelExistence_holds : VectorRepresentationStatements.ExA := ModelModuleStructure.exA
end ModelExistence
end AutomorphicCohomology
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace InteriorCohomologyAnnihilation
open VectorRepresentationStatements
variable {Λ O T Γ 𝒢 M N Y : Type} [CommRing Λ] [CommRing O] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup M] [Module Λ M]
  [AddCommGroup N] [Module O N] {d : ℕ} (f : Λ →+* O) (φ : M →+ N) (hφ : ∀ (c : Λ) y, φ (c • y) = f c • φ y)
include hφ
theorem mat_map (A : Matrix (Fin d) (Fin d) Λ) (y : Fin d → M) (i : Fin d) :
    φ (matrixActionEnd A y i) = matrixActionEnd (A.map f) (fun j => φ (y j)) i := by
  show φ (∑ j, A i j • y j) = ∑ j, f (A i j) • φ (y j)
  simp only [map_sum, hφ]
theorem eqv {K K' : Subgroup 𝒢} (hle : K' ≤ K) (W₀ : K →* Matrix (Fin d) (Fin d) Λ) (W₁ : K' →* Matrix (Fin d) (Fin d) O)
    (κ' : Representation Λ K M) (κ : Representation Λ K (Fin d → M)) (hκ : ∀ u y, κ u y = matrixActionEnd (W₀ u) fun i => κ' u (y i))
    (h1 : ∀ k : K', κ' ⟨k.1, hle k.2⟩ = 1) (hW : ∀ k : K', W₁ k = (W₀ ⟨k.1, hle k.2⟩).map f) (k : K') (y : Fin d → M) :
    φ.compLeft (Fin d) (κ ⟨k.1, hle k.2⟩ y) = vectorTensorRep W₁ (1 : Representation O K' N) k (φ.compLeft (Fin d) y) := by
  funext i
  rw [hκ, h1, vrep_apply₂, hW]
  exact mat_map f φ hφ _ _ i
theorem exB {ι : Γ →* 𝒢} {K K' : Subgroup 𝒢} (hle : K' ≤ K) (W₁ : K' →* Matrix (Fin d) (Fin d) O)
    (κ : Representation Λ K (Fin d → M)) (he : ∀ (k : K') y,
      φ.compLeft (Fin d) (κ ⟨k.1, hle k.2⟩ y) = vectorTensorRep W₁ (1 : Representation O K' N) k (φ.compLeft (Fin d) y))
    {𝓜 : Rep.{0} T Γ} {ev} (h : IsInducedFunctionModule ι K κ 𝓜 ev) (s : Y → T) (Z : Y → 𝒢 →₀ Matrix (Fin d) (Fin d) Λ) (hZ : ∀ y, ActsByMatrixKernel 𝓜 ev (s y) (Z y))
    {𝓜' : Rep.{0} (MvPolynomial Y O) Γ} {ev'}
    (h' : PolynomialRingModel ι K' W₁ (1 : Representation O K' N) (fun y => (Z y).mapRange (fun A => A.map f) (by simp)) 𝓜' ev') :
    ∃ b : 𝓜.V →+ 𝓜'.V, (∀ x g, ev' (b x) g = φ.compLeft (Fin d) (ev x g)) ∧ (∀ γ x, b (𝓜.ρ γ x) = 𝓜'.ρ γ (b x)) ∧
      (∀ y x, b (s y • x) = (MvPolynomial.X y : MvPolynomial Y O) • b x) ∧
      ∀ (c : Λ) x, b (algebraMap Λ T c • x) = (MvPolynomial.C (f c) : MvPolynomial Y O) • b x := by
  have ex : ∀ x, (fun g => φ.compLeft (Fin d) (ev x g)) ∈ Set.range ev' := fun x => (h'.ind.rng _).2 fun k g => by
    have := (h.rng _).1 ⟨x, rfl⟩ ⟨k.1, hle k.2⟩ g
    show φ.compLeft (Fin d) (ev x (g * k.1)) = _
    rw [this]
    exact he k⁻¹ _
  choose b hb using ex
  have hb' : ∀ x g, ev' (b x) g = φ.compLeft (Fin d) (ev x g) := fun x g => congrFun (hb x) g
  refine ⟨AddMonoidHom.mk' b fun x y => h'.ind.inj (funext fun g => ?_), hb', fun γ x => h'.ind.inj (funext fun g => ?_),
    fun y x => h'.ind.inj (funext fun g => ?_), fun c x => h'.ind.inj (funext fun g => ?_)⟩
  · rw [map_add, Pi.add_apply, hb', hb', hb', map_add, Pi.add_apply, map_add]
  · show ev' (b _) g = ev' (𝓜'.ρ γ (b x)) g
    rw [h'.ind.act, hb', hb', h.act]
  · show ev' (b _) g = ev' (_ • b x) g
    rw [h'.ops y, hb', hZ y, Finsupp.sum_mapRange_index (fun a => by funext i; simp [matrixActionEnd]), map_finsuppSum]
    refine Finsupp.sum_congr fun a _ => funext fun i => ?_
    rw [hb']
    exact mat_map f φ hφ _ _ i
  · show ev' (b _) g = ev' (_ • b x) g
    have := h'.ind.sca (f c) (b x)
    rw [MvPolynomial.algebraMap_eq] at this
    rw [this, hb', h.sca, Pi.smul_apply, Pi.smul_apply, hb']
    funext i
    exact hφ c _
omit hφ in
theorem b_aeval {X V V' T' : Type} [CommRing T'] [Algebra O T'] [AddCommGroup V] [Module T V] [AddCommGroup V'] [Module T' V'] (b : V →+ V')
    (s : X → T) (s' : X → T') (hs : ∀ y x, b (s y • x) = s' y • b x) (hc : ∀ (c : Λ) x, b (algebraMap Λ T c • x) = algebraMap O T' (f c) • b x)
    (Q : MvPolynomial X Λ) (x : V) : b (MvPolynomial.aeval s Q • x) = MvPolynomial.aeval s' (MvPolynomial.map f Q) • b x := by
  induction Q using MvPolynomial.induction_on generalizing x with
  | C a => rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C, hc]
  | add p q hp hq => simp only [map_add, add_smul, hp, hq]
  | mul_X p y hp => simp only [map_mul, mul_smul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X, hs]
omit hφ in
theorem b_pow {V V' T' : Type} [CommRing T'] [AddCommGroup V] [Module T V] [AddCommGroup V'] [Module T' V'] (b : V →+ V')
    {g : T} {g' : T'} (h : ∀ x, b (g • x) = g' • b x) (n : ℕ) (x : V) : b (g ^ n • x) = g' ^ n • b x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, mul_smul, mul_smul, ih, h]
omit hφ in
theorem last (i1 : IntegralDuality.InteriorMapNaturality) {Y' T' : Type} [MulAction Γ Y'] [CommRing T'] (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y') {𝓜 : Rep.{0} T Γ} {𝓜' : Rep.{0} T' Γ}
    (b : 𝓜.V →+ 𝓜'.V) (hb : ∀ γ x, b (𝓜.ρ γ x) = 𝓜'.ρ γ (b x)) (n : ℕ) (t u : T) (t' : T') (ht : ∀ x, b (t • x) = t' • b x)
    (hk : ∀ β, Induces (MonoidHom.id _) 𝓜 𝓜' b n β → ∀ y, β y = 0 → u • y = 0) (h0 : ∀ y ∈ InteriorCohomology 𝒮 𝓜' n, t' • y = 0) :
    ∀ y ∈ InteriorCohomology 𝒮 𝓜 n, (u * t) • y = 0 := by
  obtain ⟨β, h1, h2, -⟩ := ArithmeticGroupCohomology.semiMap T' T Γ Γ (MonoidHom.id Γ) 𝓜 𝓜' b n hb
  intro y hy
  rw [mul_smul]
  refine hk β h1 _ ?_
  rw [h2 t' t ht]
  exact h0 _ (i1 Γ Γ Y' Y' T T' 𝒮 𝒮 𝓜 𝓜' (IntegralDuality.Mor.ofLe (fun _ h => h) fun _ _ h => h) b n β hb h1 y hy)
end InteriorCohomologyAnnihilation
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AnnihilatorFormFinalStep
open VectorRepresentationStatements InteriorCohomologyAnnihilation
variable [Rank]
theorem conjPlace_conjPlace₃ {E : Fld} [NumberField E] [IsCMField E] (w : Pl E) : cP (cP w) = w := UnitaryLift.conjPlace_conjPlace₆ w
section
variable {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {Λ : Type} [CommRing Λ] [Algebra Λ (Ol p)] {v : Pl E} {d : ℕ}
theorem map_map (A : Matrix (Fin d) (Fin d) Λ) :
    (A.map (algebraMap Λ (Ol p))).map (toQ (Λ := Ol p) (p := p)) = A.map (toQ (p := p)) := rfl
theorem isOperatorKernel_mapRange {W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)} {w z} {Z : UUa E →₀ Matrix (Fin d) (Fin d) Λ}
    (h : OpC W w z Z) : OpC W w z (Z.mapRange (fun A => A.map (algebraMap Λ (Ol p))) (by simp)) := by
  obtain ⟨h1, h2, j, hj, h3⟩ := h
  exact ⟨h1, h2, j, hj, fun g => by rw [Finsupp.mapRange_apply, map_map, h3]⟩
theorem hecke_dn (hkDn : HeckeLevelAndRingChange) {S₀ : Finset (Pl E)} {J J' : LocalLevelFamily E} {X : Type} {pl : X → Pl E}
    {z : ∀ x, MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) (pl x))} (hov : (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p) (cj : ∀ w, cP w ∈ S₀ ↔ w ∈ S₀)
    (hJ : ∀ w, w ∉ S₀ ∨ w = v ∨ w = cP v → J' w = J w) (hp : ∀ x, (pl x = v ∨ pl x ∉ UnitaryTraceFormula.ovP E p) ∧ cP (pl x) ≠ pl x)
    (h : HkF (Level.triv (Ql p) (unitaryProductLevel₂ J)) pl z) : HkF (Level.triv (Ql p) (unitaryProductLevel₂ J')) pl z := by
  have := (hkDn E _ _ X (RingHom.id _) J J' ((S₀.erase v).erase (cP v)) (Level.triv (Ql p) (unitaryProductLevel₂ J')) pl z (fun w => ?_)
    (fun w hw => hJ w ?_) rfl (fun _ _ => rfl) (fun x => ⟨fun hx => ?_, (hp x).2⟩) h).1
  · simpa only [MonoidAlgebra.mapRingHom_id, RingHom.id_apply] using this
  · simp only [Finset.mem_erase, cj]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨fun e => b (by rw [e, conjPlace_conjPlace₃]), fun e => a (by rw [e]), c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨fun e => b (by rw [← conjPlace_conjPlace₃ w, e, conjPlace_conjPlace₃]), fun e => a (by rw [← e, conjPlace_conjPlace₃]), c⟩
  · simp only [Finset.mem_erase] at hw
    tauto
  · simp only [Finset.mem_erase] at hx
    rcases (hp x).1 with e | e
    · exact hx.2.1 e
    · exact e (hov ▸ hx.2.2)
end
set_option maxHeartbeats 1600000 in
theorem top : TopAOf := by
  intro ga1 kerL exU fintzenShinLevelImplication_holds hkExt hkDn opZ paV pairT i1 lu dd
  obtain ⟨n1, ga1⟩ := ga1 dd
  obtain ⟨n2, kerL⟩ := kerL dd
  refine ⟨n2 + n1, fun E _ _ p _ S J₀ hd hq hE => ?_⟩
  obtain ⟨b1, ga1⟩ := ga1 E p S J₀ hd hq hE
  obtain ⟨b2, kerL⟩ := kerL E p S J₀ hd hq hE
  obtain ⟨b3, hb3⟩ := (small_holds.1 E S).2
  refine ⟨b1 ∪ b2 ∪ b3, fun ℓ hℓ hb hs S₀ J hS hJ => ?_⟩
  simp only [Finset.mem_union, not_or] at hb
  intro hov ι v w₀ l d k W Λ M' T _ _ _ _ _ _ W₀ κ' κ 𝓜 ev g X s pl z hv hw ne ne' _ inj wt w0 ⟨m, hm⟩ hκ ⟨r, φ, iφ, hφ⟩ ind
    ⟨t, hg, ht⟩ hop hsp hhk
  obtain ⟨J', lam, hS', hle, heq, hkm, fs, cj⟩ := fintzenShinLevelImplication_holds E p S₀ S J v w₀ k m hS hov hw ne ne'
  have nS : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S := fun w h h' => hb3 ℓ hℓ hb.2 w h' h
  have hK : unitaryProductLevel₂ J' ≤ unitaryProductLevel₂ J := fun x hx => (CongruenceLevelGeometry.mem_prod _).2 fun w => hle w ((CongruenceLevelGeometry.mem_prod _).1 hx w)
  let W₁ : unitaryProductLevel₂ J' →* Matrix (Fin d) (Fin d) (Ol p) :=
    ((algebraMap Λ (Ol p)).mapMatrix.toMonoidHom.comp W₀).comp (Subgroup.inclusion hK)
  obtain ⟨oz1, oz2⟩ := opZ E p Λ T M' v d W 𝓜 ev inj
  let sT : X ⊕ IxL E ℓ → T := Sum.elim s fun q => t q.1.1 q.1.2
  have hall : ∀ y, OpV (Λ := Λ) W 𝓜 ev (plS ℓ pl y) (auxiliaryPlacePolynomial ℓ z y) (sT y) := fun y => by
    rcases y with x | q
    · exact hop x
    · exact (ht _ q.2.1).2 _ q.2.2.1 q.2.2.2
  choose Z hZ1 hZ2 using fun y => oz1 _ _ _ (hall y)
  have gen : IsGenericElementAction 𝓜 ev ℓ g := ⟨t, hg, fun w h => ⟨(ht w h).1, fun i a b =>
    oz2 w i _ (Z (.inr ⟨(w, i), h, a, b⟩)) (fun e => nS w h (hS.sub (e ▸ hv))) (fun e => nS w h (hS.sub (e ▸ (hS.cj v).2 hv)))
      (hZ1 (.inr ⟨(w, i), h, a, b⟩)) (hZ2 (.inr ⟨(w, i), h, a, b⟩))⟩⟩
  have set : FintzenShinSetting ι S₀ J' v w₀ l k W W₁ lam ℓ pl z fun y => (Z y).mapRange (fun A => A.map (algebraMap Λ (Ol p))) (by simp) :=
    ⟨hov, hv, hw, ne, ne', wt, fun u => (map_map _).trans (w0 ⟨u.1, hK u.2⟩), fs, cj, fun y => isOperatorKernel_mapRange (hZ1 y),
      hecke_dn hkDn hov hS.cj heq (fun y => ⟨(hZ1 y).1, (hZ1 y).2.1⟩)
        (hkExt E _ X J ℓ pl z hℓ hs (fun w h => hS.off w (nS w h)) (fun x => (hop x).2.1) hsp hhk)⟩
  obtain ⟨𝓜', ev', mod⟩ := exU E p S₀ J' ℓ ι v w₀ l d k W W₁ lam X pl z _ (Fin r → WeightedShifting.Ok p k) 1 hS.cj set fun _ _ => rfl
  have off : ∀ w ∉ S₀, J' w = J w := fun w h => heq w (Or.inl h)
  obtain ⟨mm, Pj, o1, o2⟩ := ga1 ℓ hℓ hb.1.1 hs S₀ J' hS' (fun w h => (off w fun h' => h (hov ▸ h')).trans (hJ w h))
    ι v w₀ l d k W W₁ lam X pl z _ set r 𝓜' ev' J heq mod
  have he := eqv (algebraMap Λ (Ol p)) φ hφ hK W₀ W₁ κ' κ hκ
    (fun u => hm _ fun w a b c => hkm w a b c ((CongruenceLevelGeometry.mem_prod _).1 u.2 w)) fun _ => rfl
  obtain ⟨b, hb1, hb2, hb3', hb4⟩ := exB (algebraMap Λ (Ol p)) φ hφ hK W₁ κ he ind sT Z hZ2 mod
  have tor : ∀ y : Fin r → WeightedShifting.Ok p k, p ^ k • y = 0 := fun y => funext fun i => by
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (y i)
    rw [Pi.smul_apply, ← hc, ← map_nsmul, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul, Nat.cast_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have smo := (paV E p ι S₀ _ v l d W W₁ _ (1 : Representation (Ol p) (unitaryProductLevel₂ J') (Fin r → WeightedShifting.Ok p k)) hov hv wt set.w0).2.2
    ⟨0, fun _ _ => rfl⟩ k tor
  have bg : ∀ x, b (g • x) = polynomialGenericElement E (Ol p) X ℓ • b x := by
    rw [hg]
    refine pairT E _ _ _ _ b _ ℓ t (tU E (Ol p) X ℓ) hℓ fun w h i hi x => ?_
    rcases Nat.eq_zero_or_pos i with rfl | a
    · rw [(ht w h).1, tU, dif_neg (by simp), one_smul, one_smul]
    · rw [tU, dif_pos ⟨h, a, hi⟩]
      exact hb3' (.inr ⟨(w, i), h, a, hi⟩) x
  refine ⟨mm, Pj, o1, fun jx Q hj hQ => ?_⟩
  have h0 := o2 jx (MvPolynomial.map (algebraMap Λ (Ol p)) Q) hj fun j => by rw [MvPolynomial.map_map]; exact hQ j
  rw [pow_add, mul_assoc]
  refine last i1 _ b hb2 _ _ _ _ (fun x => ?_) (fun β hβ => kerL ℓ hℓ hb.1.2 hs S₀ J hS hJ hov J' Λ T _ (Ol p) _ _ κ _ 𝓜 ev 𝓜' ev' g
    (φ.compLeft (Fin d)) b β k (fun h => by cases h) hS'.lev hle off ind mod.ind gen smo (fun y => funext fun i => tor (y i))
    (fun y y' h => funext fun i => iφ (congrFun h i)) (fun u _ y => he u y) hb1 hβ) h0
  rw [mul_smul, mul_smul, b_pow b bg, b_aeval (algebraMap Λ (Ol p)) b s (fun x => MvPolynomial.X (Sum.inl x))
    (fun y => hb3' (.inl y)) hb4, MvPolynomial.rename_eq_aeval]
  rfl
end AnnihilatorFormFinalStep
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace UnitaryModelExistence
open VectorRepresentationStatements
variable [Rank]
theorem exU : UnitaryModelExistenceImplication := by
  intro exA pU lu E _ _ p _ S₀ J ℓ ι v w₀ l d k W W₀ lam X pl z Z N _ _ κ₀ cj set hκ
  obtain ⟨e, he, h1, h2, -⟩ := pU E {w₀, cP w₀} fun w => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inr (by rw [← h, UnitaryLift.conjPlace_conjPlace₆])
      · exact Or.inl (by rw [← UnitaryLift.conjPlace_conjPlace₆ w, h, UnitaryLift.conjPlace_conjPlace₆])
    · rintro (h | h)
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, UnitaryLift.conjPlace_conjPlace₆])
  choose j hj hZ using fun y => (set.op y).2.2
  have hv : v ∉ ({w₀, cP w₀} : Finset (Pl E)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨set.ne.symm, fun h => set.ne' (by rw [h, UnitaryLift.conjPlace_conjPlace₆])⟩
  have a0 : ∀ y, w₀ ≠ plS ℓ pl y ∧ w₀ ≠ cP (plS ℓ pl y) := fun y => by
    rcases (set.op y).1 with h | h
    · rw [h]; exact ⟨set.ne, set.ne'⟩
    · rw [← set.ov] at h
      exact ⟨fun a => h (a ▸ set.hw), fun a => h ((cj _).1 (a ▸ set.hw))⟩
  refine exA (Ol p) (Ql p) (UUq E) (UUa E) N _ d (algebraMap (Ol p) (Ql p)) (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) e (W.comp (unitaryLocalComponent v)) W₀ κ₀
    (fun y => MonoidAlgebra.mapDomain (j y) (auxiliaryPlacePolynomial ℓ z y)) Z Subtype.val_injective h1 h2 (fun k hk => (CongruenceLevelGeometry.mem_prod _).2 fun w => ?_)
    (fun g => ?_) set.w0 (fun k hk => hκ k ?_) (fun y g hg => ?_) (fun y => (set.hk y _ (hj y)).1)
    (fun y y' => (set.hk y _ (hj y)).2 y' _ (hj y')) hZ
  · rw [he]
    split_ifs
    · exact (CongruenceLevelGeometry.mem_prod _).1 hk w
    · exact one_mem _
  · rw [MonoidHom.comp_apply, he, if_neg hv, map_one]
  · have := he k.1 w₀
    rw [hk, map_one, if_pos (by simp)] at this
    exact this.symm
  · obtain ⟨x, rfl⟩ := HeckeSupportLevel.support_mapDomain_subset_range (j y) _ g hg
    refine SplitPairComponents.adelicUnitary_ext₂ fun w => ?_
    rw [he, map_one]
    split_ifs with h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact (hj y).other _ _ (a0 y).1 (a0 y).2
      · exact (hj y).other _ _ (fun a => (a0 y).2 (by rw [← a, UnitaryLift.conjPlace_conjPlace₆])) fun a => (a0 y).1 (by rw [← UnitaryLift.conjPlace_conjPlace₆ w₀, a, UnitaryLift.conjPlace_conjPlace₆])
    · rfl
end UnitaryModelExistence
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientKernel
open VectorRepresentationStatements
section abs
variable {Λ T Γ 𝒢 M : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup M] [Module Λ M]
  {K K' : Subgroup 𝒢} (hle : K' ≤ K) (κ : Representation Λ K' M)
def coM : Submodule Λ (K → M) where
  carrier := {F | ∀ (u : K') (k : K), F (k * ⟨u.1, hle u.2⟩) = κ u⁻¹ (F k)}
  add_mem' ha hb u k := by rw [Pi.add_apply, Pi.add_apply, ha, hb, map_add]
  zero_mem' u k := (map_zero _).symm
  smul_mem' c F h u k := by rw [Pi.smul_apply, Pi.smul_apply, h, map_smul]
def coR : Representation Λ K (coM hle κ) where
  toFun a :=
    { toFun := fun F => ⟨fun k => F.1 (a⁻¹ * k), fun u k => by
        show F.1 _ = _
        rw [← mul_assoc]; exact F.2 u _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun F => Subtype.ext (funext fun k => by show F.1 _ = F.1 k; simp)
  map_mul' a b := LinearMap.ext fun F => Subtype.ext (funext fun k => by show F.1 _ = F.1 _; simp [mul_assoc])
variable {κ} {ι : Γ →* 𝒢} {𝓜 : Rep.{0} T Γ} {ev} (h : IsInducedFunctionModule ι K' κ 𝓜 ev)
def coE : 𝓜.V →+ (𝒢 → coM hle κ) where
  toFun x g := ⟨fun k => ev x (g * k.1), fun u k => by
    show ev x (g * (k.1 * u.1)) = _
    rw [← mul_assoc]; exact (h.rng _).1 ⟨x, rfl⟩ u _⟩
  map_zero' := funext fun g => Subtype.ext (funext fun k => by simp)
  map_add' x y := funext fun g => Subtype.ext (funext fun k => by simp)
theorem coinducedEvaluation_apply (x g k) : (coE hle h x g).1 k = ev x (g * k.1) := rfl
theorem coInd : IsInducedFunctionModule ι K (coR hle κ) 𝓜 (coE hle h) where
  inj x y e := h.inj (funext fun g => by
    have := congrArg (fun F => (F g).1 1) e
    simpa [coinducedEvaluation_apply] using this)
  rng f := ⟨by
    rintro ⟨x, rfl⟩ k g
    exact Subtype.ext (funext fun a => by show ev x _ = ev x _; simp [mul_assoc]), fun hf => by
    have key : ∀ (g : 𝒢) (k : K), (f (g * k.1)).1 1 = (f g).1 k := fun g k => by
      rw [hf]; show (f g).1 _ = _; simp
    obtain ⟨x, hx⟩ := (h.rng fun g => (f g).1 1).2 fun u g => by
      have := (f g).2 u 1
      rw [one_mul] at this
      exact (key g ⟨u.1, hle u.2⟩).trans this
    exact ⟨x, funext fun g => Subtype.ext (funext fun k => by rw [coinducedEvaluation_apply, hx]; exact key g k)⟩⟩
  act γ x g := Subtype.ext (funext fun k => by rw [coinducedEvaluation_apply, coinducedEvaluation_apply, h.act, mul_assoc])
  sca c x := funext fun g => Subtype.ext (funext fun k => by rw [coinducedEvaluation_apply, h.sca]; rfl)
variable {Λ₀ M₀ : Type} [CommRing Λ₀] [AddCommGroup M₀] [Module Λ₀ M₀] (κ₀ : Representation Λ₀ K M₀) (φ : M₀ →+ M)
  (hφ : ∀ (k : K') h y, φ (κ₀ ⟨k.1, h⟩ y) = κ k (φ y))
def coF : M₀ →+ coM hle κ where
  toFun y := ⟨fun k => φ (κ₀ k⁻¹ y), fun u k => by
    show φ (κ₀ _ y) = _
    rw [mul_inv_rev, map_mul, Module.End.mul_apply]
    exact hφ u⁻¹ (hle u⁻¹.2) _⟩
  map_zero' := Subtype.ext (funext fun k => by simp)
  map_add' x y := Subtype.ext (funext fun k => by simp)
theorem coinducedCoefficientMap_apply (y k) : (coF hle κ₀ φ hφ y).1 k = φ (κ₀ k⁻¹ y) := rfl
end abs
theorem torsionKernelLevelChange_holds [Rank] : KerLOf := by
  intro kk dd
  obtain ⟨n, kk⟩ := kk dd
  refine ⟨n, fun E _ _ p _ S J₀ hd hq hE => ?_⟩
  obtain ⟨bad, kk⟩ := kk E p S J₀ hd hq hE
  refine ⟨bad, fun ℓ hℓ hb hs S₀ J hS hJ => ?_⟩
  intro hov J' Λ T M Λ' T' M' _ _ _ _ _ _ _ _ _ _ κ κ' 𝓜 ev 𝓜' ev' g φ b β s _ lev hle off ind ind' gen ⟨m, hm⟩ tor iφ hφ hb' hβ
  have hK : unitaryProductLevel₂ J' ≤ unitaryProductLevel₂ J := fun x hx => (CongruenceLevelGeometry.mem_prod _).2 fun w => hle w ((CongruenceLevelGeometry.mem_prod _).1 hx w)
  have anti : ∀ (w : Pl E) {a b : ℕ}, a ≤ b → UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) b ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) a := fun w a b h =>
    antitone_nat_of_succ_le (f := UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r)) (fun k => ((UnitaryTraceFormula.os0 E w (2 * Rank.r)).2.2.2.2.2.1 k).2.1) h
  choose mw hmw using fun w => PrincipalCongruenceIndex.exists_congruenceSubgroup_le_of_isOpen (J' w) (lev.1 w).1
  refine kk ℓ hℓ hb hs S₀ J hS hJ hov J Λ T M Λ' T' _ κ (coR hK κ') 𝓜 ev 𝓜' (coE hK ind') g (coF hK κ φ hφ) b β s (fun _ => rfl)
    hS.lev (fun _ => le_rfl) (fun _ _ => rfl) ind (coInd hK ind') gen ⟨m + S₀.sup mw, fun k hk => ?_⟩
    (fun y => Subtype.ext (funext fun k => tor (y.1 k))) (fun y y' e => iφ ?_) (fun k _ y => Subtype.ext (funext fun a => ?_))
    (fun x g => Subtype.ext (funext fun a => ?_)) hβ
  · refine LinearMap.ext fun F => Subtype.ext (funext fun a => ?_)
    have c : ∀ w ∈ S₀, unitaryLocalComponent w (a⁻¹ * k⁻¹ * a).1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (m + S₀.sup mw) := fun w hw => by
      have ha := (hS.lev.1 w).2 ((CongruenceLevelGeometry.mem_prod _).1 a⁻¹.2 w)
      have := UnitaryTraceFormula.LocalRepresentationTraces.conj_mem_principalCongruenceSubgroup₂ UnitaryTraceFormula.os0 _ ha (inv_mem (hk w hw))
      simpa using this
    have hu : (a⁻¹ * k⁻¹ * a).1 ∈ unitaryProductLevel₂ J' := (CongruenceLevelGeometry.mem_prod _).2 fun w => by
      by_cases hw : w ∈ S₀
      · exact hmw w (anti w ((Finset.le_sup hw).trans (Nat.le_add_left _ _)) (c w hw))
      · rw [off w hw]; exact (CongruenceLevelGeometry.mem_prod _).1 (a⁻¹ * k⁻¹ * a).2 w
    have h1 : κ' (⟨_, hu⟩ : unitaryProductLevel₂ J')⁻¹ = 1 := hm _ fun w hw => by
      have := inv_mem (anti w (Nat.le_add_right m _) (c w hw))
      rwa [← map_inv] at this
    have := F.2 ⟨_, hu⟩ a
    rw [h1] at this
    show F.1 (k⁻¹ * a) = F.1 a
    refine Eq.trans (congrArg F.1 ?_) this
    show _ = a * (a⁻¹ * k⁻¹ * a)
    group
  · have := congrArg (fun F => F.1 1) e
    simpa [coinducedCoefficientMap_apply] using this
  · show φ (κ a⁻¹ (κ k y)) = φ (κ (k⁻¹ * a)⁻¹ y)
    rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  · rw [coinducedEvaluation_apply, coinducedCoefficientMap_apply, hb', (ind.rng _).1 ⟨x, rfl⟩ a g]
end CoefficientKernel
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientwiseModelMorphism
open AutomorphicCohomology.VectorRepresentationStatements
section
variable {Λ 𝒢 N N' : Type} [CommRing Λ] [Group 𝒢] [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N'] {d : ℕ}
theorem compLeft_matrix_action (φ : N →ₗ[Λ] N') (A : Matrix (Fin d) (Fin d) Λ) (v : Fin d → N) :
    LinearMap.compLeft φ (Fin d) (matrixActionEnd A v) = matrixActionEnd A (LinearMap.compLeft φ (Fin d) v) := by
  funext i
  show φ (∑ j, A i j • v j) = ∑ j, A i j • φ (v j)
  simp [map_sum, map_smul]
theorem compLeft_tensorVectorRep {K : Subgroup 𝒢} (W₀ : K →* Matrix (Fin d) (Fin d) Λ) (κ : Representation Λ K N)
    (κ' : Representation Λ K N') (φ : N →ₗ[Λ] N') (hφ : ∀ k y, φ (κ k y) = κ' k (φ y)) (k : K) (v : Fin d → N) :
    LinearMap.compLeft φ (Fin d) (vectorTensorRep W₀ κ k v) = vectorTensorRep W₀ κ' k (LinearMap.compLeft φ (Fin d) v) := by
  rw [vrep_apply₂, vrep_apply₂, compLeft_matrix_action]
  congr 1
  funext i
  exact hφ k (v i)
end
section
variable {Λ Γ 𝒢 Y N N' : Type} [CommRing Λ] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N] [AddCommGroup N']
  [Module Λ N'] {d : ℕ} {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {W₀ : K →* Matrix (Fin d) (Fin d) Λ}
  {Z : Y → 𝒢 →₀ Matrix (Fin d) (Fin d) Λ} {κ : Representation Λ K N} {κ' : Representation Λ K N'}
  {𝓜 𝓜' : Rep.{0} (MvPolynomial Y Λ) Γ} {ev : 𝓜.V →+ (𝒢 → Fin d → N)} {ev' : 𝓜'.V →+ (𝒢 → Fin d → N')}
  (φ : N →ₗ[Λ] N') (hM : PolynomialRingModel ι K W₀ κ Z 𝓜 ev) (hM' : PolynomialRingModel ι K W₀ κ' Z 𝓜' ev') (hφ : ∀ k y, φ (κ k y) = κ' k (φ y))
include hM hM' hφ in
theorem memRange (x : 𝓜.V) : (fun g => LinearMap.compLeft φ (Fin d) (ev x g)) ∈ Set.range ev' := by
  rw [hM'.ind.rng]
  intro k g
  have h := (hM.ind.rng (ev x)).1 ⟨x, rfl⟩ k g
  show LinearMap.compLeft φ (Fin d) (ev x (g * k)) = vectorTensorRep W₀ κ' k⁻¹ (LinearMap.compLeft φ (Fin d) (ev x g))
  rw [h]
  exact compLeft_tensorVectorRep W₀ κ κ' φ hφ k⁻¹ (ev x g)
def uFun (x : 𝓜.V) : 𝓜'.V := Classical.choose (memRange φ hM hM' hφ x)
theorem uFun_spec (x : 𝓜.V) : ev' (uFun φ hM hM' hφ x) = fun g => LinearMap.compLeft φ (Fin d) (ev x g) :=
  Classical.choose_spec (memRange φ hM hM' hφ x)
theorem uFun_add (x y : 𝓜.V) : uFun φ hM hM' hφ (x + y) = uFun φ hM hM' hφ x + uFun φ hM hM' hφ y := by
  apply hM'.ind.inj
  rw [map_add, uFun_spec, uFun_spec, uFun_spec]
  funext g
  simp [map_add]
theorem modelMap_algebraMap_smul (c : Λ) (x : 𝓜.V) :
    uFun φ hM hM' hφ (algebraMap Λ (MvPolynomial Y Λ) c • x) = algebraMap Λ (MvPolynomial Y Λ) c • uFun φ hM hM' hφ x := by
  apply hM'.ind.inj
  rw [hM'.ind.sca, uFun_spec, uFun_spec, hM.ind.sca]
  funext g
  simp [map_smul]
theorem uFun_X (y : Y) (x : 𝓜.V) :
    uFun φ hM hM' hφ ((MvPolynomial.X y : MvPolynomial Y Λ) • x) = (MvPolynomial.X y : MvPolynomial Y Λ) • uFun φ hM hM' hφ x := by
  apply hM'.ind.inj
  funext g
  rw [hM'.ops y (uFun φ hM hM' hφ x) g]
  simp only [uFun_spec]
  rw [hM.ops y x g]
  simp only [Finsupp.sum, map_sum, compLeft_matrix_action]
theorem uFun_smul (t : MvPolynomial Y Λ) (x : 𝓜.V) : uFun φ hM hM' hφ (t • x) = t • uFun φ hM hM' hφ x := by
  induction t using MvPolynomial.induction_on generalizing x with
  | C a =>
    have h := modelMap_algebraMap_smul φ hM hM' hφ a x
    rwa [MvPolynomial.algebraMap_eq] at h
  | add p q hp hq => rw [add_smul, uFun_add, hp, hq, add_smul]
  | mul_X p n hp => rw [mul_smul, hp, uFun_X, ← mul_smul]
theorem uFun_act (γ : Γ) (x : 𝓜.V) : uFun φ hM hM' hφ (𝓜.ρ γ x) = 𝓜'.ρ γ (uFun φ hM hM' hφ x) := by
  apply hM'.ind.inj
  funext g
  simp only [uFun_spec, hM.ind.act, hM'.ind.act]
def uMor : 𝓜 ⟶ 𝓜' :=
  ConcreteCategory.ofHom (C := Rep.{0} (MvPolynomial Y Λ) Γ)
    ({ toFun := uFun φ hM hM' hφ, map_add' := uFun_add φ hM hM' hφ, map_smul' := uFun_smul φ hM hM' hφ,
       isIntertwining' := fun γ => LinearMap.ext fun v => uFun_act φ hM hM' hφ γ v } : 𝓜.ρ.IntertwiningMap 𝓜'.ρ)
theorem uMor_spec (x : 𝓜.V) (g : 𝒢) (i : Fin d) : ev' ((uMor φ hM hM' hφ).hom x) g i = φ (ev x g i) :=
  congrFun (congrFun (uFun_spec φ hM hM' hφ x) g) i
end
end CoefficientwiseModelMorphism
theorem CoefficientwiseModelMorphism.modelFunctoriality_holds : VectorRepresentationStatements.ModelFunctoriality₂ := by
  intro Λ Γ 𝒢 Y _ _ _ d ι K W₀ Z N N' _ _ _ _ κ κ' 𝓜 ev 𝓜' ev' φ hM hM' hφ
  exact ⟨CoefficientwiseModelMorphism.uMor φ hM hM' hφ, CoefficientwiseModelMorphism.uMor_spec φ hM hM' hφ⟩
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ModelShortExact
open AutomorphicCohomology.VectorRepresentationStatements
end ModelShortExact
theorem ModelShortExact.modelExactness_holds : VectorRepresentationStatements.ModelExactness := by
  intro Λ Γ 𝒢 Y _ _ _ d ι K W₀ Z N N' N'' _ _ _ _ _ _ κ κ' κ'' 𝓜 𝓜' 𝓜'' ev ev' ev'' φ ψ u u' hM hM' hM'' hφ hψ
    hu hu' hi hx hs
  have w : u ≫ u' = 0 := by
    ext x
    show u'.hom (u.hom x) = 0
    apply hM''.ind.inj
    rw [map_zero]
    funext g i
    rw [hu', hu]
    exact hx.apply_apply_eq_zero _
  refine ⟨w, LocallySymmetricDeRham.KernelRepresentationShift.shortExact_of _ ?_ ?_ ?_⟩
  · intro x y h
    have h' : u.hom x = u.hom y := h
    apply hM.ind.inj
    funext g i
    apply hi
    rw [← hu x g i, ← hu y g i, h']
  · intro v
    obtain ⟨F, hF1, hF2⟩ := CosetRepresentativeLift.liftInd K (fun k => VectorRepresentationStatements.vectorTensorRep W₀ κ' k) (fun k => VectorRepresentationStatements.vectorTensorRep W₀ κ'' k)
      (LinearMap.compLeft ψ (Fin d)) (fun a b x => by simp [map_mul]) (fun a b x => by simp [map_mul])
      (fun x => by simp) (CoefficientwiseModelMorphism.compLeft_tensorVectorRep W₀ κ' κ'' ψ hψ)
      (fun v => ⟨fun i => Classical.choose (hs (v i)), funext fun i => Classical.choose_spec (hs (v i))⟩)
      (ev'' v) ((hM''.ind.rng _).1 ⟨v, rfl⟩)
    obtain ⟨x, hx'⟩ := (hM'.ind.rng F).2 hF1
    refine ⟨x, hM''.ind.inj ?_⟩
    funext g i
    show ev'' (u'.hom x) g i = ev'' v g i
    rw [hu', hx']
    exact congrFun (hF2 g) i
  · intro v hv
    have hv' : u'.hom v = 0 := hv
    have hz : ∀ g i, ψ (ev' v g i) = 0 := fun g i => by
      rw [← hu', hv', map_zero]
      rfl
    have hF : ∀ g i, φ (Classical.choose ((hx (ev' v g i)).1 (hz g i))) = ev' v g i :=
      fun g i => Classical.choose_spec ((hx _).1 (hz g i))
    have hFm : (fun g i => Classical.choose ((hx (ev' v g i)).1 (hz g i))) ∈ Set.range ev := by
      rw [hM.ind.rng]
      intro k g
      have e1 := (hM'.ind.rng (ev' v)).1 ⟨v, rfl⟩ k g
      funext i
      apply hi
      have e2 := congrFun (CoefficientwiseModelMorphism.compLeft_tensorVectorRep W₀ κ κ' φ hφ k⁻¹ (fun i => Classical.choose ((hx (ev' v g i)).1 (hz g i)))) i
      refine Eq.trans ?_ e2.symm
      rw [hF]
      have e3 : LinearMap.compLeft φ (Fin d) (fun i => Classical.choose ((hx (ev' v g i)).1 (hz g i))) = ev' v g :=
        funext (hF g)
      rw [e3, ← e1]
    obtain ⟨x, hx'⟩ := hFm
    refine ⟨x, hM'.ind.inj ?_⟩
    funext g i
    show ev' (u.hom x) g i = ev' v g i
    rw [hu, hx', hF]
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
theorem ModelLifting.liftAOf_holds : VectorRepresentationStatements.LiftAOf := by
  intro hLR hLM hML hCmp T Γ Y _ _ _ 𝒮 X n t hY hX ht y hy
  obtain ⟨i, δb, hi⟩ := (hLR Γ Y T 𝒮 𝒮 X.X₃).2 hY
  obtain ⟨i₂, δb₂, hi₂⟩ := (hLR Γ Y T 𝒮 𝒮 X.X₂).2 hY
  obtain ⟨z, hz⟩ := ((hi n).1 y).1 (LinearMap.mem_ker.1 hy)
  obtain ⟨δ, -, hδ⟩ := hLM Γ Y T IntegralDuality.InvariantDownwardFamily.all 𝒮 X hX
  have h1 : δ n (t • z) = 0 := by
    rw [map_smul]
    exact ht _
  obtain ⟨z', hz'⟩ := ((hδ n).2.1 (t • z)).1 h1
  refine ⟨i₂ n z', ?_⟩
  apply (hCmp Γ Y T IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.all X.X₃ hY n).1
  let mIdE : IntegralDuality.Mor (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) IntegralDuality.InvariantDownwardFamily.emp IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp :=
    IntegralDuality.Mor.ofLe (fun _ a => a) (fun _ _ a => a)
  let mIdS : IntegralDuality.Mor (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) 𝒮 IntegralDuality.InvariantDownwardFamily.all 𝒮 := IntegralDuality.Mor.ofLe (fun _ a => a) (fun _ _ a => a)
  let mR : IntegralDuality.Mor (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) IntegralDuality.InvariantDownwardFamily.emp IntegralDuality.InvariantDownwardFamily.all 𝒮 :=
    IntegralDuality.Mor.ofLe (fun _ a => a) (fun _ _ a => False.elim a)
  have eL : IntegralDuality.toBd IntegralDuality.InvariantDownwardFamily.all X.X₃ n ((groupCohomology.map (MonoidHom.id Γ) X.g n).hom (i₂ n z')) =
      mIdE.fr.map X.g n (IntegralDuality.toBd IntegralDuality.InvariantDownwardFamily.all X.X₂ n (i₂ n z')) :=
    (hML.2.2 Γ Γ Y Y T IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.all X.X₂ X.X₃ mIdE X.g n (i₂ n z')).symm
  rw [eL, (hi₂ n).2.2.2 z', ← hz, ← (i n).map_smul, ← hz', (hi n).2.2.2]
  have eA := hML.2.1 Γ Γ (Γ × Y) (Γ × Y) T _ _ _ _ X.X₂ X.X₂ mR.fr (𝟙 X.X₂) Γ (Γ × Y) _ _ X.X₃ mIdE.fr X.g mR.fr X.g
    (fun _ => rfl) (fun _ => rfl) n z'
  have eB := hML.2.1 Γ Γ (Γ × Y) (Γ × Y) T _ _ _ _ X.X₂ X.X₃ mIdS.fr X.g Γ (Γ × Y) _ _ X.X₃ mR.fr (𝟙 X.X₃) mR.fr X.g
    (fun _ => rfl) (fun _ => rfl) n z'
  exact eA.symm.trans eB
end AutomorphicCohomology
end
end
section
noncomputable section
namespace AutomorphicCohomology
namespace ModelFunctoriality
theorem modelFunctoriality₃ : VectorRepresentationStatements.ModelFunctoriality₂ := CoefficientwiseModelMorphism.modelFunctoriality_holds
theorem modelExactness₂ : VectorRepresentationStatements.ModelExactness := ModelShortExact.modelExactness_holds
theorem classZeroOfComponentsZero_holds : VectorRepresentationStatements.ClassZeroOfComponentsZero := by
  intro T Γ J _ _ _ M M' p s hs n y hy
  exact GroupCohomologyMapAdditivity.sumZero M M' p s hs n y hy
theorem indMap_holds : VectorRepresentationStatements.IndMap := by
  intro T Γ _ _ M M' u n
  exact GroupCohomologyMapAdditivity.mapInduces M M' u n
theorem liftAOf_holds : VectorRepresentationStatements.LiftAOf := ModelLifting.liftAOf_holds
end ModelFunctoriality
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeLevelChange
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]
theorem phi_loc {Q Q' : Type} [CommRing Q] [CommRing Q'] (f : Q →+* Q') {e : UUa E →* UUa E} (hI : HeckeProjectionAwayFactor.Idem e)
    {w : Pl E} (j : GLv (Fin (2 * Rank.r)) w →* UUa E) (hj : ∀ g, e (j g) = 1) (y : MonoidAlgebra Q (GLv (Fin (2 * Rank.r)) w)) :
    HeckeProjectionAwayFactor.phi hI f (MonoidAlgebra.mapDomain j y) = MonoidAlgebra.mapDomain j (MonoidAlgebra.mapRingHom _ f y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, map_add, hx, hy, map_add, MonoidAlgebra.mapDomain_add]
  | single g c => rw [MonoidAlgebra.mapDomain_single, HeckeProjectionAwayFactor.phi_single, HeckeProjectionAwayFactor.proj_fix hI (hj g),
      MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomain_single]
theorem hecke_dn (hP : IntegralDuality.UnitarySPartExists) (hL : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) : VectorRepresentationStatements.HeckeLevelAndRingChange := by
  intro E _ _ Q Q' X _ _ f J J' R L pl z hR hJ hK hχ hpl hz
  obtain ⟨e, he1, he2, he3, -⟩ := hP E R hR
  have hI : HeckeProjectionAwayFactor.Idem e := ⟨he2, he3⟩
  have cp : ∀ g w, unitaryLocalComponent w (HeckeProjectionAwayFactor.proj hI g) = if w ∈ R then 1 else unitaryLocalComponent w g := by
    intro g w
    rw [HeckeProjectionAwayFactor.proj_ap, map_mul, map_inv, he1]
    split_ifs <;> simp
  have mem : ∀ (A B : LocalLevelFamily E), (∀ w ∉ R, A w = B w) → ∀ k ∈ unitaryProductLevel₂ A, HeckeProjectionAwayFactor.proj hI k ∈ unitaryProductLevel₂ B := by
    intro A B hAB k hk
    simp only [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap] at hk ⊢
    intro w
    rw [cp]
    split_ifs with h
    · exact one_mem _
    · rw [← hAB w h]; exact hk w
  have hfit : HeckeProjectionAwayFactor.Fit hI (unitaryProductLevel₂ J) L := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => hχ k fun w hw => ?_⟩
    · rw [hK]; exact mem J J' (fun w h => (hJ w h).symm) k hk
    · rw [hK] at hk; exact mem J' J hJ k hk
    · have := he1 k.1 w
      rw [hk, map_one, if_pos hw] at this
      exact this.symm
  have hloc : ∀ x (j : GLv (Fin (2 * Rank.r)) (pl x) →* UUa E), IsLocalUnitaryEmbedding (pl x) j → ∀ g, e (j g) = 1 := by
    intro x j hj g
    refine SplitPairComponents.adelicUnitary_ext₂ fun w => ?_
    rw [he1, map_one]
    split_ifs with h
    · refine hj.other g w (fun e' => (hpl x).1 (e' ▸ h)) (fun e' => (hpl x).1 ?_)
      rw [← hR, ← e']; exact h
    · rfl
  have hF : VectorRepresentationStatements.HkF L pl (fun x => MonoidAlgebra.mapRingHom _ f (z x)) := by
    intro x j hj
    obtain ⟨h1, h2⟩ := hz x j hj
    refine ⟨?_, fun x' j' hj' => ?_⟩
    · rw [← phi_loc f hI j (hloc x j hj)]
      exact HeckeProjectionAwayFactor.phi_hecke (f := f) hfit h1
    · have := HeckeProjectionAwayFactor.phi_ideal (f := f) hfit (h2 x' j' hj')
      rwa [map_sub, map_mul, map_mul, phi_loc f hI j (hloc x j hj), phi_loc f hI j' (hloc x' j' hj')] at this
  choose jx hjx using fun x => (hL E (pl x) (hpl x).2).exists
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk Q' (UUa E) X L).1 (fun x => MonoidAlgebra.mapDomain (jx x) (MonoidAlgebra.mapRingHom _ f (z x)))
    (fun x => (hF x (jx x) (hjx x)).1) (fun x x' => (hF x _ (hjx x)).2 x' _ (hjx x'))
  exact ⟨hF, a, fun x => ⟨(hpl x).2, jx x, hjx x, by rw [ha x, sub_self]; exact zero_mem _⟩⟩
end HeckeLevelChange
end AutomorphicCohomology
end
end
section
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientShortExact
open WeightedShifting.GeometricSumReduction WeightedShifting.ReductionKernelSection
variable {S : Type} [CommRing S] [IsDomain S]

def psiL (p k : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k) →ₗ[S] WeightedShifting.quotientByPow S p k where
  toFun := reductionModPow S p k
  map_add' := map_add _
  map_smul' c x := by
    rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
    congr 1
    rw [show algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) c = AdjoinRoot.of _ c from rfl, red_of]
    rfl

theorem geometricSumRing_short_exact {p k : ℕ} (hp : (p : S) ≠ 0) :
    Function.Injective (LinearMap.mulLeft S (AdjoinRoot.root _ - 1 : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) ∧
    Function.Exact (LinearMap.mulLeft S (AdjoinRoot.root _ - 1 : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (psiL (S := S) p k) ∧
    Function.Surjective (psiL (S := S) p k) ∧
    ∀ y, psiL (S := S) p k (AdjoinRoot.root _ * y) = psiL p k y := by
  have hN : ((p ^ k : ℕ) : S) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a h
    exact inj hN a h
  · intro y
    constructor
    · intro h
      obtain ⟨b, hb⟩ := ker_red hp y h
      exact ⟨b, hb.symm⟩
    · rintro ⟨b, rfl⟩
      show reductionModPow S p k ((rt S (p ^ k) - 1) * b) = 0
      rw [map_mul, red_sub_one, zero_mul]
  · intro u
    exact ⟨liftModPow p k u, reductionModPow_liftModPow p k u⟩
  · intro y
    show reductionModPow S p k (rt S (p ^ k) * y) = reductionModPow S p k y
    rw [map_mul, reductionModPow_root, one_mul]

end CoefficientShortExact
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open AutomorphicComparison (GLv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientDecomposition₂
open RootOfUnityVandermonde WeightZeroAndLevelComponent CyclotomicBaseChangeEquivariance

def us (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ) (i : Fin (p ^ k - 1)) :
    ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k) →ₛₗ[toC ι] ℂ where
  toFun a := ev (toC ι) (zs p k) (eval_gs_zs_eq_zero p ι k) i a
  map_add' a b := by simp
  map_smul' c a := by simp [ev_smul]

theorem us_root_pow_mul (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ) (i : Fin (p ^ k - 1)) (x : Multiplicative (ZMod (p ^ k)))
    (v : ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) :
    us p ι k i (AdjoinRoot.root _ ^ (Multiplicative.toAdd x).val * v) = ((psi p k i x)⁻¹ : ℂˣ) • us p ι k i v :=
  congrFun (uu_root_pow_mul p ι k Unit i x v) ()

theorem free_fin (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Module.Free (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) ∧ Module.Finite (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) := by
  have hm : (∑ i ∈ Finset.range (p ^ k), (Polynomial.X : Polynomial (Ol p)) ^ i).Monic :=
    Polynomial.monic_geom_sum_X (prime_pow_ne_zero₃ p k)
  let pb := AdjoinRoot.powerBasis' hm
  exact ⟨Module.Free.of_basis pb.basis, Module.Finite.of_basis pb.basis⟩

variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

theorem isUnitaryLevel_characterLevel_of_shape {p : ℕ} {S₀ S : Finset (Pl E)} {J : LocalLevelFamily E} (hJ : LevelShape p S₀ S J) {w₀ : Pl E} (hw : w₀ ∈ S) {n : ℕ}
    (lam : J w₀ →* Multiplicative (ZMod n)) (ψ : Multiplicative (ZMod n) →* ℂˣ) (r₁ : ℕ)
    (hdeep : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) r₁, ∃ h : g ∈ J w₀, lam ⟨g, h⟩ = 1) :
    UnitaryProductLevel (lev J w₀ lam ψ) S := by
  refine ⟨⟨J, hJ.lev, rfl, hJ.off⟩, ⟨Function.update J w₀ (J w₀ ⊓ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) r₁), ⟨fun w => ?_, ?_⟩,
    fun w hw' => ?_, fun x hx => ?_⟩, hJ.split⟩
  · by_cases h : w = w₀
    · subst h
      rw [Function.update_self]
      exact ⟨(hJ.lev.1 w).1.inter (UnitaryTraceFormula.LocalRepresentationTraces.isOpen_principalCongruenceSubgroup₃ UnitaryTraceFormula.os0 r₁), inf_le_left.trans (hJ.lev.1 w).2⟩
    · rw [Function.update_of_ne h]; exact hJ.lev.1 w
  · refine (hJ.lev.2.insert w₀).subset fun w hw' => ?_
    by_cases h : w = w₀
    · exact Or.inl h
    · right; simpa [Function.update_of_ne h] using hw'
  · have : w ≠ w₀ := fun h => hw' (h ▸ hw)
    rw [Function.update_of_ne this]; exact hJ.off w hw'
  · have h1 := mem_cmp hx w₀
    rw [Function.update_self] at h1
    obtain ⟨h2, h3⟩ := hdeep _ h1.2
    show ψ (lam (prj J w₀ x)) = 1
    have : prj J w₀ x = ⟨unitaryLocalComponent w₀ x.1, h2⟩ := Subtype.ext rfl
    rw [this, h3, map_one]

theorem decA : VectorRepresentationStatements.DecAOf := by
  intro hloc E _ _ p _ S₀ S J ι k r₀ w₀ lam X lam' κ hJ hw₀ hF hc hlam hκ
  have hw0 : w₀ ∈ S₀ := hJ.ov hw₀
  have hwS : w₀ ∈ S := hJ.sub hw0
  have hcP : cP w₀ ≠ w₀ := (hJ.split w₀ hwS).1
  obtain ⟨r₁, hr₁⟩ := hF.deep
  have hone : ∀ u : unitaryProductLevel₂ J, lam' u = 1 → κ u = 1 := fun u h => LinearMap.ext fun x => by
    rw [hκ u x, h]; simp
  have hl : ∀ u : unitaryProductLevel₂ J, lam' u = lam (prj J w₀ u) := fun u => hlam u (mem_cmp u.2 w₀)
  refine ⟨(free_fin p k).1, (free_fin p k).2, ⟨r₁, fun u hu => hone u ?_⟩, fun u hu => hone u ?_,
    Fin (p ^ k - 1), inferInstance, fun i => lev J w₀ lam (psi p k i), us p ι k,
    ⟨fun i => rfl, fun i u h y => ?_,
      fun m b => van (toC ι) (zs p k) (eval_gs_zs_eq_zero p ι k) (prime_pow_ne_zero₃ p k) (by simp) (zu_injective _ (prime_pow_ne_zero₃ p k)) b⟩,
    fun i => ⟨isUnitaryLevel_characterLevel_of_shape hJ hwS lam _ r₁ hr₁, LocalTypeLevel.typeAt_lev hloc hcP hc lam _ (psi_ne p k i) hF.cusp,
      fun x hx => ?_⟩⟩
  · obtain ⟨h2, h3⟩ := hr₁ _ (hu w₀ hw0)
    rw [hlam u h2, h3]
  · rw [hl u]
    have : prj J w₀ u = 1 := Subtype.ext hu
    rw [this, map_one]
  · rw [hκ u y, hl u]
    exact us_root_pow_mul p ι k i _ y
  · show psi p k i (lam (prj J w₀ x)) = 1
    have : prj J w₀ x = 1 := Subtype.ext hx
    rw [this, map_one, map_one]

end CoefficientDecomposition₂
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (GLv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ComponentContinuity
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

theorem cmp_c_eq {w : Pl E} {j j' : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j) (hj' : IsLocalUnitaryEmbedding w j')
    (g : GLv (Fin (2 * Rank.r)) w) : unitaryLocalComponent (cP w) (j g) = unitaryLocalComponent (cP w) (j' g) :=
  Units.ext (Matrix.ext fun a b => by rw [UnitaryLatticeDatum.ent_c, UnitaryLatticeDatum.ent_c, hj.self, hj'.self])

theorem cmp_c_cont {w : Pl E} {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j) :
    Continuous fun g : GLv (Fin (2 * Rank.r)) w => unitaryLocalComponent (cP w) (j g) := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun a b => ?_, continuous_matrix fun a b => ?_⟩
  · show Continuous fun g => (unitaryLocalComponent (cP w) (j g)).val a b
    simp only [UnitaryLatticeDatum.ent_c, hj.self]
    exact (UnitaryLift.cL_cont rfl).comp (Units.continuous_coe_inv.matrix_elem _ _)
  · show Continuous fun g => (unitaryLocalComponent (cP w) (j g))⁻¹.val a b
    simp only [← map_inv, UnitaryLatticeDatum.ent_c, hj.self, inv_inv]
    exact (UnitaryLift.cL_cont rfl).comp (Units.continuous_val.matrix_elem _ _)

theorem exists_r {w : Pl E} (U : Subgroup (GLv (Fin (2 * Rank.r)) w)) (hU : IsOpen (U : Set (GLv (Fin (2 * Rank.r)) w)))
    (H : Subgroup (GLv (Fin (2 * Rank.r)) (cP w))) (hH : IsOpen (H : Set (GLv (Fin (2 * Rank.r)) (cP w)))) :
    ∃ r, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) r ≤ U ∧
      ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) r, ∀ j, IsLocalUnitaryEmbedding w j → unitaryLocalComponent (cP w) (j g) ∈ H := by
  by_cases h : ∃ j, IsLocalUnitaryEmbedding w j
  · obtain ⟨j₀, hj₀⟩ := h
    let φ : GLv (Fin (2 * Rank.r)) w →* GLv (Fin (2 * Rank.r)) (cP w) := (unitaryLocalComponent (cP w)).comp j₀
    have hφ : Continuous φ := cmp_c_cont hj₀
    have ho : IsOpen ((U ⊓ H.comap φ : Subgroup _) : Set (GLv (Fin (2 * Rank.r)) w)) := by
      rw [Subgroup.coe_inf, Subgroup.coe_comap]
      exact hU.inter (hH.preimage hφ)
    obtain ⟨r, hr⟩ := PrincipalCongruenceIndex.exists_congruenceSubgroup_le_of_isOpen _ ho
    refine ⟨r, fun g hg => (hr hg).1, fun g hg j hj => ?_⟩
    rw [cmp_c_eq hj hj₀]
    exact (hr hg).2
  · obtain ⟨r, hr⟩ := PrincipalCongruenceIndex.exists_congruenceSubgroup_le_of_isOpen U hU
    exact ⟨r, hr, fun g _ j hj => (h ⟨j, hj⟩).elim⟩

end ComponentContinuity
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (GLv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AuxiliaryLevelConstruction
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

def shrunkLevel (J : LocalLevelFamily E) (S₀ : Finset (Pl E)) (v : Pl E) (m : ℕ) : LocalLevelFamily E :=
  fun w => if w ∈ S₀ ∧ w ≠ v ∧ w ≠ cP v then J w ⊓ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m else J w

def shrunkLevelUpdate (J : LocalLevelFamily E) (S₀ : Finset (Pl E)) (v w₀ : Pl E) (m : ℕ) (J₀ : Subgroup (GLv (Fin (2 * Rank.r)) w₀)) : LocalLevelFamily E :=
  Function.update (shrunkLevel J S₀ v m) w₀ J₀

theorem shrunkLevelUpdate_self (J : LocalLevelFamily E) (S₀ : Finset (Pl E)) (v w₀ : Pl E) (m : ℕ) (J₀ : Subgroup (GLv (Fin (2 * Rank.r)) w₀)) :
    shrunkLevelUpdate J S₀ v w₀ m J₀ w₀ = J₀ := by
  simp [shrunkLevelUpdate]

theorem shrunkLevelUpdate_of_ne (J : LocalLevelFamily E) (S₀ : Finset (Pl E)) (v w₀ : Pl E) (m : ℕ) (J₀ : Subgroup (GLv (Fin (2 * Rank.r)) w₀))
    {w : Pl E} (h : w ≠ w₀) : shrunkLevelUpdate J S₀ v w₀ m J₀ w = shrunkLevel J S₀ v m w := by
  simp [shrunkLevelUpdate, h]

theorem fintzenShinLevelImplication_holds : VectorRepresentationStatements.LevFSOf := by
  intro hFS E _ _ p _ S₀ S J v w₀ k m hJ hS₀ hw₀ hv hv'
  have hwS : w₀ ∈ S := hJ.sub hw₀
  have hcw : cP w₀ ≠ w₀ := (hJ.split w₀ hwS).1
  have hc0 : cP w₀ ∈ S₀ := (hJ.cj w₀).2 hw₀
  have hcv : cP w₀ ≠ v := fun h => hv' (by rw [← h, UnitaryLift.conjPlace_conjPlace₆])
  have hcv' : cP w₀ ≠ cP v := fun h => hv (by rw [← UnitaryLift.conjPlace_conjPlace₆ w₀, h, UnitaryLift.conjPlace_conjPlace₆])
  have hU : IsOpen ((J w₀ ⊓ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) m : Subgroup _) : Set (GLv (Fin (2 * Rank.r)) w₀)) := by
    rw [Subgroup.coe_inf]; exact (hJ.lev.1 w₀).1.inter (DeepLevelConstruction.isOpen_principalCongruence w₀ m)
  have hH : IsOpen ((J (cP w₀) ⊓ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (cP w₀) (2 * Rank.r) m : Subgroup _) :
      Set (GLv (Fin (2 * Rank.r)) (cP w₀))) := by
    rw [Subgroup.coe_inf]; exact (hJ.lev.1 (cP w₀)).1.inter (DeepLevelConstruction.isOpen_principalCongruence (cP w₀) m)
  obtain ⟨r₀, hrU, hrH⟩ := ComponentContinuity.exists_r _ hU _ hH
  have hpw : (p : 𝓞 E) ∈ w₀.asIdeal := by
    have : w₀ ∈ (S₀ : Set (Pl E)) := hw₀
    rw [hS₀] at this; exact this
  obtain ⟨J₀, lam, X₀, hfs⟩ := hFS E w₀ Rank.r p k r₀ (Fact.out) hpw Rank.pos
  have hJ0 : J₀ ≤ J w₀ ⊓ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) m := hfs.le.trans hrU
  have hle : ∀ w, shrunkLevelUpdate J S₀ v w₀ m J₀ w ≤ J w := fun w => by
    rcases eq_or_ne w w₀ with rfl | hw
    · rw [shrunkLevelUpdate_self]; exact hJ0.trans inf_le_left
    · rw [shrunkLevelUpdate_of_ne _ _ _ _ _ _ hw, shrunkLevel]; split_ifs
      · exact inf_le_left
      · exact le_rfl
  have hshp : LevelShape p S₀ S (shrunkLevelUpdate J S₀ v w₀ m J₀) := by
    refine ⟨⟨fun w => ?_, ?_⟩, fun w hw => ?_, hJ.split, hJ.sub, hJ.cj, hJ.ov,
      fun g γ h hf => hJ.neat g γ (Subgroup.mem_iInf.2 fun w => hle w (Subgroup.mem_iInf.1 h w)) hf⟩
    · rcases eq_or_ne w w₀ with rfl | hw
      · rw [shrunkLevelUpdate_self]; exact ⟨hfs.opn, hfs.le.trans (DeepLevelConstruction.principalCongruence_le_integralGL w r₀)⟩
      · rw [shrunkLevelUpdate_of_ne _ _ _ _ _ _ hw, shrunkLevel]; split_ifs
        · exact ⟨(hJ.lev.1 w).1.inter (DeepLevelConstruction.isOpen_principalCongruence w m), inf_le_left.trans (hJ.lev.1 w).2⟩
        · exact hJ.lev.1 w
    · refine ((hJ.lev.2.union S₀.finite_toSet).insert w₀).subset fun w hw => ?_
      rcases eq_or_ne w w₀ with h | h
      · exact Or.inl h
      · right
        have hw' : shrunkLevelUpdate J S₀ v w₀ m J₀ w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := hw
        rw [shrunkLevelUpdate_of_ne _ _ _ _ _ _ h, shrunkLevel] at hw'
        split_ifs at hw' with h1
        · exact Or.inr h1.1
        · exact Or.inl hw'
    · have h1 : w ≠ w₀ := fun h => hw (h ▸ hwS)
      rw [shrunkLevelUpdate_of_ne _ _ _ _ _ _ h1, shrunkLevel, if_neg fun h => hw (hJ.sub h.1)]
      exact hJ.off w hw
  refine ⟨shrunkLevelUpdate J S₀ v w₀ m J₀, ?_⟩
  rw [shrunkLevelUpdate_self]
  refine ⟨lam, hshp, hle, fun w hw => ?_, fun w hw h1 h2 => ?_, ⟨r₀, X₀, hfs⟩, fun x hx j hj => ?_⟩
  · have h1 : w ≠ w₀ := by
      rintro rfl
      rcases hw with h | h | h
      · exact h hw₀
      · exact hv h
      · exact hv' h
    rw [shrunkLevelUpdate_of_ne _ _ _ _ _ _ h1, shrunkLevel, if_neg]
    rintro ⟨h2, h3, h4⟩
    rcases hw with h | h | h
    · exact h h2
    · exact h3 h
    · exact h4 h
  · rcases eq_or_ne w w₀ with rfl | hw'
    · rw [shrunkLevelUpdate_self]; exact hJ0.trans inf_le_right
    · rw [shrunkLevelUpdate_of_ne _ _ _ _ _ _ hw', shrunkLevel, if_pos ⟨hw, h1, h2⟩]; exact inf_le_right
  · rw [shrunkLevelUpdate_of_ne _ _ _ _ _ _ hcw, shrunkLevel, if_pos ⟨hc0, hcv, hcv'⟩]
    exact hrH x (hfs.le hx) j hj

end AuxiliaryLevelConstruction
end AutomorphicCohomology
end
end
section
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientLevelAssembly

theorem p_ne (p : ℕ) [Fact p.Prime] : (p : Ol p) ≠ 0 := by
  intro h
  have h2 := congrArg (algebraMap (Ol p) (Ql p)) h
  rw [map_natCast, map_zero] at h2
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h2

end CoefficientLevelAssembly

namespace CoefficientSequenceResults
variable [Rank]

theorem coefficientShortExactSequence_holds : VectorRepresentationStatements.CoefficientShortExactSequence :=
  ⟨WeightedShifting.aRepEx_holds, fun p k _ => ⟨CoefficientShortExact.psiL p k, CoefficientShortExact.geometricSumRing_short_exact (CoefficientLevelAssembly.p_ne p)⟩⟩

theorem decAOf_holds : VectorRepresentationStatements.DecAOf := CoefficientDecomposition₂.decA

theorem levFSOf_holds : VectorRepresentationStatements.LevFSOf := AuxiliaryLevelConstruction.fintzenShinLevelImplication_holds

end CoefficientSequenceResults
end AutomorphicCohomology

end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Induces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TrivialLevelCharacterTwist
section gen
variable {S 𝒢 N : Type} [CommRing S] [Group 𝒢] [AddCommGroup N] [Module S N]
theorem trivialLevel_smul_val (K : Subgroup 𝒢) (c : S) (f : ArithmeticGroupCohomology.Fn (Level.triv S K).scalarHeckeAction N) : (c • f).val = fun g => c • f.val g := by
  funext g
  rw [ArithmeticGroupCohomology.Fn.smul_val]
  show ArithmeticGroupCohomology.transl N (algebraMap S (MonoidAlgebra S 𝒢) c) f.val g = _
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, ArithmeticGroupCohomology.transl_single, mul_one]
  rfl
theorem memTriv (K : Subgroup 𝒢) (f : 𝒢 → N) : f ∈ (Level.triv S K).sub N ↔ ∀ k ∈ K, ∀ g, f (g * k) = f g := by
  constructor
  · intro h k hk g
    have e : f (g * k) = ((1 : Sˣ) : S) • f g := h ⟨k, hk⟩ g
    rwa [Units.val_one, one_smul] at e
  · intro h k g
    show f (g * k.1) = ((1 : Sˣ) : S) • f g
    rw [Units.val_one, one_smul]; exact h k.1 k.2 g
def mkF (K : Subgroup 𝒢) (f : 𝒢 → N) (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) : ArithmeticGroupCohomology.Fn (Level.triv S K).scalarHeckeAction N :=
  ⟨f, (memTriv K f).2 hf⟩
theorem mkInvariantFunction_val (K : Subgroup 𝒢) (f : 𝒢 → N) (hf) : (mkF (S := S) K f hf).val = f := rfl
def valHom {L : Level S 𝒢} {T : Type} [CommRing T] [Algebra S T] (a : L.Act T) : ArithmeticGroupCohomology.Fn a N →+ (𝒢 → N) where
  toFun := ArithmeticGroupCohomology.Fn.val
  map_zero' := rfl
  map_add' _ _ := rfl
def postcompTrivialLevel (K : Subgroup 𝒢) {S' N' : Type} [CommRing S'] [AddCommGroup N'] [Module S' N'] (u : N →+ N') :
    ArithmeticGroupCohomology.Fn (Level.triv S K).scalarHeckeAction N →+ ArithmeticGroupCohomology.Fn (Level.triv S' K).scalarHeckeAction N' where
  toFun f := mkF K (fun g => u (f.val g)) fun k hk g => by rw [(memTriv K f.val).1 f.2 k hk g]
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => map_zero u
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => map_add u (f.val g) (f'.val g)
theorem postcompTrivialLevel_val (K : Subgroup 𝒢) {S' N' : Type} [CommRing S'] [AddCommGroup N'] [Module S' N'] (u : N →+ N') (f : ArithmeticGroupCohomology.Fn (Level.triv S K).scalarHeckeAction N) (g : 𝒢) :
    (postcompTrivialLevel (S' := S') K u f).val g = u (f.val g) := rfl
end gen
section rep
variable {S G I : Type} [CommRing S] [Group G] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module S (V i)]
def piRep (ρs : ∀ i, Representation S G (V i)) : Representation S G (∀ i, V i) where
  toFun γ := LinearMap.pi fun i => (ρs i γ).comp (LinearMap.proj i)
  map_one' := LinearMap.ext fun v => funext fun i => by simp
  map_mul' x y := LinearMap.ext fun v => funext fun i => by simp
theorem piRep_ap (ρs : ∀ i, Representation S G (V i)) (γ : G) (v : ∀ i, V i) (i : I) : piRep ρs γ v i = ρs i γ (v i) := rfl
def tw {H W : Type} [Group H] [AddCommGroup W] [Module S W] (σ : Representation S G W) (j : H →* G) (χ : H →* Sˣ) :
    Representation S H W where
  toFun γ := ((χ γ)⁻¹ : Sˣ).val • σ (j γ)
  map_one' := LinearMap.ext fun v => by simp
  map_mul' x y := LinearMap.ext fun v => by
    simp only [map_mul, mul_inv, Units.val_mul, LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul, mul_comm]
theorem tw_ap {H W : Type} [Group H] [AddCommGroup W] [Module S W] (σ : Representation S G W) (j : H →* G) (χ : H →* Sˣ)
    (γ : H) (v : W) : tw σ j χ γ v = ((χ γ)⁻¹ : Sˣ).val • σ (j γ) v := rfl
end rep
end TrivialLevelCharacterTwist
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Induces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LevelCharacterRestriction
open TrivialLevelCharacterTwist
section spart
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K Kp : Subgroup 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢}
def eK (hS : IntegralDuality.SPartProjection ι K Kp Γ' e) : Γ' →* K := (e.comp (ι.comp Γ'.subtype)).codRestrict K fun γ => (hS.memG γ.1).1 γ.2
theorem levelComponentHom_val (hS : IntegralDuality.SPartProjection ι K Kp Γ' e) (γ : Γ') : (eK hS γ).1 = e (ι γ.1) := rfl
theorem e_w (hS : IntegralDuality.SPartProjection ι K Kp Γ' e) (g : 𝒢) : e ((e g)⁻¹ * g) = 1 := by
  rw [map_mul, map_inv, hS.idem, inv_mul_cancel]
theorem res_inv (hS : IntegralDuality.SPartProjection ι K Kp Γ' e) (g k : 𝒢) : (e (g * k))⁻¹ * (g * k) = ((e g)⁻¹ * g) * ((e k)⁻¹ * k) := by
  have c := hS.comm k⁻¹ ((e g)⁻¹ * g) (e_w hS g)
  rw [map_inv] at c
  rw [map_mul, mul_inv_rev]
  calc (e k)⁻¹ * (e g)⁻¹ * (g * k) = ((e k)⁻¹ * ((e g)⁻¹ * g)) * k := by group
    _ = _ := by rw [c]; group
theorem key (hS : IntegralDuality.SPartProjection ι K Kp Γ' e) (x g : 𝒢) :
    x⁻¹ * ((e g)⁻¹ * g) = (e (x⁻¹ * g))⁻¹ * (x⁻¹ * g) * (e x)⁻¹ := by
  have h1 : e (x⁻¹ * e x) = 1 := by rw [map_mul, map_inv, hS.idem, inv_mul_cancel]
  have A0 := hS.comm x (x⁻¹ * e x) h1
  have A : e x * x⁻¹ = x⁻¹ * e x := mul_right_cancel (b := e x) (by rw [mul_assoc, A0])
  have c3 := hS.comm g⁻¹ (x⁻¹ * e x) h1
  have c2 := hS.comm x⁻¹ ((e g)⁻¹ * g) (e_w hS g)
  rw [map_inv] at c3 c2
  rw [map_mul, map_inv]
  symm
  calc ((e x)⁻¹ * e g)⁻¹ * (x⁻¹ * g) * (e x)⁻¹ = (e g)⁻¹ * (e x * x⁻¹) * g * (e x)⁻¹ := by group
    _ = ((e g)⁻¹ * (x⁻¹ * e x)) * g * (e x)⁻¹ := by rw [A]
    _ = (x⁻¹ * e x) * ((e g)⁻¹ * g * (e x)⁻¹) := by rw [c3]; group
    _ = (x⁻¹ * e x) * ((e x)⁻¹ * ((e g)⁻¹ * g)) := by rw [← c2]
    _ = x⁻¹ * ((e g)⁻¹ * g) := by group
variable {S V : Type} [CommRing S] [AddCommGroup V] [Module S V]
def restrictAwayFromIdempotent (hS : IntegralDuality.SPartProjection ι K Kp Γ' e) (L : Level S 𝒢) {T : Type} [CommRing T] [Algebra S T] (a : L.Act T) (hK : L.K = K)
    (hχ : ∀ x : L.K, e x.1 = 1 → L.χ x = 1) : ArithmeticGroupCohomology.Fn a V →+ ArithmeticGroupCohomology.Fn (Level.triv S Kp).scalarHeckeAction V where
  toFun F := mkF Kp (fun g => F.val ((e g)⁻¹ * g)) fun k hk g => by
    show F.val ((e (g * k))⁻¹ * (g * k)) = F.val ((e g)⁻¹ * g)
    rw [res_inv hS g k]
    have hq : (e k)⁻¹ * k ∈ L.K := by rw [hK]; exact (hS.memP k).1 hk
    have h2 : F.val ((e g)⁻¹ * g * ((e k)⁻¹ * k)) = (L.χ ⟨_, hq⟩).val • F.val ((e g)⁻¹ * g) := F.2 ⟨_, hq⟩ _
    rw [h2, hχ ⟨_, hq⟩ (e_w hS k), Units.val_one, one_smul]
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => rfl
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => rfl
theorem restrictAwayFromIdempotent_val (hS : IntegralDuality.SPartProjection ι K Kp Γ' e) (L : Level S 𝒢) {T : Type} [CommRing T] [Algebra S T] (a : L.Act T) (hK : L.K = K)
    (hχ : ∀ x : L.K, e x.1 = 1 → L.χ x = 1) (F : ArithmeticGroupCohomology.Fn a V) (g : 𝒢) : (restrictAwayFromIdempotent hS L a hK hχ F).val g = F.val ((e g)⁻¹ * g) := rfl
def pulledBackLevelCharacter (hS : IntegralDuality.SPartProjection ι K Kp Γ' e) (L : Level S 𝒢) (hK : L.K = K) : Γ' →* Sˣ :=
  L.χ.comp ((Subgroup.inclusion hK.ge).comp (eK hS))
theorem restrictAwayFromIdempotent_equivariant (hS : IntegralDuality.SPartProjection ι K Kp Γ' e) (L : Level S 𝒢) {T : Type} [CommRing T] [Algebra S T] (a : L.Act T) (hK : L.K = K)
    (hχ : ∀ x : L.K, e x.1 = 1 → L.χ x = 1) (σ : Representation S Γ V) (γ : Γ') (F : ArithmeticGroupCohomology.Fn a V) :
    restrictAwayFromIdempotent hS L a hK hχ (coefficientRepresentation a σ ι γ.1 F) =
      coefficientRepresentation (Level.triv S Kp).scalarHeckeAction (tw σ Γ'.subtype (pulledBackLevelCharacter hS L hK)) (ι.comp Γ'.subtype) γ (restrictAwayFromIdempotent hS L a hK hχ F) := by
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  show σ γ.1 (F.val ((ι γ.1)⁻¹ * ((e g)⁻¹ * g))) =
    ((pulledBackLevelCharacter hS L hK γ)⁻¹ : Sˣ).val • σ γ.1 (F.val ((e ((ι γ.1)⁻¹ * g))⁻¹ * ((ι γ.1)⁻¹ * g)))
  have hm : (e (ι γ.1))⁻¹ ∈ L.K := by rw [hK]; exact inv_mem ((hS.memG γ.1).1 γ.2)
  have h2 : F.val ((e ((ι γ.1)⁻¹ * g))⁻¹ * ((ι γ.1)⁻¹ * g) * (e (ι γ.1))⁻¹) =
      (L.χ ⟨_, hm⟩).val • F.val ((e ((ι γ.1)⁻¹ * g))⁻¹ * ((ι γ.1)⁻¹ * g)) := F.2 ⟨_, hm⟩ _
  have h3 : L.χ ⟨_, hm⟩ = (pulledBackLevelCharacter hS L hK γ)⁻¹ := by
    show L.χ ⟨_, hm⟩ = (L.χ ((Subgroup.inclusion hK.ge) (eK hS γ)))⁻¹
    rw [← map_inv L.χ]; exact congrArg L.χ (Subtype.ext rfl)
  rw [key hS (ι γ.1) g]
  rw [h2, h3, map_smul]
end spart
end LevelCharacterRestriction
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Induces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LinearFunctionInclusionSum
open TrivialLevelCharacterTwist
section proj
variable {S G 𝒢 I : Type} [CommRing S] [Group G] [Group 𝒢] [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module S (V i)] (K : Subgroup 𝒢) (ρs : ∀ i, Representation S G (V i)) (j : G →* 𝒢)
def postcompLinear {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N'] (w : N →ₗ[S] N') :
    ArithmeticGroupCohomology.Fn (Level.triv S K).scalarHeckeAction N →ₗ[S] ArithmeticGroupCohomology.Fn (Level.triv S K).scalarHeckeAction N' where
  toFun := postcompTrivialLevel K w.toAddMonoidHom
  map_add' := map_add _
  map_smul' c f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show w ((c • f).val g) = (c • postcompTrivialLevel K w.toAddMonoidHom f).val g
    rw [trivialLevel_smul_val, trivialLevel_smul_val]
    exact w.map_smul c (f.val g)
theorem postcompLinear_val {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N'] (w : N →ₗ[S] N') (f) (g : 𝒢) :
    (postcompLinear K w f).val g = w (f.val g) := rfl
def piCoefficientProj₂ (i : I) : coefficientModule (Level.triv S K).scalarHeckeAction (piRep ρs) j ⟶ coefficientModule (Level.triv S K).scalarHeckeAction (ρs i) j :=
  Rep.ofHom ⟨postcompLinear K (LinearMap.proj i), fun γ => LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => rfl⟩
def incR (i : I) : coefficientModule (Level.triv S K).scalarHeckeAction (ρs i) j ⟶ coefficientModule (Level.triv S K).scalarHeckeAction (piRep ρs) j :=
  Rep.ofHom ⟨postcompLinear K (LinearMap.single S V i), fun γ => LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => funext fun l => by
    show Pi.single i (ρs i γ (f.val ((j γ)⁻¹ * g))) l = ρs l γ (Pi.single i (f.val ((j γ)⁻¹ * g)) l)
    by_cases h : l = i
    · subst h; simp
    · simp [h]⟩
theorem sum_inc (x : coefficientModule (Level.triv S K).scalarHeckeAction (piRep ρs) j) : ∑ i, (incR K ρs j i).hom ((piCoefficientProj₂ K ρs j i).hom x) = x := by
  refine ArithmeticGroupCohomology.Fn.ext (a := (Level.triv S K).scalarHeckeAction) (N := ∀ i, V i) fun g => ?_
  have h1 := map_sum (valHom (Level.triv S K).scalarHeckeAction (N := ∀ i, V i)) (fun i => (incR K ρs j i).hom ((piCoefficientProj₂ K ρs j i).hom x)) Finset.univ
  show (valHom (Level.triv S K).scalarHeckeAction (N := ∀ i, V i) (∑ i, (incR K ρs j i).hom ((piCoefficientProj₂ K ρs j i).hom x))) g = x.val g
  rw [h1, Finset.sum_apply]
  exact Finset.univ_sum_single (x.val g)
end proj
end LinearFunctionInclusionSum
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Induces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AbstractComparisonProof
open TrivialLevelCharacterTwist LevelCharacterRestriction LinearFunctionInclusionSum VectorRepresentationStatements
theorem brA_of (shK : ShK) (baseCh : IntegralDuality.BaseCh) (pullS : IntegralDuality.GeometricDatumSLevel) (sumH : ClassZeroOfComponentsZero) (indMap : IndMap) : JointKernelTorsion := by
  intro Λ T T' Γ 𝒢 N Y I _ _ _ _ _ _ _ _ _ _ _ V _ _ _ _ ι K Kp Γ' _ e 𝒮 n κ 𝓜 ev L a σ u b k β hS hsurj hG hflat hbc
    hfree hfin hind hκ hLK hχ hcomp hb hβ y hy
  classical
  let ι' : Γ' →* 𝒢 := ι.comp Γ'.subtype
  let ρ0 : Representation Λ Γ' N := κ.comp (eK hS)
  let ρs : ∀ i, Representation ℂ Γ' (V i) := fun i => tw (σ i) Γ'.subtype (pulledBackLevelCharacter hS (L i) (hLK i))
  let ρ' : Representation ℂ Γ' (∀ i, V i) := piRep ρs
  obtain ⟨b₀, hb₀, hcoh⟩ := shK Λ T Λ Γ 𝒢 N Y ι K Kp Γ' e κ 𝓜 ev (Level.triv Λ Kp).scalarHeckeAction ρ0 𝒮 hS hsurj hind hκ
    (fun γ h => rfl)
  obtain ⟨⟨β₀, hβ₀, hβ₀l⟩, -⟩ := hcoh k
  have compat : ∀ γ v, ρ' γ (u v) = u (ρ0 γ v) := fun γ v => funext fun i => by
    have h' : e (ι γ.1) ∈ K := (hS.memG γ.1).1 γ.2
    have h : e (ι γ.1) ∈ (L i).K := by rw [hLK i]; exact h'
    rw [show u (ρ0 γ v) i = _ from hcomp i γ.1 h h' v]
    rfl
  let bcF := postcompTrivialLevel (S := Λ) (S' := ℂ) Kp u.toAddMonoidHom
  obtain ⟨β₁, hβ₁, -, -⟩ := ArithmeticGroupCohomology.semiMap ℂ Λ Γ' Γ' (MonoidHom.id _) (coefficientModule (Level.triv Λ Kp).scalarHeckeAction ρ0 ι')
    (coefficientModule (Level.triv ℂ Kp).scalarHeckeAction ρ' ι') bcF k (fun γ x => ArithmeticGroupCohomology.Fn.ext (a := (Level.triv ℂ Kp).scalarHeckeAction) (N := ∀ i, V i) fun g => (compat γ _).symm)
  let 𝒮' : IntegralDuality.InvariantDownwardFamily Γ' Y := 𝒮.comap Γ'.subtype id fun _ _ => rfl
  have hG' : IntegralDuality.HasGeo ι' Kp 𝒮' n := pullS Γ 𝒢 Y Y ι K Kp Γ' e 𝒮 𝒮' n id hS Function.bijective_id (fun γ y => rfl)
    (fun A => Iff.rfl) hG
  have hfi : (Level.triv Λ Kp).χ = 1 := rfl
  obtain ⟨-, hvan⟩ := baseCh Λ Λ Γ' 𝒢 N Y (Level.triv Λ Kp) (Level.triv Λ Kp).scalarHeckeAction ρ0 ι' 𝒮' n hG' hfi ℂ ℂ (∀ i, V i)
    (Level.triv ℂ Kp) (Level.triv ℂ Kp).scalarHeckeAction ρ' u k β₁ hflat hbc hfree hfin rfl
    (fun _ _ _ => by show ((1 : ℂˣ) : ℂ) = algebraMap Λ ℂ ((1 : Λˣ) : Λ); simp) compat (fun b' hb' => by
      have e1 : b' = bcF := AddMonoidHom.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => hb' f g
      rw [e1]; exact hβ₁)
  have hz : β₁ (β₀ y) = 0 := by
    refine sumH ℂ Γ' I (coefficientModule (Level.triv ℂ Kp).scalarHeckeAction ρ' ι') (fun i => coefficientModule (Level.triv ℂ Kp).scalarHeckeAction (ρs i) ι')
      (piCoefficientProj₂ Kp ρs ι') (incR Kp ρs ι') (sum_inc Kp ρs ι') k _ fun i => ?_
    obtain ⟨r, hr, -, -⟩ := ArithmeticGroupCohomology.semiMap ℂ T' Γ' Γ Γ'.subtype (coefficientModule (a i) (σ i) ι) (coefficientModule (Level.triv ℂ Kp).scalarHeckeAction (ρs i) ι')
      (restrictAwayFromIdempotent hS (L i) (a i) (hLK i) (hχ i)) k (fun γ x => restrictAwayFromIdempotent_equivariant hS (L i) (a i) (hLK i) (hχ i) (σ i) γ x)
    have h1 := InducedMapUniqueness.ind_comp (InducedMapUniqueness.ind_comp hβ₀ hβ₁) (indMap ℂ Γ' _ _ (piCoefficientProj₂ Kp ρs ι' i) k)
    have h2 := InducedMapUniqueness.ind_comp (hβ i) hr
    have e1 := InducedMapUniqueness.ind_uniq h1 h2 (fun γ => rfl) (fun x => ArithmeticGroupCohomology.Fn.ext (a := (Level.triv ℂ Kp).scalarHeckeAction) (N := V i) fun g => by
      show u ((b₀ x).val g) i = (b i x).val ((e g)⁻¹ * g)
      rw [hb₀, hb i x _ (e_w hS g)])
    have e2 := congrArg (fun f => f y) e1
    simp only [AddMonoidHom.comp_apply] at e2
    rw [hy i, map_zero] at e2
    exact e2
  obtain ⟨m', A, d, hc, hA⟩ := hvan 1 (fun _ => 1) (fun _ => β₀ y) (by simp [hz])
  have hc0 := hc 0
  obtain ⟨l, hl⟩ : ∃ l, A 0 l ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    simp [hne] at hc0
  refine ⟨A 0 l, hl, ?_⟩
  have hAl : A 0 l • β₀ y = 0 := by
    have h4 := hA l
    rw [Fin.sum_univ_one, Algebra.algebraMap_self, RingHom.id_apply] at h4
    exact h4
  have hlin : ∀ x, b₀ (algebraMap Λ T (A 0 l) • x) = A 0 l • b₀ x := fun x =>
    ArithmeticGroupCohomology.Fn.ext (a := (Level.triv Λ Kp).scalarHeckeAction) (N := N) fun g => by
      rw [hb₀, trivialLevel_smul_val]
      simp only [hb₀, hind.sca, Pi.smul_apply]
  have h3 := hβ₀l _ _ hlin y
  rw [hAl] at h3
  exact (map_eq_zero_iff β₀ β₀.injective).1 h3
theorem abstractComparisonOfInputs_holds : AbstractComparisonOfInputs := fun shK baseCh pullS sumH indMap => brA_of shK baseCh pullS sumH indMap
end AbstractComparisonProof
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DivisibilityPrimePower
theorem dvd_ppow {p : ℕ} [Fact p.Prime] (c : Ol p) (hc : c ≠ 0) : ∃ k : ℕ, c ∣ (p : Ol p) ^ k := by
  have hx : (c : Ql p) ≠ 0 := fun h => hc (Subtype.ext h)
  have hp : ‖(p : Ql p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hx) hp
  have hq : (p : Ql p) ^ k / c ∈ Ol p := by
    rw [Valuation.mem_valuationSubring_iff]
    show ‖(p : Ql p) ^ k / c‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, norm_pow, NNReal.coe_one, div_le_one (norm_pos_iff.2 hx)]
    exact hk.le
  refine ⟨k, ⟨_, hq⟩, Subtype.ext ?_⟩
  show ((p : Ol p) ^ k : Ql p) = (c : Ql p) * ((p : Ql p) ^ k / c)
  rw [mul_div_cancel₀ _ hx]
  simp
end DivisibilityPrimePower
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LevelComparisonProof
theorem brK_of [Rank] (hA : VectorRepresentationStatements.JointKernelTorsion) (hU : IntegralDuality.UnitarySPartExists) (hG : IntegralDuality.UnitaryGeometricData) : VectorRepresentationStatements.BrK := by
  intro E _ _ p _ ι S₀ S J l T T' N I _ _ _ _ _ _ _ κ L u 𝓜 ev a b k β hE hS hfree hfin hth hind hD hb hβ y hy
  obtain ⟨e, he, hidem, hcomm, hwa⟩ := hU E S₀ fun w => hS.cj w
  letI : Algebra (Ol p) ℂ := (toC ι).toAlgebra
  let V : I → Type := fun _ => (∀ c, Fin (l.d c)) → ℂ
  let u' : N →ₗ[Ol p] ∀ i, V i := LinearMap.pi fun i =>
    { toFun := u i, map_add' := (u i).map_add, map_smul' := fun c v => by rw [(u i).map_smulₛₗ]; rfl }
  have hlev := ProductLevelAdmissible.isLevel_prodUU hS
  have hoff : ∀ i (k : (L i).K), e k.1 = 1 → (L i).χ k = 1 := fun i k hk => hD.off i k fun w hw => by
    have := he k.1 w
    rw [if_pos hw, hk, map_one] at this
    exact this.symm
  have hκ : ∀ k : unitaryProductLevel₂ J, e k.1 = 1 → κ k = 1 := fun k hk => hth k fun w hw => by
    have := he k.1 w
    rw [if_pos hw, hk, map_one] at this
    exact this.symm
  obtain ⟨c, hc, hcy⟩ := hA (Ol p) T T' (UUq E) (UUa E) N _ I V (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) (unitaryLevelAwayFrom (Ol p) S₀ J).K (unitaryCongruenceSubgroup₂ S₀ J) e
    (IntegralDuality.unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) κ 𝓜 ev L a (fun _ => matRep l.ρ) u' b k β
    (ProductLevelAdmissible.spart hS (Ol p) he hidem hcomm) (hwa _ hlev) (hG E (unitaryProductLevel₂ J) hE hlev hS.neat) (ComplexBaseChangeFlat.flat_C ι)
    (ComplexBaseChangeFlat.baseChange_of_basis u' fun m b => hD.bc m b) hfree hfin hind hκ hD.K hoff
    (fun i γ h h' v => hD.eqv i γ ⟨_, h'⟩ h (fun w hw => by rw [he, if_pos hw]) v)
    (fun i x g hg => hb i x g fun w hw => by
      have := he g w
      rw [if_pos hw, hg, map_one] at this
      exact this.symm) hβ y hy
  obtain ⟨m, q, hq⟩ := DivisibilityPrimePower.dvd_ppow c hc
  refine ⟨m, ?_⟩
  rw [← map_pow, hq, map_mul, mul_comm, mul_smul, hcy, smul_zero]
theorem levelComparisonOfInputs_holds [Rank] : VectorRepresentationStatements.LevelComparisonOfInputs := fun hA hU hG => brK_of hA hU hG
end LevelComparisonProof
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace CohomologyComparisonResults
theorem abstractComparisonOfInputs_holds : VectorRepresentationStatements.AbstractComparisonOfInputs := AbstractComparisonProof.abstractComparisonOfInputs_holds
theorem levelComparisonOfInputs_holds [IwahoriModel.Rank] : VectorRepresentationStatements.LevelComparisonOfInputs := LevelComparisonProof.levelComparisonOfInputs_holds
end CohomologyComparisonResults
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace VectorPadicContinuity
open VectorRepresentationStatements
theorem principalCongruence_antitone {E : Type} [Field E] [NumberField E] (w : Pl E) (n : ℕ) : Antitone (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n) := by
  intro a b hab
  apply Subgroup.closure_mono
  rintro g ⟨hg, hn⟩
  refine ⟨hg, fun i j => (hn i j).trans ?_⟩
  exact pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le) hab
theorem mem_padicIntegers_iff_norm_le_one₂ {p : ℕ} [Fact p.Prime] {x : Ql p} : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← PadicAlgCl.valuation_coe]; exact_mod_cast Iff.rfl
theorem toFraction_padicInteger {p : ℕ} [Fact p.Prime] (c : Ol p) : toQ (p := p) c = (c : Ql p) := by
  simp [toQ]
theorem exists_eq_prime_pow_mul_of_norm_le {p : ℕ} [Fact p.Prime] (s : ℕ) (c : Ol p) (h : ‖(c : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ s) :
    ∃ c' : Ol p, c = (p : Ol p) ^ s * c' := by
  have hp : (p : Ql p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hps : ‖(p : Ql p)‖ ^ s ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hp)
  refine ⟨⟨(c : Ql p) / (p : Ql p) ^ s, mem_padicIntegers_iff_norm_le_one₂.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div, norm_pow, div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hps))]; exact h
  · push_cast
    field_simp
theorem vrep_sub_self_eq_pow_smul {K : Type} [Group K] {p : ℕ} [Fact p.Prime] {N : Type} [AddCommGroup N] [Module (Ol p) N] {d : ℕ}
    (W₀ : K →* Matrix (Fin d) (Fin d) (Ol p)) (κ₀ : Representation (Ol p) K N) (k : K) (hk : κ₀ k = 1) (s : ℕ)
    (c' : Matrix (Fin d) (Fin d) (Ol p)) (hc : W₀ k = 1 + ((p : Ol p) ^ s) • c') (y : Fin d → N) :
    vectorTensorRep W₀ κ₀ k y - y = p ^ s • matrixActionEnd (M' := N) c' y := by
  rw [vrep_apply₂, hk, hc]
  funext i
  simp only [matrixActionEnd, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, add_sub_cancel_left, Finset.smul_sum, smul_eq_mul, mul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.cast_smul_eq_nsmul (Ol p), Nat.cast_pow]
theorem paV [Rank] : VectorRepresentationStatements.PaV := by
  intro E _ _ p _ ι S₀ K v l d W W₀ N _ _ κ₀ hS hv hW hW₀
  have hS' : ∀ w, w ∈ S₀ ↔ w ∈ UnitaryTraceFormula.ovP E p := fun w => by rw [← hS, Finset.mem_coe]
  have pak : IsTrivialOnCongruenceLevel S₀ κ₀ → IsPadicallyContinuousRep p (vectorTensorRep W₀ κ₀) := by
    rintro ⟨m₀, hm₀⟩ s
    obtain ⟨m₁, hm₁⟩ := hW.cts s
    refine ⟨max m₀ m₁, fun k hk y => ?_⟩
    have hκ : κ₀ k = 1 := hm₀ k fun w hw => principalCongruence_antitone w _ (le_max_left m₀ m₁) (hk w ((hS' w).1 hw))
    have hv' := hm₁ _ (principalCongruence_antitone v _ (le_max_right m₀ m₁) (hk v ((hS' v).1 hv)))
    have hdiv : ∀ a b, ∃ c : Ol p, (W₀ k - 1) a b = (p : Ol p) ^ s * c := fun a b => exists_eq_prime_pow_mul_of_norm_le s _ (by
      have e := congrArg (fun M => M a b) (hW₀ k)
      simp only [Matrix.map_apply, toFraction_padicInteger] at e
      have : (((W₀ k - 1) a b : Ol p) : Ql p) = (W (unitaryLocalComponent v k.1) - 1) a b := by
        rw [Matrix.sub_apply, Matrix.sub_apply, ← e]
        by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      rw [this]; exact hv' a b)
    choose c' hc' using hdiv
    have hc : W₀ k = 1 + ((p : Ol p) ^ s) • Matrix.of c' := by
      rw [← sub_eq_iff_eq_add']
      exact Matrix.ext fun a b => by simp [hc']
    exact ⟨_, vrep_sub_self_eq_pow_smul W₀ κ₀ k hκ s _ hc y⟩
  refine ⟨fun hT k hk => ?_, pak, fun hSm s hs => ?_⟩
  · have hκ := hT k hk
    have hW1 : W₀ k = 1 := by
      ext a b
      have e := congrArg (fun M => M a b) (hW₀ k)
      simp only [Matrix.map_apply, toFraction_padicInteger, hk v hv, map_one] at e
      rw [e]
      simp [Matrix.one_apply, apply_ite]
    refine LinearMap.ext fun y => funext fun i => ?_
    simp [vrep_apply₂, hκ, hW1, matrixActionEnd, Matrix.one_apply]
  · obtain ⟨m, hm⟩ := pak hSm s
    refine ⟨m, fun k hk => LinearMap.ext fun y => ?_⟩
    obtain ⟨y', hy'⟩ := hm k (fun w hw => hk w ((hS' w).2 hw)) y
    have h0 : p ^ s • y' = 0 := funext fun i => hs (y' i)
    rw [h0, sub_eq_zero] at hy'
    simpa using hy'
end VectorPadicContinuity
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IntegralOperatorResults
theorem dblZ_holds : VectorRepresentationStatements.KernelIsIntegralDoubleCoset := IntegralDoubleCoset.dblZ
theorem matrixKernelOperatorImplication_holds [Rank] : VectorRepresentationStatements.MatrixKernelOperatorImplication := fun _ => IntegralMatrixOperators.opZ
theorem paV_holds [Rank] : VectorRepresentationStatements.PaV := VectorPadicContinuity.paV
end IntegralOperatorResults
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TranslationMapDomain
theorem translate_mapDomain {S H 𝒢 N : Type} [CommRing S] [Group H] [Group 𝒢] [AddCommGroup N] [Module S N] (j : H →* 𝒢)
    (Y : MonoidAlgebra S H) (F : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapDomain j Y) F g = ArithmeticGroupCohomology.transl N Y (fun k => F (g * j k)) 1 := by
  induction Y using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain]
  | add s t hs ht =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply,
      Pi.add_apply, hs, ht]
  | single h c => simp [MonoidAlgebra.mapDomain_single, ArithmeticGroupCohomology.transl_single]
theorem transl_cast {Λ 𝒢 N : Type} [CommRing Λ] [Group 𝒢] [AddCommGroup N] [Module Λ N] (Z : MonoidAlgebra ℤ 𝒢)
    (F : 𝒢 → N) : ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ) Z) F = ArithmeticGroupCohomology.transl N Z F := by
  induction Z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht]
  | single h c =>
    funext g
    simp [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.mapRingHom, Int.cast_smul_eq_zsmul]
end TranslationMapDomain
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open TranslationMapDomain
namespace GenericPairConstruction
variable [Rank]
theorem map_genericElement_apply {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (N ℓ : ℕ) (t : ℕ → T) :
    f (WeightedShifting.heckeResultantGenericElement N ℓ t) = WeightedShifting.heckeResultantGenericElement N ℓ fun i => f (t i) := by
  unfold WeightedShifting.heckeResultantGenericElement
  rw [map_mul, map_prod]
  congr 1
  · simp
  · exact MvPolynomial.comp_aeval_apply (R := ℤ) t f.toIntAlgHom _
theorem finite_setOf_prime_mem_asIdeal (E : Fld) [NumberField E] {ℓ : ℕ} (h : ℓ.Prime) : {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}.Finite := by
  have : (Ideal.span {(ℓ : 𝓞 E)} : Ideal (𝓞 E)) ≠ 0 := by simpa using h.ne_zero
  refine (Ideal.finite_factors this).subset fun w hw => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)
theorem genericElementCompatibility₂ : VectorRepresentationStatements.GenericElementCompatibility := by
  intro E _ T T' V V' _ _ _ _ _ _ b N ℓ t t' hℓ h
  let R : Subring (T × T') :=
    { carrier := {q | ∀ x, b (q.1 • x) = q.2 • b x}
      mul_mem' := fun ha hb x => by simp only [Prod.fst_mul, Prod.snd_mul, mul_smul]; rw [ha, hb]
      one_mem' := fun x => by simp
      add_mem' := fun ha hb x => by simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; rw [ha, hb]
      zero_mem' := fun x => by simp
      neg_mem' := fun ha x => by simp only [Prod.fst_neg, Prod.snd_neg, neg_smul, map_neg]; rw [ha] }
  have hf := finite_setOf_prime_mem_asIdeal E hℓ
  have key : (∏ w ∈ hf.toFinset, WeightedShifting.heckeResultantGenericElement N ℓ fun i => (t w i, t' w i)) ∈ R :=
    prod_mem fun w hw => small_holds.2.1 _ R N ℓ _ fun i hi => h w (hf.mem_toFinset.1 hw) i hi
  intro x
  have := key x
  rw [finprod_mem_eq_finite_toFinset_prod _ hf, finprod_mem_eq_finite_toFinset_prod _ hf]
  rw [Prod.fst_prod, Prod.snd_prod] at this
  have e1 : ∀ w, (WeightedShifting.heckeResultantGenericElement N ℓ fun i => (t w i, t' w i)).1 = WeightedShifting.heckeResultantGenericElement N ℓ (t w) := fun w => map_genericElement_apply (RingHom.fst T T') N ℓ _
  have e2 : ∀ w, (WeightedShifting.heckeResultantGenericElement N ℓ fun i => (t w i, t' w i)).2 = WeightedShifting.heckeResultantGenericElement N ℓ (t' w) := fun w => map_genericElement_apply (RingHom.snd T T') N ℓ _
  simpa only [e1, e2] using this
theorem restrictionRespectsGenericElement_holds (hL : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) : VectorRepresentationStatements.RestrictionRespectsGenericElement := by
  intro E _ _ p _ S₀ J ℓ Λ T T' M _ _ _ _ _ _ 𝓜 ev g a g' e b hℓ hS hc he hg hg' hb x
  obtain ⟨t, rfl, ht⟩ := hg
  obtain ⟨t', rfl, ht'⟩ := hg'
  refine genericElementCompatibility₂ E T T' 𝓜.V (ArithmeticGroupCohomology.Fn a M) b (2 * Rank.r) ℓ t t' hℓ (fun w hw i hi y => ?_) x
  rcases Nat.eq_zero_or_pos i with h0 | h1
  · subst h0; rw [(ht w hw).1, (ht' w hw).1, one_smul, one_smul]
  obtain ⟨j, hj, hev⟩ := (ht w hw).2 i h1 hi
  obtain ⟨hcw, j', hj', hop⟩ := (ht' w hw).2 i h1 hi
  have hjj : j' = j := (hL E w hcw).unique hj' hj
  subst hjj
  have hwS : w ∉ S₀ := fun h => hS w h hw
  have hej : ∀ k, e (j' k) = 1 := fun k => SplitPairComponents.adelicUnitary_ext₂ fun u => by
    rw [he, map_one]
    split_ifs with hu
    · refine hj'.other k u (fun h => hwS (h ▸ hu)) (fun h => hwS ((hc w).1 (h ▸ hu)))
    · rfl
  have hO := UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk w (2 * Rank.r) i)
  have hO' : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
      ((UnitaryTraceFormula.tk w (2 * Rank.r) i : GLv (Fin (2 * Rank.r)) w) : GLv (Fin (2 * Rank.r)) w ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).Finite := by
    rw [DoubleCosetOrbitSum.orbit_eq_doubleCoset]; exact hO
  have hc2 : ArithmeticGroupCohomology.transl M (a.op (t' w i)) (b y).val = _ := ArithmeticGroupCohomology.Level.Act.congr M hop (b y).2
  apply ArithmeticGroupCohomology.Fn.ext
  intro h
  rw [hb, hev, ArithmeticGroupCohomology.Fn.smul_val, hc2, DoubleCosetOrbitSum.dbl_map j' (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) _ hO, translate_mapDomain, translate_mapDomain,
    ← MiddleDegreeVanishing.IdealConjugateAction.dbl_coef (Int.castRingHom Λ) (MonoidHom.id (GLv (Fin (2 * Rank.r)) w))
      (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i) hO', transl_cast]
  have hfun : (fun k => (b y).val (h * j' k)) = fun k => ev y ((e h)⁻¹ * h * j' k) :=
    funext fun k => by rw [hb, map_mul, hej, mul_one, mul_assoc]
  rw [hfun]
  try rfl
end GenericPairConstruction
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CongruenceSPartProjection
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]
theorem mem_prod {J : LocalLevelFamily E} {x : UUa E} : x ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w x ∈ J w := by
  simp [unitaryProductLevel₂, Subgroup.mem_iInf]
theorem mem_cong {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} {γ : UUq E} : γ ∈ unitaryCongruenceSubgroup₂ S₀ J ↔ ∀ w ∈ S₀, unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ) ∈ J w := by
  simp [unitaryCongruenceSubgroup₂, Subgroup.mem_iInf]
variable {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} {e : UUa E →* UUa E}
theorem e_mem (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1) {γ : UUq E} (h : γ ∈ unitaryCongruenceSubgroup₂ S₀ J) :
    e (rationalToAdelicUnitary₂ E γ) ∈ unitaryProductLevel₂ J :=
  mem_prod.2 fun w => by
    rw [he]; split_ifs with hw
    · exact mem_cong.1 h w hw
    · exact one_mem _
theorem spart (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1) (hi : ∀ g, e (e g) = e g)
    (hc : ∀ g h, e h = 1 → e g * h = h * e g) :
    IntegralDuality.SPartProjection (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w) (unitaryCongruenceSubgroup₂ S₀ J) e where
  idem := hi
  comm := hc
  eK k hk := mem_prod.2 fun w => by
    rw [he]; split_ifs with hw
    · exact mem_prod.1 hk w
    · exact one_mem _
  memP g := by
    rw [mem_prod, mem_prod]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, he]
    split_ifs with hw
    · simp
    · simp
  memG γ := ⟨e_mem he, fun h => mem_cong.2 fun w hw => by
    have := mem_prod.1 h w
    rwa [he, if_pos hw] at this⟩
def eMap (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1) : unitaryCongruenceSubgroup₂ S₀ J →* unitaryProductLevel₂ J where
  toFun γ := ⟨e (rationalToAdelicUnitary₂ E γ.1), e_mem he γ.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
end CongruenceSPartProjection
end AutomorphicCohomology
end
end
section
open scoped NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open IntegralDuality (Hcs unitaryIsotropicSubspaces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AbstractAnnihilation
theorem kill_abs (hSe : IntegralDuality.Semi) {Γ Y₀ Y₁ T : Type} [Group Γ] [MulAction Γ Y₀] (Γ' : Subgroup Γ) [MulAction Γ' Y₁]
    (ψ : Y₁ → Y₀) (hψ : Function.Bijective ψ) (heq : ∀ (γ : Γ') y, ψ (γ • y) = (γ : Γ) • ψ y) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀)
    (𝒮₁ : IntegralDuality.InvariantDownwardFamily Γ' Y₁) (h1 : ∀ A, 𝒮₁.mem A → 𝒮.mem (ψ '' A)) (h2 : ∀ A, 𝒮.mem (ψ '' A) → 𝒮₁.mem A) [CommRing T]
    (M : Rep.{0} T Γ') (n : ℕ) (t : T) (hk : ∀ x : Hcs 𝒮₁ M n, t • x = 0) :
    ∀ x : Hcs (𝒮.comap Γ'.subtype id fun _ _ => rfl) M n, t • x = 0 := by
  let m : IntegralDuality.Mor IntegralDuality.InvariantDownwardFamily.all 𝒮₁ IntegralDuality.InvariantDownwardFamily.all (𝒮.comap Γ'.subtype id fun _ _ => rfl) :=
    { φ := MonoidHom.id _
      ψ := ψ
      eqv := heq
      hA := fun _ _ => trivial
      hB := fun A _ h => by
        show 𝒮.mem (id '' (ψ '' A))
        rw [Set.image_id]
        exact h1 A h }
  obtain ⟨β, -, hβt, hβb⟩ := hSe _ _ _ _ T T _ _ _ _ M M m.fr (AddMonoidHom.id _) n (fun _ _ => rfl)
  have hb : Function.Bijective β := hβb Function.bijective_id Function.bijective_id
    (Function.Bijective.prodMap Function.bijective_id hψ) (fun _ _ => trivial) (fun A h => by
      have e : Prod.snd '' (m.fr.ψ '' A) = ψ '' (Prod.snd '' A) := by
        show Prod.snd '' (Prod.map (MonoidHom.id Γ') ψ '' A) = _
        rw [Set.image_image, Set.image_image]
        rfl
      have h' : 𝒮.mem (id '' (Prod.snd '' (m.fr.ψ '' A))) := h
      rw [Set.image_id, e] at h'
      exact h2 _ h')
  intro x
  apply hb.1
  rw [hβt t t (fun _ => rfl), map_zero]
  exact hk _
end AbstractAnnihilation
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
open AutomorphicCohomology.VectorRepresentationStatements (RestrictionRespectsGenericElement IndMap TorsionCoefficientKernel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace KernelSubstatements
def KerAb : Prop := ∀ (T T' T'' Γ : Type) [CommRing T] [CommRing T'] [CommRing T''] [Group Γ] (A : Rep.{0} T Γ) (B : Rep.{0} T' Γ)
  (C : Rep.{0} T'' Γ) (i : A.V →+ B.V) (q : B.V →+ C.V) (t : T) (G : B.V →+ B.V) (t'' : T'') (n : ℕ)
  (β : groupCohomology A n →+ groupCohomology B n), (∀ γ x, i (A.ρ γ x) = B.ρ γ (i x)) → (∀ γ x, q (B.ρ γ x) = C.ρ γ (q x)) →
  (∀ γ x, G (B.ρ γ x) = B.ρ γ (G x)) → Function.Injective i → (∀ x, q x = 0 ↔ x ∈ Set.range i) → Function.Surjective q →
  (∀ x, i (t • x) = G (i x)) → (∀ x, q (G x) = t'' • q x) → Induces (MonoidHom.id Γ) A B i n β →
  (∀ m, n = m + 1 → ∀ y : groupCohomology C m, t'' • y = 0) → ∀ y, β y = 0 → t • y = 0
variable [Rank]
def KerCo : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (T' M M' : Type) [CommRing T'] [AddCommGroup M]
  [AddCommGroup M'] (a : (unitaryLevelAwayFrom ℤ S₀ J).Act T') (ρ : Representation ℤ (unitaryCongruenceSubgroup₂ S₀ J) M) (ρ' : Representation ℤ (unitaryCongruenceSubgroup₂ S₀ J) M')
  (φ : M →+ M') (g' : T') (s : ℕ) (u : coefficientModule a ρ (ιU S₀ J) ⟶ coefficientModule a ρ' (ιU S₀ J)), IsGen a ℓ g' → IsPadicallyContinuous p ρ' →
  (∀ y : M', p ^ s • y = 0) → Function.Injective φ → (∀ γ y, φ (ρ γ y) = ρ' γ (φ y)) → (∀ (x : (coefficientModule a ρ (ιU S₀ J)).V) g,
  ArithmeticGroupCohomology.Fn.val (a := a) (N := M') (u.hom x) g = φ (ArithmeticGroupCohomology.Fn.val (a := a) (N := M) x g)) →
  ∀ y : groupCohomology (coefficientModule a ρ (ιU S₀ J)) (middleDegree E),
  (groupCohomology.map (MonoidHom.id (unitaryCongruenceSubgroup₂ S₀ J)) u (middleDegree E)).hom y = 0 → g' ^ N₁ • y = 0
def KerCoOf : Prop := KerAb → TorsionCoefficientVanishingStatement → IndMap → KerCo
def KerTr : Prop := KerCo → ShK → RestrictionRespectsGenericElement → IntegralDuality.UnitarySPartExists → IndMap → SphAct → TorsionCoefficientKernel true
end KernelSubstatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientModelKernel
variable [Rank]
theorem kerCoOf : KernelSubstatements.KerCoOf := by
  intro hA hV hI d
  obtain ⟨N₁, hN⟩ := hV d
  refine ⟨N₁, ?_⟩
  intro E _ _ p _ S J₀ hc hiq hbs
  obtain ⟨bad, hb⟩ := hN E p S J₀ hc hiq hbs
  refine ⟨bad, ?_⟩
  intro ℓ hℓ hbad hsp S₀ J hsh hJ hS₀ T' M M' _ _ _ a ρ ρ' φ g' s u hgen hpad htor hφ heq hu y hy
  let R : AddSubgroup M' := φ.range
  have hR : ∀ γ, ∀ x ∈ R, ρ' γ x ∈ R := by
    rintro γ _ ⟨x, rfl⟩
    exact ⟨ρ γ x, heq γ x⟩
  let ρ'' := QuotientRepresentationTranslation.quotientByAddSubgroupRep ρ' R hR
  have hpad'' : IsPadicallyContinuous p ρ'' := by
    intro s'
    obtain ⟨m, hm⟩ := hpad s'
    refine ⟨m, fun γ hγ v => ?_⟩
    induction v using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨v', hv'⟩ := hm γ hγ y
      refine ⟨(v' : M' ⧸ R), ?_⟩
      rw [QuotientRepresentationTranslation.quotientByAddSubgroupRep_mk, ← QuotientAddGroup.mk_sub, hv', QuotientAddGroup.mk_nsmul]
  have htor'' : ∀ v : M' ⧸ R, p ^ s • v = 0 := by
    intro v
    induction v using QuotientAddGroup.induction_on with
    | H y => rw [← QuotientAddGroup.mk_nsmul, htor, QuotientAddGroup.mk_zero]
  have hvan := (hb ℓ hℓ hbad hsp S₀ J hsh hJ ℤ T' (M' ⧸ R) a ρ'' g' s hgen hpad'' htor'').1
  have hind : ArithmeticGroupCohomology.Induces (MonoidHom.id (unitaryCongruenceSubgroup₂ S₀ J)) (coefficientModule a ρ (ιU S₀ J)) (coefficientModule a ρ' (ιU S₀ J)) (QuotientRepresentationTranslation.postcompFunction a φ)
      (middleDegree E) (groupCohomology.map (MonoidHom.id (unitaryCongruenceSubgroup₂ S₀ J)) u (middleDegree E)).hom.toAddMonoidHom := by
    have h := hI T' (unitaryCongruenceSubgroup₂ S₀ J) (coefficientModule a ρ (ιU S₀ J)) (coefficientModule a ρ' (ιU S₀ J)) u (middleDegree E)
    have he : u.hom.toLinearMap.toAddMonoidHom = QuotientRepresentationTranslation.postcompFunction a φ := AddMonoidHom.ext fun x => ArithmeticGroupCohomology.Fn.ext fun g => hu x g
    rwa [he] at h
  exact AbstractCochainKernel.ker_ab (coefficientModule a ρ (ιU S₀ J)) (coefficientModule a ρ' (ιU S₀ J)) (coefficientModule a ρ'' (ιU S₀ J)) (QuotientRepresentationTranslation.postcompFunction a φ)
    (QuotientRepresentationTranslation.postcompFunction a (QuotientAddGroup.mk' R)) (g' ^ N₁) (DistribSMul.toAddMonoidHom _ (g' ^ N₁)) (g' ^ N₁) (middleDegree E) _
    (fun γ x => QuotientRepresentationTranslation.postcompFunction_equivariant a ρ ρ' _ φ heq γ x)
    (fun γ x => QuotientRepresentationTranslation.postcompFunction_equivariant a ρ' ρ'' _ (QuotientAddGroup.mk' R) (fun γ x => rfl) γ x)
    (fun γ x => ((coefficientModule a ρ' (ιU S₀ J)).ρ γ |>.map_smul _ _).symm)
    (QuotientRepresentationTranslation.postcompFunction_injective a φ hφ)
    (QuotientRepresentationTranslation.postcompFunction_exact a φ (QuotientAddGroup.mk' R) hφ fun y => (QuotientAddGroup.eq_zero_iff y).trans AddMonoidHom.mem_range)
    (QuotientRepresentationTranslation.postcompFunction_surjective a _ (QuotientAddGroup.mk'_surjective R))
    (fun x => QuotientRepresentationTranslation.postcompFunction_smul a φ _ x) (fun x => QuotientRepresentationTranslation.postcompFunction_smul a _ _ x) hind
    (fun m hm y => hvan m (by omega) y) y hy
end CoefficientModelKernel
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
namespace KernelResults
theorem kerAb_holds : KernelSubstatements.KerAb := fun _ _ _ _ _ _ _ _ A B C i q t G t'' n β hi hq hG hinj hex hs hit hqt hind hvan =>
  AbstractCochainKernel.ker_ab A B C i q t G t'' n β hi hq hG hinj hex hs hit hqt hind hvan
theorem kerCoOf_holds [IwahoriModel.Rank] : KernelSubstatements.KerCoOf := CoefficientModelKernel.kerCoOf
end KernelResults
end AutomorphicCohomology
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedBasisCondition
namespace TwistedBasisFunction
variable [Rank] {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {v : Pl E} {d : ℕ}
  {D : Type} [Fintype D] [DecidableEq D] {N : Type} [AddCommGroup N] [Module (Ol p) N]
theorem toComplex_eq (c : Ol p) : toC ι c = ι (toQ (p := p) c) := rfl
def uU (u₀ : N →ₛₗ[toC ι] ℂ) : (Fin d → N) →ₛₗ[toC ι] (Fin d → ℂ) where
  toFun y c := u₀ (y c)
  map_add' y y' := by funext c; simp
  map_smul' r y := by funext c; simp
theorem uU_apply₂ (u₀ : N →ₛₗ[toC ι] ℂ) (y : Fin d → N) (c : Fin d) : uU ι u₀ y c = u₀ (y c) := rfl
theorem uU_matE_eq_mulVec (u₀ : N →ₛₗ[toC ι] ℂ) (A : Matrix (Fin d) (Fin d) (Ol p)) (y : Fin d → N) :
    uU ι u₀ (matrixActionEnd A y) = A.map (toC ι) *ᵥ uU ι u₀ y := by
  funext c; simp [uU_apply₂, matrixActionEnd, Matrix.mulVec, dotProduct, map_sum]
def uV (P' : Matrix D (Fin d) ℂ) (u₀ : N →ₛₗ[toC ι] ℂ) : (Fin d → N) →ₛₗ[toC ι] (D → ℂ) where
  toFun y := P' *ᵥ uU ι u₀ y
  map_add' y y' := by simp [Matrix.mulVec_add]
  map_smul' r y := by simp [Matrix.mulVec_smul]
theorem uV_apply (P' : Matrix D (Fin d) ℂ) (u₀ : N →ₛₗ[toC ι] ℂ) (y : Fin d → N) : uV ι P' u₀ y = P' *ᵥ fun c => u₀ (y c) := rfl
theorem map_weightMatrix_mul (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (g h : GLv (Fin (2 * Rank.r)) v) :
    (W g).map ι * (W h).map ι = (W (g * h)).map ι := by
  rw [map_mul]; exact (Matrix.map_mul (f := (ι : Ql p →+* ℂ))).symm
theorem map_toComplex_eq_weightMatrix (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (A : Matrix (Fin d) (Fin d) (Ol p)) g
    (h : A.map (toQ (p := p)) = W g) : A.map (toC ι) = (W g).map ι := by
  rw [← h]; ext a b; rfl
def twistedVectorFunction (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (P' : Matrix D (Fin d) ℂ) (u₀ : N →ₛₗ[toC ι] ℂ)
    (f : UUa E → Fin d → N) (g : UUa E) : D → ℂ :=
  P' *ᵥ ((W (unitaryLocalComponent v g)).map ι *ᵥ uU ι u₀ (f g))
theorem twistedFunction_of_component_eq_one (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (P' : Matrix D (Fin d) ℂ) (u₀ : N →ₛₗ[toC ι] ℂ)
    (f : UUa E → Fin d → N) (g : UUa E) (h : unitaryLocalComponent v g = 1) : twistedVectorFunction ι W P' u₀ f g = uV ι P' u₀ (f g) := by
  simp only [twistedVectorFunction, h, map_one, Matrix.map_one, map_zero, Matrix.one_mulVec, uV_apply]; rfl
end TwistedBasisFunction
end TwistedBasisCondition
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedBasisCondition
namespace TwistedBasisHom
open TwistedBasisFunction
variable [Rank] {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {v : Pl E} {d : ℕ}
  {D : Type} [Fintype D] [DecidableEq D] {N : Type} [AddCommGroup N] [Module (Ol p) N] {T : Type} [CommRing T] [Algebra (Ol p) T]
  {J : LocalLevelFamily E} {W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)} {W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (Ol p)}
  {κ₀ : Representation (Ol p) (unitaryProductLevel₂ J) N} {𝓜 : Rep.{0} T (UUq E)} {ev : 𝓜.V →+ (UUa E → Fin d → N)}
theorem twistedFunction_mem (P' : Matrix D (Fin d) ℂ) (u₀ : N →ₛₗ[toC ι] ℂ) (hI : IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) (VectorRepresentationStatements.vectorTensorRep W₀ κ₀) 𝓜 ev)
    (hw0 : ∀ u : unitaryProductLevel₂ J, (W₀ u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) (L : Level ℂ (UUa E)) (hK : L.K = unitaryProductLevel₂ J)
    (heqv : ∀ (k : unitaryProductLevel₂ J) (h : k.1 ∈ L.K) y, u₀ (κ₀ k y) = ((L.χ ⟨k.1, h⟩)⁻¹ : ℂˣ) • u₀ y) (x : 𝓜.V) :
    twistedVectorFunction ι W P' u₀ (ev x) ∈ L.sub (D → ℂ) := by
  intro k g
  have hk : k.1 ∈ unitaryProductLevel₂ J := hK ▸ k.2
  have e1 := (hI.rng (ev x)).1 ⟨x, rfl⟩ ⟨k.1, hk⟩ g
  have hki : (⟨k.1, hk⟩⁻¹ : unitaryProductLevel₂ J).1 ∈ L.K := L.K.inv_mem k.2
  have e2 : uU ι u₀ (fun i => κ₀ (⟨k.1, hk⟩⁻¹ : unitaryProductLevel₂ J) (ev x g i)) = ((L.χ k : ℂˣ) : ℂ) • uU ι u₀ (ev x g) := by
    funext c
    simp only [uU_apply₂, Pi.smul_apply]
    rw [heqv _ hki]
    have : (⟨(⟨k.1, hk⟩⁻¹ : unitaryProductLevel₂ J).1, hki⟩ : L.K) = k⁻¹ := rfl
    rw [this, map_inv, inv_inv, Units.smul_def, smul_eq_mul]
  have e3 : unitaryLocalComponent v (g * k.1) * unitaryLocalComponent v (⟨k.1, hk⟩⁻¹ : unitaryProductLevel₂ J).1 = unitaryLocalComponent v g := by
    rw [← map_mul]; simp
  show P' *ᵥ ((W (unitaryLocalComponent v (g * k.1))).map ι *ᵥ uU ι u₀ (ev x (g * k.1))) =
    ((L.χ k : ℂˣ) : ℂ) • (P' *ᵥ ((W (unitaryLocalComponent v g)).map ι *ᵥ uU ι u₀ (ev x g)))
  have e4 : ev x (g * k.1) = VectorRepresentationStatements.vectorTensorRep W₀ κ₀ (⟨k.1, hk⟩⁻¹ : unitaryProductLevel₂ J) (ev x g) := e1
  rw [e4, VectorRepresentationStatements.vrep_apply₂, uU_matE_eq_mulVec, map_toComplex_eq_weightMatrix ι W _ _ (hw0 _), e2]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [map_weightMatrix_mul, e3]
theorem bF_ev_rho (P' : Matrix D (Fin d) ℂ) (u₀ : N →ₛₗ[toC ι] ℂ) (hI : IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) (VectorRepresentationStatements.vectorTensorRep W₀ κ₀) 𝓜 ev)
    (γ : UUq E) (R : Matrix D D ℂ) (hR : R * P' = P' * (W (unitaryLocalComponent v (rationalToAdelicUnitary₂ E γ))).map ι) (x : 𝓜.V) (g : UUa E) :
    twistedVectorFunction ι W P' u₀ (ev (𝓜.ρ γ x)) g = R *ᵥ twistedVectorFunction ι W P' u₀ (ev x) ((rationalToAdelicUnitary₂ E γ)⁻¹ * g) := by
  simp only [twistedVectorFunction, hI.act, Matrix.mulVec_mulVec]
  congr 1
  rw [← Matrix.mul_assoc, hR, Matrix.mul_assoc, map_weightMatrix_mul, ← map_mul, mul_inv_cancel_left]
def bH {T' : Type} [CommRing T'] [Algebra ℂ T'] (P' : Matrix D (Fin d) ℂ) (u₀ : N →ₛₗ[toC ι] ℂ) (L : Level ℂ (UUa E))
    (a : L.Act T') (hmem : ∀ x, twistedVectorFunction ι W P' u₀ (ev x) ∈ L.sub (D → ℂ)) : 𝓜.V →+ ArithmeticGroupCohomology.Fn a (D → ℂ) where
  toFun x := (⟨twistedVectorFunction ι W P' u₀ (ev x), hmem x⟩ : L.sub (D → ℂ))
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => by
    show twistedVectorFunction ι W P' u₀ (ev 0) g = 0
    simp [twistedVectorFunction]
  map_add' x y := ArithmeticGroupCohomology.Fn.ext fun g => by
    show twistedVectorFunction ι W P' u₀ (ev (x + y)) g = twistedVectorFunction ι W P' u₀ (ev x) g + twistedVectorFunction ι W P' u₀ (ev y) g
    simp [twistedVectorFunction, Matrix.mulVec_add]
theorem twistedFunctionHom_val {T' : Type} [CommRing T'] [Algebra ℂ T'] (P' : Matrix D (Fin d) ℂ) (u₀ : N →ₛₗ[toC ι] ℂ) (L : Level ℂ (UUa E))
    (a : L.Act T') (hmem : ∀ x, twistedVectorFunction ι W P' u₀ (ev x) ∈ L.sub (D → ℂ)) (x : 𝓜.V) :
    (bH ι P' u₀ L a hmem x).val = twistedVectorFunction ι W P' u₀ (ev x) := rfl
end TwistedBasisHom
end TwistedBasisCondition
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedBasisCondition
namespace TwistedBasisOperator
open TwistedBasisFunction
variable [Rank] {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {v : Pl E} {d : ℕ}
  {D : Type} [Fintype D] [DecidableEq D] {N : Type} [AddCommGroup N] [Module (Ol p) N] {T : Type} [CommRing T]
  {W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)} {𝓜 : Rep.{0} T (UUq E)} {ev : 𝓜.V →+ (UUa E → Fin d → N)}
theorem transl_eq {S 𝒢 M : Type} [CommRing S] [Group 𝒢] [AddCommGroup M] [Module S M] (t : MonoidAlgebra S 𝒢) (f : 𝒢 → M)
    (g : 𝒢) : ArithmeticGroupCohomology.transl M t f g = t.coeff.sum fun h c => c • f (g * h) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hs, ht, MonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp [add_smul]
  | single h c => rw [ArithmeticGroupCohomology.transl_single]; simp [Finsupp.sum_single_index]
theorem coeff_complexTransport_eq_mapRange {G : Type} (z : MonoidAlgebra (Ql p) G) : (complexGroupAlgebraImage ι z).coeff = Finsupp.mapRange ι (map_zero ι) z.coeff := by
  ext g
  simp only [complexGroupAlgebraImage, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finset_sum_apply, Finsupp.single_apply,
    Finsupp.mapRange_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, map_zero]
theorem bF_ev_operator {w : Pl E} (P' : Matrix D (Fin d) ℂ) (u₀ : N →ₛₗ[toC ι] ℂ) (zz : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w))
    (j : GLv (Fin (2 * Rank.r)) w →* UUa E) (Z : UUa E →₀ Matrix (Fin d) (Fin d) (Ol p)) (t : T)
    (hZ : ∀ g, (Z g).map (toQ (p := p)) = (MonoidAlgebra.mapDomain j zz).coeff g • W (unitaryLocalComponent v g))
    (hA : VectorRepresentationStatements.ActsByMatrixKernel 𝓜 ev t Z) (x : 𝓜.V) (g : UUa E) :
    twistedVectorFunction ι W P' u₀ (ev (t • x)) g = ArithmeticGroupCohomology.transl (D → ℂ) (MonoidAlgebra.mapDomain j (complexGroupAlgebraImage ι zz)) (twistedVectorFunction ι W P' u₀ (ev x)) g := by
  rw [transl_eq]
  have hq : (MonoidAlgebra.mapDomain j (complexGroupAlgebraImage ι zz)).coeff =
      Finsupp.mapRange ι (map_zero ι) (MonoidAlgebra.mapDomain j zz).coeff := by
    simp only [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff, coeff_complexTransport_eq_mapRange]
    exact Finsupp.mapDomain_mapRange _ _ _ _ (map_add ι)
  have hZ' : ∀ h, (Z h).map (toC ι) = ι ((MonoidAlgebra.mapDomain j zz).coeff h) • (W (unitaryLocalComponent v h)).map ι := by
    intro h
    have : (Z h).map (toC ι) = ((Z h).map (toQ (p := p))).map ι := by ext a b; rfl
    rw [this, hZ h]; ext a b; simp [Matrix.map_apply, Matrix.smul_apply]
  let s := Z.support ∪ (MonoidAlgebra.mapDomain j zz).coeff.support
  rw [hq, Finsupp.sum_of_support_subset _ (s := s) (by
      intro h hh; exact Finset.mem_union_right _ (Finsupp.support_mapRange hh))
    (fun h c => c • twistedVectorFunction ι W P' u₀ (ev x) (g * h)) (fun _ _ => zero_smul _ _)]
  simp only [twistedVectorFunction, hA x g]
  rw [Finsupp.sum_of_support_subset Z (s := s) Finset.subset_union_left (fun h A => matrixActionEnd A (ev x (g * h)))
    (fun _ _ => by funext a; simp [matrixActionEnd]), map_sum,
    Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [uU_matE_eq_mulVec, hZ', Finsupp.mapRange_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Matrix.mulVec_mulVec]
  rw [map_weightMatrix_mul, ← map_mul]
end TwistedBasisOperator
end TwistedBasisCondition
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedBasisCondition
namespace TwistedBasisPolynomial
open TwistedBasisFunction TwistedBasisHom TwistedBasisOperator
variable [Rank] {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {v : Pl E} {d : ℕ}
  {D : Type} [Fintype D] [DecidableEq D] {N : Type} [AddCommGroup N] [Module (Ol p) N] {T : Type} [CommRing T] [Algebra (Ol p) T]
  {W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)} {𝓜 : Rep.{0} T (UUq E)} {ev : 𝓜.V →+ (UUa E → Fin d → N)}
theorem bH_smul_of_locOp (hL : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) {T' : Type} [CommRing T'] [Algebra ℂ T'] (P' : Matrix D (Fin d) ℂ) (u₀ : N →ₛₗ[toC ι] ℂ)
    (L : Level ℂ (UUa E)) (a : L.Act T') (hmem : ∀ x, twistedVectorFunction ι W P' u₀ (ev x) ∈ L.sub (D → ℂ)) {w : Pl E}
    (zz : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w)) (Z : UUa E →₀ Matrix (Fin d) (Fin d) (Ol p)) (t : T) (t' : T')
    (hop : VectorRepresentationStatements.OpC W w zz Z) (hA : VectorRepresentationStatements.ActsByMatrixKernel 𝓜 ev t Z) (hloc : LocOp a w (complexGroupAlgebraImage ι zz) t') (x : 𝓜.V) :
    bH ι P' u₀ L a hmem (t • x) = t' • bH ι P' u₀ L a hmem x := by
  obtain ⟨-, hcp, j, hj, hZ⟩ := hop
  obtain ⟨-, j', hj', hid⟩ := hloc
  have hjj : j' = j := (hL E w hcp).unique hj' hj
  subst hjj
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  rw [ArithmeticGroupCohomology.Fn.smul_val, twistedFunctionHom_val, twistedFunctionHom_val, ArithmeticGroupCohomology.Level.Act.congr (D → ℂ) hid (hmem x)]
  exact bF_ev_operator ι P' u₀ zz j' Z t hZ hA x g
theorem poly {Y V V' : Type} [AddCommGroup V] [Module (MvPolynomial Y (Ol p)) V] [AddCommGroup V'] [Module (MvPolynomial Y ℂ) V']
    [Module ℂ V'] [IsScalarTower ℂ (MvPolynomial Y ℂ) V'] (b : V →+ V')
    (hC : ∀ c x, b ((MvPolynomial.C c : MvPolynomial Y (Ol p)) • x) = toC ι c • b x)
    (hX : ∀ y x, b ((MvPolynomial.X y : MvPolynomial Y (Ol p)) • x) = (MvPolynomial.X y : MvPolynomial Y ℂ) • b x) :
    ∀ (Q : MvPolynomial Y (Ol p)) x, b (Q • x) = MvPolynomial.map (toC ι) Q • b x := by
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C c => intro x; rw [hC, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  | add P Q hP hQ => intro x; rw [add_smul, map_add, hP, hQ, map_add, add_smul]
  | mul_X P y hP => intro x; rw [mul_smul, hP, hX, ← mul_smul, map_mul, MvPolynomial.map_X]
end TwistedBasisPolynomial
end TwistedBasisCondition
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedBasisCondition
namespace TwistedLevelAssembly
open TwistedBasisFunction TwistedBasisHom TwistedBasisOperator TwistedBasisPolynomial
theorem asm [Rank] (hB : TwistedBasisStatement.TwistedBasisCondition₂) : VectorRepresentationStatements.TwistingImplication := by
  intro hL E _ _ p _ ι S₀ J v l d W W₀ N Y I _ _ _ κ₀ L u₀ pl z Z 𝓜 ev a hv hW hw0 hfr hfi hdec hoff hop hmod hloc
  obtain ⟨P, P', h1, h2, hc⟩ := hW.cmp
  have hR : ∀ γ : UUq E, l.ρ γ * P' = P' * (W (unitaryLocalComponent v (rationalToAdelicUnitary₂ E γ))).map ι := by
    intro γ
    calc l.ρ γ * P' = P' * P * l.ρ γ * P' := by rw [h2, Matrix.one_mul]
      _ = P' * ((W (unitaryLocalComponent v (rationalToAdelicUnitary₂ E γ))).map ι * P) * P' := by rw [hc γ, Matrix.mul_assoc P' P]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hmem : ∀ i x, twistedVectorFunction ι W P' (u₀ i) (ev x) ∈ (L i).sub _ := fun i x =>
    twistedFunction_mem ι P' (u₀ i) hmod.ind hw0 (L i) (hdec.K i) (hdec.eqv i) x
  refine ⟨fun i => uV ι P' (u₀ i), fun i => bH ι P' (u₀ i) (L i) (a i) (hmem i), ?_, ?_, ?_, ?_⟩
  · refine ⟨hdec.K, hoff, ?_, ?_⟩
    · intro i γ k h hS y
      have hu : uU ι (u₀ i) (fun c => κ₀ k (y c)) = (((L i).χ ⟨k.1, h⟩)⁻¹ : ℂˣ) • uU ι (u₀ i) y := by
        funext c; exact hdec.eqv i k h (y c)
      show P' *ᵥ uU ι (u₀ i) (VectorRepresentationStatements.vectorTensorRep W₀ κ₀ k y) = _ • (l.ρ γ *ᵥ (P' *ᵥ uU ι (u₀ i) y))
      rw [VectorRepresentationStatements.vrep_apply₂, uU_matE_eq_mulVec, map_toComplex_eq_weightMatrix ι W _ _ (hw0 k), hS v hv, hu]
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      rw [hR γ]
    · intro m b
      exact hB (Ol p) I _ N (toC ι) d u₀ P' P h1 h2 hfr hfi hdec.bc m b
  · intro i x g hg
    exact twistedFunction_of_component_eq_one ι W P' (u₀ i) (ev x) g hg
  · intro i γ x
    refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
    rw [twistedFunctionHom_val, bF_ev_rho ι P' (u₀ i) hmod.ind γ (l.ρ γ) (hR γ) x g]
    rfl
  · intro i
    refine poly ι (bH ι P' (u₀ i) (L i) (a i) (hmem i)) (fun c x => ?_) (fun y x => ?_)
    · refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
      show twistedVectorFunction ι W P' (u₀ i) (ev (MvPolynomial.C c • x)) g = toC ι c • twistedVectorFunction ι W P' (u₀ i) (ev x) g
      have : (MvPolynomial.C c : MvPolynomial Y (Ol p)) • x = algebraMap (Ol p) (MvPolynomial Y (Ol p)) c • x := rfl
      rw [this, hmod.ind.sca]
      simp only [twistedVectorFunction, Pi.smul_apply, map_smulₛₗ, Matrix.mulVec_smul]
    · exact bH_smul_of_locOp ι hL P' (u₀ i) (L i) (a i) (hmem i) (z y) (Z y) _ _ (hop y) (hmod.ops y) (hloc i y) x
end TwistedLevelAssembly
theorem twistingImplication_holds [Rank] : VectorRepresentationStatements.TwistingImplication := TwistedLevelAssembly.asm twistedBasisCondition_holds
end TwistedBasisCondition
end AutomorphicCohomology
end
end
