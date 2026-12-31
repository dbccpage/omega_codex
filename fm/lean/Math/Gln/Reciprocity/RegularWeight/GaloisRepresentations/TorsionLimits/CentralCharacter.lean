import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.SmallDeterminant
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.DecompositionGroups
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SatakeSubmultiset
open T UnitTorsionStatements
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
def vW (z' : ConePolynomialRing F →+* Ql l) (c : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n) : Ql l := z' fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ (c n))
def valueAtOperators (z' : ConePolynomialRing F →+* Ql l) (i : ∀ n, F.𝒬₂.I n) : Ql l := vW z' fun n => F.𝒬₂.tW F.I n (MvPolynomial.X (i n))
def Over [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) (j : ℕ) (z' : ConePolynomialRing F →+* Ql l) : Prop :=
  (∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) ∧ ∀ b, (∀ x : ModP Φ j, b • x = 0) → z' b = 0
def modulusPlaces (𝒢 : PointGaloisData Z) : Finset (Pl L) := F.S.erase (cP 𝒢.q₂)
end
def ForallPointsOver (Ψ : ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
    (F : UnitaryHeckeFrame l E L q U) (Z : TwistedFamilyData F), PointGaloisData Z → (ConePolynomialRing F →+* Ql l) → Prop) : Prop :=
  ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j z', Over Φ j z' → Ψ l E L q U F Z 𝒢 z'
def PointsOverIntegral : Prop := ForallPointsOver fun l _ E L _ _ q U F Z 𝒢 z' => ∀ b, ‖z' b‖ ≤ 1
def CenOne : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j z', Over Φ j z' →
  ∀ (γ : ℕ → ArithmeticGroupCohomology.GLq L Rank.r) (c : ∀ n, TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)), CentralAdjointLimitData l (GLLines L Rank.r) Φ.𝒳₂ F.PG γ c →
    ScLim U (fun n => F.PG.ι (γ n)) 1 → z' (fun n => MvPolynomial.C (c n)) = 1
def PrincipalDivisorValue : Prop := ForallPointsOver fun l _ E L _ _ q U F Z 𝒢 z' => ∃ e : ℕ → Pl L → ℕ, ∀ (w w' : ℕ → Pl L) (i i' : ∀ n, F.𝒬₂.I n) (γ : ℕ → Lˣ),
  (∀ n, w n ∉ F.PlacesWithAuxiliary n ∧ w' n ∉ F.PlacesWithAuxiliary n ∧ F.ix₂ n (i n) = (w n, Rank.r, true) ∧ F.ix₂ n (i' n) = (w' n, Rank.r, true) ∧
    cP (w' n) ≠ w' n) →
  ((∀ n, IsPrincipalWithDivisor (modulusPlaces 𝒢) (e n) 1 (Finsupp.single (w n) 1 - Finsupp.single (w' n) 1) (γ n)) → ‖valueAtOperators z' i - valueAtOperators z' i'‖ < 1) ∧
  ∀ (a : Fin q) (y : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n), (∀ n, F.𝒬₂.IsElementarySymmetricInvariant F.I n (Fin.castAdd q a) Rank.r (y n)) →
    (∀ n, IsPrincipalWithDivisor (modulusPlaces 𝒢) (e n) 1 (Finsupp.single (w n) 1 + Finsupp.single (w' n) 1 + Finsupp.single (F.Λ.w n a) 1) (γ n)) →
    ‖valueAtOperators z' i * valueAtOperators z' i' * vW z' y - 1‖ < 1
def SatSub : Prop := ForallPointsOver fun l _ E L _ _ q U F Z 𝒢 z' => ∀ (w : ℕ → Pl L) (φ : ℕ → G) (i : ∀ n, F.𝒬₂.I n),
  (∀ n, w n ∈ 𝒢.W n ∧ FrAt (w n) (φ n) ∧ F.ix₂ n (i n) = (w n, Rank.r, true)) →
  ∃ c : Multiset (Ql l), c.card = Rank.r ∧ c.prod = (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ (Rank.r * (Rank.r - 1) / 2) * valueAtOperators z' i ∧
    c ≤ eig (𝒢.ρ fun n => (φ n)⁻¹).val +
      (eig (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val).map fun x => ((𝒢.χU (fun n => (φ n)⁻¹) : Ql l) * x)⁻¹
def CentralValueResiduallyDet : Prop := ForallPointsOver fun l _ E L _ _ q U F Z 𝒢 z' => ∀ (w : ℕ → Pl L) (φ : ℕ → G) (i : ∀ n, F.𝒬₂.I n),
  (∀ n, w n ∈ 𝒢.W n ∧ FrAt (w n) (φ n) ∧ F.ix₂ n (i n) = (w n, Rank.r, true)) →
  ‖(𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ (Rank.r * (Rank.r - 1) / 2) * valueAtOperators z' i - (𝒢.ρ fun n => (φ n)⁻¹).val.det‖ < 1
def IntOOf : Prop := ConeLimitFiniteOverWeightSpace → PointsOverIntegral
def CenOneOf : Prop := AbstractClassicality → ConcreteClassicalityData → CentralActsByCoefficients → MonomialModuleContinuity → PtsId → SiegelStratumInflation → TowerBaseRingChange → TwLaw → CenOne
def PrincipalDivisorValueOfInputs : Prop := CentralElementsAction → GlobEx → PointsOverIntegral → CenOne → PrincipalDivisorValue
def SatSubOf : Prop := BoundaryPointStatements.PointFactorsThroughUltrafilter → SatSub
def CentralValueResiduallyDetOfInputs : Prop := PigeonholeProduct → PrincipalSplitPrimeExists → RayClassFieldExists → PointsOverIntegral → PrincipalDivisorValue → SatSub → CentralValueResiduallyDet
def SdFinOf : Prop := PrincipalSplitPrimeExists → RayClassFieldExists → PointsOverIntegral → PrincipalDivisorValue → CentralValueResiduallyDet → SmallDeterminantSupportPoint.BlockProductCloseToFrobeniusDet
end SatakeSubmultiset
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorCohomologyKernel
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} (F : UnitaryHeckeFrame l E L q U)
abbrev LocalGeneralLinearGroup₂ : Type := GLv (Fin (2 * Rank.r)) (F.pv F.v₀)
def IsIn (inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)) : Prop :=
  ∀ g, (∀ i j, F.κ F.v₀ ((inV g F.v₀).val i j) = g.val i j) ∧ ∀ w ≠ F.v₀, inV g w = 1
structure ClassicalWeightData : Type 1 where
  d : ℕ
  LocalWeightRep : LocalGeneralLinearGroup₂ F →* Matrix (Fin d) (Fin d) (Ql l)
  W₀ : F.Pt.Δ →* Matrix (Fin d) (Fin d) (OE E)
  M' : ProfiniteCoefficientModule (PS E 2) F.Pt.Δ
  inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)
variable {F} (D : ClassicalWeightData F)
abbrev ClassicalWeightData.V : ProfiniteCoefficientModule (PS E 2) F.Pt.Δ := tensorWithMatrixAction ((algebraMap (OE E) (PS E 2)).mapMatrix.toMonoidHom.comp D.W₀) D.M'
structure ClassicalWeightData.Ok [IsLocalRing (PS E 2)] (μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ) : Prop where
  inv : IsIn F D.inV
  rel : ∀ (δ : F.Pt.Δ) (g : LocalGeneralLinearGroup₂ F) (a : F.Lc.V → Fin (2 * Rank.r) → ℤ), (∀ w, Antitone (a w)) → ∀ x ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r), ∀ x' ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r),
    (δ : F.Lc.G (2 * Rank.r)) = x * F.Lc.tor a * x' → D.inV g F.v₀ = (δ : F.Lc.G (2 * Rank.r)) F.v₀ →
    D.LocalWeightRep g = (∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ ∑ i, μ e i * a F.v₀ i) • (D.W₀ δ).map fun o => (o : Ql l)
  triv : ∀ δ : F.Pt.Δ, (∀ w ≠ F.v₀, (δ : F.Lc.G (2 * Rank.r)) w = 1) → D.M'.act δ = 1
  nil : IsTopologicallyNilpotentOn (maximalIdeal (PS E 2)) D.M'
  cont : ∀ i, ∃ j, ∀ δ : F.Pt.Δ, LocalDataAtPrime.Deep {w | w ≠ F.v₀} j (δ : F.Lc.G (2 * Rank.r)) → (δ : F.Lc.G (2 * Rank.r)) ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) →
    ∀ x, D.M'.act δ x - x ∈ D.M'.F i
  int : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup (F.pv F.v₀) (Fin (2 * Rank.r)), ∀ a b, D.LocalWeightRep u a b ∈ OE E
  rat : ∀ u a b, D.LocalWeightRep u a b ∈ E
def IsKernelOfTensorOperator (c : Ql l) (z : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (i : ℕ) (Z : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X) : Prop :=
  ∃ B : LocalGeneralLinearGroup₂ F → Matrix (Fin D.d) (Fin D.d) (OE E), (∀ u ∈ z.coeff.support, ((B u).map fun o => (o : Ql l)) = (c * (z.coeff u : Ql l)) • D.LocalWeightRep u) ∧
    (∀ g, (∀ u ∈ z.coeff.support, D.inV u ≠ g) → Z g = 0) ∧ ∀ u ∈ z.coeff.support, ∀ x : D.V.X, Z (D.inV u) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (fun a => ∑ b, algebraMap (OE E) (PS E 2) (B u a b) • x b : D.V.X)
def coeffDiscriminantHeckeElement (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).Act (MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ)) (e : ℕ) :
    Option ℕ → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)
  | some k => a.op (cfT (2 * Rank.r) k)
  | none => a.op (offDiagonalThetaProduct (2 * Rank.r) (Ideal.absNorm (F.pv F.v₀).asIdeal) ^ e)
def coeffDiscriminantScalar (c c' : Ql l) : Option ℕ → Ql l
  | some _ => c
  | none => c' ^ 2
def coeffDiscriminantValue {N : ℕ} (c c' qv : Ql l) (e : ℕ) (α : Fin N → Ql l) : Option ℕ → Ql l
  | some k => c * (∏ i, (Polynomial.X - Polynomial.C (α i))).coeff k
  | none => c' ^ 2 * (∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag, (α z.1 - qv * α z.2)) ^ e
def ClearsDenominators {r : ℕ} (c' : Ql l) (h h' : Fin r → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) : Prop :=
  ∀ i, ∀ u ∈ (h i).coeff.support ∪ (h' i).coeff.support, ∀ a b, c' * ((h i).coeff u : Ql l) * D.LocalWeightRep u a b ∈ OE E ∧
    c' * ((h' i).coeff u : Ql l) * D.LocalWeightRep u a b ∈ OE E
variable {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o)
abbrev ClassicalModuleTower := Φ.𝒳t.tw F.Pt D.V
def heckePolynomialElement (p : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E)) : F.UnitaryPolynomialRing := fun n =>
  MvPolynomial.eval₂ (MvPolynomial.C.comp ((Φ.𝒳t.s n).comp (algebraMap (OE E) (PS E 2)))) (fun k => MvPolynomial.X (.inr k)) p
def HasOps (c c' : Ql l) (z : Option ℕ → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (β : Option ℕ → ∀ n i, (ClassicalModuleTower D Φ).N n i ⟶ (ClassicalModuleTower D Φ).N n i) : Prop :=
  ∀ x i, ∃ K, IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) (z x) i K ∧ IsCommutingHeckeKernel F.Pt (D.V.q i) K ∧ ∀ n, IsKer F.Pt (Φ.𝒳t.F n) (D.V.q i) K (β x n i)
end
def WtOf : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) k y, (∀ e, F.Lc.pl e = F.v₀ → Monotone (muK Z o k e)) →
  IsClassicalModuleAt Φ k y → ∃ (D : ClassicalWeightData F) (w : AutomorphicCohomology.UnitaryWeight L), D.Ok (muK Z o k) ∧ AutomorphicCohomology.WeightComponentContinuity 𝒢.ι w (F.pv F.v₀) D.LocalWeightRep ∧
    (∀ δ i, htW 𝒢.ι w.a 𝒢.j δ i = muK Z o k (𝒢.em δ) i + i.val) ∧
    IsFiniteUpToPower (Φ.𝒳t.al (IxU Rank.r)) l (((Φ.𝒳t.cy (Y := UnitaryLines L) F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D.V).cone Φ.θU).L U (AutomorphicCohomology.middleDegree L + 1)) ∧
    ¬ ZeroAt (RingHom.ker y) (LinearMap.range (((Φ.𝒳t.int F.Pt (bdU L) D.V).cone Φ.θU).lm U (AutomorphicCohomology.middleDegree L + 1)))
def KerEx : Prop := T.KerLaw → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) μ (D : ClassicalWeightData F) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ),
  Φ.Ok → D.Ok μ → IwahoriHeckeIdentityData (F.pv F.v₀) (2 * Rank.r) a eK h h' e → ∃ (c c' : Ql l) (β : _), c ≠ 0 ∧ c' ≠ 0 ∧ ClearsDenominators D c' h h' ∧
    HasOps D Φ c c' (coeffDiscriminantHeckeElement a e) β ∧ (∀ x x' n i, β x n i ≫ β x' n i = β x' n i ≫ β x n i) ∧
    (∀ x n i i' (hi : i ≤ i'), β x n i' ≫ (ClassicalModuleTower D Φ).tr n hi = (ClassicalModuleTower D Φ).tr n hi ≫ β x n i) ∧
    (∀ n i (f : ((ClassicalModuleTower D Φ).N n i).V), heckePolynomialElement Φ (MvPolynomial.X 0) n • f = f) ∧
    ∀ x, ∃ p p' : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E),
      (∀ n i (f : ((ClassicalModuleTower D Φ).N n i).V), heckePolynomialElement Φ p n • (β x n i).hom f = heckePolynomialElement Φ p' n • f) ∧
      ∀ u : ℕ → Ql l, u 0 = 1 → (∀ i ≤ 2 * Rank.r, u i ≠ 0) → MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p ≠ 0 ∧
        MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p' = MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p *
          coeffDiscriminantValue c c' ((l ^ 𝒢.f : ℕ) : Ql l) e (fun i : Fin (2 * Rank.r) =>
            normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) μ u (i.val + 1) / normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) μ u i.val) x
def SingleLevelBound : Prop := T.KerLaw → T.IntSh → T.LevelIsInducedModule → (∀ [Rank], T.IwahoriGaloisDeterminant) → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 =>
  ∃ (N₁ N₂ : ℕ) (bad : ℕ → Finset ℕ), ∀ o (Φ : PowerSeriesCellFamily Z o) μ (D : ClassicalWeightData F) (w : AutomorphicCohomology.UnitaryWeight L) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql l) β
    (𝒩' : RepTower (fun n => MvPolynomial (Option ℕ) (MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n)))) (IwahoriModel.VH.UUq L)) ε
    (n i K ℓ N₀ : ℕ) (g g₀ : F.𝒬t.T F.I n)
    (x : MvPolynomial (Option ℕ) (MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))) → Ql l), Φ.Ok → D.Ok μ → AutomorphicCohomology.WeightComponentContinuity 𝒢.ι w (F.pv F.v₀) D.LocalWeightRep → IwahoriHeckeIdentityData (F.pv F.v₀) (2 * Rank.r) a eK h h' e →
    ClearsDenominators D c' h h' → HasOps D Φ c c' (coeffDiscriminantHeckeElement a e) β → IsAdj (ClassicalModuleTower D Φ) β 𝒩' ε → (Φ.𝒳t.I ^ Φ.𝒳t.κ n • ⊤ : Submodule (PS E 2) (D.V.q i).X) = ⊥ →
    ℓ.Prime → ℓ ∉ bad n → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → (∀ v : Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal → v ∉ F.PlacesWithAuxiliary n) → IsGenU F.𝒬t F.twistedPlaceIndex F.I n ℓ g →
    (∀ j < AutomorphicCohomology.middleDegree L, KillsCohomologyAtLevel (Y := UnitaryLines L) Z.Pkt.𝒞 F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp n j (algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) (g ^ N₀))) →
    ApH K x → (∀ o' : OE E, ‖x (MvPolynomial.C (Φ.𝒳t.al _ (MvPowerSeries.C o') n)) - (o' : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) →
    (∀ b, (∀ v ∈ interiorCohomology₂ (bdU L) (𝒩'.N n i) (AutomorphicCohomology.middleDegree L), b • v = 0) → ‖x (MvPolynomial.C (F.tU n g₀) * b)‖ ≤ ‖(l : Ql l)‖ ^ K) →
    ∃ (m : ℕ) (P : Fin m → Cusp L (Fin (2 * Rank.r))),
      (∀ j, UnitaryTraceFormula.Coh w.a (P j) ∧ UnitaryTraceFormula.SphIn (P j) ∧ (∀ v ∉ F.PlacesWithAuxiliary n, ((P j).loc v).Sph) ∧ ((P j).loc (F.pv F.v₀)).Sph ∧
        ∀ y, ‖scaledHeckeEigenvalues 𝒢.ι (F.PlacesWithAuxiliary n) (F.pv F.v₀) c (P j) y‖ ≤ 1) ∧
      ∀ Q : MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) (F.PlacesWithAuxiliary n) ⊕ ℕ) (Ol l), (∀ j, MvPolynomial.aeval (scaledHeckeEigenvalues 𝒢.ι (F.PlacesWithAuxiliary n) (F.pv F.v₀) c (P j)) Q = 0) →
        ‖x (MvPolynomial.C (F.tU n g₀)) * (Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : Ql l) * x (MvPolynomial.C (F.tU n g)) ^ (N₀ * N₂ + N₁) *
          x (MvPolynomial.X none) * MvPolynomial.aeval (Sum.elim (fun y => x (MvPolynomial.C (F.tU n (F.iU n y))))
            fun k => x (MvPolynomial.X (some k))) Q‖ ≤ ‖(l : Ql l)‖ ^ K
def Asm : Prop := WtOf → KerEx → SingleLevelBound → GenericElementValue.GenVal → T.TowerBaseRingChange → T.BrF → T.TwOf → Lev
end InteriorCohomologyKernel
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def ResX {O B Δ : Type} [CommRing O] [CommRing B] [Monoid Δ] (_f : O →+* B) (a : FiniteCoefficientModule B Δ) : Type := a.X
section
variable {O B Δ : Type} [CommRing O] [CommRing B] [Monoid Δ] (f : O →+* B) (a : FiniteCoefficientModule B Δ)
instance : AddCommGroup (ResX f a) := inferInstanceAs (AddCommGroup a.X)
instance : Module O (ResX f a) := Module.compHom a.X f
def resE (φ : Module.End B a.X) : Module.End O (ResX f a) where
  toFun := φ
  map_add' := φ.map_add
  map_smul' c v := φ.map_smul (f c) v
def restrictScalarsModule₃ : FiniteCoefficientModule O Δ where
  X := ResX f a
  fin := a.fin
  act := { toFun := fun δ => resE f a (a.act δ)
           map_one' := LinearMap.ext fun v => LinearMap.congr_fun (map_one a.act) v
           map_mul' := fun x y => LinearMap.ext fun v => LinearMap.congr_fun (map_mul a.act x y) v }
end
namespace InteriorCohomologyKernel
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {F : UnitaryHeckeFrame l E L q U}
  (Z : TwistedFamilyData F) (D : ClassicalWeightData F) (n i : ℕ)
abbrev aO : FiniteCoefficientModule (OE E) F.Pt.Δ := restrictScalarsModule₃ (algebraMap (OE E) (PS E 2)) (D.V.q i)
def PolynomialHeckeRing (F : UnitaryHeckeFrame l E L q U) (n : ℕ) : Type := MvPolynomial (Option ℕ) (F.𝒬t.T F.I n)
instance (F : UnitaryHeckeFrame l E L q U) (n : ℕ) : CommRing (PolynomialHeckeRing F n) := inferInstanceAs (CommRing (MvPolynomial (Option ℕ) (F.𝒬t.T F.I n)))
def PolynomialHeckeRing.c (F : UnitaryHeckeFrame l E L q U) (n : ℕ) : F.𝒬t.T F.I n →+* PolynomialHeckeRing F n := (MvPolynomial.C : F.𝒬t.T F.I n →+* MvPolynomial (Option ℕ) _)
def PolynomialHeckeRing.x (F : UnitaryHeckeFrame l E L q U) (n : ℕ) (k : Option ℕ) : PolynomialHeckeRing F n := (MvPolynomial.X k : MvPolynomial (Option ℕ) (F.𝒬t.T F.I n))
instance (F : UnitaryHeckeFrame l E L q U) (n : ℕ) : Algebra (OE E) (PolynomialHeckeRing F n) := ((PolynomialHeckeRing.c F n).comp (MvPolynomial.C.comp (Ideal.Quotient.mk _))).toAlgebra
def PolynomialHeckeRing.φ (F : UnitaryHeckeFrame l E L q U) (n : ℕ) : PolynomialHeckeRing F n →+* MvPolynomial (Option ℕ) (MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))) :=
  MvPolynomial.map (F.tU n)
abbrev EndValuedKernel : Type := F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X
def kO (K : EndValuedKernel D i) : F.Lc.G (2 * Rank.r) →₀ Module.End (OE E) (aO D i).X :=
  K.mapRange (resE (algebraMap (OE E) (PS E 2)) (D.V.q i)) rfl
structure IsKernelLevelModule (K : Option ℕ → EndValuedKernel D i) (𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)) (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i)) : Prop where
  rho : ∀ γ x, e (𝓜.ρ γ x) = (show IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i) from (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).ρ γ (e x))
  con : ∀ t x, e (PolynomialHeckeRing.c F n t • x) = algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) t • e x
  var : ∀ k x, (e (PolynomialHeckeRing.x F n k • x)).1 = kernelConvolution F.Pt (Z.Pkt.𝒞.F n) (aO D i) (kO D i (K k)) (e x).1
end
def KernelsCommute : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ μ (D : ClassicalWeightData F) a e c c' i (K : Option ℕ → EndValuedKernel D i), D.Ok μ →
  (∀ x, IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) (coeffDiscriminantHeckeElement a e x) i (K x)) → ∀ x x', KerEq F.Pt (D.V.q i) (endConvolution F.Pt _ (K x) (K x')) (endConvolution F.Pt _ (K x') (K x))
def KernelModuleExists : Prop := T.KerLaw → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (D : ClassicalWeightData F) n i (K : Option ℕ → EndValuedKernel D i),
  (∀ x, IsCommutingHeckeKernel F.Pt (D.V.q i) (K x)) → (∀ x x', KerEq F.Pt (D.V.q i) (endConvolution F.Pt _ (K x) (K x')) (endConvolution F.Pt _ (K x') (K x))) →
  ∃ 𝓜 e, IsKernelLevelModule Z D n i K 𝓜 e
def InteriorClassKillingTransfer : Prop := T.KerLaw → T.IntSh → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) (D : ClassicalWeightData F) n i (K : Option ℕ → EndValuedKernel D i) 𝓜 e β
  (𝒩' : RepTower (fun n => MvPolynomial (Option ℕ) (MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n)))) (UUq L)) ε (g : F.𝒬t.T F.I n),
  Φ.Ok → IsKernelLevelModule Z D n i K 𝓜 e → (∀ x, IsCommutingHeckeKernel F.Pt (D.V.q i) (K x) ∧ IsKer F.Pt (Φ.𝒳t.F n) (D.V.q i) (K x) (β x n i)) →
  (∀ x x', KerEq F.Pt (D.V.q i) (endConvolution F.Pt _ (K x) (K x')) (endConvolution F.Pt _ (K x') (K x))) → IsAdj (ClassicalModuleTower D Φ) β 𝒩' ε →
  (Φ.𝒳t.I ^ Φ.𝒳t.κ n • ⊤ : Submodule (PS E 2) (D.V.q i).X) = ⊥ →
  (∀ j < AutomorphicCohomology.middleDegree L, KillsCohomologyAtLevel (Y := UnitaryLines L) Z.Pkt.𝒞 F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp n j (algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) g)) →
  ∀ b : PolynomialHeckeRing F n, (∀ y ∈ IntegralDuality.InteriorCohomology (bdU L) 𝓜 (AutomorphicCohomology.middleDegree L), b • y = 0) → ∀ v ∈ interiorCohomology₂ (bdU L) (𝒩'.N n i) (AutomorphicCohomology.middleDegree L),
    PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n ((Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.T F.I n) * g ^ (AutomorphicCohomology.middleDegree L + 1) ^ Fintype.card (PlaceRankIndex q (2 * Rank.r))) * b) • v = 0
def KernelModuleIsInduced : Prop := T.LevelIsInducedModule → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ (S₀ : Finset (Pl L)) (Jn : ℕ → AutomorphicCohomology.LocalLevelFamily L), (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l ∧
  (∀ n, AutomorphicCohomology.LevelShape l S₀ (F.PlacesWithAuxiliary n) (Jn n) ∧ (∀ w ∈ S₀, Jn n w = F.Jt w) ∧
    ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ (Function.update (Jn n) (F.pv F.v₀) (SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))))) ∧
  ∀ μ (D : ClassicalWeightData F) n i c c' (z : Option ℕ → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (K : Option ℕ → EndValuedKernel D i) 𝓜 e [Algebra (OE E) (Ol l)], (∀ o : OE E, AutomorphicCohomology.toQ (p := l) o = o) → D.Ok μ →
    IsKernelLevelModule Z D n i K 𝓜 e → (∀ x, IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) (z x) i (K x)) → (F.I ^ F.Λ.κ n • ⊤ : Submodule (OE E) (aO D i).X) = ⊥ →
    ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module (OE E) M') (k : ℕ) (W₀ : unitaryProductLevel₂ (Jn n) →* Matrix (Fin D.d) (Fin D.d) (OE E))
      (κ' : Representation (OE E) (unitaryProductLevel₂ (Jn n)) M') (κ : Representation (OE E) (unitaryProductLevel₂ (Jn n)) (Fin D.d → M')) (ev : _),
      Finite M' ∧ (∀ y : M', (l : OE E) ^ k • y = 0) ∧ (∀ u : unitaryProductLevel₂ (Jn n), (W₀ u).map (AutomorphicCohomology.toQ (p := l)) = D.LocalWeightRep (unitaryLocalComponent (F.pv F.v₀) u.1)) ∧
      (∀ u : unitaryProductLevel₂ (Jn n), (∀ w ∈ S₀, w ≠ F.pv F.v₀ → w ≠ cP (F.pv F.v₀) → unitaryLocalComponent w u.1 = 1) → κ' u = 1) ∧
      (∃ m, ∀ u : unitaryProductLevel₂ (Jn n), (∀ w ∈ S₀, w ≠ F.pv F.v₀ → w ≠ cP (F.pv F.v₀) → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) ∧
      (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun a => κ' u (y a)) ∧ AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ (Jn n)) κ 𝓜 ev ∧
      (∀ y : UnitaryTraceFormula.Ix (2 * Rank.r) (F.PlacesWithAuxiliary n), AutomorphicCohomology.OpV (Λ := OE E) D.LocalWeightRep 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql l) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r)))
        (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (PolynomialHeckeRing.c F n (F.iU n y))) ∧
      (∀ x, AutomorphicCohomology.OpV (Λ := OE E) D.LocalWeightRep 𝓜 ev (F.pv F.v₀) (scQ (coeffDiscriminantScalar c c' x) (z x)) (PolynomialHeckeRing.x F n x)) ∧
      ∀ a a' (x : 𝓜.V), F.twistedPlaceIndex n a = F.twistedPlaceIndex n a' → PolynomialHeckeRing.c F n (MvPolynomial.X a - MvPolynomial.X a') • x = 0
def LevNOf : Prop := KernelsCommute → KernelModuleExists → InteriorClassKillingTransfer → KernelModuleIsInduced → SingleLevelBound
end InteriorCohomologyKernel
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorCohomologyKernel
def KernelModuleIsInducedOfKernelLaw : Prop := T.KerLaw → T.LevelIsInducedModule → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ (S₀ : Finset (Pl L)) (Jn : ℕ → AutomorphicCohomology.LocalLevelFamily L), (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l ∧
  (∀ n, AutomorphicCohomology.LevelShape l S₀ (F.PlacesWithAuxiliary n) (Jn n) ∧ (∀ w ∈ S₀, Jn n w = F.Jt w) ∧
    ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ (Function.update (Jn n) (F.pv F.v₀) (SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))))) ∧
  ∀ μ (D : ClassicalWeightData F) n i c c' (z : Option ℕ → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (K : Option ℕ → EndValuedKernel D i) 𝓜 e [Algebra (OE E) (Ol l)], (∀ o : OE E, AutomorphicCohomology.toQ (p := l) o = o) → D.Ok μ →
    IsKernelLevelModule Z D n i K 𝓜 e → (∀ x, IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) (z x) i (K x)) → (∀ x, IsCommutingHeckeKernel F.Pt (D.V.q i) (K x)) →
    (F.I ^ F.Λ.κ n • ⊤ : Submodule (OE E) (aO D i).X) = ⊥ →
    ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module (OE E) M') (k : ℕ) (W₀ : unitaryProductLevel₂ (Jn n) →* Matrix (Fin D.d) (Fin D.d) (OE E))
      (κ' : Representation (OE E) (unitaryProductLevel₂ (Jn n)) M') (κ : Representation (OE E) (unitaryProductLevel₂ (Jn n)) (Fin D.d → M')) (ev : _),
      Finite M' ∧ (∀ y : M', (l : OE E) ^ k • y = 0) ∧ (∀ u : unitaryProductLevel₂ (Jn n), (W₀ u).map (AutomorphicCohomology.toQ (p := l)) = D.LocalWeightRep (unitaryLocalComponent (F.pv F.v₀) u.1)) ∧
      (∀ u : unitaryProductLevel₂ (Jn n), (∀ w ∈ S₀, w ≠ F.pv F.v₀ → w ≠ cP (F.pv F.v₀) → unitaryLocalComponent w u.1 = 1) → κ' u = 1) ∧
      (∃ m, ∀ u : unitaryProductLevel₂ (Jn n), (∀ w ∈ S₀, w ≠ F.pv F.v₀ → w ≠ cP (F.pv F.v₀) → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) ∧
      (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun a => κ' u (y a)) ∧ AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ (Jn n)) κ 𝓜 ev ∧
      (∀ y : UnitaryTraceFormula.Ix (2 * Rank.r) (F.PlacesWithAuxiliary n), AutomorphicCohomology.OpV (Λ := OE E) D.LocalWeightRep 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql l) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r)))
        (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (PolynomialHeckeRing.c F n (F.iU n y))) ∧
      (∀ x, AutomorphicCohomology.OpV (Λ := OE E) D.LocalWeightRep 𝓜 ev (F.pv F.v₀) (scQ (coeffDiscriminantScalar c c' x) (z x)) (PolynomialHeckeRing.x F n x)) ∧
      ∀ a a' (x : 𝓜.V), F.twistedPlaceIndex n a = F.twistedPlaceIndex n a' → PolynomialHeckeRing.c F n (MvPolynomial.X a - MvPolynomial.X a') • x = 0
def LevNOfR : Prop := KernelsCommute → KernelModuleExists → InteriorClassKillingTransfer → KernelModuleIsInducedOfKernelLaw → SingleLevelBound
end InteriorCohomologyKernel
end Classicality
end
end
section

open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql Ol)
open IwahoriModel (Rank)

noncomputable section
namespace Classicality
namespace PrimeInIdeal
theorem primeMemFrameIdeal_holds : BoundaryPointStatements.PrimeMemFrameIdeal := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ
  show ((l : ℕ) : OE E) ∈ Ideal.span {F.ϖ}
  rw [← hF.coefficientConditions.irr.maximalIdeal_eq]
  refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h1 : (l : Ql l) * ((y : OE E) : Ql l) = 1 := by simpa using congrArg Subtype.val hy
  have h2 : ‖(l : Ql l)‖ < 1 := by
    have : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    exact (PadicAlgCl.norm_extends l _).trans_lt Padic.norm_p_lt_one
  have h3 : ‖((y : OE E) : Ql l)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 y.2).2
  have h4 : ‖(l : Ql l)‖ * ‖((y : OE E) : Ql l)‖ = 1 := by rw [← norm_mul, h1, norm_one]
  nlinarith [norm_nonneg (l : Ql l), norm_nonneg ((y : OE E) : Ql l)]
end PrimeInIdeal
end Classicality
end
end
section

namespace Classicality
theorem genVOf_holds (hV : GenericElementValue.GenVal) : T.GenVOf :=
  BoundaryPointStatements.genVOf_of_primeMemFrameIdeal PrimeInIdeal.primeMemFrameIdeal_holds (GenericElementNonvanishing₂.genNz (GenericElementValue.genNzA hV))
theorem bdZOf_holds (hK : T.BdAnn → BoundaryPointStatements.BdKill)
    (hP : WeightedShifting.ProperFaceAnnihilatorPoints → T.IntPt → T.FinitenessAndCompactness → T.MonomialModuleCompactness → T.MonomialModuleProperties → BoundaryPointStatements.BdPt) : T.BdZOf :=
  BoundaryPointStatements.bdZ_of hK hP
end Classicality
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LimitRepCharacterStatements
open T
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
def R0 (𝒢 : PointGaloisData Z) (γ : ℕ → G) : GL (Fin (Rank.r + Rank.r)) (Ql l) :=
  if h : (𝒢.r₀ γ).det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero _ h else 1
end
def CharacterValuesIntegral : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ γ, IsGaloisSequence L γ → ∀ E' : Cf l, (𝒢.χU γ : Ql l) ∈ OE E'
def IntegralApproximationsModPrimePow : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ S' : ℕ → Finset (Pl L), ∀ K : ℕ,
  ∃ ρ : ℕ → G → Matrix (Fin (Rank.r + Rank.r)) (Fin (Rank.r + Rank.r)) (Ol l), (∀ᶠ n in (U : Filter ℕ),
      (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M, FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
      ∀ (w : Pl L) P, w ∉ (S' n : Set (Pl L)) → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Gal L, ∀ h ∈ CharactersWithLocalConditions.Ine P ⊓ Gal L,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
    ∀ a, (∀ n, a n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) - (R0 𝒢 a).val : Matrix _ _ (Ql l))
def SemisimpleOnSequencesStatement : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => IsSemisimpleOnSequences L (R0 𝒢)
def RChiOf : Prop := PrincipalSplitPrimeExists → RayClassFieldExists → CharacterValuesIntegral
def RIntOf : Prop := PrincipalSplitPrimeExists → RayClassFieldExists → IntegralApproximationsModPrimePow
end LimitRepCharacterStatements
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical Pointwise

noncomputable section
namespace Classicality
namespace LimitCharacterMultiplicative
open T LimitRepCharacterStatements
variable {l : ℕ} [Fact l.Prime]

theorem det_gl_ne {k : ℕ} (M : GL (Fin k) (Ql l)) : M.val.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := (M⁻¹).val) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])

theorem complexConj_conj_mem_gal {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (L : Fld) [NumberField L] [IsCMField L] {g : G} (hg : g ∈ Gal L) :
    c * g * c⁻¹ ∈ Gal L := by
  have h := Subgroup.smul_mem_pointwise_smul g (MulAut.conj c) (Gal L) hg
  rw [CMBaseChange.conj_smul_gal_of_isCx hc L] at h
  simpa using h

section
variable [Rank] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} (𝒢 : PointGaloisData Z)

theorem r0_det (γ : ℕ → G) : (𝒢.r₀ γ).det ≠ 0 := by
  unfold PointGaloisData.r₀
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (det_gl_ne _))
    (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (det_gl_ne _))

theorem R0_val (γ : ℕ → G) : (R0 𝒢 γ).val = 𝒢.r₀ γ := by
  unfold R0
  rw [dif_pos (r0_det 𝒢 γ)]
  rfl

variable {𝒢}
omit [Rank] [NumberField L] [IsCMField L] in
theorem isGaloisSequence_mul {a b : ℕ → G} (ha : IsGaloisSequence L a) (hb : IsGaloisSequence L b) : IsGaloisSequence L (a * b) := fun n => (Gal L).mul_mem (ha n) (hb n)

theorem isGaloisSequence_conj (hOk : 𝒢.Ok) {a : ℕ → G} (ha : IsGaloisSequence L a) : IsGaloisSequence L fun n => 𝒢.cx * a n * 𝒢.cx⁻¹ :=
  fun n => complexConj_conj_mem_gal hOk.base.2.2.2 L (ha n)

theorem chiU_mul (hOk : 𝒢.Ok) {a b : ℕ → G} (ha : IsGaloisSequence L a) (hb : IsGaloisSequence L b) : 𝒢.χU (a * b) = 𝒢.χU a * 𝒢.χU b := by
  apply Units.ext
  rw [Units.val_mul]
  have t1 := hOk.chU (a * b) (isGaloisSequence_mul ha hb)
  have t2 := (hOk.chU a ha).mul (hOk.chU b hb)
  refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
  show _ = (((𝒢.χ ((a * b) n) : (Ol l)ˣ) : Ol l) : Ql l)
  rw [Pi.mul_apply, hOk.chi.1 _ (ha n) _ (hb n), Units.val_mul]
  rfl
end
end LimitCharacterMultiplicative
end Classicality
end
end
