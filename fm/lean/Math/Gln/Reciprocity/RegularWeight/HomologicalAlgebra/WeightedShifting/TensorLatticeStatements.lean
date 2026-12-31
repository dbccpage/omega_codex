import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlgebraicLatticeFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GlobalIwasawa
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.LowAndHighDegrees
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.InductionCases
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
open AlgebraicLatticeStatements (TM leviTensorRep)
open IwahoriLevelDatumStatements (mixedCongruenceLevel)
section defs
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
def leviActionExtremeQuotient [Rank] {r : ℕ} (τ : Fin r → (F →+* ℂ)) (a b : Fin r → ℕ) (g : GLq F Rank.r) : Matrix (TM r a b) (TM r a b) (Ql p) :=
  tprod (Fin.append (fun i => ((g⁻¹.val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev)ᵀ)
    (fun i => (g⁻¹.val.map (fun x => ι.symm (τ i x)))ᵀ)) (Fin.append a b)
def nDet (p : ℕ) [Fact p.Prime] {n : ℕ} (g : GLq F n) : Ql p := ((Algebra.norm ℚ g.val.det : ℚ) : Ql p)
def IsLatticeOfSign [Rank] (sg : Prop) {r dM : ℕ} (τ : Fin r → (F →+* ℂ)) (a b : Fin r → ℕ) (eq : TM r a b ≃ Fin dM)
    {Γ : Subgroup (GLq F Rank.r)} (WM : Γ →* Matrix (Fin dM) (Fin dM) (Ol p)) : Prop :=
  ∀ γ : Γ, (WM γ).map (algebraMap (Ol p) (Ql p)) =
    (if sg then leviTensorRep ι τ a b γ.1 else (nDet p γ.1 ^ Rank.r)⁻¹ • leviActionExtremeQuotient ι τ a b γ.1).reindex eq eq
def Enum {r : ℕ} (τ : Fin r → (F →+* ℂ)) (w : Pl F) : Prop := Function.Injective τ ∧ ∀ σ, OvA ι σ w ↔ σ ∈ Set.range τ
def IsDegreeReachedBySign (sg : Prop) (da D q : ℕ) : Prop := if sg then da ≤ q ∧ q < D else q + da < D
def IsCuspFormPointOfBoundedWeight (iw : Prop) (B : ℕ) (a : Pl F) {E₀ : Fld} {N : ℕ} {S : Finset (Pl F)} (x : GPt p ι E₀ N S) : Prop :=
  ∃ (Q : AutomorphicRepresentationsGL.Cusp F (Fin N)) (wt : (F →+* ℂ) → Fin N → ℤ), Q.IsRegularAlgebraicConjSelfDual ∧ UnitaryTraceFormula.Coh wt Q ∧ UnitaryTraceFormula.SphIn Q ∧ (∀ w ∉ S, (Q.loc w).Sph) ∧
    (∀ w, x.lam w = AutomorphicTensorProduct.sat (Q.loc w)) ∧ HasIwahoriOrHyperspecialFixedVector iw Q a ∧ HasIwahoriOrHyperspecialFixedVector iw Q (cP a) ∧ (∀ τ j, |wt τ j| ≤ B) ∧
    ∀ w ∉ S, ∀ v : UnitarySimilitudeShimura.Over F w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P x.r (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Q.loc w)))
abbrev intW {n dW : ℕ} {T : Type} [CommRing T] [Algebra (Ol p) T] {L : Level (Ol p) (GLa F n)} (A : L.Act T)
    {Γ : Subgroup (GLq F n)} (k : ℕ) (W : Γ →* Matrix (Fin dW) (Fin dW) (Ol p)) (q : ℕ) :=
  IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily (AutomorphicCohomology.coefficientModule A (wRep p k dW W) ((rationalToAdelicGL₅ F n).comp Γ.subtype)) q
end defs
def TensorLatticeExtremeSubAndQuotient : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ) (w : Pl F)
  (ΓP : Subgroup (UUq F)) (hP : ΓP ≤ siegel F) (ΓM : Subgroup (GLq F Rank.r)) (π : ΓP →* ΓM) (prq : siegel F →* GLq F Rank.r)
  (dd : ΓP) (uI : Ol p) (r δ dM : ℕ) (τ : Fin r → (F →+* ℂ)) (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ)
  (eqU : TensorPowerIndex r a b ≃ Fin δ) (eqM : TM r a b ≃ Fin dM) (V : ΓP →* Matrix (Fin δ) (Fin δ) (Ol p)),
  w ∈ UnitaryTraceFormula.ovP F p → IsSiegelProjection prq → (∀ γ, (π γ).1 = prq ⟨γ.1, hP γ.2⟩) → uI * (1 + (p : Ol p)) = 1 →
  (∀ γ : ΓP, unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) → (∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) →
  (∃ x z : Fv F w, (∀ i i', (unitaryLocalComponent w (rationalToAdelicUnitary₂ F dd.1)).val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0) ∧
    ∀ i, (∃ o : Ol p, e i x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e i z - 1 = (p : Ql p) ^ k * o) →
  (∀ γ : ΓP, (V γ).map (algebraMap (Ol p) (Ql p)) = (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))).reindex eqU eqU) →
  (∀ WM : ΓM →* Matrix (Fin dM) (Fin dM) (Ol p),
    (∀ γ : ΓM, (WM γ).map (algebraMap (Ol p) (Ql p)) = (leviTensorRep ι τ a b γ.1).reindex eqM eqM) →
    ∃ (ι₀ : Matrix (Fin δ) (Fin dM) (Ol p)) (e₀ : (Ol p)ˣ) (Fl : ℕ → Submodule (Ol p) (Fin δ → quotientByPow (Ol p) p k)),
      (∀ γ, V γ * ι₀ = ι₀ * WM (π γ)) ∧ (∃ σ : Matrix (Fin dM) (Fin δ) (Ol p), σ * ι₀ = 1) ∧ V dd * ι₀ = (e₀ : Ol p) • ι₀ ∧
      IsStableFiltrationModPrimePow π p k V dd Fl (fun c => e₀ * uI ^ c) ∧
      (∀ v, v ∈ Fl 0 ↔ ∃ v', v = ι₀.map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) *ᵥ v') ∧ Fl (∑ i, (a i + b i)) = ⊤) ∧
  ∀ WM' : ΓM →* Matrix (Fin dM) (Fin dM) (Ol p),
    (∀ γ : ΓM, (WM' γ).map (algebraMap (Ol p) (Ql p)) = (leviActionExtremeQuotient ι τ a b γ.1).reindex eqM eqM) →
    ∃ (κ : Matrix (Fin dM) (Fin δ) (Ol p)) (e₀ : (Ol p)ˣ) (Fl : ℕ → Submodule (Ol p) (Fin δ → quotientByPow (Ol p) p k)),
      (∀ γ, κ * V γ = WM' (π γ) * κ) ∧ (∃ σ : Matrix (Fin δ) (Fin dM) (Ol p), κ * σ = 1) ∧ κ * V dd = (e₀ : Ol p) • κ ∧
      IsStableFiltrationModPrimePow π p k V dd Fl (fun c => e₀ * (1 + (p : Ol p)) ^ (∑ i, (a i + b i) + 1 - c)) ∧ Fl 0 = ⊥ ∧
      ∀ v, v ∈ Fl (∑ i, (a i + b i)) ↔ κ.map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) *ᵥ v = 0
def UnipotentRadicalActionDeterminant : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k R : ℕ) (ΓP : Subgroup (UUq F))
  (hP : ΓP ≤ siegel F) (ΓM : Subgroup (GLq F Rank.r)) (π : ΓP →* ΓM) (prq : siegel F →* GLq F Rank.r)
  (y : ΓP → Fin R → ZMod (p ^ k)) (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))), 0 < k → IsSiegelProjection prq →
  (∀ γ, (π γ).1 = prq ⟨γ.1, hP γ.2⟩) → R = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) →
  (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) → HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) π.ker y →
  ∀ γ : ΓP, ∃ o : Ol p, nDet p (π γ).1 ^ Rank.r - ((A (π γ)).det.val : Ql p) = (p : Ql p) ^ k * o
def NormDetTwistedWeightLattice : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl F) (B j r dW : ℕ)
  (lam : (F →+* ℂ) → Fin Rank.r → ℤ) (τ : Fin r → (F →+* ℂ)) (Γ₀ : Subgroup (GLq F Rank.r))
  (W : Γ₀ →* Matrix (Fin dW) (Fin dW) (Ol p)) (sg : Prop), w ∈ UnitaryTraceFormula.ovP F p → cP w ≠ w → Enum ι τ w → (∀ σ i, |lam σ i| ≤ B) →
  B + Rank.r ≤ j → IsWtAll ι lam Γ₀ W → ∃ (a b : Fin r → ℕ) (c nC : ℕ), (∀ i, a i ≤ Rank.r * (j + B) ∧ b i ≤ Rank.r * (j + B)) ∧
  ∀ (dM : ℕ) (eqM : TM r a b ≃ Fin dM), ∃ (P : Fin nC → Matrix (Fin dW) (Fin dM) (Ol p)) (I : Fin nC → Matrix (Fin dM) (Fin dW) (Ol p)),
    ∑ i, P i * I i = (p : Ol p) ^ c • (1 : Matrix (Fin dW) (Fin dW) (Ol p)) ∧
    ∀ (k : ℕ) (Γ : Subgroup (GLq F Rank.r)) (h : Γ ≤ Γ₀) (WM : Γ →* Matrix (Fin dM) (Fin dM) (Ol p)) (γ : Γ) (ν : Ol p),
      IsLatticeOfSign ι sg τ a b eqM WM → (∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ w → u ≠ cP w →
        localComponentGL u (rationalToAdelicGL₅ F Rank.r γ.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (k * Module.finrank ℚ F)) →
      (ν : Ql p) = nDet p γ.1 ^ (if sg then (j : ℤ) else -(j : ℤ)) → ∀ i,
      (WM γ * I i - ν • (I i * W ⟨γ.1, h γ.2⟩)).map (algebraMap (Ol p) (Ok p k)) = 0 ∧
      (P i * WM γ - ν • (W ⟨γ.1, h γ.2⟩ * P i)).map (algebraMap (Ol p) (Ok p k)) = 0
def GenericWeightedShifting : Prop := ∀ [Rank] (d B : ℕ), ∃ N₁ C : ℕ, ∀ (iw : Prop) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (S : Finset (Pl E)) (J₀ : AutomorphicCohomology.LocalLevelFamily E), Fintype.card (AutomorphicRepresentationsGL.CP E) = d → MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo E → UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → ∀ J : AutomorphicCohomology.LocalLevelFamily E, AutomorphicCohomology.LevelShape p S S J →
  (∀ u ∉ UnitaryTraceFormula.ovP E p, J u = J₀ u) → ∀ (k : ℕ) (w w₀ : Pl E) (m : Pl E → ℕ) (lamc : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv E w₀))) (lam' : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J →* Multiplicative (ZMod (p ^ k))),
  0 < k → w ∈ UnitaryTraceFormula.ovP E p → w₀ ∈ UnitaryTraceFormula.ovP E p → w₀ ≠ w → w₀ ≠ cP w → AutomorphicCohomology.IsCuspidalType (w := w₀) (n := Rank.r) p k (m w₀) (J w₀) lamc X →
  J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) → m (cP w₀) ≤ m w₀ → J w = unitaryLocalLevel iw w → J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) →
  (∀ u ∈ S, u ≠ w₀ → u ≠ cP w₀ → u ≠ w → u ≠ cP w → J u = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) (m u)) → (∀ u, m (cP u) = m u ∨ u = w₀ ∨ cP u = w₀) →
  (∀ u ∈ UnitaryTraceFormula.ovP E p, u ≠ w → u ≠ cP w → k * Module.finrank ℚ E ≤ m u) → (∀ γ h, lam' γ = lamc ⟨unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ E γ.1), h⟩) →
  ∃ (ΓM : Subgroup (GLq E Rank.r)) (m' : Pl E → ℕ), ΓM ≤ arithmeticGroupOfLevel Rank.r S (mixedCongruenceLevel iw Rank.r w m) ∧
    (ΓM.subgroupOf (arithmeticGroupOfLevel Rank.r S (mixedCongruenceLevel iw Rank.r w m))).Normal ∧ arithmeticGroupOfLevel Rank.r S (mixedCongruenceLevel iw Rank.r w m') ≤ ΓM ∧
    (∀ u, m u ≤ m' u) ∧ (∀ u ∉ UnitaryTraceFormula.ovP E p, m' u = m u) ∧
    (∀ m₁ : Pl E → ℕ, 1 ≤ m₁ w₀ → 1 ≤ m₁ (cP w₀) → ∀ g ∈ arithmeticGroupOfLevel Rank.r S (mixedCongruenceLevel iw Rank.r w m₁), ∀ γ ∈ ΓM, g * γ * g⁻¹ ∈ ΓM) ∧
    ∀ (r δ dM : ℕ) (τ : Fin r → (E →+* ℂ)) (e : Fin r → (Fv E w →+* Ql p)) (a b : Fin r → ℕ) (eqU : TensorPowerIndex r a b ≃ Fin δ)
      (eqM : TM r a b ≃ Fin dM) (Wu : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J →* Matrix (Fin δ) (Fin δ) (Ol p))
      (ρA : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J) (Fin δ → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))) (sg : Prop)
      (WM : ΓM →* Matrix (Fin dM) (Fin dM) (Ol p)), Enum ι τ w → (∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) → (∀ i, a i ≤ B ∧ b i ≤ B) →
      (∀ γ, (Wu γ).map (algebraMap (Ol p) (Ql p)) = (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1))).reindex eqU eqU) →
      IsTensorCoefficientRep p k δ Wu lam' ρA → AutomorphicCohomology.IsPadicallyContinuous p ρA → IsLatticeOfSign ι sg τ a b eqM WM →
      ∀ (T : Type) [CommRing T] [Algebra (Ol p) T] (aU : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).Act T) (o : T → MonoidAlgebra (Ol p) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
      (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* GLa E Rank.r)
      (aM : (Level.triv (Ol p) (((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).K.comap (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype).map pr)).Act T) (g Q : T),
      IsSiegelProjection pr → AutomorphicCohomology.IsGen aU ℓ g → (∀ t, aU.op t - MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype (o t) ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).ideal) →
      (∀ t, aM.op t - MonoidAlgebra.mapDomain pr (o t) ∈
        (Level.triv (Ol p) (((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).K.comap (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype).map pr)).ideal) →
      (∀ Y : AutomorphicCohomology.coefficientCohomology aU ρA (AutomorphicCohomology.ιU S J) (AutomorphicCohomology.middleDegree E), Q • Y ∈ IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) (AutomorphicCohomology.coefficientCohomology aU ρA (AutomorphicCohomology.ιU S J) (AutomorphicCohomology.middleDegree E))) →
      ∀ q, IsDegreeReachedBySign sg (Rank.r ^ 2 * r) (AutomorphicCohomology.middleDegree E) q → ∀ x ∈ intW aM k WM q, (g ^ (2 * N₁) * Q * (p : T) ^ C) • x = 0
def TensEx : Prop := ∀ [Rank] (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (S : Finset (Pl E))
  (J : AutomorphicCohomology.LocalLevelFamily E) (k r δ : ℕ) (w : Pl E) (τ : Fin r → (E →+* ℂ)) (a b : Fin r → ℕ) (eqU : TensorPowerIndex r a b ≃ Fin δ)
  (lam' : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J →* Multiplicative (ZMod (p ^ k))), w ∈ UnitaryTraceFormula.ovP E p → w ∈ S → J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) → Enum ι τ w →
  (∃ m : ℕ, ∀ γ : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J, (∀ u ∈ UnitaryTraceFormula.ovP E p, unitaryLocalComponent u (rationalToAdelicUnitary₂ E γ.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) m) → lam' γ = 1) →
  ∃ (e : Fin r → (Fv E w →+* Ql p)) (Wu : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J →* Matrix (Fin δ) (Fin δ) (Ol p))
    (ρA : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J) (Fin δ → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))), (∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) ∧
    (∀ γ, (Wu γ).map (algebraMap (Ol p) (Ql p)) = (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1))).reindex eqU eqU) ∧
    IsTensorCoefficientRep p k δ Wu lam' ρA ∧ AutomorphicCohomology.IsPadicallyContinuous p ρA
def AllΓ (iw : Prop) {F : Fld} [NumberField F] [IsCMField F] (p n : ℕ) (a : Pl F)
    (Φ : Finset (Pl F) → ℕ → ℕ → (Pl F → ℕ) → Subgroup (GLq F n) → Prop) : Prop :=
  ∀ (S : Finset (Pl F)) (m₀ : Pl F → ℕ), (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ v, m₀ (cP v) = m₀ v) →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) →
    (∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → k * Module.finrank ℚ F ≤ m w) →
    ∃ (Γ : Subgroup (GLq F n)) (m' : Pl F → ℕ), Γ ≤ arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m) ∧ (Γ.subgroupOf (arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m))).Normal ∧
      arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m') ≤ Γ ∧ (∀ w, m w ≤ m' w) ∧ (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) ∧ Φ S ℓ k m Γ
def TensorLatticeShiftingUntwisted : Prop := ∀ [Rank] (B : ℕ), ∃ B' : ℕ, ∀ d : ℕ, ∃ N : ℕ, ∀ (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (a : Pl F) (r : ℕ) (τ : Fin r → (F →+* ℂ)), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ →
  UnitaryTraceFormula.IsLargeCMField F (2 * Rank.r) → a ∈ UnitaryTraceFormula.ovP F p → Enum ι τ a → 2 * r ≤ d → AllΓ iw p Rank.r a fun S ℓ k m Γ =>
    ∀ (A : (hyperspecialAwayLevel p Rank.r S).Act (HeckeRingGLAwayS p Rank.r S)) (ea eb : Fin r → ℕ), IsSphG p A → (∀ i, ea i ≤ B ∧ eb i ≤ B) →
    ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * Rank.r) S), (∀ i, IsCuspFormPointOfBoundedWeight ι iw B' a (x i)) ∧
      ∀ (sg : Prop) (dM : ℕ) (eqM : TM r ea eb ≃ Fin dM) (WM : Γ →* Matrix (Fin dM) (Fin dM) (Ol p)), IsLatticeOfSign ι sg τ ea eb eqM WM →
      ∀ q, IsDegreeReachedBySign sg (Rank.r ^ 2 * r) (Rank.r ^ 2 * d) q → ∀ t ∈ ((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ N).map (siegelSatake p Rank.r S 0),
        ∀ y ∈ intW A k WM q, t • y = 0
def InteriorAllDegreesAnyWeight (n : ℕ) : Prop := ∀ B j : ℕ, B + n ≤ j → ∃ B' : ℕ, ∀ (d : ℕ) (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ)
  [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (a : Pl F) (lam : (F →+* ℂ) → Fin n → ℤ) (Γ₀ : Subgroup (GLq F n)) (dW : ℕ)
  (W : Γ₀ →* Matrix (Fin dW) (Fin dW) (Ol p)), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) → a ∈ UnitaryTraceFormula.ovP F p →
  2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ d → (∀ τ i, |lam τ i| ≤ B) → IsWtAll ι lam Γ₀ W →
  ∃ N : ℕ, AllΓ iw p n a fun S ℓ k m Γ => ∀ (h : Γ ≤ Γ₀) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), IsSphG p A →
    ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S), (∀ i, IsCuspFormPointOfBoundedWeight ι iw B' a (x i)) ∧
      ∀ q, ∃ u : ℤ, (u = j ∨ u = -j) ∧ ∀ t ∈ ((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ N).map (siegelSatake p n S u),
        ∀ y ∈ intW A k (W.comp (Subgroup.inclusion h)) q, t • y = 0
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TensorLatticeShifting
def signedEmbeddingFactor {n : ℕ} (sg rv : Bool) (g : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  if rv then (if sg then g else (g⁻¹)ᵀ).submatrix Fin.rev Fin.rev else (if sg then g else (g⁻¹)ᵀ)
def fullT {F : Fld} [NumberField F] {n : ℕ} {κ : Type} [Fintype κ] (φ : κ → (F →+* ℂ)) (m : κ → ℕ) (sg : Bool)
    (rv : κ → Bool) (γ : GLq F n) : Matrix ((x : κ) → Fin (m x) → Fin n) ((x : κ) → Fin (m x) → Fin n) ℂ :=
  fun I J => ∏ x, AutomorphicCohomology.tens (m x) (signedEmbeddingFactor sg (rv x) (γ.val.map (φ x))) (I x) (J x)
def repMatrixInBasis {F : Fld} [NumberField F] {n dW : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρC : Representation ℂ (GLq F n) V) (e : V ≃ₗ[ℂ] (Fin dW → ℂ)) (γ : GLq F n) : Matrix (Fin dW) (Fin dW) ℂ :=
  LinearMap.toMatrix' ((e : V →ₗ[ℂ] (Fin dW → ℂ)) ∘ₗ ρC γ ∘ₗ (e.symm : (Fin dW → ℂ) →ₗ[ℂ] V))
def TwistedWeightDirectSummand : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n dW : ℕ) (lam : (F →+* ℂ) → Fin n → ℤ) (V : Type)
  [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq F n) V) (e : V ≃ₗ[ℂ] (Fin dW → ℂ)), AutomorphicCohomology.IsWt lam ρC →
  ∀ (sg : Bool) (j : ℤ) (κ : Type) [Fintype κ] [DecidableEq κ] (φ : κ ≃ (F →+* ℂ)) (m : κ → ℕ) (rv : κ → Bool),
  (∀ x t, 0 ≤ (if sg then lam (φ x) t + j else j - lam (φ x) t)) →
  (∀ x, (m x : ℤ) = ∑ t, (if sg then lam (φ x) t + j else j - lam (φ x) t)) →
  ∃ (I : Matrix ((x : κ) → Fin (m x) → Fin n) (Fin dW) ℂ) (P : Matrix (Fin dW) ((x : κ) → Fin (m x) → Fin n) ℂ),
    P * I = 1 ∧ ∀ γ : GLq F n,
      fullT φ m sg rv γ * I = (((Algebra.norm ℚ γ.val.det : ℚ) : ℂ) ^ (if sg then j else -j)) • (I * repMatrixInBasis ρC e γ) ∧
      P * fullT φ m sg rv γ = (((Algebra.norm ℚ γ.val.det : ℚ) : ℂ) ^ (if sg then j else -j)) • (repMatrixInBasis ρC e γ * P)
def Loc : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl F) (n r : ℕ)
  (τ : Fin r → (F →+* ℂ)), w ∈ UnitaryTraceFormula.ovP F p → cP w ≠ w → Enum ι τ w →
  (∀ i i', ¬ ∀ x, τ i' x = τ i (star x)) ∧
  ∀ σ : F →+* ℂ, σ ∉ Set.range τ → (∀ i, ¬ ∀ x, σ x = τ i (star x)) → ∀ (k : ℕ) (γ : GLq F n),
    (∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ w → u ≠ cP w → localComponentGL u (rationalToAdelicGL₅ F n γ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u n (k * Module.finrank ℚ F)) →
    ∀ a b, ∃ o : Ol p, ι.symm (σ (γ.val a b)) = (if a = b then 1 else 0) + (p : Ql p) ^ k * o
end TensorLatticeShifting
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace WeightLatticeStatements
open AlgebraicLatticeStatements (TM leviTensorRep)
open IwahoriLevelDatumStatements (mixedCongruenceLevel)
def WeightLatticeExists : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (S : Finset (Pl F)) (a : Pl F) (m : Pl F → ℕ) (r dM : ℕ) (τ : Fin r → (F →+* ℂ)) (ea eb : Fin r → ℕ) (eqM : TM r ea eb ≃ Fin dM)
  (sg : Prop) (Γ : Subgroup (GLq F Rank.r)), (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → a ∈ UnitaryTraceFormula.ovP F p → Enum ι τ a →
  Γ ≤ arithmeticGroupOfLevel Rank.r S (mixedCongruenceLevel iw Rank.r a m) → ∃ WM : Γ →* Matrix (Fin dM) (Fin dM) (Ol p), IsLatticeOfSign ι sg τ ea eb eqM WM
def TransW : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
  (a : Pl F) (m : Pl F → ℕ) (k j c nC dW dM : ℕ) (sg : Prop) (Γ : Subgroup (GLq F Rank.r))
  (W : Γ →* Matrix (Fin dW) (Fin dW) (Ol p)) (WM : Γ →* Matrix (Fin dM) (Fin dM) (Ol p))
  (P : Fin nC → Matrix (Fin dW) (Fin dM) (Ol p)) (I : Fin nC → Matrix (Fin dM) (Fin dW) (Ol p))
  (A : (hyperspecialAwayLevel p Rank.r S).Act (HeckeRingGLAwayS p Rank.r S)), (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → a ∈ UnitaryTraceFormula.ovP F p →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → k * Module.finrank ℚ F ≤ m w) → Γ ≤ arithmeticGroupOfLevel Rank.r S (mixedCongruenceLevel iw Rank.r a m) → IsSphG p A →
  ∑ i, P i * I i = (p : Ol p) ^ c • (1 : Matrix (Fin dW) (Fin dW) (Ol p)) →
  (∀ (γ : Γ) (ν : Ol p), (ν : Ql p) = nDet p γ.1 ^ (if sg then (j : ℤ) else -(j : ℤ)) → ∀ i,
    (WM γ * I i - ν • (I i * W γ)).map (algebraMap (Ol p) (Ok p k)) = 0 ∧
    (P i * WM γ - ν • (W γ * P i)).map (algebraMap (Ol p) (Ok p k)) = 0) →
  ∀ q, ∃ u : ℤ, (u = j ∨ u = -j) ∧ ∀ t : HeckeRingGLAwayS p Rank.r S, (∀ y ∈ intW A k WM q, t • y = 0) →
    ∀ y ∈ intW A k W q, ((p : HeckeRingGLAwayS p Rank.r S) ^ c * tw p Rank.r S u t) • y = 0
end WeightLatticeStatements
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelUnipotentCoordinates
open SiegelIwahoriStatements
def SiegelUnipotentCrossedHom : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq →
  (∀ u, m (cP u) = m u ∨ u = w₀ ∨ cP u = w₀) →
  ∀ (ΓM : Subgroup (GLq F Rank.r)) (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM), (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) →
  Function.Surjective π →
  ΓM ≤ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m u)) →
  ∃ (R Ra : ℕ) (hR : Ra < R) (ψ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin R → ZMod (p ^ k))
    (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (d : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)),
    R = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧ Ra = Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ w).card ∧
    (∀ g h, ψ (g * h) = ψ g + (A (π g)).mulVec (ψ h)) ∧
    (∀ x i j, (i.val < R - Ra ∨ j.val < R - Ra) → A x i j = if i = j then 1 else 0) ∧
    HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) (SiegelDataStatements.siegelUnipotentKernel S J prq) ψ ∧
    (∀ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, unitaryLocalComponent w (rationalToAdelicUnitary₂ F a.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (k * Module.finrank ℚ F) →
      ∀ i : Fin R, R - Ra ≤ i.val → ψ a i = 0) ∧
    (∀ γ, π (d⁻¹ * γ * d) = π γ) ∧
    (∀ γ i, ψ (d⁻¹ * γ * d) i = (if R - Ra ≤ i.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * ψ γ i) ∧
    (∃ x z : Fv F w, (∀ i j, (unitaryLocalComponent w (rationalToAdelicUnitary₂ F d.1)).val i j = if i = j then (if i.val < Rank.r then x else z) else 0) ∧
      ∀ e : Fv F w →+* Ql p, Continuous e → (∃ o : Ol p, e x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e z - 1 = (p : Ql p) ^ k * o)
def SiegelUnipotentGenerator : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq →
  ∃ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, (∃ h : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F a.1) ∈ J w₀, lam ⟨_, h⟩ = Multiplicative.ofAdd 1) ∧
    unitaryLocalComponent w (rationalToAdelicUnitary₂ F a.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (k * Module.finrank ℚ F)
end SiegelUnipotentCoordinates
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
open Matrix
noncomputable section
namespace WeightedShifting
namespace SiegelBlockStatements
open SiegelIwahoriStatements
def aB [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
    {J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u))} (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) :
    Matrix (Fin Rank.r) (Fin Rank.r) F := (UnitaryLift.mat γ.1).toBlocks₁₁
def uD [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
    {J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u))} (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) :
    Matrix (Fin Rank.r) (Fin Rank.r) F := (UnitaryLift.mat γ.1).toBlocks₁₂ * ((UnitaryLift.mat γ.1).toBlocks₁₁)ᴴ
def CoprimeMultipleMemPrimePowLattice {Mx : Type} [AddCommGroup Mx] (L : AddSubgroup Mx) (p k : ℕ) (Y : Mx) : Prop :=
  ∃ n : ℕ, n.Coprime p ∧ ∃ z ∈ L, n • Y = p ^ k • z
def IsChineseRemainderElement {F : Fld} [NumberField F] [IsCMField F] (p k : ℕ) (w : Pl F) (e : F) : Prop :=
  (∀ v : Pl F, v.valuation F e ≤ 1) ∧ star e = e ∧ ‖AdelicSymplecticBasics.toV w e - 1‖ ≤ ‖(p : Fv F w)‖ ^ k ∧
  ∀ v ∈ UnitaryTraceFormula.ovP F p, v ≠ w → v ≠ cP w → ‖AdelicSymplecticBasics.toV v e‖ ≤ ‖(p : Fv F v)‖ ^ k
def ChineseRemainderElementExists : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (w : Pl F),
  w ∈ UnitaryTraceFormula.ovP F p → cP w ≠ w → ∃ e : F, IsChineseRemainderElement p k w e
def LatticeHasIntegerBasis : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) (hy : SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq),
  Nonempty (Module.Basis (Fin (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F))) ℤ (SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational))
def UnipotentCoordinatePIntegral : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) (hy : SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq),
  ∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), ∃ n : ℕ, n.Coprime p ∧ n • uD γ ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational
def LatticeChineseRemainderStable : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) (hy : SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq),
  ∀ e : F, IsChineseRemainderElement p k w e → ∀ Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational, e • Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational
def LeviActsTriviallyModPrimePow : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) (hy : SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq), (∀ u, m (cP u) = m u ∨ u = w₀ ∨ cP u = w₀) →
  ∀ e : F, IsChineseRemainderElement p k w e → ∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), ∀ Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational,
    CoprimeMultipleMemPrimePowLattice (SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) p k ((1 - e) • (aB γ * Y * (aB γ)ᴴ - Y))
def KernelLocalPartVanishesModPrimePow : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) (hy : SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq),
  ∀ e : F, IsChineseRemainderElement p k w e → ∀ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, unitaryLocalComponent w (rationalToAdelicUnitary₂ F a.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (k * Module.finrank ℚ F) →
    CoprimeMultipleMemPrimePowLattice (SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) p k (e • UnipotentBlockInjective.blk a)
def RkW : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) (hy : SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq),
  ∀ e : F, IsChineseRemainderElement p k w e → ∀ b : Module.Basis (Fin (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F))) ℤ (SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational),
    ∃ P P' : Matrix (Fin (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F))) (Fin (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F))) (ZMod (p ^ k)), P * P' = 1 ∧ P' * P = 1 ∧
      ∀ Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational, P *ᵥ LatticeCoordinates.integralCoordinatesModPow (SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) b p k (e • Y) =
        fun i => if Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) - Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ w).card ≤ i.val then (P *ᵥ LatticeCoordinates.integralCoordinatesModPow (SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) b p k Y) i else 0
def CentralElementScaling : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) (hy : SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq), (∀ u, m (cP u) = m u ∨ u = w₀ ∨ cP u = w₀) →
  ∀ e : F, IsChineseRemainderElement p k w e → ∃ (d : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (c : F), (∀ γ, aB (d⁻¹ * γ * d) = aB γ) ∧
    (∀ γ, uD (d⁻¹ * γ * d) = c • uD γ) ∧ (∀ Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational, ∃ n : ℕ, n.Coprime p ∧ n • (c • Y) ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) ∧
    (∀ Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational, CoprimeMultipleMemPrimePowLattice (SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) p k ((1 - e) • (c • Y - Y))) ∧
    (∀ Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational, CoprimeMultipleMemPrimePowLattice (SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) p k (e • (((1 + p : F) * c) • Y - Y))) ∧
    (∃ x z : Fv F w, (∀ i j, (unitaryLocalComponent w (rationalToAdelicUnitary₂ F d.1)).val i j = if i = j then (if i.val < Rank.r then x else z) else 0) ∧
      ∀ e : Fv F w →+* Ql p, Continuous e → (∃ o : Ol p, e x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e z - 1 = (p : Ql p) ^ k * o)
def EmbeddingsOverPlaceLtComplexPlaces : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w w₀ : Pl F),
  w ∈ UnitaryTraceFormula.ovP F p → w₀ ∈ UnitaryTraceFormula.ovP F p → w₀ ≠ w → w₀ ≠ cP w → cP w ≠ w →
  Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ w).card < Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F)
end SiegelBlockStatements
end WeightedShifting
end
end
section
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelProjectionEmbeddingCount

theorem inv_exists (p : ℕ) [Fact p.Prime] : ∃ uI : Ol p, uI * (1 + (p : Ol p)) = 1 := by
  have h : ¬ p ∣ 1 + p := by
    intro h
    have := (Nat.dvd_add_right (dvd_refl p)).mp (by rwa [add_comm] at h)
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp this)
  obtain ⟨u, hu⟩ := PrimeUnitDivisibility.nat_unit p (1 + p) h
  refine ⟨((u⁻¹ : (Ol p)ˣ) : Ol p), ?_⟩
  have e : ((1 + p : ℕ) : Ol p) = 1 + (p : Ol p) := by push_cast; ring
  rw [← e, ← hu]; simp

theorem nat_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) : ((n : ℕ) : Ol p) ∣ (p : Ol p) ^ n := by
  obtain ⟨e, m, hm, hM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).ne_one
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hle : p ^ e ≤ n := by
    rw [hM]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hm))
  have he : e ≤ n := by
    have h1 : e < p ^ e := Nat.lt_pow_self (by omega)
    omega
  have e1 : ((n : ℕ) : Ol p) = (p : Ol p) ^ e * (m : Ol p) := by rw [hM]; push_cast; ring
  have e2 : (p : Ol p) ^ n = (p : Ol p) ^ e * (p : Ol p) ^ (n - e) := by rw [← pow_add]; congr 1; omega
  rw [e1, e2]
  exact mul_dvd_mul_left _ ((PrimeUnitDivisibility.nat_unit p m hm).dvd)

theorem tLoss_dvd (p : ℕ) [Fact p.Prime] (uI : Ol p) (huI : uI * (1 + (p : Ol p)) = 1) (n : ℕ) :
    tLoss uI n ∣ (p : Ol p) ^ (2 * n * n) := by
  unfold tLoss
  have hall : ∀ a ∈ Finset.Icc 1 n, (1 - uI ^ a) ∣ (p : Ol p) ^ (2 * n) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have h := PrimeUnitDivisibility.factor_dvd p uI 1 huI isUnit_one a ha.1
    rw [one_mul] at h
    exact h.trans (pow_dvd_pow _ (by omega))
  have hp := Finset.prod_dvd_prod_of_dvd _ _ hall
  rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul] at hp
  exact hp

theorem const_dvd (d B r₀ : ℕ) : ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (uI : Ol p), uI * (1 + (p : Ol p)) = 1 →
    ∀ R s Ra e : ℕ, R = r₀ ^ 2 * d → Ra ≤ R → s ≤ 2 * d * B → e ≤ 2 * R + 1 →
    (2 * (R.factorial : Ol p) ^ e * tLoss uI (s + Ra) ^ (s * 2 ^ R)) ∣ (p : Ol p) ^ C := by
  refine ⟨2 + (r₀ ^ 2 * d).factorial * (2 * (r₀ ^ 2 * d) + 1) +
    2 * (2 * d * B + r₀ ^ 2 * d) * (2 * d * B + r₀ ^ 2 * d) * ((2 * d * B + r₀ ^ 2 * d) * 2 ^ (r₀ ^ 2 * d)), ?_⟩
  intro p _ uI huI R s Ra e hR hRa hs he
  subst hR
  have h2 : (2 : Ol p) ∣ (p : Ol p) ^ 2 := by
    have := nat_dvd p 2 (by norm_num); exact_mod_cast this
  have hf : ((r₀ ^ 2 * d).factorial : Ol p) ^ e ∣ (p : Ol p) ^ ((r₀ ^ 2 * d).factorial * (2 * (r₀ ^ 2 * d) + 1)) := by
    have h1 := pow_dvd_pow_of_dvd (nat_dvd p (r₀ ^ 2 * d).factorial (Nat.factorial_ne_zero _)) e
    rw [← pow_mul] at h1
    exact h1.trans (pow_dvd_pow _ (Nat.mul_le_mul_left _ he))
  have ht : tLoss uI (s + Ra) ^ (s * 2 ^ (r₀ ^ 2 * d)) ∣ (p : Ol p) ^ (2 * (2 * d * B + r₀ ^ 2 * d) *
      (2 * d * B + r₀ ^ 2 * d) * ((2 * d * B + r₀ ^ 2 * d) * 2 ^ (r₀ ^ 2 * d))) := by
    have h1 := pow_dvd_pow_of_dvd (tLoss_dvd p uI huI (s + Ra)) (s * 2 ^ (r₀ ^ 2 * d))
    rw [← pow_mul] at h1
    refine h1.trans (pow_dvd_pow _ ?_)
    have a1 : s + Ra ≤ 2 * d * B + r₀ ^ 2 * d := by omega
    have a2 : s ≤ 2 * d * B + r₀ ^ 2 * d := by omega
    gcongr
  have hall := mul_dvd_mul (mul_dvd_mul h2 hf) ht
  rw [← pow_add, ← pow_add] at hall
  exact hall

section more
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (siegel)
open scoped Classical
theorem isSiegelProjection_unique [Rank] {A : Type} [CommRing A] [StarRing A] (pr pr' : siegel A →* GL (Fin Rank.r) A)
    (h : IsSiegelProjection pr) (h' : IsSiegelProjection pr') : pr = pr' :=
  MonoidHom.ext fun g => Units.ext (Matrix.ext fun i j => by rw [h g i j, h' g i j])
theorem enum_card {F : CharactersWithLocalConditions.Fld} [NumberField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {r : ℕ}
    (τ : Fin r → (F →+* ℂ)) (w : Pl F) (h : Enum ι τ w) : (Finset.univ.filter fun σ => OvA ι σ w).card = r := by
  have e : (Finset.univ.filter fun σ => OvA ι σ w) = Finset.univ.image τ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [h.2 σ]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi⟩⟩
  rw [e, Finset.card_image_of_injective _ h.1, Finset.card_univ, Fintype.card_fin]
end more
end SiegelProjectionEmbeddingCount
end WeightedShifting
end
end
section
open NumberField
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace WeightedShifting
namespace NormDeterminantTwist
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]

theorem nDet_mul (p : ℕ) [Fact p.Prime] {n : ℕ} (g h : GLq F n) : nDet p (g * h) = nDet p g * nDet p h := by
  unfold nDet
  rw [Units.val_mul, Matrix.det_mul, map_mul, Rat.cast_mul]

theorem nDet_one (p : ℕ) [Fact p.Prime] {n : ℕ} : nDet p (1 : GLq F n) = 1 := by
  unfold nDet
  rw [Units.val_one, Matrix.det_one, map_one, Rat.cast_one]

theorem algebraMap_modP_prime_pow_eq_zero (p k : ℕ) [Fact p.Prime] : algebraMap (Ol p) (quotientByPow (Ol p) p k) ((p : Ol p) ^ k) = 0 := by
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem twist (p k : ℕ) [Fact p.Prime] (ΓM : Subgroup (GLq F Rank.r)) (R : ℕ)
    (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k)))
    (hA : ∀ x : ΓM, ∃ o : Ol p, nDet p x.1 ^ Rank.r - (((A x).det.val : ℕ) : Ql p) = (p : Ql p) ^ k * o)
    (dM : ℕ) (WM : ΓM →* Matrix (Fin dM) (Fin dM) (Ol p)) :
    ∃ WM' : ΓM →* Matrix (Fin dM) (Fin dM) (Ol p),
      (∀ γ, (WM' γ).map (algebraMap (Ol p) (Ql p)) = nDet p γ.1 ^ Rank.r • (WM γ).map (algebraMap (Ol p) (Ql p))) ∧
      ∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v := by
  choose o ho using hA
  let c : ΓM → Ol p := fun x => (((A x).det.val : ℕ) : Ol p) + (p : Ol p) ^ k * o x
  have hc : ∀ x, ((c x : Ol p) : Ql p) = nDet p x.1 ^ Rank.r := by
    intro x
    have := ho x
    show ((((A x).det.val : ℕ) : Ol p) : Ql p) + ((p : Ol p) : Ql p) ^ k * ((o x : Ol p) : Ql p) = _
    push_cast
    linear_combination -this
  have hinj : ∀ a b : Ol p, (a : Ql p) = (b : Ql p) → a = b := fun a b h => Subtype.ext h
  have c1 : c 1 = 1 := hinj _ _ (by rw [hc]; simp [nDet_one])
  have cm : ∀ x y, c (x * y) = c x * c y := fun x y => hinj _ _ (by
    rw [hc]; push_cast; rw [hc, hc, nDet_mul, mul_pow])
  let WM' : ΓM →* Matrix (Fin dM) (Fin dM) (Ol p) :=
    { toFun := fun x => c x • WM x
      map_one' := by rw [c1, map_one, one_smul]
      map_mul' := fun x y => by
        rw [cm, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
  refine ⟨WM', fun γ => ?_, fun x v => ?_⟩
  · show (c γ • WM γ).map (algebraMap (Ol p) (Ql p)) = _
    rw [← hc]
    ext i j
    simp [Matrix.map_apply]
  · have hf : algebraMap (Ol p) (quotientByPow (Ol p) p k) (c x) = (((A x).det.val : ℕ) : quotientByPow (Ol p) p k) := by
      show algebraMap (Ol p) (quotientByPow (Ol p) p k) ((((A x).det.val : ℕ) : Ol p) + (p : Ol p) ^ k * o x) = _
      rw [map_add, map_mul, algebraMap_modP_prime_pow_eq_zero, zero_mul, add_zero, map_natCast]
    funext i
    show ((c x • WM x).map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) *ᵥ v) i =
      (A x).det.val • (((WM x).map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) *ᵥ v) i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hf,
      nsmul_eq_mul, Finset.mul_sum, mul_assoc]
theorem smul_inv_reindex {K ι κ : Type} [Field K] (c : K) (hc : c ≠ 0) (N : Matrix ι ι K) (e : ι ≃ κ) :
    c • (c⁻¹ • N).reindex e e = N.reindex e e := by
  ext i j
  rw [Matrix.smul_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
end NormDeterminantTwist
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LevelLocalComponents
open CongruenceEntryComparison IwahoriBlockCriteria LeviBlockLevel
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem at_off {iw : Prop} {S : Finset (Pl F)} {w : Pl F} {M : Pl F → ℕ} {g : GLq F Rank.r}
    (hg : g ∈ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (M u)))
    {u : Pl F} (hu : u ∈ S) (a : u ≠ w) (b : u ≠ cP w) : localComponentGL u (rationalToAdelicGL₅ F Rank.r g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (M u) := by
  have := mem_rationalCongruenceSubgroup_iff.1 hg u hu; rwa [if_neg (not_or.2 ⟨a, b⟩)] at this
theorem at_w {iw : Prop} {S : Finset (Pl F)} {w : Pl F} {M : Pl F → ℕ} {g : GLq F Rank.r}
    (hg : g ∈ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (M u)))
    (hu : w ∈ S) : localComponentGL w (rationalToAdelicGL₅ F Rank.r g) ∈ iwahoriOrHyperspecialLevel₂ iw Rank.r w := by
  have := mem_rationalCongruenceSubgroup_iff.1 hg w hu; rwa [if_pos (Or.inl rfl)] at this
theorem ratGL_mem_iwahoriOrHyperspecialLevel_conj {iw : Prop} {S : Finset (Pl F)} {w : Pl F} {M : Pl F → ℕ} {g : GLq F Rank.r}
    (hg : g ∈ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (M u)))
    (hu : cP w ∈ S) : localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r g) ∈ iwahoriOrHyperspecialLevel₂ iw Rank.r (cP w) := by
  have := mem_rationalCongruenceSubgroup_iff.1 hg _ hu; rwa [if_pos (Or.inr rfl)] at this
theorem ratGL_mem_km_zero {iw : Prop} {S : Finset (Pl F)} {w : Pl F} {M : Pl F → ℕ} {g : GLq F Rank.r}
    (hg : g ∈ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (M u)))
    {u : Pl F} (hu : u ∈ S) : localComponentGL u (rationalToAdelicGL₅ F Rank.r g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r 0 := by
  by_cases a : u = w
  · subst a; exact mem_level_zero_of_mem_iwahoriOrHyperspecial (at_w hg hu)
  by_cases b : u = cP w
  · subst b; exact mem_level_zero_of_mem_iwahoriOrHyperspecial (ratGL_mem_iwahoriOrHyperspecialLevel_conj hg hu)
  exact lvl (at_off hg hu a b) (Nat.zero_le _)
end LevelLocalComponents
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LeviProjectionNorm
open CongruenceEntryComparison IwahoriBlockCriteria LeviBlockLevel LevelLocalComponents
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem norm_leviProj (iw : Prop) {p k : ℕ} [Fact p.Prime] (S : Finset (Pl F)) (w w₀ : Pl F) (r₀ : ℕ)
    (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
    (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))) (prq : siegel F →* GLq F Rank.r)
    (m m₁ : Pl F → ℕ) (hp : IsSiegelProjection prq) (hspl : ∀ u ∈ S, cP u ≠ u ∧ cP u ∈ S) (wS : w ∈ S) (w0S : w₀ ∈ S)
    (ne1 : w₀ ≠ w) (ne2 : w₀ ≠ cP w) (hfsp : AutomorphicCohomology.IsCuspidalType (w := w₀) (n := Rank.r) p k r₀ (J w₀) lam X)
    (htop : J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r))) (hjw : J w = unitaryLocalLevel iw w)
    (hjwc : J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)))
    (hkmo : ∀ u ∈ S, u ≠ w₀ → u ≠ cP w₀ → u ≠ w → u ≠ cP w → J u = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) (m u))
    (m0 : 1 ≤ m₁ w₀) (m1 : 1 ≤ m₁ (cP w₀)) (g : GLq F Rank.r)
    (hg' : g ∈ arithmeticGroupOfLevel Rank.r S (IwahoriLevelDatumStatements.mixedCongruenceLevel iw Rank.r w m₁)) (δ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) :
    ∃ δ' : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), prq ⟨δ'.1, δ'.2.2⟩ = g * prq ⟨δ.1, δ.2.2⟩ * g⁻¹ := by
  have hg : g ∈ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m₁ u)) := hg'
  have cwS : cP w ∈ S := (hspl w wS).2
  have cw0S : cP w₀ ∈ S := (hspl w₀ w0S).2
  have c1 : cP w₀ ≠ w := fun e => ne2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])
  have c2 : cP w₀ ≠ cP w := fun e => ne1 (by have := congrArg cP e; rwa [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this)
  have ha := leviEmbedding_mem_siegel g
  have hd : UnitaryLift.mH (n := Rank.r) g * δ.1 * (UnitaryLift.mH (n := Rank.r) g)⁻¹ ∈ unitaryCongruenceSubgroup S J ⊓ siegel F := by
    refine ⟨mem_unitaryLevelSubgroup_iff.2 fun u hu => ?_, (siegel F).mul_mem ((siegel F).mul_mem ha δ.2.2) ((siegel F).inv_mem ha)⟩
    have hx := (mem_unitaryLevelSubgroup_iff.1 δ.2.1) u hu
    have hcu := (hspl u hu).2
    have hk := mem_integralGLSubgroup_of_mem_level (leviEmbedding_mem_principalCongruence u g (ratGL_mem_km_zero hg hu) (ratGL_mem_km_zero hg hcu) le_rfl le_rfl)
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
    by_cases ew : u = w
    · rw [ew] at hx ⊢; rw [hjw] at hx ⊢
      have hm := diag_lev iw w g (at_w hg wS) (ratGL_mem_iwahoriOrHyperspecialLevel_conj hg cwS)
      exact mul_mem (mul_mem hm hx) (inv_mem hm)
    by_cases ecw : u = cP w
    · rw [ecw] at hx hk ⊢; rw [hjwc] at hx ⊢
      exact mul_mem (mul_mem hk hx) (inv_mem hk)
    by_cases e0 : u = w₀
    · rw [e0] at hx ⊢
      exact hfsp.norm _ (leviEmbedding_mem_principalCongruence w₀ g (at_off hg w0S ne1 ne2) (at_off hg cw0S c1 c2) m0 m1) _ hx
    by_cases e1 : u = cP w₀
    · rw [e1] at hx hk ⊢; rw [htop] at hx ⊢
      exact mul_mem (mul_mem hk hx) (inv_mem hk)
    · rw [hkmo u hu e0 e1 ew ecw] at hx ⊢
      exact conj_mem_principalCongruence₂ hk hx
  refine ⟨⟨_, hd⟩, ?_⟩
  show prq ⟨_, hd.2⟩ = g * prq ⟨δ.1, δ.2.2⟩ * g⁻¹
  have e : (⟨_, hd.2⟩ : siegel F) = ⟨_, ha⟩ * ⟨δ.1, δ.2.2⟩ * (⟨_, ha⟩ : siegel F)⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv, siegelProjection_leviEmbedding prq hp g]
end LeviProjectionNorm
end WeightedShifting
end
end
section
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical Matrix
noncomputable section
namespace WeightedShifting
namespace NormDeterminantNonzero
theorem unitaryLocalLevel_le_maximalCompact [Rank] {F : Fld} [NumberField F] [IsCMField F] (iw : Prop) (w : Pl F) :
    unitaryLocalLevel iw w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  unfold unitaryLocalLevel; split_ifs
  · exact PolarisedDeformation.kb.iwahori_le_integralGL₃ w
  · exact le_rfl
theorem nDet_ne {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] {n : ℕ} (g : GLq F n) : nDet p g ≠ 0 := by
  unfold nDet
  rw [Rat.cast_ne_zero]
  exact (Algebra.norm_ne_zero_iff).2 (Matrix.isUnits_det_units g).ne_zero
end NormDeterminantNonzero
set_option maxHeartbeats 4000000 in
theorem genericWeightedShifting_of (hDP : InteriorDegreeShiftSubmodule) (hDM : InteriorDegreeShiftQuotient) (hSD : SiegDatW) (hVT : TensorLatticeExtremeSubAndQuotient) (hDA : UnipotentRadicalActionDeterminant) (hV : ∀ [Rank], AutomorphicCohomology.LatticeCoefficientVanishingStatement)
    (hHs : SiegelDatumStatements.HsG) : GenericWeightedShifting := by
  intro _ d B
  obtain ⟨N₁, hN⟩ := hV d
  obtain ⟨C, hC⟩ := SiegelProjectionEmbeddingCount.const_dvd d B Rank.r
  refine ⟨N₁, C, ?_⟩
  intro iw E _ _ p _ ι S J₀ hd hIQ hBs
  obtain ⟨bad, hbad⟩ := hN E p S J₀ hd hIQ hBs
  refine ⟨bad, ?_⟩
  intro ℓ hℓ hnb hsp J hShp hJ k w w₀ m lamc X lam' hk hw hw₀ hne1 hne2 hFS hJc hmc hJw hJcw hJS hsym hkm hlam
  have hVan := hbad ℓ hℓ hnb hsp S J hShp hJ
  obtain ⟨prq, hprq⟩ := siegelProjectionExists_holds E
  obtain ⟨pr₀, hpr₀⟩ := siegelProjectionExists_holds (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  have hunr : UnitaryLift.Unr E := hBs.1.1
  have hspl : ∀ u ∈ S, cP u ≠ u ∧ cP u ∈ S := fun u hu => hShp.split u hu
  obtain ⟨R, Ra, hRa, ιP, ΓM, π, y, A, dd, hR, hRae, hιP, hπ, hπs, hcrs, hblk, hy0, hpar, descentField1, hscl, hdd, hle, hnorm,
    m', hm'le, hm'eq, hcong⟩ :=
    hSD iw E p ι k S w w₀ m J lamc X pr₀ prq hk hunr hspl hShp.ov hw hw₀ hne1 hne2 hFS hsym hJc hmc hJw hJcw hJS hkm hpr₀ hprq
  have wS : w ∈ S := hShp.ov hw
  have w0S : w₀ ∈ S := hShp.ov hw₀
  refine ⟨ΓM, m', hle, ⟨fun a ha g => ?_⟩, hcong, hm'le, fun u hu => ?_, fun m₁ h0 h1 g hg γ hγ => ?_, ?_⟩
  · rw [Subgroup.mem_subgroupOf] at ha ⊢
    exact hnorm g.1 g.2 a.1 ha
  · exact hm'eq u (fun e => hu (by rw [e]; exact hw₀)) (fun e => hu (by rw [e]; exact (UnitarySimilitudeShimura.E.nat_mem_cPl w₀ p).2 hw₀))
  · obtain ⟨δ, hδ⟩ := hπs ⟨γ, hγ⟩
    obtain ⟨δ', hδ'⟩ := LeviProjectionNorm.norm_leviProj iw S w w₀ (m w₀) J lamc X prq m m₁ hprq hspl wS w0S hne1 hne2 hFS hJc hJw hJcw
      hJS h0 h1 g hg δ
    have e1 : (π δ').1 = g * γ * g⁻¹ := by
      rw [hπ, hδ', ← hπ δ, hδ]
    rw [← e1]; exact (π δ').2
  · intro r δ dM τ e a b eqU eqM Wu ρA sg WM hEn hEx hab hWu hVA hPad hPin T _ _ aU o pr aM g Q hpr hgen ho haM hQ q hq x hx
    obtain rfl : pr = pr₀ := SiegelProjectionEmbeddingCount.isSiegelProjection_unique pr pr₀ hpr hpr₀
    have := CoefficientRingFreeFinite.geometricSumRing_free p k
    have := CoefficientRingFreeFinite.geometricSumRing_finite p k
    have hv := hVan T (Fin δ → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) aU ρA g hgen hPad inferInstance inferInstance
    obtain ⟨YP, _, AP, mo, hmo, hext⟩ := hHs E S J ΓM π prq hprq hπ
    obtain ⟨uI, huI⟩ := SiegelProjectionEmbeddingCount.inv_exists p
    have hcard : (Finset.univ.filter fun σ => OvA ι σ w).card = r := SiegelProjectionEmbeddingCount.enum_card ι τ w hEn
    have hRr : R = Rank.r ^ 2 * d := by rw [hR, hd]
    have hRm : AutomorphicCohomology.middleDegree E = R := hR.symm
    have hRa' : Ra = Rank.r ^ 2 * r := by rw [hRae, hcard]
    have hrd : r ≤ d := by
      have h1 : Rank.r ^ 2 * r < Rank.r ^ 2 * d := by rw [← hRa', ← hRr]; exact hRa
      exact (Nat.lt_of_mul_lt_mul_left h1).le
    have hs : ∑ i, (a i + b i) ≤ 2 * d * B := by
      calc ∑ i, (a i + b i) ≤ ∑ _i : Fin r, (B + B) := Finset.sum_le_sum fun i _ => Nat.add_le_add (hab i).1 (hab i).2
        _ = r * (B + B) := by simp
        _ ≤ 2 * d * B := by nlinarith
    have hWD : SiegelCrossedHomData (SiegelDatumStatements.siegelArithmeticInclusion S J) π (AutomorphicCohomology.ιU S J) ιP ((rationalToAdelicGL₅ E Rank.r).comp ΓM.subtype) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype pr
        (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).K aU o aM p k Ra y A lam' dd uI := by
      refine ⟨Fact.out, hk, CoefficientRingFreeFinite.natCast_prime_ne_zero_integers p, ⟨Subgroup.inclusion_injective _, Subtype.val_injective⟩, fun γ => hιP γ, ho, haM,
        hcrs, hblk, ?_, hRa, fun γ => ?_, descentField1, hscl, huI⟩
      · rw [InteriorLevelAction.unitaryLevel_eq_of_hyperspecial_outside hShp.off]; exact hpar
      · obtain ⟨h, e⟩ := hy0 γ
        rw [e, hlam (SiegelDatumStatements.siegelArithmeticInclusion S J γ) h]; rfl
    have hS : ∀ z ∈ IntegralDuality.InteriorCohomology AP (Rep.res (SiegelDatumStatements.siegelArithmeticInclusion S J) (AutomorphicCohomology.coefficientModule aU ρA (AutomorphicCohomology.ιU S J))) (AutomorphicCohomology.middleDegree E),
        ∃ Y : AutomorphicCohomology.coefficientCohomology aU ρA (AutomorphicCohomology.ιU S J) (AutomorphicCohomology.middleDegree E), g ^ N₁ • z = groupCohomology.map (SiegelDatumStatements.siegelArithmeticInclusion S J) (𝟙 _) (AutomorphicCohomology.middleDegree E) Y :=
      hext (Ol p) T _ aU ρA (g ^ N₁) (fun x => hv.2.2 _ (Nat.lt_succ_self _) x)
    have hL : ∀ Y : AutomorphicCohomology.coefficientCohomology aU ρA (AutomorphicCohomology.ιU S J) (AutomorphicCohomology.middleDegree E), (g ^ N₁ * Q) • Y = 0 := fun Y => by
      rw [mul_smul]; exact hv.2.1 _ (hQ Y)
    have hfin : ∀ c : Ol p, c ∣ (p : Ol p) ^ C → (algebraMap (Ol p) T c * (g ^ N₁ * g ^ N₁ * Q)) • x = 0 →
        (g ^ (2 * N₁) * Q * (p : T) ^ C) • x = 0 := by
      rintro c ⟨t, ht⟩ h0
      have e2 : g ^ (2 * N₁) * Q * (p : T) ^ C =
          algebraMap (Ol p) T t * (algebraMap (Ol p) T c * (g ^ N₁ * g ^ N₁ * Q)) := by
        have e3 : (p : T) ^ C = algebraMap (Ol p) T ((p : Ol p) ^ C) := by simp
        rw [e3, ht, map_mul]; ring
      rw [e2, mul_smul, h0, smul_zero]
    have hKw : ∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel E), unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := fun γ => by
      have h1 := (CongruenceEntryComparison.mem_unitaryLevelSubgroup_iff.1 γ.2.1) w wS
      rw [hJw] at h1; exact NormDeterminantNonzero.unitaryLocalLevel_le_maximalCompact iw w h1
    obtain ⟨xd, zd, hdg, hdv⟩ := hdd
    have hVT' := hVT E p ι k w (unitaryCongruenceSubgroup S J ⊓ siegel E) inf_le_right ΓM π prq dd uI r δ dM τ e a b eqU eqM
      (Wu.comp (SiegelDatumStatements.siegelArithmeticInclusion S J)) hw hprq (fun γ => hπ γ) huI hKw hEx ⟨xd, zd, hdg, fun i => hdv (e i) (hEx i).1⟩
      (fun γ => hWu _)
    by_cases hsg : sg
    · have hWM : ∀ γ : ΓM, (WM γ).map (algebraMap (Ol p) (Ql p)) = (AlgebraicLatticeStatements.leviTensorRep ι τ a b γ.1).reindex eqM eqM := fun γ => by
        rw [hPin γ, if_pos hsg]
      obtain ⟨ι₀, e₀, Fl, h1, h2, h3, h4, h5, h6⟩ := hVT'.1 WM hWM
      have hDeg : Rank.r ^ 2 * r ≤ q ∧ q < AutomorphicCohomology.middleDegree E := by
        have h7 := hq; unfold IsDegreeReachedBySign at h7; rwa [if_pos hsg] at h7
      rw [← hRa'] at hDeg
      have key := hDP (Ol p) T (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J) _ ΓM (UUa E) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (GLa E Rank.r) YP _ (SiegelDatumStatements.siegelArithmeticInclusion S J) π
        (AutomorphicCohomology.ιU S J) ιP ((rationalToAdelicGL₅ E Rank.r).comp ΓM.subtype) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype pr (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).K aU o aM p k R Ra
        (AutomorphicCohomology.middleDegree E) δ y A lam' dd uI Wu ρA AP _ mo (g ^ N₁) (g ^ N₁) Q hWD hVA hmo hS hL dM (∑ i, (a i + b i)) WM ι₀ e₀ Fl
        h1 h2 h3 h4 h5 h6 q (by omega) hDeg.2 x hx
      exact hfin _ (hC p uI huI R _ Ra _ hRr (by omega) hs (by omega)) key
    · have hDeg : q + Rank.r ^ 2 * r < AutomorphicCohomology.middleDegree E := by
        have h7 := hq; unfold IsDegreeReachedBySign at h7; rwa [if_neg hsg] at h7
      rw [← hRa'] at hDeg
      have hAx : ∀ x0 : ΓM, ∃ o : Ol p, nDet p x0.1 ^ Rank.r - (((A x0).det.val : ℕ) : Ql p) = (p : Ql p) ^ k * o := by
        intro x0
        obtain ⟨γ, rfl⟩ := hπs x0
        exact hDA E p k R (unitaryCongruenceSubgroup S J ⊓ siegel E) inf_le_right ΓM π prq y A hk hprq (fun γ => hπ γ) hR hcrs hpar.hasLatticeOfIndexPrimeTo₂ γ
      obtain ⟨WM', hWM'1, hWM'2⟩ := NormDeterminantTwist.twist p k ΓM R A hAx dM WM
      have hWM' : ∀ γ : ΓM, (WM' γ).map (algebraMap (Ol p) (Ql p)) = (leviActionExtremeQuotient ι τ a b γ.1).reindex eqM eqM := fun γ => by
        rw [hWM'1, hPin γ, if_neg hsg]
        exact NormDeterminantTwist.smul_inv_reindex _ (pow_ne_zero _ (NormDeterminantNonzero.nDet_ne p γ.1)) _ _
      obtain ⟨κ, e₀, Fl, h1, h2, h3, h4, h5, h6⟩ := hVT'.2 WM' hWM'
      have key := hDM (Ol p) T (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J) _ ΓM (UUa E) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (GLa E Rank.r) YP _ (SiegelDatumStatements.siegelArithmeticInclusion S J) π
        (AutomorphicCohomology.ιU S J) ιP ((rationalToAdelicGL₅ E Rank.r).comp ΓM.subtype) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).subtype pr (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).K aU o aM p k R Ra
        (AutomorphicCohomology.middleDegree E) δ y A lam' dd uI Wu ρA AP _ mo (g ^ N₁) (g ^ N₁) Q hWD hVA hmo hS hL dM (∑ i, (a i + b i)) WM WM' κ e₀ Fl
        h1 h2 h3 h4 h5 h6 hWM'2 q (by omega) hDeg x hx
      exact hfin _ (hC p uI huI R _ Ra 2 hRr (by omega) hs (by omega)) key
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (unitaryLocalComponent rationalToAdelicUnitary₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.TensorRepresentationMatrix
variable {G X Y : Type} [Group G] {R : Type} [CommRing R]
def eL {M : Type} [AddCommGroup M] [Module R M] (e : X ≃ Y) : (Y → M) ≃ₗ[R] (X → M) := LinearEquiv.funCongrLeft R M e
def reindexedRep {M : Type} [AddCommGroup M] [Module R M] (e : X ≃ Y) (ρ : Representation R G (Y → M)) : Representation R G (X → M) where
  toFun γ := (eL e).toLinearMap ∘ₗ ρ γ ∘ₗ (eL e).symm.toLinearMap
  map_one' := by ext; simp
  map_mul' g h := by ext; simp
theorem reindexedRep_apply {M : Type} [AddCommGroup M] [Module R M] (e : X ≃ Y) (ρ : Representation R G (Y → M)) (γ : G) (x : X → M) (i : X) :
    reindexedRep e ρ γ x i = ρ γ (x ∘ e.symm) (e i) := rfl
def reindexedMatrixHom [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (W : G →* Matrix Y Y R) : G →* Matrix X X R :=
  (Matrix.reindexAlgEquiv R R e.symm).toMonoidHom.comp W
theorem reindexedMatrixHom_apply [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (W : G →* Matrix Y Y R) (γ : G) (i j : X) :
    reindexedMatrixHom e W γ i j = W γ (e i) (e j) := rfl
section dec
variable [Rank] {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}
theorem decN_of_reindexedRep {S₀ S : Finset (Pl E)} {J : AutomorphicCohomology.LocalLevelFamily E} {M : Type} [AddCommGroup M] [Module (Ol p) M] {X Y : Type}
    (e : X ≃ Y) (ρ : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (Y → M)) {I : Type} [Fintype I] {l : I → AutomorphicCohomology.UnitaryWeight E}
    {L : I → ArithmeticGroupCohomology.Level ℂ (IwahoriModel.VH.UUa E)} {u : ∀ i, (X → M) →ₛₗ[AutomorphicCohomology.toC ι] ((∀ c, Fin ((l i).d c)) → ℂ)}
    (h : AutomorphicCohomology.SupercuspidalTypeDecomposition ι S (reindexedRep e ρ) I l L u) :
    AutomorphicCohomology.SupercuspidalTypeDecomposition ι S ρ I l L (fun i => (u i).comp (eL (R := Ol p) (M := M) e).toLinearMap) := by
  refine ⟨h.K, h.lev, h.off, fun i γ k hk v => ?_, fun m b => ?_⟩
  · have := h.eqv i γ k hk (eL (R := Ol p) (M := M) e v)
    simpa [reindexedRep] using this
  · have := h.bc m (b.map (eL (R := Ol p) (M := M) e))
    simpa using this
end dec
section formula
variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] {R : Type} [CommRing R]
theorem reindexedRep_eq_root_pow_mul_sum {p k δ : ℕ} (e : X ≃ Fin δ) (W : G →* Matrix (Fin δ) (Fin δ) R) (lam : G →* Multiplicative (ZMod (p ^ k)))
    (ρ : Representation R G (Fin δ → ArithmeticGroupCohomology.GeometricSumRing R (p ^ k))) (h : IsTensorCoefficientRep p k δ W lam ρ) (γ : G) (x : X → ArithmeticGroupCohomology.GeometricSumRing R (p ^ k)) :
    reindexedRep e ρ γ x = fun i => AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam γ)).val *
      ∑ i', algebraMap R (ArithmeticGroupCohomology.GeometricSumRing R (p ^ k)) (reindexedMatrixHom e W γ i i') * x i' := by
  funext i
  rw [reindexedRep_apply, h]
  simp only [reindexedMatrixHom_apply]
  congr 1
  rw [← Equiv.sum_comp e]
  simp
theorem reindexedMatrixHom_map {S' : Type} [CommRing S'] {δ : ℕ} (e : X ≃ Fin δ) (W : G →* Matrix (Fin δ) (Fin δ) R) (f : R →+* S')
    (γ : G) (T : Matrix X X S') (h : (W γ).map f = T.reindex e e) : (reindexedMatrixHom e W γ).map f = T := by
  ext i j
  have := congrFun (congrFun h (e i)) (e j)
  simpa [reindexedMatrixHom_apply, Matrix.reindex_apply] using this
end formula
end WeightedShifting.TensorRepresentationMatrix
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.SymmetrizedDepth
theorem kill_pow {T T' M Fh : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [Module T' M] [FunLike Fh T T']
    [RingHomClass Fh T T'] (f : Fh)
    (P : Submodule T' M) (g p₀ : T) (I : Ideal T) (N₁ C : ℕ)
    (h : ∀ Q ∈ I, ∀ y ∈ P, f (g ^ (2 * N₁) * (g * Q) * p₀ ^ C) • y = 0) :
    ∀ t ∈ ((Ideal.span {p₀ * g} * I) ^ (2 * N₁ + 1 + C)).map f, ∀ y ∈ P, t • y = 0 := by
  intro t ht
  rw [← Submodule.mem_annihilator]
  revert t
  rw [← SetLike.le_def, Ideal.map_le_iff_le_comap]
  set N := 2 * N₁ + 1 + C with hN
  have hN1 : N ≠ 0 := by omega
  rw [mul_pow]
  refine (Ideal.mul_mono_right (Ideal.pow_le_self hN1)).trans ?_
  rw [Ideal.span_singleton_pow]
  refine Ideal.mul_le.2 fun x hx q hq => ?_
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have e : s * (p₀ * g) ^ N * q = (s * p₀ ^ (2 * N₁ + 1) * g ^ C) * (g ^ (2 * N₁) * (g * q) * p₀ ^ C) := by
    rw [hN]; ring
  rw [e, Ideal.mem_comap, map_mul]
  exact Ideal.mul_mem_left _ _ (Submodule.mem_annihilator.2 (h q hq))
theorem normal_of {G : Type} [Group G] {H K : Subgroup G} (h : ∀ g ∈ K, ∀ γ ∈ H, g * γ * g⁻¹ ∈ H) :
    (H.subgroupOf K).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using h g.1 g.2 n.1 hn⟩
theorem arithmeticGroupOfLevel_levW_anti {F : Fld} [NumberField F] [IsCMField F] (iw : Prop) (n : ℕ) (a : Pl F) (S : Finset (Pl F))
    {m M : Pl F → ℕ} (h : m ≤ M) : arithmeticGroupOfLevel n S (IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a M) ≤ arithmeticGroupOfLevel n S (IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m) := by
  intro g hg
  simp only [arithmeticGroupOfLevel, Subgroup.mem_iInf, Subgroup.mem_comap] at hg ⊢
  exact fun w hw => IwahoriLevelNeat.mixedCongruenceLevel_anti iw a h w (hg w hw)
def symmetrizedDepth₂ {F : Fld} [NumberField F] [IsCMField F] (m : Pl F → ℕ) (u : Pl F) : ℕ := max (m u) (m (cP u))
theorem card_embeddings_over_place {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ} {a : Pl F} {r : ℕ}
    {τ : Fin r → (F →+* ℂ)} (h : Enum ι τ a) : (Finset.univ.filter fun σ => OvA ι σ a).card = r := by
  have e : (Finset.univ.filter fun σ => OvA ι σ a) = Finset.univ.image τ := by
    ext σ
    simp [h.2 σ]
  rw [e, Finset.card_image_of_injective _ h.1]
  simp
end WeightedShifting.SymmetrizedDepth
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.WeightedExponentZero
def KZeroW : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
  (Γ : Subgroup (GLq F Rank.r)) (A : (hyperspecialAwayLevel p Rank.r S).Act (HeckeRingGLAwayS p Rank.r S)) (dM : ℕ)
  (WM : Γ →* Matrix (Fin dM) (Fin dM) (Ol p)) (q : ℕ), ∀ y ∈ intW A 0 WM q, y = 0
end WeightedShifting.WeightedExponentZero
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.WeightedExponentZeroProof
theorem kZeroW_holds : WeightedExponentZero.KZeroW := by
  intro _ F _ _ p _ S Γ A dM WM q y hy
  clear hy
  have hs : Subsingleton (quotientByPow (Ol p) p 0) := by
    rw [Ideal.Quotient.subsingleton_iff]
    simp
  induction y using groupCohomology_induction_on with
  | h x =>
    have hx : x = 0 := by
      apply (ModuleCat.mono_iff_injective ((groupCohomology.inhomogeneousCochains _).iCycles q)).1 inferInstance
      refine funext fun g => ?_
      have key : ∀ f f' : ArithmeticGroupCohomology.Fn A (Fin dM → quotientByPow (Ol p) p 0), f = f' := fun f f' => ArithmeticGroupCohomology.Fn.ext fun h => Subsingleton.elim _ _
      exact key _ _
    rw [hx, map_zero]
end WeightedShifting.WeightedExponentZeroProof
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace VanishingIdealMonotone
theorem km_anti₂ {F : Fld} [NumberField F] (w : Pl F) (n : ℕ) {m m' : ℕ} (h : m ≤ m') : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n m' ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n m := by
  unfold UnitaryTraceFormula.PrincipalCongruenceSubgroup₆
  apply Subgroup.closure_mono
  rintro g ⟨hg, hg'⟩
  refine ⟨hg, fun i j => (hg' i j).trans ?_⟩
  have h0 : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ := inv_nonneg.2 (by unfold SymplecticTransfer.qv; positivity)
  have h1 : (SymplecticTransfer.qv w)⁻¹ ≤ 1 := by
    unfold SymplecticTransfer.qv
    rcases Nat.eq_zero_or_pos (Ideal.absNorm w.asIdeal) with h2 | h2
    · simp [h2]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h2)
  exact pow_le_pow_of_le_one h0 h1 h
theorem enum_exists {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (a : Pl F) :
    ∃ τ : Fin (Finset.univ.filter fun τ => OvA ι τ a).card → (F →+* ℂ), Enum ι τ a := by
  set s := Finset.univ.filter fun τ => OvA ι τ a
  refine ⟨fun i => (s.equivFin.symm i).1, ?_, ?_⟩
  · intro i i' h
    exact s.equivFin.symm.injective (Subtype.ext h)
  · intro σ
    constructor
    · intro hσ
      have hm : σ ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩
      exact ⟨s.equivFin ⟨σ, hm⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact (Finset.mem_filter.1 (s.equivFin.symm i).2).2
theorem tw_zero {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) :
    tw p n S 0 = AlgHom.id (Ol p) (HeckeRingGLAwayS p n S) := by
  apply MvPolynomial.algHom_ext
  intro x
  simp [tw]
theorem siegelSatake_eq_tw {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (u : ℤ) (t : HeckeRingUnitaryAwayS p (2 * n) S) :
    siegelSatake p n S u t = tw p n S u (siegelSatake p n S 0 t) := by
  simp only [siegelSatake, AlgHom.comp_apply, tw_zero, AlgHom.id_apply]
theorem gI_le_span_prime {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] {N : ℕ} {S : Finset (Pl F)} (ℓ : ℕ)
    (I : Ideal (HeckeRingUnitaryAwayS p N S)) : gI p ℓ I ≤ Ideal.span {(p : HeckeRingUnitaryAwayS p N S)} :=
  Ideal.mul_le_left.trans (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right _ _))
theorem gI_mono {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] {N : ℕ} {S : Finset (Pl F)} (ℓ : ℕ)
    {I I' : Ideal (HeckeRingUnitaryAwayS p N S)} (h : I ≤ I') : gI p ℓ I ≤ gI p ℓ I' := Ideal.mul_mono_right h
theorem galoisPointVanishingIdeal_sum_elim_le_left {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) {E₀ : Fld} {N : ℕ}
    {S : Finset (Pl F)} {J₁ J₂ : Type} (x₁ : J₁ → GPt p ι E₀ N S) (x₂ : J₂ → GPt p ι E₀ N S) :
    galoisPointVanishingIdeal p ι (Sum.elim x₁ x₂) ≤ galoisPointVanishingIdeal p ι x₁ :=
  le_iInf fun i => iInf_le_of_le (Sum.inl i) le_rfl
theorem galoisPointVanishingIdeal_sum_elim_le_right {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) {E₀ : Fld} {N : ℕ}
    {S : Finset (Pl F)} {J₁ J₂ : Type} (x₁ : J₁ → GPt p ι E₀ N S) (x₂ : J₂ → GPt p ι E₀ N S) :
    galoisPointVanishingIdeal p ι (Sum.elim x₁ x₂) ≤ galoisPointVanishingIdeal p ι x₂ :=
  le_iInf fun i => iInf_le_of_le (Sum.inr i) le_rfl
theorem map_le_of {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F))
    (𝔞 𝔟 : Ideal (HeckeRingUnitaryAwayS p (2 * n) S)) (N₀ c N : ℕ) (u : ℤ) (K : Ideal (HeckeRingGLAwayS p n S)) (h𝔞 : 𝔞 ≤ 𝔟)
    (hp : 𝔞 ≤ Ideal.span {(p : HeckeRingUnitaryAwayS p (2 * n) S)}) (hN : N₀ + c ≤ N)
    (H : ∀ s ∈ 𝔟 ^ N₀, (p : HeckeRingGLAwayS p n S) ^ c * tw p n S u (siegelSatake p n S 0 s) ∈ K) : (𝔞 ^ N).map (siegelSatake p n S u) ≤ K := by
  rw [Ideal.map_le_iff_le_comap]
  have h1 : 𝔞 ^ N ≤ Ideal.span {(p : HeckeRingUnitaryAwayS p (2 * n) S) ^ c} * 𝔟 ^ N₀ := by
    calc 𝔞 ^ N ≤ 𝔞 ^ (c + N₀) := Ideal.pow_le_pow_right (by omega)
      _ = 𝔞 ^ c * 𝔞 ^ N₀ := pow_add _ _ _
      _ ≤ Ideal.span {(p : HeckeRingUnitaryAwayS p (2 * n) S)} ^ c * 𝔟 ^ N₀ :=
          Ideal.mul_mono (Ideal.pow_right_mono hp c) (Ideal.pow_right_mono h𝔞 N₀)
      _ = _ := by rw [Ideal.span_singleton_pow]
  intro s hs
  refine Submodule.mul_induction_on (h1 hs) ?_ ?_
  · intro x hx y hy
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [Ideal.mem_comap, mul_assoc, map_mul, map_mul, map_pow, map_natCast, siegelSatake_eq_tw p n S u y]
    exact K.mul_mem_left _ (H y hy)
  · intro x y hx hy
    rw [Ideal.mem_comap] at *
    rw [map_add]
    exact K.add_mem hx hy
end VanishingIdealMonotone
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AllDegreesAnyWeight
theorem interiorAllDegreesAnyWeight_of (hTT : TensorLatticeShiftingUntwisted) (hLE : NormDetTwistedWeightLattice) (hG : ∀ n, IwahoriLevelDatumStatements.GeometricDatumIntermediateLevel n) (hF : IntegralDuality.FinTop) (hWM : WeightLatticeStatements.WeightLatticeExists)
    (hTr : WeightLatticeStatements.TransW) : ∀ n, 0 < n → InteriorAllDegreesAnyWeight n := by
  intro n hn
  let _ : IwahoriModel.Rank := ⟨n, hn⟩
  intro B j hBj
  obtain ⟨B', hB'⟩ := hTT (n * (j + B))
  refine ⟨B', ?_⟩
  intro d iw F _ _ p _ ι E₀ a lam Γ₀ dW W hd hE₀ hBs ha hr hlam hW
  obtain ⟨N₀, hN₀⟩ := hB' d
  by_cases hca : cP a = a
  · refine ⟨0, ?_⟩
    intro S m₀ hS hov hm₀
    exact absurd hca (hS a (hov ha)).1
  obtain ⟨τ, hτ⟩ := VanishingIdealMonotone.enum_exists ι a
  obtain ⟨a₁, b₁, c₁, nC₁, hab₁, hL₁⟩ := hLE F p ι a B j _ dW lam τ Γ₀ W True ha hca hτ hlam hBj hW
  obtain ⟨a₂, b₂, c₂, nC₂, hab₂, hL₂⟩ := hLE F p ι a B j _ dW lam τ Γ₀ W False ha hca hτ hlam hBj hW
  refine ⟨N₀ + c₁ + c₂, ?_⟩
  intro S m₀ hS hov hm₀
  obtain ⟨bad, hbad⟩ := hN₀ iw F p ι E₀ a _ τ hd hE₀ hBs ha hτ hr S m₀ hS hov hm₀
  refine ⟨bad, fun ℓ hℓ hℓb hsp k m hm1 hm2 => ?_⟩
  obtain ⟨Γ, m', h1, h2, h3, h4, h5, hΦ⟩ := hbad ℓ hℓ hℓb hsp k m hm1 hm2
  refine ⟨Γ, m', h1, h2, h3, h4, h5, fun h A hA => ?_⟩
  obtain ⟨J₁, _, x₁, hx₁, hk₁⟩ := hΦ A a₁ b₁ hA (fun i => hab₁ i)
  obtain ⟨J₂, _, x₂, hx₂, hk₂⟩ := hΦ A a₂ b₂ hA (fun i => hab₂ i)
  refine ⟨J₁ ⊕ J₂, inferInstance, Sum.elim x₁ x₂, ?_, fun q => ?_⟩
  · rintro (i | i)
    exacts [hx₁ i, hx₂ i]
  have hdeep : ∀ γ : Γ, ∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ a → u ≠ cP a →
      localComponentGL u (rationalToAdelicGL₅ F n γ.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u n (k * Module.finrank ℚ F) := by
    intro γ u hu hua hub
    have hγ := h1 γ.2
    simp only [arithmeticGroupOfLevel, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply] at hγ
    have hu' := hγ u (hov hu)
    rw [IwahoriLevelDatumStatements.mixedCongruenceLevel, if_neg (by tauto)] at hu'
    exact VanishingIdealMonotone.km_anti₂ u n (hm2 u hu hua hub) hu'
  rcases le_or_gt (n ^ 2 * d) q with hq | hq
  · refine ⟨j, Or.inl rfl, fun t _ y hy => ?_⟩
    rw [IwahoriInteriorHighDegree.intHiW n hF (hG n) iw F p S ι a d k q m m' Γ dW (W.comp (Subgroup.inclusion h)) A hn hd hS hov ha hr hm2
      h1 h3 hA hq y hy, smul_zero]
  have hr2 : n ^ 2 * (2 * (Finset.univ.filter fun τ => OvA ι τ a).card) ≤ n ^ 2 * d := Nat.mul_le_mul_left _ hr
  have hr3 : n ^ 2 * (2 * (Finset.univ.filter fun τ => OvA ι τ a).card) =
      2 * (n ^ 2 * (Finset.univ.filter fun τ => OvA ι τ a).card) := by ring
  rcases le_or_gt (n ^ 2 * (Finset.univ.filter fun τ => OvA ι τ a).card) q with hq' | hq'
  · have hdg : IsDegreeReachedBySign True (IwahoriModel.Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ a).card) (IwahoriModel.Rank.r ^ 2 * d) q := by
      simp only [IsDegreeReachedBySign, if_true]; exact ⟨hq', hq⟩
    obtain ⟨P, I, hsum, hcong⟩ := hL₁ _ (Fintype.equivFin _)
    obtain ⟨WM, hWMp⟩ := hWM iw F p ι S a m _ _ τ a₁ b₁ (Fintype.equivFin _) True Γ hS hov ha hτ h1
    obtain ⟨u, hu, hT⟩ := hTr iw F p S a m k j c₁ nC₁ dW _ True Γ (W.comp (Subgroup.inclusion h)) WM P I A hS hov ha hm2 h1 hA
      hsum (fun γ ν hν i => hcong k Γ h WM γ ν hWMp (hdeep γ) hν i) q
    refine ⟨u, hu, fun t ht y hy => ?_⟩
    have hK := VanishingIdealMonotone.map_le_of p n S _ _ N₀ c₁ (N₀ + c₁ + c₂) u (intW A k (W.comp (Subgroup.inclusion h)) q).annihilator
      (VanishingIdealMonotone.gI_mono p ℓ (VanishingIdealMonotone.galoisPointVanishingIdeal_sum_elim_le_left p ι x₁ x₂)) (VanishingIdealMonotone.gI_le_span_prime p ℓ _) (by omega)
      (fun s hs => Submodule.mem_annihilator.2 (hT _ (fun y hy => hk₁ True _ (Fintype.equivFin _) WM hWMp q hdg _
        (Ideal.mem_map_of_mem _ hs) y hy)))
    exact Submodule.mem_annihilator.1 (hK ht) y hy
  · have hdg : IsDegreeReachedBySign False (IwahoriModel.Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ a).card) (IwahoriModel.Rank.r ^ 2 * d) q := by
      simp only [IsDegreeReachedBySign, if_false]; show q + n ^ 2 * _ < n ^ 2 * d; omega
    obtain ⟨P, I, hsum, hcong⟩ := hL₂ _ (Fintype.equivFin _)
    obtain ⟨WM, hWMp⟩ := hWM iw F p ι S a m _ _ τ a₂ b₂ (Fintype.equivFin _) False Γ hS hov ha hτ h1
    obtain ⟨u, hu, hT⟩ := hTr iw F p S a m k j c₂ nC₂ dW _ False Γ (W.comp (Subgroup.inclusion h)) WM P I A hS hov ha hm2 h1 hA
      hsum (fun γ ν hν i => hcong k Γ h WM γ ν hWMp (hdeep γ) hν i) q
    refine ⟨u, hu, fun t ht y hy => ?_⟩
    have hK := VanishingIdealMonotone.map_le_of p n S _ _ N₀ c₂ (N₀ + c₁ + c₂) u (intW A k (W.comp (Subgroup.inclusion h)) q).annihilator
      (VanishingIdealMonotone.gI_mono p ℓ (VanishingIdealMonotone.galoisPointVanishingIdeal_sum_elim_le_right p ι x₁ x₂)) (VanishingIdealMonotone.gI_le_span_prime p ℓ _) (by omega)
      (fun s hs => Submodule.mem_annihilator.2 (hT _ (fun y hy => hk₂ False _ (Fintype.equivFin _) WM hWMp q hdg _
        (Ideal.mem_map_of_mem _ hs) y hy)))
    exact Submodule.mem_annihilator.1 (hK ht) y hy
end AllDegreesAnyWeight
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL localToAdelicGL dbl)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace HeckeTwist
theorem hecke_twist {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (j : ℤ)
    (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (hsph : IsSphG p a) (t : HeckeRingGLAwayS p n S) :
    AutomorphicCohomology.CharacterTwistCohomology.twist (AdelicOrderCharacter.nu p n S j)⁻¹ (a.op t) - a.op (tw p n S j t) ∈ (hyperspecialAwayLevel p n S).ideal := by
  set ν := AdelicOrderCharacter.nu p n S j
  have hK : ∀ u ∈ (hyperspecialAwayLevel p n S).K, ν u = 1 := fun u hu => NormCharacterValues.nu_level p u hu
  set a' := AutomorphicCohomology.CharacterTwistCohomology.twAct (hyperspecialAwayLevel p n S) a ν hK
  have hgen : ∀ x, a'.op (X x) - a.op (tw p n S j (X x)) ∈ (hyperspecialAwayLevel p n S).ideal := fun x => by
    set δ := if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹
    set D := dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n)) δ
    set c : Ol p := (((qu p x.1.1 : (Ol p)ˣ) ^ (if x.2.2 then j * (x.2.1 : ℕ) else -(j * (x.2.1 : ℕ))) : (Ol p)ˣ) : Ol p)
    have htw : tw p n S j (X x) = C c * X x := by simp [tw, c]
    have h1 : a.op (X x) - D ∈ (hyperspecialAwayLevel p n S).ideal := hsph x
    have hKi : ∀ u ∈ (hyperspecialAwayLevel p n S).K, ν⁻¹ u = 1 := fun u hu => by simp [hK u hu]
    have h2 : AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op (X x)) - AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ D ∈ (hyperspecialAwayLevel p n S).ideal := by
      rw [← map_sub]; exact AutomorphicCohomology.CharacterTwistCohomology.twist_ideal _ ν⁻¹ hKi h1
    have hKl : ∀ h ∈ SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n), ν⁻¹ (localToAdelicGL x.1.1 h) = 1 := fun h hh => by
      simp [ν, NormCharacterValues.nu_integralGLSubgroup p x.1.1 h hh]
    have h3 : AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ D = algebraMap (Ol p) _ c * D := by
      rw [HeckeDoubleCosetTwist.dbl_twist _ _ ν⁻¹ hKl δ, Algebra.smul_def, MonoidHom.inv_apply, NormCharacterValues.nu_heckeElement_eq_zpow p x]
      congr 1
      simp [c, zpow_neg]
    have h4 := a.mul (C c) (X x)
    have h5 : (a.op (C c) - algebraMap (Ol p) _ c) * a.op (X x) ∈ (hyperspecialAwayLevel p n S).ideal :=
      a.mem (X x) _ (by have := a.alg c; rwa [MvPolynomial.algebraMap_eq] at this)
    have h6 : algebraMap (Ol p) _ c * (a.op (X x) - D) ∈ (hyperspecialAwayLevel p n S).ideal := Ideal.mul_mem_left _ _ h1
    show AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op (X x)) - _ ∈ _
    rw [htw]
    convert sub_mem (sub_mem (sub_mem h2 h4) h5) h6 using 1
    rw [h3]
    noncomm_ring
  exact TwistedSumCongruence.cong_poly a' a (tw p n S j) hgen t
end HeckeTwist
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL localToAdelicGL dbl)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CoefficientMapReduction
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)}
  (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k : ℕ)
abbrev rk (p k : ℕ) [Fact p.Prime] : Ol p →+* quotientByPow (Ol p) p k := algebraMap (Ol p) (quotientByPow (Ol p) p k)
theorem mem_sub {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) (Ol p)) (χ : GLa F n →* (Ol p)ˣ)
    (hχ : ∀ u ∈ (hyperspecialAwayLevel p n S).K, χ u = 1) (f : ArithmeticGroupCohomology.Fn A (Fin d₁ → quotientByPow (Ol p) p k)) :
    (fun g => (χ g : Ol p) • ((M.map (rk p k)) *ᵥ f.val g)) ∈ (hyperspecialAwayLevel p n S).sub (Fin d₂ → quotientByPow (Ol p) p k) := by
  intro kk g
  have h1 : f.val (g * kk) = ((hyperspecialAwayLevel p n S).χ kk).val • f.val g := f.2 kk g
  have h2 : χ (g * kk) = χ g := by rw [map_mul, hχ _ kk.2, mul_one]
  have h3 : ((hyperspecialAwayLevel p n S).χ kk).val = 1 := rfl
  simp only [h1, h2, h3, one_smul]
def twistedCoeffMap {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) (Ol p)) (χ : GLa F n →* (Ol p)ˣ) (hχ : ∀ u ∈ (hyperspecialAwayLevel p n S).K, χ u = 1) :
    ArithmeticGroupCohomology.Fn A (Fin d₁ → quotientByPow (Ol p) p k) →+ ArithmeticGroupCohomology.Fn A (Fin d₂ → quotientByPow (Ol p) p k) where
  toFun f := ⟨_, mem_sub A k M χ hχ f⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => by
    show (χ g : Ol p) • ((M.map (rk p k)) *ᵥ (0 : Fin d₁ → quotientByPow (Ol p) p k)) = 0
    simp
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => by
    show (χ g : Ol p) • ((M.map (rk p k)) *ᵥ (f + f').val g) = (χ g : Ol p) • ((M.map (rk p k)) *ᵥ f.val g) +
      (χ g : Ol p) • ((M.map (rk p k)) *ᵥ f'.val g)
    rw [← smul_add, ← Matrix.mulVec_add]; rfl
theorem twistedCoeffMap_val {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) (Ol p)) (χ : GLa F n →* (Ol p)ˣ)
    (hχ : ∀ u ∈ (hyperspecialAwayLevel p n S).K, χ u = 1) (f : ArithmeticGroupCohomology.Fn A (Fin d₁ → quotientByPow (Ol p) p k)) (g : GLa F n) :
    (twistedCoeffMap A k M χ hχ f).val g = (χ g : Ol p) • ((M.map (rk p k)) *ᵥ f.val g) := rfl
theorem wRep_apply {Γ : Type} [Group Γ] {d : ℕ} (R : Γ →* Matrix (Fin d) (Fin d) (Ol p)) (γ : Γ)
    (x : Fin d → quotientByPow (Ol p) p k) : wRep p k d R γ x = (R γ).map (rk p k) *ᵥ x := by
  simp [wRep]
theorem twistedCoeffMap_equivariant {Γ : Subgroup (GLq F n)} {d₁ d₂ : ℕ} (R₁ : Γ →* Matrix (Fin d₁) (Fin d₁) (Ol p))
    (R₂ : Γ →* Matrix (Fin d₂) (Fin d₂) (Ol p)) (M : Matrix (Fin d₂) (Fin d₁) (Ol p)) (χ : GLa F n →* (Ol p)ˣ)
    (hχ : ∀ u ∈ (hyperspecialAwayLevel p n S).K, χ u = 1)
    (hM : ∀ γ : Γ, (R₂ γ * M).map (rk p k) = (χ (rationalToAdelicGL₅ F n γ.1) : Ol p) • (M * R₁ γ).map (rk p k)) (γ : Γ)
    (f : ArithmeticGroupCohomology.Fn A (Fin d₁ → quotientByPow (Ol p) p k)) :
    twistedCoeffMap A k M χ hχ ((AutomorphicCohomology.coefficientModule A (wRep p k d₁ R₁) ((rationalToAdelicGL₅ F n).comp Γ.subtype)).ρ γ f) =
      (AutomorphicCohomology.coefficientModule A (wRep p k d₂ R₂) ((rationalToAdelicGL₅ F n).comp Γ.subtype)).ρ γ (twistedCoeffMap A k M χ hχ f) := ArithmeticGroupCohomology.Fn.ext fun g => by
  show (χ g : Ol p) • ((M.map (rk p k)) *ᵥ (wRep p k d₁ R₁ γ (f.val ((rationalToAdelicGL₅ F n γ.1)⁻¹ * g)))) =
    wRep p k d₂ R₂ γ ((χ ((rationalToAdelicGL₅ F n γ.1)⁻¹ * g) : Ol p) • ((M.map (rk p k)) *ᵥ f.val ((rationalToAdelicGL₅ F n γ.1)⁻¹ * g)))
  rw [wRep_apply, wRep_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    ← Matrix.map_mul, hM γ, Matrix.smul_mulVec, smul_smul, ← Units.val_mul, mul_comm, ← map_mul, mul_inv_cancel_left]
theorem transl_mat {d₁ d₂ : ℕ} (M' : Matrix (Fin d₂) (Fin d₁) (quotientByPow (Ol p) p k)) (x : MonoidAlgebra (Ol p) (GLa F n))
    (f : GLa F n → (Fin d₁ → quotientByPow (Ol p) p k)) (g : GLa F n) :
    ArithmeticGroupCohomology.transl (Fin d₂ → quotientByPow (Ol p) p k) x (fun y => M' *ᵥ f y) g = M' *ᵥ ArithmeticGroupCohomology.transl (Fin d₁ → quotientByPow (Ol p) p k) x f g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht, Matrix.mulVec_add]
  | single h c => simp [ArithmeticGroupCohomology.transl_single, Matrix.mulVec_smul]
theorem twistedCoeffMap_hecke_smul {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) (Ol p)) (j : ℤ)
    (hχ : ∀ u ∈ (hyperspecialAwayLevel p n S).K, (AdelicOrderCharacter.nu p n S j)⁻¹ u = 1) (hsph : IsSphG p A) (t : HeckeRingGLAwayS p n S)
    (f : ArithmeticGroupCohomology.Fn A (Fin d₁ → quotientByPow (Ol p) p k)) :
    twistedCoeffMap A k M (AdelicOrderCharacter.nu p n S j)⁻¹ hχ (tw p n S j t • f) = t • twistedCoeffMap A k M (AdelicOrderCharacter.nu p n S j)⁻¹ hχ f :=
  ArithmeticGroupCohomology.Fn.ext fun g => by
  set ν := AdelicOrderCharacter.nu p n S j
  have e1 := AutomorphicCohomology.CharacterTwistCohomology.transl_twist (N := Fin d₂ → quotientByPow (Ol p) p k) ν⁻¹ (AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (A.op t))
    (fun y => (M.map (rk p k)) *ᵥ f.val y) g
  have ii : ν⁻¹⁻¹ = ν := by ext; simp
  rw [ii, AutomorphicCohomology.CharacterTwistCohomology.twist_inv] at e1
  have hm : (fun y => (M.map (rk p k)) *ᵥ f.val y) ∈ (hyperspecialAwayLevel p n S).sub (Fin d₂ → quotientByPow (Ol p) p k) := by
    simpa using mem_sub A k M 1 (fun _ _ => rfl) f
  have e2 := ArithmeticGroupCohomology.Level.Act.congr (Fin d₂ → quotientByPow (Ol p) p k) (HeckeTwist.hecke_twist p n S j A hsph t) hm
  rw [twistedCoeffMap_val, ArithmeticGroupCohomology.Fn.smul_val, ArithmeticGroupCohomology.Fn.smul_val,
    show (twistedCoeffMap A k M ν⁻¹ hχ f).val = fun y => ((ν⁻¹ y : (Ol p)ˣ) : Ol p) • ((M.map (rk p k)) *ᵥ f.val y) from rfl,
    e1, e2, transl_mat]
def evalAtAdelicPoint {d : ℕ} (g : GLa F n) : ArithmeticGroupCohomology.Fn A (Fin d → quotientByPow (Ol p) p k) →+ (Fin d → quotientByPow (Ol p) p k) where
  toFun f := f.val g
  map_zero' := rfl
  map_add' _ _ := rfl
theorem sum_twistedCoeffMap_comp {dW dM nC c : ℕ} (P : Fin nC → Matrix (Fin dW) (Fin dM) (Ol p)) (I : Fin nC → Matrix (Fin dM) (Fin dW) (Ol p))
    (hPI : ∑ i, P i * I i = (p : Ol p) ^ c • (1 : Matrix (Fin dW) (Fin dW) (Ol p))) (ν : GLa F n →* (Ol p)ˣ)
    (h1 : ∀ u ∈ (hyperspecialAwayLevel p n S).K, ν u = 1) (h2 : ∀ u ∈ (hyperspecialAwayLevel p n S).K, ν⁻¹ u = 1) (f : ArithmeticGroupCohomology.Fn A (Fin dW → quotientByPow (Ol p) p k)) :
    ∑ i, twistedCoeffMap A k (P i) ν h1 (twistedCoeffMap A k (I i) ν⁻¹ h2 f) = ((p : Ol p) ^ c) • f := ArithmeticGroupCohomology.Fn.ext fun g => by
  have e := map_sum (evalAtAdelicPoint A k (d := dW) g) (fun i => twistedCoeffMap A k (P i) ν h1 (twistedCoeffMap A k (I i) ν⁻¹ h2 f)) Finset.univ
  change (evalAtAdelicPoint A k g) (∑ i, twistedCoeffMap A k (P i) ν h1 (twistedCoeffMap A k (I i) ν⁻¹ h2 f)) = ((p : Ol p) ^ c) • f.val g
  rw [e]
  have hterm : ∀ i, (evalAtAdelicPoint A k g) (twistedCoeffMap A k (P i) ν h1 (twistedCoeffMap A k (I i) ν⁻¹ h2 f)) = ((P i * I i).map (rk p k)) *ᵥ f.val g := by
    intro i
    show (ν g : Ol p) • ((P i).map (rk p k) *ᵥ (((ν⁻¹ g : (Ol p)ˣ) : Ol p) • ((I i).map (rk p k) *ᵥ f.val g))) = _
    rw [Matrix.mulVec_smul, smul_smul, ← Units.val_mul, MonoidHom.inv_apply, mul_inv_cancel, Units.val_one, one_smul,
      Matrix.mulVec_mulVec, Matrix.map_mul]
  have hs : ∑ i, (P i * I i).map (rk p k) = ((p : Ol p) ^ c • (1 : Matrix (Fin dW) (Fin dW) (Ol p))).map (rk p k) := by
    rw [← hPI]; exact (map_sum (RingHom.mapMatrix (rk p k)) _ _).symm
  simp_rw [hterm]
  rw [← Matrix.sum_mulVec, hs]
  rw [show ((p : Ol p) ^ c • (1 : Matrix (Fin dW) (Fin dW) (Ol p))).map (rk p k) =
      (p : Ol p) ^ c • (1 : Matrix (Fin dW) (Fin dW) (quotientByPow (Ol p) p k)) by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [Algebra.smul_def], Matrix.smul_mulVec, Matrix.one_mulVec]
end CoefficientMapReduction
end WeightedShifting
end
end
section
open groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AnnihilationSum
def idMor {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒜 : IntegralDuality.InvariantDownwardFamily Γ Y) : IntegralDuality.Mor 𝒜 IntegralDuality.InvariantDownwardFamily.emp 𝒜 IntegralDuality.InvariantDownwardFamily.emp where
  φ := MonoidHom.id Γ
  ψ := id
  eqv _ _ := rfl
  hA A h := by simpa using h
  hB A _ h := by simpa using h
theorem kill_sum (hN1 : IntegralDuality.InteriorMapNaturality) {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] (𝒜 : IntegralDuality.InvariantDownwardFamily Γ Y)
    (M M' : Rep.{0} T Γ) {nC : ℕ} (b : Fin nC → (M.V →+ M'.V)) (b' : Fin nC → (M'.V →+ M.V))
    (hb : ∀ i γ v, b i (M.ρ γ v) = M'.ρ γ (b i v)) (hb' : ∀ i γ v, b' i (M'.ρ γ v) = M.ρ γ (b' i v))
    (s₀ s t : T) (hsum : ∀ v, ∑ i, b' i (b i v) = s₀ • v) (hst : ∀ i v, b i (s • v) = t • b i v) (n : ℕ)
    (hk : ∀ z ∈ IntegralDuality.InteriorCohomology 𝒜 M' n, t • z = 0) : ∀ y ∈ IntegralDuality.InteriorCohomology 𝒜 M n, (s₀ * s) • y = 0 := by
  choose β hβ hsm _ using fun i => ArithmeticGroupCohomology.semiMap T T Γ Γ (MonoidHom.id Γ) M M' (b i) n (fun γ x => hb i γ x)
  choose β' hβ' _ _ using fun i => ArithmeticGroupCohomology.semiMap T T Γ Γ (MonoidHom.id Γ) M' M (b' i) n (fun γ x => hb' i γ x)
  have hcomp : ∀ x, ∑ i, β' i (β i x) = s₀ • x := by
    intro x
    induction x using groupCohomology_induction_on with | h z => ?_
    choose z1 hz1 e1 using fun i => hβ i z
    choose z2 hz2 e2 using fun i => hβ' i (z1 i)
    simp only [e1, e2]
    rw [← map_sum, ← map_smul]
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles M n)).1 inferInstance
    rw [map_sum, map_smul]
    funext γ
    simp only [Finset.sum_apply, Pi.smul_apply, hz2, hz1]
    exact hsum _
  intro y hy
  rw [mul_smul, ← hcomp (s • y)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hβy : β i y ∈ IntegralDuality.InteriorCohomology 𝒜 M' n := hN1 Γ Γ Y Y T T 𝒜 𝒜 M M' (idMor 𝒜) (b i) n (β i) (fun γ v => hb i γ v) (hβ i) y hy
  rw [hsm i t s (hst i) y, hk _ hβy, map_zero]
end AnnihilationSum
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
open Matrix
noncomputable section
namespace WeightedShifting
namespace UnipotentBlockConjugation
open SiegelBlockStatements
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
theorem matBlk (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) : UnitaryLift.mat γ.1 =
    fromBlocks (UnitaryLift.mat γ.1).toBlocks₁₁ (UnitaryLift.mat γ.1).toBlocks₁₂ 0 (UnitaryLift.mat γ.1).toBlocks₂₂ := by
  have h21 : (UnitaryLift.mat γ.1).toBlocks₂₁ = 0 := (Subgroup.mem_inf.1 γ.2).2
  conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat γ.1), h21]
theorem dA (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) : (UnitaryLift.mat γ.1).toBlocks₂₂ * (aB γ)ᴴ = 1 := by
  have h21 : (UnitaryLift.mat γ.1).toBlocks₂₁ = 0 := (Subgroup.mem_inf.1 γ.2).2
  obtain ⟨-, h2⟩ := SiegelLeviMatrix.uni_id (UnitaryLift.mat γ.1) h21 γ.1.2
  have := congrArg conjTranspose h2
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
theorem aB_mul (g h : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) : aB (g * h) = aB g * aB h := by
  unfold aB
  rw [UnipotentKernelTorsionFree.matMul, matBlk g, matBlk h, fromBlocks_multiply]
  simp
theorem toBlocks12_mul_siegel (g h : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) : (UnitaryLift.mat (g * h).1).toBlocks₁₂ =
    aB g * (UnitaryLift.mat h.1).toBlocks₁₂ + (UnitaryLift.mat g.1).toBlocks₁₂ * (UnitaryLift.mat h.1).toBlocks₂₂ := by
  unfold aB
  rw [UnipotentKernelTorsionFree.matMul, matBlk g, matBlk h, fromBlocks_multiply]
  simp
theorem unipotentPart_mul (g h : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) : uD (g * h) = uD g + aB g * uD h * (aB g)ᴴ := by
  unfold uD
  rw [toBlocks12_mul_siegel, show (UnitaryLift.mat (g * h).1).toBlocks₁₁ = aB (g * h) from rfl, aB_mul, conjTranspose_mul]
  have hd := dA h
  set A1 := aB g; set A2 := aB h
  set B1 := (UnitaryLift.mat g.1).toBlocks₁₂; set B2 := (UnitaryLift.mat h.1).toBlocks₁₂; set D2 := (UnitaryLift.mat h.1).toBlocks₂₂
  show (A1 * B2 + B1 * D2) * (A2ᴴ * A1ᴴ) = B1 * A1ᴴ + A1 * (B2 * A2ᴴ) * A1ᴴ
  rw [add_mul, add_comm]
  congr 1
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D2, hd, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
theorem aB_ker (hp : IsSiegelProjection prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) : aB a = 1 := by
  unfold aB; rw [UnipotentKernelTorsionFree.blockForm hp a ha]; simp
theorem uD_eq_blk_of_mem_kerQ (hp : IsSiegelProjection prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) :
    uD a = UnipotentBlockInjective.blk a := by
  unfold uD UnipotentBlockInjective.blk
  rw [show (UnitaryLift.mat a.1).toBlocks₁₁ = aB a from rfl, aB_ker hp a ha]; simp
theorem conj_eq (hp : IsSiegelProjection prq) (g a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) :
    aB g * UnipotentBlockInjective.blk a * (aB g)ᴴ = uD (g * a) - uD g := by
  rw [unipotentPart_mul, uD_eq_blk_of_mem_kerQ hp a ha]; abel
end UnipotentBlockConjugation
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CoordinateBasisCancellation
open SiegelBlockStatements
variable {Mx : Type} [AddCommGroup Mx] {R : ℕ} (L : AddSubgroup Mx) (b : Module.Basis (Fin R) ℤ L) (p k : ℕ)
def PI (Y : Mx) : Prop := ∃ n : ℕ, n.Coprime p ∧ n • Y ∈ L
variable {L p}
theorem pi_mem {Y : Mx} (h : Y ∈ L) : PI L p Y := ⟨1, Nat.coprime_one_left p, by rwa [one_smul]⟩
theorem pi_add {Y Z : Mx} (hY : PI L p Y) (hZ : PI L p Z) : PI L p (Y + Z) := by
  obtain ⟨n, hn, h1⟩ := hY
  obtain ⟨n', hn', h2⟩ := hZ
  refine ⟨n * n', Nat.Coprime.mul_left hn hn', ?_⟩
  rw [smul_add]
  have e1 : (n * n') • Y = n' • (n • Y) := by rw [smul_smul, mul_comm]
  have e2 : (n * n') • Z = n • (n' • Z) := by rw [smul_smul]
  rw [e1, e2]; exact L.add_mem (L.nsmul_mem h1 _) (L.nsmul_mem h2 _)
theorem pi_neg {Y : Mx} (hY : PI L p Y) : PI L p (-Y) := by
  obtain ⟨n, hn, h1⟩ := hY
  exact ⟨n, hn, by rw [smul_neg]; exact L.neg_mem h1⟩
theorem pi_sub {Y Z : Mx} (hY : PI L p Y) (hZ : PI L p Z) : PI L p (Y - Z) := by
  rw [sub_eq_add_neg]; exact pi_add hY (pi_neg hZ)
theorem pi_zsmul {Y : Mx} (hY : PI L p Y) (m : ℤ) : PI L p (m • Y) := by
  obtain ⟨n, hn, h1⟩ := hY
  exact ⟨n, hn, by rw [smul_comm]; exact L.zsmul_mem h1 m⟩
theorem pi_of_smul {Y : Mx} {n : ℕ} (hn : n.Coprime p) (h : PI L p (n • Y)) : PI L p Y := by
  obtain ⟨n', hn', h1⟩ := h
  exact ⟨n' * n, Nat.Coprime.mul_left hn' hn, by rw [mul_smul]; exact h1⟩
theorem crd_add_of_PI {Y Z : Mx} (hY : PI L p Y) (hZ : PI L p Z) :
    LatticeCoordinates.integralCoordinatesModPow L b p k (Y + Z) = LatticeCoordinates.integralCoordinatesModPow L b p k Y + LatticeCoordinates.integralCoordinatesModPow L b p k Z := by
  obtain ⟨n₁, h₁, m₁⟩ := hY
  obtain ⟨n₂, h₂, m₂⟩ := hZ
  obtain ⟨n₃, h₃, m₃⟩ := pi_add (L := L) ⟨n₁, h₁, m₁⟩ ⟨n₂, h₂, m₂⟩
  exact LatticeCoordinates.latticeCoord_add_of_congr L b p k h₁ m₁ h₂ m₂ h₃ m₃ (Nat.coprime_one_left p) L.zero_mem (by simp)
theorem latticeCoord_zero₂ : LatticeCoordinates.integralCoordinatesModPow L b p k (0 : Mx) = 0 := by
  have h := crd_add_of_PI (L := L) (p := p) b k (pi_mem L.zero_mem) (pi_mem L.zero_mem)
  rw [add_zero] at h
  simpa using h
theorem crd_eq_zero_of_Pk {Y : Mx} (hY : PI L p Y) (h : CoprimeMultipleMemPrimePowLattice L p k Y) : LatticeCoordinates.integralCoordinatesModPow L b p k Y = 0 := by
  obtain ⟨n, hn, z, hz, he⟩ := h
  obtain ⟨n₃, h₃, m₃⟩ := hY
  have := LatticeCoordinates.latticeCoord_add_of_congr L b p k (M₁ := 0) (M₂ := 0) (Nat.coprime_one_left p) (by simpa using L.zero_mem)
    (Nat.coprime_one_left p) (by simpa using L.zero_mem) h₃ m₃ hn hz (by simpa using he)
  rw [this, latticeCoord_zero₂, add_zero]
theorem latticeCoord_neg₂ {Y : Mx} (hY : PI L p Y) : LatticeCoordinates.integralCoordinatesModPow L b p k (-Y) = -LatticeCoordinates.integralCoordinatesModPow L b p k Y := by
  have h := crd_add_of_PI (L := L) (p := p) b k hY (pi_neg hY)
  rw [add_neg_cancel, latticeCoord_zero₂] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
theorem latticeCoord_sub {Y Z : Mx} (hY : PI L p Y) (hZ : PI L p Z) :
    LatticeCoordinates.integralCoordinatesModPow L b p k (Y - Z) = LatticeCoordinates.integralCoordinatesModPow L b p k Y - LatticeCoordinates.integralCoordinatesModPow L b p k Z := by
  rw [sub_eq_add_neg, crd_add_of_PI b k hY (pi_neg hZ), latticeCoord_neg₂ b k hZ, sub_eq_add_neg]
theorem crd_zsmul_of_PI {Y : Mx} (hY : PI L p Y) (m : ℤ) :
    LatticeCoordinates.integralCoordinatesModPow L b p k (m • Y) = (m : ZMod (p ^ k)) • LatticeCoordinates.integralCoordinatesModPow L b p k Y := by
  induction m using Int.induction_on with
  | zero => simp [latticeCoord_zero₂]
  | succ n ih =>
    rw [add_smul, one_smul, crd_add_of_PI b k (pi_zsmul hY _) hY, ih]; push_cast; rw [add_smul, one_smul]
  | pred n ih =>
    rw [sub_smul, one_smul, latticeCoord_sub b k (pi_zsmul hY _) hY, ih]; push_cast; rw [sub_smul, one_smul]
theorem crd_nsmul_of_PI {Y : Mx} (hY : PI L p Y) (m : ℕ) :
    LatticeCoordinates.integralCoordinatesModPow L b p k (m • Y) = (m : ZMod (p ^ k)) • LatticeCoordinates.integralCoordinatesModPow L b p k Y := by
  have := crd_zsmul_of_PI b k hY (m : ℤ)
  rwa [natCast_zsmul, Int.cast_natCast] at this
theorem crd_of_mem {Y : Mx} (h : Y ∈ L) : LatticeCoordinates.integralCoordinatesModPow L b p k Y = fun i => (b.repr ⟨Y, h⟩ i : ZMod (p ^ k)) := by
  have h1 : (1 : ℕ) • Y ∈ L := by rwa [one_smul]
  rw [LatticeCoordinates.latticeCoord_eq_repr_mul_inv L b p k (Nat.coprime_one_left p) h1]
  funext i
  have e : (⟨(1 : ℕ) • Y, h1⟩ : L) = ⟨Y, h⟩ := Subtype.ext (one_smul _ _)
  rw [e]; simp
theorem latticeCoord_basis (i : Fin R) : LatticeCoordinates.integralCoordinatesModPow L b p k ((b i : L) : Mx) = Pi.single i 1 := by
  rw [crd_of_mem b k (b i).2]
  funext j
  simp only [Subtype.coe_eta, Module.Basis.repr_self]
  by_cases h : j = i
  · subst h; simp
  · simp [h]
theorem cancel {n : ℕ} (hn : n.Coprime p) {u v : Fin R → ZMod (p ^ k)} (h : (n : ZMod (p ^ k)) • u = (n : ZMod (p ^ k)) • v) :
    u = v := by
  have hu := LatticeCoordinates.natCast_mul_inv_eq_one_of_coprime p k hn
  have := congrArg (fun x => ((n : ZMod (p ^ k)))⁻¹ • x) h
  simp only [smul_smul] at this
  rwa [mul_comm, hu, one_smul, one_smul] at this
end CoordinateBasisCancellation
end WeightedShifting
end
end
