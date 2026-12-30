import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.RegularAlgebraicForms
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwahoriSatake
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.LevelFixedVector
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.DistinctWeightsLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.IntegralModelGeometric
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.DegreeOnePlaces
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Mathlib.RingTheory.Nullstellensatz
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.SplitPrimeChebotarev
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.HeckePolynomials
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS LeviHeckeRing Spl IxG Kills hyperspecialAwayLevel cong IsSphG Ok GPt)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
def IsLevelOrder (s : Prop) {n : ℕ} (a : Pl F) (o : Pl F → Fin n → ℕ) : Prop :=
  ∀ w, w = a ∨ w = cP a → (s → ∀ i, o w i = 0) ∧ (¬ s → Function.Injective (o w))
def lev (n : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (a : Pl F) (o : Pl F → Fin n → ℕ) : Subgroup (GLq F n) :=
  cong n S m ⊓ ⨅ w, ⨅ _ : w = a ∨ w = cP a, (TameTaylorWilesSystems.Par w (o w)).comap ((localComponentGL w).comp (rationalToAdelicGL₅ F n))
abbrev maximalLevel (n : ℕ) (S : Finset (Pl F)) (a : Pl F) (o : Pl F → Fin n → ℕ) : Subgroup (GLq F n) := lev n S (fun _ => 0) a o
def Deep (p : ℕ) (a : Pl F) (k : ℕ) (m₀ m : Pl F → ℕ) : Prop := (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) ∧ m a = 0 ∧ m (cP a) = 0 ∧
  ∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → k * Module.finrank ℚ F ≤ m w
variable (ι : Ql p ≃+* ℂ)
def OvB (a : Pl F) (τ : F →+* ℂ) : Prop := OvT ι τ a ∨ OvT ι τ (cP a)
def cpt {n : ℕ} (γ : GLq F n) : (F →+* ℂ) → GL (Fin n) ℂ := fun τ => Matrix.GeneralLinearGroup.map τ γ
def IsAlgebraicLatticeAt {n : ℕ} (a : Pl F) {Γ : Subgroup (GLq F n)} {δ : Type} [Fintype δ] [DecidableEq δ] (W : Γ →* Matrix δ δ (Ol p)) : Prop :=
  ∃ (R : ((F →+* ℂ) → GL (Fin n) ℂ) →* Matrix δ δ ℂ) (m : ℕ) (P : δ → δ → MvPolynomial ((F →+* ℂ) × Fin n × Fin n) ℂ),
    (∀ x i j, R x i j * (∏ τ, (x τ).val.det) ^ m = eval (fun z => (x z.1).val z.2.1 z.2.2) (P i j)) ∧
    (∀ x, (∀ τ, OvB ι a τ → x τ = 1) → R x = 1) ∧ ∀ γ : Γ, (W γ).map (fun o => ι (o : Ql p)) = R (cpt γ.1)
def IsAlgebraicLatticeProdAt {b c : ℕ} (a : Pl F) {Γ₁ : Subgroup (GLq F b)} {Γ₂ : Subgroup (GLq F c)} {δ : Type} [Fintype δ] [DecidableEq δ]
    (W : Γ₁ × Γ₂ →* Matrix δ δ (Ol p)) : Prop :=
  ∃ (R : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ) →* Matrix δ δ ℂ) (m : ℕ)
    (P : δ → δ → MvPolynomial (((F →+* ℂ) × Fin b × Fin b) ⊕ ((F →+* ℂ) × Fin c × Fin c)) ℂ),
    (∀ x i j, R x i j * ((∏ τ, (x.1 τ).val.det) * ∏ τ, (x.2 τ).val.det) ^ m =
      eval (Sum.elim (fun z => (x.1 z.1).val z.2.1 z.2.2) fun z => (x.2 z.1).val z.2.1 z.2.2) (P i j)) ∧
    (∀ x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ), (∀ τ, OvB ι a τ → x.1 τ = 1 ∧ x.2 τ = 1) → R x = 1) ∧
    ∀ γ : Γ₁ × Γ₂, (W γ).map (fun o => ι (o : Ql p)) = R (cpt γ.1.1, cpt γ.2.1)
variable (p) in
def mRep {Γ δ : Type} [Group Γ] [Fintype δ] [DecidableEq δ] (k : ℕ) (W : Γ →* Matrix δ δ (Ol p)) :
    Representation (Ol p) Γ (δ → Ok p k) where
  toFun γ := (Matrix.toLin' ((W γ).map (algebraMap (Ol p) (Ok p k)))).restrictScalars (Ol p)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Matrix.map_mul]
abbrev TorsionLatticeCohomology {n : ℕ} {S : Finset (Pl F)} (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) {Γ Γ₀ : Subgroup (GLq F n)} (h : Γ ≤ Γ₀) {δ : Type}
    [Fintype δ] [DecidableEq δ] (W : Γ₀ →* Matrix δ δ (Ol p)) (k q : ℕ) :=
  AutomorphicCohomology.coefficientCohomology A (mRep p k (W.comp (Subgroup.inclusion h))) ((rationalToAdelicGL₅ F n).comp Γ.subtype) q
structure Eta (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) where
  q₀ : ℕ
  l : ℕ
  η : ZMod q₀ →* Ol p
  prime : q₀.Prime
  ne : q₀ ≠ p
  cop : l.Coprime p
  pos : 0 < l
  pow : ∀ x, x ≠ 0 → η x ^ l = 1
  mem : UnitaryTraceFormula.ovP F q₀ ⊆ S
variable {S : Finset (Pl F)}
def Eta.v (E : Eta p S) (w : Pl F) : Ol p := E.η (Ideal.absNorm w.asIdeal : ℕ)
abbrev Eta.W (E : Eta p S) : Type := {w : Spl S // E.v w.1 ^ 2 ≠ 1}
def Eta.IsDeepLevel (E : Eta p S) (m₀ : Pl F → ℕ) : Prop := ∀ w ∈ UnitaryTraceFormula.ovP F E.q₀, Module.finrank ℚ F ≤ m₀ w
def incV (E : Eta p S) (n : ℕ) : MvPolynomial E.W (Ol p) →ₐ[Ol p] HeckeRingGLAwayS p n S := aeval fun w => WeightedShifting.tv p n S w.1.1 1 true
def VBr (s : Prop) (E : Eta p S) (B N : ℕ) (a : Pl F) (z : E.W → Ol p) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (n : I → ℕ) (Q : ∀ i, Cusp F (Fin (n i + 1))) (wt : ∀ i, (F →+* ℂ) → Fin (n i + 1) → ℤ) (e : I → ℤ)
    (f : I → ℕ) (c : I → Ol p), (∀ i, UnitaryTraceFormula.Coh (wt i) (Q i) ∧ (Q i).IsRegularAlgebraicConjSelfDual ∧ UnitaryTraceFormula.SphIn (Q i) ∧ LevAt s (Q i) a ∧ |e i| ≤ B ∧
      n i + 1 ≤ N ∧ ∀ τ, OvB ι a τ → ∀ j, |wt i τ j| ≤ B) ∧
    ∀ᶠ w in cofinite, ι (z w) = ∑ i, ι (c i * E.v w.1.1 ^ f i : Ol p) * (SymplecticTransfer.qv w.1.1 : ℂ) ^ e i *
      UnitaryTraceFormula.ev w.1.1 (n i + 1) 1 (AutomorphicTensorProduct.sat ((Q i).loc w.1.1))
def familyVanishingIdeal {X J : Type} (z : J → X → Ol p) : Ideal (MvPolynomial X (Ol p)) := ⨅ i, RingHom.ker (eval (z i))
def vanishingIdealPower (E : Eta p S) (n : ℕ) (h : HeckeRingGLAwayS p n S) (N : ℕ) {J : Type} (z : J → E.W → Ol p) : Ideal (HeckeRingGLAwayS p n S) :=
  (Ideal.span {(p : HeckeRingGLAwayS p n S) * h} * (familyVanishingIdeal z).map (incV E n)) ^ N
def RootAt {n : ℕ} (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (ℓ : ℕ) (w : Pl F) (b : Bool) (x : Ql p) : Prop :=
  (UnitarySimilitudeShimura.hpoly n ℓ fun i => φ (WeightedShifting.tv p n S w i b)).IsRoot x
def Gen (n j ℓ : ℕ) (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) : Prop := ∀ w : Pl F, (ℓ : 𝓞 F) ∈ w.asIdeal →
  (∀ b x y, RootAt φ ℓ w b x → RootAt φ ℓ w b y → x ≠ ℓ * y) ∧
  ∀ (e : ℤ) x y, |(|e| - 2 * j)| ≤ 4 * n ^ 2 → RootAt φ ℓ w true x → RootAt φ ℓ (cP w) false y → x ≠ (ℓ : Ql p) ^ e * y
def IsGen (n j ℓ : ℕ) (h : HeckeRingGLAwayS p n S) : Prop := ∀ φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p, φ h ≠ 0 ↔ Gen n j ℓ φ
def Ell (E : Eta p S) (ℓ : ℕ) : Prop := ℓ.Prime ∧ MiddleDegreeVanishing.SplitsCompletelyIn F ℓ ∧ (ℓ : ZMod E.q₀) = 1 ∧ ∀ w ∈ S, (ℓ : 𝓞 F) ∉ w.asIdeal
structure StandingHypotheses (E₀ : Fld) (N : ℕ) (S : Finset (Pl F)) (a : Pl F) : Prop where
  base : UnitarySimilitudeShimura.Base F E₀
  bs : UnitaryTraceFormula.IsLargeCMField F (2 * N)
  spl : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S
  ov : UnitaryTraceFormula.ovP F p ⊆ S
  mem : a ∈ UnitaryTraceFormula.ovP F p
  half : 2 * (Finset.univ.filter fun τ => OvT ι τ a).card ≤ Fintype.card (AutomorphicRepresentationsGL.CP F)
def DsB (s : Prop) : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp F (Fin N)) (wt : (F →+* ℂ) → Fin N → ℤ)
  (S : Finset (Pl F)) (a : Pl F) (E : Eta p S), 0 < N → StandingHypotheses ι E₀ N S a → P.Wt wt → (∀ w ∉ S, (P.loc w).Sph) → LevAt s P a →
  ∃ B : ℕ, ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (z : J → E.W → Ol p), (∀ i, VBr ι s E B (2 * N) a (z i)) ∧
    ∀ t ∈ familyVanishingIdeal z, ‖aeval (fun w : E.W => ι.symm (UnitaryTraceFormula.ev w.1.1 N 1 (AutomorphicTensorProduct.sat (P.loc w.1.1)))) t‖ ≤ ‖(p : Ql p)‖ ^ m
def InteriorClassesIrreducibleWeight (s : Prop) (n : ℕ) : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (S : Finset (Pl F)) (a : Pl F), StandingHypotheses ι E₀ n S a →
  ∃ o : Pl F → Fin n → ℕ, IsLevelOrder s a o ∧ ∀ (lam : (F →+* ℂ) → Fin n → ℤ) (d : ℕ) (W : maximalLevel n S a o →* Matrix (Fin d) (Fin d) (Ol p)) (D : ℕ),
  (∀ τ, Antitone (lam τ)) → WeightedShifting.IsLatticeOfWeight ι a lam (maximalLevel n S a o) W → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ B : ℕ, ∀ m₀ : Pl F → ℕ, ∃ bad : Finset ℕ,
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∃ N : ℕ, ∀ (k : ℕ) (m : Pl F → ℕ), Deep p a k m₀ m →
  ∃ (Γ : Subgroup (GLq F n)) (m' : Pl F → ℕ) (h : Γ ≤ maximalLevel n S a o), Γ ≤ lev n S m a o ∧ (Γ.subgroupOf (lev n S m a o)).Normal ∧
    lev n S m' a o ≤ Γ ∧ Deep p a k m₀ m' ∧ ∀ A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S), IsSphG p A →
    ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S), (∀ i, IsSumOfPolarisedTwists ι s B a (x i).lam (2 * n)) ∧ ∀ q ≤ D, ∃ u : ℤ, (j : ℤ) ≤ |u| ∧ |u| ≤ j + n ∧
      ∀ t ∈ ((WeightedShifting.gI p ℓ (WeightedShifting.galoisPointVanishingIdeal p ι x)) ^ N).map (WeightedShifting.siegelSatake p n S u),
        ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
          (AutomorphicCohomology.coefficientModule A (mRep p k (W.comp (Subgroup.inclusion h))) ((rationalToAdelicGL₅ F n).comp Γ.subtype)) q, t • y = 0
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial Filter CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS LeviHeckeRing Spl IxG Kills hyperspecialAwayLevel cong IsSphG Ok GPt ParabolicLeviDatum Via)
open AutomorphicCohomology (coefficientCohomology)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
def NSt : Prop := ∀ (p : ℕ) [Fact p.Prime] (σ : Type) (f g : MvPolynomial σ (Ol p)),
  (∀ φ : MvPolynomial σ (Ol p) →ₐ[Ol p] Ql p, φ g = 0 → φ f = 0) → ∃ N c : ℕ, 0 < N ∧ g ∣ (p : MvPolynomial σ (Ol p)) ^ c * f ^ N
def ForallAuxiliaryPrimeData (Q : ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (S : Finset (Pl F)), Eta p S → Prop) : Prop :=
  UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (S : Finset (Pl F)) (E : Eta p S), (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → Q F p ι S E
def twE {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} (E : Eta p S) (n i : ℕ) :
    HeckeRingGLAwayS p n S →ₐ[Ol p] HeckeRingGLAwayS p n S :=
  aeval fun x => C (E.v x.1.1 ^ (if x.2.2 then i * (x.2.1 : ℕ) else (E.l - 1) * i * (x.2.1 : ℕ))) * X x
def GenericLocusProperties : Prop := ForallAuxiliaryPrimeData fun F _ _ p _ ι S E => (∀ T : Finset ℕ, ∃ ℓ, ℓ ∉ T ∧ Ell E ℓ) ∧ ∀ (ℓ j : ℕ), Ell E ℓ →
  (∀ n, ∃ h : HeckeRingGLAwayS p n S, IsGen n j ℓ h) ∧
  (∀ n (u : ℤ) i (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p), 0 < n → (j : ℤ) ≤ |u| → |u| ≤ j + n → Gen n j ℓ φ → φ (twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ))) ≠ 0) ∧
  ∀ b c (φ : LeviHeckeRing p b c S →ₐ[Ol p] Ql p), 0 < b → 0 < c → Gen (b + c) j ℓ (φ.comp (WeightedShifting.parabolicSatake p b c S)) →
    Gen b j ℓ (φ.comp (rename Sum.inl)) ∧ Gen c j ℓ (φ.comp (rename Sum.inr))
def CuspFormGenericForLargeShift : Prop := ForallAuxiliaryPrimeData fun F _ _ p _ ι S E => ∀ (n : ℕ) (P : Cusp F (Fin n)) (wt : (F →+* ℂ) → Fin n → ℤ), 0 < n → P.Wt wt →
  (∀ w ∉ S, (P.loc w).Sph) → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ ℓ, Ell E ℓ → Gen n j ℓ (WeightedShifting.thP p ι n S P)
def VirtualTracesFromGaloisPoints (s : Prop) : Prop := ForallAuxiliaryPrimeData fun F _ _ p _ ι S E => ∀ a : Pl F,
  (∀ (E₀ : Fld) (n B j : ℕ) (J : Type) [Fintype J] (x : J → GPt p ι E₀ (2 * n) S), 0 < n → (∀ i, IsSumOfPolarisedTwists ι s B a (x i).lam (2 * n)) →
    ∃ (J' : Type) (_ : Fintype J') (z : J' → E.W → Ol p), (∀ i, VBr ι s E (B + 2 * n + j) (2 * n) a (z i)) ∧ ∀ u : ℤ, |u| ≤ j + n →
      (familyVanishingIdeal z).map (incV E n) ≤ ⨆ i ∈ Finset.range E.l, ((WeightedShifting.galoisPointVanishingIdeal p ι x).map (WeightedShifting.siegelSatake p n S u)).map (twE E n i)) ∧
  ∀ (b c B N : ℕ) (J₁ J₂ : Type) [Fintype J₁] [Fintype J₂] (z₁ : J₁ → E.W → Ol p) (z₂ : J₂ → E.W → Ol p), 0 < b → 0 < c →
    (∀ i, VBr ι s E B N a (z₁ i)) → (∀ i, VBr ι s E B N a (z₂ i)) →
    ∃ (J' : Type) (_ : Fintype J') (z : J' → E.W → Ol p), (∀ i, VBr ι s E (B + c) N a (z i)) ∧
      ((familyVanishingIdeal z).map (incV E (b + c))).map (WeightedShifting.parabolicSatake p b c S) ≤
        ((familyVanishingIdeal z₁).map (incV E b)).map (rename Sum.inl) ⊔ ((familyVanishingIdeal z₂).map (incV E c)).map (rename Sum.inr)
abbrev Inc (b R : ℕ) : Type := {e : Fin b → Fin R // StrictMono e}
def FaceVanishingWithCoefficients : Prop := ∀ (S T Λ ΓP ΓM 𝔊 𝔓 𝔐 N : Type) [CommRing S] [CommRing T] [Algebra S T] [CommRing Λ] [Group ΓP] [Group ΓM]
  [Group 𝔊] [Group 𝔓] [Group 𝔐] [AddCommGroup N] [Module S N] (π : ΓP →* ΓM) (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐) (j : 𝔓 →* 𝔊)
  (pr : 𝔓 →* 𝔐) (K : Subgroup 𝔊) (a : (Level.triv S K).Act T) (o : T → MonoidAlgebra S 𝔓)
  (aM : (Level.triv S ((K.comap j).map pr)).Act T) (p k R : ℕ) (y : ΓP → Fin R → Λ) (A : ΓM →* Matrix (Fin R) (Fin R) Λ)
  (φ : Λ → S) (ρ : Representation S ΓM N) (I : Ideal T) (n : ℕ),
  p.Prime → (p : Λ) ^ k = 0 → Via φ N → Function.Injective j → (∀ g, ∃ h, (j h)⁻¹ * g ∈ K) →
  (∀ t, a.op t - MonoidAlgebra.mapDomain j (o t) ∈ (Level.triv S K).ideal) →
  (∀ t, aM.op t - MonoidAlgebra.mapDomain pr (o t) ∈ (Level.triv S ((K.comap j).map pr)).ideal) →
  (∀ g h, y (g * h) = y g + A (π g) *ᵥ y h) → ParabolicLeviDatum ιP ιM π pr (K.comap j) p y →
  (∀ b ≤ n, ∀ ρ' : Representation S ΓM (Inc b R → N),
    (∀ γ f e', ρ' γ f e' = ∑ e : Inc b R, φ ((A γ⁻¹).submatrix e.1 e'.1).det • ρ γ (f e)) → ∀ i ≤ n, Kills I (coefficientCohomology aM ρ' ιM i)) →
  Kills (I ^ (n + 1)) (coefficientCohomology a (ρ.comp π) (j.comp ιP) n)
def ProductAnnihilationWithCoefficients : Prop := ∀ (S T₁ T₂ T 𝒢₁ 𝒢₂ Γ₁ Γ₂ N : Type) [CommRing S] [CommRing T₁] [Algebra S T₁] [CommRing T₂] [Algebra S T₂]
  [CommRing T] [Algebra S T] [Group 𝒢₁] [Group 𝒢₂] [Group Γ₁] [Group Γ₂] [AddCommGroup N] [Module S N] (K₁ : Subgroup 𝒢₁)
  (K₂ : Subgroup 𝒢₂) (ι₁ : Γ₁ →* 𝒢₁) (ι₂ : Γ₂ →* 𝒢₂) (a₁ : (Level.triv S K₁).Act T₁) (a₂ : (Level.triv S K₂).Act T₂)
  (b : (Level.triv S (K₁.prod K₂)).Act T) (f₁ : T₁ →+* T) (f₂ : T₂ →+* T) (I₁ : Ideal T₁) (I₂ : Ideal T₂)
  (ρ : Representation S (Γ₁ × Γ₂) N) (n : ℕ),
  (∀ t, b.op (f₁ t) - MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢₁ 𝒢₂) (a₁.op t) ∈ (Level.triv S (K₁.prod K₂)).ideal) →
  (∀ t, b.op (f₂ t) - MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢₁ 𝒢₂) (a₂.op t) ∈ (Level.triv S (K₁.prod K₂)).ideal) →
  (∀ j ≤ n, Kills I₁ (coefficientCohomology a₁ (ρ.comp (MonoidHom.inl Γ₁ Γ₂)) ι₁ j)) → (∀ j ≤ n, Kills I₂ (coefficientCohomology a₂ (ρ.comp (MonoidHom.inr Γ₁ Γ₂)) ι₂ j)) →
  Kills ((I₁.map f₁ ⊔ I₂.map f₂) ^ (2 * n + 2)) (coefficientCohomology b ρ (ι₁.prodMap ι₂) n)
def CoefficientDevissage : Prop := ∀ (p : ℕ) [Fact p.Prime] (T 𝒢 Γ δ : Type) [CommRing T] [Algebra (Ol p) T] [Group 𝒢] [Group Γ] [Fintype δ] [DecidableEq δ]
  (L : Level (Ol p) 𝒢) (a : L.Act T) (ι : Γ →* 𝒢) (W : Γ →* Matrix δ δ (Ol p)) (I : Ideal T) (k n : ℕ),
  (∀ (J : Type) [Fintype J] (ε : J → Type) [∀ i, Fintype (ε i)] [∀ i, DecidableEq (ε i)] (V : ∀ i, Γ →* Matrix (ε i) (ε i) (Ol p))
    (X : ∀ i, Matrix (ε i) δ (Ol p)) (Y : ∀ i, Matrix δ (ε i) (Ol p)) (c : ℕ), (∀ i γ, X i * W γ = V i γ * X i ∧ W γ * Y i = Y i * V i γ) →
    ∑ i, Y i * X i = (p : Ol p) ^ c • (1 : Matrix δ δ (Ol p)) → (∀ i, Kills I (coefficientCohomology a (mRep p k (V i)) ι n)) →
    Kills (Ideal.span {(p : T) ^ c} * I) (coefficientCohomology a (mRep p k W) ι n)) ∧
  ∀ (V : Γ →* Matrix δ δ (Ol p)) (β : δ → ℕ), (∀ γ i j, (β i = β j → W γ i j = V γ i j) ∧ (β i ≠ β j → V γ i j = 0) ∧ (β j < β i → W γ i j = 0)) →
    Kills I (coefficientCohomology a (mRep p k V) ι n) → Kills (I ^ (Fintype.card δ + 1)) (coefficientCohomology a (mRep p k W) ι n)
def ForallPlaceData (Q : ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (S : Finset (Pl F)), Pl F → Prop) : Prop :=
  UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (S : Finset (Pl F)) (a : Pl F), (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → a ∈ UnitaryTraceFormula.ovP F p → Q F p ι S a
abbrev firstBlockOrders {F : Fld} [NumberField F] {b c : ℕ} (o : Pl F → Fin (b + c) → ℕ) : Pl F → Fin b → ℕ := fun w i => o w (Fin.castAdd c i)
abbrev oR {F : Fld} [NumberField F] {b c : ℕ} (o : Pl F → Fin (b + c) → ℕ) : Pl F → Fin c → ℕ := fun w i => o w (Fin.natAdd b i)
def IsDiagonalBlockPair {F : Fld} [NumberField F] {b c : ℕ} (γ : GLq F (b + c)) (x₁ : GLq F b) (x₂ : GLq F c) : Prop :=
  (x₁.val = fun i j => γ.val (Fin.castAdd c i) (Fin.castAdd c j)) ∧ x₂.val = fun i j => γ.val (Fin.natAdd b i) (Fin.natAdd b j)
def LevelBasicProperties₂ : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (n : ℕ) (o : Pl F → Fin n → ℕ) (m m' : Pl F → ℕ), (∀ w, m w ≤ m' w) →
  lev n S m' a o ≤ lev n S m a o ∧ ((lev n S m' a o).subgroupOf (lev n S m a o)).Normal
def StandardOrderParahorics : Prop := ∀ (F : Fld) [NumberField F] (w : Pl F) (n : ℕ), TameTaylorWilesSystems.Par w (fun _ : Fin n => 0) = SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧
  TameTaylorWilesSystems.Par w (fun i : Fin n => i.val) = AutomorphicRepresentationsGL.Iw w n
def Brn : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (b c : ℕ) (o : Pl F → Fin (b + c) → ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (W : maximalLevel (b + c) S a o →* Matrix δ δ (Ol p)), IsAlgebraicLatticeAt ι a W →
  ∃ (W' : ↥(maximalLevel (b + c) S a o ⊓ AutomorphicCohomology.parJ F (b + c) b) →* Matrix δ δ (Ol p)) (V : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix δ δ (Ol p))
    (X Y : Matrix δ δ (Ol p)) (e : ℕ) (β : δ → ℕ), IsAlgebraicLatticeProdAt ι a V ∧ Y * X = (p : Ol p) ^ e • (1 : Matrix δ δ (Ol p)) ∧
    (∀ x i j, β i ≠ β j → V x i j = 0) ∧ ∀ γ, X * W ⟨γ.1, γ.2.1⟩ = W' γ * X ∧ W ⟨γ.1, γ.2.1⟩ * Y = Y * W' γ ∧ (∀ i j, β j < β i → W' γ i j = 0) ∧
      ∀ x, IsDiagonalBlockPair γ.1 x.1.1 x.2.1 → ∀ i j, β i = β j → W' γ i j = V x i j
def AlgebraicLatticeClosure₂ : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (b c : ℕ) (Γ₁ : Subgroup (GLq F b)) (Γ₂ : Subgroup (GLq F c)) (δ : Type) [Fintype δ]
  [DecidableEq δ] (V : Γ₁ × Γ₂ →* Matrix δ δ (Ol p)), IsAlgebraicLatticeProdAt ι a V →
  IsAlgebraicLatticeAt ι a (V.comp (MonoidHom.inl _ _)) ∧ IsAlgebraicLatticeAt ι a (V.comp (MonoidHom.inr _ _)) ∧
  ∀ (R r : ℕ) (A : Γ₁ × Γ₂ →* Matrix (Fin R) (Fin R) (Ol p)), IsAlgebraicLatticeProdAt ι a A → ∃ V' : Γ₁ × Γ₂ →* Matrix (Inc r R × δ) (Inc r R × δ) (Ol p),
    IsAlgebraicLatticeProdAt ι a V' ∧ ∀ x e' i e j, V' x (e', i) (e, j) = ((A x⁻¹).submatrix e.1 e'.1).det * V x i j
def IrreducibleWeightDecomposition : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (n : ℕ) (o : Pl F → Fin n → ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (W : maximalLevel n S a o →* Matrix δ δ (Ol p)), IsAlgebraicLatticeAt ι a W →
  ∃ (r : ℕ) (d : Fin r → ℕ) (lam : Fin r → (F →+* ℂ) → Fin n → ℤ) (V : ∀ i, maximalLevel n S a o →* Matrix (Fin (d i)) (Fin (d i)) (Ol p))
    (X : ∀ i, Matrix (Fin (d i)) δ (Ol p)) (Y : ∀ i, Matrix δ (Fin (d i)) (Ol p)) (e : ℕ),
    (∀ i, (∀ τ, Antitone (lam i τ)) ∧ WeightedShifting.IsLatticeOfWeight ι a (lam i) (maximalLevel n S a o) (V i) ∧ IsAlgebraicLatticeAt ι a (V i) ∧
      ∀ γ, X i * W γ = V i γ * X i ∧ W γ * Y i = Y i * V i γ) ∧ ∑ i, Y i * X i = (p : Ol p) ^ e • (1 : Matrix δ δ (Ol p))
def UnipotentCrossedHomAtLevel : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (b c : ℕ) (o : Pl F → Fin (b + c) → ℕ), 0 < b → 0 < c →
  ∃ (R : ℕ) (A : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix (Fin R) (Fin R) ℤ_[p]),
    (∃ A' : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix (Fin R) (Fin R) (Ol p), IsAlgebraicLatticeProdAt ι a A' ∧
      ∀ x i j, (A' x i j : Ql p) = algebraMap ℚ_[p] (Ql p) (A x i j)) ∧
    ∀ (k : ℕ) (m₀ m : Pl F → ℕ) (σ : Finset ℕ) (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b →* GLa F b × GLa F c), 0 < k → Deep p a k m₀ m →
      AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection b c pj →
      ∃ (ιP : ↥(lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b)
        (π : ↥(lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))) →*
          ↥(lev b S m a (firstBlockOrders o)) × ↥(lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ))
        (y : ↥(lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))) → Fin R → ZMod (p ^ k)),
        (∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (b + c) γ.1) ∧ (∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) ∧
        (∀ g h x, x.1.1 = (π g).1.1 → x.2.1 = (π g).2.1 → y (g * h) = y g + (A x).map (PadicInt.toZModPow k) *ᵥ y h) ∧
        ParabolicLeviDatum ιP (((rationalToAdelicGL₅ F b).comp (lev b S m a (firstBlockOrders o)).subtype).prodMap ((rationalToAdelicGL₅ F c).comp (lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ).subtype))
          π pj ((hyperspecialAwayLevel p (b + c) S).K.comap (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b).subtype) p y
def OrderChangeAndFlagStabilisers (s : Prop) : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (n : ℕ) (o : Pl F → Fin n → ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (W : maximalLevel n S a o →* Matrix δ δ (Ol p)), IsLevelOrder s a o → IsAlgebraicLatticeAt ι a W →
  (∀ o', IsLevelOrder s a o' → ∃ W' : maximalLevel n S a o' →* Matrix δ δ (Ol p), IsAlgebraicLatticeAt ι a W' ∧ ∀ m (h : lev n S m a o ≤ maximalLevel n S a o)
    (h' : lev n S m a o' ≤ maximalLevel n S a o') (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) k q (I : Ideal (HeckeRingGLAwayS p n S)), m a = 0 → m (cP a) = 0 →
    Kills I (TorsionLatticeCohomology A h' W' k q) → Kills I (TorsionLatticeCohomology A h W k q)) ∧
  ∃ (J : Type) (_ : Fintype J) (o' : J → Pl F → Fin n → ℕ) (W' : ∀ i, maximalLevel n S a (o' i) →* Matrix δ δ (Ol p)),
    (∀ i, IsLevelOrder s a (o' i) ∧ IsAlgebraicLatticeAt ι a (W' i)) ∧ ∀ (m : Pl F → ℕ) (Γ : Subgroup (GLq F n)) (h : Γ ≤ maximalLevel n S a o)
      (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k q : ℕ) (Fl : Finset (Submodule F (Fin n → F))), m a = 0 → m (cP a) = 0 → lev n S m a o ≤ Γ →
      Fl.Nonempty → (∀ U ∈ Fl, U ≠ ⊤ ∧ U ≠ ⊥) → (∀ U ∈ Fl, ∀ U' ∈ Fl, U ≤ U' ∨ U' ≤ U) →
      ∃ (i : J) (σ : Finset ℕ), σ.Nonempty ∧ (∀ j ∈ σ, 0 < j ∧ j < n) ∧
        ∀ (h' : lev n S m a (o' i) ⊓ AutomorphicCohomology.standardParabolic F n σ ≤ maximalLevel n S a (o' i)) (I : Ideal (HeckeRingGLAwayS p n S)), (∀ j ≤ q, Kills I (TorsionLatticeCohomology A h' (W' i) k j)) →
          Kills (I ^ (q + 1)) (groupCohomology (Rep.res (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl).subtype
            (AutomorphicCohomology.coefficientModule A (mRep p k (W.comp (Subgroup.inclusion h))) ((rationalToAdelicGL₅ F n).comp Γ.subtype))) q)
def TwI : Prop := ForallAuxiliaryPrimeData fun F _ _ p _ ι S E => ∀ (n : ℕ) (m : Pl F → ℕ) (Γ : Subgroup (GLq F n)) (N : Type) [AddCommGroup N] [Module (Ol p) N]
  (ρ : Representation (Ol p) Γ N) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (q i : ℕ) (t : HeckeRingGLAwayS p n S), E.IsDeepLevel m → Γ ≤ cong n S m → IsSphG p A →
  (∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
    (AutomorphicCohomology.coefficientModule A ρ ((rationalToAdelicGL₅ F n).comp Γ.subtype)) q, t • y = 0) →
  ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily (AutomorphicCohomology.coefficientModule A ρ ((rationalToAdelicGL₅ F n).comp Γ.subtype)) q, twE E n i t • y = 0
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial Filter CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS LeviHeckeRing Spl IxG Kills hyperspecialAwayLevel cong IsSphG Ok GPt ParabolicLeviDatum Via)
open AutomorphicCohomology (coefficientCohomology)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
def FaceControl (s : Prop) {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {S : Finset (Pl F)} (E : Eta p S) (a : Pl F)
    (n M : ℕ) (o : Pl F → Fin n → ℕ) {δ : Type} [Fintype δ] [DecidableEq δ] (W : maximalLevel n S a o →* Matrix δ δ (Ol p)) (D : ℕ)
    (Q : Finset ℕ → Prop) : Prop :=
  ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ B : ℕ, ∀ m₀ : Pl F → ℕ, E.IsDeepLevel m₀ → ∃ bad : Finset ℕ, ∀ ℓ, ℓ ∉ bad → Ell E ℓ → ∀ h : HeckeRingGLAwayS p n S, IsGen n j ℓ h →
    ∃ N : ℕ, ∀ (k : ℕ) (m : Pl F → ℕ), 0 < k → Deep p a k m₀ m → ∀ A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S), IsSphG p A →
      ∃ (J : Type) (_ : Fintype J) (z : J → E.W → Ol p), (∀ i, VBr ι s E B M a (z i)) ∧ ∀ σ, Q σ → σ ⊆ Finset.range n →
        ∀ (hl : lev n S m a o ⊓ AutomorphicCohomology.standardParabolic F n σ ≤ maximalLevel n S a o), ∀ q ≤ D, Kills (vanishingIdealPower E n h N z) (TorsionLatticeCohomology A hl W k q)
def TGq (s : Prop) (n : ℕ) (Q : Finset ℕ → Prop) : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (S : Finset (Pl F)) (a : Pl F) (E : Eta p S)
  (o : Pl F → Fin n → ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (W : maximalLevel n S a o →* Matrix δ δ (Ol p)) (D : ℕ),
  StandingHypotheses ι E₀ n S a → IsLevelOrder s a o → IsAlgebraicLatticeAt ι a W → FaceControl s ι E a n (2 * n) o W D Q
def TGw (s : Prop) (n : ℕ) : Prop := TGq s n fun _ => True
def TGf (s : Prop) (n : ℕ) : Prop := TGq s n fun σ => ∃ j ∈ σ, 0 < j
def EmptyFaceVirtualTrace (s : Prop) (n : ℕ) : Prop := TGq s n fun σ => σ = ∅
def FaceFromLeviFactors : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (b c : ℕ) (o : Pl F → Fin (b + c) → ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (W : maximalLevel (b + c) S a o →* Matrix δ δ (Ol p)) (D : ℕ), 0 < b → 0 < c → IsAlgebraicLatticeAt ι a W →
  ∃ (J : Type) (_ : Fintype J) (ε : J → Type) (_ : ∀ i, Fintype (ε i)) (_ : ∀ i, DecidableEq (ε i))
    (V₁ : ∀ i, maximalLevel b S a (firstBlockOrders o) →* Matrix (ε i) (ε i) (Ol p)) (V₂ : ∀ i, maximalLevel c S a (oR o) →* Matrix (ε i) (ε i) (Ol p)) (e r : ℕ),
    (∀ i, IsAlgebraicLatticeAt ι a (V₁ i) ∧ IsAlgebraicLatticeAt ι a (V₂ i)) ∧ ∀ (k : ℕ) (m₀ m : Pl F → ℕ) (σ : Finset ℕ) (A : (hyperspecialAwayLevel p (b + c) S).Act (HeckeRingGLAwayS p (b + c) S))
      (A₁ : (hyperspecialAwayLevel p b S).Act (HeckeRingGLAwayS p b S)) (A₂ : (hyperspecialAwayLevel p c S).Act (HeckeRingGLAwayS p c S)) (I₁ : Ideal (HeckeRingGLAwayS p b S)) (I₂ : Ideal (HeckeRingGLAwayS p c S))
      (h : lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·))) ≤ maximalLevel (b + c) S a o)
      (h₁ : lev b S m a (firstBlockOrders o) ⊓ AutomorphicCohomology.standardParabolic F b ∅ ≤ maximalLevel b S a (firstBlockOrders o)) (h₂ : lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ ≤ maximalLevel c S a (oR o)),
      0 < k → Deep p a k m₀ m → IsSphG p A → IsSphG p A₁ → IsSphG p A₂ →
      (∀ i, ∀ j ≤ D, Kills I₁ (TorsionLatticeCohomology A₁ h₁ (V₁ i) k j) ∧ Kills I₂ (TorsionLatticeCohomology A₂ h₂ (V₂ i) k j)) → ∀ q ≤ D,
      Kills (Ideal.span {(p : HeckeRingGLAwayS p (b + c) S) ^ e} * ((I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)).comap (WeightedShifting.parabolicSatake p b c S)) ^ r)
        (TorsionLatticeCohomology A h W k q)
def CuspFormEigenclassAtLevel (s : Prop) : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (n : ℕ) (P : Cusp F (Fin n)) (wt : (F →+* ℂ) → Fin n → ℤ), 0 < n → P.Wt wt →
  (∀ w ∉ S, (P.loc w).Sph) → LevAt s P a → (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ UnitaryTraceFormula.ovP F q ⊆ S) →
  ∃ (o : Pl F → Fin n → ℕ) (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (W : maximalLevel n S a o →* Matrix δ δ (Ol p)) (D : ℕ) (m₁ : Pl F → ℕ),
    IsLevelOrder s a o ∧ IsAlgebraicLatticeAt ι a W ∧ ∀ m₀ : Pl F → ℕ, (∀ w, m₁ w ≤ m₀ w) → ∃ c k₀ : ℕ, ∀ k ≥ k₀, ∀ m, Deep p a k m₀ m →
      ∀ (h : lev n S m a o ⊓ AutomorphicCohomology.standardParabolic F n ∅ ≤ maximalLevel n S a o) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), IsSphG p A → ∀ I : Ideal (HeckeRingGLAwayS p n S),
        (∀ j ≤ D, Kills I (TorsionLatticeCohomology A h W k j)) → ∀ t ∈ I, ‖WeightedShifting.thP p ι n S P t‖ ^ (D + 1) ≤ ‖(p : Ql p)‖ ^ (k - c)
def ParabolicAnnihilationOfInputs : Prop := WeightedShifting.AltCoh → WeightedShifting.GlobalSatakeParabolic → WeightedShifting.LocalIwasawaDecomposition₂ → AutomorphicCohomology.CohIso → AutomorphicCohomology.ResAct → FaceVanishingWithCoefficients → ProductAnnihilationWithCoefficients → CoefficientDevissage → LevelBasicProperties₂ → Brn → AlgebraicLatticeClosure₂ → UnipotentCrossedHomAtLevel → FaceFromLeviFactors
def BoundaryVirtualTraceInduction : Prop := ∀ s n, WeightedShifting.SphericalOperatorsAct → NSt → GenericLocusProperties → VirtualTracesFromGaloisPoints s → FaceFromLeviFactors → (∀ n' < n, 0 < n' → TGw s n') → TGf s n
def FullLevelVirtualTraceOfInterior : Prop := ∀ s n, 0 < n → IntegralDuality.BdK → WeightedShifting.HochschildSerreIdealPower → AutomorphicCohomology.CohIso → NSt → GenericLocusProperties → VirtualTracesFromGaloisPoints s → CoefficientDevissage → LevelBasicProperties₂ → IrreducibleWeightDecomposition → OrderChangeAndFlagStabilisers s → TwI → InteriorClassesIrreducibleWeight s n →
  TGf s n → EmptyFaceVirtualTrace s n
def VirtualTraceRankInduction : Prop := ∀ s, (∀ n, (∀ n' < n, 0 < n' → TGw s n') → TGf s n) → (∀ n, 0 < n → TGf s n → EmptyFaceVirtualTrace s n) → ∀ n, 0 < n → TGw s n
def EigenclassExistenceOfInputs : Prop := ∀ s, AutomorphicCohomology.A2i → AutomorphicCohomology.CohIso → AutomorphicCohomology.HighestWeightDecomposition → IntegralDuality.BaseCh → IntegralDuality.FinTop → IntegralDuality.ShP → IntegralDuality.PartGL → IntegralDuality.GeneralLinearGeometricData → IntegralDuality.GeometricDatumSLevel → IntegralDuality.CongruenceTorsionFree →
  IntegralDuality.ValuationNoetherianCoherent → IntegralDuality.ValuationAdicallyClosedSubmodules → IntegralDuality.CohomologyInvertingP → WeightedShifting.HochschildSerreIdealPower → LevelBasicProperties₂ → CuspFormEigenclassAtLevel s
def VirtualTraceConsequence : Prop := ∀ s, WeightedShifting.SphericalOperatorsAct → GenericLocusProperties → CuspFormGenericForLargeShift → CuspFormEigenclassAtLevel s → (∀ n, 0 < n → TGw s n) → DsB s
def CuspFormGenericityOfPurity : Prop := WeightedShifting.PureSat → CuspFormGenericForLargeShift
def DecompositionOfHighestWeight : Prop := AutomorphicCohomology.HighestWeightDecomposition → IrreducibleWeightDecomposition
def PolarisedRegularInWeightBox (s : Prop) : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (N B n : ℕ) (a : Pl F) (v : UnitarySimilitudeShimura.Over F a) (Q : Cusp F (Fin (n + 1)))
  (wt : (F →+* ℂ) → Fin (n + 1) → ℤ), a ∈ UnitaryTraceFormula.ovP F p → GoodN (F := F) ι s N → n + 1 ≤ N → UnitaryTraceFormula.Coh wt Q → Q.IsRegularAlgebraicConjSelfDual → UnitaryTraceFormula.SphIn Q → LevAt s Q a →
  (∀ τ, OvB ι a τ → ∀ j, |wt τ j| ≤ B) → ∃ r : Rep (n + 1) (Ol p), IsAttachedAlmostEverywhere ι Q r ∧ RegAt s (-(B : ℤ)) (B + N) F v.P r
def EtaWithGaloisCharacterExists : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (T : Finset ℕ) (S₀ : Finset (Pl F)), (∀ w ∈ S₀, cP w ≠ w ∧ cP w ∈ S₀) →
  ∃ (S : Finset (Pl F)) (E : Eta p S) (χ : G →* (Ol p)ˣ) (K : Fld), S₀ ⊆ S ∧ (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) ∧ E.q₀ ∉ T ∧
    FiniteDimensional ℚ K ∧ F ≤ K ∧ (∀ g ∈ Gal F, g ∈ Gal K ↔ χ g = 1) ∧ (∀ g, χ g ^ 2 = 1 → χ g = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc F P ≤ Gal K) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (E.q₀ : Zb) ∈ P → ∀ g ∈ Gal F, ∃ s ∈ Ine P ⊓ Gal F, χ s = χ g) ∧ (∃ g ∈ Gal F, χ g ≠ 1) ∧
    ∀ w ∉ S, ∀ (v : UnitarySimilitudeShimura.Over F w) φ, IsFrob F v.P φ → (χ φ⁻¹ : Ol p) = E.v w
def CrystallineRegularOfPolarised : Prop := UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.PlaceSplittingProperties → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → Glue → EichlerShimuraIwahori.EsW → GeoPol → PolarisedRegularInWeightBox True
def SemistableRegularOfPolarised : Prop := UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.PlaceSplittingProperties → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → Glue → LocalDeRhamSenInputs → EichlerShimuraIwahori.EsW → CuspFormPointExists → SemistableCompatibility.T.LocalGlobalIwahoriDefinite → GeoPol → PolarisedRegularInWeightBox False
def AlgebraLimitTheorem (s : Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (lo hi : ℤ) (k : Fld) [NumberField k] (P : Ideal Zb) (ρ : Rep d (Ol p)) (u : Ql p),
  lo ≤ hi → P.IsMaximal → (p : Zb) ∈ P → IsRep (Gal k) ρ → Irr (Gal k) (gen ρ) → u ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)), (∀ j, IsRep (Gal k) (σ j) ∧ RegAt s lo hi k P (σ j)) ∧
    ∀ c : G →₀ Ql p, (∀ g ∈ c.support, g ∈ Gal k ∧ ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g x => x • (gen (σ j) g).val) = 0) →
      ∀ i j, ‖(u • c.sum fun g x => x • (gen ρ g).val) i j‖ ≤ ‖(p : Ql p)‖ ^ m) → RegAt s lo hi k P ρ
def GeometricRegularOfLimit : Prop := ∀ s, UnitaryTraceFormula.PlaceSplittingProperties → FramedDeformation.CrystallineBox.TQs → EtaWithGaloisCharacterExists → DsB s → PolarisedRegularInWeightBox s → AlgebraLimitTheorem s → ConstituentsRegularOverGoodField s
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.RegularWeightSphericalPlace
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem exists_isAttachedAlmostEverywhere_of_racsdc (I : SpectralInputs) (hG : WeakGaloisRepresentationsOfCuspForms) {N : ℕ} (hN : 0 < N) {Q : Cusp F (Fin N)} (hQ : Q.IsRegularAlgebraicConjSelfDual) :
    ∃ r : Rep N (Ol p), IsAttachedAlmostEverywhere ι Q r := by
  obtain ⟨r, h1, h2, -, h4⟩ := hG F p ι N Q hN hQ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGl, -⟩ := I
  have hs : ∀ᶠ w in cofinite, ((AutomorphicTensorProduct.cf Q hN).f.loc w).Sph := BaseChangeAndInduction.UnitarityOfLifts.glob_sph hGl (AutomorphicTensorProduct.cf Q hN)
  have hf : ∀ᶠ w in cofinite, w ∉ ovP F p :=
    eventually_cofinite.2 (by simpa only [not_not, Set.ofPred_mem_eq] using AttachedGaloisRepresentation.finite_placesOver₄ (k := F) (p := p))
  refine ⟨r, h1, h2, ?_⟩
  filter_upwards [hs, hf] with w e1 e2
  exact fun v => h4 w v e2 e1

theorem exW_strictAnti_of_antitone {n : ℕ} {a : Fin (n + 1) → ℤ} (h : Antitone a) : StrictAnti (exW a) := by
  intro i j hij
  have e := h hij.le
  have hi := i.isLt
  have hj := j.isLt
  have : i.val < j.val := hij
  simp only [exW]
  omega

theorem semistable_of_crystalline₂ (L : SemistableCompatibility.T.SemistableRepLaws p) {n : ℕ} {k : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (h : PadicHodge.cris n p k P r) :
    PadicHodge.sst n p k P r :=
  ⟨h.1, fun j hj => L.cris _ _ _ (h.2 j hj)⟩

theorem reg_of {s : Prop} {N B n : ℕ} {a : Pl F} (v : UnitarySimilitudeShimura.Over F a) {wt : (F →+* ℂ) → Fin (n + 1) → ℤ}
    {r : Rep (n + 1) (Ol p)} (hw : ∀ τ, Antitone (wt τ)) (hn : n + 1 ≤ N) (hB : ∀ τ, OvB ι a τ → ∀ j, |wt τ j| ≤ B)
    (hE : ExD ι wt v.P r) (hc : s → PadicHodge.cris (n + 1) p F v.P r) (hs : PadicHodge.sst (n + 1) p F v.P r) :
    RegAt s (-(B : ℤ)) (B + N) F v.P r := by
  refine ⟨hc, hs, _, hE, fun j hj => ⟨Finset.univ.nodup.map (exW_strictAnti_of_antitone (hw _)).injective, fun x hx => ?_⟩⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  have hb := abs_le.1 (hB (emb ι F j) (Or.inl (WeightGapFrobenius.ovT_of_induces v hj)) i)
  have hi := i.isLt
  simp only [exW]
  omega

theorem sph_of_fix {Q : Cusp F (Fin (0 + 1))} {w : Pl F} (h : AutomorphicRepresentationsGL.Fixes (Q.loc w) (AutomorphicRepresentationsGL.Iw w (0 + 1))) : (Q.loc w).Sph := by
  obtain ⟨y, hy, hk⟩ := h
  refine ⟨y, hy, fun g hg => hk g (Subgroup.subset_closure ⟨hg, fun a b hab => ?_⟩)⟩
  have ha := a.isLt
  have : b.val < a.val := hab
  omega

end NonPolarizableAndCovers.J.RegularWeightSphericalPlace
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge NonPolarizableAndCovers.GenericFibreOfIntegralRep NonPolarizableAndCovers.CyclotomicLocalWeights NonPolarizableAndCovers.CharacterTwistCoefficients NonPolarizableAndCovers.TwistWeightsNodup NonPolarizableAndCovers.LimitCoefficientSum

noncomputable section
namespace NonPolarizableAndCovers.J.CrystallineLimitRegularity
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem local_data_of_crystalline_twist (hS : SenCrystallineLattices p) {σ : Rep n (Ol p)} {k : Fld} [NumberField k] {P : Ideal Zb} {M : LocalLiftingRing.HodgeTateWeightFamily p} {lo hi : ℤ}
    (hl : lo ≤ hi) (hr : IsRep (Gal k) σ) (hs : PadicHodge.cris n p k P σ) (hd : PadicHodge.deRhamWithHodgeTateWeights n p k P σ M)
    (hb : ∀ j, LocalLiftingRing.Induces j P → ∀ x ∈ M j, lo ≤ x ∧ x ≤ hi) {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j P) :
    InC p (localGaloisComap j k P) (fun _ ρ => BreuilKisin.IsCrystallineWithBasis (localGaloisComap j k P) ρ (hi - lo).toNat) (twL lo (localPullbackRep j σ)) ∧
      IsHodgeTateLocal (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) ∧
      HasHT (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) 1 ((M j).map (· - lo)) ∧ IsIntegralRepOn (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) := by
  have hI : IsIntegralRepOn (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) := IsIntegralRepOn.tw (fun g _ a b => gen_le σ _ a b) lo
  have hw := wt_of hd hb hj
  have hsw : PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) (Set.Icc 0 ((hi - lo).toNat : ℤ)) := by
    obtain ⟨h1, -, -, h4⟩ := (local_admissibility_laws p).twist n (localGaloisComap j k P) (localPullbackRep j σ) (twL lo (localPullbackRep j σ)) lo
      fun g _ => tateTwist_val lo _ g
    refine ⟨h1 (hs.2 j hj), fun γ i hi0 => ?_⟩
    rw [h4] at hi0
    obtain ⟨a, b⟩ := hw γ (i + lo) hi0
    rw [Int.toNat_of_nonneg (sub_nonneg.2 hl)]
    exact ⟨by linarith, by linarith⟩
  have hdr := (hd.2 j hj)
  have hH := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hdr.1
  have hR : IsRepL (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) := rep_tw lo (isRep_local_pullback hj hr)
  refine ⟨(hS _ _ (isOpen_localSubgroup₃ hj)).2 n _ hI hsw, ⟨hR, fun γ => ?_⟩, hasHT_of_epsL_zpow_twist (local_admissibility_laws p) lo
    (fun g _ => tateTwist_val lo _ g) hdr.2, hI⟩
  obtain ⟨M', hc, hM'⟩ := hH.2 γ
  exact ⟨M'.map (· - lo), by rw [Multiset.card_map, hc], hasHT_of_epsL_zpow_twist (local_admissibility_laws p) lo (fun g _ => tateTwist_val lo _ g) hM'⟩

theorem nodupC (hD : DistL p) (hS : SenCrystallineLattices p) {d : ℕ} {lo hi : ℤ} {k : Fld} [NumberField k]
    {P : Ideal Zb} {ρ : Rep d (Ol p)} {u : Ql p} (hl : lo ≤ hi) (hr : IsRep (Gal k) ρ) (hirr : Irr (Gal k) (gen ρ))
    (hu : u ≠ 0) (hh : Hyp True lo hi k P ρ u) {M : LocalLiftingRing.HodgeTateWeightFamily p} (hs : PadicHodge.cris d p k P ρ) (hd : PadicHodge.deRhamWithHodgeTateWeights d p k P ρ M)
    (hb : ∀ j, LocalLiftingRing.Induces j P → ∀ x ∈ M j, lo ≤ x ∧ x ≤ hi) {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j P) :
    (M j).Nodup := by
  let i : localGaloisComap j k P →* Gal k := ((res j).comp (localGaloisComap j k P).subtype).codRestrict (Gal k) fun g => mem_gal g.2
  obtain ⟨hC, hI, hH, -⟩ := local_data_of_crystalline_twist hS hl hr hs hd hb hj
  refine Multiset.Nodup.of_map (· - lo) (hD d (Gal k) (localGaloisComap j k P) i
    (fun _ τ => BreuilKisin.IsCrystallineWithBasis (localGaloisComap j k P) τ (hi - lo).toNat) (twH hr lo) (twL lo (localPullbackRep j ρ)) 1 ((M j).map (· - lo)) u
    (isOpen_localSubgroup₃ hj) (hS _ _ (isOpen_localSubgroup₃ hj)).1 (fun g => tw_eq lo j ρ g) (norm_twistedHom_le_one hr lo) (exists_finite_field_twistedHom_mem hr lo)
    (span_twistedHom_eq_top hr hirr lo) hC hI hH hu fun m => ?_)
  obtain ⟨J, _, n, σ, hσ, hc⟩ := hh m
  refine ⟨J, inferInstance, n, fun b => twH (hσ b).1 lo, fun b => twL lo (localPullbackRep j (σ b)), fun b => ?_,
    fun c hc1 hc0 a b => ?_⟩
  · obtain ⟨hrb, hcb, -, Mb, hdb, hbb⟩ := hσ b
    obtain ⟨hC', hI', hH', -⟩ := local_data_of_crystalline_twist hS hl hrb (hcb trivial) hdb (fun j' hj' => (hbb j' hj').2) hj
    exact ⟨fun g => tw_eq lo j (σ b) g, norm_twistedHom_le_one hrb lo, exists_finite_field_twistedHom_mem hrb lo, hC', hI', _, hH',
      (hbb j hj).1.map sub_left_injective⟩
  · rw [sum_twistedHom_eq hr]
    exact hc (twistedCoefficients lo c) (twistedCoeff_support_mem_and_norm_le lo hc1) (fun b => by rw [← sum_twistedHom_eq (hσ b).1]; exact hc0 b) a b

theorem regular_of_crystalline_limit (A1 : FramedDeformation.CrystallineBox.AlgBox) (L : SemistableCompatibility.T.SemistableRepLaws p) (hD : DistL p) (hS : SenCrystallineLattices p) (d : ℕ) (lo hi : ℤ)
    (k : Fld) [NumberField k] (P : Ideal Zb) (ρ : Rep d (Ol p)) (u : Ql p) (hl : lo ≤ hi) (hP : P.IsMaximal)
    (hp : (p : Zb) ∈ P) (hr : IsRep (Gal k) ρ) (hirr : Irr (Gal k) (gen ρ)) (hu : u ≠ 0)
    (hh : Hyp True lo hi k P ρ u) : RegAt True lo hi k P ρ := by
  have hat : LocalLiftingRing.At p k P := ⟨inferInstance, hP, hp⟩
  have hrl : IsRep (loc k P) ρ := isRep_loc hr
  have hbox1 : AutomorphyLifting.X.IsCrystallineWeightsIn d lo hi k P ρ := A1 p d lo hi k P ρ u hl hat hrl hu fun m => by
    obtain ⟨J, _, n, σ, hσ, hc⟩ := hh m
    refine ⟨J, inferInstance, n, σ, loc k P, subset_rfl, subset_closure, fun j => ?_, fun c hc1 hc0 a b => ?_⟩
    · obtain ⟨-, hcb, -, Mb, hdb, hbb⟩ := hσ j
      exact ⟨hcb trivial, Mb, hdb, fun j' hj' => (hbb j' hj').2⟩
    · rw [← sum_cq_smul_eq]
      exact hc (cq c) (mem_gal_and_norm_le_one_of_mem_support_cq c hc1) (fun j => by rw [sum_cq_smul_eq]; exact hc0 j) a b
  obtain ⟨hc, M, hdR, hbd⟩ := hbox1
  have hsst : PadicHodge.sst d p k P ρ := ⟨hc.1, fun j hj => L.cris _ _ _ (hc.2 j hj)⟩
  exact ⟨fun _ => hc, hsst, M, hdR, fun j hj => ⟨nodupC hD hS hl hr hirr hu hh hc hdR hbd hj, hbd j hj⟩⟩

end NonPolarizableAndCovers.J.CrystallineLimitRegularity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
def BoxAt (s : Prop) {p N : ℕ} [Fact p.Prime] (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)) : Prop :=
  (s → PadicHodge.D.cris N p k P r) ∧ PadicHodge.sst N p k P r ∧ ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, PadicHodge.D.dR N p k P r M ∧
    ∀ j, LocalLiftingRing.Induces j P → ∀ x ∈ M j, lo ≤ x ∧ x ≤ hi
def PolarisedBoxAtPlace (s : Prop) : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (N B n : ℕ) (a : Pl F) (v : UnitarySimilitudeShimura.Over F a) (Q : Cusp F (Fin (n + 1)))
  (wt : (F →+* ℂ) → Fin (n + 1) → ℤ), a ∈ UnitaryTraceFormula.ovP F p → GoodN (F := F) ι s N → n + 1 ≤ N → UnitaryTraceFormula.Coh wt Q → Q.IsRegularAlgebraicConjSelfDual → UnitaryTraceFormula.SphIn Q → LevAt s Q a →
  (∀ τ, OvB ι a τ → ∀ j, |wt τ j| ≤ B) → ∃ r : Rep (n + 1) (Ol p), IsAttachedAlmostEverywhere ι Q r ∧ BoxAt s (-(B : ℤ)) (B + N) F v.P r
def BoxLimitTheorem (s : Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (lo hi : ℤ) (k : Fld) [NumberField k] (P : Ideal Zb) (ρ : Rep d (Ol p)) (u : Ql p),
  lo ≤ hi → P.IsMaximal → (p : Zb) ∈ P → IsRep (Gal k) ρ → Irr (Gal k) (gen ρ) → u ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)), (∀ j, IsRep (Gal k) (σ j) ∧ BoxAt s lo hi k P (σ j)) ∧
    ∀ c : G →₀ Ql p, (∀ g ∈ c.support, g ∈ Gal k ∧ ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g x => x • (gen (σ j) g).val) = 0) →
      ∀ i j, ‖(u • c.sum fun g x => x • (gen ρ g).val) i j‖ ≤ ‖(p : Ql p)‖ ^ m) → BoxAt s lo hi k P ρ
def GeoB0 (s : Prop) : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (N d : ℕ) (P : Cusp F (Fin N)) (wt : (F →+* ℂ) → Fin N → ℤ)
  (r : Rep N (Ol p)) (ρ : Rep d (Ol p)) (X : Matrix (Fin d) (Fin N) (Ql p)) (Y : Matrix (Fin N) (Fin d) (Ql p)) (a : Pl F) (v : UnitarySimilitudeShimura.Over F a),
  0 < N → GoodN (F := F) ι s (2 * N) → P.Wt wt → UnitaryTraceFormula.SphIn P → AtN ι P r → a ∈ UnitaryTraceFormula.ovP F p → LevAt s P a →
  IsRep (Gal F) ρ → Irr (Gal F) (gen ρ) → X * Y = 1 → (∀ g ∈ Gal F, X * (gen r g).val = (gen ρ g).val * X) →
  ∃ lo hi, BoxAt s lo hi F v.P ρ
section world
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World
def AutomorphicPotSemistableCM : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (w : ℤ) (n : ℕ) (ρ : DworkFamily.St.Rep p n), IsCMNumberField₂ F →
  W0.rk π = n → Alg (W := W0) {π} w → Reg (W := W0) {π} → DworkFamily.St.IsRep F ρ → IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch (W := W0) ι {π} w ρ →
  ∃ μ, Geo .pst F μ ρ
def CrystallineBoxOfPolarised : Prop := UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.PlaceSplittingProperties → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → Glue → EichlerShimuraIwahori.EsW → One → GeoBox → PolarisedBoxAtPlace True
def SemistableBoxOfPolarised : Prop := UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.PlaceSplittingProperties → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → Glue → LocalDeRhamSenInputs → EichlerShimuraIwahori.EsW → CuspFormPointExists → SemistableCompatibility.T.LocalGlobalIwahoriDefinite → One →
  GeoBox → PolarisedBoxAtPlace False
def BoxLimitOfAlgebraBox : Prop := FramedDeformation.CrystallineBox.AlgBox → SemistableCompatibility.CrystallineLimits.AlgBox → ∀ s, BoxLimitTheorem s
def GeometricBoxOfLimit : Prop := ∀ s, UnitaryTraceFormula.PlaceSplittingProperties → FramedDeformation.CrystallineBox.TQs → EtaWithGaloisCharacterExists → DsB s → PolarisedBoxAtPlace s → BoxLimitTheorem s → GeoB0 s
def CrystallineOfTowerBox : Prop := WorldLaws W0 → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → RegularAlgebraicBaseChange True → GeoB0 True → W0.CrisC
def PotSemistableOfTowerBox : Prop := WorldLaws W0 → RegularAlgebraicBaseChange False → GeoB0 False → AutomorphicPotSemistableCM
end world
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.HodgeTateBoxExistence
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem box_ex {s : Prop} {N B n : ℕ} {a : Pl F} (v : UnitarySimilitudeShimura.Over F a) {wt : (F →+* ℂ) → Fin (n + 1) → ℤ}
    {r : Rep (n + 1) (Ol p)} (hn : n + 1 ≤ N) (hB : ∀ τ, OvB ι a τ → ∀ j, |wt τ j| ≤ B)
    (hE : ExD ι wt v.P r) (hc : s → PadicHodge.cris (n + 1) p F v.P r) (hs : PadicHodge.sst (n + 1) p F v.P r) :
    BoxAt s (-(B : ℤ)) (B + N) F v.P r := by
  refine ⟨hc, hs, _, hE, fun j hj x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  have hb := abs_le.1 (hB (emb ι F j) (Or.inl (WeightGapFrobenius.ovT_of_induces v hj)) i)
  have hi := i.isLt
  simp only [exW]
  omega

theorem boxAt_of_weights_bounded {s : Prop} {N B n : ℕ} {a : Pl F} (v : UnitarySimilitudeShimura.Over F a) {wt : (F →+* ℂ) → Fin (n + 1) → ℤ}
    {r : Rep (n + 1) (Ol p)} (hn : n + 1 ≤ N) (hB : ∀ τ, OvB ι a τ → ∀ j, |wt τ j| ≤ B)
    (hE : IsDeRhamInWeightBox ι wt v.P r) (hc : s → PadicHodge.cris (n + 1) p F v.P r) (hs : PadicHodge.sst (n + 1) p F v.P r) :
    BoxAt s (-(B : ℤ)) (B + N) F v.P r := by
  obtain ⟨M, hd, hM⟩ := hE
  refine ⟨hc, hs, M, hd, fun j hj x hx => ?_⟩
  have h := hM j hj x hx
  have h1 := abs_le.1 (hB (emb ι F j) (Or.inl (WeightGapFrobenius.ovT_of_induces v hj)) (Fin.last n))
  have h2 := abs_le.1 (hB (emb ι F j) (Or.inl (WeightGapFrobenius.ovT_of_induces v hj)) 0)
  omega

end NonPolarizableAndCovers.J.HodgeTateBoxExistence
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge NonPolarizableAndCovers.GenericFibreOfIntegralRep NonPolarizableAndCovers.LimitCoefficientSum

noncomputable section
namespace NonPolarizableAndCovers.J.HodgeTateBoxLimit
variable {p : ℕ} [Fact p.Prime]

theorem boxAt_of_limit (A1 : FramedDeformation.CrystallineBox.AlgBox) (A2 : SemistableCompatibility.CrystallineLimits.AlgBox) (s : Prop) (d : ℕ) (lo hi : ℤ)
    (k : Fld) [NumberField k] (P : Ideal Zb) (ρ : Rep d (Ol p)) (u : Ql p) (hl : lo ≤ hi) (hP : P.IsMaximal)
    (hp : (p : Zb) ∈ P) (hr : IsRep (Gal k) ρ) (hu : u ≠ 0)
    (hh : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)),
      (∀ j, IsRep (Gal k) (σ j) ∧ BoxAt s lo hi k P (σ j)) ∧
      ∀ c : G →₀ Ql p, (∀ g ∈ c.support, g ∈ Gal k ∧ ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g x => x • (gen (σ j) g).val) = 0) →
        ∀ i j, ‖(u • c.sum fun g x => x • (gen ρ g).val) i j‖ ≤ ‖(p : Ql p)‖ ^ m) :
    BoxAt s lo hi k P ρ := by
  have hat : LocalLiftingRing.At p k P := ⟨inferInstance, hP, hp⟩
  have hrl : IsRep (loc k P) ρ := isRep_loc hr
  have hbox2 : SemistableCompatibility.IsSemistableWeightsInRange d lo hi k P ρ := A2 p d lo hi k P ρ u hl hat hrl hu fun m => by
    obtain ⟨J, _, n, σ, hσ, hc⟩ := hh m
    refine ⟨J, inferInstance, n, σ, loc k P, subset_rfl, subset_closure, fun j => ?_, fun c hc1 hc0 a b => ?_⟩
    · obtain ⟨-, -, hsb, Mb, hdb, hbb⟩ := hσ j
      exact ⟨hsb, Mb, hdb, hbb⟩
    · rw [← sum_cq_smul_eq]
      exact hc (cq c) (mem_gal_and_norm_le_one_of_mem_support_cq c hc1) (fun j => by rw [sum_cq_smul_eq]; exact hc0 j) a b
  have hbox1 : s → AutomorphyLifting.X.IsCrystallineWeightsIn d lo hi k P ρ := fun hs => A1 p d lo hi k P ρ u hl hat hrl hu fun m => by
    obtain ⟨J, _, n, σ, hσ, hc⟩ := hh m
    refine ⟨J, inferInstance, n, σ, loc k P, subset_rfl, subset_closure, fun j => ?_, fun c hc1 hc0 a b => ?_⟩
    · obtain ⟨-, hcb, -, Mb, hdb, hbb⟩ := hσ j
      exact ⟨hcb hs, Mb, hdb, hbb⟩
    · rw [← sum_cq_smul_eq]
      exact hc (cq c) (mem_gal_and_norm_le_one_of_mem_support_cq c hc1) (fun j => by rw [sum_cq_smul_eq]; exact hc0 j) a b
  obtain ⟨hsst, M, hdR, hbd⟩ := hbox2
  exact ⟨fun hs => (hbox1 hs).1, hsst, M, hdR, hbd⟩

end NonPolarizableAndCovers.J.HodgeTateBoxLimit
end
end
section
open scoped NumberField Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J

theorem crystallineBoxOfPolarised_holds : CrystallineBoxOfPolarised := by
  intro I hPLC hG hLaw hLPolynomialBoundOfNewton hEs hOne hGeo F _ _ p _ ι N B n a v Q wt ha hGood hn hcoh hrac hsph hlev hB
  obtain ⟨r, hr⟩ := RegularWeightSphericalPlace.exists_isAttachedAlmostEverywhere_of_racsdc ι I hG n.succ_pos hrac
  have hsa := (hlev a (Or.inl rfl)).1 trivial
  have hc := (hEs F p ι n Q r hrac hr.1 hr.2.1 hr.2.2 a v ha hsa).1
  refine ⟨r, hr, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact HodgeTateBoxExistence.box_ex ι v hn hB (hOne F p ι Q wt r hGood.2.1.1.1 hcoh hr a v ha) (fun _ => hc)
      (RegularWeightSphericalPlace.semistable_of_crystalline₂ (hLaw p) hc)
  · exact HodgeTateBoxExistence.boxAt_of_weights_bounded ι v hn hB (hGeo F p ι n Q wt r hn0 hrac hcoh.2.2 hr a v ha) (fun _ => hc)
      (RegularWeightSphericalPlace.semistable_of_crystalline₂ (hLaw p) hc)

theorem semistableBoxOfPolarised_holds : SemistableBoxOfPolarised := by
  intro I hPLC hG hLaw hLPolynomialBoundOfNewton hLoc hEs hDwn hLgc hOne hGeo F _ _ p _ ι N B n a v Q wt ha hGood hn hcoh hrac hsph hlev hB
  obtain ⟨r, hr⟩ := RegularWeightSphericalPlace.exists_isAttachedAlmostEverywhere_of_racsdc ι I hG n.succ_pos hrac
  refine ⟨r, hr, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hsa := RegularWeightSphericalPlace.sph_of_fix (hlev a (Or.inl rfl)).2
    exact HodgeTateBoxExistence.box_ex ι v hn hB (hOne F p ι Q wt r hGood.2.1.1.1 hcoh hr a v ha) (fun h => h.elim)
      (RegularWeightSphericalPlace.semistable_of_crystalline₂ (hLaw p) (hEs F p ι 0 Q r hrac hr.1 hr.2.1 hr.2.2 a v ha hsa).1)
  · refine HodgeTateBoxExistence.boxAt_of_weights_bounded ι v hn hB (hGeo F p ι n Q wt r hn0 hrac hcoh.2.2 hr a v ha) (fun h => h.elim) ?_
    have gf := (hGood.2.2.2 not_false).1 (n + 1) hn
    have hT : ∀ w ∈ ({a} : Finset (Pl F)), w ∈ ovP F p ∧ cP w ∉ ({a} : Finset (Pl F)) ∧
        AutomorphicRepresentationsGL.Fixes (Q.loc w) (AutomorphicRepresentationsGL.Iw w (n + 1)) := by
      intro w hw
      rw [Finset.mem_singleton] at hw
      subst hw
      exact ⟨ha, fun h => (hGood.2.2.1 _ ha).1 (Finset.mem_singleton.1 h), (hlev _ (Or.inl rfl)).2⟩
    obtain ⟨l, D, S, Y, α, -, hP, -, -, hPn⟩ := hDwn F p ι n Q wt r {a} gf hcoh hsph hr hT
    have hd := le_trans hn ((hGood.2.2.2 not_false).2 v.P v.max (WeightGapFrobenius.p_mem v ha))
    exact (hLgc F p ι n l D S {a} Y _ α r a v hn0 gf hd hP (Finset.mem_singleton_self a) hPn).1

theorem boxLimitOfAlgebraBox_holds : BoxLimitOfAlgebraBox := by
  intro A1 A2 s p _ d lo hi k _ P ρ u hl hP hp hr hirr hu hh
  exact HodgeTateBoxLimit.boxAt_of_limit A1 A2 s d lo hi k P ρ u hl hP hp hr hu hh

end NonPolarizableAndCovers.J
end
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers.HodgeTateBoxSummand
open AutomorphyLiftingStatement CharactersWithLocalConditions NonPolarizableAndCovers.IrreducibilityUnderConjugation

theorem boxAt_conj (s : Prop) {p d : ℕ} [Fact p.Prime] {K : Fld} {τ : AutomorphyLiftingStatement.Rep d (Ol p)} {σ : DworkFamily.St.Rep p d}
    (W : GL (Fin d) (Ql p)) (h : ∀ g ∈ CharactersWithLocalConditions.Gal K, gen τ g = W⁻¹ * σ g * W) {lo hi : ℤ} {P : Ideal Zb}
    (hR : NonPolarizableAndCovers.J.BoxAt s lo hi K P τ) :
    (s → ∀ j, DworkFamily.St.Ind j P → DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j σ)) ∧
    (∀ j, DworkFamily.St.Ind j P → RegularReciprocity.St.IsSemistableRep (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j σ)) ∧
    ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, ∀ j, DworkFamily.St.Ind j P → DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j σ) ∧
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j σ) 1 (M j) := by
  obtain ⟨hc, hst, M, hdr, -⟩ := hR
  refine ⟨fun hs j hj => DworkFamily.SatakeParameterLemmas.crys_conj W (pull_conj W h j P) ((hc hs).2 j hj), fun j hj => ?_, M, fun j hj => ?_⟩
  · have x := hst.2 j hj
    exact ⟨DworkFamily.SatakeParameterLemmas.isRepL_conj W (pull_conj W h j P) x.1, DworkFamily.SatakeParameterLemmas.adm_conj _ W (pull_conj W h j P) x.2⟩
  · have x := hdr.2 j hj
    exact ⟨DworkFamily.SatakeParameterLemmas.deRham_conj W (pull_conj W h j P) x.1, DworkFamily.SatakeParameterLemmas.hasHodgeTateWeights_conj W (pull_conj W h j P) x.2⟩

end NonPolarizableAndCovers.HodgeTateBoxSummand

namespace NonPolarizableAndCovers.HodgeTateBoxSummand
open AutomorphyLiftingStatement CharactersWithLocalConditions NonPolarizableAndCovers.IrreducibilityUnderConjugation

theorem summand_box (s : Prop) (hG : NonPolarizableAndCovers.J.GeoB0 s) {K : Fld} [NumberField K] [NumberField.IsCMField K] {p n d : ℕ}
    [Fact p.Prime] (ι : Ql p ≃+* ℂ) (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) (wt : (K →+* ℂ) → Fin n → ℤ) (r : AutomorphyLiftingStatement.Rep n (Ol p))
    (hn : 0 < n) (hgood : GoodN (F := K) ι s (2 * n)) (hwt : P.Wt wt) (hsph : UnitaryTraceFormula.SphIn P) (hat : AtN ι P r)
    (hlev : ∀ a ∈ UnitaryTraceFormula.ovP K p, LevAt s P a) (ρ : DworkFamily.St.Rep p n) (hiso : RegularReciprocity.St.Iso K (gen r) ρ)
    (σ : DworkFamily.St.Rep p d) (hσ : DworkFamily.St.IsRep K σ) (hirr : RegularReciprocity.St.Irr K σ) {A : Matrix (Fin d) (Fin n) (Ql p)}
    {B : Matrix (Fin n) (Fin d) (Ql p)} (hcut : RegularReciprocity.SemistablePeriodInvariants.CutOut (DworkFamily.St.Gal K : Set DworkFamily.St.AbsGaloisRat) ρ σ A B) :
    ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q →
      (s → ∀ j, DworkFamily.St.Ind j Q → DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j K Q) (DworkFamily.St.pullbackToLocalGalois j σ)) ∧
      (∀ j, DworkFamily.St.Ind j Q → RegularReciprocity.St.IsSemistableRep (DworkFamily.St.localGaloisSubgroup j K Q) (DworkFamily.St.pullbackToLocalGalois j σ)) ∧
      ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, ∀ j, DworkFamily.St.Ind j Q → DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j K Q) (DworkFamily.St.pullbackToLocalGalois j σ) ∧
        DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j K Q) (DworkFamily.St.pullbackToLocalGalois j σ) 1 (M j) := by
  obtain ⟨X, hX⟩ := hiso
  have hXr : ∀ g ∈ DworkFamily.St.Gal K, X.val * (gen r g).val = (ρ g).val * X.val := by
    intro g hg
    rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← Units.val_mul X⁻¹, inv_mul_cancel, Units.val_one,
      Matrix.mul_one]
  have hAB' : (A * X.val) * ((X⁻¹ : GL (Fin n) (Ql p)).val * B) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul,
      hcut.one]
  have hs' : ∀ g ∈ CharactersWithLocalConditions.Gal K, (A * X.val) * (gen r g).val = (σ g).val * (A * X.val) := by
    intro g hg
    rw [Matrix.mul_assoc, hXr g hg, ← Matrix.mul_assoc, hcut.lft g hg, Matrix.mul_assoc]
  obtain ⟨τ, W, hτ, hconj⟩ := CutOutIntegralModel.int_rep (CharactersWithLocalConditions.Gal K) r σ _ _ hAB' hs' hσ.1 hσ.2
  have hirr' := irr_conj W hconj hirr
  have hXY : ((W⁻¹ : GL (Fin d) (Ql p)).val * (A * X.val)) * (((X⁻¹ : GL (Fin n) (Ql p)).val * B) * W.val) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A * X.val), hAB', Matrix.one_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  have hint : ∀ g ∈ CharactersWithLocalConditions.Gal K, ((W⁻¹ : GL (Fin d) (Ql p)).val * (A * X.val)) * (gen r g).val =
      (gen τ g).val * ((W⁻¹ : GL (Fin d) (Ql p)).val * (A * X.val)) := by
    intro g hg
    rw [Matrix.mul_assoc, hs' g hg, hconj g hg, Units.val_mul, Units.val_mul, Matrix.mul_assoc _ W.val,
      ← Matrix.mul_assoc W.val, ← Units.val_mul W, mul_inv_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_assoc]
  intro Q hQ hp
  obtain ⟨a, v, ha, rfl⟩ := over_of_max (K := K) Q hQ hp
  obtain ⟨lo, hi, hR⟩ := hG K p ι n d P wt r τ _ _ a v hn hgood hwt hsph hat ha (hlev a ha) hτ hirr' hXY hint
  exact boxAt_conj s W hconj hR

end NonPolarizableAndCovers.HodgeTateBoxSummand

namespace NonPolarizableAndCovers.HodgeTateBoxSummand
open DworkFamily.St RegularReciprocity.St

theorem geo_of_loc {p d : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] (k : Kind) (s : Prop) (hk : k = .pcr → s)
    (σ : Rep p d) (hrep : IsRep K σ) (hunr : IsUnramifiedAlmostEverywhere K σ)
    (hloc : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → (s → ∀ j, Ind j Q → IsCrystallineRep (localGaloisSubgroup j K Q) (pullbackToLocalGalois j σ)) ∧
      (∀ j, Ind j Q → IsSemistableRep (localGaloisSubgroup j K Q) (pullbackToLocalGalois j σ)) ∧ ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, ∀ j, Ind j Q → IsDeRhamLocalRep (localGaloisSubgroup j K Q) (pullbackToLocalGalois j σ) ∧
        HasHodgeTateWeightMultiset (localGaloisSubgroup j K Q) (pullbackToLocalGalois j σ) 1 (M j)) :
    ∃ μ, RegularReciprocity.Geo k K μ σ := by
  have key : ∀ j : Qb →+* Ql p, ∃ M : Multiset ℤ, M.card = d ∧
      ∀ Q, Ind j Q → HasHodgeTateWeightMultiset (localGaloisSubgroup j K Q) (pullbackToLocalGalois j σ) 1 M := fun j => by
    obtain ⟨Q, h1, h2, hj⟩ := (PadicHodge.trans p).ind j
    obtain ⟨-, -, M, hM⟩ := hloc Q h1 h2
    obtain ⟨hdr, hht⟩ := hM j hj
    obtain ⟨M', c, h'⟩ := ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hdr).2 1
    have e : M j = M' := Multiset.ext' fun i => (hht i).trans (h' i).symm
    refine ⟨M j, e ▸ c, fun Q' hj' => ?_⟩
    obtain rfl : Q' = Q := Ideal.ext fun x => (hj' x).trans (hj x).symm
    exact hht
  choose μ hc hht using key
  refine ⟨μ, hrep, hunr, fun Q h1 h2 => ⟨?_, fun j hj => ⟨(((hloc Q h1 h2).2.2).choose_spec j hj).1, hht j Q hj⟩⟩, hc⟩
  cases k with
  | pcr => exact ⟨K, le_rfl, inferInstance, (hloc Q h1 h2).1 (hk rfl)⟩
  | pst => exact ⟨K, le_rfl, inferInstance, (hloc Q h1 h2).2.1⟩
  | dR => trivial

end NonPolarizableAndCovers.HodgeTateBoxSummand
end
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers.CrystallineDirectSum
open DworkFamily.St RegularReciprocity RegularReciprocity.St RegularReciprocity.BlockDiagonalGeometric RegularReciprocity.PadicHodgeComparison

theorem crys_sum {p n : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {d : I → ℕ} {K : Fld} (fd : IsFiniteOverRat K) {ρ : Rep p n}
    {σ : ∀ i, Rep p (d i)} (e : IsSum (Gal K) ρ σ) {Q : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j Q)
    (h : ∀ i, IsCrystallineRep (localGaloisSubgroup j K Q) (pullbackToLocalGalois j (σ i))) : IsCrystallineRep (localGaloisSubgroup j K Q) (pullbackToLocalGalois j ρ) := by
  classical
  obtain ⟨f, X, hX⟩ := sum_equiv e
  let D : Rep p n := fun g => X * ρ g * X⁻¹
  have hρ : ∀ g, ρ g = X⁻¹ * D g * X := fun g => by simp [D, mul_assoc]
  have C := LocalRepRestriction.ctx p
  have o := open_loc C K hj fd
  have cD := (loc_bd o f (D := pullbackToLocalGalois j D) (fun g hg => hX _ (mem_locR.1 hg).2)).1 h
  exact (C.law.res n _ _ _ _ X⁻¹ 1 o (fun g hg => by simpa using hg)
    (fun g _ => by simp only [inv_one, one_mul, mul_one, inv_inv]; exact hρ _)).1 cD

end NonPolarizableAndCovers.CrystallineDirectSum

namespace NonPolarizableAndCovers.J
open DworkFamily.St RegularReciprocity RegularReciprocity.St RegularReciprocity.World NonPolarizableAndCovers.HodgeTateBoxSummand NonPolarizableAndCovers.RegularGeometricOfLocal NonPolarizableAndCovers.CrystallineDirectSum

theorem potSemistableOfTowerBox_holds : PotSemistableOfTowerBox := by
  intro hR hT hG p _ F ι π w n ρ hF hrk ha hreg hrep hss hunr hmt
  obtain ⟨K, iK1, iK2, π', P, wt, r, hFK, -, hgood, hwt, hsphP, hat, hiso, -, hlev⟩ :=
    hT p F ι π w n ρ hF hrk ha hreg (fun h => h.elim) hrep hss hunr hmt
  obtain ⟨B, H, -, L, -⟩ := hR
  have hFn : Nice F := by obtain ⟨i, c⟩ := hF; exact ⟨i, Or.inr c⟩
  have hFd : IsFiniteOverRat F := by obtain ⟨_, _⟩ := hF; infer_instance
  have hKd : IsFiniteOverRat K := inferInstance
  have hn : 0 < n := hrk ▸ (L.bas F hFn π).1
  have hres := (B.ops p n F ρ hFd hrep).2.2.2.2.2 K hKd hFK
  have hrepK := hres.1
  have hssK := (B.bn p n F ρ hFd hrep).2.2.1 K hKd hFK hss
  have hunrK := hres.2.2.2.1 hunr
  obtain ⟨m, d, σ, hsum, hσ⟩ := (B.bn p n K ρ hKd hrepK).2.2.2.1 hssK
  have hg : ∀ i, ∃ μ, Geo .pst K μ (σ i) := fun i => by
    obtain ⟨A, B', hc⟩ := RegularReciprocity.SemistablePeriodInvariants.cut_of_sum hsum i
    exact geo_of_loc .pst False (fun h => by cases h) (σ i) (hσ i).2.1 (unr_cut hc hunrK)
      (summand_box False hG ι P wt r hn hgood hwt hsphP hat hlev ρ hiso (σ i) (hσ i).2.1 (hσ i).2.2 hc)
  choose ν hν using hg
  exact ⟨_, H.desc p n .pst F K _ ρ hKd hFK hrep (H.sum p n .pst K (Fin m) d ν ρ σ hKd hsum hν)⟩

theorem crystallineOfTowerBox_holds : CrystallineOfTowerBox := by
  intro hR _ hT hG p _ F ι π w n ρ hF hrk ha hreg hsph hrep hss hunr hmt Q hQ hpQ j hj
  obtain ⟨K, iK1, iK2, π', P, wt, r, hFK, -, hgood, hwt, hsphP, hat, hiso, hloc, hlev⟩ :=
    hT p F ι π w n ρ hF hrk ha hreg (fun _ => hsph) hrep hss hunr hmt
  obtain ⟨B, -, -, L, -⟩ := hR
  have hFn : Nice F := by obtain ⟨i, c⟩ := hF; exact ⟨i, Or.inr c⟩
  have hFd : IsFiniteOverRat F := by obtain ⟨_, _⟩ := hF; infer_instance
  have hKd : IsFiniteOverRat K := inferInstance
  have hn : 0 < n := hrk ▸ (L.bas F hFn π).1
  have hres := (B.ops p n F ρ hFd hrep).2.2.2.2.2 K hKd hFK
  have hrepK := hres.1
  have hssK := (B.bn p n F ρ hFd hrep).2.2.1 K hKd hFK hss
  obtain ⟨m, d, σ, hsum, hσ⟩ := (B.bn p n K ρ hKd hrepK).2.2.2.1 hssK
  have hc : ∀ i, IsCrystallineRep (localGaloisSubgroup j K Q) (pullbackToLocalGalois j (σ i)) := fun i => by
    obtain ⟨A, B', hc⟩ := RegularReciprocity.SemistablePeriodInvariants.cut_of_sum hsum i
    exact (summand_box True hG ι P wt r hn hgood hwt hsphP hat hlev ρ hiso (σ i) (hσ i).2.1 (hσ i).2.2 hc
      Q hQ hpQ).1 trivial j hj
  have e : localGaloisSubgroup j F Q = localGaloisSubgroup j K Q := Subgroup.ext fun g =>
    ⟨fun hg => ⟨hg.1, hloc trivial Q hQ hpQ hg⟩, fun hg => ⟨hg.1, IntermediateField.fixingSubgroup_antitone hFK hg.2⟩⟩
  rw [e]
  exact crys_sum hKd hsum hj hc

end NonPolarizableAndCovers.J
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace NonPolarizableAndCovers.J.TwistingCharacterExistence
variable {p : ℕ} [Fact p.Prime]

theorem exists_unit (l : ℕ) (hl : 1 < l) : ∃ ζ : (Ol p)ˣ, ζ ^ l = 1 ∧ ζ ≠ 1 := by
  have : NeZero (l : Ql p) := ⟨by exact_mod_cast (show l ≠ 0 by omega)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql p) l
  have hn : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (show l ≠ 0 by omega)).1 (by rw [← norm_pow, hz.pow_eq_one, norm_one])
  have hm : z ∈ Ol p := mem_padicClosureIntegers_iff_norm_le_one₂.2 hn.le
  let u : Ol p := ⟨z, hm⟩
  have hu : u ^ l = 1 := Subtype.ext (by simp [u, hz.pow_eq_one])
  refine ⟨Units.ofPowEqOne u l hu (by omega), Units.ext (by simp), fun h => ?_⟩
  have : u = 1 := by simpa using congrArg Units.val h
  exact hz.ne_one hl (congrArg Subtype.val this)

theorem exists_eta (q l : ℕ) [Fact q.Prime] (hl : 1 < l) (hd : l ∣ q - 1) :
    ∃ η : ZMod q →* Ol p, (∀ x : ZMod q, x ≠ 0 → η x ^ l = 1) ∧ (∃ x : ZMod q, x ≠ 0 ∧ η x ≠ 1) ∧ η 0 = 0 := by
  obtain ⟨ζ, hζ, hζ1⟩ := exists_unit (p := p) l hl
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have ho : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime Fact.out]
  obtain ⟨m, hm⟩ := hd
  have h1 : ζ ^ orderOf g = 1 := by rw [ho, hm, pow_mul, hζ, one_pow]
  let f : (ZMod q)ˣ →* (Ol p)ˣ := monoidHomOfForallMemZpowers hg (orderOf_dvd_of_pow_eq_one h1)
  have hf : ∀ u, f u ^ l = 1 := fun u => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
    rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hζ, one_zpow]
  let χ : MulChar (ZMod q) (Ol p) := MulChar.ofUnitHom f
  refine ⟨χ.toMonoidHom, fun x hx => ?_, ⟨g, g.ne_zero, ?_⟩, ?_⟩
  · have : x = ((Units.mk0 x hx : (ZMod q)ˣ) : ZMod q) := rfl
    change χ x ^ l = 1
    rw [this, MulChar.ofUnitHom_coe, ← Units.val_pow_eq_pow_val, hf, Units.val_one]
  · change χ g ≠ 1
    rw [MulChar.ofUnitHom_coe, monoidHomOfForallMemZpowers_apply_gen]
    exact fun h => hζ1 (Units.ext h)
  · exact MulChar.map_zero χ

end NonPolarizableAndCovers.J.TwistingCharacterExistence
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped NumberField
noncomputable section
namespace NonPolarizableAndCovers.J.AuxiliaryPrimeExistence

theorem fix_int {P : Ideal Zb} (hP : P.IsMaximal) {q : ℕ} (hq : q.Prime) (h : (q : Zb) ∈ P) (y : Zb)
    (hy : y ^ q - y ∈ P) : ∃ a : ℕ, y - a ∈ P := by
  classical
  have := Fact.mk hq
  let := Ideal.Quotient.field P
  have hc : CharP (Zb ⧸ P) q := (CharP.charP_iff_prime_eq_zero hq).2 (by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]; exact h)
  have hfix : ∀ a : ℕ, ((a : Zb ⧸ P)) ^ q = a := fun a => by
    have := congrArg (ZMod.castHom (dvd_refl q) (Zb ⧸ P)) (ZMod.pow_card (a : ZMod q))
    rwa [map_pow, map_natCast] at this
  by_contra hne
  push Not at hne
  have hy' : Ideal.Quotient.mk P y ^ q = Ideal.Quotient.mk P y := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hy
  have hn : ∀ a : ℕ, (a : Zb ⧸ P) ≠ Ideal.Quotient.mk P y := fun a e =>
    hne a (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_sub, map_natCast, e, sub_self]))
  let Z : Finset (Zb ⧸ P) := insert (Ideal.Quotient.mk P y) ((Finset.range q).image fun a : ℕ => (a : Zb ⧸ P))
  have hinj : Set.InjOn (fun a : ℕ => (a : Zb ⧸ P)) (Finset.range q) := fun a ha b hb e => by
    have := (CharP.natCast_eq_natCast (Zb ⧸ P) q).1 e
    exact Nat.ModEq.eq_of_lt_of_lt this (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
  have hcard : Z.card = q + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun a _ => hn a
  have hsub : Z.val ⊆ (X ^ q - X : (Zb ⧸ P)[X]).roots := fun x hx => by
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hq.one_lt), IsRoot, eval_sub, eval_pow, eval_X,
      sub_eq_zero]
    have hx' : x ∈ insert (Ideal.Quotient.mk P y) ((Finset.range q).image fun a : ℕ => (a : Zb ⧸ P)) := hx
    rcases Finset.mem_insert.1 hx' with rfl | hx
    · exact hy'
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hfix a
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq _ hq.one_lt] at this
  omega

theorem exists_q (F : Fld) [NumberField F] {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (T : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∉ T ∧ q ≠ p ∧ q ≠ l ∧ l ∣ q - 1 ∧ (∃ a : ℕ, (p : ZMod q) = (a : ZMod q) ^ l) ∧
      (∃ P : Ideal Zb, P.IsMaximal ∧ (q : Zb) ∈ P) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → Dec P ≤ Gal F := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) hl.pos
  have : FiniteDimensional ℚ (cyc l) := fd_cyc hl.pos
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α}) := fd_adjoin α
  let N : Fld := F ⊔ cyc l ⊔ IntermediateField.adjoin ℚ {α}
  obtain ⟨N', hN', hle, hn⟩ := exists_normal N
  let B : Finset ℕ := (insert p (insert l T)).filter Nat.Prime
  obtain ⟨P, hP, hB, hI, φ, hφ, hφN⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ N' hN' ⟨bot_le, fun g _ h hh => hn g h hh⟩ 1
    (Gal_bot 1) B (fun x hx => (Finset.mem_filter.1 hx).2)
  obtain ⟨q, hq, hqP⟩ := DworkFamily.M.MonodromyResidueSums.exists_prime P hP
  have nB : ∀ x ∈ insert p (insert l T), x.Prime → x ≠ q := fun x hx hxp e =>
    hB x (Finset.mem_filter.2 ⟨hx, hxp⟩) (e ▸ hqP)
  have hφ' : φ ∈ Gal N' := by simpa using hφN
  have hI' : Ine P ≤ Gal N' := fun g hg => hI ⟨hg, Gal_bot g⟩
  have hD : ∀ P' : Ideal Zb, P'.IsMaximal → (q : Zb) ∈ P' → Dec P' ≤ Gal N' :=
    dec_all hn hq hP hqP (dec_le hN' hP hI' hφ hφ')
  have hNF : Gal N' ≤ Gal F := (Gal_anti hle).trans (Gal_anti (le_sup_left.trans le_sup_left : F ≤ N))
  have hNc : Gal N' ≤ Gal (cyc l) := (Gal_anti hle).trans (Gal_anti (le_sup_right.trans le_sup_left : cyc l ≤ N))
  have hNa : Gal N' ≤ Gal (IntermediateField.adjoin ℚ {α}) :=
    (Gal_anti hle).trans (Gal_anti (le_sup_right : IntermediateField.adjoin ℚ {α} ≤ N))
  have hqq : GaloisComparison.qq ⊥ P = q := card_bot hq hP hqP
  have hlP : (l : Zb) ∉ P := fun h => nB l (by simp) hl ((Nat.prime_dvd_prime_iff_eq hq hl).1
    (Int.natCast_dvd_natCast.1 ((int_mem hq hP hqP l).1 (by exact_mod_cast h)))).symm
  refine ⟨q, hq, fun h => nB q (by simp [h]) hq rfl, fun h => nB p (by simp) hp h.symm,
    fun h => nB l (by simp) hl h.symm, ?_, ?_, ⟨P, hP, hqP⟩, fun P' h1 h2 => (hD P' h1 h2).trans hNF⟩
  · have : NeZero l := ⟨hl.ne_zero⟩
    have : P.IsMaximal := hP
    have h1 := ClassFieldsTheory.R.modCyclotomicChar_frobenius (m := l) hlP hφ
    rw [ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 (hNc hφ'), Units.val_one, hqq] at h1
    have h2 : q ≡ 1 [MOD l] := (ZMod.natCast_eq_natCast_iff q 1 l).1 (by rw [Nat.cast_one]; exact h1.symm)
    exact (Nat.modEq_iff_dvd' hq.one_lt.le).1 h2.symm
  · have hαi : IsIntegral ℤ α := IsIntegral.of_pow hl.pos (by
      rw [hα, ← map_natCast (algebraMap ℤ Qb)]; exact isIntegral_algebraMap)
    let y : Zb := ⟨α, hαi⟩
    have hfy : φ • y = y := NumberField.RingOfIntegers.ext (by
      change φ α = α; exact mem_Gal_adjoin.1 (hNa hφ'))
    have h3 := hφ.2 y
    rw [hfy, card_bot hq hP hqP] at h3
    have h4 : y ^ q - y ∈ P := by rw [← neg_sub]; exact P.neg_mem_iff.2 h3
    obtain ⟨a, ha⟩ := fix_int hP hq hqP y h4
    have hyl : y ^ l = (p : Zb) := NumberField.RingOfIntegers.ext (by
      change α ^ l = ((p : Zb) : Qb); rw [hα]; simp)
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow y (a : Zb) l
    have h5 : ((((p : ℤ) - (a : ℤ) ^ l : ℤ)) : Zb) ∈ P := by
      push_cast; rw [← hyl, hc]; exact P.mul_mem_right c ha
    have h6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 ((int_mem hq hP hqP _).1 h5)
    push_cast at h6
    exact ⟨a, sub_eq_zero.1 h6⟩

end NonPolarizableAndCovers.J.AuxiliaryPrimeExistence
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement UnitarySimilitudeShimura UnitarySimilitudeShimura.Cg UnitarySimilitudeShimura.FromSplitPrimes IsDedekindDomain
open UnitaryLift (cP)
open scoped NumberField
noncomputable section
namespace NonPolarizableAndCovers.J.SplitPrimeFrobeniusCharacter
variable {p : ℕ} [Fact p.Prime]

theorem ep_eq_of_level_eq {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {a b : G}
    (e : ClassFieldsTheory.R.ep m a = ClassFieldsTheory.R.ep m b) : ClassFieldsTheory.R.ep m' a = ClassFieldsTheory.R.ep m' b := by
  subst h; exact e

def chiOf (q : ℕ) [NeZero q] (η : ZMod q →* Ol p) : G →* (Ol p)ˣ := ((Units.map η).comp (ClassFieldsTheory.R.ep q))⁻¹

theorem chi_inv (q : ℕ) [NeZero q] (η : ZMod q →* Ol p) (g : G) :
    (((chiOf q η g)⁻¹ : (Ol p)ˣ) : Ol p) = η (ClassFieldsTheory.R.ep q g : ZMod q) := by
  simp [chiOf]

theorem chi_one (q : ℕ) [NeZero q] (η : ZMod q →* Ol p) (g : G) :
    chiOf q η g = 1 ↔ η (ClassFieldsTheory.R.ep q g : ZMod q) = 1 := by
  rw [← inv_eq_one, Units.ext_iff, chi_inv, Units.val_one]

theorem chi_eq (q : ℕ) [NeZero q] (η : ZMod q →* Ol p) {a b : G} (h : ClassFieldsTheory.R.ep q a = ClassFieldsTheory.R.ep q b) :
    chiOf q η a = chiOf q η b := by
  simp [chiOf, h]

theorem chi_pow (q l : ℕ) [Fact q.Prime] [NeZero q] (η : ZMod q →* Ol p)
    (hη : ∀ x : ZMod q, x ≠ 0 → η x ^ l = 1) (g : G) : chiOf q η g ^ l = 1 := by
  rw [← inv_eq_one, ← inv_pow, Units.ext_iff, Units.val_pow_eq_pow_val, chi_inv, Units.val_one]
  exact hη _ (ClassFieldsTheory.R.ep q g).ne_zero

theorem sq_one {u : (Ol p)ˣ} {l : ℕ} (hl : Odd l) (h1 : u ^ l = 1) (h2 : u ^ 2 = 1) : u = 1 := by
  have : u ^ Nat.gcd 2 l = 1 := pow_gcd_eq_one.2 ⟨h2, h1⟩
  rwa [Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.2 hl), pow_one] at this

theorem split_of {F : Fld} [NumberField F] [NumberField.IsCMField F] {q : ℕ}
    (hD : ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → Dec P ≤ Gal F) {w : AdelicSymplecticBasics.Pl F}
    (hw : w ∈ UnitaryTraceFormula.ovP F q) : cP w ≠ w := by
  obtain ⟨v⟩ := UnitaryShimuraModels.PointsWithModels.over_ex w
  have hq : (q : Zb) ∈ v.P := (nat_over v q).1 hw
  exact UnitaryTraceFormula.GaloisLimitDegreeOne.not_inert v.max (hD v.P v.max hq) w (HeightOneSpectrum.ext v.ov)

theorem frob_val {F : Fld} [NumberField F] (q : ℕ) [NeZero q] (η : ZMod q →* Ol p) {w : AdelicSymplecticBasics.Pl F}
    (hw : w ∉ UnitaryTraceFormula.ovP F q) (v : UnitarySimilitudeShimura.Over F w) {φ : G} (hφ : IsFrob F v.P φ) :
    ((chiOf q η φ⁻¹ : (Ol p)ˣ) : Ol p) = η ((Ideal.absNorm w.asIdeal : ℕ) : ZMod q) := by
  have : v.P.IsMaximal := v.max
  have hout : ClassFieldsTheory.R.Out q v.P := fun h => hw ((nat_over v q).2 h)
  rw [map_inv, chi_inv, ClassFieldsTheory.R.modCyclotomicChar_frobenius hout hφ]
  have e : v.P.under (𝓞 F) = w.asIdeal := v.ov.symm
  rw [GaloisComparison.qq, e, Ideal.absNorm_apply, Submodule.cardQuot_apply]

end NonPolarizableAndCovers.J.SplitPrimeFrobeniusCharacter
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open UnitaryLift (cP)
open scoped NumberField
noncomputable section
namespace NonPolarizableAndCovers.J

theorem etaWithGaloisCharacterExists_holds : EtaWithGaloisCharacterExists := by
  intro F _ _ p _ ι T S₀ hS₀
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨l, hl, hlp, hlo⟩ : ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ Odd l := by
    by_cases h : p = 3
    · exact ⟨5, by norm_num, by omega, by decide⟩
    · exact ⟨3, by norm_num, fun e => h e.symm, by decide⟩
  obtain ⟨q, hq, hqT, hqp, -, hdvd, ⟨a, ha⟩, ⟨P₀, hP₀, hqP₀⟩, hD⟩ := AuxiliaryPrimeExistence.exists_q F hp hl T
  have := Fact.mk hq
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨η, hη, ⟨x₀, hx₀, hηx₀⟩, -⟩ := TwistingCharacterExistence.exists_eta (p := p) q l hl.one_lt hdvd
  have hfin : (UnitaryTraceFormula.ovP F q).Finite := UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := F) (p := q)
  let S : Finset (AdelicSymplecticBasics.Pl F) := S₀ ∪ hfin.toFinset
  have mS : ∀ w, w ∈ S ↔ w ∈ S₀ ∨ w ∈ UnitaryTraceFormula.ovP F q := fun w => by simp [S]
  let E : Eta p S := ⟨q, l, η, hq, hqp, (Nat.coprime_primes hl hp).2 hlp, hl.pos, hη,
    fun w hw => Finset.mem_coe.2 ((mS w).2 (.inr hw))⟩
  let χ := SplitPrimeFrobeniusCharacter.chiOf q η
  have : FiniteDimensional ℚ (cyc q) := fd_cyc hq.pos
  have hKs : Gal (F ⊔ cyc q) ≤ Gal F ⊓ χ.ker := fun g hg => by
    rw [Gal_sup] at hg
    refine ⟨hg.1, ?_⟩
    change χ g = 1
    rw [SplitPrimeFrobeniusCharacter.chi_one, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 hg.2, Units.val_one, map_one]
  obtain ⟨K, hK, hGK⟩ := fld_of_sub (Gal F ⊓ χ.ker) inferInstance hKs
  have memK : ∀ g, g ∈ Gal K ↔ g ∈ Gal F ∧ χ g = 1 := fun g => by
    rw [hGK, Subgroup.mem_inf, MonoidHom.mem_ker]
  have hFK : F ≤ K := ClassFieldsTheory.R.le_of_Gal (fun g hg => ((memK g).1 hg).1)
  have ha0 : (a : ZMod q) ≠ 0 := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1
    ((CharP.cast_eq_zero_iff (ZMod q) q p).1 (by rw [ha, h, zero_pow hl.ne_zero])))
  have hηp : η (p : ZMod q) = 1 := by rw [ha, map_pow]; exact hη _ ha0
  have hPq : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ClassFieldsTheory.R.Out q P := fun P hP hpP h =>
    hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1
      (Int.natCast_dvd_natCast.1 ((int_mem hp hP hpP q).1 (by exact_mod_cast h)))).symm
  refine ⟨S, E, χ, K, fun w hw => (mS w).2 (.inl hw), ?_, hqT, hK, hFK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases (mS w).1 hw with h | h
    · exact ⟨(hS₀ w h).1, (mS _).2 (.inl (hS₀ w h).2)⟩
    · exact ⟨SplitPrimeFrobeniusCharacter.split_of hD h, (mS _).2 (.inr (UnitaryTraceFormula.AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ h))⟩
  · intro g hg
    rw [memK]
    exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
  · intro g hg
    exact SplitPrimeFrobeniusCharacter.sq_one hlo (SplitPrimeFrobeniusCharacter.chi_pow q l η hη g) hg
  · intro P hP hpP
    have : P.IsMaximal := hP
    obtain ⟨φ, hφ⟩ := exists_frob F P
    have hout := hPq P hP hpP
    obtain ⟨f, -, hf⟩ := card_pow (k := F) inferInstance hP hp hpP
    refine ClassFieldsTheory.R.loc_le_Gal hFK hφ ((memK φ).2 ⟨hφ.1, ?_⟩) fun i hi => (memK i).2 ⟨hi.2, ?_⟩
    · rw [SplitPrimeFrobeniusCharacter.chi_one, ClassFieldsTheory.R.modCyclotomicChar_frobenius hout hφ, show GaloisComparison.qq F P = p ^ f from hf, Nat.cast_pow, map_pow, hηp,
        one_pow]
    · rw [SplitPrimeFrobeniusCharacter.chi_one, ClassFieldsTheory.R.modCyclotomicChar_eq_one_of_mem_inertia hout hi.1, Units.val_one, map_one]
  · intro P hP hqP g hg
    obtain ⟨s, hs, e⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.exists_mem_Ine_ep_eq (l := q) 1 hP hqP (ClassFieldsTheory.R.ep (q ^ 1) g)
    exact ⟨s, ⟨hs, hD P hP hqP (Ine_le_Dec P hs)⟩, SplitPrimeFrobeniusCharacter.chi_eq q η (SplitPrimeFrobeniusCharacter.ep_eq_of_level_eq (pow_one q) e)⟩
  · obtain ⟨g₀, hg₀⟩ := ClassFieldsTheory.R.modCyclotomicChar_surjective (m := q) (Units.mk0 x₀ hx₀)
    obtain ⟨s, hs, e⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.exists_mem_Ine_ep_eq (l := q) 1 hP₀ hqP₀ (ClassFieldsTheory.R.ep (q ^ 1) g₀)
    refine ⟨s, hD P₀ hP₀ hqP₀ (Ine_le_Dec P₀ hs), fun h => hηx₀ ?_⟩
    rw [SplitPrimeFrobeniusCharacter.chi_one, SplitPrimeFrobeniusCharacter.ep_eq_of_level_eq (pow_one q) e, hg₀, Units.val_mk0] at h
    exact h
  · intro w hw v φ hφ
    exact SplitPrimeFrobeniusCharacter.frob_val q η (fun h => hw ((mS w).2 (.inr h))) v hφ

end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial Filter CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS LeviHeckeRing Spl IxG Kills hyperspecialAwayLevel cong IsSphG Ok GPt ParabolicLeviDatum Via)
open AutomorphicCohomology (coefficientCohomology)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
def InteriorClassesShiftFamilies (s : Prop) (n : ℕ) : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (S : Finset (Pl F)) (a : Pl F), StandingHypotheses ι E₀ n S a →
  ∃ o : Pl F → Fin n → ℕ, IsLevelOrder s a o ∧ ∀ (lam : (F →+* ℂ) → Fin n → ℤ) (d : ℕ) (W : maximalLevel n S a o →* Matrix (Fin d) (Fin d) (Ol p)) (D : ℕ),
  (∀ τ, Antitone (lam τ)) → WeightedShifting.IsLatticeOfWeight ι a lam (maximalLevel n S a o) W → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ B : ℕ, ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ,
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∃ N : ℕ, ∀ (k : ℕ) (m : Pl F → ℕ), Deep p a k m₀ m →
  ∃ (Γ : Subgroup (GLq F n)) (m' : Pl F → ℕ) (h : Γ ≤ maximalLevel n S a o), Γ ≤ lev n S m a o ∧ (Γ.subgroupOf (lev n S m a o)).Normal ∧
    lev n S m' a o ≤ Γ ∧ Deep p a k m₀ m' ∧ ∀ A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S), IsSphG p A →
    ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S), (∀ i, IsSumOfPolarisedTwists ι s B a (x i).lam (2 * n)) ∧ ∀ q ≤ D, ∃ u : ℤ, (j : ℤ) ≤ |u| ∧ |u| ≤ j + n ∧
      ∀ t ∈ ((WeightedShifting.gI p ℓ (WeightedShifting.galoisPointVanishingIdeal p ι x)) ^ N).map (WeightedShifting.siegelSatake p n S u),
        ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
          (AutomorphicCohomology.coefficientModule A (mRep p k (W.comp (Subgroup.inclusion h))) ((rationalToAdelicGL₅ F n).comp Γ.subtype)) q, t • y = 0
def FullLevelVirtualTraceOfInputs : Prop := ∀ s n, 0 < n → IntegralDuality.BdK → WeightedShifting.HochschildSerreIdealPower → AutomorphicCohomology.CohIso → NSt → GenericLocusProperties → VirtualTracesFromGaloisPoints s → CoefficientDevissage → LevelBasicProperties₂ → IrreducibleWeightDecomposition → OrderChangeAndFlagStabilisers s → TwI → InteriorClassesShiftFamilies s n →
  TGf s n → EmptyFaceVirtualTrace s n
end NonPolarizableAndCovers.J
end
end
section
namespace NonPolarizableAndCovers.J
structure NonPolarizableStatements : Prop where
  nst : NSt
  genA : GenericLocusProperties
  genP : CuspFormGenericityOfPurity
  virasoroOrVirtualTraces : ∀ s, VirtualTracesFromGaloisPoints s
  face : FaceVanishingWithCoefficients
  prod : ProductAnnihilationWithCoefficients
  dev : CoefficientDevissage
  levB : LevelBasicProperties₂
  brn : Brn
  algC : AlgebraicLatticeClosure₂
  dec : DecompositionOfHighestWeight
  par : UnipotentCrossedHomAtLevel
  flag : ∀ s, OrderChangeAndFlagStabilisers s
  twI : TwI
  parK : ParabolicAnnihilationOfInputs
  boundaryVirtualTraceInduction₂ : BoundaryVirtualTraceInduction
  tg0 : FullLevelVirtualTraceOfInputs
  virtualTraceRankInduction₂ : VirtualTraceRankInduction
  eig : EigenclassExistenceOfInputs
  auxiliaryHypothesis₂ : VirtualTraceConsequence
structure Ext : Prop where
  alt : WeightedShifting.AltCoh
  sat : WeightedShifting.GlobalSatakeParabolic
  localIwahori : WeightedShifting.LocalIwasawaDecomposition₂
  nil : WeightedShifting.HochschildSerreIdealPower
  act : WeightedShifting.SphericalOperatorsAct
  pure : WeightedShifting.PureSat
  iso : AutomorphicCohomology.CohIso
  res : AutomorphicCohomology.ResAct
  hwd : AutomorphicCohomology.HighestWeightDecomposition
  a2i : AutomorphicCohomology.A2i
  bdK : IntegralDuality.BdK
  bc : IntegralDuality.BaseCh
  fin : IntegralDuality.FinTop
  shP : IntegralDuality.ShP
  part : IntegralDuality.PartGL
  geo : IntegralDuality.GeneralLinearGeometricData
  pull : IntegralDuality.GeometricDatumSLevel
  neat : IntegralDuality.CongruenceTorsionFree
  coh : IntegralDuality.ValuationNoetherianCoherent
  sep : IntegralDuality.ValuationAdicallyClosedSubmodules
  loc : IntegralDuality.CohomologyInvertingP
theorem dsB_of_statements_of_interiorClasses (o : NonPolarizableStatements) (x : Ext) (s : Prop) (h : ∀ n, 0 < n → InteriorClassesShiftFamilies s n) : DsB s :=
  have pk : FaceFromLeviFactors := o.parK x.alt x.sat x.localIwahori x.iso x.res o.face o.prod o.dev o.levB o.brn o.algC o.par
  o.auxiliaryHypothesis₂ s x.act o.genA (o.genP x.pure)
    (o.eig s x.a2i x.iso x.hwd x.bc x.fin x.shP x.part x.geo x.pull x.neat x.coh x.sep x.loc x.nil o.levB)
    (o.virtualTraceRankInduction₂ s (fun n ih => o.boundaryVirtualTraceInduction₂ s n x.act o.nst o.genA (o.virasoroOrVirtualTraces s) pk ih) fun n hn hf =>
      o.tg0 s n hn x.bdK x.nil x.iso o.nst o.genA (o.virasoroOrVirtualTraces s) o.dev o.levB (o.dec x.hwd) (o.flag s) o.twI (h n hn) hf)
end NonPolarizableAndCovers.J
end
section
open MvPolynomial
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IntegralPowerMultiple
variable {p : ℕ} [Fact p.Prime]

theorem pow_mul_mem (x : Ql p) : ∃ c : ℕ, (p : Ql p) ^ c * x ∈ Ol p := by
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖x‖ + 1) by positivity)
    (WeightedShifting.IntegralHeckePolynomial.norm_p_lt_one (p := p))
  refine ⟨c, (WeightedShifting.IntegralHeckePolynomial.mem_integers_iff_norm_le_one₉ _).2 ?_⟩
  rw [norm_mul, norm_pow]
  have h1 : 0 ≤ ‖(p : Ql p)‖ ^ c := by positivity
  rw [lt_div_iff₀ (by positivity)] at hc
  nlinarith [norm_nonneg x]

theorem pow_mul_mem' {x : Ql p} {c d : ℕ} (h : (p : Ql p) ^ c * x ∈ Ol p) (hd : c ≤ d) :
    (p : Ql p) ^ d * x ∈ Ol p := by
  have hp : (p : Ql p) ∈ Ol p := natCast_mem (Ol p) p
  rw [← Nat.add_sub_cancel' hd, pow_add, mul_comm ((p : Ql p) ^ c), mul_assoc]
  exact mul_mem (pow_mem hp _) h

theorem exists_int {s : Type} (H : MvPolynomial s (Ql p)) : ∃ (c : ℕ) (H' : MvPolynomial s (Ol p)),
    map (algebraMap (Ol p) (Ql p)) H' = C ((p : Ql p) ^ c) * H := by
  classical
  choose cx hcx using (pow_mul_mem (p := p))
  refine ⟨H.coeffs.sup cx, ?_⟩
  have : C ((p : Ql p) ^ H.coeffs.sup cx) * H ∈ Set.range (map (σ := s) (algebraMap (Ol p) (Ql p))) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨m, hm, rfl⟩ := mem_coeffs_iff.1 hy
    rw [coeff_C_mul]
    have hm' : H.coeff m ∈ H.coeffs := coeff_mem_coeffs m (by
      intro h0; rw [mem_support_iff, coeff_C_mul, h0, mul_zero] at hm; exact hm rfl)
    exact ⟨⟨_, pow_mul_mem' (hcx _) (Finset.le_sup hm')⟩, rfl⟩
  obtain ⟨H', h⟩ := this
  exact ⟨H', h⟩

end IntegralPowerMultiple

theorem nSt_holds : NSt := by
  intro p _ σ f g h
  classical
  obtain ⟨s, f', g', rfl, rfl⟩ := exists_finset_rename₂ f g
  have hrad : map (algebraMap (Ol p) (Ql p)) f' ∈ (Ideal.span {map (algebraMap (Ol p) (Ql p)) g'}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ql p), mem_vanishingIdeal_iff]
    intro x hx
    have hg : aeval x (map (algebraMap (Ol p) (Ql p)) g') = 0 := hx _ (Ideal.subset_span rfl)
    let y : σ → Ql p := fun i => if hi : i ∈ s then x ⟨i, hi⟩ else 0
    have key : ∀ q : MvPolynomial s (Ol p),
        (aeval y : MvPolynomial σ (Ol p) →ₐ[Ol p] Ql p) (rename (↑) q) = aeval x (map (algebraMap (Ol p) (Ql p)) q) := by
      intro q
      have hy : y ∘ Subtype.val = x := by funext i; simp [y]
      rw [aeval_rename, aeval_map_algebraMap, hy]
    have := h (aeval y) (by rw [key]; exact hg)
    rwa [key] at this
  obtain ⟨n, hn⟩ := hrad
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton'.1 (Ideal.mul_mem_left _ (map (algebraMap (Ol p) (Ql p)) f') hn)
  obtain ⟨c, H', hH'⟩ := IntegralPowerMultiple.exists_int H
  have inj : Function.Injective (map (σ := s) (algebraMap (Ol p) (Ql p))) :=
    map_injective _ Subtype.val_injective
  have key : (p : MvPolynomial s (Ol p)) ^ c * f' ^ (n + 1) = g' * H' := by
    apply inj
    simp only [map_mul, map_pow, map_natCast, hH']
    rw [pow_succ', ← hH]
    ring
  refine ⟨n + 1, c, Nat.succ_pos _, rename (↑) H', ?_⟩
  rw [← map_mul, ← key]
  simp [map_mul, map_pow, map_natCast]

end NonPolarizableAndCovers.J
end
end
section
open NumberField CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace NonPolarizableAndCovers.J
namespace AuxiliarySplitPrime
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}

theorem exists_ell (E : Eta p S) (T : Finset ℕ) : ∃ ℓ, ℓ ∉ T ∧ Ell E ℓ := by
  classical
  have hc : AutomorphyLiftingStatement.ChebDen := WeilDeligneTheory.chebDen ClassFieldsTheory.chebotarev_holds₂
  have d1 : HasDirichletDensityOne Set.univ := AutomorphicRepresentationsGL.dens_univ ClassFieldsTheory.chebotarev_holds₂
  have hq0 : 0 < E.q₀ := E.prime.pos
  haveI : FiniteDimensional ℚ (cyc E.q₀) := fd_cyc hq0
  obtain ⟨N', hN', hle, hn⟩ := CharactersWithLocalConditions.exists_normal (F ⊔ cyc E.q₀)
  obtain ⟨l, hl, -, -, norms_le_uniformBound, hun, P, hP, hlP, φ, hφ, hg⟩ := pick hc hN' hn 1 d1 d1
    (T.sup id + S.sup (fun w : Pl F => Ideal.absNorm w.asIdeal) + E.q₀)
  have hφN : φ ∈ Gal N' := by simpa using hg
  have hD : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → Dec P' ≤ Gal F := fun P' hP' h' =>
    ((dec_all hn hl hP hlP (dec_le hN' hP (hun P hP hlP) hφ hφN) P' hP' h').trans (Gal_anti hle)).trans
      (Gal_anti le_sup_left)
  have hφc : φ ∈ Gal (cyc E.q₀) := Gal_anti (le_trans le_sup_right hle) hφN
  have hq0P : (E.q₀ : Zb) ∉ P := by
    intro h
    have hd := (int_mem hl hP hlP E.q₀).1 (by exact_mod_cast h)
    have h2 : (l : ℤ) ≤ E.q₀ := Int.le_of_dvd (by exact_mod_cast hq0) hd
    omega
  have : P.IsMaximal := hP
  have : NeZero (E.q₀ : Qb) := ⟨by exact_mod_cast hq0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb E.q₀
  have h1 := WeilDeligneTheory.frob_root hq0P hζ.pow_eq_one hφ
  have h2 := (mem_Gal_cyc.1 hφc) ζ hζ.pow_eq_one
  have hqq : GaloisComparison.qq ⊥ P = l := card_bot hl hP hlP
  rw [h2, hqq] at h1
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hl1 : 1 ≤ l := hl.one_lt.le
  have hpow : ζ ^ (l - 1) = 1 := by
    have e : ζ ^ l = ζ * ζ ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel hl1]
    rw [e] at h1
    exact (mul_left_cancel₀ hζ0 (h1.symm.trans (mul_one ζ).symm))
  obtain ⟨c, hc'⟩ := (hζ.pow_eq_one_iff_dvd (l - 1)).1 hpow
  refine ⟨l, fun hT => ?_, hl, MiddleDegreeVanishing.PlacesUpToConjugation.splitC hl hD, ?_, fun w hw hlw => ?_⟩
  · have := Finset.le_sup (f := id) hT
    simp only [id] at this
    omega
  · have e : l = E.q₀ * c + 1 := by omega
    rw [e]; push_cast; simp
  · have h1 := MiddleDegreeVanishing.PlacesUpToConjugation.absNorm_eq hl hD w hlw
    have h2 := Finset.le_sup (f := fun w : Pl F => Ideal.absNorm w.asIdeal) hw
    omega

end AuxiliarySplitPrime
end NonPolarizableAndCovers.J
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace HeckeGenericElement
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}

def heckePolynomialOverHeckeAlgebra (p : ℕ) [Fact p.Prime] (n ℓ : ℕ) (S : Finset (Pl F)) (w : Pl F) (b : Bool) : (HeckeRingGLAwayS p n S)[X] :=
  UnitarySimilitudeShimura.hpoly n ℓ fun i => WeightedShifting.tv p n S w i b

def res1 (p : ℕ) [Fact p.Prime] (n ℓ : ℕ) (S : Finset (Pl F)) (w : Pl F) (b : Bool) : HeckeRingGLAwayS p n S :=
  resultant (heckePolynomialOverHeckeAlgebra p n ℓ S w b) ((heckePolynomialOverHeckeAlgebra p n ℓ S w b).comp (C (ℓ : HeckeRingGLAwayS p n S) * X)) n n

def res2 (p : ℕ) [Fact p.Prime] (n ℓ : ℕ) (S : Finset (Pl F)) (w : Pl F) (e : ℤ) : HeckeRingGLAwayS p n S :=
  if 0 ≤ e then resultant (heckePolynomialOverHeckeAlgebra p n ℓ S (cP w) false) ((heckePolynomialOverHeckeAlgebra p n ℓ S w true).comp (C ((ℓ : HeckeRingGLAwayS p n S) ^ e.toNat) * X)) n n
  else resultant (heckePolynomialOverHeckeAlgebra p n ℓ S w true) ((heckePolynomialOverHeckeAlgebra p n ℓ S (cP w) false).comp (C ((ℓ : HeckeRingGLAwayS p n S) ^ (-e).toNat) * X)) n n

variable {n ℓ : ℕ}

theorem hp_map (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (w : Pl F) (b : Bool) :
    (heckePolynomialOverHeckeAlgebra p n ℓ S w b).map (φ : HeckeRingGLAwayS p n S →+* Ql p) = UnitarySimilitudeShimura.hpoly n ℓ fun i => φ (WeightedShifting.tv p n S w i b) := by
  rw [heckePolynomialOverHeckeAlgebra, UnitarySimilitudeShimura.CC.hpoly_map]; rfl

theorem tvZero (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (w : Pl F) (b : Bool) : φ (WeightedShifting.tv p n S w 0 b) = 1 := by
  simp [WeightedShifting.tv]

theorem comp_map (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (f : (HeckeRingGLAwayS p n S)[X]) (c : HeckeRingGLAwayS p n S) :
    (f.comp (C c * X)).map (φ : HeckeRingGLAwayS p n S →+* Ql p) = (f.map (φ : HeckeRingGLAwayS p n S →+* Ql p)).comp (C (φ c) * X) := by
  rw [Polynomial.map_comp]; simp

theorem res_iff (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (w w' : Pl F) (b b' : Bool) (c : HeckeRingGLAwayS p n S) :
    φ (resultant (heckePolynomialOverHeckeAlgebra p n ℓ S w b) ((heckePolynomialOverHeckeAlgebra p n ℓ S w' b').comp (C c * X)) n n) = 0 ↔
      ∃ y, RootAt φ ℓ w b y ∧ RootAt φ ℓ w' b' (φ c * y) := by
  rw [← AlgHom.coe_toRingHom, ← resultant_map_map, AlgHom.coe_toRingHom, comp_map, hp_map, hp_map,
    HeckePolynomialRootsResultant.res_zero_iff (HeckePolynomialRootsResultant.hpoly_monic _ _ _ (tvZero φ w b)) (HeckePolynomialRootsResultant.hpoly_natDegree _ _ _ (tvZero φ w b))
      (UnitarySimilitudeShimura.CC.natDeg_comp _ _ _ _)]
  simp [RootAt, IsRoot, eval_comp]

theorem res1_iff (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (w : Pl F) (b : Bool) :
    φ (res1 p n ℓ S w b) = 0 ↔ ∃ x y, RootAt φ ℓ w b x ∧ RootAt φ ℓ w b y ∧ x = ℓ * y := by
  rw [res1, res_iff]
  simp only [map_natCast]
  constructor
  · rintro ⟨y, h1, h2⟩; exact ⟨_, y, h2, h1, rfl⟩
  · rintro ⟨x, y, h1, h2, rfl⟩; exact ⟨y, h2, h1⟩

theorem res2_iff (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (w : Pl F) (e : ℤ) (hℓ : ℓ ≠ 0) :
    φ (res2 p n ℓ S w e) = 0 ↔ ∃ x y, RootAt φ ℓ w true x ∧ RootAt φ ℓ (cP w) false y ∧ x = (ℓ : Ql p) ^ e * y := by
  have hl : (ℓ : Ql p) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  rw [res2]
  split_ifs with he
  · rw [res_iff]
    simp only [map_pow, map_natCast]
    have ee : (ℓ : Ql p) ^ e = (ℓ : Ql p) ^ e.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg he]
    constructor
    · rintro ⟨y, h1, h2⟩; exact ⟨_, y, h2, h1, by rw [ee]⟩
    · rintro ⟨x, y, h1, h2, rfl⟩; exact ⟨y, h2, by rw [← ee]; exact h1⟩
  · rw [res_iff]
    simp only [map_pow, map_natCast]
    have ee : (ℓ : Ql p) ^ e * (ℓ : Ql p) ^ (-e).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hl]; simp
    constructor
    · rintro ⟨x, h1, h2⟩
      refine ⟨x, _, h1, h2, ?_⟩
      rw [← mul_assoc, ee, one_mul]
    · rintro ⟨x, y, h1, h2, rfl⟩
      refine ⟨_, h1, ?_⟩
      rwa [← mul_assoc, mul_comm ((ℓ : Ql p) ^ (-e).toNat), ee, one_mul]

def exps (n j : ℕ) : Finset ℤ := (Finset.Icc (-((2 * j + 4 * n ^ 2 : ℕ) : ℤ)) ((2 * j + 4 * n ^ 2 : ℕ) : ℤ)).filter
  fun e => |(|e| - 2 * (j : ℤ))| ≤ 4 * (n : ℤ) ^ 2

theorem mem_exps {j : ℕ} {e : ℤ} (h : |(|e| - 2 * (j : ℤ))| ≤ 4 * (n : ℤ) ^ 2) : e ∈ exps n j := by
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ?_, h⟩
  have h1 := (abs_le.1 h).2
  have h2 := abs_le.1 (show |e| ≤ ((2 * j + 4 * n ^ 2 : ℕ) : ℤ) by push_cast; linarith)
  exact h2

def genericResultantElement (p : ℕ) [Fact p.Prime] (n ℓ j : ℕ) (S : Finset (Pl F)) (W : Finset (Pl F)) : HeckeRingGLAwayS p n S :=
  ∏ w ∈ W, (res1 p n ℓ S w true * res1 p n ℓ S w false * ∏ e ∈ exps n j, res2 p n ℓ S w e)

theorem isGen (j : ℕ) (hℓ : ℓ.Prime) : ∃ h : HeckeRingGLAwayS p n S, IsGen n j ℓ h := by
  have hfin : {w : Pl F | (ℓ : 𝓞 F) ∈ w.asIdeal}.Finite :=
    Set.finite_coe_iff.mp (AutomorphicCohomology.ConjugatePlacePairs.finite_over (E := F) hℓ)
  refine ⟨genericResultantElement p n ℓ j S hfin.toFinset, fun φ => ?_⟩
  rw [genericResultantElement, map_prod, Ne, Finset.prod_eq_zero_iff, not_exists, Gen]
  refine forall_congr' fun w => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and]
  refine forall_congr' fun hw => ?_
  simp only [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff, not_or, not_exists, not_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun b x y hx hy hxy => ?_, fun e x y he hx hy hxy => ?_⟩
    · cases b
      · exact h2 ((res1_iff φ w false).2 ⟨x, y, hx, hy, hxy⟩)
      · exact h1 ((res1_iff φ w true).2 ⟨x, y, hx, hy, hxy⟩)
    · exact h3 e (mem_exps he) ((res2_iff φ w e hℓ.ne_zero).2 ⟨x, y, hx, hy, hxy⟩)
  · rintro ⟨g1, g2⟩
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun e he h => ?_⟩
    · obtain ⟨x, y, hx, hy, hxy⟩ := (res1_iff φ w true).1 h
      exact g1 true x y hx hy hxy
    · obtain ⟨x, y, hx, hy, hxy⟩ := (res1_iff φ w false).1 h
      exact g1 false x y hx hy hxy
    · obtain ⟨x, y, hx, hy, hxy⟩ := (res2_iff φ w e hℓ.ne_zero).1 h
      exact g2 e x y (Finset.mem_filter.1 he).2 hx hy hxy

end HeckeGenericElement
end NonPolarizableAndCovers.J
end
end
