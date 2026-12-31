import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.PatchingBaseChanges
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.DihedralTensorProduct
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.FieldExtension
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

def symMat {A : Type} [CommRing A] (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin (k + 1)) (Fin (k + 1)) A :=
  fun i j => ((C (x 0 0) + C (x 1 0) * X) ^ (k - j.val) * (C (x 0 1) + C (x 1 1) * X) ^ j.val).coeff i.val
def IsSym {A : Type} [CommRing A] (k : ℕ) (H : Subgroup G) (Y : Rep 2 A) (S : AutomorphyLiftingStatement.Rep (k + 1) A) : Prop :=
  ∀ g ∈ H, (S g).val = symMat k (Y g).val
def symPowerWeights (k : ℕ) (a b : ℤ) : Multiset ℤ := (Multiset.range (k + 1)).map fun i : ℕ => ((k : ℤ) - i) * a + i * b
def IsCosetRepresentativeSystem {I : Type} (L M : Fld) (σ : I → G) : Prop := (∀ i, σ i ∈ Gal L) ∧ ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M
def IsInducedInBasis {A I : Type} [CommRing A] {N d : ℕ} (L M : Fld) (σ : I → G) (e : Fin N ≃ I × Fin d) (Z : Rep d A)
    (B : Rep N A) : Prop := ∀ g ∈ Gal L, ∀ s t, (B g).val s t =
  if (σ (e s).1)⁻¹ * g * σ (e t).1 ∈ Gal M then (Z ((σ (e s).1)⁻¹ * g * σ (e t).1)).val (e s).2 (e t).2 else 0
def inducedWeights {I : Type} [Fintype I] (σ : I → G) (ν : HodgeTateWeightFamily p) : HodgeTateWeightFamily p := fun j => ∑ i, ν (j.comp (σ i : Qb →+* Qb))

def IndX : Prop := ∀ (p N d : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) [NumberField L] [NumberField M] (I : Type) [Fintype I]
  (σ : I → G) (e : Fin N ≃ I × Fin d) (w : ℤ) (ν : HodgeTateWeightFamily p) (Z : Rep d (Ol p)) (B : Rep N (Ol p)) (π : Cusp M (Fin d)),
  0 < d → Fd L → Fd M → GalOver L M → IsCosetRepresentativeSystem L M σ → IsInducedInBasis L M σ e Z B → IsRep (Gal L) B → Aut M ι w ν Z π →
  (∀ j, (inducedWeights σ ν j).Nodup) → Irr (Gal L) (gen B) → ∃ Ψ : Cusp L (Fin N), Aut L ι w (inducedWeights σ ν) B Ψ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (∀ g ∈ Gal L, Ine (g • P) ⊓ Gal L ≤ Gal M ∧ Sph π (g • P)) → Sph Ψ P
def SymX : Prop := ∀ (p k : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (w : ℤ)
  (a b : (Qb →+* Ql p) → ℤ) (Y : Rep 2 (Ol p)) (S : Rep (k + 1) (Ol p)) (π : Cusp K (Fin 2)), Fd K →
  Aut K ι w (fun j => {a j, b j}) Y π → IsSym k (Gal K) Y S → IsRep (Gal K) S → Irr (Gal K) (gen S) →
  ∃ Ψ : Cusp K (Fin (k + 1)), Aut K ι (k * w) (fun j => symPowerWeights k (a j) (b j)) S Ψ ∧
    ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph Ψ P
def AlgebraicCharactersSplitOverP : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ) (a : (Qb →+* Ql p) → ℤ), Fd K →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl K P) → AutomorphyLifting.X.IsConjugateSymmetricWeights K e (fun j => {a j}) →
  ∃ (θ : G → (Ol p)ˣ) (χ : Cusp K (Fin 1)) (N : Fld), Aut K ι e (fun j => {a j}) (c1 θ) χ ∧ IsSymmetricallyPolarised K e (c1 θ) ∧
    IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ) ∧ FiniteDimensional ℚ N ∧ ∀ (K' : Fld) [NumberField K'] (χ' : Cusp K' (Fin 1)), FieldTower₃ K K' →
      Aut K' ι e (fun j => {a j}) (c1 θ) χ' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc K' P ≤ Gal N →
        Sph χ' P ∧ PadicHodge.D.cris 1 p K' P (c1 θ)
def LocY : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K → Aut K ι e μ r π → Irr (Gal K) (gen r) →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    (e = AutomorphyLifting.E.hf n → Sph π P → Unram K P r ∧ IsPotentiallyUnramifiedPure ι K P r) ∧ (n = 1 → IsPotentiallyUnramifiedPure ι K P r)

structure AutomorphicTransferInputs₂ : Prop where
  laws : RegularReciprocity.W0.Laws
  calc' : RegularReciprocity.W0.Calc
  cusp : RegularReciprocity.W0.Cusp
  basic : RegularReciprocity.Basic
  hodge : RegularReciprocity.Hodge
def BrG : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K →
  (∀ r : Rep n (Ol p), (IsRep (Gal K) r ↔ DworkFamily.St.IsRep K (gen r)) ∧ (AutomorphyLifting.UnrAe K r ↔ RegularReciprocity.St.IsUnramifiedAlmostEverywhere K (gen r)) ∧
    (Irr (Gal K) (gen r) ↔ RegularReciprocity.St.Irr K (gen r)) ∧ (AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) ↔ RegularReciprocity.St.IsSemisimpleOver K (gen r)) ∧
    (0 < n → IsRep (Gal K) r → (IsIrreducibleOnCyclotomicTower K r ↔ RegularReciprocity.St.IrrInf K (gen r))) ∧ (StrIrr K r ↔ RegularReciprocity.StrIrr K (gen r)) ∧
    (IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) r ↔ RegularReciprocity.IsSymmetricPairingPolarised K (gen r)) ∧
    (∀ ι e, Fd K → IsRep (Gal K) r → (IsPolarisedOnTraces K e r ↔ RegularReciprocity.PolTr K ι e 1 (gen r))) ∧
    (∀ μ : HodgeTateWeightFamily p, (IsRep (Gal K) r ∧ AutomorphyLifting.UnrAe K r ∧ IsPotCrystallineWithWeights K μ r ∧ ∀ j, (μ j).card = n) ↔ RegularReciprocity.Geo .pcr K μ (gen r)) ∧
    ∀ (m : ℕ) (r' : Rep m (Ol p)), RegularReciprocity.IsTens (Gal K) (gen r) (gen r') (gen (tn r r'))) ∧
  (∀ ρ : DworkFamily.St.Rep p n, DworkFamily.St.IsRep K ρ → ∃ r : Rep n (Ol p), IsRep (Gal K) r ∧ RegularReciprocity.St.Iso K ρ (gen r)) ∧
  (Fd K → RegularReciprocity.IsCMNumberField₂ K ∧ RegularReciprocity.IsConstantSignCharacter K 1 ∧ RegularReciprocity.GalP K = Gal (kp K)) ∧
  (∀ L : Fld, (GalOver K L ↔ K ≤ L ∧ RegularReciprocity.Stable (Gal K) L) ∧ (Chain K L ↔ RegularReciprocity.GalChain K L)) ∧
  ∀ (M : Fld) (I : Type) [Fintype I] (d : ℕ) (σ : I → G) (e : Fin n ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep n (Ol p)),
    K ≤ M → IsCosetRepresentativeSystem K M σ → IsInducedInBasis K M σ e Z B → IsHom (Gal M) Z → RegularReciprocity.IsInd K M σ (gen Z) (gen B)
def AutomorphicNotionsComparison : Prop := RegularReciprocity.W0.Laws → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K], RegularReciprocity.Nice K →
  (∀ s : RegularReciprocity.W0.C K, RegularReciprocity.W0.rk s = n → ∃ (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary), s = RegularReciprocity.ofUnitaryCuspForm π hn u) ∧
  ∀ (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary), RegularReciprocity.W0.rk (RegularReciprocity.ofUnitaryCuspForm π hn u) = n ∧
    (∀ P, Sph π P ↔ RegularReciprocity.W0.sph (RegularReciprocity.ofUnitaryCuspForm π hn u) P) ∧ (∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = RegularReciprocity.W0.inf (RegularReciprocity.ofUnitaryCuspForm π hn u) φ) ∧
    (Fd K → (IsUnitaryConjSelfDual π ↔ RegularReciprocity.World.IsConjugateSelfDualTwist (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn u} 1)) ∧
    ∀ (e : ℤ) (r : Rep n (Ol p)), AutomorphyLifting.E.IsAttachedHalfExponent π ι e r ↔
      IsRep (Gal K) r ∧ AutomorphyLifting.UnrAe K r ∧ RegularReciprocity.World.FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι {RegularReciprocity.ofUnitaryCuspForm π hn u} e (gen r)
def SymIn : Prop := ∀ (K : Type) [Field K] [NumberField K], SolubleTowers.Admissible K → RamanujanSelberg.SymmetricPowerLifts K
def TrA : Prop := AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → BcX ∧ TensorProductProperties ∧ TwX ∧ AutPol
def TrB : Prop := AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → AutPol → IndX ∧ (SymIn → SymX)
def ChW (ι : Ql p ≃+* ℂ) (K : Fld) (P : Ideal Zb) (θ : G → (Ol p)ˣ) (e : ℤ) : Prop := ∃ N : Fld, K ≤ N ∧
  FiniteDimensional ℚ N ∧ Unram N P (c1 θ) ∧ ∀ φ, IsFrob N P φ →
    ‖ι ((θ φ : Ol p) : Ql p)‖ = (GaloisComparison.qq N P : ℝ) ^ (-(e : ℝ) / 2)
def AlgebraicCharacterPure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ) (a : (Qb →+* Ql p) → ℤ)
  (θ : G → (Ol p)ˣ), Fd K → (∀ χ : Cusp K (Fin 1), Aut K ι e (fun j => {a j}) (c1 θ) χ →
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ChW ι K P θ e) ∧
  (IsRep (Gal K) (c1 θ) → AutomorphyLifting.UnrAe K (c1 θ) → IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ) → IsPolarisedOnTraces K e (c1 θ) →
    ∃ χ : Cusp K (Fin 1), Aut K ι e (fun j => {a j}) (c1 θ) χ)
def TrC : Prop := AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → AutPol → AutomorphyLifting.E.GaloisRepresentationExistsEveryRank → AutomorphyLifting.E.At → PolarisedDeformation.K.Fl → PolarisedDeformation.K.Up → PolarisedDeformation.K.Lo → PolarisedDeformation.K.Kill → AutomorphyLifting.T.Tow →
  WeilDeligneTheory.CMCharacterExistence → (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p ∧ PadicHodge.T.Trans p) → BcX → AlgebraicCharacterPure ∧ AlgebraicCharactersSplitOverP ∧ ExistsCrystallineAlgebraicCharacter
def LocalTransferImplication : Prop := AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → AutomorphyLifting.E.GaloisRepresentationExistsEveryRank → LocY
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open RegularReciprocity (W0)
variable {p n : ℕ} [Fact p.Prime]

structure AutW (𝓛 : LocalTheoryOverP) (b : Prop) (L : Fld) (ι : Ql p ≃+* ℂ) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (s : W0.C L) :
    Prop where
  mt : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {s} e (gen r)
  wt : RegularReciprocity.World.WtI (W := W0) ι {s} e μ
  pol : RegularReciprocity.World.IsPolarisedIf (W := W0) b {s}
  sph : 𝓛.sph → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W0.sph s P
def MatchedPotentiallyAutomorphic (𝓛 : LocalTheoryOverP) (b : Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
  (ρ B : Rep n (Ol p)) (π : Cusp K (Fin n)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → MatchG 𝓛 K ι (AutomorphyLifting.E.hf n) μ ρ B π →
  (b → IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) ρ) → ∃ (L : Fld) (s : W0.C L), Ext K L Y ∧ AutW 𝓛 b L ι (AutomorphyLifting.E.hf n) μ ρ s
structure SharedTransferHypotheses : Prop where
  win : F.AutomorphicTransferInputs₂
  brG : F.BrG
  brA : F.AutomorphicNotionsComparison
  avoidFieldsTransfer : AvoidFieldsAndWitnesses
  frattiniAvoidField₂ : FrattiniAvoidFieldKeepsJointImage
  jd0 : JointDensityDichotomy
  jd1 : JointDensityByDimension
  spanT : TensorProductSpans
  auxiliaryHypothesis₃ : TnL
  isoL : IsomorphismInvariance₂
  upL : UpL
  relT : PotentiallyCrystallineLaws
  bc : BcX
  tensorProductTransfer₂ : TensorProductProperties
  autPol : AutPol
def UntensoringTransfer : Prop := ∀ (𝓛 : LocalTheoryOverP) (b : Prop), SharedTransferHypotheses → 𝓛.Laws → W0.GaloisRepOfForms b → W0.Untensoring → PT 𝓛 b → MatchedPotentiallyAutomorphic 𝓛 b
def RemoveInducedFactor (𝓛 : LocalTheoryOverP) (b : Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsIrreducibleOnCyclotomicTower K r → DworkFamily.IsRegularHodgeTate n μ →
  (b → IsSymmetricallyPolarised K e r) → (∀ Y', IsAvoidField K Y' → FilOut 𝓛 b K Y' ι e μ r) →
  ∃ (L : Fld) (s : W0.C L), Ext K L Y ∧ AutW 𝓛 False L ι e μ r s
def UninducingTransfer : Prop := ∀ (𝓛 : LocalTheoryOverP) (b : Prop), SharedTransferHypotheses → W0.GaloisRepOfForms b → W0.UninducingProperty → MatchedPotentiallyAutomorphic 𝓛 b → RemoveInducedFactor 𝓛 b
def FilC (k : RegularReciprocity.St.Kind) (𝒞 : RegularReciprocity.Cls) (𝓛 : LocalTheoryOverP) (b : Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p)
  (K : Fld) (ρ : DworkFamily.St.Rep p n) (r : Rep n (Ol p)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → RegularReciprocity.St.RegGeom k K μ ρ → RegularReciprocity.St.IrrInf K ρ →
  𝒞 p n ι μ K ρ → IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) →
  ∃ e : ℤ, (b → IsSymmetricallyPolarised K e r) ∧ ∀ Y, IsAvoidField K Y → FilOut 𝓛 b K Y ι e μ r
def FdUp : Prop := ∀ F X : Fld, RegularReciprocity.IsCMNumberField₂ F → FiniteDimensional ℚ X → GalOver F X → ∃ K, Fd K ∧ Chain F K ∧ LinearlyDisjointFromGalois F K X
def PAg : Prop := ∀ (k : RegularReciprocity.St.Kind) (𝒞 : RegularReciprocity.Cls) (𝓛 : LocalTheoryOverP) (b : Prop), SharedTransferHypotheses → FdUp → 𝒞.Up → (k = .pcr → 𝓛.sph) →
  FilC k 𝒞 𝓛 b → RemoveInducedFactor 𝓛 b → W0.PotentialAutomorphyAvoiding k 𝒞
def PolarisedSymmetricTypes : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (e : ℤ) (r : Rep n (Ol p)), Fd K → IsRep (Gal K) r → IsSymmetricallyPolarised K e r →
  ConjugateMonodromyAgrees K r
def PotCrystallineClasses : Prop := SharedTransferHypotheses → PolarisedSymmetricTypes → FIL → FilC .pcr RegularReciprocity.clsPol potCrystallineLocalTheory True ∧ FilC .pcr RegularReciprocity.clsSym potCrystallineLocalTheory False
def ExtSym : Prop := RegularReciprocity.Basic → W0.PAs → W0.PAe .pcr
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
def BigAutomorphicHodgeTateRegular : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (R : Rep n (Ol p))
  (π : Cusp K (Fin n)), 1 < n → Fd K → Aut K ι (AutomorphyLifting.E.hf n) μ R π → IsSphericalOverP p π → IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) R → RegularElementsSpan₂ K R R →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPotentiallyGenericAt K P R) → ∃ ν, IsPotCrystallineWithWeights K ν R ∧ DworkFamily.IsRegularHodgeTate n ν
def CrystallineLiftingImplication : Prop := SharedTransferHypotheses → FramedDeformation.T.PolarisedLiftingPotCrystalline → AutomorphyLiftingStatement₂ potCrystallineLocalTheory True False
def RegAd : Prop := SharedTransferHypotheses → LatticesWithEqualReductions True → CrystallineOverP₂ → FramedDeformation.T.PolarisedLiftingPotCrystalline → BigAutomorphicHodgeTateRegular
def CrystallineOverPOfAnyWeight : Prop := FramedDeformation.CrystallineBox.CrystallineAnyWeight → CrystallineOverP₂
end DeRhamReciprocity
end
end
section

noncomputable section
namespace DeRhamReciprocity
open RegularReciprocity (W0)
structure Parts : Prop where
  pt : PTOf
  ut1 : UntensoringTransfer
  ut2 : UninducingTransfer
  potentialAutomorphy₂ : PAg
  fd : FdUp
  ssl : ∀ b, LatticesWithEqualReductions b
  unten : W0.Untensoring
  unind : W0.UninducingProperty
theorem core_of (t : SharedTransferHypotheses) (x : Parts) (k : RegularReciprocity.St.Kind) (𝒞 : RegularReciprocity.Cls) (𝓛 : LocalTheoryOverP) (b T : Prop) (laws : 𝓛.Laws)
    (gal : W0.GaloisRepOfForms b) (up : 𝒞.Up) (hk : k = .pcr → 𝓛.sph) (seed : InitialAutomorphicRepExists T) (lift : AutomorphyLiftingStatement₂ 𝓛 b T) (fil : FilC k 𝒞 𝓛 b) :
    W0.PotentialAutomorphyAvoiding k 𝒞 :=
  x.potentialAutomorphy₂ k 𝒞 𝓛 b t x.fd up hk fil (x.ut2 𝓛 b t gal x.unind (x.ut1 𝓛 b t laws gal x.unten
    (x.pt 𝓛 b T laws t.avoidFieldsTransfer seed lift (x.ssl b) t.auxiliaryHypothesis₃ t.isoL t.upL t.relT t.frattiniAvoidField₂ t.bc t.tensorProductTransfer₂ t.jd0 t.jd1 t.spanT)))
theorem potentialAutomorphy_potCrystalline_of (t : SharedTransferHypotheses) (x : Parts) (c : RegularReciprocity.World.ClsUp) (s : PolarisedSymmetricTypes) (fc : PotCrystallineClasses) (fil : FIL) {T : Prop}
    (seed : InitialAutomorphicRepExists T) (lift : AutomorphyLiftingStatement₂ potCrystallineLocalTheory True T) : W0.PotentialAutomorphyPolarised .pcr :=
  core_of t x .pcr RegularReciprocity.clsPol potCrystallineLocalTheory True T t.relT.laws t.win.laws.gal c.1 (fun _ => trivial) seed lift (fc t s fil).1
theorem pAs_of_symP_fil_seed_liftX (t : SharedTransferHypotheses) (x : Parts) (c : RegularReciprocity.World.ClsUp) (s : PolarisedSymmetricTypes) (fc : PotCrystallineClasses) (fil : FIL) {T : Prop}
    (gal : W0.GaloisRepOfForms False) (seed : InitialAutomorphicRepExists T) (lift : AutomorphyLiftingStatement₂ potCrystallineLocalTheory False T) : W0.PAs :=
  core_of t x .pcr RegularReciprocity.clsSym potCrystallineLocalTheory False T t.relT.laws gal c.2.2.2.2 (fun _ => trivial) seed lift (fc t s fil).2
end DeRhamReciprocity
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.FormConversionRank
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {n : ℕ} {K : Fld} [NumberField K]

theorem rk_ofUnitaryCuspForm (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary) : RegularReciprocity.W0.rk (RegularReciprocity.ofUnitaryCuspForm π hn u) = n := rfl

theorem ofUnitaryCuspForm_surj (s : RegularReciprocity.W0.C K) (h : RegularReciprocity.W0.rk s = n) :
    ∃ (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary), s = RegularReciprocity.ofUnitaryCuspForm π hn u := by
  obtain ⟨fd, ⟨⟨m, π⟩, hm, u⟩⟩ := s
  change m = n at h
  subst h
  exact ⟨π, hm, u, rfl⟩

theorem sph_iff (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary) (P : Ideal Zb) :
    Sph π P ↔ RegularReciprocity.W0.sph (RegularReciprocity.ofUnitaryCuspForm π hn u) P := Iff.rfl

theorem inf_eq (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary) (φ : Qb →+* ℂ) :
    π.inf (rsC K φ) = RegularReciprocity.W0.inf (RegularReciprocity.ofUnitaryCuspForm π hn u) φ := rfl

theorem cpow_half_eq_sqrt_zpow₂ (q : ℕ) (e : ℤ) : (q : ℂ) ^ ((e : ℂ) / 2) = ((Real.sqrt q : ℝ) : ℂ) ^ e := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rw [← Complex.cpow_int_mul]
  congr 1
  ring

end DeRhamReciprocity.F.FormConversionRank
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.FormConversionSatake
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime] {K : Fld} [NumberField K]

theorem off_sub {B B' : Finset ℕ} {P : Ideal Zb} (h : B ⊆ B') (o : AutomorphyLiftingStatement.Off B' P) : AutomorphyLiftingStatement.Off B P :=
  fun q hq pq => o q (h hq) pq

theorem sat_ofUnitaryCuspForm (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary) (P : Ideal Zb) (hP : P.IsMaximal) :
    RegularReciprocity.World.satI (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn u} P = AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v) := by
  rw [RegularReciprocity.World.satI, Multiset.singleton_bind]
  show (if h : P.IsMaximal then _ else 0) = _
  rw [dif_pos hP]
  rfl

theorem hp_eq (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphyLifting.E.hp π e P hP = ((RegularReciprocity.World.satI (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn u} P).map fun z =>
      X - C (((Real.sqrt (DworkFamily.St.qN K P) : ℝ) : ℂ) ^ e * z)).prod := by
  rw [sat_ofUnitaryCuspForm π hn u P hP, AutomorphyLifting.E.hp]
  congr 2
  funext z
  rw [FormConversionRank.cpow_half_eq_sqrt_zpow₂]
  rfl

theorem attached_iff_isRep_unramified_matches (hbas : RegularReciprocity.World.CuspFormBasicLaws RegularReciprocity.W0) (hN : RegularReciprocity.Nice K) (π : Cusp K (Fin n)) (hn : 0 < n)
    (u : π.Unitary) (ι : Ql p ≃+* ℂ) (e : ℤ) (r : Rep n (Ol p)) :
    AutomorphyLifting.E.IsAttachedHalfExponent π ι e r ↔ IsRep (Gal K) r ∧ AutomorphyLifting.UnrAe K r ∧ RegularReciprocity.World.FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι {RegularReciprocity.ofUnitaryCuspForm π hn u} e (gen r) := by
  constructor
  · rintro ⟨hr, B, hB⟩
    refine ⟨hr, ⟨B, fun P hP o => (hB P hP o).2.1⟩, B, fun P hP o f hf => ?_⟩
    have h2 := (hB P hP o).2.2 f hf
    rw [← hp_eq π hn u e P hP, ← h2, Polynomial.map_map]
    simp
  · rintro ⟨hr, ⟨B1, h1⟩, ⟨B2, h2⟩⟩
    obtain ⟨B3, h3⟩ := (hbas K hN (RegularReciprocity.ofUnitaryCuspForm π hn u)).2.1
    refine ⟨hr, B1 ∪ B2 ∪ B3, fun P hP o => ⟨?_, h1 P hP (off_sub (by intro x; simp; tauto) o), fun f hf => ?_⟩⟩
    · exact h3 P hP (off_sub (by intro x; simp; tauto) o)
    · rw [h2 P hP (off_sub (by intro x; simp; tauto) o) f hf, Polynomial.map_map, hp_eq π hn u e P hP]
      simp

end DeRhamReciprocity.F.FormConversionSatake
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.ComplexConjugationPlaces
variable {K : Fld} [NumberField K]

theorem cc_conj {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : PolarisedDeformation.GreenbergWilesCohomology.Conj c := by
  obtain ⟨φ, hφ⟩ := hc
  exact ⟨φ, hφ⟩

theorem cmf (hF : PolarisedDeformation.Fd K) (hN : RegularReciprocity.Nice K) : IsCMField K := by
  obtain ⟨_, h | h⟩ := hN
  · exfalso
    let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
    refine hF.1.cx c ⟨φ, hc⟩ ?_
    rw [CharactersWithLocalConditions.mem_Gal]
    intro x hx
    apply φ.injective
    rw [hc]
    have := IsTotallyReal.isReal (InfinitePlace.mk (φ.comp (algebraMap K Qb)))
    rw [InfinitePlace.isReal_mk_iff] at this
    have h2 := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 this) ⟨x, hx⟩
    rw [ComplexEmbedding.conjugate_coe_eq] at h2
    exact h2
  · exact h

theorem complexConj_mem_gal_maxReal {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal (PolarisedDeformation.kp K) := by
  rw [CharactersWithLocalConditions.mem_Gal]
  intro x hx
  have hx2 := (IntermediateField.mem_inf.1 hx).2
  exact (IntermediateField.mem_fixedField_iff _ _).1 hx2 c (Subgroup.subset_closure (cc_conj hc))

theorem cc_out (hF : PolarisedDeformation.Fd K) {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∉ Gal K :=
  hF.1.cx c (cc_conj hc)

theorem conjPlace_place_eq [IsCMField K] (hF : PolarisedDeformation.Fd K) {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphicTensorProduct.cv (PolarisedDeformation.mm2.pv K P hP) = PolarisedDeformation.mm2.pv K (c • P) (WeilDeligneTheory.max_smul c hP) :=
  PolarisedDeformation.mm2.cv_pv_eq_pv_smul hP (complexConj_mem_gal_maxReal hc) (cc_out hF hc)

theorem placeMap_complexConj_eq_conjPlace [IsCMField K] (v : AutomorphicTensorProduct.Pl K) : AutomorphicRepresentationsGL.plE (AutomorphicRepresentationsGL.cc0 K) v = AutomorphicTensorProduct.cv v := LocalLanglandsCorrespondence.ch.mapPlace_complexConj v

end DeRhamReciprocity.F.ComplexConjugationPlaces
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.GaloisBridgeStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def RepConditionsComparison : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K → ∀ r : Rep n (Ol p),
  (IsRep (Gal K) r ↔ DworkFamily.St.IsRep K (gen r)) ∧ (AutomorphyLifting.UnrAe K r ↔ RegularReciprocity.St.IsUnramifiedAlmostEverywhere K (gen r)) ∧
  (Irr (Gal K) (gen r) ↔ RegularReciprocity.St.Irr K (gen r)) ∧ (AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) ↔ RegularReciprocity.St.IsSemisimpleOver K (gen r)) ∧
  (StrIrr K r ↔ RegularReciprocity.StrIrr K (gen r)) ∧
  (∀ μ : HodgeTateWeightFamily p, (IsRep (Gal K) r ∧ AutomorphyLifting.UnrAe K r ∧ IsPotCrystallineWithWeights K μ r ∧ ∀ j, (μ j).card = n) ↔ RegularReciprocity.Geo .pcr K μ (gen r))
def BurnsideSpanningIrreducible : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K → ∀ r : Rep n (Ol p),
  0 < n → IsRep (Gal K) r → (IsIrreducibleOnCyclotomicTower K r ↔ RegularReciprocity.St.IrrInf K (gen r))
def SymmetricPolarisationComparison : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K → ∀ r : Rep n (Ol p),
  (IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) r ↔ RegularReciprocity.IsSymmetricPairingPolarised K (gen r))
def TracePolarisationComparison : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K → ∀ r : Rep n (Ol p),
  ∀ ι e, Fd K → IsRep (Gal K) r → (IsPolarisedOnTraces K e r ↔ RegularReciprocity.PolTr K ι e 1 (gen r))
def TensorProductComparison : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K → ∀ r : Rep n (Ol p),
  ∀ (m : ℕ) (r' : Rep m (Ol p)), RegularReciprocity.IsTens (Gal K) (gen r) (gen r') (gen (tn r r'))
def StableLatticeExists₄ : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K →
  ∀ ρ : DworkFamily.St.Rep p n, DworkFamily.St.IsRep K ρ → ∃ r : Rep n (Ol p), IsRep (Gal K) r ∧ RegularReciprocity.St.Iso K ρ (gen r)
def GG : Prop := ∀ (K : Fld), FiniteDimensional ℚ K → Fd K → RegularReciprocity.IsCMNumberField₂ K ∧ RegularReciprocity.IsConstantSignCharacter K 1 ∧ RegularReciprocity.GalP K = Gal (kp K)
def GaloisChainComparison : Prop := ∀ (K L : Fld), FiniteDimensional ℚ K →
  (GalOver K L ↔ K ≤ L ∧ RegularReciprocity.Stable (Gal K) L) ∧ (Chain K L ↔ RegularReciprocity.GalChain K L)
def InducedRepComparison : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K →
  ∀ (M : Fld) (I : Type) [Fintype I] (d : ℕ) (σ : I → G) (e : Fin n ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep n (Ol p)),
    K ≤ M → IsCosetRepresentativeSystem K M σ → IsInducedInBasis K M σ e Z B → IsHom (Gal M) Z → RegularReciprocity.IsInd K M σ (gen Z) (gen B)

def GaloisBridgeForRepresentations : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K →
  (∀ r : Rep n (Ol p), (IsRep (Gal K) r ↔ DworkFamily.St.IsRep K (gen r)) ∧ (AutomorphyLifting.UnrAe K r ↔ RegularReciprocity.St.IsUnramifiedAlmostEverywhere K (gen r)) ∧
    (Irr (Gal K) (gen r) ↔ RegularReciprocity.St.Irr K (gen r)) ∧ (AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) ↔ RegularReciprocity.St.IsSemisimpleOver K (gen r)) ∧
    (0 < n → IsRep (Gal K) r → (IsIrreducibleOnCyclotomicTower K r ↔ RegularReciprocity.St.IrrInf K (gen r))) ∧ (StrIrr K r ↔ RegularReciprocity.StrIrr K (gen r)) ∧
    (IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) r ↔ RegularReciprocity.IsSymmetricPairingPolarised K (gen r)) ∧
    (∀ ι e, Fd K → IsRep (Gal K) r → (IsPolarisedOnTraces K e r ↔ RegularReciprocity.PolTr K ι e 1 (gen r))) ∧
    (∀ μ : HodgeTateWeightFamily p, (IsRep (Gal K) r ∧ AutomorphyLifting.UnrAe K r ∧ IsPotCrystallineWithWeights K μ r ∧ ∀ j, (μ j).card = n) ↔ RegularReciprocity.Geo .pcr K μ (gen r)) ∧
    ∀ (m : ℕ) (r' : Rep m (Ol p)), RegularReciprocity.IsTens (Gal K) (gen r) (gen r') (gen (tn r r'))) ∧
  (∀ ρ : DworkFamily.St.Rep p n, DworkFamily.St.IsRep K ρ → ∃ r : Rep n (Ol p), IsRep (Gal K) r ∧ RegularReciprocity.St.Iso K ρ (gen r)) ∧
  (Fd K → RegularReciprocity.IsCMNumberField₂ K ∧ RegularReciprocity.IsConstantSignCharacter K 1 ∧ RegularReciprocity.GalP K = Gal (kp K)) ∧
  (∀ L : Fld, (GalOver K L ↔ K ≤ L ∧ RegularReciprocity.Stable (Gal K) L) ∧ (Chain K L ↔ RegularReciprocity.GalChain K L)) ∧
  ∀ (M : Fld) (I : Type) [Fintype I] (d : ℕ) (σ : I → G) (e : Fin n ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep n (Ol p)),
    K ≤ M → IsCosetRepresentativeSystem K M σ → IsInducedInBasis K M σ e Z B → IsHom (Gal M) Z → RegularReciprocity.IsInd K M σ (gen Z) (gen B)

theorem assemble (a : RepConditionsComparison) (b : BurnsideSpanningIrreducible) (c : SymmetricPolarisationComparison) (d : TracePolarisationComparison) (e : TensorProductComparison) (f : StableLatticeExists₄) (g : GG) (h : GaloisChainComparison) (i : InducedRepComparison) : GaloisBridgeForRepresentations := by
  intro p n _ K hK
  refine ⟨fun r => ?_, f p n K hK, fun hF => g K hK hF, fun L => h K L hK,
    fun M I _ d' σ e' Z B h1 h2 h3 h4 => i p n K hK M I d' σ e' Z B h1 h2 h3 h4⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a p n K hK r
  exact ⟨a1, a2, a3, a4, fun hn hr => b p n K hK r hn hr, a5, c p n K hK r,
    fun ι e' hF hr => d p n K hK r ι e' hF hr, a6, fun m r' => e p n K hK r m r'⟩

end DeRhamReciprocity.F.GaloisBridgeStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.GeometricRepresentationIff
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

theorem map_inj : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap (Ol p) (Ql p))) := by
  intro a b h
  apply Units.ext
  apply Matrix.map_injective (f := algebraMap (Ol p) (Ql p)) Subtype.val_injective
  exact congrArg Units.val h

theorem gen_eq_one (r : Rep n (Ol p)) (g : G) : gen r g = 1 ↔ r g = 1 := by
  rw [← map_inj.eq_iff (a := r g), map_one]; rfl

theorem hom_iff (H : Subgroup G) (r : Rep n (Ol p)) :
    IsHom H r ↔ ∀ a ∈ H, ∀ b ∈ H, gen r (a * b) = gen r a * gen r b := by
  refine forall₂_congr fun a _ => forall₂_congr fun b _ => ?_
  show _ ↔ Matrix.GeneralLinearGroup.map _ (r (a * b)) = Matrix.GeneralLinearGroup.map _ (r a) * Matrix.GeneralLinearGroup.map _ (r b)
  rw [← map_mul, map_inj.eq_iff]

theorem isRep_iff (K : Fld) (r : Rep n (Ol p)) : IsRep (Gal K) r ↔ DworkFamily.St.IsRep K (gen r) :=
  and_congr (hom_iff _ r) Iff.rfl

theorem unr_iff (K : Fld) (r : Rep n (Ol p)) : AutomorphyLifting.UnrAe K r ↔ RegularReciprocity.St.IsUnramifiedAlmostEverywhere K (gen r) := by
  refine exists_congr fun B => forall₃_congr fun P _ _ => forall₂_congr fun g _ => ?_
  exact (gen_eq_one r g).symm

theorem isRep_le {H H' : Subgroup G} {r : Rep n (Ol p)} (h : IsRep H r) (le : H' ≤ H) : IsRep H' r :=
  ⟨fun a ha b hb => h.1 a (le ha) b (le hb), h.2.mono le⟩

theorem gal_le {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun g hg x => hg ⟨x.1, h x.2⟩

theorem geo_iff (K : Fld) (hK : FiniteDimensional ℚ K) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) :
    (IsRep (Gal K) r ∧ AutomorphyLifting.UnrAe K r ∧ IsPotCrystallineWithWeights K μ r ∧ ∀ j, (μ j).card = n) ↔ RegularReciprocity.Geo .pcr K μ (gen r) := by
  constructor
  · rintro ⟨hr, hu, hp, hc⟩
    refine ⟨(isRep_iff K r).1 hr, (unr_iff K r).1 hu, fun P hP hpP => ?_, hc⟩
    obtain ⟨⟨k', hk, hfd, -, hcr⟩, -, hd⟩ := hp P hP hpP
    refine ⟨?_, hd⟩
    unfold RegularReciprocity.St.LocAt
    exact ⟨k', hk, hfd, hcr⟩
  · intro g
    have hr := (isRep_iff K r).2 g.rep
    refine ⟨hr, (unr_iff K r).2 g.unr, fun P hP hpP => ?_, g.card⟩
    obtain ⟨hl, hd⟩ := g.loc P hP hpP
    unfold RegularReciprocity.St.LocAt at hl
    obtain ⟨k', hk, hfd, hcr⟩ := hl
    exact ⟨⟨k', hk, hfd, ⟨hfd, hP, hpP, isRep_le hr (le_trans inf_le_right (gal_le hk))⟩, hcr⟩,
      ⟨hK, hP, hpP, isRep_le hr inf_le_right⟩, hd⟩

end DeRhamReciprocity.F.GeometricRepresentationIff

namespace DeRhamReciprocity.F.GaloisBridgeStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem repConditionsComparison_holds : RepConditionsComparison := by
  intro p n _ K hK r
  exact ⟨GeometricRepresentationIff.isRep_iff K r, GeometricRepresentationIff.unr_iff K r, Iff.rfl, Iff.rfl, Iff.rfl,
    fun μ => GeometricRepresentationIff.geo_iff K hK r μ⟩

end DeRhamReciprocity.F.GaloisBridgeStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.CyclotomicIrreducibilityIff
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

theorem eps_mul (a b : G) : eps p (a * b) = eps p a * eps p b := by
  unfold eps
  have e : (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv := rfl
  rw [e, map_mul, Units.val_mul, PadicInt.coe_mul, map_mul]

theorem eps_one : eps p (1 : G) = 1 := by
  unfold eps
  rw [show (1 : G).toRingEquiv = 1 from rfl, map_one, Units.val_one, PadicInt.coe_one, map_one]

def hSub (p : ℕ) [Fact p.Prime] (K : Fld) : Subgroup G where
  carrier := CyclotomicTowerGalois p K
  mul_mem' := fun {a b} ha hb => ⟨(Gal K).mul_mem ha.1 hb.1, by rw [eps_mul, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨(Gal K).one_mem, eps_one⟩
  inv_mem' := fun {a} ha => ⟨(Gal K).inv_mem ha.1, by
    have h := eps_mul (p := p) a⁻¹ a
    rw [inv_mul_cancel, eps_one, ha.2, mul_one] at h
    exact h.symm⟩

theorem coe_hSub (K : Fld) : (hSub p K : Set G) = CyclotomicTowerGalois p K := rfl

theorem gen_hom {K : Fld} {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) : IsHom (hSub p K) (gen r) := by
  intro a ha b hb
  show Matrix.GeneralLinearGroup.map _ (r (a * b)) =
    Matrix.GeneralLinearGroup.map _ (r a) * Matrix.GeneralLinearGroup.map _ (r b)
  rw [hr.1 a ha.1 b hb.1, map_mul]

theorem irreducible_cyclotomicTower_iff (K : Fld) (r : Rep n (Ol p)) (hn : 0 < n) (hr : IsRep (Gal K) r) :
    IsIrreducibleOnCyclotomicTower K r ↔ RegularReciprocity.St.IrrInf K (gen r) := by
  constructor
  · intro h V hV
    have hI : Irr (hSub p K) (gen r) := AutomorphyLifting.Y.TensorTrivialOnNormalPart.irr_span (H := hSub p K) h
    exact hI V fun g hg v hv => hV g hg.1 hg.2 v hv
  · intro h
    have hI : Irr (hSub p K) (gen r) := fun V hV => h V fun g hg he v hv => hV g ⟨hg, he⟩ v hv
    have hs := burnside (A := Ql p) hn (gen_hom hr) hI
    rw [coe_hSub] at hs
    unfold IsIrreducibleOnCyclotomicTower Spans
    exact hs

end DeRhamReciprocity.F.CyclotomicIrreducibilityIff

namespace DeRhamReciprocity.F.GaloisBridgeStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem burnsideSpanningIrreducible_holds : BurnsideSpanningIrreducible := by
  intro p n _ K _ r hn hr
  exact CyclotomicIrreducibilityIff.irreducible_cyclotomicTower_iff K r hn hr

end DeRhamReciprocity.F.GaloisBridgeStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.PolarisationIff
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

theorem eps_ne (g : G) : AutomorphyLiftingStatement.eps p g ≠ 0 := by
  unfold AutomorphyLiftingStatement.eps
  rw [Ne, map_eq_zero_iff _ (algebraMap ℚ_[p] (Ql p)).injective, PadicInt.coe_eq_zero]
  exact Units.ne_zero _

theorem eps_eq (g : G) : DworkFamily.St.eps p g = AutomorphyLiftingStatement.eps p g := rfl

theorem pol_iff (K : Fld) (r : Rep n (Ol p)) : IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) r ↔ RegularReciprocity.IsSymmetricPairingPolarised K (gen r) := by
  unfold IsSymmetricallyPolarised AutomorphicRepresentationsGL.PolOddE RegularReciprocity.IsSymmetricPairingPolarised
  have ex : ((n : ℤ) - 1 - ((n : ℤ) - 1 - AutomorphyLifting.E.hf n)) = ((n - 1 : ℕ) : ℤ) := by
    simp only [AutomorphyLifting.E.hf]; ring
  simp only [ex, zpow_natCast, eps_eq]
  refine forall_congr' fun c => imp_congr Iff.rfl ?_
  constructor
  · rintro ⟨J, hs, hd, h⟩
    obtain ⟨X, rfl⟩ : ∃ X : GL (Fin n) (Ql p), X.val = J := ⟨Matrix.nonsingInvUnit J (isUnit_iff_ne_zero.2 hd), rfl⟩
    refine ⟨X, hs, fun g hg => ?_⟩
    conv_rhs => rw [← h g hg]
    rw [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (eps_ne g)), one_smul]
  · rintro ⟨X, hs, h⟩
    refine ⟨X.val, hs, ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero, fun g hg => ?_⟩
    rw [h g hg, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (eps_ne g)), one_smul]

end DeRhamReciprocity.F.PolarisationIff

namespace DeRhamReciprocity.F.GaloisBridgeStatements

theorem gC_holds : SymmetricPolarisationComparison := fun _ _ _ K _ r => PolarisationIff.pol_iff K r

end DeRhamReciprocity.F.GaloisBridgeStatements
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.GaloisBridgeStatements
namespace GaloisGroupComparison

theorem sgn_one (K : Fld) (hK : FiniteDimensional ℚ K) : RegularReciprocity.IsConstantSignCharacter K 1 :=
  ⟨fun a _ b _ => by simp, ⟨K, hK, le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem some_cc : ∃ c : DworkFamily.St.AbsGaloisRat, RegularReciprocity.St.IsComplexConjugationElement c := by
  obtain ⟨φ, -⟩ := CharactersWithLocalConditions.exists_ext ⊥ ((algebraMap ℚ ℂ).comp (IntermediateField.botEquiv ℚ Qb).toRingHom)
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  exact ⟨c, φ, hc⟩

theorem gal_eq (k : Fld) : DworkFamily.St.Gal k = CharactersWithLocalConditions.Gal k := rfl

theorem galPlus_eq_gal_maxReal (K : Fld) (hF : PolarisedDeformation.Fd K) : RegularReciprocity.GalP K = Gal (PolarisedDeformation.kp K) := by
  have cm := hF.1
  apply le_antisymm
  · refine sup_le (Gal_anti cm.le) ((Subgroup.closure_le _).2 fun c hc => ?_)
    obtain ⟨φ, hφ⟩ := hc
    exact PolarisedDeformation.kb.conj_mem ⟨φ, hφ⟩
  · intro g hg
    by_cases gk : g ∈ Gal K
    · exact Subgroup.mem_sup_left gk
    obtain ⟨c, φ, hφ⟩ := some_cc
    have hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c := ⟨φ, hφ⟩
    have h2 := cm.two g hg c (PolarisedDeformation.kb.conj_mem hc) gk (cm.cx c hc)
    have hcl : c⁻¹ ∈ Subgroup.closure {c | RegularReciprocity.St.IsComplexConjugationElement c} :=
      inv_mem (Subgroup.subset_closure ⟨φ, hφ⟩)
    have := mul_mem (Subgroup.mem_sup_left (T := Subgroup.closure {c | RegularReciprocity.St.IsComplexConjugationElement c}) h2)
      (Subgroup.mem_sup_right (S := Gal K) hcl)
    simpa [RegularReciprocity.GalP, gal_eq] using this

end GaloisGroupComparison

theorem symmetricPowerStatementG_holds : GG := by
  intro K hK hF
  have : NumberField K := ⟨⟩
  obtain ⟨i, -⟩ := PolarisedDeformation.fd_cm K hF
  exact ⟨⟨inferInstance, i⟩, GaloisGroupComparison.sgn_one K hK, GaloisGroupComparison.galPlus_eq_gal_maxReal K hF⟩

end DeRhamReciprocity.F.GaloisBridgeStatements
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.F.GaloisBridgeStatements
namespace TracePolarisationIff

theorem eps_ne (p : ℕ) [Fact p.Prime] (g : CharactersWithLocalConditions.G) : AutomorphyLiftingStatement.eps p g ≠ 0 := by
  simp [AutomorphyLiftingStatement.eps]

theorem cyclotomicCharacter_conj₃ (p : ℕ) [Fact p.Prime] (s g : CharactersWithLocalConditions.G) : AutomorphyLiftingStatement.eps p (s * g * s⁻¹) = AutomorphyLiftingStatement.eps p g := by
  simp only [AutomorphyLiftingStatement.eps]
  rw [show (s * g * s⁻¹).toRingEquiv = s.toRingEquiv * g.toRingEquiv * s.toRingEquiv⁻¹ from rfl,
    map_mul, map_mul, map_inv, mul_inv_cancel_comm]

theorem cc_sq {c : CharactersWithLocalConditions.G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  exact AlgEquiv.ext fun z => φ.injective (by rw [AlgEquiv.mul_apply, hφ, hφ, star_star]; rfl)

theorem cc_inv {c : CharactersWithLocalConditions.G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c⁻¹ = c :=
  inv_eq_of_mul_eq_one_right (cc_sq hc)

theorem gen_mul {p n : ℕ} [Fact p.Prime] {H : Subgroup CharactersWithLocalConditions.G} {r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)}
    (hr : AutomorphyLiftingStatement.IsRep H r) {a b : CharactersWithLocalConditions.G} (ha : a ∈ H) (hb : b ∈ H) :
    AutomorphyLiftingStatement.gen r (a * b) = AutomorphyLiftingStatement.gen r a * AutomorphyLiftingStatement.gen r b := by
  simp only [AutomorphyLiftingStatement.gen, hr.1 a ha b hb, map_mul]

theorem gen_one {p n : ℕ} [Fact p.Prime] {H : Subgroup CharactersWithLocalConditions.G} {r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)}
    (hr : AutomorphyLiftingStatement.IsRep H r) : AutomorphyLiftingStatement.gen r 1 = 1 := by
  have h := gen_mul hr (one_mem H) (one_mem H)
  rw [one_mul] at h
  exact left_eq_mul.1 h

theorem trace_gen_conj {p n : ℕ} [Fact p.Prime] {H : Subgroup CharactersWithLocalConditions.G} {r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)}
    (hr : AutomorphyLiftingStatement.IsRep H r) {k g : CharactersWithLocalConditions.G} (hk : k ∈ H) (hg : g ∈ H) :
    (AutomorphyLiftingStatement.gen r (k * g * k⁻¹)).val.trace = (AutomorphyLiftingStatement.gen r g).val.trace := by
  have hi : AutomorphyLiftingStatement.gen r k⁻¹ = (AutomorphyLiftingStatement.gen r k)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← gen_mul hr hk (inv_mem hk), mul_inv_cancel, gen_one hr]
  rw [gen_mul hr (mul_mem hk hg) (inv_mem hk), gen_mul hr hk hg, hi, Units.val_mul, Units.val_mul,
    Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

theorem one_ι {p : ℕ} [Fact p.Prime] (ι : DworkFamily.St.Ql p ≃+* ℂ) (g : DworkFamily.St.AbsGaloisRat) :
    ι.symm (((1 : DworkFamily.St.AbsGaloisRat → ℂˣ) g : ℂˣ) : ℂ) = 1 := by
  simp

theorem fwd {p n : ℕ} [Fact p.Prime] (K : Fld) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (ι : DworkFamily.St.Ql p ≃+* ℂ) (e : ℤ)
    (hF : PolarisedDeformation.Fd K) (h : IsPolarisedOnTraces K e r) : RegularReciprocity.PolTr K ι e 1 (AutomorphyLiftingStatement.gen r) := by
  intro c hc g hg
  obtain ⟨φ, hφ⟩ := hc
  have hc' : PolarisedDeformation.GreenbergWilesCohomology.Conj c := ⟨φ, hφ⟩
  have h1 := h c (PolarisedDeformation.kb.conj_mem hc') (hF.1.cx c hc') g hg
  rw [cc_inv ⟨φ, hφ⟩] at h1
  have hz : AutomorphyLiftingStatement.eps p g ^ e ≠ 0 := zpow_ne_zero _ (eps_ne p g)
  rw [one_ι, mul_one, zpow_neg]
  simp only [RegularReciprocity.trc]
  rw [← h1, ← mul_assoc]
  change _ = (AutomorphyLiftingStatement.eps p g ^ e)⁻¹ * AutomorphyLiftingStatement.eps p g ^ e * _
  rw [inv_mul_cancel₀ hz, one_mul]

theorem bwd {p n : ℕ} [Fact p.Prime] (K : Fld) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (ι : DworkFamily.St.Ql p ≃+* ℂ) (e : ℤ)
    (hF : PolarisedDeformation.Fd K) (hr : AutomorphyLiftingStatement.IsRep (Gal K) r) (h : RegularReciprocity.PolTr K ι e 1 (AutomorphyLiftingStatement.gen r)) : IsPolarisedOnTraces K e r := by
  intro s hs sn g hg
  obtain ⟨c, φ, hφ⟩ := GaloisGroupComparison.some_cc
  have hc' : PolarisedDeformation.GreenbergWilesCohomology.Conj c := ⟨φ, hφ⟩
  have cK := PolarisedDeformation.kb.conj_mem (K := K) hc'
  have cn := hF.1.cx c hc'
  obtain ⟨k, hk, hsk⟩ : ∃ k ∈ Gal K, s = c * k :=
    ⟨c * s, hF.1.two c cK s hs cn sn, by rw [← mul_assoc, cc_sq ⟨φ, hφ⟩, one_mul]⟩
  have hg' : k * g * k⁻¹ ∈ Gal K := mul_mem (mul_mem hk hg) (inv_mem hk)
  have h1 := h c ⟨φ, hφ⟩ (k * g * k⁻¹) hg'
  have e1 : s * g * s⁻¹ = c * (k * g * k⁻¹) * c := by
    rw [hsk, mul_inv_rev, cc_inv ⟨φ, hφ⟩]; simp only [mul_assoc]
  have e2 : (k * g * k⁻¹)⁻¹ = k * g⁻¹ * k⁻¹ := by group
  simp only [RegularReciprocity.trc] at h1
  rw [one_ι, mul_one, e2, trace_gen_conj hr hk (inv_mem hg)] at h1
  have hz : AutomorphyLiftingStatement.eps p g ^ e ≠ 0 := zpow_ne_zero _ (eps_ne p g)
  have he : DworkFamily.St.eps p (k * g * k⁻¹) = AutomorphyLiftingStatement.eps p g := cyclotomicCharacter_conj₃ p k g
  rw [e1, h1, he, zpow_neg, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

end TracePolarisationIff

theorem symmetricPowerStatementD_holds : TracePolarisationComparison := by
  intro p n _ K _ r ι e hF hr
  exact ⟨TracePolarisationIff.fwd K r ι e hF, TracePolarisationIff.bwd K r ι e hF hr⟩
end DeRhamReciprocity.F.GaloisBridgeStatements
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.GaloisBridgeStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem gE_holds : TensorProductComparison := by
  intro p n _ K _ r m r' g _
  ext i j
  simp [AutomorphyLiftingStatement.gen, PolarisedDeformation.tn, Matrix.kroneckerMap_apply]
  rfl

end DeRhamReciprocity.F.GaloisBridgeStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.LatticeEntriesInjective
variable {p n : ℕ} [Fact p.Prime]

def ent (H : Subgroup G) (X : GL (Fin n) (Ql p)) (ρ : G → GL (Fin n) (Ql p))
    (hX : ∀ g ∈ H, ∀ a c, (X * ρ g * X⁻¹).val a c ∈ Ol p) (g : G) : Matrix (Fin n) (Fin n) (Ol p) :=
  fun a c => if hg : g ∈ H then ⟨_, hX g hg a c⟩ else (1 : Matrix (Fin n) (Fin n) (Ol p)) a c

lemma map_ent {H : Subgroup G} {X : GL (Fin n) (Ql p)} {ρ : G → GL (Fin n) (Ql p)}
    (hX : ∀ g ∈ H, ∀ a c, (X * ρ g * X⁻¹).val a c ∈ Ol p) {g : G} (hg : g ∈ H) :
    (algebraMap (Ol p) (Ql p)).mapMatrix (ent H X ρ hX g) = (X * ρ g * X⁻¹).val := by
  ext a c
  simp [ent, hg]

lemma mapMatrix_inj : Function.Injective ((algebraMap (Ol p) (Ql p)).mapMatrix :
    Matrix (Fin n) (Fin n) (Ol p) →+* Matrix (Fin n) (Fin n) (Ql p)) :=
  fun _ _ h => Matrix.map_injective Subtype.val_injective h

lemma ent_mul {H : Subgroup G} {X : GL (Fin n) (Ql p)} {ρ : G → GL (Fin n) (Ql p)}
    (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b)
    (hX : ∀ g ∈ H, ∀ a c, (X * ρ g * X⁻¹).val a c ∈ Ol p) {g h : G} (hg : g ∈ H) (hh : h ∈ H)
    (hgh : g * h = 1) : ent H X ρ hX g * ent H X ρ hX h = 1 := by
  have hone : ρ 1 = 1 := by
    have := hm 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  apply mapMatrix_inj
  rw [map_mul, map_one, map_ent hX hg, map_ent hX hh, ← Units.val_mul, ← Units.val_one]
  congr 1
  have : ρ g * ρ h = 1 := by rw [← hm _ hg _ hh, hgh, hone]
  calc X * ρ g * X⁻¹ * (X * ρ h * X⁻¹) = X * (ρ g * ρ h) * X⁻¹ := by group
    _ = 1 := by rw [this, mul_one, mul_inv_cancel]

def lat (H : Subgroup G) (X : GL (Fin n) (Ql p)) (ρ : G → GL (Fin n) (Ql p))
    (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b)
    (hX : ∀ g ∈ H, ∀ a c, (X * ρ g * X⁻¹).val a c ∈ Ol p) : Rep n (Ol p) := fun g =>
  if hg : g ∈ H then ⟨ent H X ρ hX g, ent H X ρ hX g⁻¹, ent_mul hm hX hg (inv_mem hg) (mul_inv_cancel g),
    ent_mul hm hX (inv_mem hg) hg (inv_mul_cancel g)⟩ else 1

lemma gen_lat {H : Subgroup G} {X : GL (Fin n) (Ql p)} {ρ : G → GL (Fin n) (Ql p)}
    (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b)
    (hX : ∀ g ∈ H, ∀ a c, (X * ρ g * X⁻¹).val a c ∈ Ol p) {g : G} (hg : g ∈ H) :
    gen (lat H X ρ hm hX) g = X * ρ g * X⁻¹ := by
  refine Units.ext ?_
  rw [← map_ent hX hg]
  simp [gen, lat, hg]

lemma lat_inj {r r' : GL (Fin n) (Ol p)}
    (h : Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) r =
      Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) r') : r = r' :=
  Units.ext (mapMatrix_inj (congrArg Units.val h))

end DeRhamReciprocity.F.LatticeEntriesInjective

namespace DeRhamReciprocity.F.GaloisBridgeStatements
open DeRhamReciprocity.F.LatticeEntriesInjective

theorem stableLatticeExists_holds : StableLatticeExists₄ := by
  intro p n _ K hK ρ hρ
  have hH : IsOpen ((CharactersWithLocalConditions.Gal K : Subgroup G) : Set G) := K.fixingSubgroup_isOpen
  have hm : ∀ a ∈ CharactersWithLocalConditions.Gal K, ∀ b ∈ CharactersWithLocalConditions.Gal K, ρ (a * b) = ρ a * ρ b := hρ.1
  have hc : ContinuousOn (fun g => (ρ g).val) (CharactersWithLocalConditions.Gal K : Set G) := hρ.2
  obtain ⟨X, hX⟩ := StableLatticeExistence.exists_lat hH hm hc
  have hom : ∀ a ∈ CharactersWithLocalConditions.Gal K, ∀ b ∈ CharactersWithLocalConditions.Gal K,
      lat (CharactersWithLocalConditions.Gal K) X ρ hm hX (a * b) = lat (CharactersWithLocalConditions.Gal K) X ρ hm hX a * lat (CharactersWithLocalConditions.Gal K) X ρ hm hX b := by
    intro a ha b hb
    refine LatticeEntriesInjective.lat_inj ?_
    rw [map_mul]
    change gen _ (a * b) = gen _ a * gen _ b
    rw [gen_lat hm hX (mul_mem ha hb), gen_lat hm hX ha, gen_lat hm hX hb, hm a ha b hb]
    group
  refine ⟨lat (CharactersWithLocalConditions.Gal K) X ρ hm hX, ⟨hom, ?_⟩, X, fun g hg => (gen_lat hm hX hg)⟩
  · have hc2 : ContinuousOn (fun g => X.val * (ρ g).val * (X⁻¹).val) (CharactersWithLocalConditions.Gal K : Set G) :=
      (continuousOn_const.mul hc).mul continuousOn_const
    refine hc2.congr fun g hg => ?_
    rw [gen_lat hm hX hg]
    simp only [Units.val_mul]

end DeRhamReciprocity.F.GaloisBridgeStatements

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.TowerChainIff
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem mem_gal {K : Fld} {g : G} : g ∈ Gal K ↔ ∀ x ∈ K, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff K g

theorem step_iff (K L : Fld) : GalOver K L ↔ K ≤ L ∧ RegularReciprocity.Stable (Gal K) L := by
  refine and_congr_right fun _ => ⟨fun h s hs x hx => ?_, fun h g hg k hk => ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    intro k
    have h1 := h s⁻¹ (inv_mem hs) k.1 k.2
    rw [inv_inv] at h1
    have h2 := mem_gal.1 h1 x hx
    change k.1 (s x) = s x
    calc k.1 (s x) = s ((s⁻¹ * k.1 * s) x) := by simp [AlgEquiv.mul_apply]
      _ = s x := by rw [h2]
  · rw [mem_gal]
    intro x hx
    have h1 := h g⁻¹ (inv_mem hg) x hx
    have h2 := mem_gal.1 hk _ h1
    simp only [AlgEquiv.mul_apply, h2]
    exact AlgEquiv.apply_symm_apply g x

theorem chain_iff (K L : Fld) : Chain K L ↔ RegularReciprocity.GalChain K L :=
  ⟨fun h => Relation.ReflTransGen.mono (fun a b h => (step_iff a b).1 h) K L h,
    fun h => Relation.ReflTransGen.mono (fun a b h => (step_iff a b).2 h) K L h⟩

end DeRhamReciprocity.F.TowerChainIff

namespace DeRhamReciprocity.F.GaloisBridgeStatements

theorem gH_holds : GaloisChainComparison := fun K L _ => ⟨TowerChainIff.step_iff K L, TowerChainIff.chain_iff K L⟩

end DeRhamReciprocity.F.GaloisBridgeStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.InductionCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p : ℕ} [Fact p.Prime]

theorem ind {n d : ℕ} (K M : Fld) (I : Type) [Fintype I] (σ : I → G) (e : Fin n ≃ I × Fin d) (Z : Rep d (Ol p))
    (B : Rep n (Ol p)) (hR : IsCosetRepresentativeSystem K M σ) (hB : IsInducedInBasis K M σ e Z B) : RegularReciprocity.IsInd K M σ (gen Z) (gen B) := by
  classical
  refine ⟨hR, (LinearEquiv.funCongrLeft (Ql p) (Ql p) e.symm).trans (LinearEquiv.curry (Ql p) (Ql p) I (Fin d)),
    fun g hg v i i' hi => ?_⟩
  have uniq : ∀ i'', (σ i)⁻¹ * g * σ i'' ∈ Gal M → i'' = i' := by
    obtain ⟨i₀, -, hu⟩ := hR.2 (g⁻¹ * σ i) (mul_mem (inv_mem hg) (hR.1 i))
    have c : ∀ k, (σ i)⁻¹ * g * σ k ∈ Gal M → (σ k)⁻¹ * (g⁻¹ * σ i) ∈ Gal M := fun k hk => by
      have := inv_mem hk
      simpa [mul_assoc] using this
    intro i'' h
    exact (hu i'' (c i'' h)).trans (hu i' (c i' hi)).symm
  ext j
  have key : ∀ i'' j'', (gen B g).val (e.symm (i, j)) (e.symm (i'', j'')) =
      if i'' = i' then (gen Z ((σ i)⁻¹ * g * σ i')).val j j'' else 0 := by
    intro i'' j''
    show algebraMap (Ol p) (Ql p) ((B g).val _ _) = _
    rw [hB g hg]
    simp only [Equiv.apply_symm_apply]
    by_cases h : i'' = i'
    · subst h
      rw [if_pos (show (σ i)⁻¹ * g * σ i'' ∈ CharactersWithLocalConditions.Gal M from hi), if_pos rfl]
      rfl
    · rw [if_neg h, if_neg (show ¬ ((σ i)⁻¹ * g * σ i'' ∈ CharactersWithLocalConditions.Gal M) from fun h' => h (uniq i'' h')), map_zero]
  show ((gen B g).val *ᵥ v) (e.symm (i, j)) =
    ((gen Z ((σ i)⁻¹ * g * σ i')).val *ᵥ fun j'' => v (e.symm (i', j''))) j
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single i']
  · simp [key]
  · intro b _ hb
    simp [key, hb]
  · simp

end DeRhamReciprocity.F.InductionCompatibility

namespace DeRhamReciprocity.F.GaloisBridgeStatements

theorem inducedRepComparison_holds : InducedRepComparison := fun _ _ _ K _ M I _ _ σ e Z B _ hR hB _ => InductionCompatibility.ind K M I σ e Z B hR hB

end DeRhamReciprocity.F.GaloisBridgeStatements
end
end
section

namespace DeRhamReciprocity.F

theorem galoisNotionsComparison_holds : BrG :=
  GaloisBridgeStatements.assemble GaloisBridgeStatements.repConditionsComparison_holds GaloisBridgeStatements.burnsideSpanningIrreducible_holds GaloisBridgeStatements.gC_holds GaloisBridgeStatements.symmetricPowerStatementD_holds GaloisBridgeStatements.gE_holds
    GaloisBridgeStatements.stableLatticeExists_holds GaloisBridgeStatements.symmetricPowerStatementG_holds GaloisBridgeStatements.gH_holds GaloisBridgeStatements.inducedRepComparison_holds

end DeRhamReciprocity.F

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.AutomorphyTransferEquivalence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem nice_of (hG : BrG) (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (hK : Fd K) : RegularReciprocity.Nice K := by
  obtain ⟨i, hc⟩ := ((hG p 0 K inferInstance).2.2.1 hK).1
  exact ⟨i, Or.inr hc⟩

theorem sgn_of (hG : BrG) (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (hK : Fd K) : RegularReciprocity.IsConstantSignCharacter K 1 :=
  ((hG p 0 K inferInstance).2.2.1 hK).2.1

theorem comp_symm {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (j : Qb →+* ℂ) :
    ι.toRingHom.comp (ι.symm.toRingHom.comp j) = j := by
  ext x; simp

theorem alg_of_wt {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K : Fld} {A : RegularReciprocity.W0.I K} {w : ℤ} {μ : HodgeTateWeightFamily p}
    (h : RegularReciprocity.World.WtI ι A w μ) : RegularReciprocity.World.Alg A w := by
  intro j z hz
  have := h (ι.symm.toRingHom.comp j)
  rw [comp_symm] at this
  rw [this] at hz
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨a, rfl⟩

theorem sub_inj (w : ℤ) : Function.Injective fun a : ℤ => (w : ℂ) / 2 - a := by
  intro a b h
  simpa using h

theorem reg_of_wt {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K : Fld} {A : RegularReciprocity.W0.I K} {w : ℤ} {μ : HodgeTateWeightFamily p}
    (h : RegularReciprocity.World.WtI ι A w μ) (hr : ∀ j, (μ j).Nodup) : RegularReciprocity.World.Reg A := by
  intro j
  have := h (ι.symm.toRingHom.comp j)
  rw [comp_symm] at this
  rw [this]
  exact (hr _).map (sub_inj w)

theorem infinityType_singleton {K : Fld} (s : RegularReciprocity.W0.C K) (j : Qb →+* ℂ) :
    RegularReciprocity.World.isobaricInfinityType (W := RegularReciprocity.W0) {s} j = RegularReciprocity.W0.inf s j := by
  simp [RegularReciprocity.World.isobaricInfinityType]

theorem rank_single {K : Fld} (s : RegularReciprocity.W0.C K) : RegularReciprocity.World.rank (W := RegularReciprocity.W0) {s} = RegularReciprocity.W0.rk s := by
  simp [RegularReciprocity.World.rank]

theorem fwd (hL : RegularReciprocity.W0.Laws) (hG : BrG) (hA : AutomorphicNotionsComparison) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld)
    [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (π : Cusp K (Fin n)) (hn : 0 < n) (hK : Fd K)
    (h : Aut K ι e μ r π) : IsRep (Gal K) r ∧ AutomorphyLifting.UnrAe K r ∧
      RegularReciprocity.World.FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι {RegularReciprocity.ofUnitaryCuspForm π hn h.conjSelfDual₂.1} e (gen r) ∧
      RegularReciprocity.World.WtI (W := RegularReciprocity.W0) ι {RegularReciprocity.ofUnitaryCuspForm π hn h.conjSelfDual₂.1} e μ ∧
      ∀ P, Sph π P → RegularReciprocity.World.isobaricSpherical (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn h.conjSelfDual₂.1} P := by
  have hb := (hA hL p n ι K (nice_of hG p K hK)).2 π hn h.conjSelfDual₂.1
  obtain ⟨h1, h2, h3⟩ := (hb.2.2.2.2 e r).1 h.att
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro j
    rw [infinityType_singleton, ← hb.2.2.1]
    exact h.inf j
  · intro P hP s hs
    rw [Multiset.mem_singleton] at hs
    subst hs
    exact (hb.2.1 P).1 hP

theorem back (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K]
    (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (A : RegularReciprocity.W0.I K) (hn : 0 < n) (hK : Fd K)
    (hwt : RegularReciprocity.World.WtI ι A e μ) (hreg : DworkFamily.IsRegularHodgeTate n μ) (hrep : IsRep (Gal K) r) (hun : AutomorphyLifting.UnrAe K r)
    (hirr : Irr (Gal K) (gen r)) (polarization_condition : RegularReciprocity.PolTr K ι e 1 (gen r)) (hmt : RegularReciprocity.World.FrobeniusSatakeMatch ι A e (gen r)) :
    ∃ π : Cusp K (Fin n), Aut K ι e μ r π ∧ ∀ P, RegularReciprocity.World.isobaricSpherical A P → Sph π P := by
  have hN := nice_of hG p K hK
  have hg := (hG p n K inferInstance).1 r
  have hrep' := hg.1.1 hrep
  have hun' := hg.2.1.1 hun
  have hirr' := hg.2.2.1.1 hirr
  have halg := alg_of_wt hwt
  have hrg := reg_of_wt hwt fun j => (hreg j).1
  have htempered := (((hW.calc'.a K hN).1 A).2.2.2.2.2.1 e halg).1
  have hm := (hW.calc'.m K hN p ι n A e (gen r) hrep' hun').2 hmt
  have hsg := sgn_of hG p K hK
  have hpf := (hm.2.2.2.2.2.2.2.2.2 e 1 hsg hn htempered polarization_condition).2
  obtain ⟨s, rfl⟩ := (hW.cusp p ι True hW.laws.gal K A e hN halg hrg (fun _ => ⟨1, hsg, hpf⟩)).2 n (gen r) hn
    hrep' hun' hirr' hmt
  have hrk : RegularReciprocity.W0.rk s = n := by rw [← rank_single]; exact hm.1
  obtain ⟨π, hn', u, rfl⟩ := (hA hW.laws p n ι K hN).1 s hrk
  have hb := (hA hW.laws p n ι K hN).2 π hn' u
  refine ⟨π, ⟨(hb.2.2.2.1 hK).2 hpf, (hb.2.2.2.2 e r).2 ⟨hrep, hun, hmt⟩, hreg, ?_⟩, ?_⟩
  · intro j
    rw [hb.2.2.1, ← infinityType_singleton]
    exact hwt j
  · intro P hP
    exact (hb.2.1 P).2 (hP _ (Multiset.mem_singleton_self _))

end DeRhamReciprocity.F.AutomorphyTransferEquivalence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.AttachedFormPolarisationWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def PolAut : Prop := AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ)
  (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K → Aut K ι e μ r π → RegularReciprocity.PolTr K ι e 1 (gen r)

def AttachedWeightsInvariant : Prop := AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ)
  (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K → Aut K ι e μ r π → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ

end DeRhamReciprocity.F.AttachedFormPolarisationWeights
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BaseChangeTransfer
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.AutomorphyTransferEquivalence

theorem gal_le {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := by
  intro g hg
  simp only [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff] at *
  exact fun x hx => hg x (h hx)

theorem baseChangeTransfer_of (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hpa : AttachedFormPolarisationWeights.PolAut) : BcX := by
  intro p n _ ι K L _ _ e μ r π hn hK hL hKL h hirr
  obtain ⟨hrep, hun, hmt, hwt, hsph⟩ := fwd hW.laws hG hA ι K e μ r π hn hK h
  have hNK := nice_of hG p K hK
  have hNL := nice_of hG p L hL
  obtain ⟨A', hbc⟩ := hW.laws.bc K L hNK hNL hKL {RegularReciprocity.ofUnitaryCuspForm π hn h.conjSelfDual₂.1}
  have hgK := (hG p n K inferInstance).1 r
  have hgL := (hG p n L inferInstance).1 r
  have hrepK' := hgK.1.1 hrep
  have hunK' := hgK.2.1.1 hun
  have hm := (hW.calc'.m K hNK p ι n _ e (gen r) hrepK' hunK').2 hmt
  have hmt' := (hm.2.2.2.1 L A' hNL hKL).1 hbc
  have hres := (hW.basic.ops p n K (gen r) inferInstance hrepK').2.2.2.2.2 L inferInstance hKL
  have hrepL := hgL.1.2 hres.1
  have hunL := hgL.2.1.2 (hres.2.2.2.1 hunK')
  have hpolK := hpa hW hG hA p n ι K e μ r π hn hK h
  have hpolL : RegularReciprocity.PolTr L ι e 1 (gen r) := fun c hc g hg => hpolK c hc g (gal_le hKL hg)
  have hwt' : RegularReciprocity.World.WtI ι A' e μ := fun j =>
    (hW.laws.baseChangeInput K L hNK hNL hKL _ A' hbc _).trans (hwt j)
  obtain ⟨π', h', hs⟩ := back hW hG hA ι L e μ r A' hn hL hwt' h.reg hrepL hunL hirr hpolL hmt'
  exact ⟨π', h', fun P hP hsp => hs P (hW.laws.bcx K L hNK hNL hKL _ A' hbc P hP (hsph P hsp)).1⟩

end DeRhamReciprocity.F.BaseChangeTransfer
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.TraceAndWeightSums
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem tr_map {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] (M : Matrix J J (Ol p)) :
    (M.map (algebraMap (Ol p) (Ql p))).trace = algebraMap (Ol p) (Ql p) M.trace := by
  simp [Matrix.trace, map_sum]

theorem tr_sub {A J J' : Type} [CommRing A] [Fintype J] [Fintype J'] (M : Matrix J J A) (e : J' ≃ J) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

theorem trace_tensorRep {p n m : ℕ} [Fact p.Prime] (r : Rep n (Ol p)) (r' : Rep m (Ol p)) (g : G) :
    RegularReciprocity.trc (gen (tn r r')) g = RegularReciprocity.trc (gen r) g * RegularReciprocity.trc (gen r') g := by
  simp only [RegularReciprocity.trc, gen, tn]
  simp
  rw [tr_map, tr_map, tr_map, ← map_mul, tr_sub]
  congr 1
  exact Matrix.trace_kronecker _ _

theorem eps_ne (p : ℕ) [Fact p.Prime] (g : G) : DworkFamily.St.eps p g ≠ 0 := by
  simp [DworkFamily.St.eps]

theorem tracePolarised_tensorRep {p n m : ℕ} [Fact p.Prime] {K : Fld} {ι : Ql p ≃+* ℂ} {e e' : ℤ} {r : Rep n (Ol p)}
    {r' : Rep m (Ol p)} (h1 : RegularReciprocity.PolTr K ι e 1 (gen r)) (h2 : RegularReciprocity.PolTr K ι e' 1 (gen r')) :
    RegularReciprocity.PolTr K ι (e + e') 1 (gen (tn r r')) := by
  intro c hc g hg
  rw [trace_tensorRep, trace_tensorRep, h1 c hc g hg, h2 c hc g hg]
  simp only [Pi.one_apply, Units.val_one, map_one, mul_one]
  rw [neg_add, zpow_add₀ (eps_ne p g)]
  ring

theorem sumMultiset_map_half_sub (s t : Multiset ℤ) (x y : ℤ) :
    PolarisedDeformation.multisetSumset (s.map fun a : ℤ => (x : ℂ) / 2 - a) (t.map fun a : ℤ => (y : ℂ) / 2 - a) =
      (PolarisedDeformation.multisetSumset s t).map fun a : ℤ => ((x + y : ℤ) : ℂ) / 2 - a := by
  induction s using Multiset.induction_on with
  | empty => simp [PolarisedDeformation.multisetSumset]
  | cons a s ih =>
    simp only [PolarisedDeformation.multisetSumset, Multiset.map_cons, Multiset.cons_bind, Multiset.map_add, Multiset.map_map] at ih ⊢
    rw [ih]
    congr 1
    apply Multiset.map_congr rfl
    intro b _
    simp only [Function.comp_apply]
    push_cast
    ring

theorem card_sumMultiset (s t : Multiset ℤ) : (PolarisedDeformation.multisetSumset s t).card = s.card * t.card := by
  induction s using Multiset.induction_on with
  | empty => simp [PolarisedDeformation.multisetSumset]
  | cons a s ih =>
    simp only [PolarisedDeformation.multisetSumset, Multiset.cons_bind, Multiset.card_add, Multiset.card_map, Multiset.card_cons] at ih ⊢
    rw [ih]
    ring

theorem sumMultiset_singleton (s : Multiset ℤ) (a : ℤ) : PolarisedDeformation.multisetSumset s {a} = s.map (· + a) := by
  simp [PolarisedDeformation.multisetSumset, Multiset.bind_singleton, add_comm]

end DeRhamReciprocity.F.TraceAndWeightSums
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.CharacterTwistTrace
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def genericCharacter {p : ℕ} [Fact p.Prime] (θ : G → (Ol p)ˣ) : G → (Ql p)ˣ := fun g =>
  Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (θ g)

theorem gen_c1 {p : ℕ} [Fact p.Prime] (θ : G → (Ol p)ˣ) : gen (c1 θ) = RegularReciprocity.chRep (genericCharacter θ) := by
  funext g
  ext i j
  fin_cases i; fin_cases j
  simp [gen, TensorProductLifting.dg, RegularReciprocity.chRep, genericCharacter]

theorem gen_tw {p n : ℕ} [Fact p.Prime] (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) :
    gen (TensorProductLifting.tw r θ) = RegularReciprocity.twRep (genericCharacter θ) (gen r) := by
  funext g
  ext i j
  simp [gen, TensorProductLifting.tw, TensorProductLifting.dg, RegularReciprocity.twRep, genericCharacter]
  rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul]
  simp

theorem trace_characterRep {p : ℕ} [Fact p.Prime] (χ : G → (Ql p)ˣ) (g : G) : RegularReciprocity.trc (RegularReciprocity.chRep χ) g = χ g := by
  simp [RegularReciprocity.trc, RegularReciprocity.chRep]

end DeRhamReciprocity.F.CharacterTwistTrace
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.TensorProductTransfer
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.AutomorphyTransferEquivalence DeRhamReciprocity.F.TraceAndWeightSums DeRhamReciprocity.F.CharacterTwistTrace

theorem tenX_of_wIn_brG_brA_polAut (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hpa : AttachedFormPolarisationWeights.PolAut) : TensorProductProperties := by
  intro p n m _ ι K _ e e' μ μ' r r' π π' hn hm hK h h' hnd hirr
  obtain ⟨hrep, hun, hmt, hwt, hsph⟩ := fwd hW.laws hG hA ι K e μ r π hn hK h
  obtain ⟨hrep2, hun2, hmt2, hwt2, hsph2⟩ := fwd hW.laws hG hA ι K e' μ' r' π' hm hK h'
  have hN := nice_of hG p K hK
  have htempered := (((hW.calc'.a K hN).1 _).2.2.2.2.2.1 e (alg_of_wt hwt)).1
  obtain ⟨T, hT⟩ := hW.laws.ten K hN _ {RegularReciprocity.ofUnitaryCuspForm π' hm h'.conjSelfDual₂.1} htempered
  have hg1 := (hG p n K inferInstance).1 r
  have hg2 := (hG p m K inferInstance).1 r'
  have hgT := (hG p (n * m) K inferInstance).1 (tn r r')
  have hts := hg1.2.2.2.2.2.2.2.2.2 m r'
  have hrep' := hg1.1.1 hrep
  have hun' := hg1.2.1.1 hun
  have hm1 := (hW.calc'.m K hN p ι n _ e (gen r) hrep' hun').2 hmt
  have hmtT := (hm1.2.2.2.2.1 m _ T e' (gen r') _ (hg2.1.1 hrep2) (hg2.2.1.1 hun2) hmt2 hts).1 hT
  have hops := ((hW.basic.ops p n K (gen r) inferInstance hrep').1 m (gen r') (hg2.1.1 hrep2)).2 _ hts
  have hrepT := hgT.1.2 hops.1
  have hunT := hgT.2.1.2 (hops.2.2 hun' (hg2.2.1.1 hun2))
  have hwtT : RegularReciprocity.World.WtI ι T (e + e') (fun j => multisetSumset (μ j) (μ' j)) := fun j =>
    (hW.laws.tensorInfinityType₂ K hN _ _ T hT _).trans (by rw [hwt j, hwt2 j]; exact sumMultiset_map_half_sub _ _ _ _)
  have hreg : DworkFamily.IsRegularHodgeTate (n * m) (fun j => multisetSumset (μ j) (μ' j)) := fun j =>
    ⟨hnd j, by rw [card_sumMultiset, (h.reg j).2, (h'.reg j).2]⟩
  have polarization_condition := tracePolarised_tensorRep (hpa hW hG hA p n ι K e μ r π hn hK h) (hpa hW hG hA p m ι K e' μ' r' π' hm hK h')
  obtain ⟨Ψ, hΨ, hs⟩ := back hW hG hA ι K (e + e') _ (tn r r') T (Nat.mul_pos hn hm) hK hwtT hreg hrepT hunT
    hirr polarization_condition hmtT
  exact ⟨Ψ, hΨ, fun P hP h1 h2 => hs P (hW.laws.tensorExactSpherical₂ K hN _ _ T htempered hT P hP (hsph P h1) (hsph2 P h2)).1⟩

end DeRhamReciprocity.F.TensorProductTransfer
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.TwistTransferPolarised
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.AutomorphyTransferEquivalence DeRhamReciprocity.F.TraceAndWeightSums DeRhamReciprocity.F.CharacterTwistTrace

theorem pol_tw {p n : ℕ} [Fact p.Prime] {K : Fld} {ι : Ql p ≃+* ℂ} {e e' : ℤ} {ρ : DworkFamily.St.Rep p n}
    {χ : G → (Ql p)ˣ} (htr : ∀ g, RegularReciprocity.trc (RegularReciprocity.twRep χ ρ) g = χ g * RegularReciprocity.trc ρ g) (h1 : RegularReciprocity.PolTr K ι e 1 ρ)
    (h2 : RegularReciprocity.PolTr K ι e' 1 (RegularReciprocity.chRep χ)) : RegularReciprocity.PolTr K ι (e + e') 1 (RegularReciprocity.twRep χ ρ) := by
  intro c hc g hg
  have h3 := h2 c hc g hg
  rw [trace_characterRep, trace_characterRep] at h3
  rw [htr, htr, h1 c hc g hg, h3]
  simp only [Pi.one_apply, Units.val_one, map_one, mul_one]
  rw [neg_add, zpow_add₀ (eps_ne p g)]
  ring

theorem tw_holds (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hpa : AttachedFormPolarisationWeights.PolAut) : TwX := by
  intro p n _ ι K _ e e' μ a r θ π χ hn hK h hχ hirr
  obtain ⟨hrep, hun, hmt, hwt, hsph⟩ := fwd hW.laws hG hA ι K e μ r π hn hK h
  obtain ⟨hrep2, hun2, hmt2, hwt2, hsph2⟩ := fwd hW.laws hG hA ι K e' _ (c1 θ) χ Nat.one_pos hK hχ
  have hN := nice_of hG p K hK
  have htempered := (((hW.calc'.a K hN).1 _).2.2.2.2.2.1 e (alg_of_wt hwt)).1
  obtain ⟨T, hT⟩ := hW.laws.ten K hN _ {RegularReciprocity.ofUnitaryCuspForm χ Nat.one_pos hχ.conjSelfDual₂.1} htempered
  have hg1 := (hG p n K inferInstance).1 r
  have hg2 := (hG p 1 K inferInstance).1 (c1 θ)
  have hgT := (hG p n K inferInstance).1 (TensorProductLifting.tw r θ)
  have hrep' := hg1.1.1 hrep
  have hun' := hg1.2.1.1 hun
  have hrepχ := hg2.1.1 hrep2
  have hunχ := hg2.2.1.1 hun2
  rw [gen_c1] at hrepχ hunχ hmt2
  have hm1 := (hW.calc'.m K hN p ι n _ e (gen r) hrep' hun').2 hmt
  have hmtT := (hm1.2.2.2.2.2.1 _ T e' (genericCharacter θ) hrepχ hunχ hmt2).1 hT
  have hops := (hW.basic.ops p n K (gen r) inferInstance hrep').2.2.1 (genericCharacter θ) hrepχ
  rw [← gen_tw] at hmtT
  have hrepT := hgT.1.2 (by rw [gen_tw]; exact hops.1)
  have hunT := hgT.2.1.2 (by rw [gen_tw]; exact hops.2.2.2.2.2.2 hun' hunχ)
  have hirrT := hgT.2.2.1.2 (by rw [gen_tw]; exact hops.2.2.2.1 (hg1.2.2.1.1 hirr))
  have hwtT : RegularReciprocity.World.WtI ι T (e + e') (fun j => (μ j).map (· + a j)) := fun j =>
    (hW.laws.tensorInfinityType₂ K hN _ _ T hT _).trans (by rw [hwt j, hwt2 j]; dsimp only; rw [← sumMultiset_singleton]; exact sumMultiset_map_half_sub _ _ _ _)
  have hreg : DworkFamily.IsRegularHodgeTate n (fun j => (μ j).map (· + a j)) := fun j =>
    ⟨(h.reg j).1.map (add_left_injective _), by rw [Multiset.card_map, (h.reg j).2]⟩
  have hpχ := hpa hW hG hA p 1 ι K e' _ (c1 θ) χ Nat.one_pos hK hχ
  rw [gen_c1] at hpχ
  have polarization_condition : RegularReciprocity.PolTr K ι (e + e') 1 (gen (TensorProductLifting.tw r θ)) := by
    rw [gen_tw]; exact pol_tw hops.2.2.1 (hpa hW hG hA p n ι K e μ r π hn hK h) hpχ
  obtain ⟨Ψ, hΨ, hs⟩ := back hW hG hA ι K (e + e') _ (TensorProductLifting.tw r θ) T hn hK hwtT hreg hrepT hunT hirrT polarization_condition hmtT
  exact ⟨Ψ, hΨ, fun P hP h1 h2 => hs P (hW.laws.tensorExactSpherical₂ K hN _ _ T htempered hT P hP (hsph P h1) (hsph2 P h2)).1⟩

end DeRhamReciprocity.F.TwistTransferPolarised
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.AutomorphicPolarisationAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem automorphic_polarised_of_inputs (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hpa : AttachedFormPolarisationWeights.PolAut) (hwo : AttachedFormPolarisationWeights.AttachedWeightsInvariant) :
    AutPol := by
  intro p n _ ι K _ e μ r π hn hK h
  exact ⟨(((hG p n K inferInstance).1 r).2.2.2.2.2.2.2.1 ι e hK h.att.1).2 (hpa hW hG hA p n ι K e μ r π hn hK h),
    hwo hW hG hA p n ι K e μ r π hn hK h⟩

theorem transfer_of₂ (hpa : AttachedFormPolarisationWeights.PolAut) (hwo : AttachedFormPolarisationWeights.AttachedWeightsInvariant) : TrA := fun hW hG hA =>
  ⟨BaseChangeTransfer.baseChangeTransfer_of hW hG hA hpa, TensorProductTransfer.tenX_of_wIn_brG_brA_polAut hW hG hA hpa, TwistTransferPolarised.tw_holds hW hG hA hpa,
    automorphic_polarised_of_inputs hW hG hA hpa hwo⟩

end DeRhamReciprocity.F.AutomorphicPolarisationAssembly
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.AttachedFormPolarisationWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem polAut_holds : PolAut := by
  intro hW hG hA p n _ ι K _ e μ r π hn hK hπ
  have hfd : FiniteDimensional ℚ K := inferInstance
  have hGK := (hG p n K hfd)
  obtain ⟨hNC, hS, -⟩ := hGK.2.2.1 hK
  have hNice : RegularReciprocity.Nice K := by
    obtain ⟨_, hc⟩ := hNC
    exact ⟨inferInstance, Or.inr hc⟩
  have hAK := (hA hW.laws p n ι K hNice).2 π hn hπ.conjSelfDual₂.1
  have polarization_condition := (hAK.2.2.2.1 hK).1 hπ.conjSelfDual₂
  obtain ⟨hrep, -, hmt⟩ := (hAK.2.2.2.2 e r).1 hπ.att
  have hrep' := ((hGK.1 r).1).1 hrep
  exact RegularReciprocity.AlmostEverywhereUntwisting.polTr_of hW.basic hW.calc' hNice hrep' hmt hS polarization_condition

end DeRhamReciprocity.F.AttachedFormPolarisationWeights
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity
namespace SymmetricMonodromyExtension
open DworkFamily.St RegularReciprocity.St

theorem cc_sq {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext z
  apply φ.injective
  rw [AlgEquiv.mul_apply, hφ, hφ]
  simp

theorem cc_mem (F : Fld) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) : c ∈ RegularReciprocity.GalP F :=
  Subgroup.mem_sup_right (Subgroup.subset_closure hc)

theorem gal_mem (F : Fld) {g : AbsGaloisRat} (hg : g ∈ Gal F) : g ∈ RegularReciprocity.GalP F :=
  Subgroup.mem_sup_left hg

theorem ext_symMon {p n : ℕ} [Fact p.Prime] (F : Fld) [FiniteDimensional ℚ F] (ρ : Rep p n)
    (h : ∀ a ∈ RegularReciprocity.GalP F, ∀ b ∈ RegularReciprocity.GalP F, ρ (a * b) = ρ a * ρ b) : SymMon F ρ := by
  intro c hc P _ _
  refine ⟨F, le_rfl, inferInstance, ρ c, ?_⟩
  intro g hg
  have hg' : g ∈ Gal F := (Subgroup.mem_inf.mp hg).2
  have hc' := cc_mem F hc
  have h1 : ρ 1 = 1 := by
    have := h 1 (RegularReciprocity.GalP F).one_mem 1 (RegularReciprocity.GalP F).one_mem
    rw [mul_one] at this
    exact (mul_eq_left.mp this.symm)
  have hcc : ρ c * ρ c = 1 := by rw [← h c hc' c hc', cc_sq hc, h1]
  have hinv : (ρ c)⁻¹ = ρ c := inv_eq_of_mul_eq_one_right hcc
  rw [h (c * g) ((RegularReciprocity.GalP F).mul_mem hc' (gal_mem F hg')) c hc', h c hc' g (gal_mem F hg'), hinv]

theorem extSym : ExtSym := by
  intro _ hS p n _ F ι μ ρ Fav hF hz hn hreg hirr hcl hfin hle hst
  haveI : NumberField F := hF.1
  exact hS p n F ι μ ρ Fav hF hz hn hreg hirr ⟨hcl.1, ext_symMon F ρ hcl.2⟩ hfin hle hst

end SymmetricMonodromyExtension
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.InductionSymmetricPowerStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def InducedUnramifiedAlmostEverywhere : Prop := ∀ (p N d : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (e : Fin N ≃ I × Fin d)
  (Z : Rep d (Ol p)) (B : Rep N (Ol p)), Fd L → Fd M → GalOver L M → IsCosetRepresentativeSystem L M σ → IsInducedInBasis L M σ e Z B → IsRep (Gal M) Z →
  AutomorphyLifting.UnrAe M Z → AutomorphyLifting.UnrAe L B
def InducedTracePolarised : Prop := ∀ (p N d : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (e : Fin N ≃ I × Fin d)
  (Z : Rep d (Ol p)) (B : Rep N (Ol p)) (w : ℤ), Fd L → Fd M → GalOver L M → IsCosetRepresentativeSystem L M σ → IsInducedInBasis L M σ e Z B →
  IsRep (Gal M) Z → IsRep (Gal L) B → IsPolarisedOnTraces M w Z → IsPolarisedOnTraces L w B
def SymPowerCharpoly : Prop := ∀ (A : Type) [Field A] [IsAlgClosed A] (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) (α β : A),
  x.charpoly = (X - C α) * (X - C β) →
  (symMat k x).charpoly = ((Multiset.range (k + 1)).map fun j : ℕ => X - C (α ^ (k - j) * β ^ j)).prod

end DeRhamReciprocity.F.InductionSymmetricPowerStatements
end
end
