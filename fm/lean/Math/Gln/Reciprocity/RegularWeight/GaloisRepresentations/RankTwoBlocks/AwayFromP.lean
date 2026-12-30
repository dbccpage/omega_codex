import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

def symPowerProductJordanType {s : ℕ} (M : Fld) (P : Ideal Zb) (Y : Fin s → Rep 2 (Ol p)) (k : Fin s → ℕ) (D : ℕ) : Multiset ℕ :=
  if h : ∃ t, InertiaImageInfinite M P (Y t) then (D / (k (Classical.choose h) + 1)) • {k (Classical.choose h) + 1}
  else Multiset.replicate D 1
def FilPre : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y N₀ : Fld) (r : Rep n (Ol p))
  (an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → FiniteDimensional ℚ N₀ →
  IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r →
  (∀ t, an t ≠ bn t ∧ (∀ j, an t j + bn t j = 1) ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights K 1 (fun j => {an t j, bn t j})) →
  ∃ (L M : Fld) (_ : NumberField L) (_ : NumberField M) (σ : Fin (2 * n) → G) (B₀ : Finset ℕ)
    (U : Fin (n - 1) → Set (Ideal Zb)) (Yb : Fin (n - 1) → Rep 2 (Ol p)) (πY : Fin (n - 1) → Cusp M (Fin 2)),
    Ext K L Y ∧ Ext K M Y ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p 4 M ∧ GalOver L M ∧ GalOver (kp L) M ∧ FieldTower₃ L M ∧ IsCosetRepresentativeSystem L M σ ∧ p ∉ B₀ ∧
    (∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M) ∧ IsIrreducibleOnCyclotomicTower M r ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M ⊓ Gal N₀) ∧
    (∀ t, Blk ι M B₀ (U t) 1 (an t) (bn t) (Yb t) (πY t)) ∧ (∀ t, ∀ P ∈ U t, ¬ Off B₀ P ∧ (p : Zb) ∉ P) ∧
    (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Yb t)) (cjR (σ i') (Yb t'))) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType L P r β ∧
      (∀ i t t', InertiaImageInfinite M ((σ i)⁻¹ • P) (Yb t) → InertiaImageInfinite M ((σ i)⁻¹ • P) (Yb t') → t = t') ∧
      (2 * Nat.factorial n) • β = ∑ i, symPowerProductJordanType M ((σ i)⁻¹ • P) Yb (fun t => t.val + 1) (Nat.factorial n)
def ProductAndInducedRepsExist : Prop := ∀ (p s D N c : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (θ : G → (Ol p)ˣ)
  (Y : Fin s → Rep 2 (Ol p)) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (σ' : Fin c → G),
  FiniteDimensional ℚ L → L ≤ M → FiniteDimensional ℚ M → IsCosetRepresentativeSystem L M σ → IsRep (Gal M) (c1 θ) → (∀ t, IsRep (Gal M) (Y t)) →
  (∃ Z : Rep D (Ol p), IsPrd (Gal M) θ Y k eZ Z ∧ IsRep (Gal M) Z ∧ ∃ B : Rep N (Ol p), IsInducedInBasis L M σ eB Z B ∧ IsRep (Gal L) B) ∧
  (IsCosetRepresentativeSystem L M σ' → ∃ W : Rep c (Ol p), TensorProductLifting.IsInd L M σ' θ W ∧ IsRep (Gal L) W)
def FilOf : Prop := FilPre → ProductAndInducedRepsExist → SymmetricPairingBlocksInduction → TnL → ResidualRamificationStatements.IwahoriInertiaUnipotent → (∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.P.PDp p ∧ PadicHodge.T.LocalPotDiagonalizable p ∧ RelCl (p := p)) → FilCore → RankTwoBlockExtension → CyclicTotallyRealExtension₂ → EllipticCurveWithReduction →
  W2I → JointDensityDichotomy → JointDensityByDimension → FrattiniAvoidFieldKeepsJointImage → AvoidFieldsAndWitnesses → IndX → BcX → TensorProductProperties → TwX → ExistsCrystallineAlgebraicCharacter → AlgebraicCharactersSplitOverP → AlgebraicCharacterPure → PolarisedDeformation.K.Fl → BigAutomorphicHodgeTateRegular → CrystallineOverP₂ → SphericalLocalCompatibility₂ → JTa →
  RegularReciprocity.IrrFil → BrG → PotentiallyCrystallineLaws →
  ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (b : Prop),
  1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r → DworkFamily.IsRegularHodgeTate n μ → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ →
  IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r → (b → IsSymmetricallyPolarised K e r) → FilOut potCrystallineLocalTheory b K Y ι e μ r
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedTensorData
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

structure Hyp : Prop where
  pre : FilPre
  productAndInducedReps : ProductAndInducedRepsExist
  symmetricPairingInduction : SymmetricPairingBlocksInduction
  auxiliaryHypothesis₃ : TnL
  loc : ∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.P.PDp p ∧ PadicHodge.T.LocalPotDiagonalizable p ∧ RelCl (p := p)
  core : FilCore
  ystep : RankTwoBlockExtension
  cyclicTotallyRealExtension₃ : CyclicTotallyRealExtension₂
  ellipticCurveWithReduction₂ : EllipticCurveWithReduction
  w2t : StrongWeightChange
  jd0 : JointDensityDichotomy
  jd1 : JointDensityByDimension
  fratx : FrattiniAvoidFieldKeepsJointImage
  avoidFieldsAwayFromP : AvoidFieldsAndWitnesses
  indx : IndX
  bcx : BcX
  tensorProductAwayFromP : TensorProductProperties
  twistDatum₃ : TwX
  existsCrystallineCharacter₂ : ExistsCrystallineAlgebraicCharacter
  chr0 : AlgebraicCharactersSplitOverP
  fl : PolarisedDeformation.K.Fl
  crystallineExactWeights₂ : CrystallineExactWeights (fun n => n = 2)
  sphericalLocalCompatibility₃ : SphericalLocalCompatibility₂
  jordanTypeFirst : JTa
  irrfil : RegularReciprocity.IrrFil
  comparisonAwayFromP : BrG
  potentiallyCrystallineAwayFromP : PotentiallyCrystallineLaws

structure Dat {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (b : Prop) where
  c : ℕ
  L : Fld
  M : Fld
  M' : Fld
  [nL : NumberField L]
  [nM : NumberField M]
  [nM' : NumberField M']
  I : Type
  [fI : Fintype I]
  σ : I → G
  s : ℕ
  Yb : Fin s → Rep 2 (Ol p)
  πY : Fin s → Cusp M (Fin 2)
  w : Fin s → ℤ
  a : Fin s → (Qb →+* Ql p) → ℤ
  b' : Fin s → (Qb →+* Ql p) → ℤ
  θ : G → (Ol p)ˣ
  χ : Cusp M (Fin 1)
  wθ : ℤ
  aθ : (Qb →+* Ql p) → ℤ
  k : Fin s → ℕ
  D : ℕ
  eZ : Fin D ≃ ∀ t, Fin (k t + 1)
  eB : Fin (n * c) ≃ I × Fin D
  Z : Rep D (Ol p)
  B : Rep (n * c) (Ol p)
  σ' : Fin c → G
  θ' : G → (Ol p)ˣ
  a' : (Qb →+* Ql p) → ℤ
  χ' : Cusp M' (Fin 1)
  W : Rep c (Ol p)
  ν : HodgeTateWeightFamily p
  core : Core ι L M I σ s Yb πY w a b' θ χ wθ aθ
  prd : IsPrd (Gal M) θ Yb k eZ Z
  ind : IsInducedInBasis L M σ eB Z B
  repB : IsRep (Gal L) B
  repZ : IsRep (Gal M) Z
  polZ : IsSymmetricallyPolarised M (wθ + ∑ t, k t * w t) Z
  odd : ∃ t, ¬ 2 ∣ k t
  hw : wθ + ∑ t, (k t : ℤ) * w t = AutomorphyLifting.E.hf (n * c)
  wt : ∀ j, multisetSumset (μ j) (ν j) = inducedWeights σ (symPowerProductWeights₂ aθ a b' k) j ∧ (multisetSumset (μ j) (ν j)).Nodup
  cpos : 0 < c
  extL : Ext K L Y
  extM : Ext K M' Y
  fil : InducedCrystallineCharacterData L M' ι (AutomorphyLifting.E.hf (n * c) - e) σ' θ' a' χ' W ν
  rep : IsRep (Gal L) (tn r W)
  unr : AutomorphyLifting.UnrAe L (tn r W)
  irr : IsIrreducibleOnCyclotomicTower L (tn r W)
  pcr : IsPotCrystallineWithWeights L (fun j => multisetSumset (μ j) (ν j)) (tn r W)
  potCrystallineWithWeights : IsPotCrystallineWithWeights L (fun j => multisetSumset (μ j) (ν j)) B
  rel : IsConnectedOverP B (tn r W)
  jt : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : I → Multiset ℕ, HasJordanType L P (tn r W) (∑ i, β i) ∧ ∀ i,
    HasJordanType M ((σ i)⁻¹ • P) Z (β i)
  inertiaConditionAtP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ Gal L, Ine (g • P) ⊓ Gal L ≤ Gal M ∧ Sph χ (g • P) ∧
    ∀ t, Sph (πY t) (g • P)
  pol : b → IsSymmetricallyPolarised L (AutomorphyLifting.E.hf (n * c)) (tn r W)

def AuxiliaryFactorFinalStep : Prop := FilCore → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop), 1 < n → Dat ι K Y e μ r b → FilOut potCrystallineLocalTheory b K Y ι e μ r
def ExistsInducedTensorData : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (b : Prop), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r → DworkFamily.IsRegularHodgeTate n μ →
  AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r → (b → IsSymmetricallyPolarised K e r) → Nonempty (Dat ι K Y e μ r b)

end InducedTensorData
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedTensorStatements₂
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData

structure St4 {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (b : Prop) where
  L : Fld
  M : Fld
  M' : Fld
  [nL : NumberField L]
  [nM : NumberField M]
  [nM' : NumberField M']
  σ : Fin (2 * n) → G
  B₀ : Finset ℕ
  U : Fin (n - 1) → Set (Ideal Zb)
  Yb : Fin (n - 1) → Rep 2 (Ol p)
  πY : Fin (n - 1) → Cusp M (Fin 2)
  an : Fin (n - 1) → (Qb →+* Ql p) → ℤ
  bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ
  θ : G → (Ol p)ˣ
  χ : Cusp M (Fin 1)
  wθ : ℤ
  aθ : (Qb →+* Ql p) → ℤ
  eZ : Fin (Nat.factorial n) ≃ ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)
  eB : Fin (n * (2 * Nat.factorial n)) ≃ Fin (2 * n) × Fin (Nat.factorial n)
  σ' : Fin (2 * Nat.factorial n) → G
  θ' : G → (Ol p)ˣ
  a' : (Qb →+* Ql p) → ℤ
  χ' : Cusp M' (Fin 1)
  ν : HodgeTateWeightFamily p
  core : Core ι L M (Fin (2 * n)) σ (n - 1) Yb πY (fun _ => 1) an bn θ χ wθ aθ
  blk : ∀ t, Blk ι M B₀ (U t) 1 (an t) (bn t) (Yb t) (πY t)
  hw : wθ + ∑ t : Fin (n - 1), ((t.val + 1 : ℕ) : ℤ) * 1 = AutomorphyLifting.E.hf (n * (2 * Nat.factorial n))
  wt : ∀ j, multisetSumset (μ j) (ν j) = inducedWeights σ (symPowerProductWeights₂ aθ an bn fun t => t.val + 1) j ∧ (multisetSumset (μ j) (ν j)).Nodup
  polθ : IsSymmetricallyPolarised M wθ (c1 θ)
  repθ : IsRep (Gal M) (c1 θ)
  jtθ : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → HasJordanType M P (c1 θ) {1}
  extL : Ext K L Y
  extM : Ext K M' Y
  fd' : Fd M'
  secondTower : FieldTower₃ L M'
  gal' : GalOver (kp L) M'
  galL' : GalOver L M'
  mem' : ∀ i, σ' i ∈ CyclotomicTowerGalois p L
  reps' : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M'
  aut' : Aut M' ι (AutomorphyLifting.E.hf (n * (2 * Nat.factorial n)) - e) (fun j => {a' j}) (c1 θ') χ'
  sph' : IsSphericalOverP p χ'
  potCrystallineCharacter : IsPotCrystallineWithWeights M' (fun j => {a' j}) (c1 θ')
  wt' : ∀ j, ν j = Finset.univ.val.map fun i => a' (j.comp (σ' i : Qb →+* Qb))
  repθ' : IsRep (Gal M') (c1 θ')
  jtθ' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → HasJordanType M' P (c1 θ') {1}
  rep : IsRep (Gal L) r
  unr : AutomorphyLifting.UnrAe L r
  pcr : IsPotCrystallineWithWeights L μ r
  irr : IsIrreducibleOnCyclotomicTower M' r
  polarisedCondition : b → IsSymmetricallyPolarised L e r
  jt : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType L P r β ∧
    (∀ i t t', InertiaImageInfinite M ((σ i)⁻¹ • P) (Yb t) → InertiaImageInfinite M ((σ i)⁻¹ • P) (Yb t') → t = t') ∧
    (2 * Nat.factorial n) • β = ∑ i, symPowerProductJordanType M ((σ i)⁻¹ • P) Yb (fun t => t.val + 1) (Nat.factorial n)
  inertiaConditionAtP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ Gal L, Ine (g • P) ⊓ Gal L ≤ Gal M ∧ Sph χ (g • P) ∧
    ∀ t, Sph (πY t) (g • P)

def RankTwoBlockFieldDataExist : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (b : Prop), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r → DworkFamily.IsRegularHodgeTate n μ →
  AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r → (b → IsSymmetricallyPolarised K e r) → Nonempty (St4 ι K Y e μ r b)
def ExistsSplitDisjointExtension : Prop := CyclicTotallyRealExtension₂ → FrattiniAvoidFieldKeepsJointImage → AvoidFieldsAndWitnesses → ∀ (p n c : ℕ) [Fact p.Prime] (K L Y : Fld) (r : Rep n (Ol p)), 0 < c →
  Fd K → IsAvoidField K Y → Ext K L Y → IsRep (Gal K) r → IsIrreducibleOnCyclotomicTower K r →
  ∃ (M' : Fld) (σ' : Fin c → G), Fd M' ∧ FieldTower₃ L M' ∧ GalOver (kp L) M' ∧ (∀ i, σ' i ∈ CyclotomicTowerGalois p L) ∧
    (∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') ∧ Ext K M' Y ∧ IsIrreducibleOnCyclotomicTower M' r ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P → Spl M' P ∧ loc L P ≤ Gal M'
def JordanTypeSymmetricPowerTensor : Prop := JTa → ∀ (p s D : ℕ) [Fact p.Prime] (M : Fld) (P : Ideal Zb) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p))
  (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)), FiniteDimensional ℚ M → P.IsMaximal →
  (p : Zb) ∉ P → IsPrd (Gal M) θ Y k eZ Z → IsRep (Gal M) Z → IsRep (Gal M) (c1 θ) → (∀ t, IsRep (Gal M) (Y t)) →
  (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → HasJordanType M Q (c1 θ) {1}) → ∀ g : G,
  (∀ t t', InertiaImageInfinite M (g • P) (Y t) → InertiaImageInfinite M (g • P) (Y t') → t = t') → HasJordanType M (g • P) Z (symPowerProductJordanType M (g • P) Y k D)
def JordanTypeTensorInduced : Prop := JTa → ∀ (p n c : ℕ) [Fact p.Prime] (L M' : Fld) (σ' : Fin c → G) (θ' : G → (Ol p)ˣ)
  (r : Rep n (Ol p)) (W : Rep c (Ol p)) (P : Ideal Zb) (β : Multiset ℕ), FiniteDimensional ℚ L →
  FiniteDimensional ℚ M' → GalOver L M' → (∀ i, σ' i ∈ Gal L) → (∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') →
  TensorProductLifting.IsInd L M' σ' θ' W → IsRep (Gal L) W → IsRep (Gal L) r → IsRep (Gal M') (c1 θ') →
  (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → HasJordanType M' Q (c1 θ') {1}) → P.IsMaximal → (p : Zb) ∉ P →
  HasJordanType L P r β → HasJordanType L P (tn r W) (c • β)
def TensorInducedIrreducible : Prop := RegularReciprocity.IrrFil → BrG → ∀ (p n c : ℕ) [Fact p.Prime] (L M' : Fld) (σ' : Fin c → G) (θ' : G → (Ol p)ˣ)
  (a' : (Qb →+* Ql p) → ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (W : Rep c (Ol p)), 0 < n → Fd L → Fd M' →
  GalOver L M' → (∀ i, σ' i ∈ CyclotomicTowerGalois p L) → (∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') → IsRep (Gal L) r →
  AutomorphyLifting.UnrAe L r → IsPotCrystallineWithWeights L μ r → DworkFamily.IsRegularHodgeTate n μ → IsIrreducibleOnCyclotomicTower M' r → IsRep (Gal M') (c1 θ') → IsPotCrystallineWithWeights M' (fun j => {a' j}) (c1 θ') →
  TensorProductLifting.IsInd L M' σ' θ' W → IsRep (Gal L) W →
  (∀ j, (multisetSumset (μ j) (Finset.univ.val.map fun i => a' (j.comp (σ' i : Qb →+* Qb)))).Nodup) → IsIrreducibleOnCyclotomicTower L (tn r W)
def TensorInducedPolarised : Prop := TnL → SymmetricPairingBlocksInduction → ∀ (p n c : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M' : Fld) [NumberField M'] (σ' : Fin c → G)
  (θ' : G → (Ol p)ˣ) (a' : (Qb →+* Ql p) → ℤ) (χ' : Cusp M' (Fin 1)) (e : ℤ) (r : Rep n (Ol p)) (W : Rep c (Ol p)),
  Fd L → Fd M' → GalOver (kp L) M' → (∀ i, σ' i ∈ Gal L) → (∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') →
  IsRep (Gal L) r → IsIrreducibleOnCyclotomicTower M' r → IsSymmetricallyPolarised L e r → Aut M' ι (AutomorphyLifting.E.hf (n * c) - e) (fun j => {a' j}) (c1 θ') χ' →
  TensorProductLifting.IsInd L M' σ' θ' W → IsRep (Gal L) W → IsSymmetricallyPolarised L (AutomorphyLifting.E.hf (n * c)) (tn r W)
def TensorPotCrystallineUnramified : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), 1 < n → DworkFamily.IsRegularHodgeTate n μ →
  IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsRep (Gal d.L) (tn r W) ∧ AutomorphyLifting.UnrAe d.L (tn r W) ∧
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) ∧ IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B ∧ IsConnectedOverP B (tn r W)
def RankTwoBlockDataAssembly : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop), 1 < n → DworkFamily.IsRegularHodgeTate n μ → St4 ι K Y e μ r b → Nonempty (Dat ι K Y e μ r b)

theorem inducedTensorData_of_fields_of_tensor (h4 : RankTwoBlockFieldDataExist) (h5 : RankTwoBlockDataAssembly) : ExistsInducedTensorData := by
  intro hH p n _ ι K Y e μ r b hn hK hmu hav hr hu hpc hreg hwok hih hsym polarization_condition
  obtain ⟨d⟩ := h4 hH p n ι K Y e μ r b hn hK hmu hav hr hu hpc hreg hwok hih hsym polarization_condition
  exact h5 hH p n ι K Y e μ r b hn hreg d

end InducedTensorStatements₂
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedCharacterWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂

def wB {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
    (d : St4 ι K Y e μ r b) (j : Qb →+* Ql p) (i : Fin (2 * n)) : Multiset ℤ :=
  symPowerProductWeights₂ d.aθ d.an d.bn (fun t => t.val + 1) (j.comp (d.σ i : Qb →+* Qb))
def wW {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
    (d : St4 ι K Y e μ r b) (j : Qb →+* Ql p) (i : Fin (2 * Nat.factorial n)) : Multiset ℤ :=
  multisetSumset (μ j) {d.a' (j.comp (d.σ' i : Qb →+* Qb))}
def TwoCl {p : ℕ} [Fact p.Prime] {I : Type} (w : (Qb →+* Ql p) → I → Multiset ℤ) (S : Finset I) (j₁ j₂ : Qb →+* Ql p) : Prop :=
  (∃ i, i ∈ S) ∧ (∃ i, i ∉ S) ∧ (∀ i ∈ S, ∀ i' ∉ S, ∀ x ∈ w j₁ i, ∀ y ∈ w j₁ i', x < y) ∧
    ∀ i ∈ S, ∀ i' ∉ S, ∀ x ∈ w j₂ i, ∀ y ∈ w j₂ i', y < x
def Cl {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
    (d : St4 ι K Y e μ r b) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
  ∃ (j₁ j₂ : Qb →+* Ql p) (S : Finset (Fin (2 * n))) (S' : Finset (Fin (2 * Nat.factorial n))),
    PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧ TwoCl (wB d) S j₁ j₂ ∧ TwoCl (wW d) S' j₁ j₂

def InducedUnramifiedPotCrystalline : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (W : Rep (2 * Nat.factorial n) (Ol p)), 1 < n →
  TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W → AutomorphyLifting.UnrAe d.L W ∧ IsPotCrystallineWithWeights d.L d.ν W
def InducedRepPotCrystalline : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)), 1 < n → DworkFamily.IsRegularHodgeTate n μ → IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B →
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B
def ClusterRelationForBlocks : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), Cl d → 1 < n → DworkFamily.IsRegularHodgeTate n μ →
  IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) → IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B → IsConnectedOverP B (tn r W)
def TensorPotCrystallineClustered : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), Cl d → 1 < n → DworkFamily.IsRegularHodgeTate n μ →
  IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsRep (Gal d.L) (tn r W) ∧ AutomorphyLifting.UnrAe d.L (tn r W) ∧
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) ∧ IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B ∧ IsConnectedOverP B (tn r W)

theorem tensorPotCrystallineClustered_of (hw : InducedUnramifiedPotCrystalline) (hb : InducedRepPotCrystalline) (hr : ClusterRelationForBlocks) : TensorPotCrystallineClustered := by
  intro hH p n _ ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW
  have fdL : Fd d.L := d.extL.fd
  obtain ⟨hWu, hWp⟩ := hw hH p n ι K Y e μ r b d W hn hI hW
  have ht := hH.auxiliaryHypothesis₃ p n (2 * Nat.factorial n) d.L r r W fdL d.rep d.rep hW
  have hrr : IsConnectedOverP r r := fun _ _ _ _ _ => Relation.ReflTransGen.refl
  have hpc := ((hH.potentiallyCrystallineAwayFromP p n d.L r r μ fdL d.rep d.rep d.pcr d.pcr hrr).2.1 _ W d.ν hW hWp).1
  have hpb := hb hH p n ι K Y e μ r b d Z B hn hreg hprd hZ hind hB
  exact ⟨ht.1, ht.2.2.2.1 d.unr hWu, hpc, hpb, hr hH p n ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb⟩

def XWp : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (W : Rep (2 * Nat.factorial n) (Ol p)), 1 < n →
  TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W → IsPotCrystallineWithWeights d.L d.ν W

end InducedCharacterWeights
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace TensorInducedUnramified
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData

def TensorInducedIrreducibleOfUnramified : Prop := RegularReciprocity.IrrFil → BrG → ∀ (p n c : ℕ) [Fact p.Prime] (L M' : Fld) (σ' : Fin c → G) (θ' : G → (Ol p)ˣ)
  (a' : (Qb →+* Ql p) → ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (W : Rep c (Ol p)), 0 < n → Fd L → Fd M' →
  GalOver L M' → (∀ i, σ' i ∈ CyclotomicTowerGalois p L) → (∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') → IsRep (Gal L) r →
  AutomorphyLifting.UnrAe L r → IsPotCrystallineWithWeights L μ r → DworkFamily.IsRegularHodgeTate n μ → IsIrreducibleOnCyclotomicTower M' r → IsRep (Gal M') (c1 θ') → AutomorphyLifting.UnrAe M' (c1 θ') →
  IsPotCrystallineWithWeights M' (fun j => {a' j}) (c1 θ') → TensorProductLifting.IsInd L M' σ' θ' W → IsRep (Gal L) W →
  (∀ j, (multisetSumset (μ j) (Finset.univ.val.map fun i => a' (j.comp (σ' i : Qb →+* Qb)))).Nodup) → IsIrreducibleOnCyclotomicTower L (tn r W)

theorem unramified_ae_of_attached₂ {p n : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {ι : Ql p ≃+* ℂ} {e : ℤ}
    {R : Rep n (Ol p)} (h : AutomorphyLifting.E.IsAttachedHalfExponent π ι e R) : AutomorphyLifting.UnrAe K R := by
  obtain ⟨-, B, hB⟩ := h
  exact ⟨B, fun P hP hoff => (hB P hP hoff).2.1⟩

end TensorInducedUnramified
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace TensorInducedUnramified
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData

def TensorInducedPolarisedOfGalois : Prop := TnL → SymmetricPairingBlocksInduction → ∀ (p n c : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M' : Fld) [NumberField M'] (σ' : Fin c → G)
  (θ' : G → (Ol p)ˣ) (a' : (Qb →+* Ql p) → ℤ) (χ' : Cusp M' (Fin 1)) (e : ℤ) (r : Rep n (Ol p)) (W : Rep c (Ol p)),
  Fd L → Fd M' → GalOver (kp L) M' → GalOver L M' → (∀ i, σ' i ∈ Gal L) → (∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') →
  IsRep (Gal L) r → IsIrreducibleOnCyclotomicTower M' r → IsSymmetricallyPolarised L e r → Aut M' ι (AutomorphyLifting.E.hf (n * c) - e) (fun j => {a' j}) (c1 θ') χ' →
  IsSymmetricallyPolarised M' (AutomorphyLifting.E.hf (n * c) - e) (c1 θ') → TensorProductLifting.IsInd L M' σ' θ' W → IsRep (Gal L) W → IsSymmetricallyPolarised L (AutomorphyLifting.E.hf (n * c)) (tn r W)

end TensorInducedUnramified
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace WeightChoice
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂

def RankTwoBlockWeights {p : ℕ} [Fact p.Prime] (K : Fld) (n : ℕ) (an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ) : Prop :=
  ∀ t, an t ≠ bn t ∧ (∀ j, an t j + bn t j = 1) ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights K 1 (fun j => {an t j, bn t j})

def CharacterWeightEquations {p : ℕ} [Fact p.Prime] (n : ℕ) (e : ℤ) (μ : HodgeTateWeightFamily p) (M M' : Fld) (σ : Fin (2 * n) → G)
    (σ' : Fin (2 * Nat.factorial n) → G) (an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ) (wθ : ℤ)
    (aθ a' : (Qb →+* Ql p) → ℤ) (ν : HodgeTateWeightFamily p) : Prop :=
  (wθ + ∑ t : Fin (n - 1), ((t.val + 1 : ℕ) : ℤ) * 1 = AutomorphyLifting.E.hf (n * (2 * Nat.factorial n))) ∧
  (∀ j, multisetSumset (μ j) (ν j) = inducedWeights σ (symPowerProductWeights₂ aθ an bn fun t => t.val + 1) j ∧ (multisetSumset (μ j) (ν j)).Nodup) ∧
  (∀ j, ν j = Finset.univ.val.map fun i => a' (j.comp (σ' i : Qb →+* Qb))) ∧
  AutomorphyLifting.X.IsConjugateSymmetricWeights M wθ (fun j => {aθ j}) ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights M' (AutomorphyLifting.E.hf (n * (2 * Nat.factorial n)) - e) (fun j => {a' j})

def ExistsBlockAndCharacterWeights : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y →
  DworkFamily.IsRegularHodgeTate n μ → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ →
  ∃ an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ, RankTwoBlockWeights K n an bn ∧
    ∀ (L M M' : Fld) (σ : Fin (2 * n) → G) (σ' : Fin (2 * Nat.factorial n) → G), Ext K L Y → Ext K M Y →
      GalOver L M → GalOver (kp L) M → IsCosetRepresentativeSystem L M σ →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M) →
      Fd M' → FieldTower₃ L M' → GalOver (kp L) M' → (∀ i, σ' i ∈ CyclotomicTowerGalois p L) →
      (∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') → Ext K M' Y →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl M' P ∧ loc L P ≤ Gal M') →
      ∃ (wθ : ℤ) (aθ a' : (Qb →+* Ql p) → ℤ) (ν : HodgeTateWeightFamily p), CharacterWeightEquations n e μ M M' σ σ' an bn wθ aθ a' ν

structure Q4 {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) where
  L : Fld
  M : Fld
  M' : Fld
  [nL : NumberField L]
  [nM : NumberField M]
  σ : Fin (2 * n) → G
  B₀ : Finset ℕ
  U : Fin (n - 1) → Set (Ideal Zb)
  Yb : Fin (n - 1) → Rep 2 (Ol p)
  πY : Fin (n - 1) → Cusp M (Fin 2)
  an : Fin (n - 1) → (Qb →+* Ql p) → ℤ
  bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ
  σ' : Fin (2 * Nat.factorial n) → G
  wθ : ℤ
  aθ : (Qb →+* Ql p) → ℤ
  a' : (Qb →+* Ql p) → ℤ
  ν : HodgeTateWeightFamily p
  wy : RankTwoBlockWeights K n an bn
  wt : CharacterWeightEquations n e μ M M' σ σ' an bn wθ aθ a' ν
  extL : Ext K L Y
  extM₀ : Ext K M Y
  bf : AutomorphyLifting.IsDefiniteUnitaryBaseField p 4 M
  gal : GalOver L M
  galoisOverBase : GalOver (kp L) M
  cosetRepresentatives : IsCosetRepresentativeSystem L M σ
  pB : p ∉ B₀
  cyc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M
  irrM : IsIrreducibleOnCyclotomicTower M r
  splitAboveP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M
  blk : ∀ t, Blk ι M B₀ (U t) 1 (an t) (bn t) (Yb t) (πY t)
  uB : ∀ t, ∀ P ∈ U t, ¬ Off B₀ P ∧ (p : Zb) ∉ P
  sep : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Yb t)) (cjR (σ i') (Yb t'))
  jt : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType L P r β ∧
    (∀ i t t', InertiaImageInfinite M ((σ i)⁻¹ • P) (Yb t) → InertiaImageInfinite M ((σ i)⁻¹ • P) (Yb t') → t = t') ∧
    (2 * Nat.factorial n) • β = ∑ i, symPowerProductJordanType M ((σ i)⁻¹ • P) Yb (fun t => t.val + 1) (Nat.factorial n)
  fd' : Fd M'
  secondTower : FieldTower₃ L M'
  gal' : GalOver (kp L) M'
  mem' : ∀ i, σ' i ∈ CyclotomicTowerGalois p L
  reps' : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M'
  extM : Ext K M' Y
  irr' : IsIrreducibleOnCyclotomicTower M' r
  splM' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P → Spl M' P ∧ loc L P ≤ Gal M'

def ExistsFieldsAndWeights : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)),
  1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → DworkFamily.IsRegularHodgeTate n μ → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ → IsIrreducibleOnCyclotomicTower K r →
  ConjugateMonodromyAgrees K r → Nonempty (Q4 ι K Y e μ r)

structure AutomorphicCharacterData {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (w : ℤ) (a : (Qb →+* Ql p) → ℤ)
    (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)) (N : Fld) : Prop where
  aut : Aut M ι w (fun j => {a j}) (c1 θ) χ
  pol : IsSymmetricallyPolarised M w (c1 θ)
  pcr : IsPotCrystallineWithWeights M (fun j => {a j}) (c1 θ)
  fdN : FiniteDimensional ℚ N
  twr : ∀ (K' : Fld) [NumberField K'] (χ' : Cusp K' (Fin 1)), FieldTower₃ M K' → Aut K' ι w (fun j => {a j}) (c1 θ) χ' →
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc K' P ≤ Gal N → Sph χ' P ∧ PadicHodge.D.cris 1 p K' P (c1 θ)

structure FieldWeightCharacterData {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) where
  q : Q4 ι K Y e μ r
  [nM₀ : NumberField q.M]
  [nM' : NumberField q.M']
  θ : G → (Ol p)ˣ
  χ : Cusp q.M (Fin 1)
  N : Fld
  θ' : G → (Ol p)ˣ
  χ' : Cusp q.M' (Fin 1)
  N' : Fld
  ch : AutomorphicCharacterData ι q.M q.wθ q.aθ θ χ N
  ch' : AutomorphicCharacterData ι q.M' (AutomorphyLifting.E.hf (n * (2 * Nat.factorial n)) - e) q.a' θ' χ' N'

def ExistsAuxiliaryCharacters : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)),
  Fd K → Q4 ι K Y e μ r → Nonempty (FieldWeightCharacterData ι K Y e μ r)

def ExistsLastTowerBaseChange : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (b : Prop), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r → DworkFamily.IsRegularHodgeTate n μ →
  AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r → (b → IsSymmetricallyPolarised K e r) → FieldWeightCharacterData ι K Y e μ r → Nonempty (St4 ι K Y e μ r b)

theorem fa4_of (hq : ExistsFieldsAndWeights) (hc : ExistsAuxiliaryCharacters) (hl : ExistsLastTowerBaseChange) : RankTwoBlockFieldDataExist := by
  intro hH p n _ ι K Y e μ r b hn hK hmu hav hr hu hpc hreg hwok hih hsym polarization_condition
  obtain ⟨q⟩ := hq hH p n ι K Y e μ r hn hK hmu hav hr hu hreg hwok hih hsym
  obtain ⟨c⟩ := hc hH p n ι K Y e μ r hK q
  exact hl hH p n ι K Y e μ r b hn hK hmu hav hr hu hpc hreg hwok hih hsym polarization_condition c

end WeightChoice
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace WeightChoice
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂

namespace TowerRepresentativesSplitting

theorem le_of_tower₆ {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨d, s⟩ := hs
    exact ih.trans s.2.2.2.1

theorem nf_of_reps {L M' : Fld} [FiniteDimensional ℚ L] {c : ℕ} (σ' : Fin c → G) (le : L ≤ M')
    (reps : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') : FiniteDimensional ℚ M' := by
  have hset : (Gal M' : Set G) = (Gal L : Set G) ∩
      ⋂ i, {g : G | σ' i ∉ Gal M' → (σ' i)⁻¹ * g ∉ Gal M'} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · intro hg
      refine ⟨Gal_anti le hg, fun i hi hx => hi ?_⟩
      have : σ' i = g * ((σ' i)⁻¹ * g)⁻¹ := by group
      rw [this]
      exact mul_mem hg (inv_mem hx)
    · rintro ⟨hL, hc⟩
      obtain ⟨i, hi, -⟩ := reps g hL
      by_cases hs : σ' i ∈ Gal M'
      · have : g = σ' i * ((σ' i)⁻¹ * g) := by group
        rw [this]
        exact mul_mem hs hi
      · exact absurd hi (hc i hs)
  have hopen : IsOpen (Gal M' : Set G) := by
    rw [hset]
    refine (isOpen_Gal L).inter (isOpen_iInter_of_finite fun i => ?_)
    by_cases hs : σ' i ∈ Gal M'
    · simp [hs]
    · simp only [hs, not_false_eq_true, forall_const]
      exact ((isClosed_Gal M').preimage (continuous_const.mul continuous_id)).isOpen_compl
  exact (InfiniteGalois.isOpen_iff_finite M').mp hopen

theorem nf' {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    (q : Q4 ι K Y e μ r) : NumberField q.M' := by
  have := q.nL
  exact { to_charZero := inferInstance,
          to_finiteDimensional := nf_of_reps q.σ' (le_of_tower₆ q.secondTower) q.reps' }

theorem splM {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    (q : Q4 ι K Y e μ r) (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : Spl q.M P := by
  obtain ⟨hs, hl⟩ := q.splitAboveP P hP hp
  have hk : kp q.L ≤ kp q.M := inf_le_inf_right _ q.gal.1
  intro g hg
  refine hl ⟨hg.1, hs ⟨hg.1, Gal_anti hk hg.2⟩⟩

end TowerRepresentativesSplitting

open TowerRepresentativesSplitting in
theorem existsAuxiliaryCharacters_holds : ExistsAuxiliaryCharacters := by
  intro hH p n _ ι K Y e μ r _ q
  have := q.nL; have := q.nM
  have : NumberField q.M' := nf' q
  obtain ⟨θ, χ, N, h1, h2, h3, h4, h5⟩ :=
    hH.chr0 p ι q.M q.wθ q.aθ q.extM₀.fd (splM q) q.wt.2.2.2.1
  obtain ⟨th2, chi2, N2, k1, k2, k3, k4, k5⟩ :=
    hH.chr0 p ι q.M' _ q.a' q.fd' (fun P hP hp => (q.splM' P hP hp (q.splitAboveP P hP hp).1).1) q.wt.2.2.2.2
  exact ⟨FieldWeightCharacterData.mk q θ χ N th2 chi2 N2 ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩⟩

end WeightChoice
end DeRhamReciprocity.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace CyclicStepExtension
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def ExistsSplitExtensionIrreducible : Prop := CyclicTotallyRealExtension₂ → FrattiniAvoidFieldKeepsJointImage → AvoidFieldsAndWitnesses → ∀ (p n c : ℕ) [Fact p.Prime] (K L Y : Fld) (r : Rep n (Ol p)), 0 < c →
  Fd K → IsAvoidField K Y → Ext K L Y → IsRep (Gal K) r → IsIrreducibleOnCyclotomicTower L r →
  ∃ (M' : Fld) (σ' : Fin c → G), Fd M' ∧ FieldTower₃ L M' ∧ GalOver (kp L) M' ∧ (∀ i, σ' i ∈ CyclotomicTowerGalois p L) ∧
    (∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') ∧ Ext K M' Y ∧ IsIrreducibleOnCyclotomicTower M' r ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P → Spl M' P ∧ loc L P ≤ Gal M'

def ExistsTotallyRealTowerOfDegree : Prop := ∀ (L X : Fld) (d : ℕ) (S : Finset (Ideal Zb)), Fd L → 0 < d → L ≤ X → FiniteDimensional ℚ X →
  GalOver (kp L) X → (∀ P ∈ S, P.IsMaximal) →
  ∃ (Mp : Fld) (σ : Fin d → G), TR Mp ∧ GalOver (kp L) Mp ∧ FieldTower₃ L (L ⊔ Mp) ∧ LinearlyDisjointFromGalois L (L ⊔ Mp) X ∧
    IsCosetRepresentativeSystem L (L ⊔ Mp) σ ∧ ∀ P ∈ S, ∀ g ∈ Gal (kp L), loc L (g • P) ≤ Gal (L ⊔ Mp)

def FinitePlaceRepresentativesOver : Prop := ∀ (F : Fld) (B : Finset ℕ), FiniteDimensional ℚ F → ∃ S : Finset (Ideal Zb),
  (∀ P ∈ S, P.IsMaximal) ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ∃ P' ∈ S, ∃ g ∈ Gal F, P = g • P'

def Good (L X : Fld) (S : Finset (Ideal Zb)) (d : ℕ) (Mp : Fld) (σ : Fin d → G) : Prop :=
  TR Mp ∧ GalOver (kp L) Mp ∧ FieldTower₃ L (L ⊔ Mp) ∧ LinearlyDisjointFromGalois L (L ⊔ Mp) X ∧ IsCosetRepresentativeSystem L (L ⊔ Mp) σ ∧
    ∀ P ∈ S, ∀ g ∈ Gal (kp L), loc L (g • P) ≤ Gal (L ⊔ Mp)

def TotallyRealTowerCyclotomicStep : Prop := CyclicTotallyRealExtension₂ → ∀ (L X : Fld) (S : Finset (Ideal Zb)) (d q : ℕ) (Mp : Fld) (σ : Fin d → G), Fd L →
  L ≤ X → FiniteDimensional ℚ X → GalOver (kp L) X → (∀ P ∈ S, P.IsMaximal) → q.Prime → Good L X S d Mp σ →
  ∃ (Mp₂ : Fld) (σ₂ : Fin (q * d) → G), Good L X S (q * d) Mp₂ σ₂

end CyclicStepExtension
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.InducedTensorStatements₂.ReindexRankJordanType
open DeRhamReciprocity.F PolarisedDeformation

variable {p : ℕ} [Fact p.Prime]

theorem gal_sup_mem {P : Ideal Zb} {K N N' : Fld} {g : G} (hg : g ∈ Ine P ⊓ Gal K ⊓ Gal (N ⊔ N')) :
    g ∈ Ine P ⊓ Gal K ⊓ Gal N ∧ g ∈ Ine P ⊓ Gal K ⊓ Gal N' := by
  have e : Gal (N ⊔ N') = Gal N ⊓ Gal N' := IntermediateField.fixingSubgroup_sup
  rw [e] at hg
  exact ⟨⟨hg.1, hg.2.1⟩, ⟨hg.1, hg.2.2⟩⟩

theorem eq_one_of_gen {m : ℕ} {r : Rep m (Ol p)} {g : G}
    (h : ((gen r g).val : Matrix (Fin m) (Fin m) (Ql p)) = 1) : r g = 1 := by
  have hinj : Function.Injective (algebraMap (Ol p) (Ql p)) := Subtype.val_injective
  have h2 : (r g).val.map (algebraMap (Ol p) (Ql p)) = (1 : Matrix (Fin m) (Fin m) (Ol p)).map (algebraMap (Ol p) (Ql p)) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact h
  exact Units.ext (Matrix.map_injective hinj h2)

theorem eq_zero_of_rank {m : ℕ} {A : Matrix (Fin m) (Fin m) (Ql p)} (h : A.rank = 0) : A = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have := congrArg (fun f => f (Pi.single j 1) i) h
  simpa [Matrix.mulVec_single] using this

theorem eq_one_of_jordanType_replicate_one₂ {m : ℕ} {u : Matrix (Fin m) (Fin m) (Ql p)} (h : JT u (Multiset.replicate m 1)) : u = 1 := by
  have h1 := h.2.2.2 1
  simp at h1
  exact sub_eq_zero.1 (eq_zero_of_rank h1)

theorem small_triv {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} (h : ¬ InertiaImageInfinite K P r) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, r g = 1 := by
  unfold InertiaImageInfinite at h
  push_neg at h
  exact h

theorem gen_eq_one {m : ℕ} {r : Rep m (Ol p)} {g : G} (h : r g = 1) : gen r g = 1 := by
  simp [gen, h]

theorem triv_of {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} (hJ : HasJordanType K P r (Multiset.replicate m 1)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, r g = 1 := by
  by_cases hz : InertiaImageInfinite K P r
  · obtain ⟨N, hN, e⟩ := hJ.1 hz
    exact ⟨N, hN, fun g hg => (e g hg).elim id fun j => eq_one_of_gen (eq_one_of_jordanType_replicate_one₂ j)⟩
  · exact small_triv hz

theorem jordanType_map_of_rank_mul₂ {m n c : ℕ} (φ : Matrix (Fin m) (Fin m) (Ql p) →+* Matrix (Fin n) (Fin n) (Ql p)) (hn : n = c * m)
    (hφ : ∀ A, (φ A).rank = c * A.rank) {u : Matrix (Fin m) (Fin m) (Ql p)} {β : Multiset ℕ} (h : JT u β) :
    JT (φ u) (c • β) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · rw [← map_one φ, ← map_sub]
    exact h1.map φ
  · rw [Multiset.mem_nsmul]
    exact fun hh => h2 hh.2
  · rw [Multiset.sum_nsmul, h3, hn, smul_eq_mul]
  · rw [← map_one φ, ← map_sub, ← map_pow, hφ, h4 i, Multiset.map_nsmul, Multiset.sum_nsmul, smul_eq_mul]

theorem hasJordanType_gen {m n c : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {R : Rep n (Ol p)} {β : Multiset ℕ}
    (φ : Matrix (Fin m) (Fin m) (Ql p) →+* Matrix (Fin n) (Fin n) (Ql p)) (hn : n = c * m)
    (hφ : ∀ A, (φ A).rank = c * A.rank) {N2 : Fld} (hN2 : FiniteDimensional ℚ N2)
    (hgen : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N2, (gen R g).val = φ (gen r g).val)
    (hone : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N2, r g = 1 → R g = 1) (hJ : HasJordanType K P r β) : HasJordanType K P R (c • β) := by
  have := hN2
  refine ⟨fun _ => ?_, fun hR => ?_⟩
  · by_cases hz : InertiaImageInfinite K P r
    · obtain ⟨N1, hN1, e1⟩ := hJ.1 hz
      have := hN1
      refine ⟨N1 ⊔ N2, inferInstance, fun g hg => ?_⟩
      obtain ⟨h1, h2⟩ := gal_sup_mem hg
      rcases e1 g h1 with h | j
      · exact Or.inl (hone g h2 h)
      · right
        rw [hgen g h2]
        exact jordanType_map_of_rank_mul₂ φ hn hφ j
    · obtain ⟨N1, hN1, e1⟩ := small_triv hz
      have := hN1
      exact ⟨N1 ⊔ N2, inferInstance, fun g hg =>
        Or.inl (hone g (gal_sup_mem hg).2 (e1 g (gal_sup_mem hg).1))⟩
  · by_cases hc : c = 0
    · subst hc
      simp [hn]
    by_cases hz : InertiaImageInfinite K P r
    · exfalso
      apply hR
      intro N hN
      have := hN
      obtain ⟨g, hg, hr⟩ := hz (N ⊔ N2) inferInstance
      obtain ⟨h1, h2⟩ := gal_sup_mem hg
      refine ⟨g, ⟨⟨hg.1.1, hg.1.2⟩, (gal_sup_mem hg).1.2⟩, fun h1' => hr ?_⟩
      have e := hgen g h2
      rw [gen_eq_one h1', Units.val_one] at e
      have e' : φ ((gen r g).val - 1) = 0 := by rw [map_sub, ← e, map_one, sub_self]
      have rk := hφ ((gen r g).val - 1)
      rw [e', Matrix.rank_zero] at rk
      have rk0 : ((gen r g).val - 1).rank = 0 := by
        rcases mul_eq_zero.1 rk.symm with h | h
        · exact absurd h hc
        · exact h
      exact eq_one_of_gen (sub_eq_zero.1 (eq_zero_of_rank rk0))
    · rw [hJ.2 hz, Multiset.nsmul_replicate, hn]

theorem smul_max (g : G) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  haveI := hP
  infer_instance

theorem natCast_prime_not_mem_smul (g : G) {P : Ideal Zb} (h : (p : Zb) ∉ P) : (p : Zb) ∉ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
  rw [this]
  exact h

def rix {m n : ℕ} (e : Fin m ≃ Fin n) : Matrix (Fin m) (Fin m) (Ql p) →+* Matrix (Fin n) (Fin n) (Ql p) :=
  (Matrix.reindexAlgEquiv (Ql p) (Ql p) e).toRingEquiv.toRingHom

theorem reindexHom_apply {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) (Ql p)) :
    rix e A = Matrix.reindex e e A := rfl

theorem rank_reindexHom {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) (Ql p)) :
    (rix e A).rank = 1 * A.rank := by
  rw [reindexHom_apply, one_mul, Matrix.reindex_apply, Matrix.rank_submatrix]

end DeRhamReciprocity.F.InducedTensorStatements₂.ReindexRankJordanType
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.InducedTensorStatements₂.SymmetricPowerProductSplit
open DeRhamReciprocity.F PolarisedDeformation

variable {p : ℕ} [Fact p.Prime]

def symPowerRep₂ (k : ℕ) (Y : Rep 2 (Ol p)) : Rep (k + 1) (Ol p) := fun g => PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL k (Y g)

theorem symPowerRep_isSym (k : ℕ) (H : Subgroup G) (Y : Rep 2 (Ol p)) : IsSym k H Y (symPowerRep₂ k Y) := fun _ _ => rfl

theorem isRep_mono {m : ℕ} {H H' : Subgroup G} (hle : H' ≤ H) {r : Rep m (Ol p)} (h : IsRep H r) : IsRep H' r :=
  ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb), h.2.mono fun _ hx => hle hx⟩

theorem isRep_symPowerRep₂ {k : ℕ} {H : Subgroup G} {Y : Rep 2 (Ol p)} (hY : IsRep H Y) : IsRep H (symPowerRep₂ k Y) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · apply Units.ext
    simp only [symPowerRep₂, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL_val, hY.1 a ha b hb, Units.val_mul, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul]
  · have e : (fun g => ((gen (symPowerRep₂ k Y) g).val : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ql p))) =
        fun g => symMat k ((gen Y g).val) := by
      funext g
      exact (PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_map (algebraMap (Ol p) (Ql p)) k (Y g).val).symm
    rw [e]
    exact (PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_cont k).comp_continuousOn hY.2

def one (m : ℕ) : Rep m (Ol p) := fun _ => 1

theorem one_rep (m : ℕ) (H : Subgroup G) : IsRep H (one (p := p) m) :=
  ⟨fun _ _ _ _ => (mul_one 1).symm, continuousOn_const (c := (gen (one (p := p) m) 1).val)⟩

theorem one_hasJordanType (m : ℕ) (K : Fld) (P : Ideal Zb) : HasJordanType K P (one (p := p) m) (Multiset.replicate m 1) := by
  refine ⟨fun h => ?_, fun _ => rfl⟩
  exfalso
  obtain ⟨g, _, hg⟩ := h ⊥ inferInstance
  exact hg rfl

def spl {s : ℕ} (k : Fin s → ℕ) (t₀ : Fin s) : (∀ t, Fin (k t + 1)) ≃ Fin (k t₀ + 1) × ∀ t : {t // t ≠ t₀}, Fin (k t + 1) :=
  Equiv.piSplitAt t₀ fun t => Fin (k t + 1)

abbrev mm {s : ℕ} (k : Fin s → ℕ) (t₀ : Fin s) : ℕ := Fintype.card (∀ t : {t // t ≠ t₀}, Fin (k t + 1))

def ee {s D : ℕ} {k : Fin s → ℕ} (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (t₀ : Fin s) : Fin D ≃ Fin ((k t₀ + 1) * mm k t₀) :=
  eZ.trans ((spl k t₀).trans ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)).trans finProdFinEquiv))

theorem tensorRep_val {m m' : ℕ} (r : Rep m (Ol p)) (w : Rep m' (Ol p)) (g : G) :
    (tn r w g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv ((r g).val ⊗ₖ (w g).val) := rfl

theorem finProdFinEquiv_symm_ee {s D : ℕ} {k : Fin s → ℕ} (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (t₀ : Fin s) (u : Fin D) :
    finProdFinEquiv.symm (ee eZ t₀ u) = (eZ u t₀, Fintype.equivFin _ fun t : {t // t ≠ t₀} => eZ u t) := by
  rw [ee, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem val_eq_reindex_tn_symR_one {s D : ℕ} {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ}
    {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {Z : Rep D (Ol p)} {H : Subgroup G} (hZ : IsPrd H θ Y k eZ Z) (t₀ : Fin s)
    {g : G} (hg : g ∈ H) (hθ : θ g = 1) (hY : ∀ t, t ≠ t₀ → Y t g = 1) :
    (Z g).val = Matrix.reindex (ee eZ t₀).symm (ee eZ t₀).symm (tn (symPowerRep₂ (k t₀) (Y t₀)) (one (mm k t₀)) g).val := by
  ext u v
  rw [hZ g hg u v, hθ, Units.val_one, one_mul, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    tensorRep_val, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.prod_eq_mul_prod_subtype_ne _ t₀, finProdFinEquiv_symm_ee, finProdFinEquiv_symm_ee]
  simp only [symPowerRep₂, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL_val, one, Units.val_one]
  have h1 : ∀ t : {t // t ≠ t₀}, symMat (k t) (Y t g).val (eZ u t) (eZ v t) = if eZ u t = eZ v t then 1 else 0 := by
    intro t; rw [hY t t.2, Units.val_one, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one, Matrix.one_apply]
  simp only [h1]
  rw [Finset.prod_boole]
  by_cases hb : (fun t : {t // t ≠ t₀} => eZ u t) = fun t : {t // t ≠ t₀} => eZ v t
  · rw [if_pos (show ∀ i ∈ (Finset.univ : Finset {t // t ≠ t₀}), eZ u i = eZ v i from fun t _ => congrFun hb t)]
    have e1 : (1 : Matrix (Fin (mm k t₀)) (Fin (mm k t₀)) (Ol p)) (Fintype.equivFin _ fun t : {t // t ≠ t₀} => eZ u t)
        (Fintype.equivFin _ fun t : {t // t ≠ t₀} => eZ v t) = 1 := by
      rw [hb]; exact Matrix.one_apply_eq _
    rw [e1]
  · rw [if_neg (show ¬ ∀ i ∈ (Finset.univ : Finset {t // t ≠ t₀}), eZ u i = eZ v i from
      fun ha => hb (funext fun t => ha t (Finset.mem_univ t)))]
    simp [Matrix.one_apply, hb]

end DeRhamReciprocity.F.InducedTensorStatements₂.SymmetricPowerProductSplit
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.InducedTensorStatements₂.InertiaConjugateTrivial
open DeRhamReciprocity.F PolarisedDeformation

variable {p : ℕ} [Fact p.Prime]

theorem gal_le {K K' : Fld} (h : K ≤ K') {x : G} (hx : x ∈ Gal K') : x ∈ Gal K := by
  unfold Gal at hx ⊢
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx y (h hy)

theorem conj_mem_inertia₃ (s g : G) {P : Ideal Zb} (h : g ∈ Ine P) : s⁻¹ * g * s ∈ Ine (s⁻¹ • P) := by
  have h' : ∀ x : Zb, g • x - x ∈ P := h
  show ∀ x : Zb, (s⁻¹ * g * s) • x - x ∈ s⁻¹ • P
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, ← mul_smul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul, mul_smul]
  exact h' (s • x)

theorem c1_one {θ : G → (Ol p)ˣ} {x : G} (h : c1 θ x = 1) : θ x = 1 := by
  have e := congrArg (fun y : GL (Fin 1) (Ol p) => y.val 0 0) h
  apply Units.ext
  simpa [c1, TensorProductLifting.dg] using e

theorem wTriv {c : ℕ} {L M' : Fld} {σ' : Fin c → G} {θ' : G → (Ol p)ˣ} {W : Rep c (Ol p)} {P : Ideal Zb}
    (hM' : FiniteDimensional ℚ M') (hσ : ∀ i, σ' i ∈ Gal L) (hu : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M')
    (hW : TensorProductLifting.IsInd L M' σ' θ' W) (hθ : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → HasJordanType M' Q (c1 θ') {1})
    (hP : P.IsMaximal) (hpP : (p : Zb) ∉ P) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N, W g = 1 := by
  have h1 : ∀ i, HasJordanType M' ((σ' i)⁻¹ • P) (c1 θ') (Multiset.replicate 1 1) := fun i => by
    rw [Multiset.replicate_one]
    exact hθ _ (ReindexRankJordanType.smul_max _ hP) (ReindexRankJordanType.natCast_prime_not_mem_smul _ hpP)
  choose Nf hNf ef using fun i => ReindexRankJordanType.triv_of (h1 i)
  have : ∀ i, FiniteDimensional ℚ (Nf i) := hNf
  have : FiniteDimensional ℚ ((M' ⊔ ⨆ i, Nf i : Fld)) := inferInstance
  obtain ⟨N, hN, hle, hnorm⟩ := CharactersWithLocalConditions.exists_normal (M' ⊔ ⨆ i, Nf i)
  refine ⟨N, hN, fun g hg => ?_⟩
  have hM'N : ∀ x ∈ Gal N, x ∈ Gal M' := fun x hx => gal_le (le_sup_left.trans hle) hx
  have hfN : ∀ i, ∀ x ∈ Gal N, x ∈ Gal (Nf i) := fun i x hx =>
    gal_le ((le_iSup Nf i).trans (le_sup_right.trans hle)) hx
  have hcj : ∀ i, (σ' i)⁻¹ * g * σ' i ∈ Gal N := fun i => by
    have := hnorm (σ' i)⁻¹ g hg.2
    rwa [inv_inv] at this
  have hdiag : ∀ i j, (σ' i)⁻¹ * g * σ' j ∈ Gal M' → i = j := by
    intro i j hij
    have hi : (σ' i)⁻¹ * σ' j ∈ Gal M' := by
      have := (Gal M').mul_mem ((Gal M').inv_mem (hM'N _ (hcj i))) hij
      have e : ((σ' i)⁻¹ * g * σ' i)⁻¹ * ((σ' i)⁻¹ * g * σ' j) = (σ' i)⁻¹ * σ' j := by group
      rwa [e] at this
    have hj : (σ' j)⁻¹ * σ' j ∈ Gal M' := by rw [inv_mul_cancel]; exact (Gal M').one_mem
    exact (hu (σ' j) (hσ j)).unique hi hj
  apply Units.ext
  ext i j
  rw [hW g hg.1.2 i j, Units.val_one, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos (hM'N _ (hcj i)), if_pos rfl]
    have hx : (σ' i)⁻¹ * g * σ' i ∈ Ine ((σ' i)⁻¹ • P) ⊓ Gal M' ⊓ Gal (Nf i) :=
      ⟨⟨conj_mem_inertia₃ (σ' i) g hg.1.1, hM'N _ (hcj i)⟩, hfN i _ (hcj i)⟩
    rw [c1_one (ef i _ hx), Units.val_one]
  · rw [if_neg (fun h => hij (hdiag i j h)), if_neg hij]

end DeRhamReciprocity.F.InducedTensorStatements₂.InertiaConjugateTrivial
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.InducedTensorStatements₂
open DeRhamReciprocity.F PolarisedDeformation

theorem jordanTypeSymmetricPowerTensor_holds : JordanTypeSymmetricPowerTensor := by
  intro hJ p s D _ M P θ Y k eZ Z hM hP hpP hZ _ _ hYr hθJ g hone
  have hQ : (g • P).IsMaximal := ReindexRankJordanType.smul_max g hP
  have hpQ : (p : Zb) ∉ g • P := ReindexRankJordanType.natCast_prime_not_mem_smul g hpP
  have hθ1 := hθJ (g • P) hQ hpQ
  rw [← Multiset.replicate_one] at hθ1
  obtain ⟨Nθ, hNθ, eθ⟩ := ReindexRankJordanType.triv_of hθ1
  have := hNθ
  have tθ : ∀ x ∈ Ine (g • P) ⊓ Gal M ⊓ Gal Nθ, θ x = 1 := fun x hx => by
    have e := congrArg (fun y : GL (Fin 1) (Ol p) => y.val 0 0) (eθ x hx)
    apply Units.ext
    simpa [c1, TensorProductLifting.dg] using e
  have hmemi : ∀ {ι : Type} (Nf : ι → Fld) (i : ι) {x : G}, x ∈ Gal (⨆ i, Nf i) → x ∈ Gal (Nf i) := by
    intro ι Nf i x hx
    unfold Gal at hx ⊢
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx y (le_iSup Nf i hy)
  unfold symPowerProductJordanType
  by_cases h : ∃ t, InertiaImageInfinite M (g • P) (Y t)
  · rw [dif_pos h]
    set t₁ := Classical.choose h with ht₁
    have hz₁ : InertiaImageInfinite M (g • P) (Y t₁) := Classical.choose_spec h
    have hnz : ∀ t : {t // t ≠ t₁}, ¬ InertiaImageInfinite M (g • P) (Y t) := fun t ht => t.2 (hone t t₁ ht hz₁)
    choose Nf hNf ef using fun t => ReindexRankJordanType.small_triv (hnz t)
    have : ∀ t, FiniteDimensional ℚ (Nf t) := hNf
    have hN2 : FiniteDimensional ℚ ((Nθ ⊔ ⨆ t, Nf t : Fld)) := inferInstance
    have small : ∀ x ∈ Ine (g • P) ⊓ Gal M ⊓ Gal (Nθ ⊔ ⨆ t, Nf t), θ x = 1 ∧ ∀ t, t ≠ t₁ → Y t x = 1 := by
      intro x hx
      obtain ⟨h1, h2⟩ := ReindexRankJordanType.gal_sup_mem hx
      exact ⟨tθ x h1, fun t ht => ef ⟨t, ht⟩ x ⟨h2.1, hmemi Nf ⟨t, ht⟩ h2.2⟩⟩
    have hS := ((hJ p).2.2.2.2.1 M (g • P) (Y t₁) (k t₁) (SymmetricPowerProductSplit.symPowerRep₂ (k t₁) (Y t₁)) hM hQ hpQ
      (SymmetricPowerProductSplit.isRep_mono inf_le_right (hYr t₁)) (SymmetricPowerProductSplit.symPowerRep_isSym _ _ _)).1 hz₁
    have hT := ((hJ p).2.2.2.2.2.1 (k t₁ + 1) (SymmetricPowerProductSplit.mm k t₁) M (g • P) (SymmetricPowerProductSplit.symPowerRep₂ (k t₁) (Y t₁))
      (SymmetricPowerProductSplit.one _) {k t₁ + 1} hM hQ hpQ (SymmetricPowerProductSplit.isRep_mono inf_le_right (SymmetricPowerProductSplit.isRep_symPowerRep₂ (hYr t₁)))
      (SymmetricPowerProductSplit.one_rep _ _) hS (SymmetricPowerProductSplit.one_hasJordanType _ _ _)).1
    have hD : D = (k t₁ + 1) * SymmetricPowerProductSplit.mm k t₁ := by
      have := Fintype.card_congr (SymmetricPowerProductSplit.ee eZ t₁)
      simpa only [Fintype.card_fin] using this
    have hgen : ∀ x ∈ Ine (g • P) ⊓ Gal M ⊓ Gal (Nθ ⊔ ⨆ t, Nf t), (gen Z x).val =
        ReindexRankJordanType.rix (SymmetricPowerProductSplit.ee eZ t₁).symm
          (gen (tn (SymmetricPowerProductSplit.symPowerRep₂ (k t₁) (Y t₁)) (SymmetricPowerProductSplit.one (SymmetricPowerProductSplit.mm k t₁))) x).val := by
      intro x hx
      have e := SymmetricPowerProductSplit.val_eq_reindex_tn_symR_one hZ t₁ hx.1.2 (small x hx).1 (small x hx).2
      rw [ReindexRankJordanType.reindexHom_apply]
      show (Z x).val.map _ = _
      rw [e]
      rfl
    have hJZ := ReindexRankJordanType.hasJordanType_gen (c := 1) _ (by rw [one_mul]; exact hD) (ReindexRankJordanType.rank_reindexHom _) hN2 hgen
      (fun x hx h1 => ReindexRankJordanType.eq_one_of_gen (by rw [hgen x hx, ReindexRankJordanType.gen_eq_one h1, Units.val_one, map_one])) hT
    rw [one_smul] at hJZ
    have hdiv : D / (k t₁ + 1) = SymmetricPowerProductSplit.mm k t₁ := by rw [hD, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    rw [hdiv]
    exact hJZ
  · rw [dif_neg h]
    simp only [not_exists] at h
    choose Nf hNf ef using fun t => ReindexRankJordanType.small_triv (h t)
    have : ∀ t, FiniteDimensional ℚ (Nf t) := hNf
    have hN2 : FiniteDimensional ℚ ((Nθ ⊔ ⨆ t, Nf t : Fld)) := inferInstance
    have hZ1 : ∀ x ∈ Ine (g • P) ⊓ Gal M ⊓ Gal (Nθ ⊔ ⨆ t, Nf t), Z x = 1 := by
      intro x hx
      obtain ⟨h1, h2⟩ := ReindexRankJordanType.gal_sup_mem hx
      apply Units.ext
      ext u v
      rw [hZ x hx.1.2 u v, tθ x h1, Units.val_one, one_mul]
      have e : ∀ t, symMat (k t) (Y t x).val (eZ u t) (eZ v t) = if eZ u t = eZ v t then 1 else 0 := fun t => by
        rw [ef t x ⟨h2.1, hmemi Nf t h2.2⟩, Units.val_one, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one, Matrix.one_apply]
      simp only [e]
      rw [Finset.prod_boole, Units.val_one, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv; simp
      · rw [if_neg huv, if_neg]
        intro h'; exact huv (eZ.injective (funext fun t => h' t (Finset.mem_univ t)))
    refine ⟨fun hz => ?_, fun _ => rfl⟩
    exfalso
    obtain ⟨x, hx, hx1⟩ := hz _ hN2
    exact hx1 (hZ1 x hx)

theorem jordanTypeTensorInduced_holds : JordanTypeTensorInduced := by
  intro hJ p n c _ L M' σ' θ' r W P β hL hM' _ hσ hu hW hWr hr _ hθ hP hpP hβ
  obtain ⟨N, hN, e⟩ := InertiaConjugateTrivial.wTriv hM' hσ hu hW hθ hP hpP
  have hWJ : HasJordanType L P W (Multiset.replicate c 1) :=
    ⟨fun _ => ⟨N, hN, fun g hg => Or.inl (e g hg)⟩, fun _ => rfl⟩
  exact ((hJ p).2.2.2.2.2.1 n c L P r W β hL hP hpP (SymmetricPowerProductSplit.isRep_mono inf_le_right hr)
    (SymmetricPowerProductSplit.isRep_mono inf_le_right hWr) hβ hWJ).1

end DeRhamReciprocity.F.InducedTensorStatements₂

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedFromCosetRepresentatives
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData TensorInducedUnramified

variable {p : ℕ} [Fact p.Prime]

theorem pos_of_existsUnique_coset {c : ℕ} {L M' : Fld} {σ' : Fin c → G} (h : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') : 0 < c := by
  obtain ⟨i, -⟩ := h 1 (one_mem _)
  exact Fin.pos i

theorem uniq_of {c : ℕ} {L M' : Fld} {σ' : Fin c → G} (hm : ∀ i, σ' i ∈ Gal L)
    (hu : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') {g : G} (hg : g ∈ Gal L) {i i' j : Fin c}
    (hi : (σ' i)⁻¹ * g * σ' i' ∈ Gal M') (hj : (σ' i)⁻¹ * g * σ' j ∈ Gal M') : j = i' := by
  obtain ⟨t, -, ht⟩ := hu (g⁻¹ * σ' i) (mul_mem (inv_mem hg) (hm i))
  have e1 : ∀ k, (σ' k)⁻¹ * (g⁻¹ * σ' i) = ((σ' i)⁻¹ * g * σ' k)⁻¹ := fun k => by group
  rw [ht j (by show (σ' j)⁻¹ * (g⁻¹ * σ' i) ∈ Gal M'; rw [e1]; exact inv_mem hj),
    ht i' (by show (σ' i')⁻¹ * (g⁻¹ * σ' i) ∈ Gal M'; rw [e1]; exact inv_mem hi)]

theorem isInd_of {c : ℕ} {L M' : Fld} {σ' : Fin c → G} {θ' : G → (Ol p)ˣ} {W : Rep c (Ol p)}
    (hm : ∀ i, σ' i ∈ Gal L) (hu : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') (hW : TensorProductLifting.IsInd L M' σ' θ' W) :
    RegularReciprocity.IsInd L M' σ' (gen (c1 θ')) (gen W) := by
  refine ⟨⟨hm, hu⟩, LinearEquiv.piCongrRight (fun _ => (LinearEquiv.funUnique (Fin 1) (Ql p) (Ql p)).symm), ?_⟩
  intro g hg0 v i i' hi0
  funext k
  have hg : g ∈ Gal L := hg0
  have hi : (σ' i)⁻¹ * g * σ' i' ∈ Gal M' := hi0
  have hL : ((gen W g).val *ᵥ v) i = algebraMap (Ol p) (Ql p) (θ' ((σ' i)⁻¹ * g * σ' i') : Ol p) * v i' := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i']
    · simp [AutomorphyLiftingStatement.gen, hW g hg i i', hi]
    · intro j _ hj
      have hn : (σ' i)⁻¹ * g * σ' j ∉ Gal M' := fun h => hj (uniq_of hm hu hg hi h)
      simp [AutomorphyLiftingStatement.gen, hW g hg i j, hn]
    · simp
  simp only [LinearEquiv.piCongrRight_apply, LinearEquiv.funUnique_symm_apply]
  rw [hL]
  simp [Matrix.mulVec, dotProduct, AutomorphyLiftingStatement.gen, c1, TensorProductLifting.dg, Subsingleton.elim k 0]

end InducedFromCosetRepresentatives
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace TensorInducedUnramified
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedFromCosetRepresentatives

theorem tensorInducedIrreducibleOfUnramified_holds₂ : TensorInducedIrreducibleOfUnramified := by
  intro hI hB p n c _ L M' σ' θ' a' μ r W hn hL hM' hgal hσ hu hr hur hpc hreg hirr hθ hθu hθp hind hW hnd
  have hc : 0 < c := pos_of_existsUnique_coset hu
  have fL : FiniteDimensional ℚ L := hL.1.fd
  have fM : FiniteDimensional ℚ M' := hM'.1.fd
  have hm : ∀ i, σ' i ∈ Gal L := fun i => (hσ i).1
  have hrM : IsRep (Gal M') r := AutomorphyLiftingStatement.IsRep.mono hr (Gal_anti hgal.1)
  have hT : IsRep (Gal L) (tn r W) := PolarisedDeformation.mt1.isRep_tensor₂ hr hW
  obtain ⟨-, -, -, -, -, -, -, -, hGeoL, hTens⟩ := (hB p n L fL).1 r
  obtain ⟨-, -, -, -, hIrrM, -, -, -, -, -⟩ := (hB p n M' fM).1 r
  obtain ⟨-, -, -, -, -, -, -, -, hStableUnderIsoAndLimits, -⟩ := (hB p 1 M' fM).1 (c1 θ')
  obtain ⟨hRepW, -⟩ := (hB p c L fL).1 W
  obtain ⟨-, -, -, -, hIrrT, -⟩ := (hB p (n * c) L fL).1 (tn r W)
  have stab := ((((hB p n L fL).2.2.2.1 M').1).1 hgal).2
  have geoL : RegularReciprocity.Geo .dR L μ (gen r) := by
    have h := (hGeoL μ).1 ⟨hr, hur, hpc, fun j => (hreg j).2⟩
    exact ⟨h.rep, h.unr, fun P hP hp => ⟨trivial, (h.loc P hP hp).2⟩, h.card⟩
  have geoM : RegularReciprocity.Geo .dR M' (fun j => {a' j}) (gen (c1 θ')) := by
    have h := (hStableUnderIsoAndLimits (fun j => {a' j})).1 ⟨hθ, hθu, hθp, fun j => by simp⟩
    exact ⟨h.rep, h.unr, fun P hP hp => ⟨trivial, (h.loc P hP hp).2⟩, h.card⟩
  let j0 : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom
  have hsum : ∑ i, (fun j => ({a' j} : Multiset ℤ)) (j0.comp (σ' i : Qb →+* Qb)) =
      Finset.univ.val.map fun i => a' (j0.comp (σ' i : Qb →+* Qb)) := by
    rw [Finset.sum_eq_multiset_sum]
    have h := Multiset.sum_map_singleton (Finset.univ.val.map fun i => a' (j0.comp (σ' i : Qb →+* Qb)))
    rw [Multiset.map_map] at h
    exact h
  have hres := hI p n c L M' σ' (gen r) (gen (c1 θ')) (gen W) (gen (tn r W)) μ (fun j => {a' j}) fM hgal.1 stab
    (fun i => (hσ i).2) hn geoL ((hIrrM hn hrM).1 hirr) geoM (hRepW.1 hW) (isInd_of hm hu hind) (hTens c W)
    ⟨j0, by rw [hsum]; exact hnd j0⟩
  exact (hIrrT (Nat.mul_pos hn hc) hT).2 hres

end TensorInducedUnramified
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace TensorInducedUnramified
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData

namespace InducedRepresentationRelation

theorem isInducedInBasis_of_isInd {p c : ℕ} [Fact p.Prime] {L M' : Fld} {σ' : Fin c → G} {θ' : G → (Ol p)ˣ} {W : Rep c (Ol p)}
    (h : TensorProductLifting.IsInd L M' σ' θ' W) : IsInducedInBasis L M' σ' (Equiv.prodUnique (Fin c) (Fin 1)).symm (c1 θ') W := by
  intro g hg s t
  rw [h g hg s t]
  simp [c1, TensorProductLifting.dg]

end InducedRepresentationRelation

theorem tensorInducedPolarisedOfGalois_holds₂ : TensorInducedPolarisedOfGalois := by
  intro hT hP p n c _ ι L M' _ σ' θ' a' χ' e r W hL hM hk hg hm hu hr hi hpr ha hpθ hind hW
  have hWp : IsSymmetricallyPolarised L (AutomorphyLifting.E.hf (n * c) - e) W :=
    (hP p 0 1 c L M' (Fin c) σ' (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) θ' 0 (fun t => Fin.elim0 t)
      (Equiv.ofUnique _ _) (Equiv.prodUnique (Fin c) (Fin 1)).symm (c1 θ') W (AutomorphyLifting.E.hf (n * c) - e) hL hM hg hk
      ⟨hm, hu⟩).2 (InducedRepresentationRelation.isInducedInBasis_of_isInd hind) hW hpθ
  have h := (hT p n c L r r W hL hr hr hW).2.1 e (AutomorphyLifting.E.hf (n * c) - e) hpr hWp
  convert h using 2
  ring

end TensorInducedUnramified
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace TensorInducedIrreduciblePolarised
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData

theorem tensorInducedIrreducibleOfUnramified_holds : TensorInducedUnramified.TensorInducedIrreducibleOfUnramified := TensorInducedUnramified.tensorInducedIrreducibleOfUnramified_holds₂
theorem tensorInducedPolarisedOfGalois_holds : TensorInducedUnramified.TensorInducedPolarisedOfGalois := TensorInducedUnramified.tensorInducedPolarisedOfGalois_holds₂

end TensorInducedIrreduciblePolarised
end DeRhamReciprocity.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedUnramifiedConjugation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights

theorem conj_mem_inertia_smul₄ {P : Ideal Zb} {g : G} (h : G) (hg : g ∈ Ine P) : h⁻¹ * g * h ∈ Ine (h⁻¹ • P) := by
  intro x
  show (h⁻¹ * g * h) • x - x ∈ h⁻¹ • P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, smul_smul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul, mul_smul]
  exact hg (h • x)

theorem off_smul₂ {B : Finset ℕ} {P : Ideal Zb} (h : G) (o : Off B P) : Off B (h • P) := by
  intro q hq pq hm
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hm
  have e : h⁻¹ • (q : Zb) = q := map_natCast (MulSemiringAction.toRingHom G Zb h⁻¹) q
  exact o q hq pq (e ▸ hm)

theorem isMaximal_gal_smul {P : Ideal Zb} (h : G) (hP : P.IsMaximal) : (h • P).IsMaximal := by
  have := hP
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem one_c1 {p : ℕ} [Fact p.Prime] {θ : G → (Ol p)ˣ} {g : G} (h : c1 θ g = 1) : (θ g : Ol p) = 1 := by
  have := congrArg (fun u : GL (Fin 1) (Ol p) => u.val 0 0) h
  simpa [TensorProductLifting.dg] using this


theorem unr_W {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
    (d : St4 ι K Y e μ r b) (W : Rep (2 * Nat.factorial n) (Ol p)) (hI : TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W) :
    AutomorphyLifting.UnrAe d.L W := by
  have := d.nM'
  obtain ⟨B1, h1⟩ := d.aut'.att.2
  obtain ⟨B2, h2⟩ := SolubleTowers.FrobeniusMatching.unram d.M' inferInstance
  refine ⟨B1 ∪ B2, fun P hP o g hg => ?_⟩
  have hgI : g ∈ Ine P := (Subgroup.mem_inf.1 hg).1
  have hgL : g ∈ Gal d.L := (Subgroup.mem_inf.1 hg).2
  have key : ∀ i, (d.σ' i)⁻¹ * g * d.σ' i ∈ Ine ((d.σ' i)⁻¹ • P) ⊓ Gal d.M' := fun i => by
    have hm := isMaximal_gal_smul (d.σ' i)⁻¹ hP
    have oi := off_smul₂ (d.σ' i)⁻¹ o
    have hI' := conj_mem_inertia_smul₄ (d.σ' i) hgI
    exact Subgroup.mem_inf.2 ⟨hI', h2 _ hm (fun q hq => oi q (Finset.mem_union_right _ hq)) hI'⟩
  have hθ : ∀ i, (d.θ' ((d.σ' i)⁻¹ * g * d.σ' i) : Ol p) = 1 := fun i => by
    have hm := isMaximal_gal_smul (d.σ' i)⁻¹ hP
    have oi := off_smul₂ (d.σ' i)⁻¹ o
    exact one_c1 ((h1 _ hm (fun q hq => oi q (Finset.mem_union_left _ hq))).2.1 _ (key i))
  have off : ∀ i j, (d.σ' i)⁻¹ * g * d.σ' j ∈ Gal d.M' → i = j := fun i j h => by
    have hj : d.σ' j ∈ Gal d.L := (d.mem' j).1
    obtain ⟨i0, -, hu⟩ := d.reps' (g * d.σ' j) (mul_mem hgL hj)
    have a1 : (d.σ' i)⁻¹ * (g * d.σ' j) ∈ Gal d.M' := by rw [← mul_assoc]; exact h
    have a2 : (d.σ' j)⁻¹ * (g * d.σ' j) ∈ Gal d.M' := by
      rw [← mul_assoc]; exact (Subgroup.mem_inf.1 (key j)).2
    exact (hu i a1).trans (hu j a2).symm
  ext i j
  rw [hI g hgL i j, Units.val_one, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos (Subgroup.mem_inf.1 (key i)).2, if_pos rfl, hθ i]
  · rw [if_neg (fun h => hij (off i j h)), if_neg hij]

theorem xw_of (h : XWp) : InducedUnramifiedPotCrystalline := fun hH p n _ ι K Y e μ r b d W hn hI hW =>
  ⟨unr_W d W hI, h hH p n ι K Y e μ r b d W hn hI hW⟩

end InducedUnramifiedConjugation
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockMonodromySupport
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
variable {p n : ℕ} [Fact p.Prime]

def labelPredictedJordanType {s : ℕ} (Q : Ideal Zb) (U : Fin s → Set (Ideal Zb)) (D : ℕ) : Multiset ℕ :=
  if h : ∃ t, Q ∈ U t then (D / ((Classical.choose h).val + 2)) • {(Classical.choose h).val + 2}
  else Multiset.replicate D 1

variable (p) in
structure Good (K Y N₀ : Fld) (r : Rep n (Ol p)) (an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ) (B₀ : Finset ℕ)
    (U : Fin (n - 1) → Set (Ideal Zb)) (L M : Fld) (σ : Fin (2 * n) → G) : Prop where
  fdL : Fd L
  fdM : Fd M
  extL : Ext K L Y
  extM : Ext K M Y
  bf : AutomorphyLifting.IsDefiniteUnitaryBaseField p 4 M
  go : GalOver L M
  galoisOverRealSubfield₂ : GalOver (kp L) M
  hinf : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M
  irr : IsIrreducibleOnCyclotomicTower M r
  atp : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M ⊓ Gal N₀
  spl : ∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M
  dv : ∀ t, IsSplitPlaceSetAwayFromEll p M (U t)
  weightsAdmissible : ∀ t, AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an t j, bn t j})
  jt : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType L P r β ∧
    (2 * Nat.factorial n) • β = ∑ i, labelPredictedJordanType ((σ i)⁻¹ • P) U (Nat.factorial n)

def ExistsFirstFieldsWithLabels : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K Y N₀ : Fld) (r : Rep n (Ol p))
  (an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → FiniteDimensional ℚ N₀ →
  IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r →
  (∀ t, an t ≠ bn t ∧ (∀ j, an t j + bn t j = 1) ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights K 1 (fun j => {an t j, bn t j})) →
  ∃ (L₀ M₀ Yv : Fld) (_ : NumberField L₀) (_ : NumberField M₀) (σ₀ : Fin (2 * n) → G) (B₀ : Finset ℕ)
    (U : Fin (n - 1) → Set (Ideal Zb)),
    Fd L₀ ∧ L₀ ≤ M₀ ∧ IsCosetRepresentativeSystem L₀ M₀ σ₀ ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L₀ P) ∧ p ∉ B₀ ∧ IsAvoidField L₀ Yv ∧ (∀ t, ∀ P ∈ U t, ¬ Off B₀ P) ∧
    (∀ t t', t ≠ t' → Disjoint (U t) (U t')) ∧
    ∀ (L M : Fld) (σ : Fin (2 * n) → G), Ext L₀ L Yv → M = M₀ ⊔ L → IsCosetRepresentativeSystem L M σ → (∀ i, (σ₀ i)⁻¹ * σ i ∈ Gal M₀) →
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc L₀ P ≤ Gal L) →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P) → Good p K Y N₀ r an bn B₀ U L M σ

def BlockMonodromyNonzeroIff : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (B₀ : Finset ℕ)
  (U : Set (Ideal Zb)) (a b : (Qb →+* Ql p) → ℤ) (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), Fd M →
  Blk ι M B₀ U 1 a b Y π → ∀ (P : Ideal Zb) (g : G), P.IsMaximal → (p : Zb) ∉ P → (InertiaImageInfinite M (g • P) Y ↔ g • P ∈ U)

end DeRhamReciprocity.F.BlockMonodromySupport
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.FirstFieldsAndLabels
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockMonodromySupport

variable (p) in
structure FirstFieldsProperties {n : ℕ} [Fact p.Prime] (K Y N₀ : Fld) (r : Rep n (Ol p)) (L₀ Mp Yv : Fld) (σ₀ : Fin (2 * n) → G)
    (B₀ : Finset ℕ) : Prop where
  nfL : NumberField L₀
  nfM : NumberField ↥(L₀ ⊔ Mp)
  fd : Fd L₀
  twr : FieldTower₃ L₀ (L₀ ⊔ Mp)
  tr : TR Mp
  gal : GalOver (kp L₀) Mp
  cosetRepresentatives : IsCosetRepresentativeSystem L₀ (L₀ ⊔ Mp) σ₀
  p0 : p ∉ B₀
  av : IsAvoidField L₀ Yv
  yle : Y ≤ Yv
  mle : L₀ ⊔ Mp ≤ Yv
  ext : Ext K L₀ Y
  extM : Ext K (L₀ ⊔ Mp) Y
  bf : AutomorphyLifting.IsDefiniteUnitaryBaseField p 4 (L₀ ⊔ Mp)
  hinf : ∀ g ∈ Gal L₀, ∃ h ∈ CyclotomicTowerGalois p L₀, h⁻¹ * g ∈ Gal (L₀ ⊔ Mp)
  irr : IsIrreducibleOnCyclotomicTower (L₀ ⊔ Mp) r
  atp : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L₀ P ∧ loc L₀ P ≤ Gal (L₀ ⊔ Mp) ⊓ Gal N₀
  spl : ∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L₀ P ∧ loc L₀ P ≤ Gal (L₀ ⊔ Mp)
  ur : ∀ P : Ideal Zb, P.IsMaximal → Off B₀ P → (p : Zb) ∉ P → Unram K P r
  frattiniJointImage : ∀ L : Fld, L₀ ≤ L → FiniteDimensional ℚ L → LinearlyDisjointFromGalois L₀ L Yv → ∀ g ∈ Gal L₀,
    ∃ h ∈ Gal L, eps p h = eps p g ∧ h⁻¹ * g ∈ Gal (L₀ ⊔ Mp) ∧ r h = r g

def FdSup : Prop := ∀ L F : Fld, Fd L → TR F → Fd (L ⊔ F)

def ExistsFirstFields : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K Y N₀ : Fld) (r : Rep n (Ol p)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y →
  FiniteDimensional ℚ N₀ → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsIrreducibleOnCyclotomicTower K r →
  ∃ (L₀ Mp Yv : Fld) (σ₀ : Fin (2 * n) → G) (B₀ : Finset ℕ), FirstFieldsProperties p K Y N₀ r L₀ Mp Yv σ₀ B₀

def ExistsPlaceLabels : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K Y N₀ : Fld) (r : Rep n (Ol p)) (L₀ Mp Yv : Fld)
  (σ₀ : Fin (2 * n) → G) (B₀ : Finset ℕ), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → ConjugateMonodromyAgrees K r →
  FirstFieldsProperties p K Y N₀ r L₀ Mp Yv σ₀ B₀ →
  ∃ U : Fin (n - 1) → Set (Ideal Zb), (∀ t, ∀ P ∈ U t, ¬ Off B₀ P) ∧ (∀ t t', t ≠ t' → Disjoint (U t) (U t')) ∧
    (∀ t, IsSplitPlaceSetAwayFromEll p (L₀ ⊔ Mp) (U t)) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType L₀ P r β ∧
      (2 * Nat.factorial n) • β = ∑ i, labelPredictedJordanType ((σ₀ i)⁻¹ • P) U (Nat.factorial n)

end DeRhamReciprocity.F.FirstFieldsAndLabels
end
end
section

namespace DeRhamReciprocity.F.BlockMonodromySupport

def BlockMonodromyOfLocalGlobal : Prop := DeRhamReciprocity.F.LocY → BlockMonodromyNonzeroIff

end DeRhamReciprocity.F.BlockMonodromySupport
end
