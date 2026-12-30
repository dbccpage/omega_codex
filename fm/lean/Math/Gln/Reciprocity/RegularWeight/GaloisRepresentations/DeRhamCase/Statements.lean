import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.EllipticMonodromy
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.ShapeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.IntegralCharacterWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedPotentiallyCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
variable {p n : ℕ} [Fact p.Prime]

def curveFirstExponents {s : ℕ} (n : ℕ) (k : Fin s → ℕ) : Fin (s + 1) → ℕ := Fin.cons (n - 1) k
structure LabelledPlacesWithP {c s : ℕ} (r : Rep n (Ol p)) (M₀ L M : Fld) (σ : Fin c → G) (B₀ : Finset ℕ) (k : Fin s → ℕ)
    (Ub : Fin (s + 1) → Set (Ideal Zb)) (Uw : Fin s → Set (Ideal Zb)) : Prop where
  bf : AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M₀
  mu : ContainsTwoPRootsOfUnity p M₀
  le : M₀ ≤ M
  odd : ∃ t, ¬ 2 ∣ k t
  plE : IsStableFinitePlaceSet M₀ (Ub 0)
  spb : ∀ t : Fin s, Spec p M₀ M B₀ (Ub t.succ)
  spw : ∀ t, Spec p M₀ M B₀ (Uw t)
  sepE : ∀ i i', i ≠ i' → ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ (σ i)⁻¹ • P ∈ Ub 0 ∧ (σ i')⁻¹ • P ∉ Ub 0
  separated_block : ∀ t : Fin s, ∀ P ∈ Ub t.succ, (p : Zb) ∈ P → ∀ i i', i ≠ i' →
    ∃ Q : Ideal Zb, Q.IsMaximal ∧ (σ i)⁻¹ • Q ∈ Ub t.succ ∧ (σ i')⁻¹ • Q ∉ Ub t.succ
  separationOverP : ∀ t, ∀ P ∈ Uw t, (p : Zb) ∈ P → ∀ i i', i ≠ i' →
    ∃ Q : Ideal Zb, Q.IsMaximal ∧ (σ i)⁻¹ • Q ∈ Uw t ∧ (σ i')⁻¹ • Q ∉ Uw t
  tc : ∀ P : Ideal Zb, P.IsMaximal → ∀ x, HasMonodromyCharacter L P r x →
    ∑ i, multisetSumset x (wz Uw k ((σ i)⁻¹ • P)) = ∑ i, wz Ub (curveFirstExponents n k) ((σ i)⁻¹ • P)
def DeRhamFieldsAndLabels : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K Y : Fld) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), 1 < n → Fd K →
  ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → DrW K μ r →
  ∃ (c s : ℕ) (L M : Fld) (σ : Fin c → G) (B₀ : Finset ℕ) (k : Fin s → ℕ) (Ub : Fin (s + 1) → Set (Ideal Zb))
    (Uw : Fin s → Set (Ideal Zb)), 1 < c ∧ Ext K L Y ∧ Ext K M Y ∧ SplitFieldPair p L M σ B₀ ∧ LabelledPlacesWithP r M L M σ B₀ k Ub Uw
structure DeRhamFrameParameters (p n : ℕ) [Fact p.Prime] where
  c : ℕ
  s : ℕ
  M₀ : Fld
  B₀ : Finset ℕ
  k : Fin s → ℕ
  Ub : Fin (s + 1) → Set (Ideal Zb)
  Uw : Fin s → Set (Ideal Zb)
  ab : Fin (s + 1) → ℤ
  bb : Fin (s + 1) → ℤ
  Yb : Fin (s + 1) → Rep 2 (Ol p)
  bu : (Qb →+* Ql p) → ℤ
  bg : (Qb →+* Ql p) → ℤ
  bd : (Qb →+* Ql p) → ℤ
  t : ℕ
  θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ
def DeRhamFrameParameters.rk (D : DeRhamFrameParameters p n) : ℕ := n * ∏ t, (D.k t + 1)
structure Frame (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n) (L M₁ M : Fld) [NumberField M₁] [NumberField M]
    (σ₁ : Fin D.c → G) (σ₂ : Fin (2 * (D.c * D.rk)) → G) : Prop where
  c1 : 1 < D.c
  extL : Ext K L Y
  extM : Ext K M Y
  fl1 : SplitFieldPair p L M₁ σ₁ D.B₀
  le : M₁ ≤ M
  cosetRepresentatives : IsCosetRepresentativeSystem M₁ M σ₂
  fl2 : SplitFieldPair p L M (prG σ₁ σ₂) D.B₀
  lab : LabelledPlacesWithP r D.M₀ L M₁ σ₁ D.B₀ D.k D.Ub D.Uw
  blk : ∀ t, D.ab t ≠ D.bb t ∧ ∃ π, RankTwoBlockWithMonodromy ι M₁ (D.Ub t) (D.ab t) (D.bb t) (D.Yb t) π
  sep : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M₁ (cjR (σ₁ i) (D.Yb t)) (cjR (σ₁ i') (D.Yb t'))
  wts : BasicCharacterWeights L M₁ M σ₁ σ₂ (D.c * D.rk) D.bu D.bg D.bd
  residuallyTrivialCharacters₂ : ResiduallyTrivialCharacters ι M (D.c * D.rk) D.bu D.bg D.bd D.t D.θ
  nod : ∀ j : Qb →+* Ql p, (symPowerProductWeights₂ (fun _ => 0) (fun t _ => D.ab t) (fun t _ => D.bb t) (curveFirstExponents n D.k) j).Nodup
structure In : Prop where
  old : DeRhamReciprocity.N.In
  locS : SemistableCompatibility.T.SemistableLocalLaws
  jordanTypeAtP : JTp
  drL : DrL
  dens : IndependenceByHodgeTateWeights
  blkEx : BlkEx
  ell : SemistableCompatibility.I.T.EllipticBlockGeneral
  sepP : SemistableCompatibility.T.SeparationByMonodromyOrWeightGap
  chrS : ExistsFieldWeightsCharacters
  core : RepeatedBlockFillerCore
  stG : StG
  pts : PairWithGivenInitialRep
  preS : DeRhamFieldsAndLabels
def RepresentativesMovedUp {c c₂ : ℕ} (M₁ M : Fld) (σ₁ σ₁' : Fin c → G) (σ₂ σ₂' : Fin c₂ → G) : Prop :=
  (∀ i, (σ₁ i)⁻¹ * σ₁' i ∈ Gal M₁) ∧ ∀ x, (prG σ₁ σ₂ x)⁻¹ * prG σ₁' σ₂' x ∈ Gal M
def FrUp : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n) (L M₁ M : Fld)
  [NumberField M₁] [NumberField M] σ₁ σ₂, IsRep (Gal K) r → FiniteDimensional ℚ Y → Frame ι K Y r D L M₁ M σ₁ σ₂ →
  ∃ Z : Fld, IsAvoidField L Z ∧ Y ≤ Z ∧ M ≤ Z ∧ ∀ (Y' L' : Fld) [NumberField (M₁ ⊔ L' : Fld)] [NumberField (M ⊔ L' : Fld)],
  Z ≤ Y' → Ext L L' Y' → ∃ σ₁' σ₂', RepresentativesMovedUp M₁ M σ₁ σ₁' σ₂ σ₂' ∧ Frame ι K Y r D L' (M₁ ⊔ L') (M ⊔ L') σ₁' σ₂'
def FrEx : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), 1 < n → Fd K →
  ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → DrW K μ r →
  ∃ (D : DeRhamFrameParameters p n) (L M₁ M : Fld) (_ : NumberField M₁) (_ : NumberField M) (σ₁ : Fin D.c → G)
    (σ₂ : Fin (2 * (D.c * D.rk)) → G), Frame ι K Y r D L M₁ M σ₁ σ₂
structure DeRhamPolarisedFactor {d : ℕ} (ι : Ql p ≃+* ℂ) (M₁ M : Fld) [NumberField M₁] (X : Rep d (Ol p)) (u : ℤ) (ν : Multiset ℤ)
    (x : Ideal Zb → Multiset ℤ) (κ : ℤ) {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p)) : Prop where
  aut : ∃ α : Cusp M₁ (Fin d), Aut M₁ ι u (fun _ => ν) X α
  dr : DrW M₁ (fun _ => ν) X
  str : IsStronglyCyclotomicIrreducible M₁ X
  gap : Gap (p := p) κ fun _ => ν
  jw : ∀ Q : Ideal Zb, Q.IsMaximal → HasMonodromyCharacter M₁ Q X (x Q)
  free : ∀ l, TensorPreservesIrreducible M X (τ l)
def DeRhamAuxiliaryInduction : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n) (L M₁ M : Fld)
  [NumberField M₁] [NumberField M] σ₁ σ₂ (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)),
  IsRep (Gal K) r → FiniteDimensional ℚ Y → Frame ι K Y r D L M₁ M σ₁ σ₂ → IsAvoidField L Y' →
  (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l) ∧ ∃ ν, DrW M ν (τ l)) →
  ∃ (L' : Fld) (_ : NumberField (M₁ ⊔ L' : Fld)) (_ : NumberField (M ⊔ L' : Fld)) (σ₁' : Fin D.c → G)
    (σ₂' : Fin (2 * (D.c * D.rk)) → G) (d : ℕ) (X : Rep d (Ol p)) (u : ℤ) (ν : Multiset ℤ),
    Ext L L' Y' ∧ RepresentativesMovedUp M₁ M σ₁ σ₁' σ₂ σ₂' ∧ Frame ι K Y r D L' (M₁ ⊔ L') (M ⊔ L') σ₁' σ₂' ∧ d = ∏ t, (D.k t + 1) ∧
    DeRhamPolarisedFactor ι (M₁ ⊔ L') (M ⊔ L') X u ν (wz D.Uw D.k) κ τ
structure IsDeRhamAutomorphicFiller {a : ℕ} (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (M : Fld) [NumberField M] {I : Type} [Fintype I]
    (σ : I → G) (A : Rep a (Ol p)) (u w : ℤ) (ν : HodgeTateWeightFamily p) : Prop where
  pos : 0 < a
  aut : ∃ α : Cusp M (Fin a), Aut M ι u ν A α
  dr : DrW M ν A
  str : IsStronglyCyclotomicIrreducible M A
  fr : TensorPreservesIrreducible M A r
  sw : ConjugateWeightSumEq ι n μ w
  beta : ∃ β : W0.C M, RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {β} (w + u) (gen (tn r A)) ∧ RegularReciprocity.World.Alg (W := W0) {β} (w + u) ∧
    RegularReciprocity.World.Reg (W := W0) {β} ∧
    ∀ j : Qb →+* Ql p, ∑ i, W0.inf β ((ι.toRingHom.comp j).comp (σ i : Qb →+* Qb)) =
      (∑ i, multisetSumset (μ j) (ν (j.comp (σ i : Qb →+* Qb)))).map fun m : ℤ => ((w + u : ℤ) : ℂ) / 2 - m
structure DeRhamRepHypotheses (K Y : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) : Prop where
  one : 1 < n
  fd : Fd K
  fin : FiniteDimensional ℚ Y
  rep : IsRep (Gal K) r
  unr : AutomorphyLifting.UnrAe K r
  dr : DrW K μ r
  reg : DworkFamily.IsRegularHodgeTate n μ
  inv : ∀ j, ∀ g ∈ Gal K, μ (j.comp (g : Qb →+* Qb)) = μ j
  irr : ∀ N : Fld, K ≤ N → FiniteDimensional ℚ N → LinearlyDisjointFromGalois K N Y → IsIrreducibleOnCyclotomicTower N r
def One : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n)
  (L M₁ M : Fld) [NumberField M₁] [NumberField M] σ₁ σ₂ (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ)
  (τ : ∀ l, Rep (e l) (Ol p)), DeRhamRepHypotheses K Y μ r → Frame ι K Y r D L M₁ M σ₁ σ₂ → IsAvoidField L Y' →
  (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l) ∧ ∃ ν, DrW M ν (τ l)) →
  ∃ (L' : Fld) (_ : NumberField (M₁ ⊔ L' : Fld)) (_ : NumberField (M ⊔ L' : Fld)) (σ₁' : Fin D.c → G)
    (σ₂' : Fin (2 * (D.c * D.rk)) → G) (a : ℕ) (A : Rep a (Ol p)) (u w : ℤ) (ν : HodgeTateWeightFamily p),
    Ext L L' Y' ∧ RepresentativesMovedUp M₁ M σ₁ σ₁' σ₂ σ₂' ∧ Frame ι K Y r D L' (M₁ ⊔ L') (M ⊔ L') σ₁' σ₂' ∧
    IsDeRhamAutomorphicFiller ι r μ (M ⊔ L') (prG σ₁' σ₂') A u w ν ∧ Gap κ ν ∧ ∀ l, TensorPreservesIrreducible (M ⊔ L') A (τ l)
def DeRhamPotentialAutomorphy₂ : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K →
  IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → DrW K μ r → DworkFamily.IsRegularHodgeTate n μ →
  (∀ j, ∀ g ∈ Gal K, μ (j.comp (g : Qb →+* Qb)) = μ j) → IsIrreducibleOnCyclotomicTower K r →
  ∃ (L : Fld) (e : ℤ) (s : W0.C L), Ext K L Y ∧ AutW SemistableCompatibility.locSt False L ι e μ r s
def FrUpOf : Prop := In → FrUp
def FrExOf : Prop := In → FrEx
def XLoopOf : Prop := In → FrUp → DeRhamAuxiliaryInduction
def OneOf : Prop := In → FrUp → DeRhamAuxiliaryInduction → One
def PotentialAutomorphyOf : Prop := In → FrUp → FrEx → One → DeRhamPotentialAutomorphy₂
def DeRhamAutomorphyImplication : Prop := SharedTransferHypotheses → FdUp → DeRhamPotentialAutomorphy₂ → W0.PotentialAutomorphyAll .dR
theorem potentialAutomorphy_deRham_of (i : In) (f : FdUp) (h0 : FrUpOf) (h1 : FrExOf) (h2 : XLoopOf) (h3 : OneOf) (h4 : PotentialAutomorphyOf) (h5 : DeRhamAutomorphyImplication) :
    W0.PotentialAutomorphyAll .dR :=
  h5 i.old.sharedTransfer f (h4 i (h0 i) (h1 i) (h3 i (h0 i) (h2 i (h0 i))))
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (WeightsSeparateCycles)
namespace DeRhamFieldsAndCharacters

def CharacterFieldConditions (p : ℕ) [Fact p.Prime] {c m : ℕ} (L M₁ Y : Fld) (σ₁ : Fin c → G) (B₀ : Finset ℕ) (L' M : Fld) (σ₁' : Fin c → G)
    (σ₂ : Fin (2 * m) → G) : Prop :=
  Ext L L' Y ∧ Ext M₁ M Y ∧ (∀ i, (σ₁ i)⁻¹ * σ₁' i ∈ Gal M₁) ∧ M₁ ⊔ L' ≤ M ∧
    SplitFieldPair p L' (M₁ ⊔ L') σ₁' B₀ ∧ IsCosetRepresentativeSystem (M₁ ⊔ L') M σ₂ ∧ SplitFieldPair p L' M (prG σ₁' σ₂) B₀

def ExistsFieldsAndWeights₂ : Prop := CharacterPowerConstruction.Hyp → ∀ (p c m : ℕ) [Fact p.Prime] (L M₁ Y : Fld) (σ₁ : Fin c → G) (B₀ : Finset ℕ), 0 < m →
  SplitFieldPair p L M₁ σ₁ B₀ → IsAvoidField L Y → M₁ ≤ Y →
  ∃ (L₀ M₀ : Fld) (_ : NumberField M₀) (σa : Fin c → G) (σb : Fin (2 * m) → G) (bu bg bd : (Qb →+* Ql p) → ℤ),
    CharacterFieldConditions p L M₁ Y σ₁ B₀ L₀ M₀ σa σb ∧ BasicCharacterWeights L₀ (M₁ ⊔ L₀) M₀ σa σb m bu bg bd

def FUp : Prop := CharacterPowerConstruction.Hyp → ∀ (p c m : ℕ) [Fact p.Prime] (L M₁ Y : Fld) (σ₁ : Fin c → G) (B₀ : Finset ℕ)
  (L₀ M₀ : Fld) (σa : Fin c → G) (σb : Fin (2 * m) → G) (N : Fld), 0 < m → SplitFieldPair p L M₁ σ₁ B₀ → IsAvoidField L Y → M₁ ≤ Y →
  CharacterFieldConditions p L M₁ Y σ₁ B₀ L₀ M₀ σa σb → FiniteDimensional ℚ N →
  ∃ (L' M : Fld) (_ : NumberField M) (σ₁' : Fin c → G) (σ₂ : Fin (2 * m) → G), CharacterFieldConditions p L M₁ Y σ₁ B₀ L' M σ₁' σ₂ ∧
    L₀ ≤ L' ∧ M = M₀ ⊔ L' ∧ FieldTower₃ M₀ M ∧ (∀ x, (prG σa σb x)⁻¹ * prG σ₁' σ₂ x ∈ Gal M₀) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc M P ≤ Gal N

def WtUp : Prop := ∀ (p c m : ℕ) [Fact p.Prime] (L₀ L' M₁ M₀ M : Fld) (σa σ₁' : Fin c → G) (σb σ₂ : Fin (2 * m) → G)
  (bu bg bd : (Qb →+* Ql p) → ℤ), Fd M₀ → Fd M → L₀ ≤ L' → M = M₀ ⊔ L' →
  (∀ x, (prG σa σb x)⁻¹ * prG σ₁' σ₂ x ∈ Gal M₀) →
  BasicCharacterWeights L₀ (M₁ ⊔ L₀) M₀ σa σb m bu bg bd → BasicCharacterWeights L' (M₁ ⊔ L') M σ₁' σ₂ m bu bg bd

def CharactersOverTowersExist : Prop := CharacterPowerConstruction.Hyp → ∀ (p m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M₀ : Fld) [NumberField M₀]
  (bu bg bd : (Qb →+* Ql p) → ℤ), Fd M₀ → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl M₀ P) →
  AutomorphyLifting.X.IsConjugateSymmetricWeights M₀ 0 (fun j => {bu j}) → AutomorphyLifting.X.IsConjugateSymmetricWeights M₀ 0 (fun j => {bg j}) → AutomorphyLifting.X.IsConjugateSymmetricWeights M₀ 0 (fun j => {bd j}) →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (M : Fld) [NumberField M], FieldTower₃ M₀ M → Fd M →
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc M P ≤ Gal N) → ∃ (t : ℕ) (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ), ResiduallyTrivialCharacters ι M m bu bg bd t θ

end DeRhamFieldsAndCharacters
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (WeightsSeparateCycles)
namespace DeRhamFieldsAndCharacters
namespace CharacterSystemAssembly

theorem existsFieldWeightsCharacters_of_ascent (H : CharacterPowerConstruction.Hyp) (hW : ExistsFieldsAndWeights₂) (hU : FUp) (hWt : WtUp) (hC : CharactersOverTowersExist) : ExistsFieldWeightsCharacters := by
  intro p c m _ ι L M₁ Y σ₁ B₀ hm hF hav hMY
  obtain ⟨L₀, M₀, nf₀, σa, σb, bu, bg, bd, cl, wt⟩ := hW H p c m L M₁ Y σ₁ B₀ hm hF hav hMY
  have := nf₀
  have hF0 := cl.2.2.2.2.2.2
  have spl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl M₀ P := fun P hP hp =>
    PolarisedDeformation.hu.spl_mono hF0.fdL hF0.fdM (PolarisedDeformation.hu.le_of_fieldTower₂ hF0.twr) (hF0.spl P hP (Or.inr hp)).1
  obtain ⟨N, fN, hN⟩ := hC H p m ι M₀ bu bg bd hF0.fdM spl wt.wu wt.wg wt.wd
  obtain ⟨L', M, nf, σ₁', σ₂, cl', le', eM, tw, hx, hloc⟩ :=
    hU H p c m L M₁ Y σ₁ B₀ L₀ M₀ σa σb N hm hF hav hMY cl fN
  have := nf
  have hF' := cl'.2.2.2.2.2.2
  have wt' := hWt p c m L₀ L' M₁ M₀ M σa σ₁' σb σ₂ bu bg bd hF0.fdM hF'.fdM le' eM hx wt
  obtain ⟨t, θ, hθ⟩ := hN M tw hF'.fdM hloc
  exact ⟨L', M, nf, σ₁', σ₂, bu, bg, bd, t, θ, cl'.1, cl'.2.1, cl'.2.2.1, cl'.2.2.2.1, cl'.2.2.2.2.1,
    cl'.2.2.2.2.2.1, hF', wt', hθ⟩

end CharacterSystemAssembly
end DeRhamFieldsAndCharacters
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (WeightsSeparateCycles)
namespace DeRhamFieldsAndCharacters
namespace WeightDataFieldExtension

variable {p : ℕ} [Fact p.Prime]

theorem comp_mul' (j : Qb →+* Ql p) (g h : G) :
    (j.comp (g : Qb →+* Qb)).comp (h : Qb →+* Qb) = j.comp ((g * h : G) : Qb →+* Qb) := by
  ext x; rfl

theorem comp_eq_of_wOk_of_inv_mul_mem {M₀ : Fld} {f : ℤ} {b : (Qb →+* Ql p) → ℤ} (h : AutomorphyLifting.X.IsConjugateSymmetricWeights M₀ f (fun j => {b j})) {a a' : G}
    (hx : a⁻¹ * a' ∈ Gal M₀) (j : Qb →+* Ql p) : b (j.comp (a' : Qb →+* Qb)) = b (j.comp (a : Qb →+* Qb)) := by
  have e : j.comp (a' : Qb →+* Qb) = (j.comp (a : Qb →+* Qb)).comp ((a⁻¹ * a' : G) : Qb →+* Qb) := by
    rw [comp_mul', mul_inv_cancel_left]
  rw [e]
  exact Multiset.singleton_inj.mp ((h (j.comp (a : Qb →+* Qb))).1 _ hx)

theorem sep_up {o : ℕ} {L₀ L' M₁ M₀ M : Fld} (a : (Qb →+* Ql p) → ℤ) (le : L₀ ≤ L') (eM : M = M₀ ⊔ L')
    (h : WeightsSeparateCycles L₀ (M₁ ⊔ L₀) M₀ o a) : WeightsSeparateCycles L' (M₁ ⊔ L') M o a := by
  intro g hg s hs s' hs' hss hn
  refine h g (Gal_anti le hg) s (Gal_anti le hs) s' (Gal_anti le hs') (Gal_anti (sup_le_sup_left le M₁) hss)
    fun t ht => hn t ?_
  rw [eM, PolarisedDeformation.hu.gal_sup]
  exact ⟨ht, (Gal L').mul_mem ((Gal L').inv_mem ((Gal L').mul_mem ((Gal L').pow_mem hg t) hs)) hs'⟩

theorem wtUp_holds : WtUp := by
  intro p c m _ L₀ L' M₁ M₀ M σa σ₁' σb σ₂ bu bg bd f0 f1 le eM hx wt
  have le0 : M₀ ≤ M := eM ▸ le_sup_left
  have ku : ∀ (j : Qb →+* Ql p) x, bu (j.comp (prG σ₁' σ₂ x : Qb →+* Qb)) = bu (j.comp (prG σa σb x : Qb →+* Qb)) :=
    fun j x => comp_eq_of_wOk_of_inv_mul_mem wt.wu (hx x) j
  have kg : ∀ (j : Qb →+* Ql p) x, bg (j.comp (prG σ₁' σ₂ x : Qb →+* Qb)) = bg (j.comp (prG σa σb x : Qb →+* Qb)) :=
    fun j x => comp_eq_of_wOk_of_inv_mul_mem wt.wg (hx x) j
  have kd : ∀ (j : Qb →+* Ql p) x, bd (j.comp (prG σ₁' σ₂ x : Qb →+* Qb)) = bd (j.comp (prG σa σb x : Qb →+* Qb)) :=
    fun j x => comp_eq_of_wOk_of_inv_mul_mem wt.wd (hx x) j
  refine ⟨AutomorphyLifting.X.FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le wt.wu f0 f1 le0, AutomorphyLifting.X.FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le wt.wg f0 f1 le0, AutomorphyLifting.X.FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le wt.wd f0 f1 le0,
    fun P hP hp => ?_, fun a b e hb he => sep_up _ le eM (wt.sep a b e hb he)⟩
  obtain ⟨u, hu, h1, j₁, j₂, hj₁, hj₂, h2⟩ := wt.loc P hP hp
  refine ⟨u, hu, fun j hj i => ?_, j₁, j₂, hj₁, hj₂, fun x => ?_⟩
  · obtain ⟨a1, a2⟩ := h1 j hj i
    simp only [ku, kg, kd]
    exact ⟨a1, a2⟩
  · rw [kd, kd]; exact h2 x

end WeightDataFieldExtension
end DeRhamFieldsAndCharacters
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (WeightsSeparateCycles)
namespace DeRhamFieldsAndCharacters
namespace CharacterProductAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem tw_c1_mul (θ₁ θ₂ : G → (Ol p)ˣ) : TensorProductLifting.tw (c1 θ₁) θ₂ = c1 (fun h => θ₁ h * θ₂ h) := by
  funext g
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [TensorProductLifting.tw, c1, TensorProductLifting.dg, mul_comm]

theorem red_one (θ₁ θ₂ : G → (Ol p)ˣ) (g : G) (h₁ : red (c1 θ₁) g = 1) (h₂ : red (c1 θ₂) g = 1) :
    red (c1 (fun h => θ₁ h * θ₂ h)) g = 1 := by
  rw [← tw_c1_mul]
  have e : red (TensorProductLifting.tw (c1 θ₁) θ₂) g = red (c1 θ₂) g * red (c1 θ₁) g := by
    simp only [AutomorphyLiftingStatement.red, TensorProductLifting.tw, map_mul]
  rw [e, h₁, h₂, mul_one]

theorem autPowE (H : CharacterPowerConstruction.Hyp) (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ)
    (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp K (Fin 1)) (hK : Fd K)
    (hA : Aut K ι e (fun j => {a j}) (c1 θ) χ) (hS : IsSphericalOverP p χ) (m : ℕ) :
    ∃ χ' : Cusp K (Fin 1), Aut K ι ((m : ℤ) * e) (fun j => {(m : ℤ) * a j}) (c1 (fun h => θ h ^ m)) χ' ∧
      IsSphericalOverP p χ' := by
  induction m with
  | zero =>
    obtain ⟨χ0, h0, s0⟩ := CharacterPowerConstruction.trivialCharacterAutomorphic_holds H p ι K hK
    refine ⟨χ0, ?_, s0⟩
    have e1 : (fun j : Qb →+* Ql p => ({((0 : ℕ) : ℤ) * a j} : Multiset ℤ)) = fun _ => {0} := by
      funext j; simp
    have e2 : (fun h : G => θ h ^ 0) = fun _ => 1 := by funext h; simp
    have e3 : ((0 : ℕ) : ℤ) * e = 0 := by simp
    rw [e1, e2, e3]; exact h0
  | succ m ih =>
    obtain ⟨π, hπ, sπ⟩ := ih
    obtain ⟨π', h', s'⟩ := H.2.2.2.1 p 1 ι K ((m : ℤ) * e) e (fun j => {(m : ℤ) * a j}) a
      (c1 (fun h => θ h ^ m)) θ π χ one_pos hK hπ hA (PolarisedDeformation.hi.irr_one _ _)
    refine ⟨π', ?_, fun P hP hp => s' P hP (sπ P hP hp) (hS P hP hp)⟩
    have e1 : (fun j => Multiset.map (fun x => x + a j) ({(m : ℤ) * a j} : Multiset ℤ)) =
        fun j => {((m + 1 : ℕ) : ℤ) * a j} := by
      funext j; simp; ring
    have e3 : (m : ℤ) * e + e = ((m + 1 : ℕ) : ℤ) * e := by push_cast; ring
    rw [CharacterPowerConstruction.AutomorphicCharacterPower.tw_c1_pow, e1, e3] at h'
    exact h'

theorem autMul (H : CharacterPowerConstruction.Hyp) (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e e' : ℤ)
    (a a' : (Qb →+* Ql p) → ℤ) (θ₁ θ₂ : G → (Ol p)ˣ) (χ₁ χ₂ : Cusp K (Fin 1)) (hK : Fd K)
    (h₁ : Aut K ι e (fun j => {a j}) (c1 θ₁) χ₁) (s₁ : IsSphericalOverP p χ₁)
    (h₂ : Aut K ι e' (fun j => {a' j}) (c1 θ₂) χ₂) (s₂ : IsSphericalOverP p χ₂) :
    ∃ χ : Cusp K (Fin 1), Aut K ι (e + e') (fun j => {a j + a' j}) (c1 (fun h => θ₁ h * θ₂ h)) χ ∧ IsSphericalOverP p χ := by
  obtain ⟨π', h', s'⟩ := H.2.2.2.1 p 1 ι K e e' (fun j => {a j}) a' (c1 θ₁) θ₂ χ₁ χ₂ one_pos hK h₁ h₂
    (PolarisedDeformation.hi.irr_one _ _)
  refine ⟨π', ?_, fun P hP hp => s' P hP (s₁ P hP hp) (s₂ P hP hp)⟩
  have e1 : (fun j => Multiset.map (fun x => x + a' j) ({a j} : Multiset ℤ)) = fun j => {a j + a' j} := by
    funext j; simp
  rw [tw_c1_mul, e1] at h'
  exact h'

theorem pcrW_character_mul (H : CharacterPowerConstruction.Hyp) (K : Fld) (hK : Fd K) (a a' : (Qb →+* Ql p) → ℤ) (θ₁ θ₂ : G → (Ol p)ˣ)
    (r₁ : IsRep (Gal K) (c1 θ₁)) (r₂ : IsRep (Gal K) (c1 θ₂)) (h₁ : IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ₁))
    (h₂ : IsPotCrystallineWithWeights K (fun j => {a' j}) (c1 θ₂)) : IsPotCrystallineWithWeights K (fun j => {a j + a' j}) (c1 (fun h => θ₁ h * θ₂ h)) := by
  have h := ((weightsSymmetricTwistProductHyp_holds H.2.2.2.2.1 p K hK).2.1 1 (c1 θ₁) θ₂ (fun j => {a j}) a' r₁ r₂).2.2.1 h₁ h₂
  have e1 : (fun j => Multiset.map (fun x => x + a' j) ({a j} : Multiset ℤ)) = fun j => {a j + a' j} := by
    funext j; simp
  rw [tw_c1_mul, e1] at h
  exact h

end CharacterProductAutomorphy
end DeRhamFieldsAndCharacters
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (WeightsSeparateCycles)
namespace DeRhamFieldsAndCharacters
namespace AlgebraicCharacterExistence
variable {p : ℕ} [Fact p.Prime]

theorem exists_character_powers_over_tower (H : CharacterPowerConstruction.Hyp) (ι : Ql p ≃+* ℂ) (M₀ : Fld) [NumberField M₀] (b : (Qb →+* Ql p) → ℤ)
    (hM₀ : Fd M₀) (spl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl M₀ P) (w : AutomorphyLifting.X.IsConjugateSymmetricWeights M₀ 0 (fun j => {b j})) :
    ∃ (θ : G → (Ol p)ˣ) (N : Fld), FiniteDimensional ℚ N ∧ ∀ (M : Fld) [NumberField M], FieldTower₃ M₀ M → Fd M →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc M P ≤ Gal N) →
      ∃ t : ℕ, 0 < t ∧ (∀ k : ℕ, ∀ g ∈ Gal M, red (c1 (fun h => θ h ^ (k * t))) g = 1) ∧
        ∀ k : ℕ, (∃ χ : Cusp M (Fin 1), Aut M ι 0 (fun j => {(k : ℤ) * b j}) (c1 (fun h => θ h ^ k)) χ ∧ IsSphericalOverP p χ) ∧
          IsPotCrystallineWithWeights M (fun j => {(k : ℤ) * b j}) (c1 (fun h => θ h ^ k)) := by
  obtain ⟨θ, χ, N, hA, -, hPc, hN, hcl⟩ := H.1 p ι M₀ 0 b hM₀ spl w
  refine ⟨θ, N, hN, fun M _ tw hM hloc => ?_⟩
  have le : M₀ ≤ M := PolarisedDeformation.hu.le_of_fieldTower₂ tw
  obtain ⟨χ', hA', -⟩ := H.2.2.1 p 1 ι M₀ M 0 (fun j => {b j}) (c1 θ) χ one_pos hM₀ hM le hA (PolarisedDeformation.hi.irr_one _ _)
  have hS' : IsSphericalOverP p χ' := fun P hP hp => (hcl M χ' tw hA' P hP hp (hloc P hP hp)).1
  have hC' := CharacterPowerConstruction.potCrystallineBaseChange_holds H p 1 M₀ M _ _ hM₀ hM le hA.att.1 hPc
  obtain ⟨t, ht, hred⟩ := CharacterPowerConstruction.characterResiduallyFiniteOrder_holds H p M θ hM hA'.att.1
  have hP := fun k => CharacterProductAutomorphy.autPowE H ι M 0 b θ χ' hM hA' hS' k
  refine ⟨t, ht, hred, fun k => ⟨?_, ?_⟩⟩
  · obtain ⟨χk, hk, sk⟩ := hP k
    rw [mul_zero] at hk
    exact ⟨χk, hk, sk⟩
  · exact CharacterPowerConstruction.potCrystallinePowWeights_holds H p M b θ hM (fun k => (hP k).choose_spec.1.att.1) hC' k

theorem charactersOverTowersExist_holds : CharactersOverTowersExist := by
  intro H p m _ ι M₀ _ bu bg bd hM₀ spl wu wg wd
  obtain ⟨θu, Nu, fu, hu⟩ := exists_character_powers_over_tower H ι M₀ bu hM₀ spl wu
  obtain ⟨θg, Ng, fg, hg⟩ := exists_character_powers_over_tower H ι M₀ bg hM₀ spl wg
  obtain ⟨θd, Nd, fd, hd⟩ := exists_character_powers_over_tower H ι M₀ bd hM₀ spl wd
  refine ⟨Nu ⊔ Ng ⊔ Nd, ?_, fun M _ tw hM hloc => ?_⟩
  · have := fu; have := fg; have := fd; infer_instance
  obtain ⟨tu, tu0, ru, au⟩ := hu M tw hM fun P hP hp => (hloc P hP hp).trans (Gal_anti (le_sup_left.trans le_sup_left))
  obtain ⟨tg, tg0, rg, ag⟩ := hg M tw hM fun P hP hp => (hloc P hP hp).trans (Gal_anti (le_sup_right.trans le_sup_left))
  obtain ⟨td, td0, rd, ad⟩ := hd M tw hM fun P hP hp => (hloc P hP hp).trans (Gal_anti le_sup_right)
  refine ⟨tu * tg * td, fun a b e h => θu h ^ (tu * tg * td * a) * θg h ^ (tu * tg * td * b) * θd h ^ (tu * tg * td * e),
    Nat.mul_pos (Nat.mul_pos tu0 tg0) td0, fun a b e g hgM => ?_, fun a b e => ?_, fun a b e => ?_, fun g _ => by simp⟩
  · refine CharacterProductAutomorphy.red_one (fun h => θu h ^ (tu * tg * td * a) * θg h ^ (tu * tg * td * b))
      (fun h => θd h ^ (tu * tg * td * e)) g
      (CharacterProductAutomorphy.red_one (fun h => θu h ^ (tu * tg * td * a)) (fun h => θg h ^ (tu * tg * td * b)) g ?_ ?_) ?_
    · rw [show tu * tg * td * a = tg * td * a * tu by ring]; exact ru _ g hgM
    · rw [show tu * tg * td * b = tu * td * b * tg by ring]; exact rg _ g hgM
    · rw [show tu * tg * td * e = tu * tg * e * td by ring]; exact rd _ g hgM
  · obtain ⟨χ1, h1, s1⟩ := (au (tu * tg * td * a)).1
    obtain ⟨χ2, h2, s2⟩ := (ag (tu * tg * td * b)).1
    obtain ⟨χ3, h3, s3⟩ := (ad (tu * tg * td * e)).1
    obtain ⟨χ12, h12, s12⟩ := CharacterProductAutomorphy.autMul H ι M 0 0 _ _ _ _ χ1 χ2 hM h1 s1 h2 s2
    obtain ⟨χ123, h123, obj593⟩ := CharacterProductAutomorphy.autMul H ι M (0 + 0) 0 _ _ _ _ χ12 χ3 hM h12 s12 h3 s3
    rw [add_zero, add_zero] at h123
    exact ⟨χ123, h123, obj593⟩
  · obtain ⟨χ1, h1, -⟩ := (au (tu * tg * td * a)).1
    obtain ⟨χ2, h2, -⟩ := (ag (tu * tg * td * b)).1
    obtain ⟨χ3, h3, -⟩ := (ad (tu * tg * td * e)).1
    have r12 : IsRep (Gal M) (c1 (fun h => θu h ^ (tu * tg * td * a) * θg h ^ (tu * tg * td * b))) := by
      rw [← CharacterProductAutomorphy.tw_c1_mul]
      exact ((weightsSymmetricTwistProductHyp_holds H.2.2.2.2.1 p M hM).2.1 1 _ _ (fun _ => {0}) 0 h1.att.1 h2.att.1).1
    have p12 := CharacterProductAutomorphy.pcrW_character_mul H M hM _ _ _ _ h1.att.1 h2.att.1 (au _).2 (ag _).2
    exact CharacterProductAutomorphy.pcrW_character_mul H M hM _ _ _ _ r12 h3.att.1 p12 (ad _).2

end AlgebraicCharacterExistence
end DeRhamFieldsAndCharacters
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFieldChoice
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy
open SemistableCompatibility (DrW)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter IsStableFinitePlaceSet)

def PsFld : Prop := FrattiniAvoidFieldKeepsJointImage → CyclicTotallyRealExtension₂ → AvoidFieldsAndWitnesses → PolarisedDeformation.K.Fl → AutomorphyLifting.T.BfF → ∀ (p c : ℕ) [Fact p.Prime] (K Y : Fld) (B₀ : Finset ℕ),
  1 < c → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → p ∉ B₀ →
  ∃ (L M : Fld) (σ : Fin c → G), Ext K L Y ∧ Ext K M Y ∧ SplitFieldPair p L M σ B₀ ∧ GalOver (kp L) (kp M) ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M

def RealSubfieldPlacesOverPFinite : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld), Fd M → ∃ (q : ℕ) (pl : Fin q → Ideal Zb),
  (∀ c, (pl c).IsMaximal ∧ (p : Zb) ∈ pl c) ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃! c, Same (kp M) (pl c) P

structure PlaceLabelling {n c s : ℕ} (p : ℕ) [Fact p.Prime] (r : Rep n (Ol p)) (L M : Fld) (σ : Fin c → G) (B₀ : Finset ℕ)
    (ε : Ideal Zb → Bool) (tb tw : Ideal Zb → Option (Fin s)) : Prop where
  invE : ∀ Q : Ideal Zb, ∀ g ∈ Gal M, ε (g • Q) = ε Q
  inv : ∀ Q : Ideal Zb, ∀ g ∈ Gal (kp M), tb (g • Q) = tb Q ∧ tw (g • Q) = tw Q
  off : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → Off B₀ Q → ε Q = false ∧ tb Q = none ∧ tw Q = none
  sepE : ∀ i i', i ≠ i' → ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ ε ((σ i)⁻¹ • P) = true ∧
    ε ((σ i')⁻¹ • P) = false
  tc : ∀ P : Ideal Zb, P.IsMaximal → ∀ x, HasMonodromyCharacter L P r x →
    ∑ i, multisetSumset x (lab s (tw ((σ i)⁻¹ • P))) = ∑ i, multisetSumset (symPowerPlaceCharacter n (ε ((σ i)⁻¹ • P))) (lab s (tb ((σ i)⁻¹ • P)))

def ExistsPlaceLabelsWithP : Prop := JTa → JTp → ∀ (p n c s : ℕ) [Fact p.Prime] (K L M : Fld) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p)
  (σ : Fin c → G) (B₀ Bram : Finset ℕ) (q : Fin c → Fin c → ℕ), 1 < n → AuxiliaryFieldsPrimesLabels.CombAt n c s → IsRep (Gal K) r →
  DrW K μ r → Fd K → K ≤ L → SplitFieldPair p L M σ B₀ → GalOver (kp L) (kp M) →
  (∀ P : Ideal Zb, P.IsMaximal → Off Bram P → Unram K P r) →
  (∀ l ∈ Bram, l.Prime → l ≠ p → l ∈ B₀) → (∀ i j, (q i j).Prime ∧ q i j ∈ B₀ ∧ q i j ∉ Bram) →
  (∀ i j i' j', q i j = q i' j' → i = i' ∧ j = j') →
  ∃ (ε : Ideal Zb → Bool) (tb tw : Ideal Zb → Option (Fin s)), PlaceLabelling p r L M σ B₀ ε tb tw

def PsBlk : Prop := ∀ (p n c s q : ℕ) [Fact p.Prime] (L M : Fld) (r : Rep n (Ol p)) (σ : Fin c → G) (B₀ : Finset ℕ)
  (ε : Ideal Zb → Bool) (tb tw : Ideal Zb → Option (Fin s)) (pl : Fin q → Ideal Zb), 1 ≤ n → 0 < s →
  SplitFieldPair p L M σ B₀ → AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M → (∀ c, (pl c).IsMaximal ∧ (p : Zb) ∈ pl c) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃! c, Same (kp M) (pl c) P) → PlaceLabelling p r L M σ B₀ ε tb tw →
  ∃ (s' : ℕ) (k : Fin s' → ℕ) (Ub : Fin (s' + 1) → Set (Ideal Zb)) (Uw : Fin s' → Set (Ideal Zb)),
    LabelledPlacesWithP r M L M σ B₀ k Ub Uw

theorem pre_of_parts (h1 : PsFld) (h2 : RealSubfieldPlacesOverPFinite) (h3 : ExistsPlaceLabelsWithP) (h4 : PsBlk) (hC : Comb) (hCy : CyclicTotallyRealExtension₂) (hJa : JTa)
    (hJp : JTp) (hK : AvoidFieldsAndWitnesses) (hF : PolarisedDeformation.K.Fl) (hx : FrattiniAvoidFieldKeepsJointImage) (hB : AutomorphyLifting.T.BfF) : DeRhamFieldsAndLabels := by
  intro p n _ K Y r μ hn fK mu av hr unr hdr
  obtain ⟨c, s, hc, hs, hC1, hC2⟩ := hC n hn
  obtain ⟨Bram, hBr⟩ := unr
  obtain ⟨B₀, q, np, hB1, hq1, hq2⟩ := AuxiliaryFieldsPrimesLabels.existsDistinctPairPrimes_holds p c Bram
  obtain ⟨L, M, σ, eL, eM, fl, gk, bf⟩ := h1 hx hCy hK hF hB p c K Y B₀ (by omega) fK mu av np
  have KL : K ≤ L := GaloisChainAscent.chain_le eL.chain
  obtain ⟨ε, tb, tw, lb⟩ := h3 hJa hJp p n c s K L M r μ σ B₀ Bram q hn ⟨hC1, hC2⟩ hr hdr fK KL fl gk hBr hB1 hq1 hq2
  obtain ⟨q', pl, hpl1, hpl2⟩ := h2 p M fl.fdM
  obtain ⟨s', k, Ub, Uw, lab⟩ := h4 p n c s q' L M r σ B₀ ε tb tw pl (by omega) hs fl bf hpl1 hpl2 lb
  exact ⟨c, s', L, M, σ, B₀, k, Ub, Uw, by omega, eL, eM, fl, lab⟩

end DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFieldChoice
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFieldChoice
namespace FinitePlacesOverP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem fieldCondition_mono {l N : ℕ} {K K' : Fld} (h : AutomorphyLifting.IsDefiniteUnitaryBaseField l N K) (fd' : Fd K') (le : K ≤ K') : AutomorphyLifting.IsDefiniteUnitaryBaseField l N K' := by
  have sm : ∀ {P : Ideal Zb}, PolarisedDeformation.Spl K P → PolarisedDeformation.Spl K' P := fun s => hu.spl_mono h.fd fd' le s
  refine ⟨fd', fun P hP hl => ?_, fun P hP => ?_, ?_⟩
  · obtain ⟨a, P', m, l', n⟩ := h.ell P hP hl
    exact ⟨sm a, P', m, l', fun ⟨g, hg, e⟩ => n ⟨g, Gal_anti (hu.totally_real_subfield_mono le) hg, e⟩⟩
  · rcases h.q P hP with a | a
    · exact .inl (sm a)
    · exact .inr (a.trans (AutomorphyLifting.PrescribedCompletionTower.qq_le_qq_of_field_le fd'.1.fd le hP))
  · have := h.d
    have f1 := fd'.1.fd
    have := LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
    omega

theorem nat_mem_smul {P : Ideal Zb} {s : G} {l : ℕ} (h : (l : Zb) ∈ P) : (l : Zb) ∈ s • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : s⁻¹ • (l : Zb) = (l : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) l
  rwa [e]

theorem same_same {F : Fld} {A B P : Ideal Zb} (ha : Same F A P) (hb : Same F B P) : Same F A B := by
  obtain ⟨g, hg, rfl⟩ := ha
  obtain ⟨h, hh, e⟩ := hb
  refine ⟨h⁻¹ * g, mul_mem (inv_mem hh) hg, ?_⟩
  rw [mul_smul, e, inv_smul_smul]

theorem realSubfieldPlacesOverPFinite_holds : RealSubfieldPlacesOverPFinite := by
  intro p _ M hM
  have fM := hM.1.fd
  have fK : FiniteDimensional ℚ (kp M) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : kp M ≤ M)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : kp M ≤ M)).injective
  obtain ⟨T, -, hR, hTD, hT⟩ := ke.exists_representatives_superset_subset {P | P.IsMaximal ∧ (p : Zb) ∈ P} (kp M) {p} ∅ fK
    (fun P hP => ⟨hP.1, fun ho => ho p (Finset.mem_singleton_self p) Fact.out hP.2⟩)
    ⟨fun P hP => absurd hP (Finset.notMem_empty P), fun P hP => absurd hP (Finset.notMem_empty P)⟩
    (fun P hP => absurd hP (Finset.notMem_empty P))
  refine ⟨T.card, fun c => (T.equivFin.symm c).1, fun c => hTD _ (T.equivFin.symm c).2, fun P hP hp => ?_⟩
  have h := hT P ⟨hP, hp⟩
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at h
  obtain ⟨P', hP', hs⟩ := h
  refine ⟨T.equivFin ⟨P', hP'⟩, by simpa using hs, fun c hc => ?_⟩
  have e : (T.equivFin.symm c).1 = P' :=
    hR.2 _ (T.equivFin.symm c).2 _ hP' (same_same hc hs)
  exact (Equiv.symm_apply_eq _).1 (Subtype.ext e)

end FinitePlacesOverP

theorem realSubfieldPlacesOverPFinite_holds : RealSubfieldPlacesOverPFinite := FinitePlacesOverP.realSubfieldPlacesOverPFinite_holds

end DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFieldChoice
end
end
