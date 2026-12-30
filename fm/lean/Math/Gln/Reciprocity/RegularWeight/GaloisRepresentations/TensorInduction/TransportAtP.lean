import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
section

open scoped Matrix Classical
open PadicHodge
open PolarisedDeformation (multisetSumset)

noncomputable section
namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime]
def cjL {n : ℕ} (Y : GL (Fin n) (Qp p)) (ρ : LRep p n) : LRep p n := fun g => Y * ρ g * Y⁻¹
def inL {n : ℕ} (s : Γ p) (ρ : LRep p n) : LRep p n := fun g => ρ (s⁻¹ * g * s)
def duL {n : ℕ} (e : ℤ) (ρ : LRep p n) : LRep p n := fun g =>
  Matrix.GeneralLinearGroup.scalar (Fin n) (epsL g ^ (-e)) * W.inverseTransposeGL (ρ g)
namespace T
variable (p)
structure RelationConjugationSumLaws : Prop where
  cj : ∀ n J (ρ ρ' : LRep p n) (Y : GL (Fin n) (Qp p)), OrbitConnected J ρ ρ' → OrbitConnected J (cjL Y ρ) (cjL Y ρ')
  inn : ∀ n J (ρ ρ' : LRep p n) (s : Γ p), OrbitConnected J ρ ρ' → OrbitConnected J (inL s ρ) (inL s ρ')
  du : ∀ n J (ρ ρ' : LRep p n) (e : ℤ), OrbitConnected J ρ ρ' → OrbitConnected (-Jᵀ) (duL e ρ) (duL e ρ')
  eq : ∀ n J (H : Subgroup (Γ p)) (ρ ρ' ρ'' : LRep p n), IsOpen (H : Set (Γ p)) → OrbitConnected J ρ ρ' → SSt H ρ' →
    TyL J H ρ' → IsIntegralRepOn H ρ' → (∀ g ∈ H, ρ'' g = ρ' g) → OrbitConnected J ρ ρ''
  sumR : ∀ n n' J J' (H : Subgroup (Γ p)) (ρ ρ' : LRep p n) (σ : LRep p n') τ τ', SSt H σ → IsIntegralRepOn H σ →
    TyL J' H σ → IsSum Set.univ ρ σ τ → IsSum Set.univ ρ' σ τ' → OrbitConnected J ρ ρ' → OrbitConnected (SemistableCompatibility.reindexedBlockSum J J') τ τ'
  sumL : ∀ n n' J J' (H : Subgroup (Γ p)) (ρ ρ' : LRep p n) (σ : LRep p n') τ τ', SSt H σ → IsIntegralRepOn H σ →
    TyL J' H σ → IsSum Set.univ σ ρ τ → IsSum Set.univ σ ρ' τ' → OrbitConnected J ρ ρ' → OrbitConnected (SemistableCompatibility.reindexedBlockSum J' J) τ τ'
  tyd : ∀ n (J : Matrix (Fin n) (Fin n) ℤ) i, rkJ (-Jᵀ) i = rkJ J i
  tys : ∀ n n' (J : Matrix (Fin n) (Fin n) ℤ) (J' : Matrix (Fin n') (Fin n') ℤ) i,
    rkJ (SemistableCompatibility.reindexedBlockSum J J') i = rkJ J i + rkJ J' i
  tyc : ∀ n J (H : Subgroup (Γ p)) (ρ : LRep p n) (Y : GL (Fin n) (Qp p)), TyL J H ρ → TyL J H (cjL Y ρ)
  typeSubgroupTransport : ∀ n J (H H' : Subgroup (Γ p)) (ρ : LRep p n) (s : Γ p), IsOpen (H' : Set (Γ p)) → (∀ g ∈ H', s⁻¹ * g * s ∈ H) →
    TyL J H ρ → TyL J H' (inL s ρ)
  typeDual : ∀ n J (H : Subgroup (Γ p)) (ρ : LRep p n) (e : ℤ), TyL J H ρ → TyL (-Jᵀ) H (duL e ρ)
def LocRel2 : Prop := ∀ (n D a c : ℕ) (I : Type) [Fintype I] (H : Subgroup (Γ p)) (r : LRep p n) (X : I → LRep p D)
  (J : Matrix (Fin n) (Fin n) ℤ) (JX : I → Matrix (Fin D) (Fin D) ℤ) (μ : Γ p → Multiset ℤ) (ν : I → Γ p → Multiset ℤ)
  (u : I → ℤ), SSt H r → IsIntegralRepOn H r → TyL J H r → (∀ γ, HasHT H r γ (μ γ)) →
  (∀ i, SSt H (X i) ∧ IsIntegralRepOn H (X i) ∧ TyL (JX i) H (X i) ∧ ∀ γ, HasHT H (X i) γ (ν i γ)) → 0 < a * n →
  (∀ k, a * rkJ J k = ∑ i, rkJ (JX i) k) →
  ∃ G₀ : ℕ, ∀ G ≥ G₀, Even G → ∀ (I₂ I₃ : Type) [Fintype I₂] [Fintype I₃] (H' : Subgroup (Γ p))
    (θ : I → I₂ → Γ p → (Qp p)ˣ) (aθ : I → I₂ → Γ p → ℤ) (η : I₃ → Γ p → (Qp p)ˣ) (aη : I₃ → Γ p → ℤ)
    (δ₁ δ₂ : Γ p → ℤ) (δc₁ δc₂ : Γ p → (Qp p)ˣ) (e : Fin (n * c) ≃ (I × I₂) × Fin D) (e₃ : Fin c ≃ I₃) (B : LRep p (n * c)) (R : LRep p (n * c)),
    H' ≤ H → IsOpen (H' : Set (Γ p)) → (∀ i, CrystallineCharacterClusters H' (θ i) (aθ i)) → CrystallineCharacterClusters H' η aη →
    (∀ γ, ∀ s ∈ H', δ₁ (γ * s) = δ₁ γ ∧ δ₂ (γ * s) = δ₂ γ) →
    (Crys H' (ch1 δc₁) ∧ IsIntegralRepOn H' (ch1 δc₁) ∧ ∀ γ, HasHT H' (ch1 δc₁) γ {δ₁ γ}) →
    (Crys H' (ch1 δc₂) ∧ IsIntegralRepOn H' (ch1 δc₂) ∧ ∀ γ, HasHT H' (ch1 δc₂) γ {δ₂ γ}) →
    (∀ i γ, Finset.univ.val.map (fun y => aθ i y γ) =
      (multisetSumset (μ γ) (grid (a * n) G (δ₁ γ) (δ₂ γ))).map (· + u i)) →
    (∀ γ, Finset.univ.val.map (fun z => aη z γ) =
      multisetSumset (∑ i, (ν i γ).map (· + u i)) (grid (a * n) G (δ₁ γ) (δ₂ γ))) →
    (∀ γ, (multisetSumset (μ γ) (Finset.univ.val.map fun z => aη z γ)).Nodup) →
    (∃ γ₁ γ₂, (∀ x ∈ multisetSumset (multisetSumset (μ γ₁) (∑ i, (ν i γ₁).map (· + u i))) (grid (a * n) G 0 0),
        ∀ y ∈ multisetSumset (multisetSumset (μ γ₁) (∑ i, (ν i γ₁).map (· + u i))) (grid (a * n) G 0 0), x + δ₁ γ₁ < y + δ₂ γ₁) ∧
      ∀ x ∈ multisetSumset (multisetSumset (μ γ₂) (∑ i, (ν i γ₂).map (· + u i))) (grid (a * n) G 0 0),
        ∀ y ∈ multisetSumset (multisetSumset (μ γ₂) (∑ i, (ν i γ₂).map (· + u i))) (grid (a * n) G 0 0), y + δ₂ γ₂ < x + δ₁ γ₂) →
    (∀ g ∈ H', ∀ s t, (B g).val s t = if (e s).1 = (e t).1 then
      (θ (e s).1.1 (e s).1.2 g : Qp p) * (X (e s).1.1 g).val (e s).2 (e t).2 else 0) →
    IsTensorOn H' r (dgL fun z => η (e₃ z)) R → OrbitConnected (reindexedKronecker₂ J 1) B R
end T
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore
namespace T
def CharacterRatioInfiniteImage : Prop := ∀ (p : ℕ) [Fact p.Prime] (L M'' N' : Fld) (θ : G → (Ol p)ˣ) (aθ : (Qb →+* Ql p) → ℤ) (o : ℕ)
  (g s s' : G), FiniteDimensional ℚ L → FiniteDimensional ℚ M'' → FiniteDimensional ℚ N' → L ≤ M'' → GalOver L M'' →
  IsRep (Gal M'') (c1 θ) → IsPotCrystallineWithWeights M'' (fun j => {aθ j}) (c1 θ) → g ∈ Gal L → s ∈ Gal L → s' ∈ Gal L →
  (∃ j : Qb →+* Ql p, ∑ t ∈ Finset.range o, aθ (j.comp ((g ^ t * s : G) : Qb →+* Qb)) ≠
    ∑ t ∈ Finset.range o, aθ (j.comp ((g ^ t * s' : G) : Qb →+* Qb))) →
  ((fun h : G => (∏ t ∈ Finset.range o, θ ((g ^ t * s)⁻¹ * h * (g ^ t * s))) /
    ∏ t ∈ Finset.range o, θ ((g ^ t * s')⁻¹ * h * (g ^ t * s'))) '' CyclotomicTowerGalois p (M'' ⊔ N')).Infinite
def CoReg2 : Prop := CharacterRatioInfiniteImage → SeparableCharpolyDetector → BlockMonomialRegularity → SymmetricPowerBlockAlgebra → ∀ (p s D N : ℕ) [Fact p.Prime] (L M M'' : Fld) (IM I : Type) [Fintype IM]
  [Fintype I] (σM : IM → G) (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) (θ : G → (Ol p)ˣ) (aθ : (Qb →+* Ql p) → ℤ)
  (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)),
  FiniteDimensional ℚ L → FiniteDimensional ℚ M'' → L ≤ M → M ≤ M'' → GalOver L M → GalOver L M'' → IsCosetRepresentativeSystem L M σM →
  IsCosetRepresentativeSystem L M'' σ → IsPrd (Gal M'') θ Y k eZ Z → IsInducedInBasis L M'' σ eB Z B → IsRep (Gal L) B → IsRep (Gal M'') Z →
  (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M'') (c1 θ) → IsPotCrystallineWithWeights M'' (fun j => {aθ j}) (c1 θ) →
  (∃ t, ¬ 2 ∣ k t) → IsJointlyZariskiDense M'' (fam σM Y) (conjugateCharacters σ θ) → WeightsSeparateCycles L M M'' (Fintype.card I) aθ → RegularElementsDense L B
def CoIrr2 : Prop := CharacterRatioInfiniteImage → SymmetricPowerBlockAlgebra → ∀ (p s D N : ℕ) [Fact p.Prime] (L M M'' : Fld) (IM I : Type) [Fintype IM]
  [Fintype I] (σM : IM → G) (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) (θ : G → (Ol p)ˣ) (aθ : (Qb →+* Ql p) → ℤ)
  (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)),
  FiniteDimensional ℚ L → FiniteDimensional ℚ M'' → L ≤ M → M ≤ M'' → GalOver L M → GalOver L M'' → IsCosetRepresentativeSystem L M σM →
  IsCosetRepresentativeSystem L M'' σ → (∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M'') →
  IsPrd (Gal M'') θ Y k eZ Z → IsInducedInBasis L M'' σ eB Z B → IsRep (Gal L) B → IsRep (Gal M'') Z →
  (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M'') (c1 θ) → IsPotCrystallineWithWeights M'' (fun j => {aθ j}) (c1 θ) →
  (∃ t, ¬ 2 ∣ k t) → IsJointlyZariskiDense M'' (fam σM Y) (conjugateCharacters σ θ) → WeightsSeparateCycles L M M'' (Fintype.card I) aθ → IsIrreducibleOnCyclotomicTower L B
def FillerCoreOfParts : Prop := CharacterRatioInfiniteImage → JointDensityDichotomy → JointDensityByDimension → JointDensityConjugation → CjL → SeparableCharpolyDetector → BlockMonomialRegularity → SpanningFromDensity → SymmetricPowerBlockAlgebra → BlockProductAutomorphy → SymmetricPairingBlocksInduction → GenericityFromPurity → JTa → IndX →
  CoReg2 → CoIrr2 → FilCore2
end T

structure SemistableTensorInductionData {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (b : Prop) where
  c : ℕ
  L : Fld
  M : Fld
  M'' : Fld
  M' : Fld
  [nL : NumberField L]
  [nM'' : NumberField M'']
  [nM' : NumberField M']
  I : Type
  [fI : Fintype I]
  σ : I → G
  s : ℕ
  Yb : Fin s → Rep 2 (Ol p)
  πY : Fin s → Cusp M'' (Fin 2)
  w : Fin s → ℤ
  a : Fin s → (Qb →+* Ql p) → ℤ
  b' : Fin s → (Qb →+* Ql p) → ℤ
  θ : G → (Ol p)ˣ
  χ : Cusp M'' (Fin 1)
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
  core : RepeatedBlockData ι L M M'' I σ s Yb πY w a b' θ χ wθ aθ
  prd : IsPrd (Gal M'') θ Yb k eZ Z
  ind : IsInducedInBasis L M'' σ eB Z B
  repB : IsRep (Gal L) B
  repZ : IsRep (Gal M'') Z
  polZ : IsSymmetricallyPolarised M'' (wθ + ∑ t, k t * w t) Z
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
  dr : DrW L (fun j => multisetSumset (μ j) (ν j)) (tn r W)
  deRhamSumWeights : DrW L (fun j => multisetSumset (μ j) (ν j)) B
  rel : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RelAtS ι P B (tn r W)
  jt : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : I → Multiset ℕ, HasJordanType L P (tn r W) (∑ i, β i) ∧ ∀ i,
    HasJordanType M'' ((σ i)⁻¹ • P) Z (β i)
  pol : b → IsSymmetricallyPolarised L (AutomorphyLifting.E.hf (n * c)) (tn r W)
namespace T
def TensorInductionFinalStep : Prop := FilCore2 → JTa → SpanningFromDensity → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop), 1 < n → SemistableTensorInductionData ι K Y e μ r b → FilOut locSt b K Y ι e μ r
end T
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.InducedTensorStatements₂
namespace T

def ExistsSemistableExtension : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)), SemistableLocalLaws → Fd K →
  IsRep (Gal K) r → DrW K μ r → ∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧ ∀ (L : Fld) (P : Ideal Zb) (j : Qb →+* Ql p),
  K ≤ L → FiniteDimensional ℚ L → P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P → loc L P ≤ Gal N₀ →
  PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧
  ∃ J : Matrix (Fin n) (Fin n) ℤ, TyL J (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ J ^ n = 0

def SteinbergSizeCount : Prop := ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) ℤ), J ^ n = 0 → ∃ ty : Fin (2 * n) → ℕ, (∀ i, 1 ≤ ty i) ∧
  ∀ d : ℕ, (2 * rkJ J d : ℚ) = ∑ i, ((ty i - d : ℕ) : ℚ) / ty i

end T

def IsJordanTypeUniform {p n : ℕ} [Fact p.Prime] (K : Fld) (r : Rep n (Ol p)) : Prop := ∀ (P P' : Ideal Zb) (j j' : Qb →+* Ql p)
  (H H' : Subgroup (PadicHodge.Γ p)) (J J' : Matrix (Fin n) (Fin n) ℤ), P.IsMaximal → P'.IsMaximal → (p : Zb) ∈ P →
  Same (kp K) P P' → PadicHodge.Ind j P → PadicHodge.Ind j' P' → H ≤ PadicHodge.localGaloisComap j K P → H' ≤ PadicHodge.localGaloisComap j' K P' →
  TyL J H (PadicHodge.localPullbackRep j r) → TyL J' H' (PadicHodge.localPullbackRep j' r) → ∀ d, rkJ J d = rkJ J' d
structure St1 {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (b : Prop) where
  L : Fld
  M : Fld
  [nL : NumberField L]
  [nM : NumberField M]
  σM : Fin (2 * n) → G
  B₀ : Finset ℕ
  U : Fin (n - 1) → Set (Ideal Zb)
  Yb : Fin (n - 1) → Rep 2 (Ol p)
  πY : Fin (n - 1) → Cusp M (Fin 2)
  an : Fin (n - 1) → (Qb →+* Ql p) → ℤ
  bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ
  ab : ∀ t, an t ≠ bn t ∧ (∀ j, an t j + bn t j = 1) ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights K 1 (fun j => {an t j, bn t j})
  anc : ∀ t j, ∀ g ∈ Gal K, an t (j.comp (g : Qb →+* Qb)) = an t j ∧ bn t (j.comp (g : Qb →+* Qb)) = bn t j
  regY : ∀ j j', (multisetSumset (μ j') (symPowerProductWeights₂ 0 an bn (fun t => t.val + 1) j)).Nodup
  extL : Ext K L Y
  extM : Ext K M Y
  bf : AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M
  galM : GalOver L M
  gal' : GalOver (kp L) M
  cosetRepresentatives : IsCosetRepresentativeSystem L M σM
  pB : p ∉ B₀
  cyc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M
  irrM : IsIrreducibleOnCyclotomicTower M r
  spl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M
  blk : ∀ t, Blk ι M B₀ (U t) 1 (an t) (bn t) (Yb t) (πY t)
  notOffAndPrimeToP : ∀ t, ∀ P ∈ U t, ¬ Off B₀ P ∧ (p : Zb) ∉ P
  sep : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σM i) (Yb t)) (cjR (σM i') (Yb t'))
  jt : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType L P r β ∧
    (∀ i t t', InertiaImageInfinite M ((σM i)⁻¹ • P) (Yb t) → InertiaImageInfinite M ((σM i)⁻¹ • P) (Yb t') → t = t') ∧
    (2 * Nat.factorial n) • β = ∑ i, symPowerProductJordanType M ((σM i)⁻¹ • P) Yb (fun t => t.val + 1) (Nat.factorial n)
  crY : ∀ t (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    PadicHodge.Crys (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j (Yb t)) ∧ DrW M (fun j => {an t j, bn t j}) (Yb t)
  tys : IsJordanTypeUniform L r
  sst : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧
    ∃ J : Matrix (Fin n) (Fin n) ℤ, TyL J (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ J ^ n = 0
  fdL : Fd L
  mu : ContainsTwoPRootsOfUnity p L
  rep : IsRep (Gal L) r
  unr : AutomorphyLifting.UnrAe L r
  dr : DrW L μ r
  weightsAdmissible : AutomorphyLifting.X.IsConjugateSymmetricWeights L e μ
  irr : IsIrreducibleOnCyclotomicTower L r
  sym : ConjugateMonodromyAgrees L r
  polarisedCondition : b → IsSymmetricallyPolarised L e r


def steinbergBlockSize {s : ℕ} (M : Fld) (P₀ : Fin s → Ideal Zb) (k : Fin s → ℕ) (P : Ideal Zb) : ℕ :=
  if h : ∃ t, Same (kp M) (P₀ t) P then k (Classical.choose h) + 1 else 1

structure SteinbergBlockData {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (b : Prop) extends St1 ι K Y e μ r b where
  sS : ℕ
  P₀ : Fin sS → Ideal Zb
  ms : Fin sS → ℕ
  ε : Fin sS → ℤˣ
  Ys : Fin sS → Rep 2 (Ol p)
  πs : Fin sS → Cusp M (Fin 2)
  ks : Fin sS → ℕ
  isSteinbergBlock₂ : ∀ t, IsSteinbergBlock ι M (P₀ t) (ms t) (ε t) (Ys t) (πs t)
  p0 : ∀ t, (P₀ t).IsMaximal ∧ (p : Zb) ∈ P₀ t
  mpos : ∀ t, 1 ≤ ms t
  msInjective : Function.Injective ms
  kpos : ∀ t, 1 ≤ ks t
  sgn : ∏ t, ε t ^ ks t = 1
  regZ : ∀ j j', (multisetSumset (μ j') (symPowerProductWeights₂ 0 (Fin.append an fun t _ => -(ms t : ℤ)) (Fin.append bn fun t _ => (ms t : ℤ) + 1)
    (Fin.append (fun t => t.val + 1) ks) j)).Nodup
  one : ∀ (P : Ideal Zb) t t', Same (kp M) (P₀ t) P → Same (kp M) (P₀ t') P → t = t'
  sepS : ∀ i i' t t', (i, t) ≠ (i', t') →
    Sep M (cjR (σM i) (Fin.append Yb Ys t)) (cjR (σM i') (Fin.append Yb Ys t'))
  ty : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ J : Matrix (Fin n) (Fin n) ℤ, TyL J (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ J ^ n = 0 ∧
      ∀ d : ℕ, (2 * rkJ J d : ℚ) = ∑ i, ((steinbergBlockSize M P₀ ks ((σM i)⁻¹ • P) - d : ℕ) : ℚ) / steinbergBlockSize M P₀ ks ((σM i)⁻¹ • P)

namespace T
def SemistableExtensionStep : Prop := FilPre → ExistsSemistableExtension → CrystallineExactWeights (fun n => n = 2) → SemistableLocalLaws → (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop), PhiModuleTheory.X.Mono p → 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r →
  DrW K μ r → DworkFamily.IsRegularHodgeTate n μ → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r → IsJordanTypeUniform K r → (b → IsSymmetricallyPolarised K e r) → Nonempty (St1 ι K Y e μ r b)
def SteinbergBlockStep : Prop := StF → SteinbergConjugateBaseChange → SeparationByMonodromyOrWeightGap → SteinbergSizeCount → SphericalCrystallinePure → SemistableLocalLaws → (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p ∧ PadicHodge.T.WeilDeligneProperties p) → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ)
  (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (b : Prop), 1 < n → St1 ι K Y e μ r b → Nonempty (SteinbergBlockData ι K Y e μ r b)
end T

def productCosetRepresentatives {a b : ℕ} (σM : Fin a → G) (σ₂ : Fin b → G) : Fin a × Fin b → G := fun x => σM x.1 * σ₂ x.2

namespace T
def ExistsCyclicTowerOfDegree : Prop := CyclicTotallyRealExtension₂ → FrattiniAvoidFieldKeepsJointImage → DeRhamReciprocity.AvoidFieldsAndWitnesses → ∀ (p n d : ℕ) [Fact p.Prime] (K L X Y : Fld) (r : Rep n (Ol p))
  (B : Finset ℕ) (Zv : Fld), 0 < d → p ∈ B → Fd K → IsAvoidField K Y → Ext K L Y → Fd L → Ext K X Y → Fd X → GalOver L X →
  GalOver (kp L) X → IsRep (Gal K) r → IsIrreducibleOnCyclotomicTower X r → IsAvoidField L Zv →
  ∃ (M₂ : Fld) (σ₂ : Fin d → G), Fd M₂ ∧ FieldTower₃ L M₂ ∧ GalOver (kp L) M₂ ∧ (∀ i, σ₂ i ∈ CyclotomicTowerGalois p L ∩ Gal X) ∧
    (∀ g ∈ Gal X, ∃! i, (σ₂ i)⁻¹ * g ∈ Gal (X ⊔ M₂)) ∧ Ext K M₂ Y ∧ LinearlyDisjointFromGalois L M₂ Zv ∧ Ext K (X ⊔ M₂) Y ∧ IsIrreducibleOnCyclotomicTower (X ⊔ M₂) r ∧
    ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → loc L P ≤ Gal M₂
end T

structure St4 {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (b : Prop) where
  L : Fld
  M : Fld
  M'' : Fld
  M' : Fld
  [nL : NumberField L]
  [nM'' : NumberField M'']
  [nM' : NumberField M']
  D : ℕ
  d₂ : ℕ
  c : ℕ
  hd : d₂ = 2 * (2 * D) * n ^ 2
  hc : c = 2 * n * D * (2 * (2 * D) * n)
  σM : Fin (2 * n) → G
  σ₂ : Fin d₂ → G
  σ' : Fin c → G
  s : ℕ
  Yb : Fin s → Rep 2 (Ol p)
  πY : Fin s → Cusp M'' (Fin 2)
  w : Fin s → ℤ
  a : Fin s → (Qb →+* Ql p) → ℤ
  b' : Fin s → (Qb →+* Ql p) → ℤ
  ε : Fin s → ℤˣ
  k : Fin s → ℕ
  eZ : Fin D ≃ ∀ t, Fin (k t + 1)
  Z₀ : Rep D (Ol p)
  fdL : Fd L
  fdM : Fd M''
  le : L ≤ M ∧ M ≤ M''
  galM : GalOver L M
  galM' : GalOver (kp L) M
  gal : GalOver L M''
  gal' : GalOver (kp L) M''
  representativesTower : IsCosetRepresentativeSystem L M σM
  secondCosetRepresentatives : IsCosetRepresentativeSystem M M'' σ₂
  cyc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M''
  rep : ∀ t, IsRep (Gal M) (Yb t)
  aut : ∀ t, Aut M'' ι (w t) (fun j => {a t j, b' t j}) (Yb t) (πY t)
  big : ∀ t, HasBigAdjointImage M'' (Yb t)
  sep : ∀ x x' t t', (t ≠ t' ∨ (productCosetRepresentatives σM σ₂ x)⁻¹ * productCosetRepresentatives σM σ₂ x' ∉ Gal M) →
    Sep M'' (cjR (productCosetRepresentatives σM σ₂ x) (Yb t)) (cjR (productCosetRepresentatives σM σ₂ x') (Yb t'))
  pos : 0 < s
  wtY : ∀ t j, a t j + b' t j = w t ∧ ∀ g ∈ Gal M, a t (j.comp (g : Qb →+* Qb)) = a t j ∧
    b' t (j.comp (g : Qb →+* Qb)) = b' t j
  weightAux : ∀ t, AutomorphyLifting.X.IsConjugateSymmetricWeights M'' (w t) (fun j => {a t j, b' t j})
  regZ : ∀ j j', (multisetSumset (μ j') (symPowerProductWeights₂ 0 a b' k j)).Nodup
  odd : ∃ t, ¬ 2 ∣ k t
  pol : ∀ t, HasPairingOfSign M'' (w t) (ε t) (Yb t)
  sgn : ∏ t, ε t ^ k t = 1
  pure : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (∀ t, IsPureOfWeightAt ι M'' P (Yb t) (w t)) ∧
    ∀ t t', InertiaImageInfinite M'' P (Yb t) → InertiaImageInfinite M'' P (Yb t') → t = t'
  drY : ∀ t, DrW M'' (fun j => {a t j, b' t j}) (Yb t)
  puY : ∀ t (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ H ≤ PadicHodge.localGaloisComap j M'' P, IsOpen (H : Set (PadicHodge.Γ p)) ∧ IsWeilDelignePure ι (w t) H (PadicHodge.localPullbackRep j (Yb t))
  baseProduct : IsPrd (Gal M) 1 Yb k eZ Z₀
  rep₀ : IsRep (Gal M) Z₀
  atp : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ (J : Matrix (Fin n) (Fin n) ℤ) (JX : Fin (2 * n) → Matrix (Fin D) (Fin D) ℤ),
      PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧
      TyL J (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ (∀ d, 2 * D * rkJ J d = ∑ i, rkJ (JX i) d) ∧
      ∀ i, PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) ∧
        PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) ∧ TyL (JX i) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) ∧
        IsWeilDelignePure ι (∑ t, (k t : ℤ) * w t) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) ∧
        PadicHodge.DeR (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) ∧
        PadicHodge.HasHT (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σM i) Z₀)) 1 (symPowerProductWeights₂ 0 a b' k (j.comp (σM i : Qb →+* Qb)))
  spl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M'' ⊓ Gal M'
  emb : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ S : Finset (Qb →+* Ql p), (∀ j ∈ S, PadicHodge.Ind j P) ∧
    2 + (2 * n * d₂) ^ 3 ≤ S.card ∧ ∀ j ∈ S, ∀ j' ∈ S, ∀ g ∈ Gal L, j' = j.comp (g : Qb →+* Qb) → j' = j
  fd' : Fd M'
  secondTower : FieldTower₃ L M'
  galW : GalOver (kp L) M'
  mem' : ∀ i, σ' i ∈ CyclotomicTowerGalois p L
  reps' : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M'
  extL : Ext K L Y
  extM : Ext K M' Y
  irr' : IsIrreducibleOnCyclotomicTower M' r
  irr'' : IsIrreducibleOnCyclotomicTower M'' r
  mu : ContainsTwoPRootsOfUnity p L
  repr : IsRep (Gal L) r
  unr : AutomorphyLifting.UnrAe L r
  dr : DrW L μ r
  weightsAdmissible : AutomorphyLifting.X.IsConjugateSymmetricWeights L e μ
  polarisedCondition : b → IsSymmetricallyPolarised L e r
  jt : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType L P r β ∧
    c • β = ∑ x, symPowerProductJordanType M'' ((productCosetRepresentatives σM σ₂ x)⁻¹ • P) Yb k D

namespace T
def PurityAscent : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Yv : Fld) [NumberField M] (B₀ : Finset ℕ)
  (U : Set (Ideal Zb)) (w : ℤ) (a b : (Qb →+* Ql p) → ℤ) (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)),
  Fd L → Fd M → GalOver L M → IsAvoidField L Yv → M ≤ Yv → Blk ι M B₀ U w a b Y π →
  ∃ Z : Fld, IsAvoidField L Z ∧ Yv ≤ Z ∧ ∀ L' : Fld, FieldTower₃ L L' → Fd L' → Fd (M ⊔ L') → LinearlyDisjointFromGalois L L' Z →
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι (M ⊔ L') P Y w
def IrrBigB : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (Y : Rep 2 (Ol p)), HasBigAdjointImage K Y → Irr (Gal K) (gen Y)
def SteinbergBlockUnramifiedPure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (P₀ : Ideal Zb) (m : ℕ) (ε : ℤˣ)
  (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), Fd M → (p : Zb) ∈ P₀ → IsSteinbergBlock ι M P₀ m ε Y π → ∀ M' : Fld, M ≤ M' → FiniteDimensional ℚ M' →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι M' P Y 1 ∧ ¬ InertiaImageInfinite M' P Y
def BigUpG : Prop := ∀ (p : ℕ) [Fact p.Prime] (L M Yv : Fld) (Y : Rep 2 (Ol p)), Fd L → Fd M → GalOver L M → IsAvoidField L Yv →
  M ≤ Yv → IsRep (Gal M) Y → HasBigAdjointImage M Y →
  ∃ Z : Fld, IsAvoidField L Z ∧ Yv ≤ Z ∧ ∀ L' : Fld, FieldTower₃ L L' → Fd L' → Fd (M ⊔ L') → LinearlyDisjointFromGalois L L' Z → HasBigAdjointImage (M ⊔ L') Y
def ExistsCrystallineCharacter (p : ℕ) [Fact p.Prime] : Prop := ∀ (K : Fld) (P : Ideal Zb) (j : Qb →+* Ql p), FiniteDimensional ℚ K →
  P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P → ∃ d > 0, ∀ δ : PadicHodge.Γ p → ℤ,
    (∀ γ, ∀ s ∈ PadicHodge.localGaloisComap j K P, δ (γ * s) = δ γ) → (∀ γ, (d : ℤ) ∣ δ γ) → ∃ δc : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ,
      PadicHodge.Crys (PadicHodge.localGaloisComap j K P) (ch1 δc) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j K P) (ch1 δc) ∧
      ∀ γ, PadicHodge.HasHT (PadicHodge.localGaloisComap j K P) (ch1 δc) γ {δ γ}
def CycUp : Prop := ∀ (p : ℕ) [Fact p.Prime] (L M : Fld), Fd L → FiniteDimensional ℚ M → GalOver L M →
  (∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M) → ∃ Z : Fld, IsAvoidField L Z ∧ M ≤ Z ∧
    ∀ L' : Fld, FieldTower₃ L L' → Fd L' → LinearlyDisjointFromGalois L L' Z → ∀ g ∈ Gal L', ∃ h ∈ CyclotomicTowerGalois p L', h⁻¹ * g ∈ Gal M
def ManyNonconjugateEmbeddingsAtPlace : Prop := ∀ (p m : ℕ) [Fact p.Prime] (P : Ideal Zb), P.IsMaximal → (p : Zb) ∈ P → ∃ N : Fld,
  FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ∀ K' : Fld, FiniteDimensional ℚ K' → loc K' P ≤ Gal N →
    ∃ S : Finset (Qb →+* Ql p), (∀ j ∈ S, PadicHodge.Ind j P) ∧ m ≤ S.card ∧
      ∀ j ∈ S, ∀ j' ∈ S, ∀ g ∈ Gal K', j' = j.comp (g : Qb →+* Qb) → j' = j
def TowerBaseChangeStep : Prop := ExistsCyclicTowerOfDegree → AutomorphyLifting.T.Tow → BcX → ProductAndInducedRepsExist → SemistableLocalLaws → CjX → SteinbergBlockUnramifiedPure → BigUpG → PurityAscent →
  IrrBigB → SphericalCrystallinePure → CrystallineExactWeights (fun n => n = 2) → (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p ∧ PadicHodge.T.WeilDeligneProperties p) → PolarisedDeformation.K.Fl → CycUp → ManyNonconjugateEmbeddingsAtPlace → DeRhamReciprocity.F.InducedTensorData.Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld)
  (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (b : Prop), 1 < n → Fd K → IsAvoidField K Y → IsRep (Gal K) r → SteinbergBlockData ι K Y e μ r b →
  Nonempty (St4 ι K Y e μ r b)
end T


def combinedWeightsAt {p n s : ℕ} [Fact p.Prime] (μ : HodgeTateWeightFamily p) (σM : Fin (2 * n) → G) (a b : Fin s → (Qb →+* Ql p) → ℤ) (k : Fin s → ℕ)
    (u : Fin (2 * n) → ℤ) (m G : ℕ) (j : Qb →+* Ql p) : Multiset ℤ :=
  multisetSumset (multisetSumset (μ j) (∑ i, (symPowerProductWeights₂ 0 a b k (j.comp (σM i : Qb →+* Qb))).map (· + u i))) (grid m G 0 0)

structure CharacterWeightData {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
    (d : St4 ι K Y e μ r b) (dv : Ideal Zb → ℕ) where
  G : ℕ
  wθ : ℤ
  aθ : (Qb →+* Ql p) → ℤ
  a' : (Qb →+* Ql p) → ℤ
  ν : HodgeTateWeightFamily p
  u : Ideal Zb → Fin (2 * n) → ℤ
  even : Even G
  inv : ∀ j, ∀ g ∈ Gal d.M'', aθ (j.comp (g : Qb →+* Qb)) = aθ j
  inv' : ∀ j, ∀ g ∈ Gal d.M', a' (j.comp (g : Qb →+* Qb)) = a' j
  weightsAdmissible : AutomorphyLifting.X.IsConjugateSymmetricWeights d.M'' wθ (fun j => {aθ j})
  weight_admissible : AutomorphyLifting.X.IsConjugateSymmetricWeights d.M' (AutomorphyLifting.E.hf (n * d.c) - e) (fun j => {a' j})
  hw : wθ + ∑ t, (d.k t : ℤ) * d.w t = AutomorphyLifting.E.hf (n * d.c)
  ch : WeightsSeparateCycles d.L d.M d.M'' (Fintype.card (Fin (2 * n) × Fin d.d₂)) aθ
  nu : ∀ j, ν j = Finset.univ.val.map fun z => a' (j.comp (d.σ' z : Qb →+* Qb))
  wt : ∀ j, multisetSumset (μ j) (ν j) = inducedWeights (productCosetRepresentatives d.σM d.σ₂) (symPowerProductWeights₂ aθ d.a d.b' d.k) j ∧ (multisetSumset (μ j) (ν j)).Nodup
  grd : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ (δ₁ δ₂ : (Qb →+* Ql p) → ℤ),
    (∀ j, ∀ g ∈ Gal d.L, δ₁ (j.comp (g : Qb →+* Qb)) = δ₁ j ∧ δ₂ (j.comp (g : Qb →+* Qb)) = δ₂ j) ∧
    (∀ j, (dv P : ℤ) ∣ δ₁ j ∧ (dv P : ℤ) ∣ δ₂ j) ∧
    (∀ j, PadicHodge.Ind j P → (∀ i, Finset.univ.val.map (fun y : Fin d.d₂ =>
        aθ (j.comp (productCosetRepresentatives d.σM d.σ₂ (i, y) : Qb →+* Qb))) =
        (multisetSumset (μ j) (grid (2 * d.D * n) G (δ₁ j) (δ₂ j))).map (· + u P i)) ∧
      ν j = multisetSumset (∑ i, (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb))).map (· + u P i))
        (grid (2 * d.D * n) G (δ₁ j) (δ₂ j))) ∧
    ∃ j₁ j₂, PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧
      (∀ x ∈ combinedWeightsAt μ d.σM d.a d.b' d.k (u P) (2 * d.D * n) G j₁, ∀ y ∈ combinedWeightsAt μ d.σM d.a d.b' d.k (u P) (2 * d.D * n) G j₁,
        x + δ₁ j₁ < y + δ₂ j₁) ∧
      ∀ x ∈ combinedWeightsAt μ d.σM d.a d.b' d.k (u P) (2 * d.D * n) G j₂, ∀ y ∈ combinedWeightsAt μ d.σM d.a d.b' d.k (u P) (2 * d.D * n) G j₂,
        y + δ₂ j₂ < x + δ₁ j₂
  clθ : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ i, ∃ (S : Finset (Fin d.d₂)) (j₁ j₂ : Qb →+* Ql p),
    PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
    (∀ x ∈ S, ∀ y ∉ S, aθ (j₁.comp (productCosetRepresentatives d.σM d.σ₂ (i, x) : Qb →+* Qb)) <
      aθ (j₁.comp (productCosetRepresentatives d.σM d.σ₂ (i, y) : Qb →+* Qb))) ∧
    ∀ x ∈ S, ∀ y ∉ S, aθ (j₂.comp (productCosetRepresentatives d.σM d.σ₂ (i, y) : Qb →+* Qb)) <
      aθ (j₂.comp (productCosetRepresentatives d.σM d.σ₂ (i, x) : Qb →+* Qb))
  clη : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ (S : Finset (Fin d.c)) (j₁ j₂ : Qb →+* Ql p),
    PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
    (∀ x ∈ S, ∀ y ∉ S, a' (j₁.comp (d.σ' x : Qb →+* Qb)) < a' (j₁.comp (d.σ' y : Qb →+* Qb))) ∧
    ∀ x ∈ S, ∀ y ∉ S, a' (j₂.comp (d.σ' y : Qb →+* Qb)) < a' (j₂.comp (d.σ' x : Qb →+* Qb))

namespace T
def ExistsGridWeights : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (b : Prop) (d : St4 ι K Y e μ r b) (dv : Ideal Zb → ℕ) (G₀ : (Ideal Zb → Fin (2 * n) → ℤ) → ℕ), 1 < n →
  DworkFamily.IsRegularHodgeTate n μ → (∀ P, 0 < dv P) → (∀ P, ∀ g ∈ Gal d.L, dv (g • P) = dv P) → ∃ w : CharacterWeightData d dv, G₀ w.u ≤ w.G
def DecompositionTowerExists : Prop := AutomorphyLifting.T.Tow → BcX → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (dv : Ideal Zb → ℕ) (w : CharacterWeightData d dv) (N : Fld), 1 < n →
  IsAvoidField K Y → FiniteDimensional ℚ N → ∃ (d' : St4 ι K Y e μ r b) (w' : CharacterWeightData d' dv) (hs : d'.s = d.s) (hD : d'.D = d.D) (h₂ : d'.d₂ = d.d₂),
    d.L ≤ d'.L ∧ d.M'' ≤ d'.M'' ∧ d.M' ≤ d'.M' ∧ d'.c = d.c ∧
    FieldTower₃ d.L d'.L ∧ FieldTower₃ d.M'' d'.M'' ∧ FieldTower₃ d.M' d'.M' ∧
    (∀ t, d'.Yb t = d.Yb (Fin.cast hs t) ∧ d'.k t = d.k (Fin.cast hs t) ∧ d'.a t = d.a (Fin.cast hs t) ∧
      d'.b' t = d.b' (Fin.cast hs t) ∧ d'.w t = d.w (Fin.cast hs t)) ∧ HEq d'.Z₀ d.Z₀ ∧
    (∀ i, (d.σM i)⁻¹ * d'.σM i ∈ Gal d.M) ∧ (∀ y, (d.σ₂ (Fin.cast h₂ y))⁻¹ * d'.σ₂ y ∈ Gal d.M'') ∧
    (∀ z z', z'.val = z.val → (d.σ' z')⁻¹ * d'.σ' z ∈ Gal d.M') ∧
    w'.u = w.u ∧ w'.aθ = w.aθ ∧ w'.a' = w.a' ∧ w'.wθ = w.wθ ∧ w'.G = w.G ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc d'.L P ≤ Gal N
def RelTr : Prop := SemistableLocalLaws → ∀ (p : ℕ) [Fact p.Prime], RelationConjugationSumLaws p → ∀ (N : ℕ) (ι : Ql p ≃+* ℂ) (L : Fld)
  (B R : Rep N (Ol p)), Fd L → IsRep (Gal L) B → IsRep (Gal L) R →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ g ∈ Gal L, RelAtS ι (g • P) B R) →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RelAtS ι P B R
def WeightsAndCharactersStep : Prop := DeRhamReciprocity.F.InducedTensorData.Hyp → ExistsGridWeights → DecompositionTowerExists → RelTr → SemistableLocalLaws → SymmetricPowerProductSign → JordanTypeSymmetricPowerTensor → JordanTypeTensorInduced → TensorInducedUnramified.TensorInducedPolarisedOfGalois → SphericalCrystallinePure → AlgebraicCharacterPure →
  (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) → AutomorphyLifting.T.Tow → (∀ (p : ℕ) [Fact p.Prime], ExistsCrystallineCharacter p) →
  (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) →
  (∀ (p : ℕ) [Fact p.Prime], LocRel2 p ∧ RelationConjugationSumLaws p) → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld)
  (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (b : Prop), 1 < n → Fd K → IsAvoidField K Y → DworkFamily.IsRegularHodgeTate n μ → St4 ι K Y e μ r b →
  Nonempty (SemistableTensorInductionData ι K Y e μ r b)

structure SemistableTensorInductionHypotheses : Prop where
  rd : DeRhamReciprocity.F.InducedTensorData.Hyp
  mono : ∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.X.Mono p
  localRelationLaws : ∀ (p : ℕ) [Fact p.Prime], LocRel2 p ∧ RelationConjugationSumLaws p
  locs : SemistableLocalLaws
  steinbergBlocks₂ : StF
  steinbergConj : SteinbergConjugateBaseChange
  separation₂ : SeparationByMonodromyOrWeightGap
  polarisationQ : SymmetricPowerProductSign
  cjx : CjX
  tow : AutomorphyLifting.T.Tow
  jordanType_symmetricPower_tensor : JordanTypeSymmetricPowerTensor
  jordanType_tensorInduced : JordanTypeTensorInduced
  tensorInduced_polarised : TensorInducedUnramified.TensorInducedPolarisedOfGalois
  n0 : ExistsSemistableExtension
  steinbergSizeCount₂ : SteinbergSizeCount
  fieldExists : ExistsCyclicTowerOfDegree
  gridWeights : ExistsGridWeights
  bc4 : DecompositionTowerExists
  relationTransport : RelTr
  steinbergUnramifiedPure : SteinbergBlockUnramifiedPure
  bigImageAscent : BigUpG
  purityAscent₂ : PurityAscent
  irreducibleBig : IrrBigB
  matX_holds : SphericalCrystallinePure
  crystallineExactWeights₂ : CrystallineExactWeights (fun n => n = 2)
  lawL_holds : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p
  lawW_holds : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.WeilDeligneProperties p
  chp : AlgebraicCharacterPure
  trans : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p
  cycup : CycUp
  embN_holds : ManyNonconjugateEmbeddingsAtPlace
  crystallineCharacter : ∀ (p : ℕ) [Fact p.Prime], ExistsCrystallineCharacter p

def SemistableFillerData : Prop := SemistableTensorInductionHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (b : Prop), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → DrW K μ r → DworkFamily.IsRegularHodgeTate n μ →
  AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r → IsJordanTypeUniform K r → (b → IsSymmetricallyPolarised K e r) → Nonempty (SemistableTensorInductionData ι K Y e μ r b)
def SemistableFillerAssembly : Prop := SemistableExtensionStep → SteinbergBlockStep → TowerBaseChangeStep → WeightsAndCharactersStep → SemistableFillerData

theorem semistableFiller_assembly : SemistableFillerAssembly := by
  intro h1 h2 h4 h5 H p n _ ι K Y e μ r b hn hK hmu hav hr hu hdr hreg hwok hih hsym htys polarization_condition
  obtain ⟨d1⟩ := h1 H.rd.pre H.n0 H.crystallineExactWeights₂ H.locs H.lawL_holds p n ι K Y e μ r b (H.mono p) hn hK hmu hav hr hu hdr hreg hwok hih hsym htys polarization_condition
  obtain ⟨d2⟩ := h2 H.steinbergBlocks₂ H.steinbergConj H.separation₂ H.steinbergSizeCount₂ H.matX_holds H.locs (fun p _ => ⟨H.lawL_holds p, H.lawW_holds p⟩) p n ι K Y e μ r b hn d1
  obtain ⟨d4⟩ := h4 H.fieldExists H.tow H.rd.bcx H.rd.productAndInducedReps H.locs H.cjx H.steinbergUnramifiedPure H.bigImageAscent H.purityAscent₂ H.irreducibleBig H.matX_holds H.crystallineExactWeights₂ (fun p _ => ⟨H.lawL_holds p, H.lawW_holds p⟩) H.rd.fl H.cycup H.embN_holds H.rd p n ι K Y e μ r b hn hK hav hr d2
  exact h5 H.rd H.gridWeights H.bc4 H.relationTransport H.locs H.polarisationQ H.jordanType_symmetricPower_tensor H.jordanType_tensorInduced H.tensorInduced_polarised H.matX_holds H.chp H.trans H.tow H.crystallineCharacter H.lawL_holds H.localRelationLaws p n ι K Y e μ r b hn hK hav hreg d4
end T

end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace CharacterDataTowerLift
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
variable {p : ℕ} [Fact p.Prime]

theorem le_of_tower₄ {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨d, s⟩ := hs
    exact ih.trans s.2.2.2.1

theorem spl_up {L M : Fld} {P : Ideal Zb} (hLM : L ≤ M) (hs : Spl L P) (hl : loc L P ≤ Gal M) : Spl M P := by
  intro g hg
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  have h3 : g ∈ Gal (kp L) := IntermediateField.fixingSubgroup_antitone (inf_le_inf_right _ hLM) h2
  have h4 : g ∈ Gal L := hs (Subgroup.mem_inf.2 ⟨h1, h3⟩)
  exact hl (Subgroup.mem_inf.2 ⟨h1, h4⟩)

theorem hasJordanType_one_of_character (hZ : SphericalLocalCompatibility₂) {ι : Ql p ≃+* ℂ} {K : Fld} [NumberField K] {e : ℤ} {μ : HodgeTateWeightFamily p} {θ : G → (Ol p)ˣ}
    {χ : Cusp K (Fin 1)} (hK : Fd K) (ha : Aut K ι e μ (c1 θ) χ) (Q : Ideal Zb) (hQ : Q.IsMaximal)
    (hq : (p : Zb) ∉ Q) : HasJordanType K Q (c1 θ) {1} := by
  obtain ⟨N, -, fN, hU, -⟩ := (hZ p 1 ι K e μ (c1 θ) χ one_pos hK ha (WeightFamilyOverP.irr_one _ _) Q hQ hq).2 rfl
  refine ⟨fun hNZ => ?_, fun _ => rfl⟩
  exfalso
  obtain ⟨g, hg, hne⟩ := hNZ N fN
  obtain ⟨⟨hI, -⟩, hN⟩ := Subgroup.mem_inf.1 hg
  exact hne (hU g (Subgroup.mem_inf.2 ⟨hI, hN⟩))

structure TowerCharacterProperties (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ) (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ)
    (χ : Cusp K (Fin 1)) : Prop where
  aut : Aut K ι e (fun j => {a j}) (c1 θ) χ
  pol : IsSymmetricallyPolarised K e (c1 θ)
  pcr : IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ)
  rep : IsRep (Gal K) (c1 θ)
  sph : IsSphericalOverP p χ
  cris : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.cris 1 p K P (c1 θ)
  off : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → HasJordanType K Q (c1 θ) {1} ∧ ChW ι K Q θ e

theorem exists_towerCharacterProperties (hH : InducedTensorData.Hyp) (hC : AlgebraicCharacterPure) {ι : Ql p ≃+* ℂ} {K K' N : Fld} [NumberField K] [NumberField K']
    {e : ℤ} {a : (Qb →+* Ql p) → ℤ} {θ : G → (Ol p)ˣ} {χ : Cusp K (Fin 1)} (hK : Fd K) (hK' : Fd K')
    (tw : FieldTower₃ K K') (aut : Aut K ι e (fun j => {a j}) (c1 θ) χ) (pol : IsSymmetricallyPolarised K e (c1 θ))
    (pcr : IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ))
    (htw : ∀ (K' : Fld) [NumberField K'] (χ' : Cusp K' (Fin 1)), FieldTower₃ K K' → Aut K' ι e (fun j => {a j}) (c1 θ) χ' →
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc K' P ≤ Gal N → Sph χ' P ∧ PadicHodge.D.cris 1 p K' P (c1 θ))
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc K' P ≤ Gal N) :
    ∃ χ' : Cusp K' (Fin 1), TowerCharacterProperties ι K' e a θ χ' := by
  have le := le_of_tower₄ tw
  obtain ⟨χ', aut', -⟩ := hH.bcx p 1 ι K K' e (fun j => {a j}) (c1 θ) χ one_pos hK hK' le aut
    (WeightFamilyOverP.irr_one _ _)
  refine ⟨χ', aut', WeightFamilyOverP.polS_mono le pol,
    CrystallineTensorStep.isPotCrystallineWithWeights_res hK.1.fd hK'.1.fd le aut.att.1 pcr, aut'.att.1,
    fun P hP hp => (htw K' χ' tw aut' P hP hp (hloc P hP hp)).1,
    fun P hP hp => (htw K' χ' tw aut' P hP hp (hloc P hP hp)).2,
    fun Q hQ hq => ⟨hasJordanType_one_of_character hH.sphericalLocalCompatibility₃ hK' aut' Q hQ hq, (hC p ι K' e a θ hK').1 χ' aut' Q hQ hq⟩⟩

end CharacterDataTowerLift
end SemistableCompatibility

end
end
section

open scoped Matrix Topology
open PadicHodge

namespace SemistableCompatibility
namespace InnerConjugationRelation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open RestrictedTypeWeight TensorRepresentationFamily

def cstK (Y : GL (Fin n) (Qp p)) : ℝ := (∑ i, ∑ k, ‖Y.val i k‖ + 1) * (∑ l, ∑ j, ‖Y⁻¹.val l j‖ + 1)

theorem cstK_pos (Y : GL (Fin n) (Qp p)) : 0 < cstK Y := by
  unfold cstK; positivity

theorem conj_sub (Y : GL (Fin n) (Qp p)) (A : Matrix (Fin n) (Fin n) (Qp p)) :
    Y.val * A * Y⁻¹.val - 1 = Y.val * (A - 1) * Y⁻¹.val := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Y.mul_inv]

theorem conj_near (Y : GL (Fin n) (Qp p)) {A : Matrix (Fin n) (Fin n) (Qp p)} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ a b, ‖(A - 1) a b‖ ≤ ε) (i j : Fin n) : ‖(Y.val * A * Y⁻¹.val - 1) i j‖ ≤ cstK Y * ε := by
  rw [conj_sub, Matrix.mul_apply]
  have h1 : ∀ l, ‖(Y.val * (A - 1)) i l‖ ≤ (∑ k, ‖Y.val i k‖) * ε := fun l => by
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hA k l) (norm_nonneg _)
  have h2 : ‖∑ l, (Y.val * (A - 1)) i l * Y⁻¹.val l j‖ ≤ (∑ k, ‖Y.val i k‖) * ε * ∑ l, ‖Y⁻¹.val l j‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h1 l) (norm_nonneg _)
  refine h2.trans ?_
  have s1 : ∑ k, ‖Y.val i k‖ ≤ ∑ i, ∑ k, ‖Y.val i k‖ + 1 := by
    have := Finset.single_le_sum (f := fun i => ∑ k, ‖Y.val i k‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  have s2 : ∑ l, ‖Y⁻¹.val l j‖ ≤ ∑ l, ∑ j, ‖Y⁻¹.val l j‖ + 1 := by
    have : ∑ l, ‖Y⁻¹.val l j‖ ≤ ∑ l, ∑ j, ‖Y⁻¹.val l j‖ := Finset.sum_le_sum fun l _ =>
      Finset.single_le_sum (f := fun j => ‖Y⁻¹.val l j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    linarith
  have n2 : 0 ≤ ∑ l, ‖Y⁻¹.val l j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have n1 : 0 ≤ ∑ i, ∑ k, ‖Y.val i k‖ + 1 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
  have hc : (∑ k, ‖Y.val i k‖) * ∑ l, ‖Y⁻¹.val l j‖ ≤ cstK Y := mul_le_mul s1 s2 n2 n1
  calc (∑ k, ‖Y.val i k‖) * ε * ∑ l, ‖Y⁻¹.val l j‖ = ((∑ k, ‖Y.val i k‖) * ∑ l, ‖Y⁻¹.val l j‖) * ε := by ring
    _ ≤ cstK Y * ε := mul_le_mul_of_nonneg_right hc hε

theorem coe_alg (x : Qp p) : (x : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] x := by
  rw [UniformSpace.Completion.algebraMap_def]; rfl

theorem conj_mem {X : Type} {𝒜 : Subalgebra (Qp p) (X → ℂ_[p])} (Y : GL (Fin n) (Qp p))
    {A : X → Matrix (Fin n) (Fin n) (Qp p)} (h : ∀ a b, (fun x => ((A x a b : Qp p) : ℂ_[p])) ∈ 𝒜) (i j : Fin n) :
    (fun x => (((Y.val * A x * Y⁻¹.val) i j : Qp p) : ℂ_[p])) ∈ 𝒜 := by
  have e : (fun x => (((Y.val * A x * Y⁻¹.val) i j : Qp p) : ℂ_[p])) =
      ∑ l, ∑ k, (Y.val i k * Y⁻¹.val l j) • fun x => ((A x k l : Qp p) : ℂ_[p]) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [Matrix.mul_apply, coe_alg, map_sum, map_mul, Algebra.smul_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact Subalgebra.sum_mem _ fun l _ => Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (h k l) _

theorem int_near {H : Subgroup (Γ p)} {σ : LRep p n} (h : IsRepL H σ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ IsIntegralRepOn (H ⊓ U) σ := by
  have hp : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨U, u1, u2⟩ := near_one h _ hp
  exact ⟨U, u1, fun g hg i j => int_of_near (u2 g hg.2 hg.1 i j)⟩

theorem conjN_conj (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {J : Matrix (Fin n) (Fin n) ℤ} (Y : GL (Fin n) (Qp p)) {a b : LRep p n}
    (h : AreLatticesInSemistableOfType J a b) : AreLatticesInSemistableOfType J (cjL Y a) (cjL Y b) := by
  obtain ⟨H, Z, h1, h0, h2, h3, h4⟩ := h
  have Ra := res1 hL Y h1.1.1 le_rfl (ρ := a) (ρ' := cjL Y a) fun g _ => rfl
  have Rb := res1 hL (Y * Z) h1.1.1 le_rfl (ρ := a) (ρ' := cjL Y b) fun g hg => by
    rw [cjL, h4 g hg]; group
  obtain ⟨U, u1, u2⟩ := int_near (Ra.1 h1).1
  obtain ⟨V, v1, v2⟩ := int_near (Rb.1 h1).1
  have ho : IsOpen ((H ⊓ U ⊓ V : Subgroup (Γ p)) : Set (Γ p)) := (h1.1.1.inter u1).inter v1
  have le : H ⊓ U ⊓ V ≤ H := inf_le_left.trans inf_le_left
  have R := localConditions_restrict_subgroup (ρ := cjL Y a) hL ho le
  refine ⟨H ⊓ U ⊓ V, Y * Z * Y⁻¹, R.1 (Ra.1 h1), R.2.2.1 _ (Ra.2.2.1 _ h0), fun g hg => u2 g hg.1,
    fun g hg => v2 g ⟨hg.1.1, hg.2⟩, fun g hg => ?_⟩
  rw [cjL, cjL, h4 g (le hg)]; group

theorem famN_conj (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) {J : Matrix (Fin n) (Fin n) ℤ} (Y : GL (Fin n) (Qp p))
    {a b : LRep p n} (h : AreInIrreducibleFamilyOfType J a b) : AreInIrreducibleFamilyOfType J (cjL Y a) (cjL Y b) := by
  obtain ⟨H₀, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hp : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hK := cstK_pos Y
  obtain ⟨U, u1, u2⟩ := h5 _ (div_pos hp hK)
  have ho : IsOpen ((H₀ ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := (h6 x).1.1.1.inter u1
  have le : H₀ ⊓ U ≤ H₀ := inf_le_left
  refine ⟨H₀ ⊓ U, X, 𝒜, fun z => cjL Y (r z), M, x, y, h1, h2,
    fun g hg i j => conj_mem Y (A := fun z => (r z g).val) (h3 g (le hg)) i j, fun z g hg i j => ?_,
    fun ε hε => ?_, fun z => ?_, congrArg (cjL Y) h7, congrArg (cjL Y) h8⟩
  · have := conj_near Y (div_pos hp hK).le (u2 g hg.2 hg.1 z) i j
    rwa [mul_div_cancel₀ _ hK.ne'] at this
  · obtain ⟨V, v1, v2⟩ := h5 _ (div_pos hε hK)
    refine ⟨V, v1, fun g hg hgK z i j => ?_⟩
    have := conj_near Y (div_pos hε hK).le (v2 g hg (le hgK) z) i j
    rwa [mul_div_cancel₀ _ hK.ne'] at this
  · have R := res1 hL Y ho le (ρ := r z) (ρ' := cjL Y (r z)) fun g _ => rfl
    obtain ⟨k1, k0, k2, k3⟩ := h6 z
    exact ⟨R.1 k1, R.2.2.1 _ k0, R.2.1 k2, fun γ => ((R.2.2.2 (isHodgeTateLocal_of_semistable hL hN k1)).2 γ _).1 (k3 γ)⟩

theorem relN_conj (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) {J : Matrix (Fin n) (Fin n) ℤ} (Y : GL (Fin n) (Qp p))
    {ρ ρ' : LRep p n} (h : OrbitConnected J ρ ρ') : OrbitConnected J (cjL Y ρ) (cjL Y ρ') := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.elim (fun h => .inl (conjN_conj hL Y h)) fun h => .inr (famN_conj hL hN Y h))

def cjS (s : Γ p) (H : Subgroup (Γ p)) : Subgroup (Γ p) := H.comap (MulAut.conj s⁻¹).toMonoidHom

theorem mem_conjSubgroup_iff₆ {s g : Γ p} {H : Subgroup (Γ p)} : g ∈ cjS s H ↔ s⁻¹ * g * s ∈ H := by
  simp [cjS]

theorem isOpen_conjSubgroup (s : Γ p) {H : Subgroup (Γ p)} (h : IsOpen (H : Set (Γ p))) : IsOpen (cjS s H : Set (Γ p)) := by
  have c : Continuous fun g : Γ p => s⁻¹ * g * s := by fun_prop
  rw [show (cjS s H : Set (Γ p)) = (fun g => s⁻¹ * g * s) ⁻¹' H from Set.ext fun g => mem_conjSubgroup_iff₆]
  exact h.preimage c

theorem local_properties_inner_conj (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {H H' : Subgroup (Γ p)} (s : Γ p) {ρ : LRep p n} (ho : IsOpen (H' : Set (Γ p)))
    (hle : ∀ g ∈ H', s⁻¹ * g * s ∈ H) :
    (SSt H ρ → SSt H' (inL s ρ)) ∧ (DeR H ρ → DeR H' (inL s ρ)) ∧ (∀ J, TyL J H ρ → TyL J H' (inL s ρ)) ∧
    (IsHodgeTateLocal H ρ → ∀ γ M, HasHT H ρ (γ * s) M ↔ HasHT H' (inL s ρ) γ M) := by
  have R := hL.res n H H' ρ (inL s ρ) 1 s ho hle (by simp [inL])
  exact ⟨R.2.1, R.2.2.1, fun J ⟨r, hr⟩ => ⟨_, R.2.2.2.2 r _ hr⟩, fun h => (R.2.2.2.1 h).2⟩

theorem conjN_inner_conj (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {J : Matrix (Fin n) (Fin n) ℤ} (s : Γ p) {a b : LRep p n}
    (h : AreLatticesInSemistableOfType J a b) : AreLatticesInSemistableOfType J (inL s a) (inL s b) := by
  obtain ⟨H, Z, h1, h0, h2, h3, h4⟩ := h
  have R := local_properties_inner_conj hL s (ρ := a) (isOpen_conjSubgroup s h1.1.1) fun g hg => mem_conjSubgroup_iff₆.1 hg
  exact ⟨cjS s H, Z, R.1 h1, R.2.2.1 _ h0, fun g hg => h2 _ (mem_conjSubgroup_iff₆.1 hg), fun g hg => h3 _ (mem_conjSubgroup_iff₆.1 hg),
    fun g hg => h4 _ (mem_conjSubgroup_iff₆.1 hg)⟩

theorem famN_inL (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) {J : Matrix (Fin n) (Fin n) ℤ} (s : Γ p) {a b : LRep p n}
    (h : AreInIrreducibleFamilyOfType J a b) : AreInIrreducibleFamilyOfType J (inL s a) (inL s b) := by
  obtain ⟨H₀, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have ho := isOpen_conjSubgroup s (h6 x).1.1.1
  refine ⟨cjS s H₀, X, 𝒜, fun z => inL s (r z), fun γ => M (γ * s), x, y, h1, h2,
    fun g hg => h3 _ (mem_conjSubgroup_iff₆.1 hg), fun z g hg => h4 z _ (mem_conjSubgroup_iff₆.1 hg), fun ε hε => ?_, fun z => ?_,
    congrArg (inL s) h7, congrArg (inL s) h8⟩
  · obtain ⟨V, v1, v2⟩ := h5 ε hε
    exact ⟨cjS s V, isOpen_conjSubgroup s v1, fun g hg hgH z => v2 _ (mem_conjSubgroup_iff₆.1 hg) (mem_conjSubgroup_iff₆.1 hgH) z⟩
  · have R := local_properties_inner_conj hL s (ρ := r z) ho fun g hg => mem_conjSubgroup_iff₆.1 hg
    obtain ⟨k1, k0, k2, k3⟩ := h6 z
    exact ⟨R.1 k1, R.2.2.1 _ k0, R.2.1 k2, fun γ => (R.2.2.2 (isHodgeTateLocal_of_semistable hL hN k1) γ _).1 (k3 (γ * s))⟩

theorem relN_inL (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) {J : Matrix (Fin n) (Fin n) ℤ} (s : Γ p)
    {ρ ρ' : LRep p n} (h : OrbitConnected J ρ ρ') : OrbitConnected J (inL s ρ) (inL s ρ') := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.elim (fun h => .inl (conjN_inner_conj hL s h)) fun h => .inr (famN_inL hL hN s h))
end
end InnerConjugationRelation
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge Matrix

namespace SemistableCompatibility
namespace BlockSumMatrices
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ}
open KroneckerProductRank RestrictedTypeWeight TensorRepresentationFamily InnerConjugationRelation

section ring
variable {R : Type} [CommRing R]

theorem bsum_apply_eq_fromBlocks (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R) (i j : Fin (n + n')) :
    reindexedBlockSum A B i j = fromBlocks A 0 0 B (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := rfl

theorem blockSum_mul₂ (A C : Matrix (Fin n) (Fin n) R) (B D : Matrix (Fin n') (Fin n') R) :
    reindexedBlockSum A B * reindexedBlockSum C D = reindexedBlockSum (A * C) (B * D) := by
  simp [reindexedBlockSum, fromBlocks_multiply]

theorem blockSum_one₂ : reindexedBlockSum (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n') (Fin n') R) = 1 := by
  simp [reindexedBlockSum]

theorem blockSum_pow (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R) (i : ℕ) :
    reindexedBlockSum A B ^ i = reindexedBlockSum (A ^ i) (B ^ i) := by
  induction i with
  | zero => simp [blockSum_one₂]
  | succ i ih => rw [pow_succ, ih, blockSum_mul₂, pow_succ, pow_succ]

theorem blockSum_map₃ {S : Type} [CommRing S] (f : R →+* S) (A : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin n') (Fin n') R) : (reindexedBlockSum A B).map f = reindexedBlockSum (A.map f) (B.map f) := by
  ext i j
  simp only [Matrix.map_apply, bsum_apply_eq_fromBlocks]
  generalize finSumFinEquiv.symm i = u
  generalize finSumFinEquiv.symm j = v
  rcases u with a | a <;> rcases v with b | b <;> simp

theorem bsum_sub_one_eq_bsum (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R) :
    reindexedBlockSum A B - 1 = reindexedBlockSum (A - 1) (B - 1) := by
  have e : (1 : Matrix (Fin (n + n')) (Fin (n + n')) R) = reindexedBlockSum 1 1 := blockSum_one₂.symm
  rw [e]
  ext i j
  simp only [Matrix.sub_apply, bsum_apply_eq_fromBlocks]
  generalize finSumFinEquiv.symm i = u
  generalize finSumFinEquiv.symm j = v
  rcases u with a | a <;> rcases v with b | b <;> simp

def blockSumUnit (a : GL (Fin n) R) (b : GL (Fin n') R) : GL (Fin (n + n')) R :=
  ⟨reindexedBlockSum a.val b.val, reindexedBlockSum a⁻¹.val b⁻¹.val, by rw [blockSum_mul₂, Units.mul_inv, Units.mul_inv, blockSum_one₂],
    by rw [blockSum_mul₂, Units.inv_mul, Units.inv_mul, blockSum_one₂]⟩

theorem blockSumUnit_val₂ (a : GL (Fin n) R) (b : GL (Fin n') R) : (blockSumUnit a b).val = reindexedBlockSum a.val b.val := rfl

theorem blockSumUnit_inv (a : GL (Fin n) R) (b : GL (Fin n') R) : (blockSumUnit a b)⁻¹.val = reindexedBlockSum a⁻¹.val b⁻¹.val := rfl
end ring

theorem rank_blk {F : Type} [Field F] (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n') (Fin n') F) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  obtain ⟨V, U, d, hV, hU, h⟩ := diag_form A
  obtain ⟨V', U', d', hV', hU', h'⟩ := diag_form B
  have e1 : A.rank = (diagonal d).rank := by
    rw [← h, rank_mul_eq_left_of_isUnit_det _ _ hU, rank_mul_eq_right_of_isUnit_det _ _ hV]
  have e1' : B.rank = (diagonal d').rank := by
    rw [← h', rank_mul_eq_left_of_isUnit_det _ _ hU', rank_mul_eq_right_of_isUnit_det _ _ hV']
  have k1 : IsUnit (fromBlocks V 0 0 V').det := by rw [det_fromBlocks_zero₂₁]; exact hV.mul hV'
  have k2 : IsUnit (fromBlocks U 0 0 U').det := by rw [det_fromBlocks_zero₂₁]; exact hU.mul hU'
  have e2 : fromBlocks V 0 0 V' * fromBlocks A 0 0 B * fromBlocks U 0 0 U' = diagonal (Sum.elim d d') := by
    rw [fromBlocks_multiply, fromBlocks_multiply, ← fromBlocks_diagonal]
    simp [h, h']
  have e3 := congrArg Matrix.rank e2
  rw [rank_mul_eq_left_of_isUnit_det _ _ k2, rank_mul_eq_right_of_isUnit_det _ _ k1, rank_diagonal] at e3
  rw [e3, e1, e1', rank_diagonal, rank_diagonal, Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  rfl

theorem rank_pow_blockSum (J : Matrix (Fin n) (Fin n) ℤ) (J' : Matrix (Fin n') (Fin n') ℤ) (i : ℕ) :
    rkJ (reindexedBlockSum J J') i = rkJ J i + rkJ J' i := by
  rw [rkJ, rkJ, rkJ, blockSum_map₃, blockSum_pow, reindexedBlockSum, rank_reindex, rank_blk]

theorem norm_bsum_apply_le {A : Matrix (Fin n) (Fin n) (Qp p)} {B : Matrix (Fin n') (Fin n') (Qp p)} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ a b, ‖A a b‖ ≤ c) (hB : ∀ a b, ‖B a b‖ ≤ c) (i j : Fin (n + n')) : ‖reindexedBlockSum A B i j‖ ≤ c := by
  rw [bsum_apply_eq_fromBlocks]
  generalize finSumFinEquiv.symm i = u
  generalize finSumFinEquiv.symm j = v
  rcases u with a | a <;> rcases v with b | b <;> simp [hA, hB, hc]

theorem const_mem {X : Type} (𝒜 : Subalgebra (Qp p) (X → ℂ_[p])) (c : Qp p) :
    (fun _ : X => (c : ℂ_[p])) ∈ 𝒜 := by
  have e : (fun _ : X => (c : ℂ_[p])) = algebraMap (Qp p) (X → ℂ_[p]) c := funext fun _ => coe_alg c
  rw [e]; exact 𝒜.algebraMap_mem c

theorem bsum_entry_mem {X : Type} {𝒜 : Subalgebra (Qp p) (X → ℂ_[p])} {A : X → Matrix (Fin n) (Fin n) (Qp p)}
    {B : X → Matrix (Fin n') (Fin n') (Qp p)} (hA : ∀ a b, (fun x => ((A x a b : Qp p) : ℂ_[p])) ∈ 𝒜)
    (hB : ∀ a b, (fun x => ((B x a b : Qp p) : ℂ_[p])) ∈ 𝒜) (i j : Fin (n + n')) :
    (fun x => ((reindexedBlockSum (A x) (B x) i j : Qp p) : ℂ_[p])) ∈ 𝒜 := by
  simp only [bsum_apply_eq_fromBlocks]
  generalize finSumFinEquiv.symm i = u
  generalize finSumFinEquiv.symm j = v
  rcases u with a | a <;> rcases v with b | b
  · exact hA a b
  · exact const_mem 𝒜 0
  · exact const_mem 𝒜 0
  · exact hB a b

def directSumRep₂ (ρ : LRep p n) (σ : LRep p n') : LRep p (n + n') := fun g => blockSumUnit (ρ g) (σ g)

theorem sR_val (ρ : LRep p n) (σ : LRep p n') (g : Γ p) : (directSumRep₂ ρ σ g).val = reindexedBlockSum (ρ g).val (σ g).val := rfl

theorem eq_sR {ρ : LRep p n} {σ : LRep p n'} {τ : LRep p (n + n')} (h : IsSum Set.univ ρ σ τ) : τ = directSumRep₂ ρ σ :=
  funext fun g => Units.ext (h g trivial)

theorem semistable_jordanType_directSumRep (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {J' : Matrix (Fin n') (Fin n') ℤ}
    {K : Subgroup (Γ p)} {σ : LRep p n'} (s : SSt K σ) (tσ : TyL J' K σ) {a : LRep p n} (sa : SSt K a)
    (ta : TyL J K a) : SSt K (directSumRep₂ a σ) ∧ TyL (reindexedBlockSum J J') K (directSumRep₂ a σ) ∧ SSt K (directSumRep₂ σ a) ∧
      TyL (reindexedBlockSum J' J) K (directSumRep₂ σ a) := by
  obtain ⟨r, hr⟩ := ta
  obtain ⟨r', hr'⟩ := tσ
  refine ⟨(hN.sum n n' K a σ (directSumRep₂ a σ) (fun g _ => rfl)).1.2 ⟨sa, s⟩, ⟨fun g => reindexedBlockSum (r g) (r' g), ?_⟩,
    (hN.sum n' n K σ a (directSumRep₂ σ a) (fun g _ => rfl)).1.2 ⟨s, sa⟩, ⟨fun g => reindexedBlockSum (r' g) (r g), ?_⟩⟩
  · rw [blockSum_map₃]; exact hD.sum n n' K a σ _ r _ r' _ (fun g _ => rfl) hr hr'
  · rw [blockSum_map₃]; exact hD.sum n' n K σ a _ r' _ r _ (fun g _ => rfl) hr' hr
end
end BlockSumMatrices
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge Polynomial Filter

namespace SemistableCompatibility
namespace LowWeightSumCharacters
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem take_ofFn_sum : ∀ {N : ℕ} (W : Fin N → ℤ) (i : ℕ),
    ((List.ofFn W).take i).sum = ∑ l : Fin N, if l.val < i then W l else 0
  | 0, W, i => by simp
  | N + 1, W, 0 => by simp
  | N + 1, W, i + 1 => by
    rw [List.ofFn_succ, List.take_succ_cons, List.sum_cons, take_ofFn_sum (fun l => W l.succ) i,
      Fin.sum_univ_succ]
    simp [Fin.val_succ]

theorem lowSum_mono {N : ℕ} (W : Fin N → ℤ) (hW : StrictMono W) (i : ℕ) :
    lowSum (Finset.univ.val.map W) i = ∑ l : Fin N, if l.val < i then W l else 0 := by
  have e1 : (Finset.univ.val.map W).sort (· ≤ ·) = List.ofFn W := by
    refine List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE (List.sortedLE_ofFn_iff.2 hW.monotone) ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Fin.univ_val_map]
  unfold lowSum
  rw [e1, take_ofFn_sum]

section facts
variable (p)
def ResidueDegreeFixesTeichmuller : Prop := ∀ (H : Subgroup (Γ p)) (f : ℕ), IsOpen (H : Set (Γ p)) → PeriodModule.RDx H f → ExD H f
def TwistWeilDeligne : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ ρj : LRep p n) (j : ℤ) (r : Γ p → Matrix (Fin n) (Fin n) (Qp p))
  (N : Matrix (Fin n) (Fin n) (Qp p)), (∀ g ∈ H, (ρj g).val = ((epsL g ^ j : (Qp p)ˣ) : Qp p) • (ρ g).val) →
  IsWeilDeligneRepOf H ρ r N → ∃ r' : Γ p → Matrix (Fin n) (Fin n) (Qp p), IsWeilDeligneRepOf H ρj r' N ∧
    ∀ g ∈ H, ∀ a b, Deg g a b → r' g = (p : Qp p) ^ (j * ((a : ℤ) - b)) • r g
def CyclotomicTwistSemistable : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ ρj : LRep p n) (j : ℤ),
  (∀ g ∈ H, (ρj g).val = ((epsL g ^ j : (Qp p)ˣ) : Qp p) • (ρ g).val) → SSt H ρ → SSt H ρj
def WdFin : Prop := ∀ (n f : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (r : Γ p → Matrix (Fin n) (Fin n) (Qp p))
  (N : Matrix (Fin n) (Fin n) (Qp p)), SSt H ρ → IsWeilDeligneRepOf H ρ r N →
  ∃ S : Finset (Qp p), ∀ g ∈ H, Deg g 0 f → ∀ μ, (r g).charpoly.IsRoot μ → μ ∈ S
end facts

variable {m m' : ℕ}
def twistL (j : ℤ) (ρ : LRep p m) : LRep p m := fun g =>
  Units.map (algebraMap (Qp p) (Matrix (Fin m) (Fin m) (Qp p))).toMonoidHom (epsL g ^ j) * ρ g

theorem twistL_val₂ (j : ℤ) (ρ : LRep p m) (g : Γ p) :
    (twistL j ρ g).val = ((epsL g ^ j : (Qp p)ˣ) : Qp p) • (ρ g).val := by
  rw [twistL, Units.val_mul, Units.coe_map, Algebra.smul_def]; rfl

def twistedDirectSumRep (j : ℤ) (x : LRep p m) (x' : LRep p m') : LRep p (m + m') := fun g => BlockSumMatrices.blockSumUnit (x g) (twistL j x' g)

theorem isSum_twistedDirectSumRep (j : ℤ) (H : Subgroup (Γ p)) (x : LRep p m) (x' : LRep p m') :
    IsSum (H : Set (Γ p)) x (twistL j x') (twistedDirectSumRep j x x') := fun _ _ => rfl

theorem eps_eq (g : Γ p) (j : ℤ) :
    ((epsL g ^ j : (Qp p)ˣ) : Qp p) = algebraMap ℤ_[p] (Qp p) ((PeriodModule.chU g ^ j : ℤ_[p]ˣ) : ℤ_[p]) := by
  change ((Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom (PeriodModule.chU g) ^ j : (Qp p)ˣ) : Qp p) = _
  rw [← map_zpow]; rfl

theorem twistedDirectSumRep_val {E : PadicCoeffField p} (j : ℤ) (x : LRep p m) (x' : LRep p m') (ρ : Γ p → Matrix (Fin m) (Fin m) (OE E))
    (ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E)) (g : Γ p) (hx : (x g).val = (ρ g).map (OE E).val)
    (hx' : (x' g).val = (ρ' g).map (OE E).val) :
    (twistedDirectSumRep j x x' g).val = (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ g) 0 0 (PeriodModule.cyclotomicTwist₂ j ρ' g))).map (OE E).val := by
  change reindexedBlockSum (x g).val (twistL j x' g).val = (reindexedBlockSum (ρ g) (PeriodModule.cyclotomicTwist₂ j ρ' g)).map (OE E).val.toRingHom
  rw [BlockSumMatrices.blockSum_map₃, twistL_val₂, hx, hx', eps_eq]
  congr 1

theorem chL_trivial_val (E : PadicCoeffField p) (g : Γ p) : (PeriodModule.chL (fun _ : Γ p => (1 : (OE E)ˣ)) g).val = 1 := by
  simp [PeriodModule.chL, dgL]

theorem trivial_character_crystalline (E : PadicCoeffField p) (H : Subgroup (Γ p)) (f : ℕ) (hH : IsOpen (H : Set (Γ p))) :
    Classicality.IsCrystallineCharacter H f (fun _ => (1 : (OE E)ˣ)) 1 (fun _ => 0) := by
  have hc := chL_trivial_val (p := p) E
  have hI : IsRepL H (PeriodModule.chL (fun _ : Γ p => (1 : (OE E)ˣ))) := by
    refine ⟨hH, fun a _ b _ => Units.ext (by rw [Units.val_mul, hc, hc, hc, one_mul]), ?_⟩
    rw [show (fun g => (PeriodModule.chL (fun _ : Γ p => (1 : (OE E)ˣ)) g).val) = fun _ => 1 from funext hc]
    exact continuousOn_const
  have hA : ∀ g, act σB (PeriodModule.chL (fun _ : Γ p => (1 : (OE E)ˣ))) g (1 : Matrix (Fin 1) (Fin 1) (EichlerShimuraIwahori.BQ p)) = 1 := by
    intro g
    simp only [act, hc]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  refine ⟨⟨hH, ?_, ?_, ?_⟩, ⟨hI, ⟨1, fun g _ => by simpa using hA g⟩⟩, ⟨1, fun g _ => by simpa using hA g, ?_⟩, fun δ => ⟨⊤, 1, ?_, fun g _ => ?_⟩⟩
  · simp
  · intro a _ b _; simp
  · intro k
    refine ⟨⊤, by simp, fun g _ _ i j => ?_⟩
    simp
  · have e : (Matrix.scalar (Fin 1) (1 : Qp p)) = 1 := by simp
    rw [e, Matrix.map_one _ (map_zero _) (map_one _), Units.val_one, Matrix.mul_one]
    ext i j
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs
    · exact Function.iterate_fixed (map_one _) f
    · exact Function.iterate_fixed (map_zero _) f
  · simp
  · rw [hc, Units.val_one, Matrix.map_one _ (by simp) (by simp), Matrix.map_one _ (map_zero _) (map_one _)]
    simp

end
end LowWeightSumCharacters
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge Polynomial

namespace SemistableCompatibility
namespace ExceptionalTwistSet
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_algebraMap_padicInt₃ (a : ℤ_[p]) : ‖algebraMap ℤ_[p] (Qp p) a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]; exact (PadicAlgCl.norm_extends p _).trans (by simp)

theorem norm_p_lt : ‖(p : Qp p)‖ < 1 := by
  have := norm_algebraMap_padicInt₃ (p := p) p
  rw [map_natCast] at this
  rw [this, PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem root_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) (Qp p)) (c μ : Qp p) (hc : c ≠ 0)
    (h : (c • M).charpoly.IsRoot μ) : M.charpoly.IsRoot (μ / c) := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at h ⊢
  have e : Matrix.scalar (Fin n) μ - c • M = c • (Matrix.scalar (Fin n) (μ / c) - M) := by
    rw [smul_sub]; congr 1
    ext i j
    simp only [Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · field_simp
    · simp
  rw [e, Matrix.det_smul] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hc)

theorem conj_root {n : ℕ} (Y : GL (Fin n) (Qp p)) (X : Matrix (Fin n) (Fin n) (Qp p)) (μ : Qp p)
    (h : (Y.val * X * Y⁻¹.val).charpoly.IsRoot μ) : X.charpoly.IsRoot μ := by
  rwa [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul] at h

theorem exists_exceptional_twists (hW : T.WeilDeligneLaws p) (hT : LowWeightSumCharacters.TwistWeilDeligne p) (hF : LowWeightSumCharacters.WdFin p) {H : Subgroup (Γ p)} {f m m' : ℕ}
    (hf : 0 < f) (x' : LRep p m') (hS : SSt H x') (A : ℕ → Qp p) (hA : ∀ i ≤ m, A i ≠ 0) :
    ∃ Z : Finset ℤ, ∀ j ∉ Z, ∀ r' N', IsWeilDeligneRepOf H (LowWeightSumCharacters.twistL j x') r' N' → ∀ g ∈ H, Deg g 0 f →
      ∀ i < m, ¬ (r' g).charpoly.IsRoot (A (i + 1) / A i) := by
  obtain ⟨r0, J, h0⟩ := hW.ex m' H H x' hS.1 le_rfl hS
  obtain ⟨S, hSf⟩ := hF m' f H x' r0 _ hS h0
  set B : Set ℤ := ⋃ i ∈ Finset.range m, ⋃ μ ∈ S,
    {j : ℤ | A (i + 1) / A i * (p : Qp p) ^ (j * (f : ℤ)) = μ} with hBd
  have hB : B.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i hi =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun μ _ => ?_
    refine Set.Subsingleton.finite fun a ha b hb => ?_
    have hi' := Finset.mem_range.1 hi
    have hne : A (i + 1) / A i ≠ 0 := div_ne_zero (hA _ (by omega)) (hA _ (by omega))
    have e : (p : Qp p) ^ (a * (f : ℤ)) = (p : Qp p) ^ (b * (f : ℤ)) :=
      mul_left_cancel₀ hne ((show A (i + 1) / A i * (p : Qp p) ^ (a * (f : ℤ)) = μ from ha).trans
        (show A (i + 1) / A i * (p : Qp p) ^ (b * (f : ℤ)) = μ from hb).symm)
    have e2 := congrArg norm e
    rw [norm_zpow, norm_zpow] at e2
    have := zpow_right_injective₀ (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
      norm_p_lt.ne e2
    exact mul_right_cancel₀ (by exact_mod_cast hf.ne') this
  refine ⟨hB.toFinset, fun j hj r' N' hr' g hg hd i hi hroot => hj ?_⟩
  rw [Set.Finite.mem_toFinset]
  obtain ⟨r0', h0', hr0'⟩ := hT m' H x' (LowWeightSumCharacters.twistL j x') j r0 _ (fun g _ => LowWeightSumCharacters.twistL_val₂ j x' g) h0
  obtain ⟨Y, -, hY⟩ := hW.uq m' H _ r0' _ r' N' h0' hr'
  have e1 : r' g = Y.val * r0' g * Y⁻¹.val := by
    rw [← hY g hg ⟨0, f, hd⟩, mul_assoc, Units.mul_inv, mul_one]
  rw [e1, hr0' g hg 0 f hd] at hroot
  have hc : (p : Qp p) ^ (j * (((0 : ℕ) : ℤ) - f)) ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hr := root_smul _ _ _ hc (conj_root Y _ _ hroot)
  have hmem := hSf g hg hd _ hr
  refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, Set.mem_iUnion₂.2 ⟨_, hmem, ?_⟩⟩
  show A (i + 1) / A i * (p : Qp p) ^ (j * (f : ℤ)) = A (i + 1) / A i / (p : Qp p) ^ (j * (((0 : ℕ) : ℤ) - f))
  rw [div_eq_mul_inv (A (i + 1) / A i), ← zpow_neg]
  congr 2
  push_cast; ring

end
end ExceptionalTwistSet
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge Polynomial

namespace SemistableCompatibility
namespace DirectSumDeRham
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m m' : ℕ}

theorem chars (hEta : Classicality.T.EtaLim p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
    {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (hB : PeriodModule.Big H E) (hE : Classicality.EmbeddingRepresentatives H f T π) :
    ∃ Mc : ℕ, Mc > 0 ∧ ∀ (sv : Γ p → ℤ), (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → sv δ = sv δ') → ∀ N : ℕ, ∃ k₀, ∀ k ≥ k₀,
      ∃ ψ : Γ p → (Qp p)ˣ, Crys H (ch1 ψ) ∧ (∀ γ, HasHT H (ch1 ψ) γ {(Mc : ℤ) * (p : ℤ) ^ k * sv γ}) ∧
        EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 ψ) f (Matrix.scalar (Fin 1) (∏ δ ∈ T, π δ ^ (((Mc * p ^ k : ℕ) : ℤ) * sv δ))) ∧
        ∀ g ∈ H, ‖((ψ g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ N := by
  obtain ⟨Mc, hMc, hM⟩ := hEta E H f T π hB hE
  refine ⟨Mc, hMc, fun sv hsv N => ?_⟩
  obtain ⟨k₀, hk⟩ := hM (fun _ => 1) 1 (fun _ => 0) sv N (LowWeightSumCharacters.trivial_character_crystalline E H f hE.op) hsv
  refine ⟨k₀, fun k hk' => ?_⟩
  obtain ⟨E', _, η', -, hC, hn⟩ := hk k hk' 1 (by simp)
  refine ⟨fun g => Units.map (OE E').val.toMonoidHom (η' g), hC.2.1, fun γ => ?_, ?_, fun g hg => ?_⟩
  · have := (hD.hb 1 _ γ _ (hC.2.2.2 γ)).has (H := H) hC.2.1.1
    simp only [Fin.univ_val_map, List.ofFn_succ, List.ofFn_zero, zero_add] at this
    exact this
  · have h := hC.2.2.1
    simp only [one_mul] at h
    exact h
  · simpa using hn g hg

theorem integral_twistedDirectSumRep {E : PadicCoeffField p} {H : Subgroup (Γ p)} (j : ℤ) (x : LRep p m) (x' : LRep p m')
    (ρ : Γ p → Matrix (Fin m) (Fin m) (OE E)) (ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E))
    (hx : ∀ g ∈ H, (x g).val = (ρ g).map (OE E).val) (hx' : ∀ g ∈ H, (x' g).val = (ρ' g).map (OE E).val) :
    IsIntegralRepOn H (LowWeightSumCharacters.twistedDirectSumRep j x x') := by
  intro g hg a b
  rw [LowWeightSumCharacters.twistedDirectSumRep_val j x x' ρ ρ' g (hx g hg) (hx' g hg)]
  exact ((Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (ρ g) 0 0 (PeriodModule.cyclotomicTwist₂ j ρ' g))) a b).2.2

theorem deRham_twistedDirectSumRep (hN : T.SemistableRepLaws p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {H : Subgroup (Γ p)} (j : ℤ) (x : LRep p m)
    (x' : LRep p m') (hx : SSt H x) (hx' : SSt H x') (hR : IsRepL H (LowWeightSumCharacters.twistL j x')) :
    DeR H (LowWeightSumCharacters.twistedDirectSumRep j x x') := by
  refine ((hN.sum m m' H x (LowWeightSumCharacters.twistL j x') _ (LowWeightSumCharacters.isSum_twistedDirectSumRep j H x x')).2.2.1).2 ⟨hN.dR _ _ _ hx, ?_⟩
  have h1 := (hD.dR m' H x').1 (hN.dR _ _ _ hx')
  refine (hD.dR m' H _).2 ⟨hR, fun δ => ?_⟩
  obtain ⟨w, hw⟩ := h1.2 δ
  exact ⟨_, hD.twist m' H x' (LowWeightSumCharacters.twistL j x') j δ w hx'.1.1 (fun g _ => LowWeightSumCharacters.twistL_val₂ j x' g) hw⟩

end
end DirectSumDeRham
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge Polynomial Filter

namespace SemistableCompatibility
namespace PartialFlagExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m m' : ℕ}

theorem exists_partial_flag (hLF : T.PartialFlagLimitUpTo p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hX : LowWeightSumCharacters.ResidueDegreeFixesTeichmuller p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ}
    {T : Finset (Γ p)} {π : Γ p → Qp p} (hE : Classicality.EmbeddingRepresentatives H f T π) (Mc : ℕ)
    (hch : ∀ (sv : Γ p → ℤ), (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → sv δ = sv δ') → ∀ N : ℕ, ∃ k₀, ∀ k ≥ k₀,
      ∃ ψ : Γ p → (Qp p)ˣ, Crys H (ch1 ψ) ∧ (∀ γ, HasHT H (ch1 ψ) γ {(Mc : ℤ) * (p : ℤ) ^ k * sv γ}) ∧
        EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 ψ) f (Matrix.scalar (Fin 1) (∏ δ ∈ T, π δ ^ (((Mc * p ^ k : ℕ) : ℤ) * sv δ))) ∧
        ∀ g ∈ H, ‖((ψ g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ N)
    (ρ : Γ p → Matrix (Fin m) (Fin m) (OE E)) (ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E)) (x : LRep p m)
    (x' : LRep p m') (A : ℕ → Qp p) (j : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m') → ℤ)
    (hx : ∀ g ∈ H, (x g).val = (ρ g).map (OE E).val) (hx' : ∀ g ∈ H, (x' g).val = (ρ' g).map (OE E).val)
    (hA : ∀ i ≤ m, A i ≠ 0) (hM : Mc ∣ M) (hws : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → w δ = w δ' ∧ s δ = s δ')
    (hL : Classicality.LimPts H f T π m M (fun h => (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ h) 0 0 (PeriodModule.cyclotomicTwist₂ j ρ' h))).map (OE E).val) w s A)
    (hDR : DeR H (LowWeightSumCharacters.twistedDirectSumRep j x x')) : HasWeilDeligneFlag H f (LowWeightSumCharacters.twistedDirectSumRep j x x') m A := by
  obtain ⟨d, rfl⟩ := hM
  obtain ⟨r, k, α, hk, hr, hconv, hprod⟩ := hL
  set b : ℕ := ∑ δ ∈ T, ∑ i ∈ Finset.range (m + 1), (PeriodModule.partialWeightSum (w δ) i).natAbs with hbd
  have hb : ∀ γ, ∀ i ≤ m, 0 ≤ PeriodModule.partialWeightSum (w γ) i + b := by
    intro γ i hi
    obtain ⟨δ, ⟨hδ, hS⟩, -⟩ := hE.rep γ
    rw [(hws γ δ hS).1]
    have h1 : (PeriodModule.partialWeightSum (w δ) i).natAbs ≤ b :=
      le_trans (Finset.single_le_sum (f := fun i => (PeriodModule.partialWeightSum (w δ) i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega)))
        (Finset.single_le_sum (f := fun δ => ∑ i ∈ Finset.range (m + 1), (PeriodModule.partialWeightSum (w δ) i).natAbs)
          (fun _ _ => Nat.zero_le _) hδ)
    have h3 : ((PeriodModule.partialWeightSum (w δ) i).natAbs : ℤ) ≤ (b : ℤ) := by exact_mod_cast h1
    have h2 : -(PeriodModule.partialWeightSum (w δ) i) ≤ ((PeriodModule.partialWeightSum (w δ) i).natAbs : ℤ) := by omega
    linarith
  have hsv : ∀ i, ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → (d : ℤ) * PeriodModule.partialWeightSum (s δ) i = (d : ℤ) * PeriodModule.partialWeightSum (s δ') i := by
    intro i δ δ' h; rw [(hws δ δ' h).2]
  choose k₀ hk₀ using fun i N => hch (fun δ => (d : ℤ) * PeriodModule.partialWeightSum (s δ) i) (hsv i) N
  set K : ℕ → ℕ := fun N => (Finset.range (m + 1)).sup (fun i => k₀ i N) with hKd
  have hn : ∀ t, ∃ n, t ≤ n ∧ K t ≤ k n := fun t =>
    ((hk.eventually (Filter.eventually_ge_atTop (K t))).and (Filter.eventually_ge_atTop t)).exists.imp
      fun n h => ⟨h.2, h.1⟩
  choose nn hnn1 hnn2 using hn
  have hnt : Tendsto nn atTop atTop := tendsto_atTop_mono hnn1 tendsto_id
  have hKi : ∀ t, ∀ i ≤ m, k₀ i t ≤ k (nn t) := fun t i hi =>
    le_trans (Finset.le_sup (f := fun i => k₀ i t) (Finset.mem_range.2 (by omega))) (hnn2 t)
  have hψ : ∀ t i, ∃ ψ : Γ p → (Qp p)ˣ, i ≤ m → (Crys H (ch1 ψ) ∧
      (∀ γ, HasHT H (ch1 ψ) γ {(Mc : ℤ) * (p : ℤ) ^ k (nn t) * ((d : ℤ) * PeriodModule.partialWeightSum (s γ) i)}) ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 ψ) f (Matrix.scalar (Fin 1)
        (∏ δ ∈ T, π δ ^ (((Mc * p ^ k (nn t) : ℕ) : ℤ) * ((d : ℤ) * PeriodModule.partialWeightSum (s δ) i)))) ∧
      ∀ g ∈ H, ‖((ψ g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ t) := by
    intro t i
    by_cases hi : i ≤ m
    · obtain ⟨ψ, h⟩ := hk₀ i t (k (nn t)) (hKi t i hi)
      exact ⟨ψ, fun _ => h⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose ψ hψ using hψ
  choose Af hAf using fun n => (hr n).2.2.2.2
  have hπ : ∀ δ ∈ T, π δ ≠ 0 := by
    intro δ hδ h0
    have := hE.abs δ hδ
    rw [h0, norm_zero, zero_pow (Finset.card_pos.2 ⟨δ, hδ⟩).ne'] at this
    exact (pow_ne_zero f (norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))) this.symm
  refine hLF (m + m') m f b H (LowWeightSumCharacters.twistedDirectSumRep j x x') (fun t => r (nn t)) (fun t => Af (nn t)) (fun t => α (nn t))
    (fun t γ => Finset.univ.val.map (fun l => w γ l + ((Mc * d : ℕ) : ℤ) * (p : ℤ) ^ k (nn t) * s γ l)) ψ
    (fun t i => ∏ δ ∈ T, π δ ^ (((Mc * p ^ k (nn t) : ℕ) : ℤ) * ((d : ℤ) * PeriodModule.partialWeightSum (s δ) i)))
    (fun t i γ => (Mc : ℤ) * (p : ℤ) ^ k (nn t) * ((d : ℤ) * PeriodModule.partialWeightSum (s γ) i)) A (Nat.le_add_right _ _) hE.op
    hE.rd.1.1 (hX H f hE.op hE.rd) hDR (DirectSumDeRham.integral_twistedDirectSumRep j x x' ρ ρ' hx hx')
    (fun t => ⟨(hr _).2.1, fun g hg a b => ((hr _).1.2.1 g hg a b).1⟩) ?_
    (fun t γ => (hD.hb _ _ γ _ ((hr (nn t)).2.2.1 γ).2).has (hr (nn t)).2.1.1)
    (fun t => (hAf (nn t)).1) (fun t => (hAf (nn t)).2) (fun t => (hr (nn t)).2.2.2.1)
    (fun t i hi => ⟨(hψ t i hi).1, (hψ t i hi).2.1⟩) (fun t i hi => (hψ t i hi).2.2.1)
    (fun t i hi => Finset.prod_ne_zero_iff.2 fun δ hδ => zpow_ne_zero _ (hπ δ hδ)) ?_ ?_ hA ?_
  · intro ε hε
    filter_upwards [hnt.eventually (hconv ε hε)] with t ht g hg a b'
    rw [LowWeightSumCharacters.twistedDirectSumRep_val j x x' ρ ρ' g (hx g hg) (hx' g hg)]
    exact ht g hg a b'
  · intro t i γ hi
    rw [LowWeightSumCharacters.lowSum_mono _ ((hr (nn t)).2.2.1 γ).1]
    have e : (∑ l : Fin (m + m'), if l.val < i then w γ l + ((Mc * d : ℕ) : ℤ) * (p : ℤ) ^ k (nn t) * s γ l else 0)
        = PeriodModule.partialWeightSum (w γ) i + ((Mc * d : ℕ) : ℤ) * (p : ℤ) ^ k (nn t) * PeriodModule.partialWeightSum (s γ) i := by
      simp only [PeriodModule.partialWeightSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp
    rw [e]
    have := hb γ i hi
    push_cast
    nlinarith
  · intro ε hε
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (ExceptionalTwistSet.norm_p_lt (p := p))).eventually
      (gt_mem_nhds hε)] with t ht i hi g hg
    exact ((hψ t i hi).2.2.2 g hg).trans ht.le
  · intro i hi
    refine ((hprod i hi).comp hnt).congr fun t => ?_
    simp only [Function.comp, Finset.prod_filter]
    congr 1
    refine Finset.prod_congr rfl fun δ _ => ?_
    congr 1
    push_cast; ring

end
end PartialFlagExistence
end SemistableCompatibility
end
section

open PadicHodge

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem idFin_of (hLF : T.PartialFlagLimitUpTo p) (hId : T.IdentLm p) (hEta : Classicality.T.EtaLim p) (hW : T.WeilDeligneLaws p)
    (hN : T.SemistableRepLaws p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hX : LowWeightSumCharacters.ResidueDegreeFixesTeichmuller p) (hT : LowWeightSumCharacters.TwistWeilDeligne p) (hS : LowWeightSumCharacters.CyclotomicTwistSemistable p)
    (hF : LowWeightSumCharacters.WdFin p) :
    T.IdFin p := by
  intro E _ H f m m' T π hB hE
  obtain ⟨Mc, hMc, hch⟩ := DirectSumDeRham.chars hEta hD hB hE
  refine ⟨Mc, hMc, fun ρ ρ' x x' A _ _ hx hx' hSx hSx' _ hA => ?_⟩
  obtain ⟨Z, hZ⟩ := ExceptionalTwistSet.exists_exceptional_twists (m := m) hW hT hF hE.rd.1.1 x' hSx' A hA
  refine ⟨Z, fun j hj M w s hM hws hL => ?_⟩
  have hSj := hS m' H x' (LowWeightSumCharacters.twistL j x') j (fun g _ => LowWeightSumCharacters.twistL_val₂ j x' g) hSx'
  have hDR := DirectSumDeRham.deRham_twistedDirectSumRep hN hD j x x' hSx hSx' hSj.1
  have hFm := PartialFlagExistence.exists_partial_flag hLF hD hX hE Mc hch ρ ρ' x x' A j M w s hx hx' hA hM hws hL hDR
  exact hId m m' f H x (LowWeightSumCharacters.twistL j x') (LowWeightSumCharacters.twistedDirectSumRep j x x') A (LowWeightSumCharacters.isSum_twistedDirectSumRep j H x x') hSx hSj hFm hA (hZ j hj)

end
end SemistableCompatibility
end
section

open PadicHodge
namespace SemistableCompatibility.ResidueDegreeFixesRoots
noncomputable section
open scoped Classical
variable {p : ℕ} [Fact p.Prime] (H : Subgroup (Γ p))

theorem norm_sub_lt_one₄ {a b : Qp p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha (by rwa [norm_neg]))

def fixedIntegers : Subring (Qp p) where
  carrier := {x | ‖x‖ ≤ 1 ∧ ∀ g ∈ H, g x = x}
  mul_mem' := fun {a b} ha hb => ⟨by rw [norm_mul]; exact mul_le_one₀ ha.1 (norm_nonneg _) hb.1,
    fun g hg => by rw [map_mul, ha.2 g hg, hb.2 g hg]⟩
  one_mem' := ⟨by simp, fun g _ => map_one g⟩
  add_mem' := fun {a b} ha hb => ⟨(IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.1 hb.1),
    fun g hg => by rw [map_add, ha.2 g hg, hb.2 g hg]⟩
  zero_mem' := ⟨by simp, fun g _ => map_zero g⟩
  neg_mem' := fun {a} ha => ⟨by rw [norm_neg]; exact ha.1, fun g hg => by rw [map_neg, ha.2 g hg]⟩

def maxI : Ideal (fixedIntegers H) where
  carrier := {x | ‖(x : Qp p)‖ < 1}
  add_mem' := fun {a b} ha hb => by
    show ‖(a : Qp p) + b‖ < 1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by show ‖((0 : fixedIntegers H) : Qp p)‖ < 1; simp
  smul_mem' := fun c x hx => by
    show ‖(c : Qp p) * x‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.2.1) hx

theorem mem_maxI {x : fixedIntegers H} : x ∈ maxI H ↔ ‖(x : Qp p)‖ < 1 := Iff.rfl

theorem maxI_prime : (maxI H).IsPrime := by
  refine ⟨fun h => ?_, fun {x y} h => ?_⟩
  · have h1 : (1 : fixedIntegers H) ∈ maxI H := (Ideal.eq_top_iff_one _).1 h
    rw [mem_maxI] at h1
    simp at h1
  · rw [mem_maxI] at h
    change ‖(x : Qp p) * y‖ < 1 at h
    rw [norm_mul] at h
    rcases lt_or_ge ‖(x : Qp p)‖ 1 with hx | hx
    · exact Or.inl hx
    · right
      rw [mem_maxI]
      by_contra hy
      exact absurd h (not_lt.2 (one_le_mul_of_one_le_of_one_le hx (not_lt.1 hy)))

theorem q_one {f : ℕ} (hf : 0 < f) : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
theorem q_two {f : ℕ} (hf : 0 < f) : ‖((p ^ f : ℕ) : Qp p)‖ < 1 := by
  rw [Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) DefiniteUnitaryGroup.norm_prime_lt_one₇ hf.ne'

theorem exD_of_residueDegree {f : ℕ} (hR : PeriodModule.RDx H f) : ExD H f := by
  obtain ⟨hf, hR'⟩ := hR.1
  have hp := (Fact.out : p.Prime)
  have h1 : 1 < p ^ f := q_one hf
  have h2 : ‖((p ^ f : ℕ) : Qp p)‖ < 1 := q_two hf
  haveI := maxI_prime H
  choose xo hxo using fun c : fixedIntegers H ⧸ maxI H => Ideal.Quotient.mk_surjective c
  choose ψ hψ1 hψ2 using fun c : fixedIntegers H ⧸ maxI H =>
    NonPolarizableAndCovers.FiniteFieldPolynomialRoots.near_root h1 h2 (hR' _ (xo c).2.2 (xo c).2.1)
  have inj : Function.Injective (fun c : fixedIntegers H ⧸ maxI H => (⟨ψ c, hψ1 c⟩ : NonPolarizableAndCovers.FiniteFieldPolynomialRoots.RootsXPowSubX p (p ^ f))) := by
    intro c c' e
    have e : ψ c = ψ c' := congrArg Subtype.val e
    rw [← hxo c, ← hxo c', Ideal.Quotient.eq, mem_maxI]
    show ‖(xo c : Qp p) - xo c'‖ < 1
    rw [← sub_sub_sub_cancel_right _ _ (ψ c)]
    exact norm_sub_lt_one₄ (hψ2 c) (by rw [e]; exact hψ2 c')
  haveI : Finite (fixedIntegers H ⧸ maxI H) := Finite.of_injective _ inj
  letI := Fintype.ofFinite (fixedIntegers H ⧸ maxI H)
  letI : Field (fixedIntegers H ⧸ maxI H) := Fintype.fieldOfDomain _
  obtain ⟨p', hc, n, hp', hcard⟩ := FiniteField.card' (fixedIntegers H ⧸ maxI H)
  have hp0 : ((p : ℕ) : fixedIntegers H ⧸ maxI H) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (maxI H)), Ideal.Quotient.eq_zero_iff_mem, mem_maxI]
    simpa using (DefiniteUnitaryGroup.norm_prime_lt_one₇ : ‖(p : Qp p)‖ < 1)
  have e : p' = p := (Nat.prime_dvd_prime_iff_eq hp' hp).1 ((CharP.cast_eq_zero_iff _ p' p).1 hp0)
  rw [e] at hcard
  have hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H n := ⟨n.pos, fun x hx hn => by
    have e1 := FiniteField.pow_card (Ideal.Quotient.mk (maxI H) (⟨x, hn, hx⟩ : fixedIntegers H))
    rw [hcard, ← map_pow, Ideal.Quotient.eq, mem_maxI] at e1
    exact e1⟩
  have dv : f ∣ (n : ℕ) := hR.2 _ hRD
  have le1 : Fintype.card (fixedIntegers H ⧸ maxI H) ≤ p ^ f := by
    have := Fintype.card_le_of_injective _ inj
    rwa [Fintype.card_coe, NonPolarizableAndCovers.FiniteFieldPolynomialRoots.card_roots_XPowSubX h1 h2] at this
  have enf : (n : ℕ) = f := by
    have a1 : f ≤ n := Nat.le_of_dvd n.pos dv
    have a2 : (n : ℕ) ≤ f := (Nat.pow_le_pow_iff_right hp.one_lt).1 (hcard ▸ le1)
    omega
  have bij := (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by
    rw [Fintype.card_coe, NonPolarizableAndCovers.FiniteFieldPolynomialRoots.card_roots_XPowSubX h1 h2, hcard, enf]⟩
  refine ⟨hR.1, fun g hg ζ hζ => ?_⟩
  obtain ⟨c, hc'⟩ := bij.2 ⟨ζ, (NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_roots_iff_pow_eq_self h1).2 hζ⟩
  have e2 : ψ c = ζ := congrArg Subtype.val hc'
  have n1 : ‖(xo c : Qp p) - ζ‖ < 1 := e2 ▸ hψ2 c
  by_contra hne
  refine NonPolarizableAndCovers.FiniteFieldPolynomialRoots.root_far h1 h2 (a := g ζ) (b := ζ) (by rw [← map_pow, hζ]) hζ hne ?_
  have n2 : ‖g ζ - xo c‖ < 1 := by
    rw [← (xo c).2.2 g hg, ← map_sub, norm_gal, norm_sub_rev]; exact n1
  rw [← sub_add_sub_cancel _ (xo c : Qp p) _]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt n2 n1)

theorem residueDegreeFixesTeichmuller_holds : LowWeightSumCharacters.ResidueDegreeFixesTeichmuller p := fun H _ _ hR => exD_of_residueDegree H hR

end
end SemistableCompatibility.ResidueDegreeFixesRoots
end
