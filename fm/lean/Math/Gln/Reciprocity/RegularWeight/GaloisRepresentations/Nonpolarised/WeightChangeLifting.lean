import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
def LiftingChangeOfWeightPure : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
  (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) R → AutomorphyLifting.UnrAe K R →
  IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf n) μ' R' π' → IsSphericalOverP p π' → (∀ g ∈ Gal K, red R g = red R' g) → RegularElementsSpan₂ K R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R') →
  IsPotCrystallineWithWeights K μ R → DworkFamily.IsRegularHodgeTate n μ → IsPotCrystallineWithWeights K μ' R' → IsBreakFreeDiagonalisable R → IsBreakFreeDiagonalisable R' →
  (∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ H w, SemistableCompatibility.IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) →
  ∃ (L : Fld) (_ : NumberField L) (e : ℤ) (π : Cusp L (Fin n)), Ext K L Y ∧ IsAttachedToUnitaryCuspForm False L ι e μ R π ∧ IsSphericalOverP p π
theorem AutomorphyLiftingUnitaryForm.pure (h : AutomorphyLiftingUnitaryForm) : LiftingChangeOfWeightPure := fun p n _ ι K Y _ μ μ' R R' π' a b c d e f g i j k l m o q r s _ =>
  h p n ι K Y μ μ' R R' π' a b c d e f g i j k l m o q r s
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
variable {p n : ℕ} [Fact p.Prime]

structure SplitFieldPair (p : ℕ) [Fact p.Prime] (L M : Fld) {I : Type} (σ : I → G) (B₀ : Finset ℕ) : Prop where
  fdL : Fd L
  fdM : Fd M
  mu : ContainsTwoPRootsOfUnity p L
  twr : FieldTower₃ L M
  gal : GalOver L M
  gal' : GalOver (kp L) M
  cosetRepresentatives : IsCosetRepresentativeSystem L M σ
  cyc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M
  np : p ∉ B₀
  spl : ∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M
def Sgn {I : Type} (σ : I → G) (b : (Qb →+* Ql p) → ℤ) : Prop :=
  (∀ j : Qb →+* Ql p, Function.Injective fun i => b (j.comp (σ i : Qb →+* Qb))) ∧
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ (j₁ j₂ : Qb →+* Ql p) (i₀ : I), PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧ ∀ i, i ≠ i₀ →
    b (j₁.comp (σ i₀ : Qb →+* Qb)) < b (j₁.comp (σ i : Qb →+* Qb)) ∧
    b (j₂.comp (σ i : Qb →+* Qb)) < b (j₂.comp (σ i₀ : Qb →+* Qb))
structure CrystallineCharacterFamily (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (b : (Qb →+* Ql p) → ℤ) (t : ℕ) (φ : ℕ → G → (Ol p)ˣ) : Prop where
  pos : 0 < t
  weightsAdmissible : AutomorphyLifting.X.IsConjugateSymmetricWeights M 0 fun j => {b j}
  red : ∀ k, ∀ g ∈ Gal M, red (c1 (φ k)) g = 1
  aut : ∀ k : ℕ, ∃ χ : Cusp M (Fin 1), Aut M ι 0 (fun j => {(k * t : ℤ) * b j}) (c1 (φ k)) χ ∧ IsSphericalOverP p χ
  pcr : ∀ k : ℕ, IsPotCrystallineWithWeights M (fun j => {(k * t : ℤ) * b j}) (c1 (φ k))
  zero : ∀ g ∈ Gal M, φ 0 g = 1
def ChrN : Prop := AlgebraicCharactersSplitOverP → AlgebraicCharacterPure → BcX → TwX → PotentiallyCrystallineLaws → AvoidFieldsAndWitnesses → PolarisedDeformation.K.Fl → AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → ∀ (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (L M Y : Fld) [NumberField M] (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ), SplitFieldPair p L M σ B₀ →
  FieldTower₃ L M → IsAvoidField L Y → M ≤ Y →
  (∃ (L' : Fld) (_ : NumberField (M ⊔ L' : Fld)) (b : (Qb →+* Ql p) → ℤ) (t : ℕ) (φ : ℕ → G → (Ol p)ˣ), FieldTower₃ L L' ∧ Fd L' ∧
    Fd (M ⊔ L') ∧ LinearlyDisjointFromGalois L L' Y ∧ Sgn σ b ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights M 0 (fun j => {b j}) ∧ CrystallineCharacterFamily ι (M ⊔ L') b t φ) ∧
  ∀ b t φ, CrystallineCharacterFamily ι M b t φ → ∀ (M' : Fld) [NumberField M'], Fd M' → M ≤ M' → CrystallineCharacterFamily ι M' b t φ
def InducedRepresentationProperties₂ : Prop := RegularReciprocity.Basic → RegularReciprocity.Hodge → BrG → PotentiallyCrystallineLaws → ∀ (p N d : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I]
  (σ : I → G) (B₀ : Finset ℕ) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)), SplitFieldPair p L M σ B₀ → IsRep (Gal M) Z →
  (∃ B : Rep N (Ol p), IsInducedInBasis L M σ e Z B ∧ IsRep (Gal L) B) ∧
  ∀ B : Rep N (Ol p), IsInducedInBasis L M σ e Z B → IsRep (Gal L) B →
    (AutomorphyLifting.UnrAe M Z → AutomorphyLifting.UnrAe L B) ∧ (∀ ν, IsPotCrystallineWithWeights M ν Z → IsPotCrystallineWithWeights L (inducedWeights σ ν) B) ∧
    (∀ ν, 0 < d → AutomorphyLifting.UnrAe M Z → IsPotCrystallineWithWeights M ν Z → DworkFamily.IsRegularHodgeTate d ν → (∀ j, (inducedWeights σ ν j).Nodup) → IsIrreducibleOnCyclotomicTower M Z → IsIrreducibleOnCyclotomicTower L B) ∧
    (∀ (m : ℕ) (A : Rep m (Ol p)), IsRep (Gal L) A → RegularReciprocity.IsInd L M σ (gen (tn Z A)) (gen (tn B A))) ∧
    ∀ (L' : Fld) (σ' : I → G) (Z' : Rep d (Ol p)) (B' : Rep N (Ol p)), L ≤ L' → IsCosetRepresentativeSystem L' (M ⊔ L') σ' →
      (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) → (∀ g ∈ Gal (M ⊔ L'), red Z' g = red Z g) → IsInducedInBasis L' (M ⊔ L') σ' e Z' B' → Cong L' B' B
def WeightsSymmetricTwistProduct : Prop := PotentiallyCrystallineLaws → ∀ (p : ℕ) [Fact p.Prime] (M : Fld), Fd M →
  (∀ (k : ℕ) (a b : ℤ) (Y : Rep 2 (Ol p)), IsRep (Gal M) Y → (∃ S : Rep (k + 1) (Ol p), IsSym k (Gal M) Y S ∧ IsRep (Gal M) S) ∧
    ∀ S : Rep (k + 1) (Ol p), IsSym k (Gal M) Y S → IsRep (Gal M) S → IsPotCrystallineWithWeights M (fun _ => {a, b}) Y → a ≠ b →
      IsPotCrystallineWithWeights M (fun _ => symPowerWeights k a b) S) ∧
  (∀ (m : ℕ) (r : Rep m (Ol p)) (θ : G → (Ol p)ˣ) (μ : HodgeTateWeightFamily p) (a : (Qb →+* Ql p) → ℤ), IsRep (Gal M) r → IsRep (Gal M) (c1 θ) →
    IsRep (Gal M) (TensorProductLifting.tw r θ) ∧ (AutomorphyLifting.UnrAe M r → AutomorphyLifting.UnrAe M (c1 θ) → AutomorphyLifting.UnrAe M (TensorProductLifting.tw r θ)) ∧
    (IsPotCrystallineWithWeights M μ r → IsPotCrystallineWithWeights M (fun j => {a j}) (c1 θ) → IsPotCrystallineWithWeights M (fun j => (μ j).map (· + a j)) (TensorProductLifting.tw r θ)) ∧
    (∀ N, M ≤ N → (IsIrreducibleOnCyclotomicTower N (TensorProductLifting.tw r θ) ↔ IsIrreducibleOnCyclotomicTower N r)) ∧
    ∀ (d : ℕ) (σ : Rep d (Ol p)), (∀ g, tn σ (TensorProductLifting.tw r θ) g = TensorProductLifting.tw (tn σ r) θ g) ∧ TensorPreservesIrreducible M r σ → TensorPreservesIrreducible M (TensorProductLifting.tw r θ) σ) ∧
  ∀ (s D : ℕ) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p))
    (a b : Fin s → ℤ) (aθ : (Qb →+* Ql p) → ℤ), IsRep (Gal M) (c1 θ) → (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) Z →
    IsPrd (Gal M) θ Y k e Z → IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ) → (∀ t, IsPotCrystallineWithWeights M (fun _ => {a t, b t}) (Y t) ∧ a t ≠ b t) →
    IsPotCrystallineWithWeights M (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k) Z
def NoBreakOppositeClusters : Prop := (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.LocalPotDiagonalizable p) → PotentiallyCrystallineLaws → ∀ (p : ℕ) [Fact p.Prime],
  (∀ (N d m : ℕ) (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p))
    (B : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' : HodgeTateWeightFamily p) (b : (Qb →+* Ql p) → ℤ) (C : ℤ), SplitFieldPair p L M σ B₀ → 1 < Fintype.card I →
    0 < d → 0 < m → IsRep (Gal M) Z → IsInducedInBasis L M σ e Z B → IsRep (Gal L) B → IsRep (Gal L) A →
    IsPotCrystallineWithWeights M (fun j => (ν j).map (· + b j)) Z → IsPotCrystallineWithWeights L ν' A → Sgn σ b →
    (∀ j, (multisetSumset (inducedWeights σ (fun j => (ν j).map (· + b j)) j) (ν' j)).Nodup) →
    (∀ j, ∀ x ∈ ν j, |x| ≤ C) → (∀ j, ∀ x ∈ ν' j, |x| ≤ C) →
    (∀ (j : Qb →+* Ql p) i i', i ≠ i' → 4 * C < |b (j.comp (σ i : Qb →+* Qb)) - b (j.comp (σ i' : Qb →+* Qb))|) →
    IsBreakFreeDiagonalisable (tn B A)) ∧
  ∀ (N : ℕ) (K : Fld) (R S : Rep N (Ol p)) (μ : HodgeTateWeightFamily p), Fd K → IsRep (Gal K) R → IsRep (Gal K) S → IsPotCrystallineWithWeights K μ R →
    Iso (Gal K) (gen R) (gen S) → IsBreakFreeDiagonalisable R → IsBreakFreeDiagonalisable S
def NonpolarisedFillerCore : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) [NumberField L] [NumberField M]
  (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (Y : Fin s → Rep 2 (Ol p))
  (πY : Fin s → Cusp M (Fin 2)) (a b : Fin s → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)) (aθ : (Qb →+* Ql p) → ℤ)
  (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)),
  SplitFieldPair p L M σ B₀ → (∀ t, IsRankTwoBlock ι M (U t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  Aut M ι 0 (fun j => {aθ j}) (c1 θ) χ → IsSphericalOverP p χ → IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B →
  IsRep (Gal M) Z → (∃ t, ¬ 2 ∣ k t) → (∀ j, (inducedWeights σ (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k) j).Nodup) →
  ∃ Ψ : Cusp L (Fin N), IsAttachedToUnitaryCuspForm False L ι (∑ t, k t) (inducedWeights σ (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k)) B Ψ ∧ IsSphericalOverP p Ψ ∧
    RegularElementsDense L B ∧ IsIrreducibleOnCyclotomicTower L B ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsGenericAfterTensoring ι L P B
def CoreNOf : Prop := JointDensityDichotomy → JointDensityByDimension → JointDensityConjugation → CjL → SeparableCharpolyDetector → BlockMonomialRegularity → SymmetricPowerBlockAlgebra → TrN → GenericityFromPurityAnyMonodromy → AlgebraicCharacterPure → WeightsSymmetricTwistProduct → NonpolarisedFillerCore
def IsPureOverPOpen {m : ℕ} (ι : Ql p ≃+* ℂ) (w : ℤ) (r : Rep m (Ol p)) : Prop := ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal →
  (p : Zb) ∈ P → PadicHodge.Ind j P → ∃ H : Subgroup (PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) ∧ SemistableCompatibility.IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j r)
def ExistsEllipticBlockPureOverP : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb)), Fd M →
  IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → ∃ (E : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), IsRankTwoBlock ι M U 0 1 E π ∧ IsPureOverPOpen ι 1 E
def PolarisedBlockPureOverP : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (B₀ : Finset ℕ) (U : Set (Ideal Zb))
  (a b : ℤ) (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), Fd M → (∀ P ∈ U, (p : Zb) ∉ P) →
  Blk ι M B₀ U 1 (fun _ => a) (fun _ => b) Y π → IsPureOverPOpen ι 1 Y
def InducedBlockPureOverP : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) [NumberField M]
  (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (Y : Fin s → Rep 2 (Ol p))
  (πY : Fin s → Cusp M (Fin 2)) (a b : Fin s → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)) (aθ : (Qb →+* Ql p) → ℤ)
  (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)),
  SplitFieldPair p L M σ B₀ → (∀ t, IsRankTwoBlock ι M (U t) (a t) (b t) (Y t) (πY t)) → (∀ t, IsPureOverPOpen ι 1 (Y t)) →
  Aut M ι 0 (fun j => {aθ j}) (c1 θ) χ → IsSphericalOverP p χ →
  IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z → IsPureOverPOpen ι (∑ t, k t) B
def PairWithSeed₂ : Prop := SharedTransferHypotheses → LiftingChangeOfWeightPure → LatticesWithEqualReductions False → TrN → NoBreakOppositeClusters → (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.LocalPotDiagonalizable p) →
  ∀ (p n m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ μ' ν : HodgeTateWeightFamily p) (e : ℤ) (ρ B : Rep n (Ol p))
  (A : Rep m (Ol p)) (π : Cusp K (Fin n)) (α : Cusp K (Fin m)), 1 < n → 2 * n + 1 < m → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y →
  IsRep (Gal K) ρ → AutomorphyLifting.UnrAe K ρ → IsPotCrystallineWithWeights K μ ρ → (∀ j, (μ j).card = n) → IsAttachedToUnitaryCuspForm False K ι e μ' B π → IsSphericalOverP p π → IsPotCrystallineWithWeights K μ' B →
  IsPureOverPOpen ι e B →
  RegularElementsSpan₂ K ρ B → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P ρ B ∧ IsGenericAfterTensoring ι K P B) →
  IsInitialAutomorphicRep True K ι (AutomorphyLifting.E.hf (n * m) - e) ν A α → Cong K (tn ρ A) (tn B A) →
  (∀ j, (multisetSumset (μ j) (ν j)).Nodup ∧ (multisetSumset (μ' j) (ν j)).Nodup) → IsBreakFreeDiagonalisable (tn ρ A) → IsBreakFreeDiagonalisable (tn B A) →
  ∃ (L : Fld) (_ : NumberField L) (e' : ℤ) (Ψ : Cusp L (Fin (n * m))), Ext K L Y ∧
    IsAttachedToUnitaryCuspForm False L ι e' (fun j => multisetSumset (μ j) (ν j)) (tn ρ A) Ψ ∧ IsSphericalOverP p Ψ
def L1W : Prop := RegularReciprocity.W0.FontaineMazur₂ .pcr RegularReciprocity.Nice fun _ _ _ _ _ F ρ => RegularReciprocity.St.IrrInf F ρ ∧ RegularReciprocity.St.Pol F ρ
def SdT : Prop := SharedTransferHypotheses → L1W → BigAutomorphicHodgeTateRegular → ExistsCrystallineAlgebraicCharacter → TwX → SeparableCharpolyDetector → InitialAutomorphicRepExists False → InitialAutomorphicRepExists True
end DeRhamReciprocity.N
end
end
