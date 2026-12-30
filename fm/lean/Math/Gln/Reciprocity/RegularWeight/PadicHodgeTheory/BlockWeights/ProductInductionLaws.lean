import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.WeightMultisets
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.AutomorphicForms.ChangeOfWeight.Statement
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.ResidueBoundSplitField
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.SmallExtensions
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace ProductCrystallineReduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights

def SymProductPotCrystalline : Prop := ∀ (p s D : ℕ) [Fact p.Prime] (M : Fld) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) (k : Fin s → ℕ)
  (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)) (aθ : (Qb →+* Ql p) → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ),
  FiniteDimensional ℚ M → IsPrd (Gal M) θ Y k eZ Z → IsRep (Gal M) Z → IsRep (Gal M) (c1 θ) →
  (∀ t, IsRep (Gal M) (Y t)) → IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ) → (∀ t, IsPotCrystallineWithWeights M (fun j => {a t j, b t j}) (Y t)) →
  IsPotCrystallineWithWeights M (symPowerProductWeights₂ aθ a b k) Z
def InductionPotCrystalline : Prop := ∀ (p N d : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (e : Fin N ≃ I × Fin d)
  (ν : HodgeTateWeightFamily p) (Z : Rep d (Ol p)) (B : Rep N (Ol p)), FiniteDimensional ℚ L → FiniteDimensional ℚ M → GalOver L M →
  IsCosetRepresentativeSystem L M σ → IsInducedInBasis L M σ e Z B → IsRep (Gal M) Z → IsRep (Gal L) B → IsPotCrystallineWithWeights M ν Z → IsPotCrystallineWithWeights L (inducedWeights σ ν) B
def InducedSymProductPotCrystalline : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)), IsPotCrystallineWithWeights d.M (fun j => {d.aθ j}) (c1 d.θ) → 1 < n → DworkFamily.IsRegularHodgeTate n μ →
  IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B →
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B
def BlocksPotCrystalline : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (t : Fin (n - 1)),
  IsPotCrystallineWithWeights d.M (fun j => {d.an t j, d.bn t j}) (d.Yb t)

end ProductCrystallineReduction
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace PotentiallyCrystallineClusters
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights

def InducedHasTwoClusters : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), Cl d → 1 < n → DworkFamily.IsRegularHodgeTate n μ →
  IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) → IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B →
  ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∃ H₀ : Subgroup (PadicHodge.Γ p), IsOpen (H₀ : Set (PadicHodge.Γ p)) ∧ H₀ ≤ PadicHodge.localGaloisComap j d.L P ∧
    ∀ H : Subgroup (PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) → H ≤ H₀ →
      ∃ (n₁ n₂ : ℕ) (h : n * (2 * Nat.factorial n) = n₁ + n₂) (ρ₁ : PadicHodge.LRep p n₁) (ρ₂ : PadicHodge.LRep p n₂),
        HasTwoWeightClusters H (h ▸ PadicHodge.localPullbackRep j B) ρ₁ ρ₂
def TensorHasTwoClusters : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), Cl d → 1 < n → DworkFamily.IsRegularHodgeTate n μ →
  IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) → IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B →
  ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∃ H₀ : Subgroup (PadicHodge.Γ p), IsOpen (H₀ : Set (PadicHodge.Γ p)) ∧ H₀ ≤ PadicHodge.localGaloisComap j d.L P ∧
    ∀ H : Subgroup (PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) → H ≤ H₀ →
      ∃ (n₁ n₂ : ℕ) (h : n * (2 * Nat.factorial n) = n₁ + n₂) (ρ₁ : PadicHodge.LRep p n₁) (ρ₂ : PadicHodge.LRep p n₂),
        HasTwoWeightClusters H (h ▸ PadicHodge.localPullbackRep j (tn r W)) ρ₁ ρ₂
def HtX : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), Cl d → 1 < n → DworkFamily.IsRegularHodgeTate n μ →
  IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) → IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B →
  ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∃ M : PadicHodge.Γ p → Multiset ℤ, ∀ H : Subgroup (PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) → H ≤ PadicHodge.localGaloisComap j d.L P →
    ∀ γ, (M γ).Nodup ∧ PadicHodge.HasHT H (PadicHodge.localPullbackRep j B) γ (M γ) ∧ PadicHodge.HasHT H (PadicHodge.localPullbackRep j (tn r W)) γ (M γ)

theorem blockWeight_law_of_twoClusters (hb : InducedHasTwoClusters) (hw : TensorHasTwoClusters) (hh : HtX) : ClusterRelationForBlocks := by
  intro hH p n _ ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb P j hP hp hj
  obtain ⟨H₁, o₁, l₁, c₁⟩ := hb p n ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb P j hP hp hj
  obtain ⟨H₂, o₂, l₂, c₂⟩ := hw p n ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb P j hP hp hj
  obtain ⟨M, hM⟩ := hh p n ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb P j hP hp hj
  have o : IsOpen ((H₁ ⊓ H₂ : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := o₁.inter o₂
  obtain ⟨n₁, n₂, h, ρ₁, ρ₂, x⟩ := c₁ (H₁ ⊓ H₂) o inf_le_left
  obtain ⟨n₁', n₂', h', ρ₁', ρ₂', x'⟩ := c₂ (H₁ ⊓ H₂) o inf_le_right
  obtain ⟨pd, localPotDiagonalizable₂, rc⟩ := hH.loc p
  exact rc pd localPotDiagonalizable₂ _ n₁ n₂ n₁' n₂' (H₁ ⊓ H₂) _ _ ρ₁ ρ₂ ρ₁' ρ₂' M h h' o
    (fun γ => hM (H₁ ⊓ H₂) o (inf_le_left.trans l₁) γ) x x'

def InducedHasTwoClustersBlockWeights : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), Cl d → 1 < n → DworkFamily.IsRegularHodgeTate n μ →
  IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z →
  IsPotCrystallineWithWeights d.M (symPowerProductWeights₂ d.aθ d.an d.bn fun t => t.val + 1) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) → IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B →
  ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∃ H₀ : Subgroup (PadicHodge.Γ p), IsOpen (H₀ : Set (PadicHodge.Γ p)) ∧ H₀ ≤ PadicHodge.localGaloisComap j d.L P ∧
    ∀ H : Subgroup (PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) → H ≤ H₀ →
      ∃ (n₁ n₂ : ℕ) (h : n * (2 * Nat.factorial n) = n₁ + n₂) (ρ₁ : PadicHodge.LRep p n₁) (ρ₂ : PadicHodge.LRep p n₂),
        HasTwoWeightClusters H (h ▸ PadicHodge.localPullbackRep j B) ρ₁ ρ₂
def BlockWeightProductLaw : Prop := (∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.P.PDp p ∧ PadicHodge.T.LocalPotDiagonalizable p ∧ RelCl (p := p)) → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4 ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), Cl d → 1 < n → DworkFamily.IsRegularHodgeTate n μ →
  IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z →
  IsPotCrystallineWithWeights d.M (symPowerProductWeights₂ d.aθ d.an d.bn fun t => t.val + 1) Z → IsInducedInBasis d.L d.M d.σ d.eB Z B →
  IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) → IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B → IsConnectedOverP B (tn r W)

theorem relation_of_twoClusters_hodgeTate (hb : InducedHasTwoClustersBlockWeights) (hw : TensorHasTwoClusters) (hh : HtX) : BlockWeightProductLaw := by
  intro hL p n _ ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hZp hind hB hI hW hpc hpb P j hP hp hj
  obtain ⟨H₁, o₁, l₁, c₁⟩ := hb p n ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hZp hind hB hI hW hpc hpb P j hP hp hj
  obtain ⟨H₂, o₂, l₂, c₂⟩ := hw p n ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb P j hP hp hj
  obtain ⟨M, hM⟩ := hh p n ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb P j hP hp hj
  have o : IsOpen ((H₁ ⊓ H₂ : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := o₁.inter o₂
  obtain ⟨n₁, n₂, h, ρ₁, ρ₂, x⟩ := c₁ (H₁ ⊓ H₂) o inf_le_left
  obtain ⟨n₁', n₂', h', ρ₁', ρ₂', x'⟩ := c₂ (H₁ ⊓ H₂) o inf_le_right
  obtain ⟨pd, localPotDiagonalizable₂, rc⟩ := hL p
  exact rc pd localPotDiagonalizable₂ _ n₁ n₂ n₁' n₂' (H₁ ⊓ H₂) _ _ ρ₁ ρ₂ ρ₁' ρ₂' M h h' o
    (fun γ => hM (H₁ ⊓ H₂) o (inf_le_left.trans l₁) γ) x x'

end PotentiallyCrystallineClusters
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace ProductCrystallineReduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights

theorem potCrystalline_blocks_holds : BlocksPotCrystalline := by
  intro hH p n _ ι K Y e μ r b d t P hP hpP
  have := d.nL
  have := d.nM
  have hb := d.blk t
  have haut : Aut d.M ι (AutomorphyLifting.E.hf 2) (fun j => {d.an t j, d.bn t j}) (d.Yb t) (d.πY t) := hb.aut
  have hsph : IsSphericalOverP p (d.πY t) := fun Q hQ hpQ => by
    simpa using (d.inertiaConditionAtP Q hQ hpQ 1 (one_mem _)).2.2 t
  obtain ⟨hc, hd⟩ := hH.crystallineExactWeights₂ p 2 ι d.M (fun j => {d.an t j, d.bn t j}) (d.Yb t) (d.πY t) rfl d.core.fdM haut
    hb.big hsph P hP hpP
  exact ⟨⟨d.M, le_rfl, inferInstance, hc⟩, hd⟩

theorem inducedSymProduct_of_product_of_induction (hz : SymProductPotCrystalline) (hi : InductionPotCrystalline) : InducedSymProductPotCrystalline := by
  intro hH p n _ ι K Y e μ r b d Z B hθ hn hreg hprd hZ hind hB
  have := d.nL
  have := d.nM
  have hw : (fun j => multisetSumset (μ j) (d.ν j)) = inducedWeights d.σ (symPowerProductWeights₂ d.aθ d.an d.bn fun t => t.val + 1) :=
    funext fun j => (d.wt j).1
  rw [hw]
  exact hi p _ _ d.L d.M _ d.σ d.eB _ Z B inferInstance inferInstance d.core.gal d.core.cosetRepresentatives hind hZ hB
    (hz p _ _ d.M d.θ d.Yb _ d.eZ Z d.aθ d.an d.bn inferInstance hprd hZ d.repθ (fun t => (d.blk t).aut.att.1) hθ
      (potCrystalline_blocks_holds hH p n ι K Y e μ r b d))

end ProductCrystallineReduction
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockClusterWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights PotentiallyCrystallineClusters

def BlkCl : Prop := ∀ (p N D : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (H : Subgroup (PadicHodge.Γ p))
  (ρ : PadicHodge.LRep p N) (e : Fin N ≃ I × Fin D) (τ : I → PadicHodge.LRep p D) (w : PadicHodge.Γ p → I → Multiset ℤ) (S : Finset I)
  (γ₁ γ₂ : PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) → 0 < D →
  (∀ g ∈ H, ∀ s t, (ρ g).val s t = if (e s).1 = (e t).1 then (τ (e s).1 g).val (e s).2 (e t).2 else 0) →
  (∀ i, PadicHodge.Crys H (τ i) ∧ PadicHodge.IsIntegralRepOn H (τ i) ∧ ∀ γ, PadicHodge.HasHT H (τ i) γ (w γ i)) →
  (∃ i, i ∈ S) → (∃ i, i ∉ S) →
  (∀ i ∈ S, ∀ i' ∉ S, ∀ x ∈ w γ₁ i, ∀ y ∈ w γ₁ i', x < y) → (∀ i ∈ S, ∀ i' ∉ S, ∀ x ∈ w γ₂ i, ∀ y ∈ w γ₂ i', y < x) →
  ∃ (n₁ n₂ : ℕ) (h : N = n₁ + n₂) (ρ₁ : PadicHodge.LRep p n₁) (ρ₂ : PadicHodge.LRep p n₂), HasTwoWeightClusters H (h ▸ ρ) ρ₁ ρ₂
def InducedBlockDiagonalCrystalline : Prop := ∀ (p N D : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (e : Fin N ≃ I × Fin D)
  (Z : Rep D (Ol p)) (B : Rep N (Ol p)) (w : HodgeTateWeightFamily p) (P : Ideal Zb) (j : Qb →+* Ql p),
  FiniteDimensional ℚ L → FiniteDimensional ℚ M → GalOver L M → IsCosetRepresentativeSystem L M σ → IsInducedInBasis L M σ e Z B → IsRep (Gal M) Z →
  IsPotCrystallineWithWeights M w Z → P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∃ H₀ : Subgroup (PadicHodge.Γ p), IsOpen (H₀ : Set (PadicHodge.Γ p)) ∧ H₀ ≤ PadicHodge.localGaloisComap j L P ∧
    ∀ H : Subgroup (PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) → H ≤ H₀ →
      (∀ g ∈ H, ∀ s t, (PadicHodge.localPullbackRep j B g).val s t = if (e s).1 = (e t).1 then
        (PadicHodge.localPullbackRep (j.comp (σ (e s).1 : Qb →+* Qb)) Z g).val (e s).2 (e t).2 else 0) ∧
      ∀ i, PadicHodge.Crys H (PadicHodge.localPullbackRep (j.comp (σ i : Qb →+* Qb)) Z) ∧ PadicHodge.IsIntegralRepOn H (PadicHodge.localPullbackRep (j.comp (σ i : Qb →+* Qb)) Z) ∧
        ∀ γ : PadicHodge.Γ p, PadicHodge.HasHT H (PadicHodge.localPullbackRep (j.comp (σ i : Qb →+* Qb)) Z) γ
          (w (((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j).comp (σ i : Qb →+* Qb)))
theorem twoClusters_of_blockClusters (hc : BlkCl) (hg : InducedBlockDiagonalCrystalline) : InducedHasTwoClustersBlockWeights := by
  intro p n _ ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hZp hind hB hI hW hpc hpb P j hP hp hj
  haveI := d.nL
  haveI := d.nM
  obtain ⟨j₁, j₂, S, S', i₁, i₂, ⟨s₁, s₂, c₁, c₂⟩, _⟩ := hcl P hP hp
  obtain ⟨γ₁, e₁⟩ := (PadicHodge.trans p).conj P j j₁ hj i₁
  obtain ⟨γ₂, e₂⟩ := (PadicHodge.trans p).conj P j j₂ hj i₂
  have f₁ : j₁ = (γ₁ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j := RingHom.ext e₁
  have f₂ : j₂ = (γ₂ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j := RingHom.ext e₂
  obtain ⟨H₀, o₀, l₀, h₀⟩ := hg p _ _ d.L d.M _ d.σ d.eB Z B _ P j d.extL.fd.1.fd d.core.fdM.1.fd d.core.gal d.core.cosetRepresentatives
    hind hZ hZp hP hp hj
  refine ⟨H₀, o₀, l₀, fun H o le => ?_⟩
  obtain ⟨bd, bc⟩ := h₀ H o le
  subst f₁ f₂
  exact hc p _ _ _ H (PadicHodge.localPullbackRep j B) d.eB _ _ S γ₁ γ₂ o (Nat.factorial_pos n) bd bc s₁ s₂ c₁ c₂

end BlockClusterWeights
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockPermutationConjugation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights PotentiallyCrystallineClusters BlockClusterWeights

def permMatrixUnit₂ (p : ℕ) [Fact p.Prime] {m : ℕ} (π : Fin m ≃ Fin m) : GL (Fin m) (PadicHodge.Qp p) :=
  ⟨π.toPEquiv.toMatrix, π.symm.toPEquiv.toMatrix, by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext a b
    simp [PEquiv.toMatrix_apply, Matrix.one_apply], by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext a b
    simp [PEquiv.toMatrix_apply, Matrix.one_apply]⟩

theorem permMatrixUnit_conj₂ (p : ℕ) [Fact p.Prime] {m : ℕ} (π : Fin m ≃ Fin m) (R : Matrix (Fin m) (Fin m) (PadicHodge.Qp p)) :
    (permMatrixUnit₂ p π).val * R * (permMatrixUnit₂ p π)⁻¹.val = R.submatrix π π := by
  change π.toPEquiv.toMatrix * R * π.symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp

theorem blk_apply {A : Type} [CommRing A] {n c : ℕ} (M : Fin c → Matrix (Fin n) (Fin n) A) (b b' : Fin n)
    (k k' : Fin c) : PadicHodge.blk M (finProdFinEquiv (b, k)) (finProdFinEquiv (b', k')) =
      if k = k' then M k b b' else 0 := by
  simp [PadicHodge.blk, Matrix.reindex_apply, Matrix.blockDiagonal_apply]

end BlockPermutationConjugation
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockHodgeTateWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights PotentiallyCrystallineClusters BlockClusterWeights

theorem htAt {p N : ℕ} [Fact p.Prime] {L : Fld} [FiniteDimensional ℚ L] {P : Ideal Zb} {j : Qb →+* Ql p}
    {ρ : Rep N (Ol p)} {w : (Qb →+* Ql p) → Multiset ℤ} (hj : PadicHodge.Ind j P)
    (c : PadicHodge.deRhamWithHodgeTateWeights N p L P ρ w) (H : Subgroup (PadicHodge.Γ p)) (o : IsOpen (H : Set (PadicHodge.Γ p))) (le : H ≤ PadicHodge.localGaloisComap j L P)
    (γ : PadicHodge.Γ p) : PadicHodge.HasHT H (PadicHodge.localPullbackRep j ρ) γ (w ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j)) := by
  have hj' : PadicHodge.Ind ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) P := LarsenPink.Ind.gal hj γ
  have h1 := (c.2 _ hj').2
  have h2 := (PadicHodge.hasHodgeTateWeights_pullback_conj_iff (k := L) hj hj' (γ := γ) (fun x => rfl) ρ _).2 h1
  have r := PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) (H := PadicHodge.localGaloisComap j L P) (ρ := PadicHodge.localPullbackRep j ρ) (ρ' := PadicHodge.localPullbackRep j ρ) (X := 1) o le
    (fun g _ => by simp)
  exact ((r.2.2.2.1 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (c.2 j hj).1)).2 γ _).1 h2

theorem conjugate_block_crystalline {p D : ℕ} [Fact p.Prime] {M : Fld} [FiniteDimensional ℚ M] {Z : Rep D (Ol p)} {w : HodgeTateWeightFamily p}
    {P : Ideal Zb} {j : Qb →+* Ql p} (hZp : IsPotCrystallineWithWeights M w Z) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hj : PadicHodge.Ind j P)
    (s : G) : ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧
      U ≤ PadicHodge.localGaloisComap (j.comp (s : Qb →+* Qb)) M (s⁻¹ • P) ∧ PadicHodge.Crys U (PadicHodge.localPullbackRep (j.comp (s : Qb →+* Qb)) Z) ∧
      ∀ H : Subgroup (PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) → H ≤ PadicHodge.localGaloisComap (j.comp (s : Qb →+* Qb)) M (s⁻¹ • P) →
        ∀ γ : PadicHodge.Γ p, PadicHodge.HasHT H (PadicHodge.localPullbackRep (j.comp (s : Qb →+* Qb)) Z) γ
          (w (((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j).comp (s : Qb →+* Qb))) := by
  have hP' : (s⁻¹ • P).IsMaximal := LocalLiftingRing.smul_max s⁻¹ hP
  have hp' : (p : Zb) ∈ s⁻¹ • P := by
    rw [Ideal.mem_inv_pointwise_smul_iff]
    have e : s • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb s) p
    rwa [e]
  have hj' : PadicHodge.Ind (j.comp (s : Qb →+* Qb)) (s⁻¹ • P) := LarsenPink.Ind.comp hj s
  obtain ⟨⟨k', le, fd, c⟩, dr⟩ := hZp _ hP' hp'
  have := fd
  exact ⟨_, LarsenPink.isOpen_localGaloisSubgroup hj' k', Subgroup.comap_mono (loc_mono le), c.2 _ hj',
    fun H o l γ => htAt hj' dr H o l γ⟩

theorem blkEq {p N D : ℕ} [Fact p.Prime] {L M : Fld} {I : Type} [Fintype I] {σ : I → G} {e : Fin N ≃ I × Fin D}
    {Z : Rep D (Ol p)} {B : Rep N (Ol p)} (gal : GalOver L M) (cosetRepresentatives : IsCosetRepresentativeSystem L M σ) (hind : IsInducedInBasis L M σ e Z B)
    (j : Qb →+* Ql p) (g : PadicHodge.Γ p) (hg : PadicHodge.res j g ∈ Gal M) (s t : Fin N) :
    (PadicHodge.localPullbackRep j B g).val s t = if (e s).1 = (e t).1 then
      (PadicHodge.localPullbackRep (j.comp (σ (e s).1 : Qb →+* Qb)) Z g).val (e s).2 (e t).2 else 0 := by
  have hgL : PadicHodge.res j g ∈ Gal L := Gal_anti gal.1 hg
  change algebraMap (Ol p) (Ql p) ((B (PadicHodge.res j g)).val s t) = _
  rw [hind _ hgL s t]
  by_cases hst : (e s).1 = (e t).1
  · rw [if_pos hst]
    have m : (σ (e s).1)⁻¹ * PadicHodge.res j g * σ (e t).1 ∈ Gal M := by
      rw [← hst]; simpa using gal.2 _ (inv_mem (cosetRepresentatives.1 (e s).1)) _ hg
    rw [if_pos m]
    change _ = algebraMap (Ol p) (Ql p) ((Z (PadicHodge.res (j.comp (σ (e s).1 : Qb →+* Qb)) g)).val (e s).2 (e t).2)
    rw [PadicHodge.res_comp, ← hst]
  · rw [if_neg hst]
    have m : (σ (e s).1)⁻¹ * PadicHodge.res j g * σ (e t).1 ∉ Gal M := by
      intro h
      have m₁ : (σ (e s).1)⁻¹ * PadicHodge.res j g * σ (e s).1 ∈ Gal M := by
        simpa using gal.2 _ (inv_mem (cosetRepresentatives.1 (e s).1)) _ hg
      have m₂ : (σ (e s).1)⁻¹ * σ (e t).1 ∈ Gal M := by
        have x : (σ (e s).1)⁻¹ * σ (e t).1 =
            ((σ (e s).1)⁻¹ * PadicHodge.res j g * σ (e s).1)⁻¹ * ((σ (e s).1)⁻¹ * PadicHodge.res j g * σ (e t).1) := by group
        rw [x]; exact mul_mem (inv_mem m₁) h
      obtain ⟨i, -, u⟩ := cosetRepresentatives.2 _ (cosetRepresentatives.1 (e t).1)
      exact hst ((u _ m₂).trans (u _ (by simpa using one_mem (Gal M))).symm)
    rw [if_neg m, map_zero]

theorem inducedBlockDiagonalCrystalline_holds : InducedBlockDiagonalCrystalline := by
  intro p N D _ L M I _ σ e Z B w P j fL fM gal cosetRepresentatives hind hZ hZp hP hp hj
  choose U oU lU cU hU using fun i => conjugate_block_crystalline hZp hP hp hj (σ i)
  refine ⟨PadicHodge.localGaloisComap j M P ⊓ ⨅ i, U i, (LarsenPink.isOpen_localGaloisSubgroup hj M).inter (by
    convert isOpen_iInter_of_finite oU using 1
    exact Subgroup.coe_iInf),
    inf_le_left.trans (Subgroup.comap_mono (loc_mono gal.1)), fun H o le => ⟨fun g hg s t => ?_, fun i => ?_⟩⟩
  · exact blkEq gal cosetRepresentatives hind j g ((LarsenPink.mem_localGaloisSubgroup_iff hj).1 (le hg).1) s t
  · have l : H ≤ U i := le.trans (inf_le_right.trans (iInf_le _ i))
    exact ⟨(PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) o l (X := 1) (fun g _ => by simp)).1 (cU i), PadicHodge.integral_pullback₅ _ _,
      hU i H o (l.trans (lU i))⟩

end BlockHodgeTateWeights
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F
namespace KroneckerTwistIntegrality

variable {p : ℕ} [Fact p.Prime] {n c : ℕ}

def conjugateCharacter (θ : G → (Ol p)ˣ) (s : G) : G → (Ol p)ˣ := fun g => θ (s⁻¹ * g * s)
def tau (j : Qb →+* PadicHodge.Qp p) (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (s : G) : PadicHodge.LRep p (n * 1) :=
  PadicHodge.localPullbackRep j (PolarisedDeformation.tn r (PolarisedDeformation.c1 (conjugateCharacter θ s)))
def rho (j : Qb →+* PadicHodge.Qp p) (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (s : G) : PadicHodge.LRep p n := fun g =>
  Units.map (Matrix.reindexAlgEquiv (PadicHodge.Qp p) (PadicHodge.Qp p) (finCongr (Nat.mul_one n))).toMulEquiv.toMonoidHom
    (tau j r θ s g)

theorem rho_val (j : Qb →+* PadicHodge.Qp p) (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (s : G) (g : PadicHodge.Γ p) :
    (rho j r θ s g).val = Matrix.reindex (finCongr (Nat.mul_one n)) (finCongr (Nat.mul_one n)) (tau j r θ s g).val :=
  rfl

theorem generic_tensor_apply {m : ℕ} (R : Rep n (Ol p)) (R' : Rep m (Ol p)) (h : G) (a b : Fin n) (i k : Fin m) :
    (gen (PolarisedDeformation.tn R R') h).val (finProdFinEquiv (a, i)) (finProdFinEquiv (b, k)) =
      algebraMap (Ol p) (Ql p) ((R h).val a b * (R' h).val i k) := by
  simp [AutomorphyLiftingStatement.gen, PolarisedDeformation.tn, Matrix.GeneralLinearGroup.kronecker]

theorem symm_one (a : Fin n) : (finCongr (Nat.mul_one n)).symm a = finProdFinEquiv (a, 0) := by
  ext; simp

theorem rho_apply (j : Qb →+* PadicHodge.Qp p) (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (s : G) (g : PadicHodge.Γ p) (a b : Fin n) :
    (rho j r θ s g).val a b =
      algebraMap (Ol p) (Ql p) ((r (PadicHodge.res j g)).val a b * (θ (s⁻¹ * PadicHodge.res j g * s) : Ol p)) := by
  rw [rho_val, Matrix.reindex_apply, Matrix.submatrix_apply, symm_one, symm_one]
  show (gen (PolarisedDeformation.tn r (PolarisedDeformation.c1 (conjugateCharacter θ s))) (PadicHodge.res j g)).val _ _ = _
  rw [generic_tensor_apply]
  simp [PolarisedDeformation.c1, TensorProductLifting.dg, conjugateCharacter]

theorem blk_apply {d : ℕ} {A : Type} [CommRing A] (M : Fin d → Matrix (Fin n) (Fin n) A) (a b : Fin n) (i k : Fin d) :
    PadicHodge.blk M (finProdFinEquiv (a, i)) (finProdFinEquiv (b, k)) = if i = k then M i a b else 0 := by
  simp [PadicHodge.blk, Matrix.blockDiagonal_apply]

theorem blk_eq (j : Qb →+* PadicHodge.Qp p) (r : Rep n (Ol p)) (W : Rep c (Ol p)) {L M' : Fld} {σ : Fin c → G}
    {θ : G → (Ol p)ˣ} (hI : TensorProductLifting.IsInd L M' σ θ W) (gal : GalOver L M') (mem : ∀ i, σ i ∈ Gal L)
    (reps : ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M') (g : PadicHodge.Γ p) (hg : PadicHodge.res j g ∈ Gal M') :
    (PadicHodge.localPullbackRep j (PolarisedDeformation.tn r W) g).val = PadicHodge.blk (fun i => (rho j r θ (σ i) g).val) := by
  have hL : PadicHodge.res j g ∈ Gal L := Gal_anti gal.1 hg
  have diag : ∀ i, (σ i)⁻¹ * PadicHodge.res j g * σ i ∈ Gal M' := fun i => by
    simpa using gal.2 _ (inv_mem (mem i)) _ hg
  have off : ∀ i k, (σ i)⁻¹ * PadicHodge.res j g * σ k ∈ Gal M' → i = k := fun i k m => by
    have m' : (σ i)⁻¹ * σ k ∈ Gal M' := by
      have := mul_mem (inv_mem (diag i)) m
      simpa [mul_assoc] using this
    exact (reps _ (mem k)).unique m' (by simp)
  ext x y
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b, k⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [blk_apply]
  show (gen (PolarisedDeformation.tn r W) (PadicHodge.res j g)).val _ _ = _
  rw [generic_tensor_apply, hI _ hL i k, rho_apply]
  by_cases e : i = k
  · subst e; rw [if_pos (diag i), if_pos rfl]
  · rw [if_neg (fun m => e (off i k m)), if_neg e]; simp

theorem tau_kron (j : Qb →+* PadicHodge.Qp p) (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (s : G) (g : PadicHodge.Γ p) :
    (tau j r θ s g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((PadicHodge.localPullbackRep j r g).val ⊗ₖ (PadicHodge.localPullbackRep (j.comp (s : Qb →+* Qb)) (PolarisedDeformation.c1 θ) g).val) := by
  ext x y
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b, k⟩, rfl⟩ := finProdFinEquiv.surjective y
  show (gen (PolarisedDeformation.tn r (PolarisedDeformation.c1 (conjugateCharacter θ s))) (PadicHodge.res j g)).val _ _ = _
  rw [generic_tensor_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
  simp [PadicHodge.localPullbackRep, AutomorphyLiftingStatement.gen, PolarisedDeformation.c1, TensorProductLifting.dg, conjugateCharacter, PadicHodge.res_comp]

theorem integral_local_rho (H : Subgroup (PadicHodge.Γ p)) (j : Qb →+* PadicHodge.Qp p) (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (s : G) :
    PadicHodge.IsIntegralRepOn H (rho j r θ s) := fun g hg a b => by
  rw [rho_val, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact PadicHodge.integral_pullback₅ H (PolarisedDeformation.tn r (PolarisedDeformation.c1 (conjugateCharacter θ s))) g hg _ _

end KroneckerTwistIntegrality
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace LocalHodgeTateWeightsAtEmbedding
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights PotentiallyCrystallineClusters

theorem htAt {p N : ℕ} [Fact p.Prime] {L : Fld} {P : Ideal Zb} {j : Qb →+* Ql p}
    {ρ : Rep N (Ol p)} {w : (Qb →+* Ql p) → Multiset ℤ} (_hP : P.IsMaximal) (hj : PadicHodge.Ind j P)
    (c : PadicHodge.deRhamWithHodgeTateWeights N p L P ρ w) (H : Subgroup (PadicHodge.Γ p)) (o : IsOpen (H : Set (PadicHodge.Γ p))) (le : H ≤ PadicHodge.localGaloisComap j L P)
    (γ : PadicHodge.Γ p) : PadicHodge.HasHT H (PadicHodge.localPullbackRep j ρ) γ (w ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j)) := by
  have hj' : PadicHodge.Ind ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) P := LarsenPink.Ind.gal hj γ
  have h1 := (c.2 _ hj').2
  have h2 := (PadicHodge.hasHodgeTateWeights_pullback_conj_iff (k := L) hj hj' (γ := γ) (fun x => rfl) ρ _).2 h1
  have r := PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) (H := PadicHodge.localGaloisComap j L P) (ρ := PadicHodge.localPullbackRep j ρ) (ρ' := PadicHodge.localPullbackRep j ρ) (X := 1) o le
    (fun g _ => by simp)
  exact ((r.2.2.2.1 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (c.2 j hj).1)).2 γ _).1 h2

theorem htX_holds : HtX := by
  intro p n _ ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb P j hP hp hj
  refine ⟨fun γ => multisetSumset (μ ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j)) (d.ν ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j)),
    fun H o le γ => ⟨(d.wt _).2, htAt hP hj (hpb P hP hp).2 H o le γ, htAt hP hj (hpc P hP hp).2 H o le γ⟩⟩

end LocalHodgeTateWeightsAtEmbedding
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.IwahoriBaseChangeGram
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def IwahoriBaseChangeStronglyIrr : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (π : Cusp K (Fin 2))
  (r : Rep 2 (Ol p)) (P : Ideal Zb) (m : ℕ) (Y : Fld), Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) r →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) → DeRhamReciprocity.StrIrr K r → DeRhamReciprocity.IsAvoidField K Y → P.IsMaximal → Spl K P → (p : Zb) ∉ P → HasIwahoriFixedVector π P →
  ∃ (L : Fld) (_ : NumberField L) (πL : Cusp L (Fin 2)), K ≤ L ∧ FieldTower₃ K L ∧ Fd L ∧ IsUnitaryConjSelfDual πL ∧ πL.IsRegularAlgebraic ∧
    AutomorphyLifting.E.IsAttachedHalfExponent πL ι (AutomorphyLifting.E.hf 2) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen r) ∧ Spl L P ∧ HasIwahoriFixedVector πL P ∧
    Ine P ⊓ Gal K ≤ Gal L ∧ GaloisComparison.qq L P ≡ 1 [MOD p ^ m] ∧ LinearlyDisjointFromGalois K L Y

end DeRhamReciprocity.F.IwahoriBaseChangeGram
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

abbrev TraceDetDiamondVariables (L : Fld) : Type := Gal L ⊕ (Gal L ⊕ (Gal L × Fin 2))

def evM {p : ℕ} [Fact p.Prime] (L : Fld) (ρ : Rep 2 (Ol p)) (ζ : G → Fin 2 → Ol p) : TraceDetDiamondVariables L → Ol p :=
  Sum.elim (fun g => (ρ g).val.trace) (Sum.elim (fun g => (ρ g).val.det) fun v => ζ v.1 v.2)

def gram {p : ℕ} [Fact p.Prime] (ρ : Rep 2 (Ol p)) (h : Fin 4 → G) : Ol p :=
  (Matrix.of fun a b : Fin 4 => (ρ (h a * h b)).val.trace).det

def IwahoriDiamondInterpolationLaw : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ b : ℕ, ∀ (ι : Ql p ≃+* ℂ) (L : Fld) [NumberField L]
  (πL : Cusp L (Fin 2)) (r : Rep 2 (Ol p)) (P : Ideal Zb) (k : ℕ), Fd L → IsUnitaryConjSelfDual πL → πL.IsRegularAlgebraic →
  AutomorphyLifting.E.IsAttachedHalfExponent πL ι (AutomorphyLifting.E.hf 2) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen r) → P.IsMaximal → Spl L P → (p : Zb) ∉ P → HasIwahoriFixedVector πL P →
  AutomorphyLifting.E.Rg πL → AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 L → (∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → 2 ≤ GaloisComparison.qq L P' ∧ p ^ k ≤ GaloisComparison.qq L P') →
  GaloisComparison.qq L P ≡ 1 [MOD p ^ (k + b)] →
  ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep 2 (Ol p)) (ζ : J → G → Fin 2 → Ol p),
    (∀ j, IsRep (Gal L) (ρ j)) ∧
    (∀ Q : MvPolynomial (TraceDetDiamondVariables L) (Ol p), (∀ j, MvPolynomial.eval (evM L (ρ j) (ζ j)) Q = 0) →
      (p : Ol p) ^ k ∣ MvPolynomial.eval (evM L r fun _ _ => 1) Q) ∧
    ∀ j, Irr (Gal L) (gen (ρ j)) → ∀ g ∈ Ine P ⊓ Gal L,
      (ρ j g).val.trace = ζ j g 0 + ζ j g 1 ∧ (ρ j g).val.det = ζ j g 0 * ζ j g 1

def TraceGramDetVanishes : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup G) (ρ : Rep 2 (Ol p)) (h : Fin 4 → G),
  IsRep H ρ → (∀ a, h a ∈ H) → ¬ Irr H (gen ρ) → gram ρ h = 0

def IwahoriPrincipalSeriesGram : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ b : ℕ, ∀ (ι : Ql p ≃+* ℂ) (L : Fld) [NumberField L]
  (πL : Cusp L (Fin 2)) (r : Rep 2 (Ol p)) (P : Ideal Zb) (k c : ℕ) (h : Fin 4 → G), Fd L → IsUnitaryConjSelfDual πL → πL.IsRegularAlgebraic →
  AutomorphyLifting.E.IsAttachedHalfExponent πL ι (AutomorphyLifting.E.hf 2) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen r) → P.IsMaximal → Spl L P → (p : Zb) ∉ P → HasIwahoriFixedVector πL P →
  AutomorphyLifting.E.Rg πL → AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 L → (∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → 2 ≤ GaloisComparison.qq L P' ∧ p ^ (k + c) ≤ GaloisComparison.qq L P') →
  (∀ a, h a ∈ Gal L) → gram r h ∣ (p : Ol p) ^ c → GaloisComparison.qq L P ≡ 1 [MOD p ^ (k + c + b)] → ∀ g ∈ Ine P ⊓ Gal L,
    (r g).val.trace - 2 ∈ Ideal.span {((p : Ol p) ^ k)} ∧ (r g).val.det - 1 ∈ Ideal.span {((p : Ol p) ^ k)}

end DeRhamReciprocity.F.IwahoriDiamondInterpolation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.IwahoriBaseChangeGram
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def IwahoriUnipotentBigImage : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (π : Cusp K (Fin 2))
  (r : Rep 2 (Ol p)) (P : Ideal Zb), Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) →
  DeRhamReciprocity.HasBigAdjointImage K r → P.IsMaximal → Spl K P → (p : Zb) ∉ P → HasIwahoriFixedVector π P → ∀ g ∈ Ine P ⊓ Gal K, ((gen r g).val - 1) ^ 2 = 0

def IwahoriBaseChangeBoundedGram : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (π : Cusp K (Fin 2))
  (r : Rep 2 (Ol p)) (P : Ideal Zb), Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) →
  DeRhamReciprocity.HasBigAdjointImage K r → P.IsMaximal → Spl K P → (p : Zb) ∉ P → HasIwahoriFixedVector π P → ∃ c : ℕ, ∀ m : ℕ,
  ∃ (L : Fld) (_ : NumberField L) (πL : Cusp L (Fin 2)) (h : Fin 4 → G), Fd L ∧ IsUnitaryConjSelfDual πL ∧ πL.IsRegularAlgebraic ∧
    AutomorphyLifting.E.IsAttachedHalfExponent πL ι (AutomorphyLifting.E.hf 2) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen r) ∧ Spl L P ∧ HasIwahoriFixedVector πL P ∧ Ine P ⊓ Gal K ≤ Gal L ∧
    GaloisComparison.qq L P ≡ 1 [MOD p ^ m] ∧ AutomorphyLifting.E.Rg πL ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 L ∧
    (∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → 2 ≤ GaloisComparison.qq L P' ∧ p ^ m ≤ GaloisComparison.qq L P') ∧
    (∀ a, h a ∈ Gal L) ∧ IwahoriDiamondInterpolation.gram r h ∣ (p : Ol p) ^ c

def ExistsTraceGramWitness : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (r : Rep 2 (Ol p)), Fd K → IsRep (Gal K) r → DeRhamReciprocity.HasBigAdjointImage K r →
  ∃ (h : Fin 4 → G) (c : ℕ), (∀ a, h a ∈ Gal K) ∧ IwahoriDiamondInterpolation.gram r h ∣ (p : Ol p) ^ c

def IwahoriUnramifiedTower : Prop := ∀ (p : ℕ) (K Y : Fld) (P : Ideal Zb) (B : Finset ℕ) (m : ℕ), p.Prime → Fd K → DeRhamReciprocity.IsAvoidField K Y →
  P.IsMaximal → Spl K P → (p : Zb) ∉ P → ∃ L : Fld, FieldTower₃ K L ∧ Fd L ∧ LinearlyDisjointFromGalois K L Y ∧ Ine P ⊓ Gal K ≤ Gal L ∧
    GaloisComparison.qq L P ≡ 1 [MOD p ^ m] ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 L ∧
    (∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → 2 ≤ GaloisComparison.qq L P' ∧ p ^ m ≤ GaloisComparison.qq L P') ∧
    ∀ P' : Ideal Zb, P'.IsMaximal → ¬ Off B P' → Spl L P'

end DeRhamReciprocity.F.IwahoriBaseChangeGram
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DeRhamReciprocity.F.IwahoriBaseChangeGram

theorem iwahoriUnipotentBigImage_of (hPS : IwahoriDiamondInterpolation.IwahoriPrincipalSeriesGram) (hW : IwahoriBaseChangeBoundedGram) : IwahoriUnipotentBigImage := by
  intro p _ ι K _ π r P hK hC hRA hA hS hB hP hSp hp hI g hg
  apply UnipotentOfCongruence.unip_of_cong
  intro k
  obtain ⟨b, hb⟩ := hPS p
  obtain ⟨c, hc⟩ := hW p ι K π r P hK hC hRA hA hS hB hP hSp hp hI
  obtain ⟨L, _, πL, h, hFd, hCs, hRAL, hAL, hSL, hSpL, hIL, hIne, hq, hRg, hBf, hBig, hh, hgr⟩ := hc (k + c + b)
  refine hb ι L πL r P k c h hFd hCs hRAL hAL hSL hP hSpL hp hIL hRg hBf (fun P' h1 h2 => ⟨(hBig P' h1 h2).1,
    le_trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)) (hBig P' h1 h2).2⟩) hh hgr hq g ⟨hg.1, hIne hg⟩

end DeRhamReciprocity.F.IwahoriBaseChangeGram
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing IsDedekindDomain Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
open _root_.TameTaylorWilesSystems hiding Aut
open DeRhamReciprocity.W

abbrev DgV (l : ℕ) {a : ℕ} {K : Fld} [NumberField K] (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)) :
    Type := (w : {w : TameTaylorWilesSystems.Pl K // w ∈ Q ∧ (l : 𝓞 K) ∉ w.asIdeal}) × J w.1

def toO {l : ℕ} [Fact l.Prime] (x : Ql l) : Ol l := if h : x ∈ Ol l then ⟨x, h⟩ else 0

def DiamondCongruence : Prop := ∀ (l a k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (𝒢 : DefiniteUnitaryGroupDatum l a K ∅)
  (wt wt' : (K →+* ℂ) → Fin a → ℤ) (𝒟 : UnitaryDatumOne 𝒢 ι wt) (𝒟' : UnitaryDatumOne 𝒢 ι wt') (Q : Finset (TameTaylorWilesSystems.Pl K))
  (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)) (S : TameTaylorWilesSystems.Pl K → Type) [∀ w, Fintype (S w)] [∀ w, Nonempty (S w)]
  (η : ∀ w : TameTaylorWilesSystems.Pl K, S w → Gv w a → Ql l)
  (m : ∀ w : TameTaylorWilesSystems.Pl K, S w → Ql l), 0 < a → PolarisedDeformation.Fd K → 𝒢.n = 1 → (∀ g, 𝒢.ρ g = 1) →
  IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) →
  (∀ s : ∀ w, S w, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J fun w => η w (s w)) →
  (∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → ∀ s, ∀ g ∈ J w, η w s g ∈ Ol l) →
  Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) →
  (∀ w ∈ Q, ∀ g ∈ J w, ‖∑ s, m w s * η w s g - 1‖ ≤ ‖(l : Ql l)‖ ^ k) →
  (∀ u ∈ 𝒢.D.levelAtPlaces Q J, (∀ i j, ‖(𝒟.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) →
  ∀ x, 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun _ _ => 1) ≠ ⊥ →
    ∃ (X₀ : Finset 𝒟'.X) (D : Set G) (sx : 𝒟'.X → ∀ w, S w), D ⊆ Gal K ∧ (Gal K : Set G) ⊆ closure D ∧
      (∀ x' ∈ X₀, 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (sx x' w)) ≠ ⊥) ∧
      ∀ Qp : MvPolynomial ((D × ℕ) ⊕ DgV l Q J) (Ol l),
        (∀ x' : X₀, MvPolynomial.eval (Sum.elim (fun v : D × ℕ => (𝒟'.r x'.1 v.1).val.charpoly.coeff v.2)
          fun v => toO (η v.1.1 (sx x'.1 v.1.1) v.2)) Qp = 0) →
        (l : Ol l) ^ k ∣ MvPolynomial.eval (Sum.elim (fun v : D × ℕ => (𝒟.r x v.1).val.charpoly.coeff v.2)
          fun _ => 1) Qp

def DenseExtensionWithVariables : Prop := ∀ (l n k : ℕ) [Fact l.Prime] (L : Fld) (J : Type) [Fintype J] (D : Set G) (V : Type)
  (r : Rep n (Ol l)) (ρ : J → Rep n (Ol l)) (z : J → V → Ol l), 0 < n → D ⊆ Gal L → (Gal L : Set G) ⊆ closure D →
  IsRep (Gal L) r → (∀ j, IsRep (Gal L) (ρ j)) →
  (∀ Q : MvPolynomial ((D × ℕ) ⊕ V) (Ol l),
    (∀ j, MvPolynomial.eval (Sum.elim (fun v : D × ℕ => (ρ j v.1).val.charpoly.coeff v.2) (z j)) Q = 0) →
    (l : Ol l) ^ k ∣ MvPolynomial.eval (Sum.elim (fun v : D × ℕ => (r v.1).val.charpoly.coeff v.2) fun _ => 1) Q) →
  ∀ Q : MvPolynomial ((Gal L × ℕ) ⊕ V) (Ol l),
    (∀ j, MvPolynomial.eval (Sum.elim (fun v : Gal L × ℕ => (ρ j v.1).val.charpoly.coeff v.2) (z j)) Q = 0) →
    (l : Ol l) ^ k ∣ MvPolynomial.eval (Sum.elim (fun v : Gal L × ℕ => (r v.1).val.charpoly.coeff v.2) fun _ => 1) Q

def InertiaDiamondAtSplitPlace : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb),
  0 < n → TameTaylorWilesSystems.Ov w P → PolarisedDeformation.Spl K P → (l : Zb) ∉ P →
  ∃ t : G → Fin n → Gv w n, (∀ g ∈ Ine P ⊓ Gal K, ∀ i, t g i ∈ IwahoriSubgroup₃ w n) ∧
    ∀ (π : Cusp K (Fin n)) (R : Rep n (Ol l)) (χ : Fin n → Fv w → ℂ), π.Unitary → AutomorphyLifting.E.LocalGlobalCompatibleEveryRank π ι R →
      (∀ i, IsTameChar w (χ i)) → (∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y) →
      Iso (π.loc w).π (IwahoriSubgroup₃ w n) (chB w (fun i => i.val) χ) ≠ ⊥ →
      ∀ g ∈ Ine P ⊓ Gal K, (gen R g).val.charpoly.map (ι : Ql l →+* ℂ) =
        ∏ i, (X - C (chB w (fun i => i.val) χ (t g i)))
def InertiaDiamondAtConjugatePrime : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (w : TameTaylorWilesSystems.Pl K)
  (P' P : Ideal Zb), 0 < n → PolarisedDeformation.Fd K → TameTaylorWilesSystems.Ov w P' → AutomorphyLiftingStatement.Same (PolarisedDeformation.kp K) P' P → PolarisedDeformation.Spl K P → (l : Zb) ∉ P →
  ∃ t : G → Fin n → Gv w n, (∀ g ∈ Ine P ⊓ Gal K, ∀ i, t g i ∈ IwahoriSubgroup₃ w n) ∧
    ∀ (π : Cusp K (Fin n)) (R : Rep n (Ol l)) (χ : Fin n → Fv w → ℂ), π.Unitary → PolarisedDeformation.IsUnitaryConjSelfDual π → AutomorphyLifting.E.LocalGlobalCompatibleEveryRank π ι R → IsRep (Gal K) R →
      (∀ i, IsTameChar w (χ i)) → (∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y) →
      Iso (π.loc w).π (IwahoriSubgroup₃ w n) (chB w (fun i => i.val) χ) ≠ ⊥ →
      ∀ g ∈ Ine P ⊓ Gal K, (gen R g).val.charpoly.map (ι : Ql l →+* ℂ) =
        ∏ i, (X - C (chB w (fun i => i.val) χ (t g i)))
def InertiaDiamondOfGlobalisation : Prop := AutomorphicTensorProduct.UnitaryCuspSmallCentres → BaseChangeAndInduction.Glob → InertiaDiamondAtSplitPlace

def NearTr : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) (V J : Type) [Fintype J] (r : Rep 2 (Ol l))
  (ρ : J → Rep 2 (Ol l)) (z : J → V → Ol l) (k : ℕ) (e : G → Fin 2 → Option V),
  (∀ Q : MvPolynomial ((Gal K × ℕ) ⊕ V) (Ol l),
    (∀ j, MvPolynomial.eval (Sum.elim (fun v : Gal K × ℕ => (ρ j v.1).val.charpoly.coeff v.2) (z j)) Q = 0) →
    (l : Ol l) ^ k ∣ MvPolynomial.eval (Sum.elim (fun v : Gal K × ℕ => (r v.1).val.charpoly.coeff v.2) fun _ => 1) Q) →
  ∀ Q : MvPolynomial (TraceDetDiamondVariables K) (Ol l),
    (∀ j, MvPolynomial.eval (evM K (ρ j) fun g i => (e g i).elim 1 (z j)) Q = 0) →
    (l : Ol l) ^ k ∣ MvPolynomial.eval (evM K r fun _ _ => 1) Q

def DecompositionFixesRootsOfUnity₂ : Prop := ∀ (l N : ℕ) (K : Fld) [NumberField K] (P : Ideal Zb), l.Prime → P.IsMaximal → (l : Zb) ∉ P →
  GaloisComparison.qq K P ≡ 1 [MOD l ^ N] → loc K P ≤ Gal (cyc (l ^ N))

end DeRhamReciprocity.F.IwahoriDiamondInterpolation

namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
open _root_.TameTaylorWilesSystems hiding Aut
open DeRhamReciprocity.W
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def RankTwoDiamondInterpolation : Prop := ∀ (l k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin 2))
  (r : Rep 2 (Ol l)) (U U₀ : Set (Ideal Zb)) (P₀ : Ideal Zb), 0 < k → AutomorphyLifting.E.Rg π → AutomorphyLifting.IsDefiniteUnitaryBaseField l 2 K →
  AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) r → IsSplitPlaceSetAwayFromEll l K U → IsSplitPlaceSetAwayFromEll l K U₀ → Disjoint U U₀ → P₀ ∈ U →
  (∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc (l ^ (k + 2)))) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → 2 ≤ GaloisComparison.qq K P ∧ l ^ k ≤ GaloisComparison.qq K P) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → P ∉ U₀ → (l : Zb) ∉ P → Sph π P) →
  ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep 2 (Ol l)) (ζ : J → G → Fin 2 → Ol l),
    (∀ j, IsRep (Gal K) (ρ j)) ∧
    (∀ Q : MvPolynomial (TraceDetDiamondVariables K) (Ol l), (∀ j, MvPolynomial.eval (evM K (ρ j) (ζ j)) Q = 0) →
      (l : Ol l) ^ k ∣ MvPolynomial.eval (evM K r fun _ _ => 1) Q) ∧
    ∀ j, Irr (Gal K) (gen (ρ j)) → ∀ g ∈ Ine P₀ ⊓ Gal K,
      (ρ j g).val.trace = ζ j g 0 + ζ j g 1 ∧ (ρ j g).val.det = ζ j g 0 * ζ j g 1
def IwahoriLevelConjugatePlaces : Prop := ∀ (K : Fld) [NumberField K] (π : Cusp K (Fin 2)) (P : Ideal Zb), Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic →
  P.IsMaximal → Spl K P → HasIwahoriFixedVector π P → ∀ g ∈ Gal (kp K), HasIwahoriFixedVector π (g • P)

def IwahoriDiamondOfRankTwo : Prop := RankTwoDiamondInterpolation → DecompositionFixesRootsOfUnity₂ → IwahoriLevelConjugatePlaces → IwahoriDiamondInterpolationLaw

end DeRhamReciprocity.F.IwahoriDiamondInterpolation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
namespace DiamondPolynomialEvaluation

def phi (K : Fld) (l : ℕ) [Fact l.Prime] (V : Type) (e : G → Fin 2 → Option V) : TraceDetDiamondVariables K → MvPolynomial ((Gal K × ℕ) ⊕ V) (Ol l) :=
  Sum.elim (fun g => -MvPolynomial.X (Sum.inl (g, 1)))
    (Sum.elim (fun g => MvPolynomial.X (Sum.inl (g, 0))) fun v => (e v.1 v.2).elim 1 fun x => MvPolynomial.X (Sum.inr x))

theorem ev {l : ℕ} [Fact l.Prime] (K : Fld) (V : Type) (e : G → Fin 2 → Option V) (ρ : Rep 2 (Ol l)) (z : V → Ol l) :
    (fun v => MvPolynomial.eval (Sum.elim (fun w : Gal K × ℕ => (ρ w.1).val.charpoly.coeff w.2) z) (phi K l V e v)) =
      evM K ρ (fun g i => (e g i).elim 1 z) := by
  funext v
  rcases v with g | g | ⟨g, i⟩
  · simp [phi, evM, Matrix.trace_eq_neg_charpoly_coeff]
  · simp [phi, evM, Matrix.det_eq_sign_charpoly_coeff]
  · simp only [phi, evM, Sum.elim_inr, Sum.elim_inl]
    cases e g i <;> simp

theorem one_elim {l : ℕ} [Fact l.Prime] (V : Type) (e : G → Fin 2 → Option V) :
    (fun g i => (e g i).elim (1 : Ol l) fun _ => 1) = fun _ _ => 1 := by
  funext g i
  cases e g i <;> rfl

theorem bind_eval {l : ℕ} [Fact l.Prime] (K : Fld) (V : Type) (e : G → Fin 2 → Option V) (f : (Gal K × ℕ) ⊕ V → Ol l)
    (Q : MvPolynomial (TraceDetDiamondVariables K) (Ol l)) :
    MvPolynomial.eval f (MvPolynomial.bind₁ (phi K l V e) Q) =
      MvPolynomial.eval (fun v => MvPolynomial.eval f (phi K l V e v)) Q :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id _) f _ Q

end DiamondPolynomialEvaluation

theorem nearTr_holds : NearTr := by
  intro l _ K V J _ r ρ z k e H Q hQ
  have := H (MvPolynomial.bind₁ (DiamondPolynomialEvaluation.phi K l V e) Q) (fun j => by
    rw [DiamondPolynomialEvaluation.bind_eval, DiamondPolynomialEvaluation.ev]
    exact hQ j)
  rwa [DiamondPolynomialEvaluation.bind_eval, DiamondPolynomialEvaluation.ev, DiamondPolynomialEvaluation.one_elim] at this

end DeRhamReciprocity.F.IwahoriDiamondInterpolation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

namespace GramPolynomialEvaluation

theorem cancelPow {R : Type} [CommRing R] [IsDomain R] (q d y : R) (c k : ℕ) (hq : q ≠ 0) (hd : d ∣ q ^ c)
    (h : q ^ (k + c) ∣ d * y) : q ^ k ∣ y := by
  obtain ⟨u, hu⟩ := hd
  obtain ⟨t, ht⟩ := h
  have e : q ^ c * y = q ^ c * (q ^ k * (t * u)) := by
    calc q ^ c * y = d * y * u := by rw [hu]; ring
      _ = q ^ (k + c) * t * u := by rw [ht]
      _ = q ^ c * (q ^ k * (t * u)) := by ring
  exact ⟨t * u, mul_left_cancel₀ (pow_ne_zero _ hq) e⟩

theorem pNe (p : ℕ) [Fact p.Prime] : (p : Ol p) ≠ 0 := by
  intro h
  have h2 : ((p : Ol p) : Ql p) = 0 := by rw [h]; rfl
  have h3 : ((p : ℕ) : Ql p) = 0 := by simpa using h2
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h3)

def gramPolynomial (L : Fld) {p : ℕ} [Fact p.Prime] (h : Fin 4 → G) (hh : ∀ a, h a ∈ Gal L) : MvPolynomial (TraceDetDiamondVariables L) (Ol p) :=
  (Matrix.of fun a b : Fin 4 => (MvPolynomial.X (Sum.inl ⟨h a * h b, (Gal L).mul_mem (hh a) (hh b)⟩) :
    MvPolynomial (TraceDetDiamondVariables L) (Ol p))).det

theorem eval_gramPolynomial (L : Fld) {p : ℕ} [Fact p.Prime] (h : Fin 4 → G) (hh : ∀ a, h a ∈ Gal L) (ρ : Rep 2 (Ol p))
    (ζ : G → Fin 2 → Ol p) : MvPolynomial.eval (evM L ρ ζ) (gramPolynomial L h hh) = gram ρ h := by
  unfold gramPolynomial gram
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, evM]

end GramPolynomialEvaluation
end DeRhamReciprocity.F.IwahoriDiamondInterpolation

namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace GramPolynomialEvaluation

theorem step (L : Fld) {p : ℕ} [Fact p.Prime] (J : Type) [Fintype J] (ρ : J → Rep 2 (Ol p)) (ζ : J → G → Fin 2 → Ol p)
    (r : Rep 2 (Ol p)) (k c : ℕ) (h : Fin 4 → G) (hh : ∀ a, h a ∈ Gal L) (hgr : gram r h ∣ (p : Ol p) ^ c)
    (hnear : ∀ Q : MvPolynomial (TraceDetDiamondVariables L) (Ol p), (∀ j, MvPolynomial.eval (evM L (ρ j) (ζ j)) Q = 0) →
      (p : Ol p) ^ (k + c) ∣ MvPolynomial.eval (evM L r fun _ _ => 1) Q)
    (R : MvPolynomial (TraceDetDiamondVariables L) (Ol p)) (hR : ∀ j, gram (ρ j) h ≠ 0 → MvPolynomial.eval (evM L (ρ j) (ζ j)) R = 0) :
    (p : Ol p) ^ k ∣ MvPolynomial.eval (evM L r fun _ _ => 1) R := by
  have h1 := hnear (gramPolynomial L h hh * R) (by
    intro j
    rw [map_mul, eval_gramPolynomial]
    by_cases hj : gram (ρ j) h = 0
    · rw [hj, zero_mul]
    · rw [hR j hj, mul_zero])
  rw [map_mul, eval_gramPolynomial] at h1
  exact cancelPow _ _ _ c k (pNe p) hgr h1

end GramPolynomialEvaluation

open GramPolynomialEvaluation in
theorem iwahoriPrincipalSeriesGram_of : IwahoriDiamondInterpolationLaw → TraceGramDetVanishes → IwahoriPrincipalSeriesGram := by
  intro hD hG p _
  obtain ⟨b, hb⟩ := hD p
  refine ⟨b, ?_⟩
  intro ι L _ πL r P k c h h1 h2 h3 h4 h5 h6 h7 h8 h9 e1 e2 e3 hh hgr hq g hg
  obtain ⟨J, _, ρ, ζ, hrep, hnear, hirr⟩ := hb ι L πL r P (k + c) h1 h2 h3 h4 h5 h6 h7 h8 h9 e1 e2 e3 hq
  have hirr' : ∀ j, gram (ρ j) h ≠ 0 → Irr (Gal L) (gen (ρ j)) := fun j hj => by
    by_contra hn
    exact hj (hG p (Gal L) (ρ j) h (hrep j) hh hn)
  let gL : Gal L := ⟨g, hg.2⟩
  have hT := step L J ρ ζ r k c h hh hgr hnear
    (MvPolynomial.X (Sum.inl gL) - MvPolynomial.X (Sum.inr (Sum.inr (gL, 0))) -
      MvPolynomial.X (Sum.inr (Sum.inr (gL, 1)))) (fun j hj => by
      have := (hirr j (hirr' j hj) g hg).1
      simp only [map_sub, MvPolynomial.eval_X, evM, Sum.elim_inl, Sum.elim_inr, gL]
      rw [this]; ring)
  have hDt := step L J ρ ζ r k c h hh hgr hnear
    (MvPolynomial.X (Sum.inr (Sum.inl gL)) - MvPolynomial.X (Sum.inr (Sum.inr (gL, 0))) *
      MvPolynomial.X (Sum.inr (Sum.inr (gL, 1)))) (fun j hj => by
      have := (hirr j (hirr' j hj) g hg).2
      simp only [map_sub, map_mul, MvPolynomial.eval_X, evM, Sum.elim_inl, Sum.elim_inr, gL]
      rw [this]; ring)
  simp only [map_sub, map_mul, MvPolynomial.eval_X, evM, Sum.elim_inl, Sum.elim_inr, gL] at hT hDt
  refine ⟨Ideal.mem_span_singleton.mpr ?_, Ideal.mem_span_singleton.mpr ?_⟩
  · have e : (r g).val.trace - 2 = (r g).val.trace - 1 - 1 := by ring
    rw [e]; exact hT
  · have e : (r g).val.det - 1 = (r g).val.det - 1 * 1 := by ring
    rw [e]; exact hDt

end DeRhamReciprocity.F.IwahoriDiamondInterpolation
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
namespace CyclicResidueQuotient

theorem cyc : DecompositionFixesRootsOfUnity₂ := by
  intro l N K _ P hl hP hlP hq
  apply DeRhamReciprocity.W.cycLoc_holds l N K P hl inferInstance hP hlP
  rcases Nat.eq_zero_or_pos (GaloisComparison.qq K P) with h | h
  · rw [h]; simp
  · exact (Nat.modEq_iff_dvd' h).1 hq.symm

end CyclicResidueQuotient
end DeRhamReciprocity.F.IwahoriDiamondInterpolation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing MvPolynomial Filter Topology

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
namespace DenseExtensionExtraVariables
variable {l n : ℕ} [Fact l.Prime]

theorem dense {H : Subgroup G} {J V : Type} [Fintype J] {D : Set G} {r : Rep n (Ol l)} {ρ : J → Rep n (Ol l)}
    {z : J → V → Ol l} {k : ℕ} (hD : D ⊆ H) (hc : (H : Set G) ⊆ closure D) (hr : IsRep H r)
    (hρ : ∀ j, IsRep H (ρ j))
    (h : ∀ Q : MvPolynomial ((D × ℕ) ⊕ V) (Ol l),
      (∀ j, eval (Sum.elim (fun v : D × ℕ => (ρ j v.1).val.charpoly.coeff v.2) (z j)) Q = 0) →
      (l : Ol l) ^ k ∣ eval (Sum.elim (fun v : D × ℕ => (r v.1).val.charpoly.coeff v.2) fun _ => 1) Q)
    (Q : MvPolynomial ((H × ℕ) ⊕ V) (Ol l))
    (hQ : ∀ j, eval (Sum.elim (fun v : H × ℕ => (ρ j v.1).val.charpoly.coeff v.2) (z j)) Q = 0) :
    (l : Ol l) ^ k ∣ eval (Sum.elim (fun v : H × ℕ => (r v.1).val.charpoly.coeff v.2) fun _ => 1) Q := by
  obtain ⟨δ, d0, hδ⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.bound (Sum.elim (fun v : D × ℕ => (r v.1).val.charpoly.coeff v.2) fun _ => 1)
    (fun j => Sum.elim (fun v : D × ℕ => (ρ j v.1).val.charpoly.coeff v.2) (z j)) k h
  apply DeRhamReciprocity.W.UnitCoefficientExtension.dvd_of_le
  have nb : ∀ g : H, (𝓝[D] (g : G)).NeBot := fun g => mem_closure_iff_nhdsWithin_neBot.1 (hc g.2)
  let P : G → ℕ → MvPolynomial ((D × ℕ) ⊕ V) (Ol l) := fun g i =>
    if a : g ∈ D then X (Sum.inl (⟨g, a⟩, i)) else 0
  let F := Filter.pi fun g : H => 𝓝[D] (g : G)
  let S : (H → G) → (H × ℕ) ⊕ V → MvPolynomial ((D × ℕ) ⊕ V) (Ol l) := fun d =>
    Sum.elim (fun v : H × ℕ => P (d v.1) v.2) fun u => X (Sum.inr u)
  have key : ∀ (x : Rep n (Ol l)) (w : V → Ol l), IsRep H x → Tendsto (fun d : H → G =>
      ‖((eval (Sum.elim (fun v : D × ℕ => (x v.1).val.charpoly.coeff v.2) w) (bind₁ (S d) Q) : Ol l) : Ql l)‖) F
      (𝓝 ‖((eval (Sum.elim (fun v : H × ℕ => (x v.1).val.charpoly.coeff v.2) w) Q : Ol l) : Ql l)‖) := by
    intro x w hx
    simp only [UnitarySimilitudeShimura.IdempotentLifting₂.eval_bind]
    refine (UnitarySimilitudeShimura.IdempotentLifting₂.tend (fun v => ?_) Q).norm
    rcases v with v | u
    · simp only [S, Sum.elim_inl]
      have t := ((DeRhamReciprocity.W.UnitCoefficientExtension.cont hx v.2 v.1 v.1.2).mono hD).tendsto
      refine Tendsto.comp (g := fun d => ((eval (Sum.elim (fun v : D × ℕ => (x v.1).val.charpoly.coeff v.2) w)
        (P d v.2) : Ol l) : Ql l)) ?_ (tendsto_eval_pi _ v.1)
      exact Tendsto.congr' (eventually_nhdsWithin_of_forall fun d hd => by simp [P, hd]) t
    · simp only [S, Sum.elim_inr, eval_X]
      exact tendsto_const_nhds
  refine le_of_tendsto (key r (fun _ => 1) hr) ?_
  filter_upwards [eventually_all.2 fun j => (key _ (z j) (hρ j)).eventually_lt_const
    (by rw [hQ j]; simpa using d0)] with d hd
  exact hδ _ hd

theorem denseExtensionWithVariables_holds : DenseExtensionWithVariables := by
  intro l n k _ L J _ D V r ρ z _ hD hc hr hρ h Q hQ
  exact dense hD hc hr hρ h Q hQ

end DenseExtensionExtraVariables
end DeRhamReciprocity.F.IwahoriDiamondInterpolation
end
end
section

namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation

theorem decompositionFixesRootsOfUnity_holds : DecompositionFixesRootsOfUnity₂ := CyclicResidueQuotient.cyc

theorem denseExtensionWithVariables_holds₂ : DenseExtensionWithVariables := DenseExtensionExtraVariables.denseExtensionWithVariables_holds

end DeRhamReciprocity.F.IwahoriDiamondInterpolation

end
section

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation

theorem iwahoriLevelConjugatePlaces_of (hG : BaseChangeAndInduction.Glob) : IwahoriLevelConjugatePlaces := by
  intro K _ π P _ conjSelfDual₂ _ _ _ hI g hg
  exact PolarisedDeformation.kb.iwa_smul hG (by norm_num) conjSelfDual₂ hg hI

end DeRhamReciprocity.F.IwahoriDiamondInterpolation

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

namespace IwahoriGaloisOrbit

lemma natCast_smul' (g : G) (n : ℕ) : g • (n : Zb) = n :=
  map_natCast (MulSemiringAction.toRingHom G Zb g) n

lemma nat_mem_smul {g : G} {P : Ideal Zb} {n : ℕ} : (n : Zb) ∈ g • P ↔ (n : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, natCast_smul']

lemma exP {P : Ideal Zb} (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  refine ⟨p, hp, ?_⟩
  have : (p : ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
  simpa [Ideal.mem_comap] using this

lemma spl_smul {K : Fld} (fd : Fd K) {P : Ideal Zb} (h : Spl K P) {g : G} (hg : g ∈ Gal (kp K)) :
    Spl K (g • P) := by
  intro x hx
  simp only [AutomorphyLiftingStatement.loc, Subgroup.mem_inf] at hx
  have a : g⁻¹ * x * g ∈ loc (kp K) P := by
    simp only [AutomorphyLiftingStatement.loc, Subgroup.mem_inf]
    exact ⟨AutomorphyLiftingStatement.mem_Dec_smul.1 hx.1, mul_mem (mul_mem (inv_mem hg) hx.2) hg⟩
  have b := PolarisedDeformation.hu.gal_normal fd hg (h a)
  have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  rwa [e] at b

lemma cyc_smul {K : Fld} (fd : Fd K) {P : Ideal Zb} {n : ℕ} (h : loc K P ≤ Gal (cyc n)) {g : G}
    (hg : g ∈ Gal (kp K)) : loc K (g • P) ≤ Gal (cyc n) := by
  intro x hx
  simp only [AutomorphyLiftingStatement.loc, Subgroup.mem_inf] at hx
  have a : g⁻¹ * x * g ∈ loc K P := by
    simp only [AutomorphyLiftingStatement.loc, Subgroup.mem_inf]
    refine ⟨AutomorphyLiftingStatement.mem_Dec_smul.1 hx.1, ?_⟩
    have := PolarisedDeformation.hu.gal_normal fd (inv_mem hg) hx.2
    rwa [inv_inv] at this
  have b := PolarisedDeformation.df3.cyc_normal (g := g) (h a)
  have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  rwa [e] at b

end IwahoriGaloisOrbit

open IwahoriGaloisOrbit in
theorem iwahoriDiamondOfRankTwo_holds : IwahoriDiamondOfRankTwo := by
  intro W cq orb p _
  refine ⟨2, fun ι L _ πL r P k fd conjSelfDual₂ ra att _ hPm spl hpP iwa rg bf hres hq => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, fun j => j.elim, fun Q _ => by simp,
      fun j => j.elim⟩
  obtain ⟨B, hB⟩ := att.2
  let U : Set (Ideal Zb) := {Q | ∃ g ∈ Gal (kp L), Q = g • P}
  let U₀ : Set (Ideal Zb) := {Q | Q.IsMaximal ∧ Spl L Q ∧ (p : Zb) ∉ Q ∧ ¬ Off B Q ∧ Q ∉ U}
  obtain ⟨q, hq0, hqP⟩ := exP hPm
  have hU : PolarisedDeformation.IsSplitPlaceSetAwayFromEll p L U :=
    { max := by rintro _ ⟨g, -, rfl⟩; exact AutomorphicRepresentationsGL.max_smul g hPm
      spl := by rintro _ ⟨g, hg, rfl⟩; exact spl_smul fd spl hg
      ne := by rintro _ ⟨g, -, rfl⟩; rw [nat_mem_smul]; exact hpP
      fin := ⟨{q}, by
        rintro _ ⟨g, -, rfl⟩ h
        exact h q (Finset.mem_singleton_self _) hq0 (nat_mem_smul.2 hqP)⟩
      inv := by
        rintro _ ⟨g, hg, rfl⟩ h hh
        exact ⟨h * g, mul_mem hh hg, (mul_smul h g P).symm⟩ }
  have hU₀ : PolarisedDeformation.IsSplitPlaceSetAwayFromEll p L U₀ :=
    { max := fun Q h => h.1
      spl := fun Q h => h.2.1
      ne := fun Q h => h.2.2.1
      fin := ⟨B, fun Q h => h.2.2.2.1⟩
      inv := by
        rintro Q ⟨m, s, n, o, u⟩ g hg
        refine ⟨AutomorphicRepresentationsGL.max_smul g m, spl_smul fd s hg, by rwa [nat_mem_smul], fun h => o ?_, ?_⟩
        · simpa using AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul (s := g⁻¹) h
        · rintro ⟨g', hg', e⟩
          exact u ⟨g⁻¹ * g', mul_mem (inv_mem hg) hg', by rw [mul_smul, ← e, inv_smul_smul]⟩ }
  have disj : Disjoint U U₀ := Set.disjoint_left.2 fun Q h1 h2 => h2.2.2.2.2 h1
  have hcyc : loc L P ≤ Gal (cyc (p ^ (k + 2))) := cq p (k + 2) L P Fact.out hPm hpP hq
  refine W p k L ι πL r U U₀ P hk rg bf att hU hU₀ disj ⟨1, one_mem _, (one_smul _ _).symm⟩ ?_
    (fun Q m h => hres Q m h) ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨orb L πL P fd conjSelfDual₂ ra hPm spl iwa g hg, cyc_smul fd hcyc hg⟩
  · intro Q m hQ hQ₀ hpQ
    by_cases o : Off B Q
    · exact (hB Q m o).1
    · rcases rg.gd Q m with s | s
      · exact absurd ⟨m, s, hpQ, o, hQ⟩ hQ₀
      · exact s

end DeRhamReciprocity.F.IwahoriDiamondInterpolation

end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing IsDedekindDomain Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation.DiamondVariableCongruence
open _root_.TameTaylorWilesSystems hiding Aut
open DeRhamReciprocity.W

def DiamondCongruencePairs : Prop := ∀ (l a k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (𝒢 : DefiniteUnitaryGroupDatum l a K ∅)
  (wt wt' : (K →+* ℂ) → Fin a → ℤ) (𝒟 : UnitaryDatumOne 𝒢 ι wt) (𝒟' : UnitaryDatumOne 𝒢 ι wt') (Q : Finset (TameTaylorWilesSystems.Pl K))
  (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)) (S : TameTaylorWilesSystems.Pl K → Type) [∀ w, Fintype (S w)] [∀ w, Nonempty (S w)]
  (η : ∀ w : TameTaylorWilesSystems.Pl K, S w → Gv w a → Ql l)
  (m : ∀ w : TameTaylorWilesSystems.Pl K, S w → Ql l), 0 < a → PolarisedDeformation.Fd K → 𝒢.n = 1 → (∀ g, 𝒢.ρ g = 1) →
  IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) →
  (∀ s : ∀ w, S w, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J fun w => η w (s w)) →
  (∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → ∀ s, ∀ g ∈ J w, η w s g ∈ Ol l) →
  Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) →
  (∀ w ∈ Q, ∀ g ∈ J w, ‖∑ s, m w s * η w s g - 1‖ ≤ ‖(l : Ql l)‖ ^ k) →
  (∀ u ∈ 𝒢.D.levelAtPlaces Q J, (∀ i j, ‖(𝒟.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) →
  ∀ x, 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun _ _ => 1) ≠ ⊥ →
    ∃ (X₀ : Finset (𝒟'.X × ∀ w, S w)) (D : Set G), D ⊆ Gal K ∧ (Gal K : Set G) ⊆ closure D ∧
      (∀ p ∈ X₀, 𝒟'.V p.1 ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (p.2 w)) ≠ ⊥) ∧
      ∀ Qp : MvPolynomial ((D × ℕ) ⊕ DgV l Q J) (Ol l),
        (∀ p : X₀, MvPolynomial.eval (Sum.elim (fun v : D × ℕ => (𝒟'.r p.1.1 v.1).val.charpoly.coeff v.2)
          fun v => toO (η v.1.1 (p.1.2 v.1.1) v.2)) Qp = 0) →
        (l : Ol l) ^ k ∣ MvPolynomial.eval (Sum.elim (fun v : D × ℕ => (𝒟.r x v.1).val.charpoly.coeff v.2)
          fun _ => 1) Qp

def DiamondCongruencePairsOfBaseChange : Prop := AbsNear → TaylorWilesLevels.SplitDense → T.FormsFiniteFreeBaseChange → DiamondCongruencePairs

end DeRhamReciprocity.F.IwahoriDiamondInterpolation.DiamondVariableCongruence
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing IsDedekindDomain Polynomial

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
open _root_.TameTaylorWilesSystems hiding Aut

def RankTwoDiamondOfCongruence : Prop := DeRhamReciprocity.W.UnitaryDatumOneExists → DiamondVariableCongruence.DiamondCongruencePairs → DenseExtensionWithVariables → DeRhamReciprocity.W.RegularTameCharacterCombination → DeRhamReciprocity.W.LocalCharacterCombination → AutomorphyLifting.E.T.Out0 → PolarisedDeformation.K.Fl →
  PolarisedDeformation.K.Lo → AutomorphyLifting.E.At → SphericalHeckeEigenvalues₂.PrincipalSeriesOfType → SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree → BaseChangeAndInduction.Glob → InertiaDiamondAtConjugatePrime → AutomorphyLifting.E.GaloisRepresentationExistsEveryRank → NearTr → RankTwoDiamondInterpolation

end DeRhamReciprocity.F.IwahoriDiamondInterpolation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation.IntegralTraceDeterminant
variable {l n : ℕ} [Fact l.Prime]

theorem semisimple_of_irreducible₄ {H : Subgroup G} {ρ : Rep n (Ql l)} (h : Irr H ρ) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H ρ := by
  intro V hV
  rcases h V hV with e | e
  · refine ⟨⊤, fun g _ v _ => Submodule.mem_top, ?_⟩
    rw [e]; exact isCompl_bot_top
  · refine ⟨⊥, fun g _ v hv => ?_, ?_⟩
    · rw [Submodule.mem_bot] at hv ⊢; rw [hv, Matrix.mulVec_zero]
    · rw [e]; exact isCompl_top_bot

theorem gen_val (R : Rep n (Ol l)) (g : G) :
    (gen R g).val = (R g).val.map (algebraMap (Ol l) (Ql l)) := rfl

theorem charpoly_eq_of_generic_charpoly_eq (R R' : Rep n (Ol l)) (g : G) (h : (gen R g).val.charpoly = (gen R' g).val.charpoly) :
    (R g).val.charpoly = (R' g).val.charpoly := by
  rw [gen_val, gen_val, Matrix.charpoly_map, Matrix.charpoly_map] at h
  exact Polynomial.map_injective _ (IsFractionRing.injective (Ol l) (Ql l)) h

theorem coe_toIntegers₂ {x : Ql l} (h : x ∈ Ol l) : ((toO x : Ol l) : Ql l) = x := by
  unfold toO; rw [dif_pos h]

theorem td (ι : Ql l ≃+* ℂ) (M : Matrix (Fin 2) (Fin 2) (Ol l)) (a b : Ol l)
    (h : (M.map (algebraMap (Ol l) (Ql l))).charpoly.map (ι : Ql l →+* ℂ) =
      (X - C (ι (a : Ql l))) * (X - C (ι (b : Ql l)))) : M.trace = a + b ∧ M.det = a * b := by
  have hc : ∀ i, ι ((M.charpoly.coeff i : Ol l) : Ql l) = ((X - C (ι (a : Ql l))) * (X - C (ι (b : Ql l)))).coeff i := by
    intro i
    rw [← h, Polynomial.coeff_map, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have h1 := hc 1
  have h0 := hc 0
  have e1 : ((X - C (ι (a : Ql l))) * (X - C (ι (b : Ql l)))).coeff 1 = -(ι (a : Ql l) + ι (b : Ql l)) := by
    simp [mul_sub, sub_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_mul, Polynomial.coeff_mul_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]; ring
  have e0 : ((X - C (ι (a : Ql l))) * (X - C (ι (b : Ql l)))).coeff 0 = ι (a : Ql l) * ι (b : Ql l) := by
    simp [mul_sub, sub_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_mul, Polynomial.coeff_mul_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
  rw [e1, ← map_add, ← map_neg] at h1
  rw [e0, ← map_mul] at h0
  have h1' := ι.injective h1
  have h0' := ι.injective h0
  have ht : M.trace = - M.charpoly.coeff 1 := by
    have := Matrix.trace_eq_neg_charpoly_coeff M
    simpa using this
  have hd : M.det = M.charpoly.coeff 0 := by
    have := Matrix.det_eq_sign_charpoly_coeff M
    simpa using this
  constructor
  · apply Subtype.ext
    rw [ht]
    have : ((M.charpoly.coeff 1 : Ol l) : Ql l) = -((a : Ql l) + b) := h1'
    push_cast [this]; ring
  · apply Subtype.ext
    rw [hd]
    have : ((M.charpoly.coeff 0 : Ol l) : Ql l) = (a : Ql l) * b := h0'
    push_cast [this]; ring

end DeRhamReciprocity.F.IwahoriDiamondInterpolation.IntegralTraceDeterminant
end
end
section

open scoped Matrix NumberField Classical Pointwise
open IsDedekindDomain Polynomial
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation.InertiaConjugation

theorem rep_one {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} (hR : IsHom H R) : R 1 = 1 := by
  have h := hR 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  exact mul_left_cancel (a := R 1) (h.symm.trans (mul_one _).symm)

theorem rep_pow {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} (hR : IsHom H R) {x : G}
    (hx : x ∈ H) (k : ℕ) : R (x ^ k) = R x ^ k := by
  induction k with
  | zero => simp [rep_one hR]
  | succ k ih => rw [pow_succ, hR _ (pow_mem hx k) _ hx, ih, pow_succ]

theorem gen_pow {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} (hR : IsHom H R) {x : G}
    (hx : x ∈ H) (k : ℕ) : (gen R (x ^ k)).val = (gen R x).val ^ k := by
  simp only [gen, rep_pow hR hx k, map_pow, Units.val_pow_eq_pow_val]

theorem gen_mul {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} (hR : IsHom H R) {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) : gen R (x * y) = gen R x * gen R y := by
  simp only [gen, hR x hx y hy, map_mul]

theorem conj_mem {K : Fld} (hK : PolarisedDeformation.Fd K) {s g : G} {P' : Ideal Zb} (hs : s ∈ Gal (PolarisedDeformation.kp K))
    (hg : g ∈ Ine (s • P') ⊓ Gal K) : s⁻¹ * g * s ∈ Ine P' ⊓ Gal K := by
  have h1 := PolarisedDeformation.hf.conj_mem_inertia_smul₁₀ (g := s⁻¹) hg.1
  have h2 := PolarisedDeformation.hu.gal_normal hK (inv_mem hs) hg.2
  rw [inv_inv] at h1 h2
  rw [inv_smul_smul] at h1
  exact ⟨h1, h2⟩

end DeRhamReciprocity.F.IwahoriDiamondInterpolation.InertiaConjugation
end
end
section

open scoped Matrix NumberField Classical Pointwise
open IsDedekindDomain Polynomial
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation.InertiaDiamondElements

theorem core (hL : InertiaDiamondAtSplitPlace) : InertiaDiamondAtConjugatePrime := by
  intro l n _ K _ ι w P' P hn hK hO' hSame hSpl hl
  obtain ⟨s, hs, rfl⟩ := hSame
  have hPm : P'.IsMaximal := hO'.1
  have hl' : (l : Zb) ∉ P' := fun h => hl (by
    have h1 := (Ideal.smul_mem_pointwise_smul_iff (a := s)).2 h
    have e : s • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb s) l
    rwa [e] at h1)
  have hSpl' : PolarisedDeformation.Spl K P' := by
    intro h hh
    have h1 : s * h * s⁻¹ ∈ loc (PolarisedDeformation.kp K) (s • P') := by
      refine ⟨?_, (Gal (PolarisedDeformation.kp K)).mul_mem ((Gal (PolarisedDeformation.kp K)).mul_mem hs hh.2) ((Gal (PolarisedDeformation.kp K)).inv_mem hs)⟩
      have hd : h • P' = P' := MulAction.mem_stabilizer_iff.1 hh.1
      show (s * h * s⁻¹) • (s • P') = s • P'
      rw [mul_smul, mul_smul, inv_smul_smul, hd]
    have h2 := PolarisedDeformation.hu.gal_normal hK (inv_mem hs) (hSpl h1)
    have e : s⁻¹ * (s * h * s⁻¹) * s⁻¹⁻¹ = h := by group
    rwa [e] at h2
  obtain ⟨t', hI', ht'⟩ := hL l n K ι w P' hn hO' hSpl' hl'
  by_cases hsK : s ∈ Gal K
  · refine ⟨fun g i => t' (s⁻¹ * g * s) i, fun g hg i => hI' _ (InertiaConjugation.conj_mem hK hs hg) i, ?_⟩
    intro π R χ hu _ hC hR hχ hreg hI g hg
    have hg' := InertiaConjugation.conj_mem hK hs hg
    rw [← ht' π R χ hu hC hχ hreg hI _ hg']
    congr 1
    have e : g = s * (s⁻¹ * g * s) * s⁻¹ := by group
    have hm : s⁻¹ * g * s ∈ Gal K := hg'.2
    have h1 : gen R s * gen R s⁻¹ = 1 := by
      rw [← InertiaConjugation.gen_mul hR.1 hsK (inv_mem hsK), mul_inv_cancel]
      simp [gen, InertiaConjugation.rep_one hR.1]
    have hinv : gen R s⁻¹ = (gen R s)⁻¹ := eq_inv_of_mul_eq_one_right h1
    conv_lhs => rw [e]
    rw [InertiaConjugation.gen_mul hR.1 (mul_mem hsK hm) (inv_mem hsK), InertiaConjugation.gen_mul hR.1 hsK hm, hinv,
      Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  · refine ⟨fun g i => t' (s⁻¹ * g⁻¹ * s) i, fun g hg i => hI' _ (InertiaConjugation.conj_mem hK hs (inv_mem hg)) i, ?_⟩
    intro π R χ hu _ hC hR hχ hreg hI g hg
    have hg' := InertiaConjugation.conj_mem hK hs (inv_mem hg)
    rw [← ht' π R χ hu hC hχ hreg hI _ hg']
    congr 1
    refine PolarisedDeformation.ka.charpoly_eq_of_trace_pow_eq₂ (ι : Ql l →+* ℂ) fun k => ?_
    have hgk : (s⁻¹ * g * s) ^ k ∈ Ine P' ⊓ Gal K := pow_mem (InertiaConjugation.conj_mem hK hs hg) k
    have hp := hC.1 s hs hsK _ hgk.2
    rw [LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hPm hl' hgk.1, one_pow, one_mul] at hp
    have e1 : s * (s⁻¹ * g * s) ^ k * s⁻¹ = g ^ k := by
      rw [show s⁻¹ * g * s = s⁻¹ * g * s⁻¹⁻¹ by rw [inv_inv], conj_pow]; group
    have e2 : ((s⁻¹ * g * s) ^ k)⁻¹ = (s⁻¹ * g⁻¹ * s) ^ k := by
      rw [← inv_pow, show (s⁻¹ * g * s)⁻¹ = s⁻¹ * g⁻¹ * s by group]
    rw [e1, e2] at hp
    rw [← InertiaConjugation.gen_pow hR.1 hg.2, ← InertiaConjugation.gen_pow hR.1 hg'.2]
    exact hp

end DeRhamReciprocity.F.IwahoriDiamondInterpolation.InertiaDiamondElements
end
end
