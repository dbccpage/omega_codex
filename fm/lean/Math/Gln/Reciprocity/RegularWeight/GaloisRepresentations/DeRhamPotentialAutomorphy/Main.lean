import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.FieldTower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.CommonEmbeddingField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.TowerAscent
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.Compositum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.LocalPairs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CyclicField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.EllipticMonodromy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.Genericity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PurityAndConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.JordanTypeAtP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.RepeatedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.WeightSumAlgebra
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.FibreLabels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.WeightBounds
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.DistinctWeightSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.GridArithmetic
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.BlockKroneckerRanks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.SeparableCharacteristicPolynomial
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.BlockDiagonalMatrices
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.BlockTriangularSenPolynomials
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Untensoring
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.AvoidedField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.InducedData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.StabiliserLemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Main
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.LocalPairs
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Main
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFieldChoice
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem psFld_holds : PsFld := by
  intro hx hC hk hf hB p c _ K Y B₀ hc fK mu av np
  obtain ⟨K', tw, -, dj, bf, -⟩ := (hB p 2 K Fact.out).2.2 Y fK av.fin av.gal
  have eK : Ext K K' Y := hk.2.2.1 K K' Y fK tw dj
  have fK' : Fd K' := eK.fd
  have le : K ≤ K' := hk.2.2.2.1 K K' Y eK
  obtain ⟨Y', hY', hYY⟩ := hk.1 K' Y fK' av.fin
  obtain ⟨L, M, σ, eL, eM, fl, gk⟩ := DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels.existsSplitFieldsOfFrattini_holds hx hC hk hf p c K' Y' B₀ hc fK'
    (fun z hz => le (mu z hz)) hY' np
  exact ⟨L, M, σ, hk.2.1 K K' L Y Y' eK eL hYY, hk.2.1 K K' M Y Y' eK eM hYY, fl, gk,
    FinitePlacesOverP.fieldCondition_mono bf fl.fdM (hk.2.2.2.1 K' M Y' eM)⟩

end DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFieldChoice

end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace FieldEnlargementLabel
namespace FieldEnlargementProof

theorem fieldEnlargement_aux (hX : FrattiniAvoidFieldKeepsJointImage) (hC : CyclicTotallyRealExtension₂) : ExistsFieldsWithManyEmbeddings := by
  intro H p c m _ L M₁ Y σ₁ B₀ hm fl hav MY
  have hyp197 := H.2.2.2.2.2.1
  have hFl := H.2.2.2.2.2.2.1
  have fL := fl.fdL
  have fM1 := fl.fdM
  have LM1 : L ≤ M₁ := GaloisChainAscent.le_of_tower₇ fl.twr
  obtain ⟨Ne, fNe, hNe⟩ := UniformEmbeddingField.exists_field_many_embeddings_all_places p ((c * (2 * m)) ^ 3 + 2)
  obtain ⟨L₀, Z, t2, fL0, d2, -, MZ, YZ, hZ, lz⟩ := DeRhamFieldsAndCharacters.TowerKillingFiniteField.tower hX H (p := p) fL fM1 hav.fin fNe
  have LL : L ≤ L₀ := GaloisChainAscent.le_of_tower₇ t2
  have hLL : Ext L L₀ Z := hyp197.2.2.1 L L₀ Z fL t2 d2
  have extL0 : Ext L L₀ Y := ⟨fL0, hLL.chain, hyp197.2.2.2.2.1 L L₀ Y Z d2 YZ⟩
  have fM' : Fd (M₁ ⊔ L₀) := PolarisedDeformation.hf.fd_sup fL fM1 fL0 LM1 LL
  have cyc1 : ∀ g ∈ Gal L₀, ∃ h ∈ CyclotomicTowerGalois p L₀, h⁻¹ * g ∈ Gal (M₁ ⊔ L₀) := by
    intro g hg
    obtain ⟨h0, ⟨h0L, h0e⟩, hm0⟩ := fl.cyc g (Gal_anti LL hg)
    obtain ⟨h, hh, he, hN⟩ := hZ L₀ LL (CosetRepresentativeAscent.fd_fin fL0) d2 h0 h0L
    refine ⟨h, ⟨hh, he.trans h0e⟩, mem_Gal_sup.2 ⟨?_, mul_mem (inv_mem hh) hg⟩⟩
    simpa [mul_assoc] using mul_mem (Gal_anti le_sup_left hN) hm0
  choose σa hσaL eσa using fun i => d2 (σ₁ i) (fl.cosetRepresentatives.1 i)
  have ea : ∀ i, (σa i)⁻¹ * σ₁ i ∈ Gal M₁ := fun i => Gal_anti MZ (eσa i)
  have rps1 : IsCosetRepresentativeSystem L₀ (M₁ ⊔ L₀) σa := BaseFrameConstruction.rps_sup_of_inv_mul_mem_gal fl.cosetRepresentatives (Gal_anti LL) le_rfl hσaL ea
  have fl1 : SplitFieldPair p L₀ (M₁ ⊔ L₀) σa B₀ := BaseFrameConstruction.fieldConditions_compositum fl fL0 LL fM' rps1 cyc1
  have hσa : ∀ i, (σ₁ i)⁻¹ * σa i ∈ Gal M₁ := fun i => by
    have := inv_mem (ea i)
    rwa [mul_inv_rev, inv_inv] at this
  obtain ⟨Y₂, avY2, hY2⟩ := DeRhamReciprocity.F.FirstFieldsStatements.IrreducibilityAvoidingField.existsAvoidingFieldCyclotomic_of hX p (M₁ ⊔ L₀) fM'
  have := avY2.fin
  have := CosetRepresentativeAscent.fd_fin fM'
  have := hav.fin
  obtain ⟨X₁, avX1, hX1⟩ := hyp197.1 L₀ (M₁ ⊔ L₀ ⊔ Y₂ ⊔ Y) fL0 inferInstance
  obtain ⟨S, hSm, hS⟩ := DeRhamReciprocity.F.FirstFieldsStatements.IrreducibilityAvoidingField.fRep_of hFl (kp L₀) (insert p B₀) fL0.1.tr.1
  obtain ⟨Mp, σ0, hMtw, hMtr, hMgal, hMdisj, hMrps, hLocalIntertwiningIntegral⟩ :=
    DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels.CyclicTowerConstruction₂.fCyc_of hC L₀ X₁ (2 * m) S fL0 (by omega) avX1.le avX1.fin avX1.gal hSm
  have fMq : Fd (L₀ ⊔ Mp) := DeRhamReciprocity.F.FirstFieldsAndLabels.fdSup_holds L₀ Mp fL0 hMtr
  have gMq : GalOver L₀ (L₀ ⊔ Mp) := DeRhamReciprocity.F.FirstFieldsAssembly.galOver_sup hMgal
  have M'X : M₁ ⊔ L₀ ≤ X₁ := (le_sup_left.trans le_sup_left).trans hX1
  have Y2X : Y₂ ≤ X₁ := (le_sup_right.trans le_sup_left).trans hX1
  have YX : Y ≤ X₁ := le_sup_right.trans hX1
  have L0M' : L₀ ≤ M₁ ⊔ L₀ := le_sup_right
  choose σb hσbM eσb using fun y => hMdisj (σ0 y) (hMrps.1 y)
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin (2 * m) → G, ∀ y, τ y = (σb y)⁻¹ * σ0 y := ⟨_, fun _ => rfl⟩
  have τM' : ∀ y, τ y ∈ Gal (M₁ ⊔ L₀) := fun y => by rw [hτ]; exact Gal_anti M'X (eσb y)
  have τc : ∀ y, (τ y)⁻¹ * σ0 y ∈ Gal (L₀ ⊔ Mp) := fun y => by
    have e : (τ y)⁻¹ * σ0 y = (σ0 y)⁻¹ * σb y * (σ0 y)⁻¹⁻¹ := by rw [hτ]; group
    rw [e]
    exact gMq.2 _ (inv_mem (hMrps.1 y)) _ (hσbM y)
  have rps2 : IsCosetRepresentativeSystem (M₁ ⊔ L₀) ((L₀ ⊔ Mp) ⊔ (M₁ ⊔ L₀)) τ :=
    BaseFrameConstruction.rps_sup_of_inv_mul_mem_gal hMrps (Gal_anti L0M') le_rfl τM' τc
  have fM0 : Fd ((L₀ ⊔ Mp) ⊔ (M₁ ⊔ L₀)) := PolarisedDeformation.hf.fd_sup fL0 fMq fM' le_sup_left L0M'
  have M'M0 : M₁ ⊔ L₀ ≤ (L₀ ⊔ Mp) ⊔ (M₁ ⊔ L₀) := le_sup_right
  have dX : LinearlyDisjointFromGalois (M₁ ⊔ L₀) ((L₀ ⊔ Mp) ⊔ (M₁ ⊔ L₀)) X₁ := by
    have := hyp197.2.2.2.2.2.1 L₀ (M₁ ⊔ L₀) (L₀ ⊔ Mp) X₁ L0M' M'X hMdisj
    rwa [sup_comm (M₁ ⊔ L₀) (L₀ ⊔ Mp)] at this
  have cyc2 : ∀ g ∈ Gal L₀, ∃ h ∈ CyclotomicTowerGalois p L₀, h⁻¹ * g ∈ Gal ((L₀ ⊔ Mp) ⊔ (M₁ ⊔ L₀)) := by
    intro g hg
    obtain ⟨h1, hh1, e1⟩ := fl1.cyc g hg
    obtain ⟨h2, hh2, e2⟩ := hY2 _ M'M0 (CosetRepresentativeAscent.fd_fin fM0) (hyp197.2.2.2.2.1 _ _ Y₂ X₁ dX Y2X) _ e1
    exact ⟨h1 * h2, CompositumChainGalois.mul_mem_cyclotomicTowerGroup (Gal_anti L0M') hh1 hh2, by simpa [mul_assoc] using e2⟩
  have hsplit : ∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → loc L₀ P ≤ Gal (L₀ ⊔ Mp) := by
    intro P hP h
    have ho : ¬ Off (insert p B₀) P := by
      rcases h with h | h
      · exact fun ho => h fun q hq => ho q (Finset.mem_insert_of_mem hq)
      · exact fun ho => ho p (Finset.mem_insert_self _ _) Fact.out h
    obtain ⟨P', hP', g, hg, rfl⟩ := hS P hP ho
    exact hLocalIntertwiningIntegral P' hP' g hg
  have fl2 : SplitFieldPair p L₀ ((L₀ ⊔ Mp) ⊔ (M₁ ⊔ L₀)) (prG σa τ) B₀ :=
    { fdL := fL0
      fdM := fM0
      mu := fl1.mu
      twr := hMtw.trans (hFl.2.2.2.1 L₀ (M₁ ⊔ L₀) (L₀ ⊔ Mp) fL0 fl1.twr hMtw)
      gal := CompositumChainGalois.galOver_sup_of_galOver gMq fl1.gal
      gal' := CompositumChainGalois.galOver_sup_of_galOver (DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels.RealSubfieldCompositumGalois.galOver_realSubfield_sup₂ fL0 hMgal) fl1.gal'
      cosetRepresentatives := CompositumChainGalois.cosetReps_comp rps1 rps2 (Gal_anti L0M') (Gal_anti M'M0)
      cyc := cyc2
      np := fl.np
      spl := fun P hP h => ⟨(fl1.spl P hP h).1, fun x hx =>
        mem_Gal_sup.2 ⟨hsplit P hP h hx, (fl1.spl P hP h).2 hx⟩⟩ }
  have chain : DeRhamReciprocity.Chain M₁ ((L₀ ⊔ Mp) ⊔ (M₁ ⊔ L₀)) :=
    (CompositumChainGalois.chain_sup hLL.chain LM1).tail (CosetRepresentativeAscent.galOver_L gMq L0M')
  have dY : LinearlyDisjointFromGalois M₁ ((L₀ ⊔ Mp) ⊔ (M₁ ⊔ L₀)) Y :=
    AutomorphyLiftingStatement.LinearlyDisjointFromGalois.trans (hyp197.2.2.2.2.2.1 L M₁ L₀ Y LM1 MY extL0.disj) (hyp197.2.2.2.2.1 _ _ Y X₁ dX YX)
  refine ⟨L₀, (L₀ ⊔ Mp) ⊔ (M₁ ⊔ L₀), DeRhamFieldsAndCharacters.TowerKillingFiniteField.nf_of_fd fM0, σa, τ,
    ⟨extL0, ⟨fM0, chain, dY⟩, hσa, M'M0, fl1, rps2, fl2⟩, ?_⟩
  intro P hP hp
  exact hNe P hP hp L₀ (CosetRepresentativeAscent.fd_fin fL0) (lz P hP hp)

end FieldEnlargementProof
end FieldEnlargementLabel
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace FieldEnlargementLabel

theorem fieldEnlargement_of_avoidField (hX : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hC : DeRhamReciprocity.F.CyclicTotallyRealExtension₂) : ExistsFieldsWithManyEmbeddings := FieldEnlargementProof.fieldEnlargement_aux hX hC

end FieldEnlargementLabel
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace LocalTypeAndHodgeTateWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F PadicHodge PH
open SemistableCompatibility (DrW)
open SemistableCompatibility.I (HasWp)

variable {p : ℕ} [Fact p.Prime]

theorem side {K : Fld} {n : ℕ} (hS : SemistableCompatibility.T.SemistableLocalLaws) (fK : Fd K) {r : Rep n (Ol p)} {ν : HodgeTateWeightFamily p} (hr : IsRep (Gal K) r)
    (hd : DrW K ν r) {P : Ideal Zb} {j : Qb →+* Ql p} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hj : PadicHodge.Ind j P)
    {x : Multiset ℤ} (hw : HasWp K P r x) :
    ∃ (U : Subgroup (Γ p)) (J : Matrix (Fin n) (Fin n) ℤ) (β : Multiset ℕ), IsOpen (U : Set (Γ p)) ∧ 0 ∉ β ∧
      (∀ i, SemistableCompatibility.rkJ J i = (β.map (· - i)).sum) ∧ blockWeights₃ β = x ∧
      ∀ H' : Subgroup (Γ p), H' ≤ U → IsOpen (H' : Set (Γ p)) →
        SSt H' (localPullbackRep j r) ∧ IsIntegralRepOn H' (localPullbackRep j r) ∧ SemistableCompatibility.TyL J H' (localPullbackRep j r) ∧ DeR H' (localPullbackRep j r) ∧
        ∀ γ : Γ p, HasHT H' (localPullbackRep j r) γ (ν ((γ : Qp p →+* Qp p).comp j)) := by
  have : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨H₁, J, β, hH₁, o₁, hT, h0, hrk, hx⟩ := hw j hj
  obtain ⟨N₀, fN₀, hN⟩ := SemistableCompatibility.existsSemistableExtension_holds p n K ν r hS fK hr hd
  have := fN₀
  have hL : loc (K ⊔ N₀) P ≤ Gal N₀ := fun g hg => LocalFieldConjugation.gal_le le_sup_right hg.2
  obtain ⟨hs, -, -⟩ := hN (K ⊔ N₀) P j le_sup_left inferInstance hP hp hj hL
  obtain ⟨hdR, hHT, hall⟩ := HodgeTateWeightTransfer.htAll (K := K) (fun P h1 h2 => hd P h1 h2) hP hp hj
  have oL := LarsenPink.isOpen_localGaloisSubgroup hj (K ⊔ N₀)
  have leL : localGaloisComap j (K ⊔ N₀) P ≤ localGaloisComap j K P := fun g hg =>
    (LarsenPink.mem_localGaloisSubgroup_iff hj).2 (LocalFieldConjugation.gal_le le_sup_left ((LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg))
  refine ⟨H₁ ⊓ localGaloisComap j (K ⊔ N₀) P, J, β, o₁.inter oL, h0, hrk, hx, fun H' le o => ?_⟩
  have l1 : H' ≤ H₁ := le.trans inf_le_left
  have l2 : H' ≤ localGaloisComap j (K ⊔ N₀) P := le.trans inf_le_right
  have l3 : H' ≤ localGaloisComap j K P := l2.trans leL
  exact ⟨(HodgeTateWeightTransfer.mvH l2 o).2.1 hs, integral_pullback₅ _ _, (HodgeTateWeightTransfer.mvH l1 o).2.2.2.2.2 J hT, (HodgeTateWeightTransfer.mvH l3 o).2.2.1 hdR,
    fun γ => (HodgeTateWeightTransfer.mvH l3 o).2.2.2.1 hHT γ _ (hall γ)⟩

end LocalTypeAndHodgeTateWeights
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace JordanTypeRankAndWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F PadicHodge PH

variable {p : ℕ} [Fact p.Prime]

def hRk (k : ℕ) : Multiset ℕ →+ ℕ where
  toFun b := (b.map (· - k)).sum
  map_zero' := by simp
  map_add' a b := by simp [Multiset.map_add]

def hWt : Multiset ℕ →+ Multiset ℤ where
  toFun := blockWeights₃
  map_zero' := by simp [blockWeights₃]
  map_add' a b := by simp [blockWeights₃, Multiset.bind_add]

theorem sumRk (hL : UnipotentClebschGordan) {c : ℕ} (β β' : Fin c → Multiset ℕ) (h0 : ∀ w, 0 ∉ β w) (h0' : ∀ w, 0 ∉ β' w)
    (hx : ∑ w, blockWeights₃ (β w) = ∑ w, blockWeights₃ (β' w)) (k : ℕ) :
    ∑ w, ((β w).map (· - k)).sum = ∑ w, ((β' w).map (· - k)).sum := by
  have e : ∑ w, β w = ∑ w, β' w := by
    refine hL.1 _ _ (fun h => ?_) (fun h => ?_) ?_
    · obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 h
      exact h0 w hw
    · obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 h
      exact h0' w hw
    · have a : blockWeights₃ (∑ w, β w) = ∑ w, blockWeights₃ (β w) := map_sum hWt β Finset.univ
      have b : blockWeights₃ (∑ w, β' w) = ∑ w, blockWeights₃ (β' w) := map_sum hWt β' Finset.univ
      rw [a, b, hx]
  have a : ((∑ w, β w).map (· - k)).sum = ∑ w, ((β w).map (· - k)).sum := map_sum (hRk k) β Finset.univ
  have b : ((∑ w, β' w).map (· - k)).sum = ∑ w, ((β' w).map (· - k)).sum := map_sum (hRk k) β' Finset.univ
  rw [← a, ← b, e]

theorem indP {P : Ideal Zb} {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) (s : G) :
    (s⁻¹ • P).IsMaximal ∧ (p : Zb) ∈ s⁻¹ • P := by
  obtain ⟨P'', hm, hp, h''⟩ := (PadicHodge.trans p).ind (j.comp (s : Qb →+* Qb))
  have e : P'' = s⁻¹ • P := Ideal.ext fun x => (h'' x).trans ((LarsenPink.Ind.comp hj s) x).symm
  subst e
  exact ⟨hm, hp⟩

end JordanTypeRankAndWeights
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamStepExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F PadicHodge PH

theorem stX1_of (hS : SemistableCompatibility.T.SemistableLocalLaws) : LocalFirstStageAtEmbedding := by
  intro p c N m _ ι L M₁ M _ σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA h P j hP hp hj
  have fM := h.fl₁.fdM
  have fL := h.fl₁.fdL
  obtain ⟨x, x', hx, hsum⟩ := h.ty P hP hp
  have sX := fun i => LocalTypeAndHodgeTateWeights.side hS fM h.rX h.dX (JordanTypeRankAndWeights.indP hj (σ₁ i)).1 (JordanTypeRankAndWeights.indP hj (σ₁ i)).2
    (LarsenPink.Ind.comp hj (σ₁ i)) (hx i).1
  have sX' := fun i => LocalTypeAndHodgeTateWeights.side hS fM h.rX' h.dX' (JordanTypeRankAndWeights.indP hj (σ₁ i)).1 (JordanTypeRankAndWeights.indP hj (σ₁ i)).2
    (LarsenPink.Ind.comp hj (σ₁ i)) (hx i).2
  choose U J β oU h0 hrk hwt hU using sX
  choose U' J' β' oU' h0' hrk' hwt' hU' using sX'
  obtain ⟨k', hLk, fk', hc⟩ := (h.pA P hP hp).1
  have hcA := hc.2 j hj
  obtain ⟨-, hHA, hallA⟩ := HodgeTateWeightTransfer.htAll (K := L) (fun P h1 h2 => (h.pA P h1 h2).2) hP hp hj
  have leA : localGaloisComap j k' P ≤ localGaloisComap j L P := fun g hg =>
    (LarsenPink.mem_localGaloisSubgroup_iff hj).2 (LocalFieldConjugation.gal_le hLk ((LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg))
  obtain ⟨u, hinj, hu, -⟩ := h.wt.loc P hP hp
  have : FiniteDimensional ℚ M₁ := fM.1.fd
  have : FiniteDimensional ℚ L := fL.1.fd
  have := CharactersWithLocalConditions.nf M₁
  have := CharactersWithLocalConditions.nf L
  obtain ⟨C1, hC1⟩ := DeRhamBoundProof.deRhamWeightBound_holds p ι M₁ fM N X ν h.rX h.dX
  obtain ⟨C2, hC2⟩ := DeRhamBoundProof.deRhamWeightBound_holds p ι M₁ fM N X' ν' h.rX' h.dX'
  obtain ⟨C3, hC3⟩ := DeRhamBoundProof.deRhamWeightBound_holds p ι L fL m A νA h.rA (fun P h1 h2 => (h.pA P h1 h2).2)
  have oH : IsOpen ((localGaloisComap j k' P ⊓ ⨅ i, (U i ⊓ U' i) : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (LarsenPink.isOpen_localGaloisSubgroup hj k').inter (isOpen_iInter_of_finite fun i => by
      rw [Subgroup.coe_inf]; exact (oU i).inter (oU' i))
  have lU : ∀ {H' : Subgroup (Γ p)}, H' ≤ localGaloisComap j k' P ⊓ ⨅ i, (U i ⊓ U' i) → ∀ w, H' ≤ U w ∧ H' ≤ U' w :=
    fun le w => ⟨le.trans (inf_le_right.trans ((iInf_le _ w).trans inf_le_left)),
      le.trans (inf_le_right.trans ((iInf_le _ w).trans inf_le_right))⟩
  refine ⟨localGaloisComap j k' P ⊓ ⨅ i, (U i ⊓ U' i), J, J', u,
    fun w γ => ν ((γ : Qp p →+* Qp p).comp (j.comp (σ₁ w : Qb →+* Qb))),
    fun w γ => ν' ((γ : Qp p →+* Qp p).comp (j.comp (σ₁ w : Qb →+* Qb))),
    fun γ => νA ((γ : Qp p →+* Qp p).comp j), ⟨oH, fun w => ?_, fun k => ?_⟩, hinj, fun i y => (hu j hj i).1 y,
    ⟨max (max C1 C2) C3, ?_⟩, fun w γ => h.nd _ _, fun H' le o => ?_⟩
  · obtain ⟨s1, i1, t1, d1, -⟩ := hU w _ (lU le_rfl w).1 oH
    obtain ⟨s2, i2, t2, d2, -⟩ := hU' w _ (lU le_rfl w).2 oH
    exact ⟨s1, i1, t1, d1, s2, i2, t2, d2⟩
  · simp only [hrk, hrk']
    exact JordanTypeRankAndWeights.sumRk unipotentClebschGordan_holds β β' h0 h0' (by simp only [hwt, hwt']; exact hsum) k
  · intro w γ y hy
    rcases Multiset.mem_add.1 hy with h1 | h3
    · rcases Multiset.mem_add.1 h1 with h1 | h2
      · exact (hC1 _ y h1).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (hC2 _ y h2).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hC3 _ y h3).trans (le_max_right _ _)
  · have lA : H' ≤ localGaloisComap j k' P := le.trans inf_le_left
    exact ⟨⟨(HodgeTateWeightTransfer.mvH lA o).1 hcA, integral_pullback₅ _ _, fun γ => (HodgeTateWeightTransfer.mvH (lA.trans leA) o).2.2.2.1 hHA γ _ (hallA γ)⟩,
      fun w γ => ⟨(hU w H' (lU le w).1 o).2.2.2.2 γ, (hU' w H' (lU le w).2 o).2.2.2.2 γ⟩⟩

end DeRhamStepExistence
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem inS (i : DeRhamReciprocity.N.In) (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) (hE : SemistableCompatibility.I.T.EllipticBlockGeneral) (hSL : SemistableCompatibility.T.SeparationByMonodromyOrWeightGap)
    (hStF : SemistableCompatibility.T.StF) (hBS : SemistableCompatibility.I.T.BlkSOf) (hLY : SemistableCompatibility.T.LiftingWithMonodromyAtP) (hCI : SemistableCompatibility.T.CharacterRatioInfiniteImage) (hReg : SemistableCompatibility.T.CoReg2)
    (hBf : AutomorphyLifting.T.BfF) (hPairStatement : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.I.T.PairLoc p) : In where
  old := i
  locS := hL
  jordanTypeAtP := jTp_holds' hL
  drL := deRhamProperties_of_hypotheses i.sharedTransfer hL hX
  dens := density_of_adjointSubquotient i.sharedTransfer.jd0 fun p _ => SemistableCompatibility.I.adSubQ_holds (PadicHodge.local_admissibility_laws p)
  blkEx := blkEx_of i hBS
    (DeRhamBlockExistence.blkStS_of hStF hBS (BlockBaseChange.blkUpS_of i.transferHypothesis i.sharedTransfer.jd0 i.sharedTransfer.jd1) i.sharedTransfer.bc hSL)
  ell := hE
  sepP := hSL
  chrS := DeRhamFieldsAndCharacters.existsFieldWeightsCharacters_of ⟨i.chr0, i.chp, i.sharedTransfer.bc, i.twistDatum₃, i.sharedTransfer.relT, i.sharedTransfer.avoidFieldsTransfer, i.fl, i.sharedTransfer.win,
    i.sharedTransfer.brG, i.sharedTransfer.brA⟩ i.sharedTransfer.frattiniAvoidField₂
    (DeRhamFieldsAndCharacters.existsFieldsAndWeights_of_labels (FieldEnlargementLabel.fieldEnlargement_of_avoidField i.sharedTransfer.frattiniAvoidField₂ i.cycF) FieldEnlargementLabel.fieldEnlargementLabel_holds)
  core := coreS_of hCI hReg SemistableCompatibility.coIrr2 i.sharedTransfer.jd0 i.sharedTransfer.jd1 DeRhamReciprocity.F.jointDensityConjugation_holds i.conjugation_law DeRhamReciprocity.F.separable_charpoly_symProduct_holds
    DeRhamReciprocity.F.regM_holds i.symA i.transferHypothesis DeRhamReciprocity.N.genericityFromPurityAnyMonodromy_holds i.chp
  stG := stG_of_leaves3 hL (fun p _ => LocalPairStatements.localPairFin_of_pairLoc (hPairStatement p)) (DeRhamStepExistence.stX1_of hL) DeRhamStepExistence.stX2_holds LocalPairStatements.localPairNumericalHyp_holds
    (inducedWeightsEventuallyNodup_of (deRhamProperties_of_hypotheses i.sharedTransfer hL hX)) (DeRhamWeightShiftStatements.finitelyManyPlacesSuffice_of hL)
  pts := pts_of i.sharedTransfer hLY i.ssl i.transferHypothesis (deRhamProperties_of_hypotheses i.sharedTransfer hL hX) (IsomorphicLatticeTransfer.stIso_of hL)
  preS := pre_of DeRhamFieldChoice.psFld_holds DeRhamFieldChoice.realSubfieldPlacesOverPFinite_holds DeRhamFieldChoice.existsPlaceLabelsWithP_holds i.comb i.cycF i.jordanTypeFirst
    (jTp_holds' hL) i.sharedTransfer.avoidFieldsTransfer i.fl i.sharedTransfer.frattiniAvoidField₂ hBf

end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem pa1 (i : DeRhamReciprocity.N.In) (hL : SemistableCompatibility.T.SemistableLocalLaws) (hX : SemistableCompatibility.T.SphericalCrystallinePure) (hSL : SemistableCompatibility.T.SeparationByMonodromyOrWeightGap)
    (hStF : SemistableCompatibility.T.StF) (hBS : SemistableCompatibility.I.T.BlkSOf) (hLY : SemistableCompatibility.T.LiftingWithMonodromyAtP) (hCI : SemistableCompatibility.T.CharacterRatioInfiniteImage) (hReg : SemistableCompatibility.T.CoReg2)
    (hBf : AutomorphyLifting.T.BfF) :
    RegularReciprocity.W0.PotentialAutomorphyAll .dR :=
  potentialAutomorphy_deRham_of (inS i hL hX (SemistableCompatibility.I.ellipticBlockGeneral_of_galM i.gal) hSL hStF hBS hLY hCI hReg hBf SemistableCompatibility.I.pairLocC) DeRhamReciprocity.fdUp_holds frUpOf_holds
    (frExOf_of DeRhamBaseFrame.baseFrameExists_holds) (xLoopOf_of DeRhamExtensionStep.xStepF_holds)
    oneOf_holds potentialAutomorphyOf_holds deRhamAutomorphyImplication_holds

end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
