import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.ProductMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.ProductInductionLaws
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.AntiInvariantFunction
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.ComplexConjugation
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.EigenvaluesOfPowers
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.ProductDeRhamWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.SymmetricPowerProduct DeRhamReciprocity.F.ProductCrystallineHodgeTate

theorem val_eq_productMatrix {p D N : ℕ} [Fact p.Prime] {M : Fld} {θ : G → (Ol p)ˣ} {Ys : Fin 2 → Rep 2 (Ol p)} {k : Fin 2 → ℕ}
    {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ Unit × Fin D} {Z : Rep D (Ol p)} {B : Rep N (Ol p)}
    (hP : IsPrd (Gal M) θ Ys k eZ Z) (hI : IsInducedInBasis M M (fun _ : Unit => (1 : G)) eB Z B) :
    ∀ g ∈ Gal M, (B g).val = symmetricPowerProductMatrix k ((eB.trans (Equiv.uniqueProd (Fin D) Unit)).trans eZ) (θ g : Ol p)
      (fun t => (Ys t g).val) := by
  intro g hg
  ext u v
  rw [hI g hg u v]
  simp only [inv_one, one_mul, mul_one, if_pos hg]
  rw [hP g hg]
  rfl

theorem val_eq_prd_of_isPrd {p s N : ℕ} [Fact p.Prime] {H : Subgroup G} {θ : G → (Ol p)ˣ} {Ys : Fin s → Rep 2 (Ol p)}
    {k : Fin s → ℕ} {e : Fin N ≃ ∀ t, Fin (k t + 1)} {B : Rep N (Ol p)} (hP : IsPrd H θ Ys k e B) :
    ∀ g ∈ H, (B g).val = symmetricPowerProductMatrix k e (θ g : Ol p) (fun t => (Ys t g).val) :=
  fun g hg => funext fun u => funext fun v => hP g hg u v

theorem pull_val_eq_productMatrix (hA : SymPowerProductMultiplicative) {p s N : ℕ} [Fact p.Prime] {M K : Fld} {P : Ideal Zb} {θ : G → (Ol p)ˣ}
    {Ys : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ} {e : Fin N ≃ ∀ t, Fin (k t + 1)} {B : Rep N (Ol p)}
    (hP : IsPrd (Gal M) θ Ys k e B) (hK : Gal K ≤ Gal M) (j : Qb →+* Ql p) :
    ∀ γ ∈ PadicHodge.localGaloisComap j K P, (PadicHodge.localPullbackRep j B γ).val =
      symmetricPowerProductMatrix k e ((PadicHodge.localPullbackRep j (c1 θ) γ).val 0 0) (fun t => (PadicHodge.localPullbackRep j (Ys t) γ).val) := by
  intro γ hγ
  have hg : PadicHodge.res j γ ∈ Gal M := hK hγ.2
  have e1 := val_eq_prd_of_isPrd hP _ hg
  change ((B (PadicHodge.res j γ)).val.map (algebraMap (Ol p) (Ql p))) = symmetricPowerProductMatrix k e
    (((c1 θ (PadicHodge.res j γ)).val.map (algebraMap (Ol p) (Ql p))) 0 0)
    (fun t => (Ys t (PadicHodge.res j γ)).val.map (algebraMap (Ol p) (Ql p)))
  rw [e1, productMatrix_map_ringHom hA]
  simp [TensorProductLifting.dg]

theorem deRham_symmetricPowerProduct_at_place (hA : SymPowerProductMultiplicative) {p s N : ℕ} [Fact p.Prime] {M : Fld} {P : Ideal Zb} {θ : G → (Ol p)ˣ}
    {Ys : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ} {e : Fin N ≃ ∀ t, Fin (k t + 1)} {B : Rep N (Ol p)}
    (hP : IsPrd (Gal M) θ Ys k e B) (hR : IsRep (Gal M) B) {μθ : HodgeTateWeightFamily p} {μ : Fin s → HodgeTateWeightFamily p} {W : HodgeTateWeightFamily p}
    (h0 : PadicHodge.deRhamWithHodgeTateWeights 1 p M P (c1 θ) μθ) (h : ∀ t, PadicHodge.deRhamWithHodgeTateWeights 2 p M P (Ys t) (μ t))
    (hW : ∀ j, PadicHodge.Ind j P → ∀ (a0 : Fin 1 → ℤ) (aw : Fin s → Fin 2 → ℤ), Finset.univ.val.map a0 = μθ j →
      (∀ t, Finset.univ.val.map (aw t) = μ t j) → W j = Finset.univ.val.map fun u =>
        a0 0 + ∑ t, ((((k t - (e u t : ℕ) : ℕ) : ℤ) * aw t 0 + ((e u t : ℕ) : ℤ) * aw t 1))) :
    PadicHodge.deRhamWithHodgeTateWeights N p M P B W := by
  refine PadicHodge.dR_of_forall_deR_hasHT h0.1.at fun j hj => ?_
  have hrep : IsRep (loc M P) B := ⟨fun a ha b hb => hR.1 a ha.2 b hb.2, hR.2.mono fun g hg => hg.2⟩
  have rL : PadicHodge.IsRepL (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j B) := ((PadicHodge.trans p).rep N P j M B hj h0.1.1).1 hrep
  have he := pull_val_eq_productMatrix hA (K := M) (P := P) hP le_rfl j
  obtain ⟨a0, aw, ha0, haw, hh⟩ := hasHodgeTate_productMatrix hA k e _ _ _ he rL (h0.2 j hj).1 (fun t => ((h t).2 j hj).1)
    (h0.2 j hj).2 fun t => ((h t).2 j hj).2
  rw [hW j hj a0 aw ha0 haw]
  exact ⟨deRham_productMatrix hA k e _ _ _ he rL (h0.2 j hj).1 fun t => ((h t).2 j hj).1, hh⟩

end DeRhamReciprocity.F.ProductDeRhamWeights
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.ProductWeightsAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.SymmetricPowerProduct DeRhamReciprocity.F.ProductCrystallineHodgeTate DeRhamReciprocity.F.ProductDeRhamWeights

theorem hodgeTateWeightsTensorSymPower_of (hA : SymPowerProductMultiplicative) (hW : TensorSymPowerWeights) : HodgeTateWeightsTensorSymPower := by
  intro p D N d _ M Y E aθ θ k eZ eB Z B P ν hk0 hk1 hPr hI hR hθ hE hPm hpP hY
  have hB := val_eq_productMatrix hPr hI
  refine deRham_symmetricPowerProduct_at_place hA (Ys := ![Y, E]) (fun g hg u v => congrFun (congrFun (hB g hg) u) v) hR
    (μθ := fun j => {aθ j}) (μ := ![ν, fun _ => {0, 1}]) (hθ P hPm hpP).2 ?_ ?_
  · intro t; fin_cases t
    · exact hY
    · exact (hE P hPm hpP).2
  · intro j _ a0 aw ha0 haw
    have h0 : a0 0 = aθ j := Multiset.singleton_inj.1 ha0
    have h1 : ({aw 0 0, aw 0 1} : Multiset ℤ) = ν j := haw 0
    have h2 : ({aw 1 0, aw 1 1} : Multiset ℤ) = {0, 1} := haw 1
    have := hW N d k ((eB.trans (Equiv.uniqueProd (Fin D) Unit)).trans eZ) (a0 0) (fun t => aw t 0) (fun t => aw t 1)
      (ν j) hk0 hk1 h1 h2
    rw [this, h0]
    rfl

end DeRhamReciprocity.F.ProductWeightsAssembly
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.ProductPotentiallyCrystalline
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.SymmetricPowerProduct DeRhamReciprocity.F.ProductCrystallineHodgeTate DeRhamReciprocity.F.ProductDeRhamWeights

theorem gal_anti {K K' : Fld} (h : K ≤ K') : Gal K' ≤ Gal K := IntermediateField.fixingSubgroup_antitone h

theorem symProductPotCrystalline_of (hA : SymPowerProductMultiplicative) (hW : SymPowerProductWeights) : ProductCrystallineReduction.SymProductPotCrystalline := by
  intro p s D _ M θ Y k eZ Z aθ a b fdM hP hRZ _ _ hθ hY P hPm hpP
  refine ⟨?_, deRham_symmetricPowerProduct_at_place hA hP hRZ (μθ := fun j => {aθ j}) (μ := fun t j => {a t j, b t j}) (hθ P hPm hpP).2
    (fun t => (hY t P hPm hpP).2) fun j _ a0 aw ha0 haw => ?_⟩
  · obtain ⟨kθ, hMθ, fdθ, cθ⟩ := (hθ P hPm hpP).1
    choose kt _ fdt ct using fun t => (hY t P hPm hpP).1
    have := fdθ
    have : ∀ t, FiniteDimensional ℚ (kt t) := fdt
    have : FiniteDimensional ℚ ((⨆ t, kt t : Fld)) := IntermediateField.finiteDimensional_iSup_of_finite
    let K : Fld := kθ ⊔ ⨆ t, kt t
    have fdK : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup _ _
    have lθ : kθ ≤ K := le_sup_left
    have lt : ∀ t, kt t ≤ K := fun t => (le_iSup kt t).trans le_sup_right
    have hK : Gal K ≤ Gal M := gal_anti (hMθ.trans lθ)
    refine ⟨K, hMθ.trans lθ, fdK, PadicHodge.cris_mk ⟨fdK, hPm, hpP⟩ fun j hj => ?_⟩
    have hrep : IsRep (loc K P) Z := ⟨fun x hx y hy => hRZ.1 x (hK hx.2) y (hK hy.2),
      hRZ.2.mono fun g hg => hK hg.2⟩
    have rL : PadicHodge.IsRepL (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j Z) := ((PadicHodge.trans p).rep D P j K Z hj fdK).1 hrep
    have res : ∀ {n : ℕ} {k' : Fld} (ρ : Rep n (Ol p)), k' ≤ K → PadicHodge.Crys (PadicHodge.localGaloisComap j k' P) (PadicHodge.localPullbackRep j ρ) →
        PadicHodge.Crys (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j ρ) := fun ρ hk c =>
      (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) rL.1 (fun γ hγ => Subgroup.mem_comap.2 (Subgroup.mem_inf.2
        ⟨(Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hγ)).1, gal_anti hk (Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hγ)).2⟩)) (X := 1)
        (fun g _ => by simp)).1 c
    exact crystalline_productMatrix hA k eZ _ _ _ (pull_val_eq_productMatrix hA hP hK j) rL (res _ lθ (cθ.2 j hj)) fun t => res _ (lt t) ((ct t).2 j hj)
  · have h0 : a0 0 = aθ j := Multiset.singleton_inj.1 ha0
    rw [hW s D k eZ (a0 0) (fun t => a t j) (fun t => b t j) (fun t => aw t 0) (fun t => aw t 1) fun t => haw t, h0]
    rfl

end DeRhamReciprocity.F.ProductPotentiallyCrystalline
end
end
section

namespace DeRhamReciprocity.F

theorem hodgeTateWeightsTensorSymPower_holds : HodgeTateWeightsTensorSymPower := ProductWeightsAssembly.hodgeTateWeightsTensorSymPower_of SymmetricPowerProduct.symPowerProductMultiplicative_holds SymmetricPowerProduct.tensorSymPowerWeights_holds

theorem ProductCrystallineReduction.symProductPotCrystalline_holds : ProductCrystallineReduction.SymProductPotCrystalline := ProductPotentiallyCrystalline.symProductPotCrystalline_of SymmetricPowerProduct.symPowerProductMultiplicative_holds SymmetricPowerProduct.symPowerProductWeights_holds

end DeRhamReciprocity.F

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace CrystallineProductTransfer
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights PotentiallyCrystallineClusters FillerHypotheses

def BlockWeightStatement : Prop := HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4T ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), Cl d.toSt4 → 1 < n →
  DworkFamily.IsRegularHodgeTate n μ → IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z →
  IsPotCrystallineWithWeights d.M (symPowerProductWeights₂ d.aθ d.an d.bn fun t => t.val + 1) Z →
  IsInducedInBasis d.L d.M d.σ d.eB Z B → IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) → IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B → IsConnectedOverP B (tn r W)

theorem blockWeights_of_hypothesis (h : BlockWeightProductLaw) : BlockWeightStatement := by
  intro hH p n _ ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hZp hind hB hI hW hpc hpb
  exact h hH.loc p n ι K Y e μ r b d.toSt4 Z B W hcl hn hreg hprd hZ hZp hind hB hI hW hpc hpb

theorem weightCluster_of_potCrystalline (h : BlockWeightStatement) (hz : ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
    (r : Rep n (Ol p)) (b : Prop) (d : St4T ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p)), HypT → 1 < n →
    IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z →
    IsPotCrystallineWithWeights d.M (symPowerProductWeights₂ d.aθ d.an d.bn fun t => t.val + 1) Z) : WeightClusterArgument := by
  intro hH p n _ ι K Y e μ r b d Z B W hcl hn hreg hprd hZ hind hB hI hW hpc hpb
  exact h hH p n ι K Y e μ r b d Z B W hcl hn hreg hprd hZ (hz p n ι K Y e μ r b d Z hH hn hprd hZ) hind hB hI hW hpc hpb

end CrystallineProductTransfer
end DeRhamReciprocity.F
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.GaloisActionOnEmbeddings
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration

variable {p : ℕ} [Fact p.Prime]

theorem rightAction_comp_embedding : IsFreeRightAction (fun (τ : Qb →+* Ql p) (g : G) => τ.comp (g : Qb →+* Qb)) where
  one := fun τ => RingHom.ext fun x => rfl
  mul := fun τ g h => RingHom.ext fun x => rfl
  free := fun τ g h e => AlgEquiv.ext fun x => τ.injective (congrArg (fun f : Qb →+* Ql p => f x) e)

theorem mem_gal_iff_forall_fixed {k : Fld} {g : G} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k :=
  fun g hg => mem_gal_iff_forall_fixed.2 fun x hx => mem_gal_iff_forall_fixed.1 hg x (h hx)

theorem mem_gal_kp_of_conj {c : G} (hc : GreenbergWilesCohomology.Conj c) (K : Fld) : c ∈ Gal (kp K) :=
  mem_gal_iff_forall_fixed.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1
    (IntermediateField.mem_inf.1 hx).2 c (Subgroup.subset_closure hc)

theorem conj_sq {c : G} (hc : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  apply AlgEquiv.ext; intro x
  apply φ.injective
  rw [AlgEquiv.mul_apply, hφ, hφ, AlgEquiv.one_apply]
  simp

theorem plusSubfield_mono {K L : Fld} (h : K ≤ L) : kp K ≤ kp L := inf_le_inf_right _ h

theorem plusSubfield_le (K : Fld) : kp K ≤ K := inf_le_left

theorem chain_le {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans hbc.1

theorem le_of_twr₂ {K L : Fld} (h : FieldTower₃ K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => obtain ⟨d, hd⟩ := hbc; exact ih.trans hd.2.2.2.1

theorem dat {m : ℕ} {L M : Fld} {c : G} {σ : Fin m → G} (hc : GreenbergWilesCohomology.Conj c) (hL : Fd L) (hLM : L ≤ M)
    (hk : ∀ g ∈ Gal (kp L), ∀ h ∈ Gal M, g * h * g⁻¹ ∈ Gal M) (hmem : ∀ i, σ i ∈ Gal L)
    (huq : ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M) : Dat (Gal (kp L)) (Gal L) (Gal M) c σ := by
  have cw := mem_gal_kp_of_conj hc L
  have cn := hL.1.cx c hc
  have lw : Gal L ≤ Gal (kp L) := gal_anti (plusSubfield_le L)
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (conj_sq hc)
  refine ⟨gal_anti hLM, lw, cw, cn, conj_sq hc, fun h hh => ?_, fun h hh => ?_, fun g hg hn => ?_, hmem, huq⟩
  · have hn : c * h ∉ Gal L := fun h' => cn (by
      have := (Gal L).mul_mem h' ((Gal L).inv_mem hh); simpa using this)
    exact hL.1.two (c * h) ((Gal (kp L)).mul_mem cw (lw hh)) c cw hn cn
  · have := hk c cw h hh; rwa [ci] at this
  · exact hL.1.two c cw g hg cn hn

end DeRhamReciprocity.F.GaloisActionOnEmbeddings
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.ProductWeightSums
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.ProductWeightShape DeRhamReciprocity.F.GaloisActionOnEmbeddings DeRhamReciprocity.F.BoundedWeights
open InducedTensorData InducedTensorStatements₂ WeightChoice

theorem sumM_eq_sm (s t : Multiset ℤ) : PolarisedDeformation.multisetSumset s t = sm s t := rfl

theorem sumset_univ_map_eq_sum {m : ℕ} (y : Fin m → ℤ) (t : Multiset ℤ) :
    sm ((Finset.univ : Finset (Fin m)).val.map y) t = ∑ i, t.map (y i + ·) := by
  rw [Finset.sum_eq_multiset_sum]; unfold sm; rw [Multiset.bind_map]; rfl

theorem auxiliary_eq (n B : ℕ) (a0 : ℤ) :
    (Finset.univ : Finset (∀ t : Fin (n - 1), Fin (t.val + 1 + 1))).val.map (fun x => a0 +
      ∑ t : Fin (n - 1), ((((t.val + 1 : ℕ) : ℤ) - ((x t : ℕ) : ℤ)) * aT n B t + ((x t : ℕ) : ℤ) * (1 - aT n B t))) =
      (ProductWeightShape.WeightSumMultiset₂ n B).map ((a0 + cC n B) + ·) := by
  unfold ProductWeightShape.WeightSumMultiset₂; rw [Multiset.map_map]
  apply Multiset.map_congr rfl; intro x _
  simp only [Function.comp]; rw [symmetricProduct_weight_shape]; ring

end DeRhamReciprocity.F.ProductWeightSums

namespace DeRhamReciprocity.F.ProductWeightSums
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.ProductWeightShape DeRhamReciprocity.F.GaloisActionOnEmbeddings DeRhamReciprocity.F.BoundedWeights
open InducedTensorData InducedTensorStatements₂ WeightChoice

theorem weightChoice_holds : ExistsBlockAndCharacterWeights := by
  intro p n _ K Y e μ hn hK hMu hAv hreg hwok
  let Bt : (Qb →+* Ql p) → ℕ := fun τ => Bd e (μ τ)
  have hB1 : ∀ τ, ∀ g ∈ Gal K, Bt (τ.comp (g : Qb →+* Qb)) = Bt τ := fun τ g hg => by
    simp only [Bt]; rw [(hwok τ).1 g hg]
  have hB2 : ∀ τ, ∀ s ∈ Gal (kp K), s ∉ Gal K → Bt (τ.comp (s : Qb →+* Qb)) = Bt τ := fun τ s hs hn => by
    simp only [Bt]; rw [(hwok τ).2 s hs hn, Bd_neg]
  refine ⟨fun t τ => aT n (Bt τ) t, fun t τ => 1 - aT n (Bt τ) t, fun t => ⟨fun h => ?_, fun j => by ring, ?_⟩, ?_⟩
  · let τ0 : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom
    have := congrFun h τ0
    simp only at this; omega
  · intro τ
    refine ⟨fun g hg => by simp only; rw [hB1 τ g hg], fun s hs hn => ?_⟩
    simp only; rw [hB2 τ s hs hn]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, sub_sub_cancel]
    exact Multiset.pair_comm _ _
  intro L M M' σ σ' hKL hKM hLM hkLM hRps hPM hM' hTw hkLM' hσ' huq hKM' hPM'
  obtain ⟨c, hc⟩ := DworkFamily.ResidualMatchingAllRanks.exists_conj
  have hKL' : K ≤ L := chain_le hKL.chain
  have dM : Dat (Gal (kp L)) (Gal L) (Gal M) c σ := dat hc hKL.fd hLM.1 hkLM.2 hRps.1 hRps.2
  have dM' : Dat (Gal (kp L)) (Gal L) (Gal M') c σ' := dat hc hKL.fd (le_of_twr₂ hTw) hkLM'.2 (fun i => (hσ' i).1) huq
  have : NeZero (2 * n) := ⟨by omega⟩
  have : NeZero (2 * Nat.factorial n) := ⟨by have := Nat.factorial_pos n; omega⟩
  set wθ : ℤ := AutomorphyLifting.E.hf (n * (2 * Nat.factorial n)) - ∑ t : Fin (n - 1), ((t.val + 1 : ℕ) : ℤ) * 1 with hwθ
  have h1 : ∀ (τ : Qb →+* Ql p), ∀ w ∈ Gal L, μ (τ.comp (w : Qb →+* Qb)) = μ τ :=
    fun τ w hw => (hwok τ).1 w (gal_anti hKL' hw)
  have h2 : ∀ (τ : Qb →+* Ql p), ∀ w ∈ Gal (kp L), w ∉ Gal L → μ (τ.comp (w : Qb →+* Qb)) = (μ τ).map (e - ·) := by
    intro τ w hw hn
    refine (hwok τ).2 w (gal_anti (plusSubfield_mono hKL') hw) fun hwK => hK.1.cx c hc ?_
    have h3 := gal_anti hKL' (dM.two w hw hn)
    have := (Gal K).mul_mem h3 ((Gal K).inv_mem hwK); simpa using this
  obtain ⟨aθ, a', aH, ac, bH, bc, hmain⟩ := weight_multiset_eq rightAction_comp_embedding dM dM' rfl rfl (by omega) μ e wθ
    (AutomorphyLifting.E.hf (n * (2 * Nat.factorial n)) - e) (by rw [hwθ]; simp only [mul_one]; ring) h1 h2 hreg
  beta_reduce at aH ac bH bc hmain
  refine ⟨wθ, aθ, a', fun j => Finset.univ.val.map fun i => a' (j.comp (σ' i : Qb →+* Qb)), ?_, fun j => ?_,
    fun j => rfl, fun τ => ⟨fun g hg => congrArg _ (aH τ g hg), fun s hs hn => ?_⟩,
    fun τ => ⟨fun g hg => congrArg _ (bH τ g hg), fun s hs hn => ?_⟩⟩
  · rw [hwθ]; ring
  · refine ⟨?_, (hmain j).2⟩
    rw [sumM_eq_sm, (hmain j).1, sumset_univ_map_eq_sum]
    unfold inducedWeights
    apply Finset.sum_congr rfl; intro i _
    unfold symPowerProductWeights₂
    have hb : Bt (j.comp (σ i : Qb →+* Qb)) = Bt j := hB1 j (σ i) (gal_anti hKL' (hRps.1 i))
    simp only [Bt] at hb
    beta_reduce
    simp only [Bt]
    rw [hb, auxiliary_eq]
  · have hcs : c * s ∈ Gal M := hKM.fd.1.two c (mem_gal_kp_of_conj hc M) s hs (hKM.fd.1.cx c hc) hn
    have e1 : τ.comp (s : Qb →+* Qb) = (τ.comp (c : Qb →+* Qb)).comp ((c * s : G) : Qb →+* Qb) := by
      have := (rightAction_comp_embedding (p := p)).mul τ c (c * s)
      rw [← mul_assoc, conj_sq hc, one_mul] at this
      exact this
    beta_reduce
    rw [e1, aH _ _ hcs, ac, Multiset.map_singleton]
  · have hcs : c * s ∈ Gal M' := hM'.1.two c (mem_gal_kp_of_conj hc M') s hs (hM'.1.cx c hc) hn
    have e1 : τ.comp (s : Qb →+* Qb) = (τ.comp (c : Qb →+* Qb)).comp ((c * s : G) : Qb →+* Qb) := by
      have := (rightAction_comp_embedding (p := p)).mul τ c (c * s)
      rw [← mul_assoc, conj_sq hc, one_mul] at this
      exact this
    beta_reduce
    rw [e1, bH _ _ hcs, bc, Multiset.map_singleton]

end DeRhamReciprocity.F.ProductWeightSums
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F
namespace EmbeddingClusters
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ WeightChoice

def WeightsSeparatedAtTwoEmbeddings {p : ℕ} [Fact p.Prime] {I : Type} (w : (Qb →+* Ql p) → I → Multiset ℤ) (S : Finset I)
    (j₁ j₂ : Qb →+* Ql p) : Prop :=
  (∃ i, i ∈ S) ∧ (∃ i, i ∉ S) ∧ (∀ i ∈ S, ∀ i' ∉ S, ∀ x ∈ w j₁ i, ∀ y ∈ w j₁ i', x < y) ∧
    ∀ i ∈ S, ∀ i' ∉ S, ∀ x ∈ w j₂ i, ∀ y ∈ w j₂ i', y < x

def ClEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Ideal Zb), P.IsMaximal → (p : Zb) ∈ P →
  ∃ j : Qb →+* Ql p, PadicHodge.Ind j P

def ClDec : Prop := ∀ (p : ℕ) [Fact p.Prime] (K L : Fld) (P : Ideal Zb), ContainsTwoPRootsOfUnity p K → K ≤ L → P.IsMaximal →
  (p : Zb) ∈ P → ∃ h ∈ Dec P, h ∉ Gal L

def WeightChoiceWithClusters : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y →
  DworkFamily.IsRegularHodgeTate n μ → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ →
  ∃ an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ, RankTwoBlockWeights K n an bn ∧ (∀ t j j', an t j = an t j' ∧ bn t j = bn t j') ∧
    ∀ (L M M' : Fld) (σ : Fin (2 * n) → G) (σ' : Fin (2 * Nat.factorial n) → G), Ext K L Y → Ext K M Y →
      GalOver L M → GalOver (kp L) M → IsCosetRepresentativeSystem L M σ →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M) →
      Fd M' → FieldTower₃ L M' → GalOver (kp L) M' → (∀ i, σ' i ∈ CyclotomicTowerGalois p L) →
      (∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') → Ext K M' Y →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl M' P ∧ loc L P ≤ Gal M') →
      ∃ (wθ : ℤ) (aθ a' : (Qb →+* Ql p) → ℤ) (ν : HodgeTateWeightFamily p), CharacterWeightEquations n e μ M M' σ σ' an bn wθ aθ a' ν ∧
        ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
          ∃ (j₁ j₂ : Qb →+* Ql p) (S : Finset (Fin (2 * n))) (S' : Finset (Fin (2 * Nat.factorial n))),
            PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧
            WeightsSeparatedAtTwoEmbeddings (fun j i => symPowerProductWeights₂ aθ an bn (fun t => t.val + 1) (j.comp (σ i : Qb →+* Qb))) S j₁ j₂ ∧
            WeightsSeparatedAtTwoEmbeddings (fun j i => multisetSumset (μ j) {a' (j.comp (σ' i : Qb →+* Qb))}) S' j₁ j₂

end EmbeddingClusters
end DeRhamReciprocity.F
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.EmbeddingOrbitHalves
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.GaloisActionOnEmbeddings DeRhamReciprocity.F.SectionAntiInvariant

variable {p : ℕ} [Fact p.Prime]

def act (τ : Qb →+* Ql p) (g : G) : Qb →+* Ql p := τ.comp (g : Qb →+* Qb)

theorem rightAction_act : IsFreeRightAction (act (p := p)) := rightAction_comp_embedding

def τ0 : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom

theorem ind_comp {j : Qb →+* Ql p} {P : Ideal Zb} (hj : PadicHodge.Ind j P) (g : G) :
    PadicHodge.Ind (act j g) (g⁻¹ • P) := fun x => by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, hj]
  rfl

theorem ind_uniq {j : Qb →+* Ql p} {P P' : Ideal Zb} (h : PadicHodge.Ind j P) (h' : PadicHodge.Ind j P') : P = P' :=
  Ideal.ext fun x => (h x).trans (h' x).symm

def Orb (W : Subgroup G) (P P' : Ideal Zb) : Prop := ∃ g ∈ W, g • P' = P

theorem orb_refl (W : Subgroup G) (P : Ideal Zb) : Orb W P P := ⟨1, W.one_mem, one_smul _ _⟩

theorem orb_symm {W : Subgroup G} {P P' : Ideal Zb} (h : Orb W P P') : Orb W P' P := by
  obtain ⟨g, hg, rfl⟩ := h; exact ⟨g⁻¹, W.inv_mem hg, by rw [smul_smul, inv_mul_cancel, one_smul]⟩

theorem orb_trans {W : Subgroup G} {P P' P'' : Ideal Zb} (h : Orb W P P') (h' : Orb W P' P'') : Orb W P P'' := by
  obtain ⟨g, hg, rfl⟩ := h; obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g * g', W.mul_mem hg hg', by rw [mul_smul]⟩

theorem ind_rel {W : Subgroup G} {x y : Qb →+* Ql p} {Q Q' : Ideal Zb} (hx : PadicHodge.Ind x Q) (hy : PadicHodge.Ind y Q')
    (h : Rel act W x y) : Orb W Q Q' := by
  obtain ⟨w, hw, rfl⟩ := h
  have := ind_uniq hy (ind_comp hx w)
  exact ⟨w, hw, by rw [this, smul_smul, mul_inv_cancel, one_smul]⟩

variable (p) in
def ChosenOrbitPrime (W : Subgroup G) (P : Ideal Zb) : Ideal Zb :=
  @Classical.epsilon _ ⟨P⟩ fun P' => P'.IsMaximal ∧ (p : Zb) ∈ P' ∧ Orb W P P'

theorem chosenOrbitPrime_spec (W : Subgroup G) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    (ChosenOrbitPrime p W P).IsMaximal ∧ (p : Zb) ∈ ChosenOrbitPrime p W P ∧ Orb W P (ChosenOrbitPrime p W P) :=
  @Classical.epsilon_spec _ (fun P' => P'.IsMaximal ∧ (p : Zb) ∈ P' ∧ Orb W P P') ⟨P, hP, hp, orb_refl W P⟩

theorem chosenOrbitPrime_eq_of_orb (W : Subgroup G) {P P' : Ideal Zb} (h : Orb W P P') : ChosenOrbitPrime p W P = ChosenOrbitPrime p W P' := by
  unfold ChosenOrbitPrime
  have e : (fun Q : Ideal Zb => Q.IsMaximal ∧ (p : Zb) ∈ Q ∧ Orb W P Q) =
      (fun Q => Q.IsMaximal ∧ (p : Zb) ∈ Q ∧ Orb W P' Q) := by
    funext Q
    exact propext ⟨fun ⟨a, b, c⟩ => ⟨a, b, orb_trans (orb_symm h) c⟩, fun ⟨a, b, c⟩ => ⟨a, b, orb_trans h c⟩⟩
  rw [e]

variable (p) in
def InducingEmbedding (P : Ideal Zb) : Qb →+* Ql p := @Classical.epsilon _ ⟨τ0⟩ fun j => PadicHodge.Ind j P

theorem ind_inducingEmbedding (hex : EmbeddingClusters.ClEx) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : PadicHodge.Ind (InducingEmbedding p P) P :=
  @Classical.epsilon_spec _ (fun j => PadicHodge.Ind j P) (hex p P hP hp)

def DecompositionElementOutside (L : Fld) (P : Ideal Zb) : G := Classical.epsilon fun h => h ∈ Dec P ∧ h ∉ Gal L

theorem hf_spec {L : Fld} {P : Ideal Zb} (h : ∃ g ∈ Dec P, g ∉ Gal L) : DecompositionElementOutside L P ∈ Dec P ∧ DecompositionElementOutside L P ∉ Gal L :=
  Classical.epsilon_spec (p := fun g => g ∈ Dec P ∧ g ∉ Gal L) (let ⟨g, a, b⟩ := h; ⟨g, a, b⟩)

end DeRhamReciprocity.F.EmbeddingOrbitHalves
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.EmbeddingSections
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.GaloisActionOnEmbeddings DeRhamReciprocity.F.SectionAntiInvariant DeRhamReciprocity.F.EmbeddingOrbitHalves

variable (p : ℕ) [Fact p.Prime] (L : Fld)

def bJ (P : Ideal Zb) : Qb →+* Ql p := InducingEmbedding p (ChosenOrbitPrime p (Gal (kp L)) P)
def bH (P : Ideal Zb) : Qb →+* Ql p := act (bJ p L P) (DecompositionElementOutside L (ChosenOrbitPrime p (Gal (kp L)) P))
def inTranslatedBaseOrbit (x : Qb →+* Ql p) : Prop := ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ Rel act (Gal (kp L)) (bH p L P) x
def inBaseOrbit (x : Qb →+* Ql p) : Prop := ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ Rel act (Gal (kp L)) (bJ p L P) x
def embeddingOrbitSection (x : Qb →+* Ql p) : Qb →+* Ql p :=
  if h : inTranslatedBaseOrbit p L x then bH p L h.choose else if h' : inBaseOrbit p L x then bJ p L h'.choose else rp act (Gal (kp L)) x
def epsL (x : Qb →+* Ql p) : Fin 2 := if inTranslatedBaseOrbit p L x then 1 else 0

variable {p L}

section
variable (hex : EmbeddingClusters.ClEx) (hdec : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ h ∈ Dec P, h ∉ Gal L)
  (hspl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ⊓ Gal (kp L) ≤ Gal L)
include hex hdec

theorem ind_bJ_PO {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : PadicHodge.Ind (bJ p L P) (ChosenOrbitPrime p (Gal (kp L)) P) :=
  let h := chosenOrbitPrime_spec (Gal (kp L)) hP hp
  ind_inducingEmbedding hex h.1 h.2.1

theorem ind_bH_PO {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : PadicHodge.Ind (bH p L P) (ChosenOrbitPrime p (Gal (kp L)) P) := by
  have h := chosenOrbitPrime_spec (Gal (kp L)) hP hp
  have hh := (hf_spec (hdec _ h.1 h.2.1)).1
  have := ind_comp (ind_bJ_PO hex hdec hP hp) (DecompositionElementOutside L (ChosenOrbitPrime p (Gal (kp L)) P))
  have e : (DecompositionElementOutside L (ChosenOrbitPrime p (Gal (kp L)) P))⁻¹ • ChosenOrbitPrime p (Gal (kp L)) P = ChosenOrbitPrime p (Gal (kp L)) P :=
    MulAction.mem_stabilizer_iff.1 ((Dec _).inv_mem hh)
  rwa [e] at this

theorem po_eq_of_rel {P P' : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hP' : P'.IsMaximal) (hp' : (p : Zb) ∈ P')
    {x y : Qb →+* Ql p} (hx : PadicHodge.Ind x (ChosenOrbitPrime p (Gal (kp L)) P)) (hy : PadicHodge.Ind y (ChosenOrbitPrime p (Gal (kp L)) P'))
    (h : Rel act (Gal (kp L)) x y) : ChosenOrbitPrime p (Gal (kp L)) P = ChosenOrbitPrime p (Gal (kp L)) P' := by
  apply chosenOrbitPrime_eq_of_orb
  exact orb_trans (chosenOrbitPrime_spec _ hP hp).2.2 (orb_trans (ind_rel hx hy h) (orb_symm (chosenOrbitPrime_spec _ hP' hp').2.2))

include hspl in
theorem not_rel_chosen_embeddings {P P' : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hP' : P'.IsMaximal) (hp' : (p : Zb) ∈ P') :
    ¬ Rel act (Gal (kp L)) (bJ p L P) (bH p L P') := by
  intro h
  have e := po_eq_of_rel hex hdec hP hp hP' hp' (ind_bJ_PO hex hdec hP hp) (ind_bH_PO hex hdec hP' hp') h
  have e2 : bH p L P' = act (bJ p L P) (DecompositionElementOutside L (ChosenOrbitPrime p (Gal (kp L)) P)) := by unfold bH bJ; rw [e]
  rw [e2] at h
  obtain ⟨w, hw, hw'⟩ := h
  have := rightAction_act.free _ _ _ hw'
  have hs := chosenOrbitPrime_spec (Gal (kp L)) hP hp
  have hh := hf_spec (hdec _ hs.1 hs.2.1)
  exact hh.2 (hspl _ hs.1 hs.2.1 ⟨hh.1, this ▸ hw⟩)

theorem sec_embeddingOrbitSection : Sec act (Gal (kp L)) (embeddingOrbitSection p L) := by
  refine ⟨fun x => ?_, fun x y hxy => ?_⟩
  · unfold embeddingOrbitSection
    split_ifs with h1 h2
    · exact h1.choose_spec.2.2
    · exact h2.choose_spec.2.2
    · exact rel_rp_self rightAction_act _ x
  · have s1 : inTranslatedBaseOrbit p L x ↔ inTranslatedBaseOrbit p L y := ⟨fun ⟨P, a, b, c⟩ => ⟨P, a, b, rel_trans rightAction_act _ c hxy⟩,
      fun ⟨P, a, b, c⟩ => ⟨P, a, b, rel_trans rightAction_act _ c (rel_symm rightAction_act _ hxy)⟩⟩
    have s0 : inBaseOrbit p L x ↔ inBaseOrbit p L y := ⟨fun ⟨P, a, b, c⟩ => ⟨P, a, b, rel_trans rightAction_act _ c hxy⟩,
      fun ⟨P, a, b, c⟩ => ⟨P, a, b, rel_trans rightAction_act _ c (rel_symm rightAction_act _ hxy)⟩⟩
    have bHc : ∀ {P P' : Ideal Zb}, ChosenOrbitPrime p (Gal (kp L)) P = ChosenOrbitPrime p (Gal (kp L)) P' → bH p L P = bH p L P' := by
      intro P P' h; unfold bH bJ; rw [h]
    have bJc : ∀ {P P' : Ideal Zb}, ChosenOrbitPrime p (Gal (kp L)) P = ChosenOrbitPrime p (Gal (kp L)) P' → bJ p L P = bJ p L P' := by
      intro P P' h; unfold bJ; rw [h]
    unfold embeddingOrbitSection
    by_cases h1 : inTranslatedBaseOrbit p L x
    · rw [dif_pos h1, dif_pos (s1.1 h1)]
      obtain ⟨a, b, c⟩ := h1.choose_spec
      obtain ⟨a', b', c'⟩ := (s1.1 h1).choose_spec
      have := po_eq_of_rel hex hdec a' b' a b (ind_bH_PO hex hdec a' b') (ind_bH_PO hex hdec a b)
        (rel_trans rightAction_act _ c' (rel_symm rightAction_act _ (rel_trans rightAction_act _ c hxy)))
      exact bHc this
    · rw [dif_neg h1, dif_neg (fun h => h1 (s1.2 h))]
      by_cases h0 : inBaseOrbit p L x
      · rw [dif_pos h0, dif_pos (s0.1 h0)]
        obtain ⟨a, b, c⟩ := h0.choose_spec
        obtain ⟨a', b', c'⟩ := (s0.1 h0).choose_spec
        have := po_eq_of_rel hex hdec a' b' a b (ind_bJ_PO hex hdec a' b') (ind_bJ_PO hex hdec a b)
          (rel_trans rightAction_act _ c' (rel_symm rightAction_act _ (rel_trans rightAction_act _ c hxy)))
        exact bJc this
      · rw [dif_neg h0, dif_neg (fun h => h0 (s0.2 h))]
        exact rp_eq_of_rel rightAction_act _ hxy

end

end DeRhamReciprocity.F.EmbeddingSections
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.ClusterBasePoints
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.GaloisActionOnEmbeddings DeRhamReciprocity.F.SectionAntiInvariant DeRhamReciprocity.F.EmbeddingOrbitHalves DeRhamReciprocity.F.EmbeddingSections

variable {p : ℕ} [Fact p.Prime] {L : Fld}

theorem pts (hex : EmbeddingClusters.ClEx) (hdec : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ h ∈ Dec P, h ∉ Gal L)
    (hspl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ⊓ Gal (kp L) ≤ Gal L)
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : ∃ g : G, g ∈ Gal (kp L) ∧
      PadicHodge.Ind (act (bJ p L P) g) P ∧ PadicHodge.Ind (act (bH p L P) g) P ∧
      embeddingOrbitSection p L (act (bJ p L P) g) = bJ p L P ∧ embeddingOrbitSection p L (act (bH p L P) g) = bH p L P ∧
      epsL p L (bJ p L P) = 0 ∧ epsL p L (bH p L P) = 1 := by
  obtain ⟨g₀, hg₀, hgP⟩ := (chosenOrbitPrime_spec (Gal (kp L)) hP hp).2.2
  have hg : g₀⁻¹ ∈ Gal (kp L) := (Gal (kp L)).inv_mem hg₀
  have e : g₀⁻¹⁻¹ • ChosenOrbitPrime p (Gal (kp L)) P = P := by rw [inv_inv]; exact hgP
  have n1 : ∀ {x : Qb →+* Ql p}, Rel act (Gal (kp L)) (bJ p L P) x → ¬ inTranslatedBaseOrbit p L x := by
    rintro x hx ⟨P', a, b, c⟩
    exact not_rel_chosen_embeddings hex hdec hspl hP hp a b (rel_trans rightAction_act _ hx (rel_symm rightAction_act _ c))
  have bHc : ∀ {P P' : Ideal Zb}, ChosenOrbitPrime p (Gal (kp L)) P = ChosenOrbitPrime p (Gal (kp L)) P' → bH p L P = bH p L P' := by
    intro P P' h; unfold bH bJ; rw [h]
  have bJc : ∀ {P P' : Ideal Zb}, ChosenOrbitPrime p (Gal (kp L)) P = ChosenOrbitPrime p (Gal (kp L)) P' → bJ p L P = bJ p L P' := by
    intro P P' h; unfold bJ; rw [h]
  refine ⟨g₀⁻¹, hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ind_comp (ind_bJ_PO hex hdec hP hp) g₀⁻¹; rwa [e] at this
  · have := ind_comp (ind_bH_PO hex hdec hP hp) g₀⁻¹; rwa [e] at this
  · have hr : Rel act (Gal (kp L)) (bJ p L P) (act (bJ p L P) g₀⁻¹) := ⟨g₀⁻¹, hg, rfl⟩
    have h0 : inBaseOrbit p L (act (bJ p L P) g₀⁻¹) := ⟨P, hP, hp, hr⟩
    unfold embeddingOrbitSection
    rw [dif_neg (n1 hr), dif_pos h0]
    obtain ⟨a, b, c⟩ := h0.choose_spec
    have := po_eq_of_rel hex hdec a b hP hp (ind_bJ_PO hex hdec a b) (ind_bJ_PO hex hdec hP hp)
      (rel_trans rightAction_act _ c (rel_symm rightAction_act _ hr))
    exact bJc this
  · have hr : Rel act (Gal (kp L)) (bH p L P) (act (bH p L P) g₀⁻¹) := ⟨g₀⁻¹, hg, rfl⟩
    have h1 : inTranslatedBaseOrbit p L (act (bH p L P) g₀⁻¹) := ⟨P, hP, hp, hr⟩
    unfold embeddingOrbitSection
    rw [dif_pos h1]
    obtain ⟨a, b, c⟩ := h1.choose_spec
    have := po_eq_of_rel hex hdec a b hP hp (ind_bH_PO hex hdec a b) (ind_bH_PO hex hdec hP hp)
      (rel_trans rightAction_act _ c (rel_symm rightAction_act _ hr))
    exact bHc this
  · unfold epsL; rw [if_neg (n1 (rel_refl rightAction_act _ _))]
  · unfold epsL; rw [if_pos ⟨P, hP, hp, rel_refl rightAction_act _ _⟩]

end DeRhamReciprocity.F.ClusterBasePoints
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.TwoClusterSeparation
open DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.ProductWeightShape DeRhamReciprocity.F.DigitSumNodup

theorem setMax_eq_SS_last (n B : ℕ) : SetMax n B = WeightedIndexSum n B (fun t => Fin.last _) := by
  unfold SetMax WeightedIndexSum; apply Finset.sum_congr rfl; intro t _; rw [Fin.val_last]

theorem sep (n B : ℕ) (q : ℤ) (hn : 1 ≤ n) : 2 * (B : ℤ) + SetMax n B < DeltaDifference₂ n B q := by
  have hD := oddBase_pow_le_deltaDifference n B q
  have hb := one_lt_bet n B
  rw [setMax_eq_SS_last, SS_eq_mul_sum]
  obtain ⟨-, h2⟩ := dbound (bet n B) hb (n - 1) (dg n (fun t => Fin.last _)) (dg_nonneg_and_lt_bet n B _)
  have e : bet n B ^ n = bet n B * bet n B ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : bet n B * ∑ t, dg n (fun t => Fin.last _) t * bet n B ^ (t : ℕ) ≤ bet n B * (bet n B ^ (n - 1) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : 2 * (B : ℤ) < bet n B := by unfold bet; omega
  nlinarith

theorem fin2 (b : Fin 2) (h : b ≠ 0) : b = 1 := by fin_cases b <;> simp_all

theorem weightsSeparatedAtTwoEmbeddings_filter {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (w : (Qb →+* Ql p) → I → Multiset ℤ) (cl : I → Fin 2)
    (j₁ j₂ : Qb →+* Ql p) (L₁ U₁ L₂ U₂ : ℤ) (h1 : L₁ < U₁) (h2 : L₂ < U₂) (e0 : ∃ i, cl i = 0)
    (e1 : ∃ i, cl i = 1) (hw1 : ∀ i, ∀ z ∈ w j₁ i, (cl i = 0 → z ≤ L₁) ∧ (cl i = 1 → U₁ ≤ z))
    (hw2 : ∀ i, ∀ z ∈ w j₂ i, (cl i = 1 → z ≤ L₂) ∧ (cl i = 0 → U₂ ≤ z)) :
    EmbeddingClusters.WeightsSeparatedAtTwoEmbeddings w (Finset.univ.filter fun i => cl i = 0) j₁ j₂ := by
  obtain ⟨i0, hi0⟩ := e0
  obtain ⟨i1, hi1⟩ := e1
  refine ⟨⟨i0, by simp [hi0]⟩, ⟨i1, by simp [hi1]⟩, fun i hi i' hi' x hx y hy => ?_, fun i hi i' hi' x hx y hy => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    have := (hw1 i x hx).1 hi
    have := (hw1 i' y hy).2 (fin2 _ hi')
    linarith
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    have := (hw2 i x hx).2 hi
    have := (hw2 i' y hy).1 (fin2 _ hi')
    linarith

end DeRhamReciprocity.F.TwoClusterSeparation
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.ConjugateEmbedding

theorem emb_conj {p : ℕ} [Fact p.Prime] (j j₀ : Qb →+* Ql p) : ∃ g : G, j = j₀.comp (g : Qb →+* Qb) := by
  let a : Qb →ₐ[ℚ] Ql p := j.toRatAlgHom
  let a₀ : Qb →ₐ[ℚ] Ql p := j₀.toRatAlgHom
  let e₀ : Qb ≃ₐ[ℚ] a₀.fieldRange := (AlgEquiv.ofInjectiveField a₀).trans
    (Subalgebra.equivOfEq _ _ (AlgHom.fieldRange_toSubalgebra a₀).symm)
  haveI : Normal ℚ a₀.fieldRange := Normal.of_algEquiv e₀
  let f : a₀.fieldRange →ₐ[ℚ] Ql p := a.comp e₀.symm.toAlgHom
  have hf : f.fieldRange = a₀.fieldRange := @AlgHom.fieldRange_of_normal ℚ (Ql p) _ _ _ a₀.fieldRange this f
  have hmem : ∀ x, a x ∈ a₀.fieldRange := by
    intro x
    rw [← hf]
    refine ⟨e₀ x, ?_⟩
    show a (e₀.symm (e₀ x)) = a x
    rw [AlgEquiv.symm_apply_apply]
  let φ : Qb →ₐ[ℚ] Qb := e₀.symm.toAlgHom.comp (a.codRestrict a₀.fieldRange.toSubalgebra hmem)
  have hφ : ∀ x, a₀ (φ x) = a x := by
    intro x
    have h1 : (e₀ (φ x) : Ql p) = a₀ (φ x) := rfl
    rw [← h1]
    show ((e₀ (e₀.symm (a.codRestrict a₀.fieldRange.toSubalgebra hmem x)) : Ql p)) = a x
    rw [AlgEquiv.apply_symm_apply]
    rfl
  have hb : Function.Bijective φ := Algebra.IsAlgebraic.algHom_bijective φ
  refine ⟨AlgEquiv.ofBijective φ hb, RingHom.ext fun x => ?_⟩
  exact (hφ x).symm

end DeRhamReciprocity.F.ConjugateEmbedding
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.DecompositionElementExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem clEx : EmbeddingClusters.ClEx := fun p _ P hP hp => (PadicHodge.trans p).ex P hP hp

theorem root_ex (q : ℕ) (hq : 0 < q) : ∃ t : Qb, IsPrimitiveRoot t q := by
  haveI : NeZero q := ⟨by omega⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb q

theorem key (q : ℕ) (hq : 3 ≤ q) (t : Qb) (ht : IsPrimitiveRoot t q) (h : t ^ ((-1 : ZMod q).val) = t) : False := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hv : (-1 : ZMod (r + 1)).val = r := ZMod.val_neg_one r
  rw [hv] at h
  have h2 : t ^ 2 = 1 := by
    have := ht.pow_eq_one
    calc t ^ 2 = t ^ r * t := by rw [h, sq]
      _ = 1 := by rw [← pow_succ]; exact this
  have h3 : r + 1 ∣ 2 := (ht.pow_eq_one_iff_dvd 2).1 h2
  have := Nat.le_of_dvd (by norm_num) h3
  omega

theorem clDec : EmbeddingClusters.ClDec := by
  intro p _ K L P hMu hKL hP hp
  have hp2 := (Fact.out : p.Prime).two_le
  set k : ℕ := if p = 2 then 2 else 1 with hk
  have hq : 3 ≤ p ^ k := by
    rw [hk]; split_ifs with h
    · subst h; norm_num
    · have : p ≠ 2 := h
      have : 3 ≤ p := by omega
      simpa using this
  obtain ⟨t, ht⟩ := root_ex (p ^ k) (by omega)
  have htK : t ∈ K := hMu t (by
    have hd : p ^ k ∣ 2 * p := by
      rw [hk]; split_ifs with h
      · subst h; norm_num
      · simp
    obtain ⟨d, hd⟩ := hd
    rw [hd, pow_mul, ht.pow_eq_one, one_pow])
  obtain ⟨g, hgI, hge⟩ := EllipticTateModule.ine.2.1 p P hP hp (-1)
  refine ⟨g, Ideal.inertia_le_stabilizer P hgI, fun hgL => ?_⟩
  have hfix : g t = t := (IntermediateField.mem_fixingSubgroup_iff L g).1 hgL t (hKL htK)
  have hs := cyclotomicCharacter.spec (L := Qb) p (n := k) g.toRingEquiv t ht.pow_eq_one
  have e : ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]).toZModPow k = -1 := by
    have : cyclotomicCharacter Qb p g.toRingEquiv = -1 := hge
    rw [this]; simp
  rw [e] at hs
  have hs' : t ^ ((-1 : ZMod (p ^ k)).val) = t := hs.symm.trans hfix
  exact key (p ^ k) hq t ht hs'

end DeRhamReciprocity.F.DecompositionElementExistence
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.WeightBoundCore
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.ProductWeightShape DeRhamReciprocity.F.GaloisActionOnEmbeddings DeRhamReciprocity.F.BoundedWeights DeRhamReciprocity.F.ProductWeightSums
open DeRhamReciprocity.F.SectionAntiInvariant DeRhamReciprocity.F.CosetIndexInjection DeRhamReciprocity.F.ClusterLabels DeRhamReciprocity.F.AntiInvariantWeights₂ DeRhamReciprocity.F.EmbeddingOrbitHalves DeRhamReciprocity.F.EmbeddingSections DeRhamReciprocity.F.ClusterBasePoints
open DeRhamReciprocity.F.TwoClusterSeparation DeRhamReciprocity.F.ConjugateEmbedding DeRhamReciprocity.F.DecompositionElementExistence
open InducedTensorData InducedTensorStatements₂ WeightChoice

theorem mu_bd {p : ℕ} [Fact p.Prime] {K : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} (hK : Fd K) (hwok : AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ) :
    ∃ Bc : ℕ, ∀ j, ∀ m ∈ μ j, |m| ≤ (Bc : ℤ) := by
  obtain ⟨T, hT⟩ := DeRhamReciprocity.F.UnipotentSeparation.galoisSubgroupFiniteLeftCosets_holds K hK.1.fd
  let j₀ : Qb →+* Ql p := τ0
  refine ⟨∑ t ∈ T, Bd e (μ (j₀.comp (t : Qb →+* Qb))), fun j m hm => ?_⟩
  obtain ⟨g, rfl⟩ := emb_conj j j₀
  obtain ⟨t, ht, htg⟩ := hT g
  have e1 : j₀.comp (g : Qb →+* Qb) = (j₀.comp (t : Qb →+* Qb)).comp ((t⁻¹ * g : G) : Qb →+* Qb) := by
    have := (rightAction_comp_embedding (p := p)).mul j₀ t (t⁻¹ * g)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at this
    exact this
  rw [e1, (hwok _).1 _ htg] at hm
  have h1 := Bd_le e hm
  have h2 : Bd e (μ (j₀.comp (t : Qb →+* Qb))) ≤ ∑ t ∈ T, Bd e (μ (j₀.comp (t : Qb →+* Qb))) :=
    Finset.single_le_sum (f := fun t : G => Bd e (μ (j₀.comp (t : Qb →+* Qb)))) (fun _ _ => Nat.zero_le _) ht
  have : (Bd e (μ (j₀.comp (t : Qb →+* Qb))) : ℤ) ≤ ∑ t ∈ T, Bd e (μ (j₀.comp (t : Qb →+* Qb))) := by exact_mod_cast h2
  linarith

theorem core (hex : EmbeddingClusters.ClEx) (hdc : EmbeddingClusters.ClDec) : EmbeddingClusters.WeightChoiceWithClusters := by
  intro p n _ K Y e μ hn hK hMu hAv hreg hwok
  obtain ⟨Bc, hBc⟩ := mu_bd hK hwok
  refine ⟨fun t _ => aT n Bc t, fun t _ => 1 - aT n Bc t, fun t => ⟨fun h => ?_, fun j => by ring, ?_⟩,
    fun t j j' => ⟨rfl, rfl⟩, ?_⟩
  · have := congrFun h τ0
    simp only at this; omega
  · intro τ
    refine ⟨fun g hg => rfl, fun s hs hn => ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, sub_sub_cancel]
    exact Multiset.pair_comm _ _
  intro L M M' σ σ' hKL hKM hLM hkLM hRps hPM hM' hTw hkLM' hσ' huq hKM' hPM'
  obtain ⟨c, hc⟩ := DworkFamily.ResidualMatchingAllRanks.exists_conj
  have hKL' : K ≤ L := chain_le hKL.chain
  have dM : Dat (Gal (kp L)) (Gal L) (Gal M) c σ := dat hc hKL.fd hLM.1 hkLM.2 hRps.1 hRps.2
  have dM' : Dat (Gal (kp L)) (Gal L) (Gal M') c σ' := dat hc hKL.fd (le_of_twr₂ hTw) hkLM'.2 (fun i => (hσ' i).1) huq
  have : NeZero (2 * n) := ⟨by omega⟩
  have : NeZero (2 * Nat.factorial n) := ⟨by have := Nat.factorial_pos n; omega⟩
  set wθ : ℤ := AutomorphyLifting.E.hf (n * (2 * Nat.factorial n)) - ∑ t : Fin (n - 1), ((t.val + 1 : ℕ) : ℤ) * 1 with hwθ
  have h1 : ∀ (τ : Qb →+* Ql p), ∀ w ∈ Gal L, μ (τ.comp (w : Qb →+* Qb)) = μ τ :=
    fun τ w hw => (hwok τ).1 w (gal_anti hKL' hw)
  have h2 : ∀ (τ : Qb →+* Ql p), ∀ w ∈ Gal (kp L), w ∉ Gal L → μ (τ.comp (w : Qb →+* Qb)) = (μ τ).map (e - ·) := by
    intro τ w hw hn
    refine (hwok τ).2 w (gal_anti (plusSubfield_mono hKL') hw) fun hwK => hK.1.cx c hc ?_
    have h3 := gal_anti hKL' (dM.two w hw hn)
    have := (Gal K).mul_mem h3 ((Gal K).inv_mem hwK); simpa using this
  have hdec' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ h ∈ Dec P, h ∉ Gal L :=
    fun P hP hp => hdc p K L P hMu hKL' hP hp
  have hspl' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ⊓ Gal (kp L) ≤ Gal L :=
    fun P hP hp => (hPM P hP hp).1
  have hsec := sec_embeddingOrbitSection hex hdec'
  obtain ⟨aθ, a', tH, tc, uH, uc, hmain, hcM, hcW, sM, sW⟩ := exists_antiInvariant_weights rightAction_act hsec dM dM' (by omega) μ e wθ
    (AutomorphyLifting.E.hf (n * (2 * Nat.factorial n)) - e) (by rw [hwθ]; simp only [mul_one]; ring) h1 h2 hreg (epsL p L)
    (fun _ => Bc) (fun _ => rfl) hBc
  simp only [act] at tH tc uH uc hmain
  refine ⟨wθ, aθ, a', fun j => Finset.univ.val.map fun i => a' (j.comp (σ' i : Qb →+* Qb)), ⟨?_, fun j => ?_,
    fun j => rfl, fun τ => ⟨fun g hg => congrArg _ (tH τ g hg), fun s hs hn => ?_⟩,
    fun τ => ⟨fun g hg => congrArg _ (uH τ g hg), fun s hs hn => ?_⟩⟩, ?_⟩
  · rw [hwθ]; ring
  · refine ⟨?_, (hmain j).2⟩
    rw [sumM_eq_sm, (hmain j).1, sumset_univ_map_eq_sum]
    unfold inducedWeights
    apply Finset.sum_congr rfl; intro i _
    unfold symPowerProductWeights₂
    beta_reduce
    rw [auxiliary_eq]
  · have hcs : c * s ∈ Gal M := hKM.fd.1.two c (mem_gal_kp_of_conj hc M) s hs (hKM.fd.1.cx c hc) hn
    have e1 : τ.comp (s : Qb →+* Qb) = (τ.comp (c : Qb →+* Qb)).comp ((c * s : G) : Qb →+* Qb) := by
      have := (rightAction_comp_embedding (p := p)).mul τ c (c * s)
      rw [← mul_assoc, conj_sq hc, one_mul] at this
      exact this
    beta_reduce
    rw [e1, tH _ _ hcs, tc, Multiset.map_singleton]
  · have hcs : c * s ∈ Gal M' := hM'.1.two c (mem_gal_kp_of_conj hc M') s hs (hM'.1.cx c hc) hn
    have e1 : τ.comp (s : Qb →+* Qb) = (τ.comp (c : Qb →+* Qb)).comp ((c * s : G) : Qb →+* Qb) := by
      have := (rightAction_comp_embedding (p := p)).mul τ c (c * s)
      rw [← mul_assoc, conj_sq hc, one_mul] at this
      exact this
    beta_reduce
    rw [e1, uH _ _ hcs, uc, Multiset.map_singleton]
  · intro P hP hp
    obtain ⟨g, hg, hi1, hi2, hs1, hs2, he1, he2⟩ := pts hex hdec' hspl' hP hp
    have w1 : ws act (Gal (kp L)) (embeddingOrbitSection p L) (act (bJ p L P) g) = g := ws_eq_of_eq_act rightAction_act hsec (by rw [hs1])
    have w2 : ws act (Gal (kp L)) (embeddingOrbitSection p L) (act (bH p L P) g) = g := ws_eq_of_eq_act rightAction_act hsec (by rw [hs2])
    have hclM : ∀ i, clM act (Gal (kp L)) (Gal L) (Gal M) c σ (embeddingOrbitSection p L) (epsL p L) (act (bH p L P) g) i =
        clM act (Gal (kp L)) (Gal L) (Gal M) c σ (embeddingOrbitSection p L) (epsL p L) (act (bJ p L P) g) i + 1 := by
      intro i; unfold clM; rw [w1, w2, hs1, hs2, he1, he2]; split_ifs <;> simp [add_assoc]
    have hclW : ∀ i, clW (by omega) act (Gal (kp L)) (Gal L) (Gal M') c σ' (embeddingOrbitSection p L) (epsL p L) (act (bH p L P) g) i =
        clW (by omega) act (Gal (kp L)) (Gal L) (Gal M') c σ' (embeddingOrbitSection p L) (epsL p L) (act (bJ p L P) g) i + 1 := by
      intro i; unfold clW; rw [w1, w2, hs1, hs2, he1, he2]; split_ifs <;> simp [add_assoc]
    have hbB : ∀ (j : Qb →+* Ql p) i, ∀ z ∈ symPowerProductWeights₂ aθ (fun t _ => aT n Bc t) (fun t _ => 1 - aT n Bc t)
        (fun t => t.val + 1) (j.comp (σ i : Qb →+* Qb)),
        (clM act (Gal (kp L)) (Gal L) (Gal M) c σ (embeddingOrbitSection p L) (epsL p L) j i = 0 →
          z ≤ d0 n Bc (wθ - e) + Bc + SetMax n Bc) ∧
        (clM act (Gal (kp L)) (Gal L) (Gal M) c σ (embeddingOrbitSection p L) (epsL p L) j i = 1 →
          d0 n Bc (wθ - e) + DeltaDifference₂ n Bc (wθ - e) - Bc ≤ z) := by
      intro j i z hz
      unfold symPowerProductWeights₂ at hz
      beta_reduce at hz
      rw [auxiliary_eq] at hz
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hz
      unfold ProductWeightShape.WeightSumMultiset₂ at hs
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hs
      have hsb := SS_nonneg_and_le_setMax n Bc x
      obtain ⟨a, ha, hav⟩ := hcM j i
      have hab := abs_le.1 (hBc j a ha)
      change aθ (j.comp (σ i : Qb →+* Qb)) + cC n Bc = _ at hav
      constructor
      · intro h0; rw [h0] at hav; simp [dl] at hav; linarith
      · intro h0; rw [h0] at hav; simp [dl] at hav; linarith
    have hbW : ∀ (j : Qb →+* Ql p) i, ∀ z ∈ multisetSumset (μ j) {a' (j.comp (σ' i : Qb →+* Qb))},
        (clW (by omega) act (Gal (kp L)) (Gal L) (Gal M') c σ' (embeddingOrbitSection p L) (epsL p L) j i = 0 →
          z ≤ d0 n Bc (wθ - e) + Bc + SetMax n Bc) ∧
        (clW (by omega) act (Gal (kp L)) (Gal L) (Gal M') c σ' (embeddingOrbitSection p L) (epsL p L) j i = 1 →
          d0 n Bc (wθ - e) + DeltaDifference₂ n Bc (wθ - e) - Bc ≤ z) := by
      intro j i z hz
      rw [sumM_eq_sm] at hz
      obtain ⟨m, hm, b, hb, rfl⟩ := mem_multisetSumset.1 hz
      rw [Multiset.mem_singleton] at hb
      subst hb
      obtain ⟨s, hs0, hs1, hsv⟩ := hcW j i
      change a' (j.comp (σ' i : Qb →+* Qb)) = _ at hsv
      have hab := abs_le.1 (hBc j m hm)
      constructor
      · intro h0; rw [h0] at hsv; simp [dl] at hsv; linarith
      · intro h0; rw [h0] at hsv; simp [dl] at hsv; linarith
    have hsep := sep n Bc (wθ - e) (by omega)
    refine ⟨act (bJ p L P) g, act (bH p L P) g, _, _, hi1, hi2,
      weightsSeparatedAtTwoEmbeddings_filter _ (fun i => clM act (Gal (kp L)) (Gal L) (Gal M) c σ (embeddingOrbitSection p L) (epsL p L) (act (bJ p L P) g) i)
        _ _ _ _ _ _ (by linarith) (by linarith) (sM _ 0) (sM _ 1) (fun i z hz => hbB _ i z hz)
        (fun i z hz => ⟨fun h => (hbB _ i z hz).1 (by rw [hclM, h]; rfl),
          fun h => (hbB _ i z hz).2 (by rw [hclM, h]; rfl)⟩),
      weightsSeparatedAtTwoEmbeddings_filter _ (fun i => clW (by omega) act (Gal (kp L)) (Gal L) (Gal M') c σ' (embeddingOrbitSection p L) (epsL p L)
          (act (bJ p L P) g) i)
        _ _ _ _ _ _ (by linarith) (by linarith) (sW _ 0) (sW _ 1) (fun i z hz => hbW _ i z hz)
        (fun i z hz => ⟨fun h => (hbW _ i z hz).1 (by rw [hclW, h]; rfl),
          fun h => (hbW _ i z hz).2 (by rw [hclW, h]; rfl)⟩)⟩

end DeRhamReciprocity.F.WeightBoundCore
end
end
section

namespace DeRhamReciprocity.F.WeightChoice

theorem existsBlockAndCharacterWeights_holds : ExistsBlockAndCharacterWeights := DeRhamReciprocity.F.ProductWeightSums.weightChoice_holds

end DeRhamReciprocity.F.WeightChoice

namespace DeRhamReciprocity.F.EmbeddingClusters

theorem weightChoiceWithClusters_holds : WeightChoiceWithClusters := DeRhamReciprocity.F.WeightBoundCore.core DeRhamReciprocity.F.DecompositionElementExistence.clEx DeRhamReciprocity.F.DecompositionElementExistence.clDec

end DeRhamReciprocity.F.EmbeddingClusters

namespace DeRhamReciprocity.F.ClusteredWeightChoice

theorem weightChoiceWithClusters_at : WeightChoiceWithClusters := DeRhamReciprocity.F.EmbeddingClusters.weightChoiceWithClusters_holds

end DeRhamReciprocity.F.ClusteredWeightChoice

end
