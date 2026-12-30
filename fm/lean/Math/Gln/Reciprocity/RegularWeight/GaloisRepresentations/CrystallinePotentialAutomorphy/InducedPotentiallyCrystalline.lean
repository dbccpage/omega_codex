import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SeparationClauses
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.PolarisingTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SymmetricPowerBases
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace InducedPotCrystalline
variable {p N d : ℕ} [Fact p.Prime] {I : Type} [Fintype I]

theorem gal_le {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem cris_ind (hb : RegularReciprocity.Basic) (L M : Fld) (σ : I → G) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p))
    (B : Rep N (Ol p)) (hR : IsCosetRepresentativeSystem L M σ) (hB : IsInducedInBasis L M σ e Z B)
    (hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M)
    (hZ : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∃ k', M ≤ k' ∧ FiniteDimensional ℚ k' ∧ _root_.PadicHodge.cris d p k' Q Z)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hfd : FiniteDimensional ℚ L) :
    ∃ L', L ≤ L' ∧ FiniteDimensional ℚ L' ∧ _root_.PadicHodge.cris N p L' P B := by
  have hL := _root_.PadicHodge.local_admissibility_laws p
  choose Mi hMi1 hMi2 hMi3 using fun i => hZ _ (InducedDeRham.inv_smul_isMaximal_and_mem P hP hp (σ i)).1 (InducedDeRham.inv_smul_isMaximal_and_mem P hP hp (σ i)).2
  choose K hK1 hK2 using fun i => (hb.gal.2.1 (Mi i) (hMi2 i)).2 (σ i)
  have fK : FiniteDimensional ℚ (⨆ i, K i : Fld) := by
    have := hK1
    exact IntermediateField.finiteDimensional_iSup_of_finite
  have fL' : FiniteDimensional ℚ (L ⊔ ⨆ i, K i : Fld) := IntermediateField.finiteDimensional_sup _ _
  refine ⟨L ⊔ ⨆ i, K i, le_sup_left, fL', ?_⟩
  have hmv : ∀ i, _root_.PadicHodge.cris d p (L ⊔ ⨆ i, K i) P (InducedLocalBlocks.conjugateRep₂ (σ i) Z) := by
    intro i
    have hPQ : σ i • (σ i)⁻¹ • P = P := smul_inv_smul _ _
    have hAt : LocalLiftingRing.At p (L ⊔ ⨆ i, K i) (σ i • (σ i)⁻¹ • P) := by rw [hPQ]; exact ⟨fL', hP, hp⟩
    have hle : ∀ g ∈ loc (L ⊔ ⨆ i, K i) (σ i • (σ i)⁻¹ • P), (σ i)⁻¹ * g * σ i ∈ loc (Mi i) ((σ i)⁻¹ • P) := by
      intro g hg
      refine Subgroup.mem_inf.2 ⟨InducedDeRham.dec_conj _ _ _ (Subgroup.mem_inf.1 hg).1, ?_⟩
      have hgK : g ∈ Gal (K i) := gal_le ((le_iSup K i).trans le_sup_right) (Subgroup.mem_inf.1 hg).2
      exact ((hK2 i).1 g).1 hgK
    have := (_root_.PadicHodge.move hL hAt hle Z).1 (hMi3 i)
    rw [hPQ] at this
    exact this
  refine _root_.PadicHodge.cris_mk ⟨fL', hP, hp⟩ fun j hj => ?_
  have o := LarsenPink.isOpen_localGaloisSubgroup hj (L ⊔ ⨆ i, K i)
  have hD : ∀ γ ∈ _root_.PadicHodge.localGaloisComap j (L ⊔ ⨆ i, K i) P, ((_root_.PadicHodge.localPullbackRep j B) γ).val =
      RegularReciprocity.BlockDiagonalGeometric.bd (InducedLocalBlocks.fb e) fun i => ((_root_.PadicHodge.localPullbackRep j (InducedLocalBlocks.conjugateRep₂ (σ i) Z)) γ).val := by
    intro γ hγ
    have hg : _root_.PadicHodge.res j γ ∈ loc (L ⊔ ⨆ i, K i) P := hγ
    have hgL : _root_.PadicHodge.res j γ ∈ loc L P := Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1,
      gal_le le_sup_left (Subgroup.mem_inf.1 hg).2⟩
    exact InducedLocalBlocks.blk L M σ e Z B hR hB _ (Subgroup.mem_inf.1 hgL).2
      (fun i => InducedDeRham.diag L M σ hR hspl P hP hp _ hgL i)
  exact (RegularReciprocity.BlockDiagonalGeometric.loc_bd o (InducedLocalBlocks.fb e) hD).1 fun i => (hmv i).2 j hj

theorem indP : InducedPotCrystallineWeights := by
  intro h1 h2 h3 h4 p N d _ L M I _ σ B₀ e Z B hF hZ hB hB' ν hPc P hP hp
  have fL : FiniteDimensional ℚ L := hF.fdL.1.fd
  have hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M :=
    fun Q hQ hq => (hF.spl Q hQ (Or.inr hq)).2
  exact ⟨InducedPotCrystalline.cris_ind h1 L M σ e Z B hF.cosetRepresentatives hB hspl (fun Q hQ hq => (hPc Q hQ hq).1) P hP hp fL,
    InducedDeRham.deRham_induced L M σ e Z B hF.cosetRepresentatives hB hspl ν (fun Q hQ hq => (hPc Q hQ hq).2) P hP hp fL⟩

end InducedPotCrystalline

end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem inducedIrreducibleOnCyclotomic_holds : InducedIrreducibleOnCyclotomic := InducedIrreducible.inducedIrreducibleOnCyclotomic_aux
theorem inducedPotCrystallineWeights_holds : InducedPotCrystallineWeights := InducedPotCrystalline.indP
theorem inducedUnramifiedAe_holds : InducedUnramifiedAe := InducedUnramified.inducedUnramifiedAe_aux

end DeRhamReciprocity.N.InducedRepProperties

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.TwistSpans
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
variable {p : ℕ} [Fact p.Prime]

theorem coe_ne {x : (Ol p)ˣ} : ((x : Ol p) : Ql p) ≠ 0 := by
  intro h
  have h1 : (((x * x⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = 1 := by simp
  rw [Units.val_mul, Subring.coe_mul] at h1
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

theorem spans_tw {m : ℕ} (S : Set G) (r : Rep m (Ol p)) (θ : G → (Ol p)ˣ) :
    Spans S (gen (TensorProductLifting.tw r θ)) ↔ Spans S (gen r) := by
  have e : Submodule.span (Ql p) ((fun g => (gen (TensorProductLifting.tw r θ) g).val) '' S) =
      Submodule.span (Ql p) ((fun g => (gen r g).val) '' S) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      simp only [AutomorphicRepresentationsGL.gen_tw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have h : (gen r g).val = (((θ g : Ol p) : Ql p))⁻¹ • (gen (TensorProductLifting.tw r θ) g).val := by
        rw [AutomorphicRepresentationsGL.gen_tw, smul_smul, inv_mul_cancel₀ coe_ne, one_smul]
      simp only [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
  unfold Spans
  rw [e]

end DeRhamReciprocity.N.TwistSpans

namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem twistIsRepresentation_holds : TwistIsRepresentation := fun _ _ _ M _ _ r θ hr hθ => DworkFamily.X.T.PolarisationTwistHypotheses.tw_cont hr hθ

theorem twist_unramifiedAe_holds : TwU := by
  rintro _ p _ M _ m r θ - - ⟨B, hB⟩ ⟨B', hB'⟩
  refine ⟨B ∪ B', fun P hP hO => DworkFamily.X.T.PolarisationTwistHypotheses.tw_unr (hB P hP fun q hq => hO q (Finset.mem_union_left _ hq))
    (hB' P hP fun q hq => hO q (Finset.mem_union_right _ hq))⟩

theorem twI_holds : TwI := fun _ _ _ M _ _ r θ _ _ N _ => TwistSpans.spans_tw _ r θ

theorem twF_holds : TwF := by
  rintro _ p _ M _ m r θ - - d σ ⟨he, hF⟩ N hN hN' hσ
  have e : tn σ (TensorProductLifting.tw r θ) = TensorProductLifting.tw (tn σ r) θ := funext he
  show Spans _ _
  rw [e, TwistSpans.spans_tw]
  exact hF N hN hN' hσ

end DeRhamReciprocity.N.InducedRepProperties
end
end
section

namespace DeRhamReciprocity.N

theorem weightsSymmetricTwistProductHyp_holds : WeightsSymmetricTwistProduct :=
  InducedRepProperties.weightsSymmetricTwistProductHyp_of InducedRepProperties.symPowerRepExists_holds InducedRepProperties.symPowerRepWeights_holds InducedRepProperties.twistIsRepresentation_holds InducedRepProperties.twist_unramifiedAe_holds
    InducedRepProperties.twist_potCrystalline_holds InducedRepProperties.twI_holds InducedRepProperties.twF_holds InducedRepProperties.uniformizerNormProd_holds

end DeRhamReciprocity.N
end
section

namespace DeRhamReciprocity.N

theorem inducedRepProperties_holds : InducedRepresentationProperties₂ :=
  InducedRepProperties.inducedRepProperties_of_clauses InducedRepProperties.inducedRepExists_holds InducedRepProperties.inducedUnramifiedAe_holds InducedRepProperties.inducedPotCrystallineWeights_holds InducedRepProperties.inducedIrreducibleOnCyclotomic_holds
    InducedRepProperties.inducedTensorProjection_holds InducedRepProperties.inducedCongruence_holds

end DeRhamReciprocity.N

end
