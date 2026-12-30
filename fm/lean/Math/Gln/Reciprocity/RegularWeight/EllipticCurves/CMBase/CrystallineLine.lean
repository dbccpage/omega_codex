import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.CrystallineLefschetz
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.CharacterSubquotient
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.StrongIrreducibilityReduction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.ModularityTheorems
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.Automorphy
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.HodgeTateWeights
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.FrobeniusPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.StrongIrreducibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.IntegralCharacterWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.FrobeniusElement
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.BoundedMatrixGroups
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
section

open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain CategoryTheory Limits AlgebraicGeometry UnitarySimilitudeShimura IsLocalRing
open EtaleCohomologyTheory.Van LinearMap
open scoped Classical Matrix TensorProduct

noncomputable section
namespace DeRhamReciprocity.N
namespace CrystallineLineCharacterProof
open EllipticTateModule EllipticTateModule.Cr

theorem crystalline_line_holds : LineCharacterProperties.LineCharacterCrystalline₂ := by
  intro hH0 l _ k _ U0 W e ρ v0 χ hL hn1 hnd r hr er P hm hl
  obtain ⟨hc, hCh, hS, hP, hX, _hB, hT, _hD, h2⟩ := hH0
  have hW := hL.curveCondition.ovr
  have hρ := hL.tate
  obtain ⟨a, O, C, W', hO, hC, hG, _⟩ := hL.curveCondition.ord P hm hl
  have fd := hW.fd
  have := nf k
  obtain ⟨H, hH, hCr⟩ := hc l
  obtain ⟨hom, rep, -⟩ := ((hX k W hW).2.2.2.2 l).2 e ρ hρ
  obtain ⟨W₁, e₁⟩ : ∃ W₁ : WeierstrassCurve k, C • W = W₁.map (algebraMap k Qb) :=
    ⟨(⟨Units.mk0 ⟨_, hC.1⟩ fun h => C.u.ne_zero (congrArg Subtype.val h), ⟨_, hC.2.1⟩, ⟨_, hC.2.2.1⟩, ⟨_, hC.2.2.2⟩⟩ :
      VariableChange k) • ⟨⟨_, hW.a₁⟩, ⟨_, hW.a₂⟩, ⟨_, hW.a₃⟩, ⟨_, hW.a₄⟩, ⟨_, hW.a₆⟩⟩, by
      rw [← map_variableChange]; congr 1; ext <;> rfl⟩
  obtain ⟨i1, i2, i3, i4, i6, iΔ⟩ := e₁ ▸ hG.int
  rw [map_Δ] at iΔ
  have Δ0 : W₁.Δ ≠ 0 := fun h => by simp [h] at iΔ
  let R := Subring.closure {W₁.a₁, W₁.a₂, W₁.a₃, W₁.a₄, W₁.a₆, W₁.Δ⁻¹}
  have m := @Subring.subset_closure _ _ {W₁.a₁, W₁.a₂, W₁.a₃, W₁.a₄, W₁.a₆, W₁.Δ⁻¹}
  let V : WeierstrassCurve R := ⟨⟨W₁.a₁, m (by simp)⟩, ⟨W₁.a₂, m (by simp)⟩, ⟨W₁.a₃, m (by simp)⟩,
    ⟨W₁.a₄, m (by simp)⟩, ⟨W₁.a₆, m (by simp)⟩⟩
  have hV : IsUnit V.Δ := .of_mul_eq_one ⟨W₁.Δ⁻¹, m (by simp)⟩
    (Subtype.ext (((V.map_Δ R.subtype).symm ▸ mul_inv_cancel₀ Δ0 : R.subtype V.Δ * _ = 1)))
  obtain ⟨X, f, hf, b, hb, lift⟩ := hS R V hV
  have hg : IsHom (Gal k) (gen (du ρ)) := UnitarySimilitudeShimura.Cr.genHom rep.1
  let μ : Gal k →* Module.End (Ql l) (Fin 2 → Ql l) := Matrix.toLinAlgEquiv'.toMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg)
  have tμ : ∀ g : Gal k, trace _ _ (μ g) = (gen (du ρ) g).val.trace := fun g => Matrix.trace_toLin'_eq _
  let t := tt H (pullback.snd f (spectrumMap₂ R.subtype))
  have fin := fun {w : HeightOneSpectrum (𝓞 k)} (ψ : R →+* LocalizedIntegers w) =>
    (hH.fin _ 1 (ShimuraTowerCohomology.smoothProjective_baseChange (LocalizedIntegers.toQ w) (ShimuraTowerCohomology.smoothProjective_baseChange ψ hf))).1
  have tr : ∀ {w : HeightOneSpectrum (𝓞 k)} {ψ : R →+* LocalizedIntegers w}, (LocalizedIntegers.toK w).comp ψ = R.subtype → ∀ i (g : Gal k),
      trace _ _ (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ i g) = t i g := fun {_ ψ} e i g => by
    have := fin ψ i
    exact (trace_baseChange _ _).trans (congrArg _ (tr_eq hH e i g.2))
  have key : ∀ g ∈ Gal k, t 0 g + t 2 g + (gen (du ρ) g).val.trace = t 1 g + 1 + (gen (du ρ) g).val.det := fun g hg' => by
    have c := fun i => cont hH (ShimuraTowerCohomology.smoothProjective_baseChange R.subtype hf) i
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob hCh fd (((c 0).add (c 2)).add (continuous_id.matrix_trace.comp_continuousOn rep.2))
      (((c 1).add continuousOn_const).add (continuous_id.matrix_det.comp_continuousOn rep.2))
      (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_l (l := l)) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₁) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₂)
        (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₃) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₄) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₆) (rng_ae W₁.Δ⁻¹)))))))
        fun P _ ⟨hl, j1, j2, j3, j4, j6, jΔ⟩ φ hφ => ?_) hg'
    exact frob_id hH hP h2 hT hW hρ hom rep V hV hf b hb lift hC (e₁.trans (by rw [← map_map]; rfl)) hl
      (Subring.closure_le.2 (by simp only [Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨j1 _ (ov k P) rfl,
        j2 _ (ov k P) rfl, j3 _ (ov k P) rfl, j4 _ (ov k P) rfl, j6 _ (ov k P) rfl, jΔ _ (ov k P) rfl⟩)) hφ
  let v := ov k P
  have le := O.valuation_le_one_iff
  obtain ⟨ψ, eψ⟩ := ex_psi R (Subring.closure_le.2 (by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨rng_O v hO ((le _).1 i1), rng_O v hO ((le _).1 i2), rng_O v hO ((le _).1 i3), rng_O v hO ((le _).1 i4),
      rng_O v hO ((le _).1 i6), rng_O v hO ((le _).1 (by rw [IntermediateField.coe_inv, map_inv₀]; exact (inv_eq_one.2 iΔ).le))⟩))
  have := fin ψ
  let L := fun {B : Type} [Ring B] [Algebra (Ql l) B] (x : Gal k →* B) => MonoidAlgebra.lift (Ql l) B (Gal k) x
  have hg1 : IsHom (Gal k) (gen r) := UnitarySimilitudeShimura.Cr.genHom hr.1
  let μ1 : Gal k →* Module.End (Ql l) (Fin 1 → Ql l) := Matrix.toLinAlgEquiv'.toMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg1)
  let χa := L (Matrix.detMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg1))
  have h00 : ∀ g : Gal k, (gen r g).val 0 0 = χ g := fun g => by rw [er g g.2]; simp [RegularReciprocity.chRep]
  have h0d : ∀ g : Gal k, (gen r g).val default default = χ g := fun g => h00 g
  have hdet : ∀ g : Gal k, (gen r g).val.det = χ g := fun g => by rw [Matrix.det_fin_one, h00]
  have hmv : ∀ g : Gal k, ∀ y, (gen r g).val *ᵥ y = (χ g : Ql l) • y := fun g y => by
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, h00]
  have hμ1 : ∀ x y, L μ1 x y = χa x • y := fun x y => by
    induction x using MonoidAlgebra.induction_on with
    | of g => simp [L, μ1, χa, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, hdet, hmv, h0d]; exact congrArg (· • _) (h00 g).symm
    | add x z a b => simp only [map_add, LinearMap.add_apply, add_smul, a, b]
    | smul c x a => simp only [map_smul, LinearMap.smul_apply, a, smul_smul, smul_eq_mul]
  have hmu : ∀ x, L μ x v0 = χa x • v0 := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of g => simp [L, μ, χa, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, hdet, hL.eig g g.2, h0d]; exact congrArg (· • _) (h00 g).symm
    | add x z a b => simp only [map_add, LinearMap.add_apply, add_smul, a, b]
    | smul c x a => simp only [map_smul, LinearMap.smul_apply, a, smul_smul, smul_eq_mul]
  have hc1 : χa ≠ L 1 := fun eq => by
    obtain ⟨g, hg', hne⟩ := hn1
    have := congrArg (fun f => f (MonoidAlgebra.of (Ql l) (Gal k) ⟨g, hg'⟩)) eq
    simp [L, χa, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, hdet, h00, h0d] at this
    exact hne ((h00 ⟨g, hg'⟩).symm.trans this)
  have hc2 : χa ≠ L (Matrix.detMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg)) := fun eq => by
    obtain ⟨g, hg', hne⟩ := hnd
    have := congrArg (fun f => f (MonoidAlgebra.of (Ql l) (Gal k) ⟨g, hg'⟩)) eq
    simp [L, χa, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, hdet, h00, h0d] at this
    exact hne ((h00 ⟨g, hg'⟩).symm.trans this)
  obtain ⟨S, π, hπ, h⟩ := LineCharacterSeparation.core_char (L (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 1))
    (L (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 0)) (L (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 2)) (L μ) (L μ1)
    χa (L 1) (L (Matrix.detMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg))) (by simp) hμ1 hL.nz hmu hc1 hc2 fun x => by
      induction x using MonoidAlgebra.induction_on with
      | of g => simp only [L, MonoidAlgebra.lift_of, tr eψ, tμ, MonoidHom.one_apply, MonoidHom.comp_apply,
        Matrix.coe_detMonoidHom]; exact key _ g.2
      | add x y a b => simp only [map_add]; linear_combination a + b
      | smul c x a => simp only [map_smul, smul_eq_mul]; linear_combination c * a
  exact hCr k _ v _ 1 1 1 r (ShimuraTowerCohomology.smoothProjective_baseChange ψ hf) hl ⟨fun a ha b hb => hr.1 a ha.2 b hb.2, hr.2.mono fun _ h => h.2⟩
    ⟨S, π, hπ, fun g hg x => by simpa [L, μ1, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, rp] using h (.of _ _ ⟨g, hg.2⟩) x⟩

end CrystallineLineCharacterProof
end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterDeRham

theorem crystalline_lineCharacter_holds : LineCharacterProperties.LineCharacterCrystalline₂ := CrystallineLineCharacterProof.crystalline_line_holds

theorem crysCh_of (hI : IntegralLineCharacter.ConditionalIntegralLineCharacter) (hG : LineCharacterProperties.DeRhamCharacterOfCrystalline) (hE : LineCharacterProperties.TrivialAndDetCharacterDeRham) (hH : RegularReciprocity.Hodge) (h : LineCharacterProperties.CrystallineCaseHypotheses) :
    LineCharacterIsDeRham :=
  LineCharacterProperties.crysCh_of (hI h.existenceProperty) CrystallineLineCharacterProof.crystalline_line_holds hG hE hH h

end LineCharacterDeRham
end DeRhamReciprocity.N

end
end
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.N
namespace CurveIrreducibleBig
open DeRhamReciprocity.F

theorem ezI : EllipticBigImage.EzI := fun p _ _ hP hp _ hg => TotallyRealModularity.FrobeniusRootsBaseChange.cyclotomicCharacter_inertia_eq_one (l := p) hP hp hg

theorem crH : LineCharacterProperties.CrystallineCaseHypotheses :=
  ⟨CrystallinePotDiagonalizableInputs.hasCoh, EllipticTateModule.L.cheb, EllipticTateModule.weierstrassProjectiveModel_holds, EllipticTateModule.L.pm, EllipticTateModule.L.existenceProperty, EllipticTateModule.L.goodReductionBasics₂, EllipticTateModule.L.tateModuleGoodReduction₂, EllipticTateModule.L.tateDeterminantCyclotomic_holds, EllipticTateModule.L.n2⟩

theorem crysCh : LineCharacterDeRham.LineCharacterIsDeRham :=
  LineCharacterDeRham.crysCh_of IntegralLineCharacter.conditionalIntegralLineCharacter_holds LineCharacterProperties.deRhamCharacterOfCrystalline_holds LineCharacterProperties.trivialAndDetCharacterDeRham_holds RegularReciprocity.hodge crH

theorem psiEps : LineCharacterDeRham.PsiEps := LineCharacterDeRham.psiEps_of RegularReciprocity.basic RegularReciprocity.hodge F.galoisNotionsComparison_holds EllipticTateModule.L.existenceProperty

theorem goodEl : LineCharacterDeRham.ExistsElementWeightHalf := LineCharacterDeRham.goodEl_of RegularReciprocity.basic EllipticTateModule.L.existenceProperty eNz_holds

theorem ellipticStronglyIrreducible_holds : AdjointUnipotentIrreducibility.EllipticStronglyIrreducible :=
  AdjointUnipotentIrreducibility.eIrr_of EllipticTateModule.L.existenceProperty TotallyRealModularity.mulZ ezI eNz_holds ellipticPurityWeightOne_holds crysCh psiEps goodEl

theorem ellipticCohomologyIrreducible_holds : EllipticIrreducibleAutomorphy.EllipticCohomologyIrreducible₂ :=
  fun p _ M _ U W e ρ hM hP hU hC hT => ellipticStronglyIrreducible_holds p M U W e ρ hM hP hU hC hT M le_rfl inferInstance

theorem eBig : CurveWithPrescribedPoles.EllipticBigImage₂ := eBig_holds ellipticStronglyIrreducible_holds AdjointUnipotentIrreducibility.adjointUnipotentIrreducible_holds

end CurveIrreducibleBig

theorem existsEllipticBlockOverCMField_holds (gal : RegularReciprocity.W0.GaloisRepOfForms False) : ExistsEllipticBlockOverCMField :=
  EllipticAutomorphyAssembly.existsEllipticBlockOverCMField_of_modularity CrystallinePotDiagonalizableInputs.vaMain RegularReciprocity.w0Laws RegularReciprocity.w0Red.cusp gal F.galoisNotionsComparison_holds F.automorphicNotionsComparison_holds CurveWithPrescribedPoles.existsCurveWithJPoles_holds
    CurveIrreducibleBig.eBig eNz_holds ellipticPurityWeightOne_holds
    (CurveWithPrescribedPoles.ellipticCrystallineOverP_holds CrystallinePotDiagonalizableInputs.goodReductionCrystalline_holds EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.L.existenceProperty CurveIrreducibleBig.eBig jd0 jointDensityByDimension_holds) CurveIrreducibleBig.ellipticCohomologyIrreducible_holds

end DeRhamReciprocity.N
end
end
