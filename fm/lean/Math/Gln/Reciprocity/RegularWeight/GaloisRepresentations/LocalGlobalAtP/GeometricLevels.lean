import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Levels
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.CompatibilityFromGenericity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.MonodromyTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Statements02
section
open scoped NumberField Polynomial Classical Pointwise
open NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.FullCompatibilityAwayFromP
open RegularReciprocity.SphericalLocalCompatibility
open DworkFamily.St
open AdelicSymplecticBasics (Pl)

theorem levOfK_of (hIso : RegularReciprocity.GeometricIsoInvariance) (hU : SphUnr) (hW : UnrFr) (hSP : SatPar) (hPT : ParTShift) (hT : RegularAlgebraicPatching.TwAbsF)
    (hRA : RegularAlgebraicPatching.TwistRegularAlgebraic) (hDn : W0.LDown) (hUp : W0.LUp) (hLat : LatSt) (hAt : AttachedLatticeTwist) (hUR : UnrRev) (hUS : UnrSph)
    (hSI : SphInv) : RegularReciprocity.LocalGlobal₂.LevOfK := by
  intro k hF hL4 p n _ F _ ι μ ρ hcm hn hg hirr
  obtain ⟨φ, e, hc, hwt, hatt⟩ := hL4 p n F ι μ ρ hcm hn hg hirr
  obtain ⟨π, hrk, hs, hi⟩ := hDn F n φ hcm hn hc
  obtain ⟨φ', hc', hsat', hinf'⟩ := hUp F n π hcm hrk
  refine ⟨φ', e, hc', fun j => ?_, ?_⟩
  · have := hi (ι.toRingHom.comp j) _ (hwt j)
    have h2 := hinf' (ι.toRingHom.comp j)
    rw [this] at h2
    exact h2
  obtain ⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ := π
  change N = n at hrk
  subst hrk
  have hra := regularAlgebraic_twAbs_half hN ι μ φ e Pi hRA (fun j => (hg.reg j).1) hwt (fun j l h => hi j l h)
  have hs' : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : RamanujanSelberg.Pl F) a, v.asIdeal = P.under (𝓞 F) → RamanujanSelberg.Sat v φ a →
      (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)) = a :=
    fun P hP v a hv ha => RegularAlgebraicPatching.down_at hDn fd Pi hN hUn hs hP hv ha
  obtain ⟨r, hr, hsr, hiso⟩ := hLat p N F ρ hg.rep (semisimple_of_irreducible₇ hirr)
  have ha : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (normTwistedCuspForm Pi e) p ι r := ⟨hAt p ι F N Pi e φ ρ r hN hs' hg.unr hatt hr hiso, hsr⟩
  intro P v hP hpP hv hu
  have hk : RegularReciprocity.Nice (normTwistedCuspForm Pi e).k := ⟨inferInstance, hcm⟩
  have hgr : St.RegGeom k F μ (AutomorphyLiftingStatement.gen r) := RegularReciprocity.regGeom_iff.2
    ⟨hIso p N k F μ ρ (AutomorphyLiftingStatement.gen r) inferInstance hiso (RegularReciprocity.regGeom_iff.1 hg).1, (RegularReciprocity.regGeom_iff.1 hg).2⟩
  have w := hF p N ι (normTwistedCuspForm Pi e) r P hP hN hk hra ha hpP ⟨μ, hgr⟩
  have u1 : AutomorphyLiftingStatement.Unram F P (AutomorphyLiftingStatement.gen r) := unr_iso' hiso hu
  have u2 := hUR p N ((normTwistedCuspForm Pi e).pt P hP) ι r ha.1.1 hpP u1
  rw [w] at u2
  have s0 := hUS N (normTwistedCuspForm Pi e) P hP hN u2
  have s1 : (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)).Sph := hSI F N Pi _ _ hN s0
  have sw : W0.sph (⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ : W0.C F) P := ⟨hP, s1⟩
  refine ⟨_, hsat' P v hP hv sw, ?_⟩
  have e2 : AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)) = W0.sat (⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ : W0.C F) P := by
    have e3 : (if hQ : P.IsMaximal then AutomorphicTensorProduct.sat (Pi.loc (WeilDeligneTheory.ptP F fd P hQ).v) else 0) =
        W0.sat (⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ : W0.C F) P := rfl
    rw [dif_pos hP] at e3
    exact e3
  exact match_iso hiso (atW hU hW hSP hPT hT ι hcm hN Pi e hra r ha P hP hpP v hv _ s1 e2 w).2
end RegularReciprocity.FullCompatibilityAwayFromP
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilGroupConjugation
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)
open RegularReciprocity.WeilDeligneComparison₂ (RecIsoInvariant adicCompletionEquivOfEq transport_of_place_eq cEq_alg exists_over' riso_pull_adicCompletionEquivOfEq chP_shift nrm_add underlyingRep₂)
open AutomorphicComparison (Rp GLv)

def WeilGroupNormalInDecomposition : Prop := ∀ (x : WeilDeligneTheory.Pt) (s g : CharactersWithLocalConditions.G), s ∈ x.D → g ∈ x.W → s⁻¹ * g * s ∈ x.W
def ParameterCharClassFunction : Prop := ∀ (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) (s g : CharactersWithLocalConditions.G), s ∈ x.D → g ∈ x.W →
  WeilDeligneTheory.chP x φ (s⁻¹ * g * s) = WeilDeligneTheory.chP x φ g

variable {F : Fld} [NumberField F]

theorem model_key' (hMOD : LocalCorrespondence.MOD) (hDW : LocalCorrespondence.ModelExistsAtPoint) (hPO : AutomorphicRepresentationsGL.T.ParOps) (hRI : RecIsoInvariant) (hFl : WeilDeligneDictionary.Flat)
    {n : ℕ} (Pi : AutomorphicRepresentationsGL.Cusp F (Fin n)) (e : ℤ) {v : RamanujanSelberg.Pl F} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) a ε rc
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rc) (hI : AutomorphicRepresentationsGL.IsIsomorphicRep (underlyingRep₂ σ) (Pi.loc v)) {P : Ideal Zb} (hP : P.IsMaximal)
    (hv : v.asIdeal = P.under (𝓞 F)) :
    ∃ M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v), (∀ b : F, M.ι (b : Qb) = algebraMap (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (algebraMap F (LocalCorrespondence.lf v).K b)) ∧
      (∀ z : Zb, z ∈ P ↔ spectralNorm (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (M.ι z) < 1) ∧
      ∀ w, (M.θ w : CharactersWithLocalConditions.G) ∈ ((normTwistedCuspForm Pi e).pt P hP).W ∧
        WeilDeligneTheory.chP _ ((normTwistedCuspForm Pi e).normalizedTwistParameter P hP) (M.θ w) = LocalCorrespondence.LF.nrm ((1 - (n : ℂ) + e) / 2) w * (rc _ _ σ).tr w := by
  have hv' : ((normTwistedCuspForm Pi e).pt P hP).v = v := HeightOneSpectrum.ext hv.symm
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    hDW (LocalCorrespondence.lf v) ((normTwistedCuspForm Pi e).pt P hP) (adicCompletionEquivOfEq hv') (transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  refine ⟨⟨_, adicCompletionEquivOfEq hv', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, fun b => ?_, fun z => ind' z, fun w => ⟨(θ' w).2, ?_⟩⟩
  · rw [alg' b]
    exact congrArg _ (cEq_alg hv' b)
  · set M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v) := ⟨_, adicCompletionEquivOfEq hv', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩ with hM
    set x := (normTwistedCuspForm Pi e).pt P hP with hx
    have h1 : AutomorphicRepresentationsGL.Cusp.par x Pi = M.par (rc _ _ σ) := by
      rw [(hMOD a ε rc hL _ M).2.2 n σ]
      exact hRI x n Pi _ (riso_pull_adicCompletionEquivOfEq hv' (fun u => Pi.loc u) (underlyingRep₂ σ) hI)
    have h2 : (normTwistedCuspForm Pi e).normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (SymmetricPowerDeduction.Loc.shift ((e : ℝ) / 2) (M.par (rc _ _ σ))) := by
      have h2a := (hPO n x (Pi.twAbs (((e : ℝ) / 2 : ℝ) : ℂ))).2.2.2.1
      have h2b := (hPO n x Pi).2.2.1 ((e : ℝ) / 2)
      have : (((e : ℝ) / 2 : ℝ) : ℂ) = (e : ℂ) / 2 := by push_cast; ring
      rw [this] at h2a h2b
      exact h2a.trans (congrArg _ (h2b.trans (congrArg _ h1)))
    obtain ⟨hN, hV⟩ := hFl (LocalCorrespondence.lf v) M
    have h3 : WeilDeligneTheory.chP ((normTwistedCuspForm Pi e).pt P hP) (M.par (rc _ _ σ)) (M.θ w) = (rc _ _ σ).tr w := by
      erw [(hV n).1 (rc _ _ σ) |>.2.2.1]
      show WeilDeligneTheory.subgroupExtendByZero₃ _ _ = _
      unfold WeilDeligneTheory.subgroupExtendByZero₃
      rw [dif_pos (M.θ w).2]
      exact congrArg _ (M.θ.symm_apply_apply w)
    rw [h2, chP_shift, chP_shift, h3, ← mul_assoc, ← nrm_add, ← hN]
    congr 2
    push_cast
    ring


theorem isMaximal_and_under_of_spectralNorm (hDW : LocalCorrespondence.ModelExistsAtPoint) (hInd : WeilDeligneDictionary.Indep) {v : RamanujanSelberg.Pl F} {i : Qb →+* (LocalCorrespondence.lf v).Kb} (hov : St.Over v i)
    {P : Ideal Zb} (hP : ∀ z : Zb, z ∈ P ↔ spectralNorm (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (i z) < 1) :
    P.IsMaximal ∧ v.asIdeal = P.under (𝓞 F) := by
  obtain ⟨P0, hP0, hv⟩ := exists_over' v
  have hv' : (WeilDeligneTheory.ptP F inferInstance P0 hP0).v = v := HeightOneSpectrum.ext hv.symm
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    hDW (LocalCorrespondence.lf v) (WeilDeligneTheory.ptP F inferInstance P0 hP0) (adicCompletionEquivOfEq hv') (transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  obtain ⟨s, hs⟩ := hInd.1 _ i ι'
  have hsF : s ∈ CharactersWithLocalConditions.Gal F := by
    rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    apply ι'.injective
    rw [← hs]
    exact (hov ⟨y, hy⟩).trans ((alg' ⟨y, hy⟩).trans (congrArg _ (cEq_alg hv' _))).symm
  have hfix : ∀ a : 𝓞 F, s • (algebraMap (𝓞 F) Zb a) = algebraMap (𝓞 F) Zb a := fun a => by
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hsF _ (a : F).2
  have hunder : (s⁻¹ • P0).under (𝓞 F) = P0.under (𝓞 F) := by
    ext a
    rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff, hfix]
  have hPe : P = s⁻¹ • P0 := by
    ext z
    rw [Ideal.mem_inv_pointwise_smul_iff, hP z, Iff.comm]
    refine (ind' (s • z)).trans ?_
    rw [hs]
    rfl
  subst hPe
  refine ⟨?_, hv.trans hunder.symm⟩
  have hcm : s⁻¹ • P0 = P0.comap (MulSemiringAction.toRingHom CharactersWithLocalConditions.G Zb s) := by
    ext z
    rw [Ideal.mem_inv_pointwise_smul_iff, Ideal.mem_comap]
    rfl
  rw [hcm]
  exact Ideal.comap_isMaximal_of_surjective _ (fun y => ⟨s⁻¹ • y, smul_inv_smul s y⟩)

end RegularReciprocity.WeilGroupConjugation
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilGroupConjugation
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)
open RegularReciprocity.WeilDeligneComparison₂ (RecIsoInvariant underlyingRep₂)

variable {F : Fld} [NumberField F]

theorem wd_at (hMOD : LocalCorrespondence.MOD) (hDW : LocalCorrespondence.ModelExistsAtPoint) (hPO : AutomorphicRepresentationsGL.T.ParOps) (hRI : RecIsoInvariant) (hFl : WeilDeligneDictionary.Flat) (hInd : WeilDeligneDictionary.Indep)
    (hCW : WeilGroupNormalInDecomposition) (hCC : ParameterCharClassFunction) (hLg : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimpleAtP₂) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}
    (Pi : AutomorphicRepresentationsGL.Cusp F (Fin n)) (e : ℤ) {v : RamanujanSelberg.Pl F} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (i : Qb →+* (LocalCorrespondence.lf v).Kb)
    (ρ : DworkFamily.St.Rep p n) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (a ε rc) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rc) (hn : 0 < n) (hF : St.IsTotallyRealOrCM F)
    (hI : AutomorphicRepresentationsGL.IsIsomorphicRep (underlyingRep₂ σ) (Pi.loc v)) (hov : St.Over v i) (hiso : St.Iso F ρ (AutomorphyLiftingStatement.gen r))
    (hra : (normTwistedCuspForm Pi e).π.IsRegularAlgebraic) (hat : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (normTwistedCuspForm Pi e) p ι r) :
    St.IsWeilDeligneAtP False ι ρ i (rc _ _ σ) ((1 - (n : ℂ) + e) / 2) := by
  rintro j P ⟨hj, hPi⟩
  obtain ⟨hP, hv⟩ := isMaximal_and_under_of_spectralNorm hDW hInd hov hPi
  obtain ⟨R, N, hWD, htr⟩ := hLg p n ι (normTwistedCuspForm Pi e) r P hP j hn ⟨inferInstance, hF⟩ hra hat hj
  obtain ⟨X, hX⟩ := hiso
  refine ⟨R, N, isWeilDeligne_conj X (fun γ hγ => ?_) hWD, fun γ hγ w himg => ?_, fun h => h.elim⟩
  · show ρ (res j γ) = X⁻¹ * AutomorphyLiftingStatement.gen r (res j γ) * X
    rw [hX _ hγ.2]
    group
  · obtain ⟨M, halg, hind, hM⟩ := model_key' hMOD hDW hPO hRI hFl Pi e σ a ε rc hL hI hP hv
    obtain ⟨t, ht⟩ := hInd.1 _ i M.ι
    have htF : t ∈ CharactersWithLocalConditions.Gal F := by
      rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply M.ι.injective
      rw [← ht]
      exact (hov ⟨x, hx⟩).trans (halg ⟨x, hx⟩).symm
    have htD : t ∈ CharactersWithLocalConditions.Dec P := by
      have h1 : t⁻¹ ∈ CharactersWithLocalConditions.Dec P := by
        rw [CharactersWithLocalConditions.Dec, MulAction.mem_stabilizer_iff]
        ext z
        rw [Ideal.mem_inv_pointwise_smul_iff, hind, hPi, ht]
        rfl
      simpa using (CharactersWithLocalConditions.Dec P).inv_mem h1
    obtain ⟨hW, hch⟩ := hM w
    have hg : res j γ = t⁻¹ * (M.θ w : CharactersWithLocalConditions.G) * t := by
      have e1 : t * res j γ = (M.θ w : CharactersWithLocalConditions.G) * t := AlgEquiv.ext fun z => M.ι.injective (by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← ht, himg z, ht z, ← M.eq w (t z)])
      rw [mul_assoc, ← e1, ← mul_assoc, inv_mul_cancel, one_mul]
    have htx : t ∈ ((normTwistedCuspForm Pi e).pt P hP).D := ⟨htD, htF⟩
    have hgW : res j γ ∈ ((normTwistedCuspForm Pi e).pt P hP).W := hg ▸ hCW _ t _ htx hW
    rw [htr γ hγ hgW, hg, hCC _ _ t _ htx hW]
    exact hch

theorem localGlobalAtPImplication_of_charClassFunction (hS' : St.GaloisRepExistsAlmostEverywhere → RegularReciprocity.WeilDeligneComparison₂.Scf) (hMOD : LocalCorrespondence.MOD) (hDW : LocalCorrespondence.ModelExistsAtPoint) (hPO : AutomorphicRepresentationsGL.T.ParOps) (hRI : RecIsoInvariant)
    (hFl : WeilDeligneDictionary.Flat) (hInd : WeilDeligneDictionary.Indep) (hCW : WeilGroupNormalInDecomposition) (hCC : ParameterCharClassFunction) : RegularReciprocity.LocalGlobal₂.LocalGlobalAtPImplication := by
  intro hL3 hLg p _ F _ ι f e hF hreg hsat ρ hρ hss hatt a ε rc hIsL v σ i hloc hov hp
  obtain ⟨Pi, r, hra, hat, hiso, hr, hlink⟩ := hS' hL3 p F ι f e ρ hF hreg hsat hρ hss hatt
  exact wd_at hMOD hDW hPO hRI hFl hInd hCW hCC hLg ι Pi e σ i ρ r a ε rc hIsL f.pos hF (hlink v σ hloc) hov hiso hra hat

end RegularReciprocity.WeilGroupConjugation
end
end
