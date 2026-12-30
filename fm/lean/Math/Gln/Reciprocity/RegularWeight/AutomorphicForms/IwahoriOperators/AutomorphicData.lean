import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.NeatLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.PrincipalSeries
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.JacquetModule

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

namespace FramedDeformation.AutomorphicDataAtIwahoriPlace
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.AtNAut

set_option maxHeartbeats 1000000 in
theorem autExW_asm (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hA : AutomorphyLifting.X.AutOfW) (hLv : FramedDeformation.DefiniteSystemInputs.AutLvl) (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank)
    (hSph : FramedDeformation.AtSSt.SphericalHeckeConstituentsPosRank) (hJ : TameTaylorWilesSystems.T.Jac) (hL : TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hG : BaseChangeAndInduction.Glob)
    (hLc : FramedDeformation.IwahoriLocalChoice.T.LocalChoiceIwahoriPlaces) (hFw : FramedDeformation.IwahoriPlaceInputs.T.IwahoriPlaceFactor₂) (hSd : FramedDeformation.IwahoriPlaceInputs.T.IwahoriJointEigenformExists) (hIn : FramedDeformation.IwahoriPlaceInputs.T.IwahoriEigenvaluesIntegral) :
    FramedDeformation.IwahoriPlaceData.T.AutExW := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ C hES hR hP0 hOv hUn hIw hφ hrc hCA hCI
  have h1m : 1 < m := hR.seed.one
  have hBf : AutomorphyLifting.IsDefiniteUnitaryBaseField l m K := hR.seed.bf
  have hwok : TameTaylorWilesSystems.IsDominantConjSelfDualWeight wt := FramedDeformation.DefiniteSystemInputs.conjSelfDualWeightDominant_holds m K π wt hR.seed.conjSelfDual₂ hR.seed.wt
  obtain ⟨𝒢, hn, hρ, hud⟩ := hU l m K ι h1m hBf
  obtain ⟨𝒟⟩ := hud wt hwok
  obtain ⟨E₁, hfd1, hint⟩ := 𝒟.int
  obtain ⟨E₂, hfd2, hu⟩ := hIn l m K ι wt π r B₀ U₀ w P₀ ϖ u hR hP0 hOv hUn hIw
  haveI := hfd1
  haveI := hfd2
  refine ⟨E₁ ⊔ E₂, inferInstance, fun E D hE hF h hOk polarization_condition hRc hOut => ?_⟩
  rcases D with ⟨pol, F, L', T, c, a0, R0, R₀, ρ, J0⟩
  change L' = K at h
  change F = PolarisedDeformation.kp K at hF
  subst h
  subst hF
  have hm0 : 0 < m := by omega
  have hlvl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → FramedDeformation.Lvl False π P := hR.seed.lvl
  have hsph : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp L') T P → PolarisedDeformation.Sph π P := fun P hP ho =>
    (hR.off P hP ((hOut P hP).1 ho)).1
  obtain ⟨hP0m, hyp242, hP0l, -⟩ := hR.iwahoriPlaces P₀ hP0
  have hnout0 : ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp L') T P₀ := fun ho => hyp242 ((hOut P₀ hP0m).1 ho)
  obtain ⟨Pd, hPdm, hPdoff, hPdU, hPdl⟩ := hR.deep
  have hdeep : ∃ P : Ideal Zb, P.IsMaximal ∧ ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp L') T P ∧ (l : Zb) ∉ P ∧ P ∉ U₀ :=
    ⟨Pd, hPdm, fun ho => hPdoff ((hOut Pd hPdm).1 ho), hPdl, hPdU⟩
  have hU0 : ∀ P ∈ U₀, P.IsMaximal ∧ ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp L') T P ∧ (l : Zb) ∉ P ∧ PolarisedDeformation.HasIwahoriFixedVector π P := fun P hP => by
    obtain ⟨hPm, hPoff, hPl, hPi⟩ := hR.iwahoriPlaces P hP
    exact ⟨hPm, fun ho => hPoff ((hOut P hPm).1 ho), hPl, hPi⟩
  have hiwy : TameTaylorWilesSystems.Iso (π.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 ≠ ⊥ := by
    obtain ⟨y, hy, y0, -⟩ := hIw
    intro hb
    rw [hb] at hy
    exact y0 ((Submodule.mem_bot _).1 hy)
  let m₁ : TameTaylorWilesSystems.Pl L' → ℕ := fun w₀ =>
    if hg : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') ∅ w₀ then Classical.choose (FramedDeformation.NeatCongruenceLevelShrinking.exists_congruenceLevel_stabiliser_trivial 𝒢 w₀ hg) else 0
  obtain ⟨Q, J, hQuotientSolutionExists, hadm, hopen, ⟨w₀, hw₀Q, hw₀l, m₀, hm₀, hJ₀, hJ₁'⟩, hJl, hfix, hsphQ, hwQ, hJw, hJU, hcov⟩ :=
    hLc l m L' T π w P₀ U₀ m₁ hBf hOk.cm hOk.reps hOk.split hOk.ell hlvl hsph hU0 hR.inv hdeep hOv hP0
  have hQgd : ∀ w ∈ Q, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') ∅ w := fun w hw => (hadm.1 w hw).1
  have hyp454 := Classical.choose_spec (FramedDeformation.NeatCongruenceLevelShrinking.exists_congruenceLevel_stabiliser_trivial 𝒢 w₀ (hQgd w₀ hw₀Q))
  have hJ₁ : J w₀ ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin m) (Classical.choose (FramedDeformation.NeatCongruenceLevelShrinking.exists_congruenceLevel_stabiliser_trivial 𝒢 w₀ (hQgd w₀ hw₀Q))) := by
    simpa only [m₁, dif_pos (hQgd w₀ hw₀Q)] using hJ₁'
  have hsmall := FramedDeformation.SymmetricPairingHomomorphism.smallQ l m L' 𝒢 E Q J hQgd hopen w₀ hw₀Q hw₀l m₀ hm₀ hJ₀
  have hξE : ∀ g ∈ 𝒢.U, ∀ i j, 𝒟.ξ g i j ∈ OE E := fun g hg i j =>
    integerRing_mono₃ (le_sup_left.trans hE) (hint g hg i j)
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by rw [hρ g]; exact one_apply_mem_integerRing E i j
  obtain ⟨D', hi, hp, hη⟩ := hA l m L' ι T 𝒢 wt 𝒟 Q J E h1m hBf.fd
    (fun P hP ho => ⟨hOk.ell P hP ho, hQuotientSolutionExists P hP ho⟩) hOk.reps.1 hOk.fd hρE hξE hsmall hQgd
  obtain ⟨τ, 𝒜, e, hτ, he⟩ := hη (fun _ _ => 1) hadm
  have hτ1 : ∀ g ∈ 𝒢.U, ∀ i j, (τ g i j : Ql l) = 𝒢.τ 𝒟.ξ g i j := fun g hg i j => by simpa using hτ g hg i j
  have hG0 : ∀ w : TameTaylorWilesSystems.Pl L', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') T w → TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') ∅ w :=
    fun w hw P hP => ⟨fun P' h => absurd h (Finset.notMem_empty _), (hw P hP).2⟩
  have hnl : ∀ w : TameTaylorWilesSystems.Pl L', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') T w → ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P :=
    fun w hw P hP => hOk.ell P hP.1 (hw P hP).1
  have hwl : ∀ w : TameTaylorWilesSystems.Pl L', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') T w → (l : 𝓞 L') ∉ w.asIdeal := fun w hw h => by
    obtain ⟨P', o⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
    exact hnl w hw P' o ((TameTaylorWilesSystems.ReducedTraces.natCast_mem_iff_of_over o l).2 h)
  have hHT : TameTaylorWilesSystems.S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp L') ∅ T Q := fun P hP ho =>
    ⟨fun P' h => absurd h (Finset.notMem_empty _), hOk.ell P hP ho, hQuotientSolutionExists P hP ho⟩
  have hFm : ∀ V : Subgroup 𝒢.Γ, V ≤ 𝒢.U →
      TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ V (fun g => (τ g).map ((↑) : OE E → Ql l)) = TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ V (𝒢.τ 𝒟.ξ) := fun V hV =>
    TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.Fm_eq_of_eq_on_subgroup fun g hg => by
      ext i j
      simp [Matrix.map_apply, hτ1 g (hV hg) i j]
  have hlevU : 𝒢.D.levelAtPlaces Q J ≤ 𝒢.U := inf_le_left
  let S := FramedDeformation.AtFSys.sysF 𝒟 D' hi hp hτ1 𝒜 e he hGal hSph hJ hL hG hm0 hBf.fd hadm hHT hG0 hnl
  obtain ⟨fpi, fcm, fpU, fiU, fpo⟩ := hFw l m L' 𝒢 Q J w hadm hwQ hJw
  have hwl0 : (l : 𝓞 L') ∉ w.asIdeal := fun h => hP0l ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hOv l).2 h)
  have hgdw : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') ∅ w := hQgd w hwQ
  have hactv : ∀ v, ∀ hgv : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') ∅ v, (l : 𝓞 L') ∉ v.asIdeal → ∀ h,
      𝒢.D.act 𝒟.ξ v h = D'.tr v (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h := fun v hgv hvl h => by
    rw [FramedDeformation.AtFSys.tr_eq D' 𝒢.D hi]
    exact AutomorphyLifting.X.AutomorphicFormAnyWeight.act_tr 𝒢.D 𝒟.ξ v h (𝒟.ξ1 v hgv hvl h)
  have hact : ∀ h, 𝒢.D.act 𝒟.ξ w h = D'.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h := hactv w hgdw hwl0
  have hIn0 := FramedDeformation.DefiniteSystemInputs.sphericalAtInertPlaces_holds l m L' T wt π hBf hOk.reps hOk.split hR.seed.conjSelfDual₂ hR.seed.wt hsph
  obtain ⟨x₀, hgd₀, hπ₀⟩ := 𝒟.desc π hIn0
  obtain ⟨f₀, hf₀, hf₀0, hf₀u⟩ := hSd l m L' ι wt 𝒢 𝒟 x₀ Q J w ϖ u (fun g => (τ g).map ((↑) : OE E → Ql l))
    (fun g hg => Matrix.ext fun i j => hτ1 g hg i j) hgd₀ hadm hwQ hJw hwl0 hUn
    (by rw [hπ₀]; exact fun w hw => hfix ι w hw) (by rw [hπ₀]; exact hsphQ) (by rw [hπ₀]; exact hIw)
  have hIrrR' := FramedDeformation.DefiniteSystemInputs.irrSpan_holds l m L' (fun g => (R0 g).toBlocks₁₁.map ((↑) : OE E → Ql l)) r
    hOk.irr hRc
  have hatt₀ : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf m) (𝒟.r x₀) := hπ₀ ▸ 𝒟.att x₀ hgd₀
  have hiso := (((AutomorphyLifting.E.at' l m L' ι π (AutomorphyLifting.E.hf m) r).2 hm0 hR.seed.conjSelfDual₂.1 hR.seed.attachedInitial).2.2.2.1
    (𝒟.r x₀) hatt₀).2.1 hIrrR'
  show IwahoriSelfPatching.EichlerShimuraAllForms l m L' ι ∧ _
  refine ⟨hES, ⟨{
    Γ := 𝒢.Γ,
    Δ := 𝒢.Δ,
    U := 𝒢.D.levelAtPlaces Q J,
    Fc := D',
    ι₀ := Fin 𝒢.n × Fin 𝒟.d,
    τ := τ,
    A := S,
    seed := ⟨e.symm x₀, ?_, ?_⟩,
    aut := ?_,
    cnd := ?_,
    ss := ?_,
    neat := ?_,
    uni := FramedDeformation.DefiniteSystemInputs.uniEx_holds L' }, ?_⟩⟩
  · change 𝒜.V (e.symm x₀) ⊓ _ ≠ ⊥
    rw [(he _).1, e.apply_symm_apply]
    intro hb
    have h0 := hf₀
    rw [hb] at h0
    exact hf₀0 ((Submodule.mem_bot _).1 h0)
  · change AutomorphyLiftingStatement.Iso (Gal L') (gen r) (gen (𝒜.r (e.symm x₀)))
    rw [(he _).2, e.apply_symm_apply]
    exact hiso
  · intro x hirr hne
    change AutomorphyLiftingStatement.Irr (Gal L') (gen (𝒜.r x)) at hirr
    change 𝒜.V x ⊓ _ ≠ ⊥ at hne
    show ∃ π : Cusp L' (Fin m), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf m) (𝒜.r x) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → FramedDeformation.Lvl False π P
    rw [(he x).2] at hirr ⊢
    have hgd := 𝒟.up (e x) hirr
    have hne' : 𝒟.V (e x) ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J ⊓ ⨅ w ∈ (∅ : Finset (TameTaylorWilesSystems.Pl L')),
        ((fun _ => ⊤ : ∀ w : TameTaylorWilesSystems.Pl L', Subgroup (TameTaylorWilesSystems.Gv w m)) w).comap (𝒢.D.p w)) (𝒢.τ 𝒟.ξ) ≠ ⊥ := by
      simp only [Finset.notMem_empty, iInf_false, iInf_top, inf_top_eq]
      rw [← hFm _ hlevU, ← (he x).1]
      exact hne
    exact ⟨𝒟.π (e x), (𝒟.mem _ hgd).conjSelfDual₂, (𝒟.mem _ hgd).wt, 𝒟.att _ hgd,
      hLv l m L' ι wt 𝒢 𝒟 False Q ∅ J (fun _ => ⊤) (e x) h1m hBf hn hρ hadm (fun w hw hl => by rw [if_neg not_false]; exact hJl w hw hl)
        (fun w hw => absurd hw (Finset.notMem_empty _)) hgd hne'⟩
  · intro x Q' J' hQ' hirr hne P hP hlP
    change AutomorphyLiftingStatement.Irr (Gal L') (gen (𝒜.r x)) at hirr
    change 𝒜.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J ⊓ ⨅ w ∈ Q', (J' w).comap (D'.p w)) _ ≠ ⊥ at hne
    change C L' P (𝒜.r x)
    rw [(he x).2] at hirr ⊢
    have hgd := 𝒟.up (e x) hirr
    have hQ'' : ∀ w ∈ Q', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') ∅ w ∧ (l : 𝓞 L') ∉ w.asIdeal ∧ ∀ w' ∈ Q, TameTaylorWilesSystems.Apart (PolarisedDeformation.kp L') w w' :=
      fun w hw => ⟨hG0 w (hQ' w hw), hwl w (hQ' w hw), fun w' hw' => TameTaylorWilesSystems.S1.apart_Q hHT (hQ' w hw) hw'⟩
    have hne' : 𝒟.V (e x) ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J ⊓ ⨅ w ∈ Q', (J' w).comap (𝒢.D.p w)) (𝒢.τ 𝒟.ξ) ≠ ⊥ := by
      rw [← hp, ← hFm _ (inf_le_left.trans hlevU), ← (he x).1]
      exact hne
    have hlv := hLv l m L' ι wt 𝒢 𝒟 False Q Q' J J' (e x) h1m hBf hn hρ hadm (fun w hw hl => by rw [if_neg not_false]; exact hJl w hw hl) hQ'' hgd hne'
    have hwt' : (𝒟.π (e x)).Wt (fun φ => wt (φ.comp (IntermediateField.inclusion (le_refl L')).toRingHom)) := by
      simpa only [comp_incl] using (𝒟.mem _ hgd).wt
    exact hCA L' (le_refl L') (𝒟.π (e x)) (𝒟.r (e x)) Relation.ReflTransGen.refl (𝒟.mem _ hgd).conjSelfDual₂ hwt'
      (𝒟.att _ hgd) hirr hlv P hP hlP
  · intro x
    change AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L') (gen (𝒜.r x))
    rw [(he x).2]
    exact 𝒟.ss _
  · intro x
    refine eq_bot_iff.2 fun g hg => (Subgroup.mem_bot).2 ?_
    obtain ⟨hgU, hgx⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨hgU', hgQ⟩ := (TameTaylorWilesSystems.UnitaryFormTowers.mem_levelAtPlaces 𝒢.D Q J g).1 hgU
    exact hyp454 x g hgU' (hJ₁ (hgQ w₀ hw₀Q)) hgx
  · refine ⟨hUn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨P₀, hP0, hOv, hφ, hrc⟩, ?_, ?_, ?_, hφ.2⟩
    · intro h
      show D'.p w (D'.i w h) = h
      rw [hi, hp]; exact fpi h
    · intro g h hg
      show Commute g (D'.i w h)
      rw [hi]
      exact fcm g h (by rw [← hp]; exact hg)
    · intro g hg
      show D'.p w g ∈ _
      rw [hp]; exact fpU g hg
    · intro h hh
      show D'.i w h ∈ 𝒢.D.levelAtPlaces Q J
      rw [hi]; exact fiU h hh
    · intro w' hgd'
      have := fpo w' (hG0 w' hgd') (TameTaylorWilesSystems.S1.apart_Q hHT hgd' hwQ)
      show (∀ h, D'.p w' (D'.i w h) = 1) ∧ ∀ h, D'.p w (D'.i w' h) = 1
      rw [hi, hp]; exact this
    · intro x h f hf
      have hf' : f ∈ 𝒟.V (e x) := by rw [← (he x).1]; exact hf
      have h2 : 𝒢.D.act 𝒟.ξ w h f ∈ 𝒟.V (e x) := 𝒟.stab (e x) w hgdw h f hf'
      rw [hact, ← (he x).1] at h2
      exact h2
    · intro x hirr
      change AutomorphyLiftingStatement.Irr (Gal L') (gen (𝒜.r x)) at hirr
      rw [(he x).2] at hirr
      have hgd := 𝒟.up (e x) hirr
      have := 𝒟.loc (e x) w hgd hgdw
      simp only [hact] at this
      show 𝒜.V x ≤ Submodule.span (Ql l) {f | ∃ ψ : ((𝒟.π (e x)).loc w).Y →ₛₗ[ι.symm.toRingHom]
        (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l), (∀ y, ψ y ∈ 𝒜.V x) ∧
        (∀ h y, ψ (((𝒟.π (e x)).loc w).π h y) = D'.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h (ψ y)) ∧ ∃ y, f = ψ y}
      rw [(he x).1]
      exact this
    · intro g hg h hh
      show τ (g * D'.i w h) = τ g
      rw [hi]
      have hg' : g ∈ 𝒢.U := hlevU hg
      have hh' : 𝒢.D.i w h ∈ 𝒢.U := hlevU (fiU h hh)
      ext i j
      rw [hτ1 _ (mul_mem hg' hh') i j, hτ1 g hg' i j]
      simp only [TameTaylorWilesSystems.DefiniteUnitaryGroupDatum.τ, 𝒢.inv w hgdw g h, map_mul, 𝒟.ξ1 w hgdw hwl0 h, mul_one]
    · intro t ht h hc
      show τ ((D'.i w h)⁻¹ * t * D'.i w h) = τ t
      rw [hi]
      have hc' : (𝒢.D.i w h)⁻¹ * t * 𝒢.D.i w h ∈ 𝒢.U := hlevU (by rw [← hi]; exact hc)
      ext i j
      rw [hτ1 _ hc' i j, hτ1 t (hlevU ht) i j, show (𝒢.D.i w h)⁻¹ = 𝒢.D.i w h⁻¹ from (map_inv _ h).symm]
      simp only [TameTaylorWilesSystems.DefiniteUnitaryGroupDatum.τ, hρ, map_mul, 𝒟.ξ1 w hgdw hwl0, mul_one, one_mul]
    · intro P hP
      obtain ⟨hPm, hPoff, hPl, -⟩ := hR.iwahoriPlaces P hP
      exact ⟨hR.spl P hPm hPoff, hPl⟩
    · intro P hP
      obtain ⟨v, hvQ, P', hP'U, hOv', g, hg, hgP⟩ := hcov P hP
      obtain ⟨vpi, vcm, vpU, viU, vpo⟩ := hFw l m L' 𝒢 Q J v hadm hvQ (hJU v hvQ P' hP'U hOv')
      have hgdv : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') ∅ v := hQgd v hvQ
      have hvl : (l : 𝓞 L') ∉ v.asIdeal := fun h => (hU0 P' hP'U).2.2.1 ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hOv' l).2 h)
      refine ⟨v, P', SymplecticTransfer.unif v, hP'U, hOv', ⟨g, hg, hgP⟩, EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.isUniformiser_chosen_uniformiser, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro h
        show D'.p v (D'.i v h) = h
        rw [hi, hp]; exact vpi h
      · intro g' h hg'
        show Commute g' (D'.i v h)
        rw [hi]
        exact vcm g' h (by rw [← hp]; exact hg')
      · intro g' hg'
        show D'.p v g' ∈ _
        rw [hp]; exact vpU g' hg'
      · intro h hh
        show D'.i v h ∈ 𝒢.D.levelAtPlaces Q J
        rw [hi]; exact viU h hh
      · intro w' hgd'
        have := vpo w' (hG0 w' hgd') (TameTaylorWilesSystems.S1.apart_Q hHT hgd' hvQ)
        show (∀ h, D'.p w' (D'.i v h) = 1) ∧ ∀ h, D'.p v (D'.i w' h) = 1
        rw [hi, hp]; exact this
      · intro x hirr
        change AutomorphyLiftingStatement.Irr (Gal L') (gen (𝒜.r x)) at hirr
        rw [(he x).2] at hirr
        have hgd := 𝒟.up (e x) hirr
        have := 𝒟.loc (e x) v hgd hgdv
        simp only [hactv v hgdv hvl] at this
        show 𝒜.V x ≤ Submodule.span (Ql l) {f | ∃ ψ : ((𝒟.π (e x)).loc v).Y →ₛₗ[ι.symm.toRingHom]
          (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l), (∀ y, ψ y ∈ 𝒜.V x) ∧
          (∀ h y, ψ (((𝒟.π (e x)).loc v).π h y) = D'.tr v (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h (ψ y)) ∧ ∃ y, f = ψ y}
        rw [(he x).1]
        exact this
      · intro g hg h hh
        show τ (g * D'.i v h) = τ g
        rw [hi]
        have hg' : g ∈ 𝒢.U := hlevU hg
        have hh' : 𝒢.D.i v h ∈ 𝒢.U := hlevU (viU h hh)
        ext i j
        rw [hτ1 _ (mul_mem hg' hh') i j, hτ1 g hg' i j]
        simp only [TameTaylorWilesSystems.DefiniteUnitaryGroupDatum.τ, 𝒢.inv v hgdv g h, map_mul, 𝒟.ξ1 v hgdv hvl h, mul_one]
    · refine ⟨e.symm x₀, f₀, ⟨?_, hf₀.2⟩, hf₀0, ?_, fun j hj => ?_⟩
      · show f₀ ∈ 𝒜.V (e.symm x₀)
        rw [(he _).1, e.apply_symm_apply]; exact hf₀.1
      · change AutomorphyLiftingStatement.Iso (Gal L') (gen r) (gen (𝒜.r (e.symm x₀)))
        rw [(he _).2, e.apply_symm_apply]
        exact hiso
      · simp only [iwahoriOperatorU, if_pos hj, gam]
        show TameTaylorWilesSystems.hk _ _ _ (D'.i w _) f₀ = _
        rw [hi]
        exact hf₀u j hj
    · intro j hj
      exact integerRing_mono₃ (le_sup_right.trans hE) (hu j hj)

end FramedDeformation.AutomorphicDataAtIwahoriPlace
