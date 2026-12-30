import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeilCharactersSupports
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorsCommute
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace EichlerShimuraIwahori.BaseChangeSatakeParameters
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius
section bc
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction AutomorphicTensorProduct UnitaryTraceFormula.RamifiedTwistIsobaric
theorem baseChange_satake_pow_cyclic (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (s σ η)
    (C : CycExt k k' 2 s σ η) (N : ℕ) (P : Cusp k (Fin N)) (hN : 0 < N) (rc : P.IsRegularAlgebraicConjSelfDual)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ (∀ a, P.Wt a → P'.Wt fun φ => a (φ.comp (incl C.le))) ∧
      (∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
      (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w)) ∧
      BaseChangeAndInduction.IsExactAtSplitPlaces C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN} := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have ex : BaseChangeAndInduction.IsExactAtSplitPlaces C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} :=
    CMBaseChange.exact_baseChange_of_restriction hy O.op4.op3.recT fun _ _ m => TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X m
  refine ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩,
    fun b hb => UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' hb, fun w sw => ?_, ex⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
theorem baseChange_satake_pow {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {R T : Finset ℕ}
    {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R T X e k' m δ η) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (hRA : Pi.IsRegularAlgebraicConjSelfDual) (hT : ∀ l ∈ T, l.Prime)
    (hcov : ∀ w : AdelicSymplecticBasics.Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin N)), Pi'.IsRegularAlgebraicConjSelfDual ∧ (∀ a, Pi.Wt a → Pi'.Wt fun φ => a (φ.comp (incl h))) ∧
      (∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph →
      (Pi'.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi'.loc w) = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w)) ∧
      BaseChangeAndInduction.IsExactAtSplitPlaces h {AutomorphicTensorProduct.cf Pi hN} {AutomorphicTensorProduct.cf Pi' hN} := by
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have hv : (Pi.loc v).Sph := by
    by_contra hv
    obtain ⟨l, hl, hlv⟩ := hcov v hv
    have hlm : l ≠ m := fun h => q.pr.2 (h ▸ hl)
    have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) q.pr.1).2 hlm
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
    have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
      have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
      rw [← h2]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨P', h1, h0, h2, h3⟩ := baseChange_satake_pow_cyclic k k' s σ η C N Pi hN hRA ⟨v, hv, x, hx, hne⟩
  exact ⟨C.le, P', h1, h0, h2, h3⟩
end bc
end EichlerShimuraIwahori.BaseChangeSatakeParameters
end
end
section
open scoped NumberField Classical
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriBaseChangeSplitPlace
open EichlerShimuraIwahori.IwahoriOperatorsJacquetModule EichlerShimuraIwahori.CuspidalSupportIwahoriEigenvector EichlerShimuraIwahori.RefinementMultisetUniqueness

theorem exists_cuspidalSupport_chars_of_iwahoriEigenvector {E : CharactersWithLocalConditions.Fld} [NumberField E] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)} {N : ℕ}
    {ρ : Rp (GLv (Fin N) w)} (g : ρ.Good) {α : Fin N → ℂ} (h : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) :
    ∃ ξ : Fin N → BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV E w), LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV E w) ρ) =
      Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) ∧ (∀ i, (ξ i (SymplecticTransfer.unif w) : ℂ) = α i) ∧
      ∀ i (t : (WeilDeligneTheory.ptV E w).Kˣ), Valued.v (t : (WeilDeligneTheory.ptV E w).K) = 1 → (ξ i t : ℂ) = 1 := by
  obtain ⟨hα, y, y0, hy, hev⟩ := h
  exact cuspidalSupport_of_iwahori_refinement ρ g hα y y0 (fix_of hy) fun j _ => hev _ (antitone_fundamentalCoweight₂ N j)

variable {k k' : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
  {e : (WeilDeligneTheory.ptV k v).K ≃+* (WeilDeligneTheory.ptV k' w).K}

theorem val_symm (he : BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) v w e) (x : (WeilDeligneTheory.ptV k' w).K) : Valued.v (e.symm x) = Valued.v x := by
  have := BaseChangeAndInduction.valuation_isSplitCompletionIso he (e.symm x)
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

def transportedCharacter (e : (WeilDeligneTheory.ptV k v).K ≃+* (WeilDeligneTheory.ptV k' w).K) (ξ : BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV k v)) : BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV k' w) :=
  ξ.comp (Units.map e.symm.toRingHom.toMonoidHom)

theorem tr_unr (he : BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) v w e) {ξ : BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV k v)}
    (hu : ∀ t : (WeilDeligneTheory.ptV k v).Kˣ, Valued.v (t : (WeilDeligneTheory.ptV k v).K) = 1 → (ξ t : ℂ) = 1)
    (t : (WeilDeligneTheory.ptV k' w).Kˣ) (ht : Valued.v (t : (WeilDeligneTheory.ptV k' w).K) = 1) : transportedCharacter e ξ t = 1 := by
  refine Units.ext (hu _ ?_)
  show Valued.v (e.symm (t : (WeilDeligneTheory.ptV k' w).K)) = 1
  rw [val_symm he, ht]

theorem tr_unif (he : BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) v w e) {ξ : BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV k v)}
    (hu : ∀ t : (WeilDeligneTheory.ptV k v).Kˣ, Valued.v (t : (WeilDeligneTheory.ptV k v).K) = 1 → (ξ t : ℂ) = 1) :
    (transportedCharacter e ξ (SymplecticTransfer.unif w) : ℂ) = ξ (SymplecticTransfer.unif v) := by
  set a : (WeilDeligneTheory.ptV k v).Kˣ := Units.map e.symm.toRingHom.toMonoidHom (SymplecticTransfer.unif w)
  have va : Valued.v (a : (WeilDeligneTheory.ptV k v).K) = WithZero.exp (-1 : ℤ) :=
    (val_symm he (Units.val (SymplecticTransfer.unif w))).trans (isUniformiser_chosen_uniformiser (w := w))
  set b : (WeilDeligneTheory.ptV k v).Kˣ := SymplecticTransfer.unif v with hb
  have vb : Valued.v (b : (WeilDeligneTheory.ptV k v).K) = WithZero.exp (-1 : ℤ) := isUniformiser_chosen_uniformiser (w := v)
  have vu : Valued.v ((a * b⁻¹ : (WeilDeligneTheory.ptV k v).Kˣ) : (WeilDeligneTheory.ptV k v).K) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, va, vb, mul_inv_cancel₀ (by simp)]
  have h1 := hu _ vu
  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at h1
  have h2 : ((ξ b : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  exact (mul_inv_eq_one₀ h2).1 h1

theorem hasIwahoriEigenvector_split_baseChange (hL : NonPolarizableAndCovers.IwahoriRefinements) {N : ℕ} (hN : 0 < N) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (P' : AutomorphicRepresentationsGL.Cusp k' (Fin N))
    (ex : BaseChangeAndInduction.IsExactAtSplitPlaces h {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN}) (he : BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) v w e) {α : Fin N → ℂ}
    (hα : NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc v) α) : ∃ α', NonPolarizableAndCovers.HasIwahoriEigenvector (P'.loc w) α' ∧ EichlerShimuraIwahori.ms α' = EichlerShimuraIwahori.ms α := by
  obtain ⟨g, -⟩ := BaseChangeAndInduction.Main.glob k N P v hN
  obtain ⟨g', G', -⟩ := BaseChangeAndInduction.Main.glob k' N P' w hN
  obtain ⟨ξ, s, hv, hu⟩ := exists_cuspidalSupport_chars_of_iwahoriEigenvector g hα
  have e1 := ex v w e he
  have s' : LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k' w) (P'.loc w)) =
      Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (transportedCharacter e (ξ i))) := by
    have a1 : AutomorphicTensorProduct.isobaricSupport {AutomorphicTensorProduct.cf P' hN} w = LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k' w) (P'.loc w)) := by simp [AutomorphicTensorProduct.isobaricSupport]
    have a2 : AutomorphicTensorProduct.isobaricSupport {AutomorphicTensorProduct.cf P hN} v = LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k v) (P.loc v)) := by simp [AutomorphicTensorProduct.isobaricSupport]
    rw [← a1, e1, a2, s, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => AutomorphicTensorProduct.InducedTypeExistence.pull_character _ _
  have fix : AutomorphicRepresentationsGL.Fixes (P'.loc w) (AutomorphicRepresentationsGL.Iw w N) := (AutomorphicTensorProduct.iwc k' w N (P'.loc w) hN g' G').2 fun a ha => by
    rw [s'] at ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨z, hz⟩ := BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.2 fun t ht => tr_unr he (hu i) t (WeilDeligneTheory.F.mem_completionUnits_iff_valued.1 ht)
    exact ⟨z, by rw [hz]⟩
  obtain ⟨α', hα'⟩ := (hL k' w N (P'.loc w) hN g').1 fix
  obtain ⟨ξ', s'', hv', -⟩ := exists_cuspidalSupport_chars_of_iwahoriEigenvector g' hα'
  exact ⟨α', hα', refinementMultiset_eq_of_characters_eq (s''.symm.trans s') hv' fun i => (tr_unif he (hu i)).trans (hv i)⟩

end EichlerShimuraIwahori.IwahoriBaseChangeSplitPlace
end
end
