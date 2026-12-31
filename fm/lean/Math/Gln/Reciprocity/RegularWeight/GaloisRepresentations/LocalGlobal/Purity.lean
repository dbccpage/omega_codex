import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.FullCompatibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.NegativeDegreeTraces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PotentiallyCrystalline.FiniteHodgeTateWeights
open scoped NumberField Classical Polynomial
open Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.FullCompatibilityAwayFromP

def AttachedGivesMatchedMember : Prop := RegularReciprocity.LocalGlobal₂.AllG fun l m _ ι π r P hP =>
  ∃ (π0 : W0.C π.k) (w : ℤ), W0.Alg ({π0} : W0.I π.k) w ∧ W0.FrobeniusSatakeMatch ι ({π0} : W0.I π.k) w (gen r)

theorem fontaineMazur_irreducible_of_L4 (hA : W0.AutomorphyComparison) {k : RegularReciprocity.St.Kind} (h4 : St.FontaineMazurIrreducible k) : W0.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => St.Irr F ρ := by
  intro p n _ F ι μ ρ hF hn hreg hirr
  obtain ⟨_, hc⟩ := hF
  exact (hA p n F ι μ ρ hc hn).2 (h4 p n F ι μ ρ hc hn hreg hirr)

theorem attachedWeightsPure_of_pureHodgeTateWeights (hA : W0.AutomorphyComparison) (hI : ∀ k, W0.IrrOf k) (hP : ∀ k, GeometricSummands k) (hM : AttachedGivesMatchedMember) (k : RegularReciprocity.St.Kind) (h4 : St.FontaineMazurIrreducible k) (hpu : St.PureHodgeTateWeights k) :
    AttachedWeightsPure k := by
  intro l m _ ι π r P hP' hm hn hra hat hl μ hreg
  obtain ⟨π0, w, halg, hmt⟩ := hM l m ι π r P hP' hm hn hra hat hl
  have hss : St.IsSemisimpleOver π.k (gen r) := fun V hV => hat.2 V hV
  have hirr := (hI k (hP k) (fontaineMazur_irreducible_of_L4 hA h4) l π.k ι π0 w m μ (gen r) hn halg hss hreg hmt).1
  obtain ⟨_, hc⟩ := hn
  obtain ⟨w', hw'⟩ := hpu l m π.k ι μ (gen r) hc hm hreg hirr
  exact ⟨w', fun j j' h => hw' j j' fun x => h x⟩


theorem match_ofUnitaryCuspForm (hE : BaseChangeMemberGaloisRep.ExUnit) (hI : BaseChangeMemberGaloisRep.InfTw) (hH : BaseChangeMemberGaloisRep.UnitaryTwistExponentHalfIntegral) {l m : ℕ} [Fact l.Prime]
    (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (hm : 0 < m) (hn : Nice π.k) (hra : π.π.IsRegularAlgebraic)
    (hat : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r) :
    ∃ (U : AutomorphicRepresentationsGL.Cusp π.k (Fin m)) (hU : U.Unitary) (m' : ℤ), W0.Alg ({ofUnitaryCuspForm U hm hU} : W0.I π.k) ((m : ℤ) - 1 - m') ∧
      W0.Reg ({ofUnitaryCuspForm U hm hU} : W0.I π.k) ∧ W0.FrobeniusSatakeMatch ι ({ofUnitaryCuspForm U hm hU} : W0.I π.k) ((m : ℤ) - 1 - m') (gen r) := by
  obtain ⟨_, hK⟩ := hn
  obtain ⟨x, U, hU, e⟩ := hE π.k m π.π hm
  rw [e] at hra
  obtain ⟨m', hm'⟩ := hH π.k m U x hK hm hU hra
  have hw : (x : ℂ) = (m' : ℂ) / 2 := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hm'
    push_cast at this
    linear_combination this / 2
  obtain ⟨a, ha⟩ := hra
  refine ⟨U, hU, m', ?_, ?_, ?_⟩
  · intro j z hz
    rw [BaseChangeMemberGaloisRep.inf_one] at hz
    have h2 : z + (x : ℂ) ∈ (U.twAbs x).inf (j.comp (algebraMap π.k DworkFamily.St.Qb)) := by
      rw [hI]; exact Multiset.mem_map_of_mem _ hz
    rw [(ha _).2] at h2
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h2
    refine ⟨a (j.comp (algebraMap π.k DworkFamily.St.Qb)) i + m - 1 - (i : ℕ), ?_⟩
    rw [AutomorphicRepresentationsGL.rhoB] at hi
    push_cast
    linear_combination -hi - hw
  · intro j
    rw [BaseChangeMemberGaloisRep.inf_one]
    have h3 := (ha (j.comp (algebraMap π.k DworkFamily.St.Qb))).2
    rw [hI] at h3
    exact Multiset.Nodup.of_map (· + (x : ℂ)) (h3 ▸ BaseChangeMemberGaloisRep.nodup_wt a _ (ha _).1)
  · obtain ⟨-, B, hB⟩ := hat.1
    refine ⟨B, fun P' hP' o f hf => ?_⟩
    obtain ⟨hs, -, hfr⟩ := hB P' hP' o
    have h1 := hfr f hf
    rw [e] at h1 hs
    rw [NormFunctor.AbsoluteValueTwist.hp_tw hm hU hm' _ hP' (NormFunctor.AbsoluteValueTwist.spherical_of_twist_abs hs)] at h1
    rw [BaseChangeMemberGaloisRep.sat_one U hm hU P' hP']
    have h2 : (gen r f⁻¹).val.charpoly = ((gen r f⁻¹).val.charpoly.map ι.toRingHom).map ι.symm.toRingHom := by
      rw [Polynomial.map_map]
      have hid : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext z; simp
      rw [hid, Polynomial.map_id]
    rw [h2, h1, AutomorphyLifting.E.hp]
    have hpos : (0 : ℝ) < (DworkFamily.St.qN π.k P' : ℝ) := by
      have := SymplecticTransfer.residueCard_pos₃ (WeilDeligneTheory.ptP π.k inferInstance P' hP').v
      rwa [NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast] at this
    have hq : (GaloisComparison.qq π.k P' : ℂ) = ((DworkFamily.St.qN π.k P' : ℝ) : ℂ) := by
      have := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := π.k) P' hP'
      push_cast; rfl
    have he : (((AutomorphyLifting.E.hf m - m' : ℤ)) : ℤ) = (m : ℤ) - 1 - m' := by
      rw [AutomorphyLifting.E.hf]; omega
    congr 2
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [hq, RegularAlgebraicPatching.cpow_half_int_eq_sqrt_zpow hpos, he]

theorem attachedGivesMatchedMember_of_exUnit_infTw (hE : BaseChangeMemberGaloisRep.ExUnit) (hI : BaseChangeMemberGaloisRep.InfTw) (hH : BaseChangeMemberGaloisRep.UnitaryTwistExponentHalfIntegral) : AttachedGivesMatchedMember := by
  intro l m _ ι π r P hP hm hn hra hat hl
  obtain ⟨U, hU, m', h1, -, h3⟩ := match_ofUnitaryCuspForm hE hI hH ι π r hm hn hra hat
  exact ⟨_, _, h1, h3⟩

end RegularReciprocity.FullCompatibilityAwayFromP
end
