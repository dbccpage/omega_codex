import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Purity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.PatchingRepresentations
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.PotentiallySemistable
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Statements02
section
open scoped NumberField Classical Polynomial
open Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.FullCompatibilityAwayFromP

theorem regularGeometric_of (hE : BaseChangeMemberGaloisRep.ExUnit) (hI : BaseChangeMemberGaloisRep.InfTw) (hH : BaseChangeMemberGaloisRep.UnitaryTwistExponentHalfIntegral) (hB : W0.CuspFormBasicLaws) (hUp : W0.LUp) : AttachedSemisimpleRegularGeometric := by
  intro k hL3 hgeo l m _ ι π r P hP hm hn hra hat hl
  obtain ⟨U, hU, m', halg, hreg, hmt⟩ := match_ofUnitaryCuspForm hE hI hH ι π r hm hn hra hat
  have hn' := hn
  obtain ⟨_, hK⟩ := hn
  obtain ⟨φ, hc, hsat, hinf⟩ := hUp π.k m (ofUnitaryCuspForm U hm hU) hK rfl
  obtain ⟨-, hsph, -⟩ := hB π.k hn' (ofUnitaryCuspForm U hm hU)
  let f : RamanujanSelberg.Form π.k := ⟨m, hm, φ, hc⟩
  have hRA : UnitaryTraceFormula.RegAlgTw f m' := by
    intro τ
    obtain ⟨J, rfl⟩ := RegularAlgebraicPatching.ext_emb' τ
    refine ⟨_, hinf J, ?_, fun z hz => ?_⟩
    · have := hreg J
      rwa [World.isobaricInfinityType, Multiset.singleton_bind] at this
    · have hz' : z ∈ World.isobaricInfinityType (W := W0) {ofUnitaryCuspForm U hm hU} J := by
        rw [World.isobaricInfinityType, Multiset.singleton_bind]; exact hz
      obtain ⟨mm, hmm⟩ := halg J z hz'
      refine ⟨-mm, ?_⟩
      rw [hmm]; push_cast; ring
  have hsae : St.HasSatakeAlmostEverywhere f.φ := TensorDualLaws.cof_of hsph fun P hP s => ⟨_, hsat P _ hP rfl s⟩
  have hatt : St.AttachedAlmostEverywhere ι f.φ m' (gen r) := by
    obtain ⟨B1, hB1⟩ := hmt
    obtain ⟨B2, hB2⟩ := hsph
    refine ⟨B1 ∪ B2, fun P v hP o hv => ?_⟩
    have o1 : DworkFamily.St.Off B1 P := fun p hp => o p (Finset.mem_union_left _ hp)
    have o2 : DworkFamily.St.Off B2 P := fun p hp => o p (Finset.mem_union_right _ hp)
    refine ⟨_, hsat P v hP hv (hB2 P hP o2), fun g hg => ?_⟩
    rw [hB1 P hP o1 g hg, World.satI, Multiset.singleton_bind]
    have hv' := RegularAlgebraicPatching.eq_placeUnderMaximalIdeal hP hv
    subst hv'
    have hq : (RamanujanSelberg.q (RegularAlgebraicPatching.placeUnderMaximalIdeal π.k P hP) : ℝ) = (DworkFamily.St.qN π.k P : ℝ) := by
      rw [RegularAlgebraicPatching.q_eq, SymplecticTransfer.qv]; exact_mod_cast TensorDualLaws.absNorm_place_eq_qN P hP
    rw [St.heckePoly, hq]
  obtain ⟨μ, hμ, -⟩ := hgeo l π.k ι f m' hK hRA hsae (gen r) (RegularAlgebraicPatching.rep_gen' hat.1.1) (fun V hV => hat.2 V hV) hatt
  exact ⟨μ, hμ⟩

def PrimSum : Prop := ∀ (l n : ℕ) [Fact l.Prime] (y : Pt) (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) (t : ℕ) (d : Fin t → ℕ)
  (σ : ∀ i, Rep (d i) (Ol l)), IsRep (Gal y.k) ρ → (∀ i, IsRep (Gal y.k) (σ i)) → (l : Zb) ∉ y.P →
  RegularReciprocity.IsSum (Gal y.k) (gen ρ) (fun i => gen (σ i)) → ∀ j,
    ((wd y.k y.P fun g => (gen ρ g).val).map ι.toRingHom).prim j =
      ∑ i, ((wd y.k y.P fun g => (gen (σ i) g).val).map ι.toRingHom).prim j

end RegularReciprocity.FullCompatibilityAwayFromP
end
end
section
open scoped NumberField Classical Polynomial
open Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.RamifiedCyclicExtension

theorem ind_mem {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {P : Ideal Zb} (hj : DworkFamily.St.Ind j P) : (l : Zb) ∈ P := by
  refine (hj _).2 ?_
  have e : j ((l : Zb) : Qb) = (l : Ql l) := by simp
  rw [e]; exact LocalLiftingRing.norm_l

theorem potentiallySemistableAtP_of_galoisRepPotSemistable (hE : BaseChangeMemberGaloisRep.ExUnit) (hI : BaseChangeMemberGaloisRep.InfTw) (hH : BaseChangeMemberGaloisRep.UnitaryTwistExponentHalfIntegral) (hB : W0.CuspFormBasicLaws) (hUp : W0.LUp)
    (im : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (P : Ideal Zb), DworkFamily.St.Ind j P → P.IsMaximal)
    (ps : St.GaloisRepPotSemistable) : SemisimpleCompatibilityAtP.PotentiallySemistableAtP := by
  intro l m _ ι π r P j h
  obtain ⟨hm, hn, hra, hat, hj⟩ := h
  obtain ⟨U, hU, m', halg, hreg, hmt⟩ := FullCompatibilityAwayFromP.match_ofUnitaryCuspForm hE hI hH ι π r hm hn hra hat
  have hn' := hn
  obtain ⟨_, hK⟩ := hn
  obtain ⟨φ, hc, hsat, hinf⟩ := hUp π.k m (ofUnitaryCuspForm U hm hU) hK rfl
  obtain ⟨-, hsph, -⟩ := hB π.k hn' (ofUnitaryCuspForm U hm hU)
  let f : RamanujanSelberg.Form π.k := ⟨m, hm, φ, hc⟩
  have hRA : UnitaryTraceFormula.RegAlgTw f m' := by
    intro τ
    obtain ⟨J, rfl⟩ := RegularAlgebraicPatching.ext_emb' τ
    refine ⟨_, hinf J, ?_, fun z hz => ?_⟩
    · have := hreg J
      rwa [World.isobaricInfinityType, Multiset.singleton_bind] at this
    · have hz' : z ∈ World.isobaricInfinityType (W := W0) {ofUnitaryCuspForm U hm hU} J := by
        rw [World.isobaricInfinityType, Multiset.singleton_bind]; exact hz
      obtain ⟨mm, hmm⟩ := halg J z hz'
      refine ⟨-mm, ?_⟩
      rw [hmm]; push_cast; ring
  have hsae : St.HasSatakeAlmostEverywhere f.φ := TensorDualLaws.cof_of hsph fun P hP s => ⟨_, hsat P _ hP rfl s⟩
  have hatt : St.AttachedAlmostEverywhere ι f.φ m' (gen r) := by
    obtain ⟨B1, hB1⟩ := hmt
    obtain ⟨B2, hB2⟩ := hsph
    refine ⟨B1 ∪ B2, fun P v hP o hv => ?_⟩
    have o1 : DworkFamily.St.Off B1 P := fun p hp => o p (Finset.mem_union_left _ hp)
    have o2 : DworkFamily.St.Off B2 P := fun p hp => o p (Finset.mem_union_right _ hp)
    refine ⟨_, hsat P v hP hv (hB2 P hP o2), fun g hg => ?_⟩
    rw [hB1 P hP o1 g hg, World.satI, Multiset.singleton_bind]
    have hv' := RegularAlgebraicPatching.eq_placeUnderMaximalIdeal hP hv
    subst hv'
    have hq : (RamanujanSelberg.q (RegularAlgebraicPatching.placeUnderMaximalIdeal π.k P hP) : ℝ) = (DworkFamily.St.qN π.k P : ℝ) := by
      rw [RegularAlgebraicPatching.q_eq, SymplecticTransfer.qv]; exact_mod_cast TensorDualLaws.absNorm_place_eq_qN P hP
    rw [St.heckePoly, hq]
  have hP : P.IsMaximal := im l j P hj
  obtain ⟨-, hloc⟩ := ps l π.k ι f m' hK hRA hsae (gen r) (RegularAlgebraicPatching.rep_gen' hat.1.1) (fun V hV => hat.2 V hV) hatt
  obtain ⟨F', hle, fd, hs⟩ := (hloc P hP (ind_mem hj)).1
  exact ⟨F', hle, fd, hs j hj⟩

end RegularReciprocity.RamifiedCyclicExtension
end
end
