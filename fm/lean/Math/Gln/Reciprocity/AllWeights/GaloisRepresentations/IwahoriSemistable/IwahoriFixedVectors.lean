import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace ReciprocityAllWeights.LocalGlobalCompatibility.Iwahori

open WeilDeligneTheory

variable {x : Pt} {n m : ℕ} {π : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} {V : WeilDeligneRep₂ x.k x.P ℂ m} {Z : Multiset ℂ}

theorem exists_support (pos : 0 < n) (good : π.Good) (h : AutomorphicRepresentationsGL.Fixes π (AutomorphicRepresentationsGL.Iw x.v n)) :
    ∃ Z : Multiset ℂ, LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl π) = Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z) := by
  rw [AutomorphicTensorProduct.ParahoricSubgroups.iwahori_eq_parahoricSubgroup] at h
  have all := (AutomorphicTensorProduct.ParahoricSubgroups.iwahori_fixed_iff_unramified_support pos good).1 h
  generalize LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl π) = T at all
  choose f eq using all
  refine ⟨T.attach.map fun a => f a.1 a.2, ?_⟩
  rw [Multiset.map_map]
  exact (Multiset.attach_map_val T).symm.trans (Multiset.map_congr rfl fun a _ => eq a.1 a.2)

theorem trace_eq (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (good : π.Good) (par : V.par = AutomorphicRepresentationsGL.rec' x _ π)
    (h : LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl π) = Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z)) (g : x.W) :
    (V.ρ g).trace = (Z.map fun z => (x.q : ℂ) ^ ((deg x.k x.P g : ℂ) * z)).sum := by
  obtain ⟨s, hs⟩ := S x
  have sum := LocalLanglandsCorrespondence.recs.paramChar_rec_eq_sum_support S good
  rw [← par, P.parFacts.chP x m V, h, Multiset.map_map] at sum
  have each (z : ℂ) : LocalLanglandsCorrespondence.wc x (BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z)) g = (x.q : ℂ) ^ ((deg x.k x.P g : ℂ) * z) := by
    have e := congrFun (E.character_mul_normQuasicharacter (x := x) LocalCoefficients.wlf.rc 1 z) g
    rw [one_mul, Pi.mul_apply, show chQ x 1 g = 1 from subgroupExtendByZero_of_mem₂ (fun _ : x.W => (1 : ℂ)) g.2, one_mul] at e
    rw [LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ S hs (E.continuous_normQuasicharacter z)]
    exact e
  refine (subgroupExtendByZero_of_mem₂ (fun g : x.W => (V.ρ g).trace) g.2).symm.trans ((congrFun sum g).trans ?_)
  refine (map_multiset_sum (Pi.evalAddMonoidHom (fun _ : CharactersWithLocalConditions.G => ℂ) g) _).trans ?_
  rw [Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => each z)

theorem fixes_iff (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (pos : 0 < n) (good : π.Good) (par : V.par = AutomorphicRepresentationsGL.rec' x _ π) :
    AutomorphicRepresentationsGL.Fixes π (AutomorphicRepresentationsGL.Iw x.v n) ↔ ∀ g : x.W, (g : CharactersWithLocalConditions.G) ∈ LocalInertiaGroup x.k x.P → V.ρ g = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨Z, hZ⟩ := exists_support pos good h
    obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.conj_I (x := x) (ρ := V.ρ) (ρ' := 1) V.smooth ⟨⊥, inferInstance, fun _ _ _ => rfl⟩ fun g mem => by
      have one := trace_eq S good par hZ 1
      rw [map_one, show deg x.k x.P (1 : x.W) = 0 from deg_one weil x] at one
      rw [trace_eq S good par hZ g, (weil.ker x g g.2).1.2 mem]
      exact one.symm
    refine fun g mem => (Units.mul_right_inj X).1 ((hX g mem).trans ?_)
    rw [MonoidHom.one_apply, one_mul, mul_one]
  · let V₀ : WeilDeligneRep₂ x.k x.P ℂ m := ⟨V.ρ, 0, V.smooth, IsNilpotent.zero, fun _ => by simp⟩
    have unr := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of V₀ rfl h).1
    have same := (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq V.par V₀.par).1 ((P.parFacts.chP x m V).trans (P.parFacts.chP x m V₀).symm)
    rw [AutomorphicRepresentationsGL.Lc.sup_unr unr, par] at same
    obtain ⟨_, b⟩ := AutomorphicRepresentationsGL.Lc.exists_hasBorelExponent LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP S) good (by rw [same]; exact unr)
    exact AutomorphicRepresentationsGL.Lc.HasBorelExponent.fixes_iwahori_of_borelExponent good.1 b

theorem roots_eq (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (good : π.Good) (par : V.par = AutomorphicRepresentationsGL.rec' x _ π)
    (h : LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl π) = Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z)) (Φ : x.W) (one : deg x.k x.P Φ = -1) :
    (V.ρ Φ).charpoly.roots = Z.map fun z => (Ideal.absNorm x.v.asIdeal : ℂ) ^ (-z) := AutomorphicRepresentationsGL.psum_inj fun k => by
  have power : deg x.k x.P (Φ ^ k : x.W) = -k := by
    have := weil_deg_zpow₃ weil x Φ.2 k
    rw [zpow_natCast, one, mul_neg_one] at this
    exact this
  rw [← AutomorphicRepresentationsGL.tr_pow, ← map_pow, trace_eq S good par h, power, Multiset.map_map, (weil.phi x).2.2.2]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
  rw [Function.comp_apply, ← Complex.cpow_nat_mul]
  congr 1
  push_cast
  ring

end ReciprocityAllWeights.LocalGlobalCompatibility.Iwahori
