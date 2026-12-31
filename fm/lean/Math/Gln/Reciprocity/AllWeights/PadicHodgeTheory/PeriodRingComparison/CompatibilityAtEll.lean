import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.CompatibilityAtEllStatement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Main
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.LabelledHodgeTateWeights
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.WeilDeligneToFontaineRing
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.WeilDeligneOfFontaineRing
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.ComparisonMaps
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Geometric
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Parameters FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem weilDeligneDefinitionsAgree_at_ell : WeilDeligneDefinitionsAgree := fun F _ i ℓ _ r ρ cont deRham v e along V => by
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ (ρ.comp i.autCongr.toMonoidHom) := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := deRham.coefficientsIn (e.comp i.symm.toRingEquiv.toRingHom) φ v
    exact ⟨f, mem, fun g s k => eq g _ fun x => by simpa using k (i.symm x)⟩
  exact ⟨isWeilDeligneAt_of_isFontaine (exists_toFontaine ℓ).choose_spec (cont.comp (Character.Euler.continuous_autCongr i)) dR along,
    IsFontaineWeilDeligneAt.isFontaine (exists_fromFontaine ℓ).choose_spec along⟩

theorem crys_iff (along : PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P) (h : IsFontaineWeilDeligneAt R e V) :
    IsUnramifiedWeilDeligne V ↔ PadicHodge.Crys ((CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e)) (localRep R e) := by
  obtain ⟨a, b, c⟩ := (PadicHodge.weilDeligneProperties_holds ℓ).cris _ _ _ _ _ h
  refine ⟨fun u => c u.1 _ le_rfl h.1.1 fun g mem deg => ?_, fun k => ⟨a.1 ⟨_, le_rfl, k⟩, fun φ mem => ?_⟩⟩
  · have inertia : PadicHodge.res e g ∈ WeilDeligneTheory.LocalInertiaGroup F (WeilDeligneTheory.ptV F v).P := by
      refine inv_mem_iff.1 ⟨fun z => ?_, (CharactersWithLocalConditions.Gal F).inv_mem mem⟩
      have := isFrobeniusPow_of_deg (x := WeilDeligneTheory.ptV F v) (a := 0) (j := 0) along deg z
      rw [pow_zero, pow_one, ← res_eq] at this
      exact this
    have weil := (WeilDeligneTheory.weil.le (WeilDeligneTheory.ptV F v)).1 inertia
    exact (dif_pos weil).trans (u.2 ⟨_, weil⟩ inertia)
  · obtain ⟨lift, lifts, -⟩ := exists_lift (x := WeilDeligneTheory.ptV F v) along
    have same : PadicHodge.res e (lift φ) = φ := (res_eq e _).trans (lifts φ)
    have one := b (PadicHodge.semistable_of_crystalline k) (lift φ) (show PadicHodge.res e (lift φ) ∈ CharactersWithLocalConditions.Gal F from same ▸ mem.2)
      (deg_of_frobenius (WeilDeligneTheory.ptV F v).max along fun z => by rw [same, pow_zero, pow_one]; exact (inv_mem mem).1 z)
    beta_reduce at one
    rw [same] at one
    exact (dif_pos φ.2).symm.trans one

theorem fontaineLocalGlobalCompatibility_of (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : FontaineLocalGlobalCompatibility := by
  refine ⟨fun F _ ℓ _ v mem => ?_, fun h F _ i ℓ _ σ r ρ P pos g k => ?_⟩
  · let 𝔓 : Local.Parameters.PrimeAbove CharactersWithLocalConditions.Qb ⟨ℓ, Fact.out⟩ :=
      ⟨(WeilDeligneTheory.ptV F v).P, (WeilDeligneTheory.ptV F v).max, map_natCast (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb) ℓ ▸ (WeilDeligneTheory.ptV F v).ov.ge mem⟩
    obtain ⟨E⟩ := nonempty_embedding (ℓ := ℓ) (𝔓 := 𝔓) rfl
    exact ⟨E.1, E.3⟩
  obtain ⟨w, exact⟩ := untwisted_of S h F i ℓ σ r ρ P pos g k
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have cont : Continuous (ρ.comp i.autCongr.toMonoidHom) := g.1.comp (Character.Euler.continuous_autCongr i)
  refine ⟨w, fun e => ⟨?_, fun v along => ?_⟩⟩
  · obtain ⟨⟨a, ha, -⟩, par⟩ := exact.weights e
    exact ⟨a, ((hasWeights_iff cont).1 ha).1, ((hasWeights_iff cont).1 ha).2, par a ha⟩
  have mem : (ℓ : 𝓞 F) ∈ v.asIdeal := (WeilDeligneTheory.ptV F v).ov.le
    (show algebraMap (𝓞 F) CharactersWithLocalConditions.Zb ℓ ∈ (WeilDeligneTheory.ptV F v).P from (map_natCast (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb) ℓ).symm ▸ ell_mem (x := WeilDeligneTheory.ptV F v) along)
  have tie := weilDeligneDefinitionsAgree_at_ell F i ℓ r ρ g.1 g.4 v e along
  obtain ⟨⟨V, hV⟩, par⟩ := exact.above v mem
  exact ⟨⟨V, (tie V).1 hV⟩, fun V k => par V ((tie V).2 k), (sph_iff S pos (par V hV)).trans (crys_iff along ((tie V).1 hV))⟩

end ReciprocityAllWeights.LocalGlobalCompatibility
