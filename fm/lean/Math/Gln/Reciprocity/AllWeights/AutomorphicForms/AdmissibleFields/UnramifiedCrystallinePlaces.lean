import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.ArithmeticCuspForms
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.GoodPlaces
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.CompatibilityAtEll

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.AdmissibleFields₃

section

open ReciprocityAllWeights.LocalGlobalCompatibility FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Parameters FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F)
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {w : ℤ}

theorem goodPlaces (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (pos : 0 < r) (g : GaloisAwayFromEll.IsIrreducibleGeometric ρ) (exact : IsExact σ (ρ.comp i.autCongr.toMonoidHom) P w) :
    UnramifiedAway σ (ρ.comp i.autCongr.toMonoidHom) P ∧ CrystallineAbove σ (ρ.comp i.autCongr.toMonoidHom) P := by
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have cont : Continuous (ρ.comp i.autCongr.toMonoidHom) := g.1.comp (Character.Euler.continuous_autCongr i)
  have dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ (ρ.comp i.autCongr.toMonoidHom) := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := g.4.coefficientsIn (e.comp i.symm.toRingEquiv.toRingHom) φ v
    exact ⟨f, mem, fun g s k => eq g _ fun x => by simpa using k (i.symm x)⟩
  refine ⟨fun v no 𝔓 max lies => ?_, fun v mem => ?_⟩
  · obtain ⟨⟨V, hV⟩, par⟩ := exact.away v no
    have iff := sph_iff (v := v) S pos (par V hV)
    refine ⟨iff.trans (isUnramifiedWeilDeligne_iff no hV max lies), fun s => (exists_heckeM s).imp fun α hα => ⟨hα, fun g frob => ?_⟩⟩
    obtain ⟨Φ, deg, eq⟩ := exists_charpoly_eq hV (iff.1 s) max lies frob
    rw [eq]
    exact roots_eq S pos (par V hV) hα Φ deg
  · obtain ⟨⟨V, e₀, H, ι, b, hV⟩, par⟩ := exact.above v mem
    refine ⟨fun e along => (sph_iff S pos (par V ⟨_, _, _, _, hV⟩)).trans ?_,
      fun s => (exists_heckeM s).imp fun α hα => ⟨hα, fun V hV => roots_eq S pos (par V hV) hα⟩⟩
    have same (z : 𝓞 F) : ‖e₀ (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1 ↔ ‖e (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1 :=
      (hV.mem_iff (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb z)).symm.trans ((SetLike.ext_iff.1 (WeilDeligneTheory.ptV F v).ov z).trans (along z))
    exact ⟨fun u => (isCrystalline_of_isUnramifiedWeilDeligne cont dR hV u).move same,
      fun c => isUnramifiedWeilDeligne_of_isCrystalline cont dR hV (c.move fun z => (same z).symm)⟩

theorem matchesAtEll (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (pos : 0 < r) (g : GaloisAwayFromEll.IsIrreducibleGeometric ρ) (exact : IsExact σ (ρ.comp i.autCongr.toMonoidHom) P w) :
    MatchesAtEll σ (ρ.comp i.autCongr.toMonoidHom) P := by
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

end

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Parameters

theorem At.over [Borrowed] [Inputs.EllipticCurves] [c : Correspondence] [Modularity] {F : CharactersWithLocalConditions.Fld} [NumberField F] (here : At F)
    (existence : GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F) (deRham : GaloisAwayFromEll.ArithmeticRepresentationsAreDeRham) (descend : HodgeTateWeightsDescend) :
    Over F where
  reciprocity i _ _ σ _ pos := here.reciprocity i existence deRham σ pos
  away := here.away existence
  arithmetic _ _ := here.arithmetic existence deRham descend
  pairs i _ _ σ _ ρ P pos g k :=
    have ⟨w, e⟩ := LocalGlobalCompatibility.isExact_of_isCompatible c.supercuspidal i ((here.reciprocity i existence deRham σ pos).compatible ρ P g k)
    ⟨⟨w, e⟩, goodPlaces i c.supercuspidal pos g e, matchesAtEll i c.supercuspidal pos g e⟩
  forms := here.forms
  pure := here.automorphic

end ReciprocityAllWeights.AdmissibleFields₃
