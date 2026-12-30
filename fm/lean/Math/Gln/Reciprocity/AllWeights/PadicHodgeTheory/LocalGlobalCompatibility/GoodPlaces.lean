import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Main
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.EmbeddingIndependence
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedOfCrystalline
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.CrystallineOfUnramified
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Geometric

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Parameters FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem goodPlaces_of (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : GoodPlaces := fun h F _ i ℓ _ σ r ρ P pos g k => by
  obtain ⟨w, exact⟩ := untwisted_of S h F i ℓ σ r ρ P pos g k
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

end ReciprocityAllWeights.LocalGlobalCompatibility
