import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Main
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.UnipotentAwayFromEll
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.SemistableAtEll
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.IwahoriSpherical
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Geometric

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Parameters FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem semistablePlaces_of (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : SemistablePlaces := fun h F _ i ℓ _ σ r ρ P pos g k => by
  obtain ⟨w, exact⟩ := untwisted_of S h F i ℓ σ r ρ P pos g k
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have cont : Continuous (ρ.comp i.autCongr.toMonoidHom) := g.1.comp (Character.Euler.continuous_autCongr i)
  have dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ (ρ.comp i.autCongr.toMonoidHom) := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := g.4.coefficientsIn (e.comp i.symm.toRingEquiv.toRingHom) φ v
    exact ⟨f, mem, fun g s k => eq g _ fun x => by simpa using k (i.symm x)⟩
  refine ⟨fun v no 𝔓 max lies => ?_, fun v mem => ?_⟩
  · obtain ⟨⟨V, hV⟩, par⟩ := exact.away v no
    refine ⟨(iwahori_iff (v := v) S pos (par V hV)).trans (trivial_iff_unipotent hV max lies),
      fun s => (exists_exponents pos s).imp fun α hα => ⟨hα, fun g frob => ?_⟩⟩
    obtain ⟨Φ, deg, eq⟩ := exists_charpoly_eq' (σ := σ) hV max lies frob
    exact eq.trans (roots_eq_exponents S pos (par V hV) hα Φ deg)
  · obtain ⟨⟨V, hV⟩, par⟩ := exact.above v mem
    exact ⟨fun e along => (iwahori_iff S pos (par V hV)).trans (trivial_iff_isSemistable cont dR hV along),
      fun s => (exists_exponents pos s).imp fun α hα => ⟨hα, fun V hV => roots_eq_exponents S pos (par V hV) hα⟩⟩

end ReciprocityAllWeights.LocalGlobalCompatibility
