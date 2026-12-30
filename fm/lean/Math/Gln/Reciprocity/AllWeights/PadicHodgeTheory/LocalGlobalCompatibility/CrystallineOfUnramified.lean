import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.CrystallineAtEmbedding
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.EmbeddingIndependence

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem isCrystalline_of_isUnramifiedWeilDeligne (cont : Continuous R) (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R) {H ι b}
    (hV : IsFontaineWith (x := WeilDeligneTheory.ptV F v) (matrixOf R) V e H ι b) (h : IsUnramifiedWeilDeligne V) : IsCrystalline R e :=
  let ⟨_, along, c⟩ := exists_isCrystalline cont dR ⟨_, _, _, _, hV⟩ h
  c.move fun z => (along (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb z)).symm.trans (hV.mem_iff _)

end ReciprocityAllWeights.LocalGlobalCompatibility
