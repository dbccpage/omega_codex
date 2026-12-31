import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.GrothendieckWeilDeligne

open Filter Matrix IsDedekindDomain
open NumberField

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory.Automorphy.CMFields

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem trivial_iff_unipotent (hV : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V) {𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb)} (max : 𝔓.IsMaximal)
    (lies : 𝔓.LiesOver v.asIdeal) : TrivialOnInertia V ↔ ∀ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), IsNilpotent ((R g).val - 1) :=
  (exists_move max lies).elim fun _ hγ => Away.trivial_iff matrixOf_restrict hV hγ

theorem exists_charpoly_eq' (hV : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V) {𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb)} (max : 𝔓.IsMaximal)
    (lies : 𝔓.LiesOver v.asIdeal) {g : Gal(CharactersWithLocalConditions.Qb/F)} (frob : ∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) :
    ∃ Φ : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 ∧
      ((R g⁻¹).val.charpoly.map σ.toRingHom).roots = ((V.ρ Φ).charpoly.map σ.toRingHom).roots :=
  (exists_move max lies).elim fun _ hγ => Away.exists_roots_eq matrixOf_restrict hV hγ frob

end ReciprocityAllWeights.LocalGlobalCompatibility
