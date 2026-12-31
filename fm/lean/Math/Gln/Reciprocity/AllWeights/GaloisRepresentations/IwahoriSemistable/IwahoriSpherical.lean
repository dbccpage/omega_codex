import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FormParameters
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.IwahoriFixedVectors

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open Filter Matrix IsDedekindDomain
open NumberField

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory.Automorphy.CMFields

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem iwahori_iff (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (pos : 0 < r) (h : WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) :
    IwahoriSpherical P v ↔ TrivialOnInertia V :=
  (Iwahori.fixes_iff (x := WeilDeligneTheory.ptV F v) (V := V.map σ.toRingHom) S pos (LocalCoefficients.locF_holds _ _ P v).1.1 h).trans
    (forall_congr' fun g => imp_congr_right fun _ => AutomorphicRepresentationsGL.Wf.map1 _ V g)

theorem exists_exponents (pos : 0 < r) (h : IwahoriSpherical P v) : ∃ α, HasExponents P v α :=
  let ⟨Z, hZ⟩ := Iwahori.exists_support (x := WeilDeligneTheory.ptV F v) pos (LocalCoefficients.locF_holds _ _ P v).1.1 h
  ⟨_, Z, hZ, rfl⟩

theorem roots_eq_exponents (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (_pos : 0 < r) (h : WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) {α}
    (hα : HasExponents P v α) (Φ : (WeilDeligneTheory.ptV F v).W) (deg : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1) :
    ((V.ρ Φ).charpoly.map σ.toRingHom).roots = α := by
  obtain ⟨Z, hZ, rfl⟩ := hα
  rw [← Matrix.charpoly_map]
  exact Iwahori.roots_eq (x := WeilDeligneTheory.ptV F v) (V := V.map σ.toRingHom) S (LocalCoefficients.locF_holds _ _ P v).1.1 h hZ Φ deg

end ReciprocityAllWeights.LocalGlobalCompatibility
