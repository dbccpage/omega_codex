import Gln.Reciprocity.LocalLanglands.Conjugates.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SectionsAndComplements.Close.RationalityOfParameters.GhChoicesIso
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (IsAutC IsIsomorphicRep)

theorem aut_refl_iff {H : Type} [Group H] {ρ ρ' : Rp H} : IsAutC (.refl ℂ) ρ ρ' ↔ IsIsomorphicRep ρ ρ' :=
  have h : IsAutC (.refl ℂ) ρ ρ := ⟨.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  ⟨LocalLanglandsTheory.ConjugatesUnderAutComplex.iso_of_aut h, LocalLanglandsTheory.ConjugatesUnderAutComplex.aut_iso h⟩

theorem good_iso {x : WeilDeligneTheory.Pt} {n : ℕ} {ρ ρ' : Rp (GLv (Fin n) x.v)} (e : IsIsomorphicRep ρ ρ') (g : ρ.Good) : ρ'.Good := DefiniteUnitaryGroup.good_aut (aut_refl_iff.2 e) g

end SectionsAndComplements.Close.RationalityOfParameters.GhChoicesIso
