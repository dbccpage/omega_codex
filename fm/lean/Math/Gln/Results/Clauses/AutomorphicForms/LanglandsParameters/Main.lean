import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.DualParameters
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ConjugacyClassBijection
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ArchimedeanPlaces
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.LocalMaps
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ClassFieldCharacters
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.GaloisArtinRepresentations
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.RestrictionInduction
import Gln.Results.Clauses.AutomorphicForms.Transfer.Main
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Param in
theorem MainClauses.ArithmeticGeometry.globalCorrespondence : MainClauses.ArithmeticGeometry.GlobalCorrespondence := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, G, T⟩ := transfers_holds
  have C (D : LocalLanglandsTheory.Datum) (h : D.IsLanglands) := (LocalLanglandsTheory.localGlobal.2 D h).1
  have K (D : LocalLanglandsTheory.Datum) (h : D.IsLanglands) := key (Pairs.base h) (C D h) s_archimedean
  refine ⟨words, G, fun D h k _ => ?_⟩
  have B := Pairs.base h
  have two (D' : LocalLanglandsTheory.Datum) (h' : D'.IsLanglands) := s_twoGroups D D' B (Pairs.base h') (C D h) (C D' h') (K D h) (K D' h') k
  have gal := s_galois D B (C D h) (K D h) k
  exact ⟨(two D h).1, fun _ => bijection B (K D h) (C D h), operations B (K D h), s_extensions D B (C D h) (K D h) (T D h).1 k, gal.2, gal.1,
    s_characters D B (C D h) (K D h) k, fun D' h' => (two D' h').2⟩

open MainClauses.ArithmeticGeometry.Param in
theorem MainClauses.ArithmeticGeometry.langlandsGroupDefinitionsAgree_holds : MainClauses.ArithmeticGeometry.LanglandsGroupDefinitionsAgree := by
  obtain ⟨R, M⟩ := GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers
  obtain ⟨-, G, T⟩ := globalCorrespondence
  have C (L) : Comparison L := ⟨s_datum L, fun h => by
    have I {D θ} (J : Identifies L D θ) : D.IsLanglands := fun K _ _ ε => laws J G M.free.spectrum (R.fields K) (h K) ε
    obtain ⟨D, θ, J⟩ := s_datum L
    exact ⟨meets J M.free.spectrum R.fields h (Pairs.base (I J)) (LocalLanglandsTheory.localGlobal.2 D (I J)).1, fun D θ J => ⟨I J,
      Param.dual J M.free.spectrum R.fields h (Pairs.base (I J)) cusp_form_definitions_comparison_holds fun k _ n A ρ => (((T D (I J) k).bijection n).characters A ρ).2, fun s => s.elim (compact J)⟩⟩⟩
  obtain ⟨L, s, h⟩ := M.group
  obtain ⟨D, θ, J⟩ := s_datum L
  obtain ⟨m, c⟩ := (C L).2 fun F _ _ => (h F).1
  obtain ⟨a, b, c⟩ := c D θ J
  exact ⟨words, cusp_form_definitions_comparison_holds, C, L, D, θ, J, s, M.free.weil.existence, h, a, c s.shape.split, b, m, T D a⟩
