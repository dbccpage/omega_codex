import Gln.Results.Clauses.AutomorphicForms.Transfer.FormalProperties
import Gln.Results.Clauses.AutomorphicForms.Transfer.GaloisExtensions
import Gln.Results.Clauses.AutomorphicForms.Transfer.InfinitePlaces
import Gln.Results.Clauses.AutomorphicForms.Transfer.MackeyCriterion
import Gln.Results.Clauses.AutomorphicForms.Transfer.CyclicDescent
import Gln.Results.Clauses.AutomorphicForms.Transfer.GlobalParameter
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Main

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Transfer in
theorem MainClauses.ArithmeticGeometry.transfers_holds : MainClauses.ArithmeticGeometry.Transfers := by
  have G : LocalLanglandsTheory.LanglandsGroup := Collection.Top.langlandsGroup.2.1.imp fun _ h => h.1
  have bc := baseChange s_fin s_inf G
  have ai := induction s_fin s_inf G
  have ind := inductivity s_inf G ai poles_main.2.1 grand_riemann_hypothesis_holds.2.2.2.1
  have fr := reciprocity s_fin G bc ai ind grand_riemann_hypothesis_holds.2.2.2.2.2.1 poles_main.2.2.2.1
  have cu := cuspidality bc ai fr
  have grp (D : LocalLanglandsTheory.Datum) (h : D.IsLanglands) := onTheGroup s_fin s_inf (Pairs.base h)
  obtain ⟨D, h⟩ := id G
  have H : TransferHypotheses D := ⟨h, bc, ai, grp D h, fr, cu⟩
  exact ⟨LocalLanglandsTheory.localGlobal.1, s_inf.1, bc, ai, ind, fr, cu, s_mackey D H, galois bc cu, cyclic bc ai cu, s_descent D H (galois bc cu) (cyclic bc ai cu),
    existence poles_main.2.2.2.1, G, fun D h => ⟨grp D h, s_global grand_riemann_langlands_lFunctions_holds D h⟩⟩

theorem MainClauses.ArithmeticGeometry.transfers_formal : MainClauses.ArithmeticGeometry.Transfer.Formal :=
  MainClauses.ArithmeticGeometry.Transfer.formal TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds MainClauses.ArithmeticGeometry.transfers_holds.2.2.1 MainClauses.ArithmeticGeometry.transfers_holds.2.2.2.1
