import Gln.Results.AllFields.WeilForm.Reduction
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis
import Gln.Reciprocity.LocalLanglands.Consequences.ShapiroParameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)

theorem places (H : Inputs) (T : LanglandsGroupOverWeilGroup) (N : St_norm) (S : LocalWeilMapsAgree) : Places := by
  refine ⟨H.more.free.weil.existence, fun F hF => ⟨fun F' => H.more.free.weil.unique F F' hF, fun k _ => ?_⟩⟩
  obtain ⟨a, b, c, d, n⟩ := N F hF k
  obtain ⟨⟨Λ, D, θ, q, l, i, Q⟩, t⟩ := T F hF
  obtain ⟨hD, t⟩ := t Λ D θ q l i Q
  obtain ⟨w, -, -, t⟩ := t k
  have B := Pairs.base hD
  refine ⟨a, b, c, fun P hP => ⟨?_, d P hP⟩, fun e => ?_⟩
  · obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
    exact (t.fin p x).imp fun _ => And.left
  · obtain ⟨x, rfl⟩ := B.weil.embOnto e
    obtain ⟨ι, h, -, r⟩ := t.inf x
    have u (ι') (h' : IsInfMap _ ι') : ι' = ι := ((S F hF k).2.2 _ ι' ι).1 h' h
    refine ⟨⟨ι, h, u⟩, fun ι' h' => ⟨(n _ ι' h').1, fun R => ?_, (n _ ι' h').2⟩⟩
    rw [FunctorialityConsequences.along_one] at R
    exact u ι' h' ▸ ⟨_, r ⟨_, (((B.bridge k).2 D).1 _).1 ((B.weil.real k (inc k) x).2 R)⟩ rfl⟩

end SectionsAndComplements.Close.WeilForm
