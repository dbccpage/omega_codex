import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.IntermediateStatements
import Gln.Results.Clauses.AutomorphicForms.Transfer.UnitaryCyclicDescent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Twist
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory Transfer Transfer.Desc
open CharactersWithLocalConditions (Fld Gal GalOver)

theorem s_invariant (T : MainClauses.ArithmeticGeometry.Transfers) : St_invariant := fun D hD k K _ _ h N B n r hr e g hg x hx => by
  obtain ⟨-, -, -, ai, -, -, -, -, gal, -, -, -, -, grp⟩ := T
  have b := Pairs.base hD
  have cp := (localGlobal.2 D hD).1
  obtain ⟨⟨A, hA, -⟩, hI⟩ := ai k K h B
  have uA := ((hI A).2 hA).2 hr.1
  have bc := ((gal k K h).2.2 N _ _ hr.1 hA).1
  obtain ⟨j, hj⟩ : ∃ j, (aut h).card = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩⟩)
  rw [Finset.sum_congr rfl e, Finset.sum_const, hj] at bc
  obtain ⟨Q, hQ⟩ := (b.lawsA k).par _ uA
  obtain ⟨m, s, hs, es⟩ := mult b hr j
  have tr := ((b.lawsA K).inj _ _ _ _ _ _
    (GlobalCorrespondence₂.attached_of_compatible b cp hs.1 (res b h hQ.2.1) (((grp D hD).1 k K h _ _ _ Q uA hs.1 hQ.2.1 (cp k _ _ _ hQ)).1.1 bc)) hs).1 rfl
  have hy : D.H (inc K) (g⁻¹ * x * g) := mem b ⟨_, by
    show D.gal _ ∈ Gal K
    have := N.2 _ (inv_mem (show D.gal g ∈ Gal k from (subgroupElement b hg).2)) (D.gal x) (subgroupElement b hx).2
    rwa [inv_inv, ← map_inv, ← map_mul, ← map_mul] at this⟩
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero : ((j + 1 : ℕ) : ℂ) ≠ 0) ?_
  rw [← es _ hy, ← es _ hx, ← tr _ hy, ← tr _ hx]
  show (hom b hQ.2.1 ((subgroupElement b hg)⁻¹ * subgroupElement b (Tr.H_sub b h hx) * subgroupElement b hg)).trace = (hom b hQ.2.1 (subgroupElement b (Tr.H_sub b h hx))).trace
  rw [map_mul, Matrix.trace_mul_comm, ← map_mul, mul_inv_cancel_left]

end MainClauses.ArithmeticGeometry.Twist
