import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.IntermediateStatements
import Gln.Results.Clauses.AutomorphicForms.Transfer.UnitaryCyclicDescent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Twist
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory Transfer
open AutomorphicTensorProduct (Isob cf)
open BaseChangeAndInduction (cjI)

theorem s_fixed (T : Transfers) : St_fixed := by
  obtain ⟨-, -, bc, ai, -, -, -, -, g, -, -, -, -, grp⟩ := T
  intro D hD k K _ _ h G π n r hr iv σ hσ
  have b := Pairs.base hD
  have cp := (localGlobal.2 D hD).1
  have bk := ((b.bridge k).2 D).1
  have bK := ((b.bridge K).2 D).1
  obtain ⟨⟨A, hA, -⟩, hI⟩ := ai k K h {π}
  have uA := ((hI A).2 hA).2 hr.1
  have a := ((g k K h).2.2 G _ _ hr.1 hA).1
  have uS := (((bc k K h A).2 _).2 a).2 uA
  obtain ⟨Q, hQ⟩ := (b.lawsA k).par _ uA
  haveI : Finite (Emb k K) := Ind.finite_emb
  letI := Fintype.ofFinite (Emb k K)
  choose y hy using fun t : Emb k K => D.onto (t.out : GQ)
  obtain ⟨j, hj⟩ : ∃ j, Fintype.card (Emb k K) = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨QuotientGroup.mk 1⟩).ne'
  obtain ⟨m, r', hr', er⟩ := Desc.mult b hr j
  have f := (((grp D hD).1 k K h _ _ _ Q uA hr.1 hQ.2.1 (cp k _ _ _ hQ)).2 _ r y hr.2.1 (cp K _ _ _ hr) hy).1 hA
  have e := ((b.lawsA K).inj _ _ _ _ _ _ (GlobalCorrespondence₂.attached_of_compatible b cp uS (Desc.res b h hQ.2.1)
    (((grp D hD).1 k K h _ _ _ Q uA uS hQ.2.1 (cp k _ _ _ hQ)).1.1 a)) hr').2 fun x hx => by
      have c (t) : D.H (inc K) ((y t)⁻¹ * x * y t) := (bK _).2 (by
        have := G.2 _ (inv_mem t.out.2) _ ((bK x).1 hx)
        rwa [inv_inv, ← hy, ← map_inv, ← map_mul, ← map_mul] at this)
      rw [f x (Tr.H_sub b h hx), er x hx, finsum_congr fun t => (if_pos (c t)).trans (iv _ ((bk _).2 (by rw [hy]; exact t.out.2)) x hx),
        finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, hj, nsmul_eq_mul]
  have : cf (π.f.cj σ.toRingEquiv) π.2 ∈ (j + 1) • ({π} : Isob K) := by
    rw [← e]
    exact (Multiset.mem_sum).2 ⟨σ, hσ, Multiset.mem_singleton_self _⟩
  have e' := Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul this)
  exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e')).2

end MainClauses.ArithmeticGeometry.Twist
