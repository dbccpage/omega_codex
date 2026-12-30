import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CompactGroupImages

set_option autoImplicit false

open Function
open GeneralLinearForms.Unique (CentralIsogenyKernel Der Mx)

namespace MainClauses.ArithmeticGeometry.Name
open Lift (U)

namespace ConjugacyCaseCondition
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] {j : G →* H}
  (c : Continuous j) (o : Surjective j)
include c o

theorem map_der : (Der G).map j = Der H := by
  rw [map_closure c, Subgroup.map_commutator, map_component c o]

theorem comap_mem {m : Subgroup H} (h : m ∈ Mx H) : m.comap j ⊓ Der G ∈ Mx G := by
  have e := map_der c o
  obtain ⟨⟨cl, lt, nm⟩, mx⟩ := h
  refine ⟨⟨(cl.preimage c).inter (Subgroup.isClosed_topologicalClosure _), lt_of_le_not_ge inf_le_right fun h => lt.not_ge ?_, le_inf ?_ ?_⟩, fun N ⟨cN, lN, nN⟩ le => le_inf ?_ lN.le⟩
  · exact e.ge.trans (Subgroup.map_le_iff_le_comap.2 (h.trans inf_le_left))
  · rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator, e]
    exact (Subgroup.commutator_mono le_rfl (Subgroup.map_le_iff_le_comap.2 inf_le_left)).trans nm
  · exact (Subgroup.commutator_le_sup _ _).trans (sup_le le_rfl inf_le_right)
  · refine Subgroup.map_le_iff_le_comap.1 (mx ⟨c.isClosedMap _ cN, lt_of_le_not_ge ((Subgroup.map_mono lN.le).trans e.le) fun h => lN.not_ge fun g hg => ?_, ?_⟩ fun y hy => ?_)
    · obtain ⟨a, ha, q⟩ := h (e.le ⟨g, hg, rfl⟩)
      have : a⁻¹ * g ∈ N := le ⟨show j (a⁻¹ * g) ∈ m by rw [map_mul, map_inv, q, inv_mul_cancel]; exact one_mem m, (Der G).mul_mem ((Der G).inv_mem (lN.le ha)) hg⟩
      exact (N.mul_mem_cancel_left (N.inv_mem ha)).1 this
    · rw [← e, ← Subgroup.map_commutator]
      exact Subgroup.map_mono nN
    · obtain ⟨g, hg, rfl⟩ := e.ge (lt.le hy)
      exact ⟨g, le ⟨hy, hg⟩, rfl⟩

theorem map_flat {x : G} (h : x ∈ CentralIsogenyKernel G) : j x ∈ CentralIsogenyKernel H := by
  obtain ⟨⟨⟨h0, hz⟩, hd⟩, hm⟩ := h
  refine ⟨⟨⟨(map_component c o).le ⟨x, h0, rfl⟩, Subgroup.mem_centralizer_iff.2 fun y hy => ?_⟩, (map_der c o).le ⟨x, hd, rfl⟩⟩,
    Subgroup.mem_iInf.2 fun m => Subgroup.mem_iInf.2 fun k => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := (map_component c o).ge hy
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.1 hz g hg]
  · have := (map_closure c _).le ⟨x, Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hm _) (comap_mem c o k), rfl⟩
    rw [Subgroup.map_commutator, map_der c o] at this
    exact Subgroup.topologicalClosure_mono (Subgroup.commutator_mono le_rfl (Subgroup.map_le_iff_le_comap.2 inf_le_left)) this

end ConjugacyCaseCondition

theorem s_cond : St_cond := fun G n Γ j o h => by
  refine h.imp (fun e x hx => ?_) (And.imp (And.imp_right fun i M k => i M fun y _ => ?_) (Or.imp_left fun p s a b k => p s a b fun y => ?_))
  · have : T2Space (U n) := inferInstance
    have := e.le (ConjugacyCaseCondition.map_flat (j := j.toMonoidHom) j.continuous o hx)
    exact (congrArg (standard Γ) (Subgroup.mem_bot.1 this)).trans (map_one _)
  · obtain ⟨g, rfl⟩ := o y
    exact k g trivial
  · obtain ⟨g, rfl⟩ := o y
    exact k g

end MainClauses.ArithmeticGeometry.Name
