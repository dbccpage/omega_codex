import Mathlib
import set_theory.partition_consistency.logic.Proofs
import set_theory.partition_consistency.logic.SetLanguage
import set_theory.partition_consistency.forcing.ForcingQuotient
import set_theory.partition_consistency.logic.CountableModels
import set_theory.partition_consistency.logic.Completeness
import set_theory.partition_consistency.algebra.DiagramOrder
import set_theory.partition_consistency.algebra.Placements
import set_theory.partition_consistency.forcing.Diagrams
import set_theory.partition_consistency.forcing.CohenForcing
import set_theory.partition_consistency.forcing.SupportFilter
import set_theory.partition_consistency.forcing.ProductForcing
import set_theory.partition_consistency.algebra.PlacementExtensions
import set_theory.partition_consistency.algebra.MergerWords
import set_theory.partition_consistency.algebra.MergerCones
import set_theory.partition_consistency.algebra.ProbeWords
import set_theory.partition_consistency.algebra.ProbeGates
import set_theory.partition_consistency.algebra.ProbeMargins
import set_theory.partition_consistency.algebra.ConservativeExtensions
import set_theory.partition_consistency.algebra.ProbePresentations
import set_theory.partition_consistency.algebra.PersistentProfiles
import set_theory.partition_consistency.algebra.DirectLimits
import set_theory.partition_consistency.algebra.GateTowers
import set_theory.partition_consistency.logic.GroundModels
import set_theory.partition_consistency.forcing.ForcingNames
import set_theory.partition_consistency.forcing.NameActions
import set_theory.partition_consistency.forcing.AtomicForcing
import set_theory.partition_consistency.forcing.ForcingTruth
import set_theory.partition_consistency.forcing.SymmetricNames
import set_theory.partition_consistency.forcing.SymmetricSets
import set_theory.partition_consistency.forcing.SymmetricChoice
import set_theory.partition_consistency.forcing.EquivariantMixing
import set_theory.partition_consistency.forcing.ProductNames
import set_theory.partition_consistency.forcing.ChoiceFailure
import set_theory.partition_consistency.construction.MonoidBase
import set_theory.partition_consistency.construction.MonoidTowers
import set_theory.partition_consistency.construction.MonoidRounds
import set_theory.partition_consistency.construction.CompleteRounds
import set_theory.partition_consistency.construction.SaturatedMonoids
import set_theory.partition_consistency.construction.DiagramPlacements
import set_theory.partition_consistency.models.OrbitNames
import set_theory.partition_consistency.models.LocalQuotients
import set_theory.partition_consistency.models.LocalRecords
import set_theory.partition_consistency.models.AvailableRecords
import set_theory.partition_consistency.models.ComponentGluing
import set_theory.partition_consistency.models.ConcreteSystem
import set_theory.partition_consistency.models.QuotientTransport
import set_theory.partition_consistency.models.TailGraphs
import set_theory.partition_consistency.models.GraphFusion
import set_theory.partition_consistency.models.PersistentCodes
import set_theory.partition_consistency.models.OrdinalCodes
import set_theory.partition_consistency.models.CodeLinks
import set_theory.partition_consistency.models.UniformNames
import set_theory.partition_consistency.models.OrdinalPresentation
import set_theory.partition_consistency.models.ClassFibers
import set_theory.partition_consistency.models.OrdinalChoice
import set_theory.partition_consistency.models.QuotientActions
import set_theory.partition_consistency.models.GermSelectors
import set_theory.partition_consistency.models.StableSelectors
import set_theory.partition_consistency.models.OrbitAssignments
import set_theory.partition_consistency.models.AssignedGraphs
import set_theory.partition_consistency.models.CodeCardinals
import set_theory.partition_consistency.construction.MergerPushouts
import set_theory.partition_consistency.construction.ConservativeHulls
import set_theory.partition_consistency.construction.ConservativeCells
import set_theory.partition_consistency.construction.CellTowers
import set_theory.partition_consistency.construction.CellCuts
import set_theory.partition_consistency.construction.CellReorder
import set_theory.partition_consistency.construction.BlockTowers
import set_theory.partition_consistency.models.ConcreteQuotients
import set_theory.partition_consistency.forcing.RelationCalculus
import set_theory.partition_consistency.models.UniformImages
import set_theory.partition_consistency.models.OrderedSections
import set_theory.partition_consistency.models.SliceGeometry
import set_theory.partition_consistency.models.SliceAssembly

namespace OAI

/-! ## PartitionPrinciple -/

namespace PartitionConsistency.SetForcingNames.SymmetricSystem
universe u v w
noncomputable section
variable {P : Type w} [PartialOrder P] [OrderTop P] {Γ : Type v} [Group Γ]
variable (S : SymmetricSystem.{u} P Γ)

omit [OrderTop P] in
/-- Purely logical conversion of reverse-injection witnesses to the full
Partition Principle sentence. Its quantifiers range over all HS names. -/
theorem forces_PP_of_dense
    (h : ∀ (p : P) (f X Y : S.Name),
      S.Forces ![f,X,Y] p (SetLanguage.surjection 0 1 2) →
      ∃ q, q ≤ p ∧ ∃ j : S.Name, S.Forces ![j,Y,X] q (SetLanguage.injection 0 1 2))
    (p : P) : S.Forces Fin.elim0 p SetLanguage.PP := by
  change S.atomic.ForceFormula Fin.elim0 p SetLanguage.PP
  rw [SetLanguage.PP,S.atomic.forceFormula_all S.atomic_regular]
  intro X
  have hX : Fin.snoc (Fin.elim0 : Fin 0 → S.Name) X = ![X] := by
    ext k
    fin_cases k; rfl
  rw [hX,S.atomic.forceFormula_all S.atomic_regular]
  intro Y
  have hY : Fin.snoc ![X] Y = ![X,Y] := by
    ext k
    fin_cases k <;> rfl
  rw [hY,S.atomic.forceFormula_imp S.atomic_regular]
  intro q hqp hf r hrq
  obtain ⟨s,hsr,f,hf⟩ := hf r hrq
  have hv : Fin.snoc ![X,Y] f = ![X,Y,f] := by
    ext k
    fin_cases k <;> rfl
  rw [hv] at hf
  have hf' : S.Forces ![f,X,Y] s (SetLanguage.surjection 0 1 2) :=
    (S.forces_surjection _ s 0 1 2).mpr ((S.forces_surjection _ s 2 0 1).mp hf)
  obtain ⟨t,hts,j,hj⟩ := h s f X Y hf'
  refine ⟨t,hts.trans hsr,j,?_⟩
  have hvj : Fin.snoc ![X,Y] j = ![X,Y,j] := by
    ext k
    fin_cases k <;> rfl
  rw [hvj]
  exact (S.forces_injection _ t 2 1 0).mpr ((S.forces_injection _ t 0 1 2).mp hj)

end
end PartitionConsistency.SetForcingNames.SymmetricSystem

namespace PartitionConsistency.ConcreteSystem
open MonoidConstruction CardinalParameters DiagramForcing SetForcingNames
open ProductForcing SetForcingNames.SymmetricSystem
noncomputable section

/-- All-set reduction for the constructed system, including the empty-set
case. The presentation and subsequent choices are made at arbitrary ranks. -/
theorem reverse_injection_dense (f X Y : S.Name) (p : P)
    (hf : S.Forces ![f,X,Y] p (SetLanguage.surjection 0 1 2)) :
    ∃ q, q ≤ p ∧ ∃ j : S.Name, S.Forces ![j,Y,X] q (SetLanguage.injection 0 1 2) := by
  by_cases hne : ∃ q, q ≤ p ∧ ∃ x : S.Name, S.atomic.MemF q x X
  · obtain ⟨q,hqp,x,hx⟩ := hne
    obtain ⟨η,s,hs⟩ := ordinal_presentation aleph0_le_μ cardinal_T size_lt T.e complement_cardinal
      (posetCode κ) (posetCode_injective κ) X x q hx
    let D : SliceData S := ⟨s,f,A,X,Y,η.toZFSet⟩
    obtain ⟨r,hrq,j,hj⟩ := presentation_reverse_injection D rfl q hs (S.atomic.forceFormula_mono hqp hf)
    exact ⟨r,hrq.trans hqp,j,hj⟩
  · have he : ∀ y q, q ≤ p → ¬ S.atomic.MemF q y Y := by
      intro y q hqp hy
      obtain ⟨r,hrq,x,hx,_⟩ := S.surjection_onto hf hqp hy q le_rfl
      exact hne ⟨r,hrq.trans hqp,x,hx⟩
    obtain ⟨j,hj⟩ := S.empty_domain_injection Y X p he
    exact ⟨p,le_rfl,j,hj⟩

/-- The Partition Principle for arbitrary internal sets and surjections. -/
theorem forces_PP (p : P) : S.Forces Fin.elim0 p SetLanguage.PP :=
  S.forces_PP_of_dense (fun p f X Y => reverse_injection_dense f X Y p) p

/-- The actual symmetric forcing interpretation supplies every axiom of the
full target theory, with no inaccessible-cardinal or model-existence premise. -/
theorem forces_target (p : P) : ∀ φ ∈ SetLanguage.targetTheory, S.Forces Fin.elim0 p φ := by
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact forces_ZF p φ hφ
  · rcases hφ with rfl | rfl | rfl | hfalse
    · exact forces_PP p
    · exact forces_ACwo p
    · exact forces_not_AC p

/-- Soundness of the nontrivial regular forcing interpretation rules out an
ordinary finite first-order proof of contradiction from the target theory. -/
theorem consistent_target : Consistent SetLanguage.targetTheory :=
  S.consistent_of_forces (⊤ : P) (forces_target ⊤)

end
end PartitionConsistency.ConcreteSystem

namespace PartitionConsistency
/-- Relative consistency for pure first-order set theories, with syntactic
consistency and no transitive-ground or inaccessible-cardinal hypothesis. -/





theorem main_consistency :
    Consistent SetLanguage.ZF → Consistent SetLanguage.targetTheory := by
  intro _
  exact ConcreteSystem.consistent_target
end PartitionConsistency

end OAI
