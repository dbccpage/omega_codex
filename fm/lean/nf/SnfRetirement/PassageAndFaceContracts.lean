import Aleph.«1.1.0.0.137.PrimitivePassage»
import SnfRetirement.BqnfSlice

/-! Source-level readings of the AONF passage obligations and the BQNF triangle.
The examples at the end distinguish the hypotheses from stronger, false readings. -/
namespace SnfRetirement.ContractMatches

open WitnessedDifference.PrimitivePassage

/-- OWE-7100. Recover the disjunction in the cited two-rule theorem. -/
theorem repair_or_extension (s : PState) (i j : Nat)
    (obstruction : obstP s i j = true) (distinct : i ≠ j) (inBounds : i < s.occ.length) :
    repairFamily s i j ≠ [] ∨
      (repairFamily s i j = [] ∧ extensionProposals s i j ≠ []) := by
  cases repairs : repairFamily s i j with
  | cons r rs => exact Or.inl (by simp)
  | nil =>
    right
    refine ⟨rfl, ?_⟩
    rcases two_rule s i j obstruction distinct inBounds with available | exhausted
    · exact False.elim (available repairs)
    · intro empty
      have singleton := exhausted.2
      simp [empty] at singleton

/-- OWE-7101. Even after funding a proposed extension, execution requires a license. -/
theorem proposal_without_execution :
    nextFamilyP unlicensedFixture =
      [[.setBudget 1, .addCol [0]], [.setBudget 1, .addCol [1]]] ∧
    (∀ s : PState, ∀ c : List Nat, s.licensed = false → step s (.addCol c) = s) :=
  ⟨unlicensed_fixture.1, proposal_not_execution⟩

/-- OWE-7102. A licensed, funded, live step with a valid separating column clears the pair. -/
theorem executed_extension_resolves (s : PState) (c : List Nat) (i j : Nat)
    (valid : colOk s c = true) (separates : sepCol c i j = true)
    (licensed : s.licensed = true) (funded : 0 < s.budget) (live : s.halted = false) :
    obstP (step s (.addCol c)) i j = false :=
  extension_resolves s c i j valid separates licensed funded live

/-- OWE-7103. Record a refusal without changing the five object fields or the halt bit.
After an explicit halt every further event leaves the state equal. -/
theorem refusal_and_halt (s : PState) (i j : Nat) (e : PEvent) :
    (step s (.refuse i j)).occ = s.occ ∧ (step s (.refuse i j)).wit = s.wit ∧
    (step s (.refuse i j)).prot = s.prot ∧ (step s (.refuse i j)).obs = s.obs ∧
    (step s (.refuse i j)).budget = s.budget ∧ (step s (.refuse i j)).halted = s.halted ∧
    step (step s .halt) e = step s .halt := by
  obtain ⟨o, w, p, v, b⟩ := refusal_object_inert s i j
  exact ⟨o, w, p, v, b, refusal_not_terminal s i j, terminal_absorbing s e⟩

open SnfRetirement.BqnfSlice

/-- OWE-7302. All three endpoints match around this oriented integer boundary. -/
theorem declared_triangle {V : Type} (potential : V → Int) (face : Tri V)
    (h01 : face.a01.tgt = face.a12.src) (h12 : face.a12.tgt = face.a20.src)
    (h20 : face.a20.tgt = face.a01.src) : d1 (d0 potential) face = 0 :=
  d1_d0_of_declared_face potential face h01 h12 h20

-- A funded, otherwise valid separating column still leaves this obstruction in place.
example : let s := step unlicensedFixture (.setBudget 1)
    colOk s [0] = true ∧ sepCol [0] 0 1 = true ∧
    s.budget = 1 ∧ s.licensed = false ∧ obstP (step s (.addCol [0])) 0 1 = true := by decide

-- This accepted refusal changes the refusal log.
example : (step refineFixture (.refuse 1 2)).refusals ≠ refineFixture.refusals := by decide

-- The first two joins match. Omitting the last join permits circulation one.
example : let t : Tri Int := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
    t.a01.tgt = t.a12.src ∧ t.a12.tgt = t.a20.src ∧
      t.a20.tgt ≠ t.a01.src ∧ d1 (d0 id) t = 1 := by decide

end SnfRetirement.ContractMatches

#print axioms SnfRetirement.ContractMatches.repair_or_extension
#print axioms SnfRetirement.ContractMatches.proposal_without_execution
#print axioms SnfRetirement.ContractMatches.executed_extension_resolves
#print axioms SnfRetirement.ContractMatches.refusal_and_halt
#print axioms SnfRetirement.ContractMatches.declared_triangle
