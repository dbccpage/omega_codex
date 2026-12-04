namespace UnitCatalogue

inductive UnitKind where
  | standalone
  | sourceGroup
deriving DecidableEq

inductive Classification where
  | archiveAdministration
  | derivationCandidate
  | executableEvidence
  | expositoryContext
  | literatureScope
  | modelContract
deriving DecidableEq

inductive MemberPrefix where
  | SRC
  | REV
  | AUD
  | CLAIM
deriving DecidableEq

structure UnitRow where
  unitKind : UnitKind
  classification : Classification
  members : Nat
  graphLinks : Nat
  -- The entire member_ids list equals [source_group].
  sameIdAsGroup : Bool
deriving DecidableEq

def classCount : Classification → Nat
  | .archiveAdministration => 1129
  | .derivationCandidate => 2079
  | .executableEvidence => 937
  | .expositoryContext => 3487
  | .literatureScope => 233
  | .modelContract => 661

def kindCount : UnitKind → Nat
  | .sourceGroup => 5271
  | .standalone => 3255

def prefixCount : MemberPrefix → Nat
  | .SRC => 26970
  | .REV => 60
  | .AUD => 41
  | .CLAIM => 2

theorem class_total :
    classCount .archiveAdministration + classCount .derivationCandidate +
    classCount .executableEvidence + classCount .expositoryContext +
    classCount .literatureScope + classCount .modelContract = 8526 := by
  change (1129 : Nat) + 2079 + 937 + 3487 + 233 + 661 = 8526
  rfl

theorem kind_total : kindCount .sourceGroup + kindCount .standalone = 8526 := by
  change (5271 : Nat) + 3255 = 8526
  rfl

theorem prefix_total :
    prefixCount .SRC + prefixCount .REV + prefixCount .AUD + prefixCount .CLAIM =
      27073 := by
  change (26970 : Nat) + 60 + 41 + 2 = 27073
  rfl

theorem snapshot_gap :
    (27073 : Nat) + 36 = 27109 ∧ (27073 : Nat) < 27109 :=
  ⟨rfl, by decide⟩

def RowOK (r : UnitRow) : Prop :=
  0 < r.members ∧ r.graphLinks = 0 ∧
    (r.unitKind = .standalone → r.members = 1 ∧ r.sameIdAsGroup = true)

def CatalogueInvariant (rs : List UnitRow) : Prop :=
  ∀ r ∈ rs, RowOK r

-- First list: test true. Second list: test false. Both retain input order.
def splitRows (p : UnitRow → Bool) : List UnitRow → List UnitRow × List UnitRow
  | [] => ([], [])
  | r :: rs =>
    let t := splitRows p rs
    match p r with
    | true  => (r :: t.1, t.2)
    | false => (t.1, r :: t.2)

theorem split_lengths (p : UnitRow → Bool) (rs : List UnitRow) :
    (splitRows p rs).1.length + (splitRows p rs).2.length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases b : p r with
    | false =>
      simp only [splitRows, b, List.length_cons]
      exact congrArg Nat.succ ih
    | true =>
      simp only [splitRows, b, List.length_cons]
      exact (Nat.succ_add _ _).trans (congrArg Nat.succ ih)

theorem split_membership (p : UnitRow → Bool) (r : UnitRow) (rs : List UnitRow) :
    (r ∈ (splitRows p rs).1 ↔ r ∈ rs ∧ p r = true) ∧
    (r ∈ (splitRows p rs).2 ↔ r ∈ rs ∧ p r = false) := by
  induction rs with
  | nil => simp [splitRows]
  | cons a rs ih =>
    cases decEq r a with
    | isTrue h =>
      subst a
      cases b : p r <;> simp [splitRows, b, List.mem_cons, ih.1, ih.2]
    | isFalse h =>
      cases b : p a <;> simp [splitRows, b, List.mem_cons, h, ih.1, ih.2]

def isStandalone (r : UnitRow) : Bool :=
  match r.unitKind with
  | .standalone => true
  | .sourceGroup => false

theorem kind_partition (rs : List UnitRow) (r : UnitRow) :
    (r ∈ (splitRows isStandalone rs).1 ↔ r ∈ rs ∧ r.unitKind = .standalone) ∧
    (r ∈ (splitRows isStandalone rs).2 ↔ r ∈ rs ∧ r.unitKind = .sourceGroup) := by
  have h := split_membership isStandalone r rs
  cases k : r.unitKind <;> simpa [isStandalone, k] using h

theorem standalone_shape {rs : List UnitRow} {r : UnitRow}
    (v : CatalogueInvariant rs) (hr : r ∈ rs) (hk : r.unitKind = .standalone) :
    r.members = 1 ∧ r.sameIdAsGroup = true :=
  (v r hr).2.2 hk

-- A shape witness, not a transcription of a named catalogue entry.
def singletonSource (c : Classification) : UnitRow :=
  ⟨.sourceGroup, c, 1, 0, false⟩

theorem singleton_source_ok (c : Classification) : RowOK (singletonSource c) := by
  refine ⟨Nat.zero_lt_succ 0, rfl, ?_⟩
  intro h
  change UnitKind.sourceGroup = UnitKind.standalone at h
  cases h

theorem singleton_counterexample :
    ∃ r : UnitRow, CatalogueInvariant [r] ∧ r.members = 1 ∧
      r.unitKind = .sourceGroup ∧ r.unitKind ≠ .standalone := by
  refine ⟨singletonSource .expositoryContext, ?_, rfl, rfl, by decide⟩
  intro s hs
  have e : s = singletonSource .expositoryContext := by simpa using hs
  rw [e]
  exact singleton_source_ok _

theorem split_all_left (p : UnitRow → Bool) (rs : List UnitRow) :
    (∀ r ∈ rs, p r = true) → splitRows p rs = (rs, []) := by
  induction rs with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro h
    have hh := h r (List.Mem.head _)
    have ht := ih (fun s hs => h s (List.Mem.tail r hs))
    simp [splitRows, hh, ht]

def noLinks (r : UnitRow) : Bool := decide (r.graphLinks = 0)

theorem graph_partition_iff (rs : List UnitRow) :
    splitRows noLinks rs = (rs, []) ↔ (∀ r ∈ rs, r.graphLinks = 0) := by
  constructor
  · intro h r hr
    have hm : r ∈ (splitRows noLinks rs).1 := by simpa only [h] using hr
    have hb := ((split_membership noLinks r rs).1.mp hm).2
    simpa [noLinks] using hb
  · intro h
    apply split_all_left
    intro r hr
    simp [noLinks, h r hr]

theorem graph_partition_nonempty {rs : List UnitRow}
    (v : CatalogueInvariant rs) (hne : rs ≠ []) :
    splitRows noLinks rs = (rs, []) ∧ (splitRows noLinks rs).1 ≠ [] := by
  have z := (graph_partition_iff rs).2 (fun r hr => (v r hr).2.1)
  exact ⟨z, by simpa only [z] using hne⟩

theorem graph_counts_at_pin {rs : List UnitRow}
    (v : CatalogueInvariant rs) (n : rs.length = 8526) :
    ((splitRows noLinks rs).1.length, (splitRows noLinks rs).2.length) =
      (8526, 0) := by
  have ne : rs ≠ [] := by
    intro e
    simp [e] at n
  simp [(graph_partition_nonempty v ne).1, n]

-- External flags in a model of the policy boundary, not fields read from JSON.
structure Review where
  row : UnitRow
  hasProof : Bool
  endorsed : Bool

def triage (a : Review) : Classification := a.row.classification

theorem triage_ignores_flags (r : UnitRow) (p e p' e' : Bool) :
    triage ⟨r, p, e⟩ = triage ⟨r, p', e'⟩ := rfl

theorem triage_not_evidence (c : Classification) :
    ¬ (∀ a : Review, RowOK a.row → triage a = c →
          a.hasProof = true ∨ a.endorsed = true) := by
  intro h
  have bad := h ⟨singletonSource c, false, false⟩ (singleton_source_ok c) rfl
  exact (by decide : ¬ (false = true ∨ false = true)) bad

#print axioms class_total
#print axioms kind_total
#print axioms prefix_total
#print axioms snapshot_gap
#print axioms split_lengths
#print axioms split_membership
#print axioms kind_partition
#print axioms standalone_shape
#print axioms singleton_source_ok
#print axioms singleton_counterexample
#print axioms split_all_left
#print axioms graph_partition_iff
#print axioms graph_partition_nonempty
#print axioms graph_counts_at_pin
#print axioms triage_ignores_flags
#print axioms triage_not_evidence

end UnitCatalogue

