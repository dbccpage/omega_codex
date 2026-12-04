namespace ProgrammeProtocols

set_option autoImplicit false

inductive Doc where
  | economicsReport | longitudinalReport | rankingReport
  | economicsProtocol | longitudinalProtocol | rankingProtocol
  | readme | crosswalk | taxonomy | institution | perception | sources
  deriving DecidableEq

def reports : List Doc :=
  [.economicsReport, .longitudinalReport, .rankingReport]

def protocols : List Doc :=
  [.economicsProtocol, .longitudinalProtocol, .rankingProtocol]

def notes : List Doc :=
  [.readme, .crosswalk, .taxonomy, .institution, .perception, .sources]

def docs : List Doc := reports ++ protocols ++ notes

-- Paths are relative to the M23 documentation directory. Lengths are raw octets.
def fileRow : Doc → String × Nat
  | .economicsReport       => ("experiments/economics.md", 9059)
  | .longitudinalReport    => ("experiments/longitudinal.md", 15105)
  | .rankingReport         => ("experiments/ranking.md", 13584)
  | .economicsProtocol     => ("experiments/protocols/economics_protocol.md", 6598)
  | .longitudinalProtocol  => ("experiments/protocols/longitudinal_protocol.md", 8892)
  | .rankingProtocol       => ("experiments/protocols/ranking_protocol.md", 11255)
  | .readme                => ("programme/README.md", 8268)
  | .crosswalk             => ("programme/crosswalk_19l57g1.md", 3484)
  | .taxonomy              => ("programme/derivation_unit_taxonomy.md", 3022)
  | .institution           => ("programme/institution.md", 28288)
  | .perception            => ("programme/perception_divergence.md", 12184)
  | .sources               => ("programme/sources.md", 11262)

theorem inventory_complete (d : Doc) : d ∈ docs := by
  cases d <;> decide
#print axioms inventory_complete

-- Nodup on the concatenation also rules out overlap between the three lists.
theorem exact_partition :
    docs.Nodup ∧ reports.length = 3 ∧ protocols.length = 3 ∧
    notes.length = 6 ∧
    docs.length = reports.length + protocols.length + notes.length ∧
    docs.length = 12 := by decide
#print axioms exact_partition

inductive Archive where
  | economics | longitudinal | ranking
  deriving DecidableEq

def archives : List Archive := [.economics, .longitudinal, .ranking]

def inputs : Archive → List Doc
  | .economics    => [.economicsProtocol]
  | .longitudinal => [.longitudinalProtocol, .readme]
  | .ranking      => [.rankingProtocol]

def pinned : List Doc := archives.flatMap inputs
def outside : List Doc := docs.filter (fun d => decide (d ∉ pinned))

theorem exact_archive_subset :
    archives.length = 3 ∧
    archives.map (fun a => (inputs a).length) = [1, 2, 1] ∧
    pinned = [.economicsProtocol, .longitudinalProtocol, .readme, .rankingProtocol] ∧
    pinned.Nodup ∧ pinned.length = 4 ∧
    outside = reports ++ [.crosswalk, .taxonomy, .institution, .perception, .sources] ∧
    outside.length = 8 ∧ pinned.length + outside.length = docs.length := by decide
#print axioms exact_archive_subset

-- Digest comparison is abstract here; Rust computes SHA-256 on disk bytes.
abbrev Bytes := List (Fin 256)
abbrev Digest256 := Fin 32 → Fin 256

def ManifestMatch (hash : Bytes → Digest256) (candidate pin : Bytes) : Prop :=
  candidate.length = pin.length ∧ hash candidate = hash pin

theorem self_match (hash : Bytes → Digest256) (pin : Bytes) :
    ManifestMatch hash pin pin := ⟨rfl, rfl⟩
#print axioms self_match

theorem listed_lengths_identify (a b : Doc) :
    (fileRow a).2 = (fileRow b).2 → a = b := by
  cases a <;> cases b <;> decide
#print axioms listed_lengths_identify

-- Positive identity result ONLY for a candidate drawn from this catalogue,
-- with one byte sequence per row and the stated lengths. No hash injectivity.
theorem byte_identity_within_catalogue
    (hash : Bytes → Digest256) (files : Doc → Bytes)
    (sizes : ∀ d, (files d).length = (fileRow d).2)
    (a p : Doc) (m : ManifestMatch hash (files a) (files p)) :
    a = p ∧ files a = files p := by
  have eq : a = p :=
    listed_lengths_identify a p ((sizes a).symm.trans (m.1.trans (sizes p)))
  exact ⟨eq, congrArg files eq⟩
#print axioms byte_identity_within_catalogue

-- A fixed interpretation transfers along actual byte equality.
theorem fixed_reading_of_equal_bytes (P : Bytes → Prop) {a b : Bytes} (e : a = b) :
    P a ↔ P b := by
  cases e
  exact Iff.rfl
#print axioms fixed_reading_of_equal_bytes

-- A claim in an interpretation or world is data separate from its inscription.
structure Reading where
  text : Bytes
  holds : Prop

theorem digest_not_prose_truth (hash : Bytes → Digest256) (pin : Bytes) :
    ¬ (∀ r : Reading, ManifestMatch hash r.text pin → r.holds) := by
  intro validates
  exact validates ⟨pin, False⟩ (self_match hash pin)
#print axioms digest_not_prose_truth

theorem digest_not_semantic_equivalence (hash : Bytes → Digest256) (pin : Bytes) :
    ¬ (∀ a b : Reading, ManifestMatch hash a.text pin →
         ManifestMatch hash b.text pin → (a.holds ↔ b.holds)) := by
  intro identifies
  exact (identifies ⟨pin, True⟩ ⟨pin, False⟩
    (self_match hash pin) (self_match hash pin)).mp True.intro
#print axioms digest_not_semantic_equivalence

def saysOne (b : Bytes) : Prop := b = [1]

-- Different texts can each match their own pin under ANY hash.
-- The cross-text match below uses a constant function, NOT a SHA-256 collision.
theorem changed_content_control (hash : Bytes → Digest256) :
    ManifestMatch hash [0] [0] ∧ ManifestMatch hash [1] [1] ∧
    ManifestMatch (fun _ _ => 0) [0] [1] ∧ ¬ (saysOne [0] ↔ saysOne [1]) := by
  have ne : ([0] : Bytes) ≠ [1] := by decide
  exact ⟨self_match hash [0], self_match hash [1], ⟨rfl, rfl⟩,
    fun equiv => ne (equiv.mpr rfl)⟩
#print axioms changed_content_control

inductive CrossKey where
  | carrier | presentation | actor | institution | presentationFamily
  | fiber | knowledgeInformation | authorization

def slot : CrossKey → Fin 8
  | .carrier              => 0
  | .presentation         => 1
  | .actor                => 2
  | .institution          => 3
  | .presentationFamily   => 4
  | .fiber                => 5
  | .knowledgeInformation => 6
  | .authorization        => 7

def keyAt (i : Fin 8) : CrossKey :=
  match i.val with
  | 0 => .carrier
  | 1 => .presentation
  | 2 => .actor
  | 3 => .institution
  | 4 => .presentationFamily
  | 5 => .fiber
  | 6 => .knowledgeInformation
  | _ => .authorization

theorem keyAt_slot (k : CrossKey) : keyAt (slot k) = k := by
  cases k <;> rfl
#print axioms keyAt_slot

theorem slot_keyAt : ∀ i : Fin 8, slot (keyAt i) = i := by decide
#print axioms slot_keyAt

theorem crosswalk_bijective :
    (∀ a b : CrossKey, slot a = slot b → a = b) ∧
    (∀ i : Fin 8, ∃ k : CrossKey, slot k = i) := by
  constructor
  · intro a b h
    exact (keyAt_slot a).symm.trans ((congrArg keyAt h).trans (keyAt_slot b))
  · intro i
    exact ⟨keyAt i, slot_keyAt i⟩
#print axioms crosswalk_bijective

inductive UnitClass where
  | derivation_candidate | model_contract | executable_evidence
  | literature_scope | archive_administration | expository_context
  deriving DecidableEq

def classes : List UnitClass :=
  [.derivation_candidate, .model_contract, .executable_evidence,
   .literature_scope, .archive_administration, .expository_context]

theorem six_classes (k : UnitClass) :
    classes.length = 6 ∧ classes.Nodup ∧ k ∈ classes := by
  cases k <;> decide
#print axioms six_classes

def hits (k : UnitClass) : List UnitClass → Nat
  | [] => 0
  | x :: xs => if x = k then (hits k xs).succ else hits k xs

def binSum (xs : List UnitClass) : List UnitClass → Nat
  | [] => 0
  | k :: ks => hits k xs + binSum xs ks

theorem classification_conservation (xs : List UnitClass) :
    binSum xs classes = xs.length := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    cases k <;> simp [classes, binSum, hits] at ih ⊢ <;> omega
#print axioms classification_conservation

-- Conditional bookkeeping, not an inferred classification of the documents.
theorem classified_counts (tag : Doc → UnitClass) :
    binSum (pinned.map tag) classes = 4 ∧
    binSum (outside.map tag) classes = 8 ∧
    binSum (docs.map tag) classes = 12 := by
  simp only [classification_conservation, List.length_map] <;> decide
#print axioms classified_counts

-- Model a change at one node key; do not copy old fixture values into M23.
def putM23 {α : Type} (old : Nat → α) (entry : α) (k : Nat) : α :=
  if k = 10574 then entry else old k

def m23Counts : List Nat :=
  [reports.length, protocols.length, notes.length, docs.length, pinned.length, outside.length]

theorem m23_writes_own_counts (old : Nat → List Nat) :
    putM23 old m23Counts 10574 = [3, 3, 6, 12, 4, 8] := by
  calc
    putM23 old m23Counts 10574 = m23Counts := if_pos rfl
    _ = [3, 3, 6, 12, 4, 8] := by decide
#print axioms m23_writes_own_counts

theorem preserves_DER_10535 {α : Type} (old : Nat → α) (entry : α) :
    putM23 old entry 10535 = old 10535 :=
  if_neg (by decide : (10535 : Nat) ≠ 10574)
#print axioms preserves_DER_10535

end ProgrammeProtocols
