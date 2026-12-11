import Aleph.«1.2.0.0.53.ProfilePreorderBridge»
import Computation.BinaryCoding
import Aleph.«1.2.0.0.43.RetentionAndRefusal»

/-!
# Side-record minimum and the task-sufficient code-count minimum

Sources, read in full at pinned revisions:
* CW = cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence
  @15df75f8c153e30a7f5902447fef7e310ed10b2d:
  `papers/002_institutions_that_can_know/institutions_that_can_know_monograph.md`
  (section 3.2.2, Proposition 3, finite side-information bound; section 5.2 states that its
  general cardinality bound is not a Lean theorem there),
  `papers/002_institutions_that_can_know/code/institutional_reasoning.py`
  (`minimum_fixed_side_bits`, `side_information_code`, `recovery_decoder`),
  `papers/002_institutions_that_can_know/code/tests/test_institutional_reasoning.py`
  (`test_side_bound_exhaustive_against_assignment_search`, `test_side_information_bound_and_construction`,
  `test_zero_bits_when_profile_survives`),
  `papers/002_institutions_that_can_know/lean4/Core.lean`
  (`side_recovery_iff`, `distinct_answers_require_distinct_side_codes`, `profile_recoverable_iff`).
* PFP = proposal_fidelity_protocol_pfp @8050c66900899771766f33e8f5fdd200b7dd9120:
  `papers/pfp/012_pfp_the_minimum_theorem/paper.md` section 3.A, consequences (at least `|Q(X)|`
  attained codes; encoding by `Q` attains it; the Demo 002 witness).

Layer: structural obstruction (the floors `side_record_lower_bound`, `code_count_le_of_decoder`)
and operational specification (the attaining encoder `sideIndex` and decoding table
`tableDecoder`). No performed witnessing, no physical reading.

## Minima: task, comparison class, cost measure

* `side_record_iff`, `side_record_min`, `side_bits_iff`.
  Task: exact recovery of the profile `s x` for every `x` in the finite list carrier `X`, from the
  summary `C x` together with a side record of `x`.
  Comparison class: every deterministic side encoder `side : α → Nat` with values below `2^b`
  (equivalently, by DER-184, `side : α → List Bool` of length exactly `b`) together with any
  decoding table `d : β → Nat → Option γ` (an unrestricted lookup table, shared by encoder
  and decoder).
  Cost measure: the fixed side length `b` in bits. The cost of the shared decoding table, of the
  encoder's specification, of the summary `C` and of any verification machinery is excluded
  (codebook cost excluded): the table `tableDecoder X C s` is built from the whole carrier and is
  not priced.
  Value: recovery at `b` holds iff `maxMult X C s ≤ 2^b`, where `maxMult` is the largest number
  of distinct profiles inside one summary fibre; the least such `b` is `clog2 (maxMult X C s)`.
* `code_count_minimum`. Task: decode the task query `Q` on `X` from an encoding `e`.
  Comparison class: every encoding `e : α → ζ` (any `ζ : Type` with decidable equality) that
  admits a total decoder `dec : ζ → γ` with `dec (e x) = Q x` on `X`. Cost measure: the
  number of distinct codes attained on `X` (`codeCount X e`), not bit length and not runtime.
  Value: `codeCount X Q`, attained by `e := Q`.

## Admissions, by name

* `S0_lean_core_host`: Lean 4 core is the host logic.
* `chosen_list_carrier`: the source domain is a supplied `List α` (duplicates allowed; they do not
  change any count, since counts are taken over distinct values). Finite by construction; the
  legacy requirement of a nonempty domain is not needed (on `[]` every count is `0`).
* `supplied_summary_and_profile`: `C : α → β` and `s : α → γ` are supplied total functions.
* `DecidableEq` on the summary type `β`, the profile type `γ`, and the code type `ζ`.
* `fixed_length_side_record`: the side record has one length `b` for every source.
* `shared_codebook_unpriced`: the decoding table is shared and its cost is excluded.

## Reused results on main (cited, not rebuilt here)

* DER-184 `OmegaCodex.Computation.BinaryCoding`: `toBits`, `ofBits`, `ofBits_lt`, `ofBits_toBits`,
  `toBits_ofBits`, `toBits_length` translate a side value below `2^b` to a bit string of length
  exactly `b` and back; the exact width of an injective letter code (`code_exists_iff`) is not
  stated again here, and `side_bits_iff` only transports `side_record_iff` along that translation.
* DER-26 `OmegaCodex.ProfilePreorderAndGenerator.pigeonhole_inj_le`: the counting step of the
  floor (`length_le_of_cover`).
* DER-11 `OmegaCodex.RetentionAndRefusal.decodeFin`, `fiber_const_implies_decodeFin_exact`:
  the choice-free decoder from fibre constancy (`code_count_le_of_fibreConstant`).
* `WitnessedDifference.ProposalAdmissionBridge` (`factorization_iff_fiber_constancy`,
  `joint_report_equality_iff`) already carries the legacy `side_recovery_iff` and
  `profile_recoverable_iff`; they are cited, not rebuilt.

## Differences from the legacy

The legacy Proposition 3 is a prose proof checked by 216 exhaustive Python cases; the legacy Lean
core carries only the separation step (`distinct_answers_require_distinct_side_codes`) and says
the cardinality bound is not a Lean theorem. Here the bound is stated for every finite list
carrier (`side_record_iff`), with a new proof: the floor counts the distinct profiles of one fibre
by `pigeonhole_inj_le`, and the attaining code indexes each profile within its fibre, as the
legacy `side_information_code` does (here in order of last occurrence, the legacy uses first
occurrence; no theorem depends on the order). Restatements: the side record is a number below `2^b`
(with the bit-string form `side_bits_iff` through DER-184); the decoder is an `Option`-valued
table, so no default profile value is admitted; the domain is a list and may be empty; `m_y` is
the length of a duplicate-free list of fibre profiles (`mult`), and `max_y m_y` is `maxMult`;
`ceil(log2 m)` is `clog2 m`, computed by a bounded search and characterised by
`clog2_le_iff`. The 216-case legacy check is carried as one `decide` fixture
(`exhaustive_216`) that compares `minSideBits` with an independent brute-force search over all
side assignments of at most 2 bits on the three-point domain. The PFP minimum (prose only in the
source) is stated as `code_count_minimum` on a list carrier, with a fibre-constancy form through
DER-11. Not carried: the legacy Python runtime, the order-dependence of first-occurrence indices
as a claim, entropy or probabilistic code lengths, variable-length side records, and any cost of
the codebook.

Core Lean 4 only.
-/

namespace SideRecordMinimum

open OmegaCodex.ProfilePreorderAndGenerator (pigeonhole_inj_le)
open OmegaCodex.Computation.BinaryCoding (toBits ofBits toBits_length ofBits_toBits ofBits_lt
  toBits_ofBits)
open OmegaCodex.RetentionAndRefusal (decodeFin fiber_const_implies_decodeFin_exact)

/-! ## 1. Duplicate-free lists and a counting floor -/

section Lists

variable {δ : Type} [DecidableEq δ]

/-- Position of the first occurrence of `v` in `l` (`l.length` when absent). -/
def firstIdx : List δ → δ → Nat
  | [], _ => 0
  | a :: l, v => if a = v then 0 else firstIdx l v + 1

theorem firstIdx_spec : ∀ (l : List δ) (v : δ), v ∈ l →
    firstIdx l v < l.length ∧ l[firstIdx l v]? = some v
  | [], v, h => nomatch h
  | a :: l, v, h => by
    by_cases hav : a = v
    · subst hav
      simp [firstIdx]
    · have hm : v ∈ l := by
        cases h with
        | head => exact absurd rfl hav
        | tail _ h => exact h
      have ih := firstIdx_spec l v hm
      simp only [firstIdx, hav, if_false, List.length_cons, List.getElem?_cons_succ]
      exact ⟨Nat.succ_lt_succ ih.1, ih.2⟩

omit [DecidableEq δ] in
theorem mem_of_getElem_eq_some : ∀ (l : List δ) (i : Nat) (v : δ), l[i]? = some v → v ∈ l
  | [], _, _, h => by simp at h
  | a :: l, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    rw [h]; exact List.Mem.head _
  | a :: l, i + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    exact List.Mem.tail _ (mem_of_getElem_eq_some l i v h)

/-- No value occurs twice. -/
def ND : List δ → Prop
  | [] => True
  | a :: l => a ∉ l ∧ ND l

theorem firstIdx_of_ND : ∀ (l : List δ), ND l → ∀ (i : Nat) (v : δ),
    l[i]? = some v → firstIdx l v = i
  | [], _, _, _, h => by simp at h
  | a :: l, _, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp [firstIdx, h]
  | a :: l, hnd, i + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    have hv : v ∈ l := mem_of_getElem_eq_some l i v h
    have hav : a ≠ v := fun e => hnd.1 (e ▸ hv)
    simp only [firstIdx, hav, if_false]
    rw [firstIdx_of_ND l hnd.2 i v h]

theorem ND_inj (l : List δ) (hnd : ND l) (i j : Nat) (hi : i < l.length)
    (h : l[i]? = l[j]?) : i = j := by
  have hs : l[i]? = some l[i] := List.getElem?_eq_getElem hi
  have h1 := firstIdx_of_ND l hnd i l[i] hs
  have h2 := firstIdx_of_ND l hnd j l[i] (h ▸ hs)
  rw [← h1, h2]

/-- Keep one copy of each value. -/
def undup : List δ → List δ
  | [] => []
  | a :: l => if a ∈ undup l then undup l else a :: undup l

theorem mem_undup : ∀ (l : List δ) (v : δ), v ∈ undup l ↔ v ∈ l
  | [], v => Iff.rfl
  | a :: l, v => by
    have ih := mem_undup l v
    by_cases ha : a ∈ undup l
    · simp only [undup, ha, if_true, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · intro h
        cases h with
        | inl h => rw [h]; exact (mem_undup l a).1 ha
        | inr h => exact h
    · simp only [undup, ha, if_false, List.mem_cons, ih]

theorem ND_undup : ∀ (l : List δ), ND (undup l)
  | [] => trivial
  | a :: l => by
    by_cases ha : a ∈ undup l
    · simp only [undup, ha, if_true]; exact ND_undup l
    · simp only [undup, ha, if_false]; exact ⟨ha, ND_undup l⟩

/-- Counting floor: a duplicate-free list each of whose entries is hit by some code below `N`
has at most `N` entries. The count is `pigeonhole_inj_le` of DER-26. -/
theorem length_le_of_cover (L : List δ) (hnd : ND L) (N : Nat) (f : Nat → Option δ)
    (hcov : ∀ v ∈ L, ∃ c, c < N ∧ f c = some v) : L.length ≤ N := by
  have hT : ((List.range N).map f).length = N := by simp
  have hmem : ∀ i < L.length, L[i]? ∈ (List.range N).map f := by
    intro i hi
    rw [List.getElem?_eq_getElem hi]
    obtain ⟨c, hc, hfc⟩ := hcov L[i] (List.getElem_mem hi)
    rw [← hfc]
    exact List.mem_map_of_mem (List.mem_range.2 hc)
  rw [← hT]
  apply pigeonhole_inj_le L.length ((List.range N).map f).length
    (fun i => firstIdx ((List.range N).map f) L[i]?)
  · intro i hi
    exact (firstIdx_spec _ _ (hmem i hi)).1
  · intro i hi j hj hij
    have h1 := (firstIdx_spec _ _ (hmem i hi)).2
    have h2 := (firstIdx_spec _ _ (hmem j hj)).2
    rw [hij, h2] at h1
    exact ND_inj L hnd i j hi (Option.some.inj h1).symm

end Lists

/-! ## 2. Fibre multiplicities -/

section Fibres

variable {α β γ : Type} [DecidableEq β] [DecidableEq γ]

/-- Profiles of the sources in `X` whose summary is `y` (with repetitions). -/
def fibreList (C : α → β) (s : α → γ) (y : β) : List α → List γ
  | [] => []
  | x :: X => if C x = y then s x :: fibreList C s y X else fibreList C s y X

omit [DecidableEq γ] in
theorem mem_fibreList (C : α → β) (s : α → γ) (y : β) (v : γ) :
    ∀ (X : List α), v ∈ fibreList C s y X ↔ ∃ x ∈ X, C x = y ∧ s x = v
  | [] => by simp [fibreList]
  | x :: X => by
    have ih := mem_fibreList C s y v X
    by_cases hx : C x = y
    · simp only [fibreList, hx, if_true, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl h => exact ⟨x, Or.inl rfl, hx, h.symm⟩
        | inr h => obtain ⟨x', hx', h'⟩ := h; exact ⟨x', Or.inr hx', h'⟩
      · intro ⟨x', hx', h'⟩
        cases hx' with
        | inl e => subst e; exact Or.inl h'.2.symm
        | inr hm => exact Or.inr ⟨x', hm, h'⟩
    · simp only [fibreList, hx, if_false, ih, List.mem_cons]
      constructor
      · intro ⟨x', hx', h'⟩; exact ⟨x', Or.inr hx', h'⟩
      · intro ⟨x', hx', h'⟩
        cases hx' with
        | inl e => subst e; exact absurd h'.1 hx
        | inr hm => exact ⟨x', hm, h'⟩

/-- Distinct profiles inside the fibre over `y`. -/
def fibreVals (X : List α) (C : α → β) (s : α → γ) (y : β) : List γ :=
  undup (fibreList C s y X)

theorem mem_fibreVals (X : List α) (C : α → β) (s : α → γ) (y : β) (v : γ) :
    v ∈ fibreVals X C s y ↔ ∃ x ∈ X, C x = y ∧ s x = v :=
  (mem_undup _ v).trans (mem_fibreList C s y v X)

/-- `m_y`: the number of distinct profiles inside the fibre over `y`. -/
def mult (X : List α) (C : α → β) (s : α → γ) (y : β) : Nat := (fibreVals X C s y).length

/-- Maximum of `f` over a list (`0` on `[]`). -/
def maxOver {ι : Type} (f : ι → Nat) : List ι → Nat
  | [] => 0
  | x :: l => max (f x) (maxOver f l)

theorem maxOver_le_iff {ι : Type} (f : ι → Nat) (k : Nat) :
    ∀ (l : List ι), maxOver f l ≤ k ↔ ∀ x ∈ l, f x ≤ k
  | [] => by simp [maxOver]
  | x :: l => by
    have ih := maxOver_le_iff f k l
    simp only [maxOver, Nat.max_le, ih, List.mem_cons]
    constructor
    · intro ⟨h1, h2⟩ z hz
      cases hz with
      | inl e => rw [e]; exact h1
      | inr hm => exact h2 z hm
    · intro h
      exact ⟨h x (Or.inl rfl), fun z hz => h z (Or.inr hz)⟩

/-- `max_y m_y` over the attained summaries. -/
def maxMult (X : List α) (C : α → β) (s : α → γ) : Nat :=
  maxOver (fun x => mult X C s (C x)) X

/-! ## 3. Side records: the exact bound -/

/-- A side encoder `side` with values below `2^b` and some decoding table `d` recover the profile
`s` on `X` from the summary `C` and the side value. The table is not priced. -/
def SideRecovers (X : List α) (C : α → β) (s : α → γ) (b : Nat) (side : α → Nat) : Prop :=
  (∀ x ∈ X, side x < 2 ^ b) ∧ ∃ d : β → Nat → Option γ, ∀ x ∈ X, d (C x) (side x) = some (s x)

/-- Floor: if a `b`-bit side record recovers the profile, every fibre holds at most `2^b`
distinct profiles. -/
theorem side_record_lower_bound (X : List α) (C : α → β) (s : α → γ) (b : Nat)
    (side : α → Nat) (hrec : SideRecovers X C s b side) (y : β) :
    mult X C s y ≤ 2 ^ b := by
  obtain ⟨hb, d, hd⟩ := hrec
  apply length_le_of_cover (fibreVals X C s y) (ND_undup _) (2 ^ b) (d y)
  intro v hv
  obtain ⟨x, hx, hCx, hsx⟩ := (mem_fibreVals X C s y v).1 hv
  refine ⟨side x, hb x hx, ?_⟩
  rw [← hCx, ← hsx]
  exact hd x hx

/-- The attaining encoder: the position of the profile among the distinct profiles of its fibre. -/
def sideIndex (X : List α) (C : α → β) (s : α → γ) (x : α) : Nat :=
  firstIdx (fibreVals X C s (C x)) (s x)

/-- The shared decoding table: read entry `c` of the fibre over `y`. -/
def tableDecoder (X : List α) (C : α → β) (s : α → γ) : β → Nat → Option γ :=
  fun y c => (fibreVals X C s y)[c]?

theorem sideIndex_lt_mult (X : List α) (C : α → β) (s : α → γ) (x : α) (hx : x ∈ X) :
    sideIndex X C s x < mult X C s (C x) ∧ tableDecoder X C s (C x) (sideIndex X C s x) = some (s x) :=
  firstIdx_spec _ _ ((mem_fibreVals X C s (C x) (s x)).2 ⟨x, hx, rfl, rfl⟩)

/-- Attainment: when every fibre holds at most `2^b` distinct profiles, `sideIndex` with
`tableDecoder` is a `b`-bit side record that recovers the profile. -/
theorem side_record_attained (X : List α) (C : α → β) (s : α → γ) (b : Nat)
    (h : maxMult X C s ≤ 2 ^ b) : SideRecovers X C s b (sideIndex X C s) := by
  have hall := (maxOver_le_iff _ _ X).1 h
  refine ⟨fun x hx => ?_, tableDecoder X C s, fun x hx => (sideIndex_lt_mult X C s x hx).2⟩
  exact Nat.lt_of_lt_of_le (sideIndex_lt_mult X C s x hx).1 (hall x hx)

/-- Proposition 3 of the legacy, for every finite list carrier: a fixed-length `b`-bit side
record (with a shared, unpriced decoding table) recovers every profile from the summary iff
`max_y m_y ≤ 2^b`. -/
theorem side_record_iff (X : List α) (C : α → β) (s : α → γ) (b : Nat) :
    (∃ side, SideRecovers X C s b side) ↔ maxMult X C s ≤ 2 ^ b := by
  constructor
  · intro ⟨side, hrec⟩
    exact (maxOver_le_iff _ _ X).2 fun x _ => side_record_lower_bound X C s b side hrec (C x)
  · intro h
    exact ⟨sideIndex X C s, side_record_attained X C s b h⟩

/-- Bit-string form through DER-184: side records are `Bool` strings of length exactly `b`. -/
def SideBitsRecover (X : List α) (C : α → β) (s : α → γ) (b : Nat) (side : α → List Bool) :
    Prop :=
  (∀ x ∈ X, (side x).length = b) ∧
    ∃ d : β → List Bool → Option γ, ∀ x ∈ X, d (C x) (side x) = some (s x)

theorem side_bits_iff (X : List α) (C : α → β) (s : α → γ) (b : Nat) :
    (∃ side, SideBitsRecover X C s b side) ↔ maxMult X C s ≤ 2 ^ b := by
  rw [← side_record_iff]
  constructor
  · intro ⟨side, hlen, d, hd⟩
    refine ⟨fun x => ofBits (side x), fun x hx => ?_, fun y n => d y (toBits b n), fun x hx => ?_⟩
    · have := ofBits_lt (side x)
      rw [hlen x hx] at this
      exact this
    · have h := toBits_ofBits (side x)
      rw [hlen x hx] at h
      simp only
      rw [h]
      exact hd x hx
  · intro ⟨side, hb, d, hd⟩
    refine ⟨fun x => toBits b (side x), fun x _ => toBits_length b _,
      fun y l => d y (ofBits l), fun x hx => ?_⟩
    simp only
    rw [ofBits_toBits, Nat.mod_eq_of_lt (hb x hx)]
    exact hd x hx

/-! ## 4. The least side length -/

/-- Search for the least `b ≥ start` with `m ≤ 2^b`, within `fuel` steps. -/
def clogSearch (m : Nat) : Nat → Nat → Nat
  | 0, b => b
  | f + 1, b => if m ≤ 2 ^ b then b else clogSearch m f (b + 1)

/-- `ceil(log2 m)` (with `clog2 0 = clog2 1 = 0`). -/
def clog2 (m : Nat) : Nat := clogSearch m m 0

theorem le_two_pow_self (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    omega

theorem clogSearch_spec (m : Nat) : ∀ (f b : Nat), m ≤ 2 ^ (b + f) → m ≤ 2 ^ clogSearch m f b
  | 0, b, h => h
  | f + 1, b, h => by
    simp only [clogSearch]
    by_cases hb : m ≤ 2 ^ b
    · simp only [hb, if_true]
    · simp only [hb, if_false]
      apply clogSearch_spec m f (b + 1)
      rw [Nat.add_assoc, Nat.add_comm 1 f]
      exact h

theorem clogSearch_least (m c : Nat) (hc : m ≤ 2 ^ c) :
    ∀ (f b : Nat), b ≤ c → clogSearch m f b ≤ c
  | 0, b, h => h
  | f + 1, b, h => by
    simp only [clogSearch]
    by_cases hb : m ≤ 2 ^ b
    · simp only [hb, if_true]; exact h
    · simp only [hb, if_false]
      apply clogSearch_least m c hc f (b + 1)
      have hne : b ≠ c := fun e => hb (e ▸ hc)
      omega

theorem clog2_le_iff (m b : Nat) : clog2 m ≤ b ↔ m ≤ 2 ^ b := by
  constructor
  · intro h
    have h1 : m ≤ 2 ^ clog2 m := clogSearch_spec m m 0 (by rw [Nat.zero_add]; exact le_two_pow_self m)
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) h)
  · intro h
    exact clogSearch_least m b h m 0 (Nat.zero_le b)

/-- The least fixed side length `ceil(log2 max_y m_y)`. -/
def minSideBits (X : List α) (C : α → β) (s : α → γ) : Nat := clog2 (maxMult X C s)

/-- The minimum: `b`-bit recovery holds iff `b ≥ minSideBits`. -/
theorem side_record_min (X : List α) (C : α → β) (s : α → γ) (b : Nat) :
    (∃ side, SideRecovers X C s b side) ↔ minSideBits X C s ≤ b :=
  (side_record_iff X C s b).trans (clog2_le_iff _ b).symm

/-- One bit fewer than the minimum fails whenever the minimum is positive. -/
theorem below_min_fails (X : List α) (C : α → β) (s : α → γ) (hpos : 0 < minSideBits X C s) :
    ¬ ∃ side, SideRecovers X C s (minSideBits X C s - 1) side := by
  intro h
  have := (side_record_min X C s _).1 h
  omega

end Fibres

/-! ## 5. Task-sufficient encodings: the code-count minimum -/

section CodeCount

variable {α γ : Type} [DecidableEq γ]

/-- Number of distinct values of `f` attained on `X`. -/
def codeCount {δ : Type} [DecidableEq δ] (X : List α) (f : α → δ) : Nat := (undup (X.map f)).length

theorem mem_undup_map {δ : Type} [DecidableEq δ] (X : List α) (f : α → δ) (v : δ) :
    v ∈ undup (X.map f) ↔ ∃ x ∈ X, f x = v := by
  rw [mem_undup, List.mem_map]

/-- Floor: an encoding `e` with a decoder for `Q` on `X` attains at least as many codes as `Q`
attains values. -/
theorem code_count_le_of_decoder {ζ : Type} [DecidableEq ζ] (X : List α) (Q : α → γ) (e : α → ζ)
    (dec : ζ → γ) (hdec : ∀ x ∈ X, dec (e x) = Q x) : codeCount X Q ≤ codeCount X e := by
  apply length_le_of_cover (undup (X.map Q)) (ND_undup _) (codeCount X e)
    (fun c => ((undup (X.map e))[c]?).map dec)
  intro v hv
  obtain ⟨x, hx, hQx⟩ := (mem_undup_map X Q v).1 hv
  have hsp := firstIdx_spec (undup (X.map e)) (e x) ((mem_undup_map X e (e x)).2 ⟨x, hx, rfl⟩)
  refine ⟨firstIdx (undup (X.map e)) (e x), hsp.1, ?_⟩
  rw [hsp.2, ← hQx, ← hdec x hx]
  rfl

/-- Fibre-constancy form: if `Q` is constant on the `e`-fibres of `X`, the decoder is the
choice-free `decodeFin` of DER-11 and the same floor holds. -/
theorem code_count_le_of_fibreConstant {ζ : Type} [DecidableEq ζ] (X : List α) (Q : α → γ)
    (e : α → ζ) (hfib : ∀ x1 ∈ X, ∀ x2 ∈ X, e x1 = e x2 → Q x1 = Q x2) :
    codeCount X Q ≤ codeCount X e := by
  cases X with
  | nil => exact Nat.zero_le _
  | cons x0 X' =>
    exact code_count_le_of_decoder _ Q e (decodeFin (x0 :: X') e Q (Q x0))
      (fiber_const_implies_decodeFin_exact (x0 :: X') e Q (Q x0) hfib)

/-- The minimum over decodable encodings: encoding by `Q` is decodable and attains
`codeCount X Q`, and every decodable encoding attains at least that many codes. -/
theorem code_count_minimum (X : List α) (Q : α → γ) :
    (∃ e : α → γ, (∃ dec : γ → γ, ∀ x ∈ X, dec (e x) = Q x) ∧ codeCount X e = codeCount X Q) ∧
    ∀ {ζ : Type} [DecidableEq ζ] (e : α → ζ),
      (∃ dec : ζ → γ, ∀ x ∈ X, dec (e x) = Q x) → codeCount X Q ≤ codeCount X e :=
  ⟨⟨Q, ⟨fun v => v, fun _ _ => rfl⟩, rfl⟩,
    fun e ⟨dec, hdec⟩ => code_count_le_of_decoder X Q e dec hdec⟩

end CodeCount

/-! ## 6. Fixtures -/

/-- Ordered three-bit records. -/
def cube : List (List Bool) :=
  [[false, false, false], [false, false, true], [false, true, false], [false, true, true],
   [true, false, false], [true, false, true], [true, true, false], [true, true, true]]

/-- The summary: the number of `true` bits. -/
def ones (l : List Bool) : Nat := (l.filter (fun b => b)).length

/-- The legacy three-bit example: the fibre of sum `1` holds three records. -/
theorem cube_maxMult : maxMult cube ones (fun l => l) = 3 := by decide

theorem cube_minSideBits : minSideBits cube ones (fun l => l) = 2 := by decide

theorem cube_two_bits : ∃ side, SideRecovers cube ones (fun l => l) 2 side :=
  (side_record_iff _ _ _ 2).2 (by decide)

theorem cube_one_bit_fails : ¬ ∃ side, SideRecovers cube ones (fun l => l) 1 side := by
  rw [side_record_iff]; decide

/-- Recovering only the sum needs no side bits. -/
theorem cube_sum_zero_bits : ∃ side, SideRecovers cube ones ones 0 side :=
  (side_record_iff _ _ _ 0).2 (by decide)

/-- The bound is per fibre, not the total profile count: eight profiles are recovered with two
side bits, although `8 > 2^2`. -/
theorem cube_fibre_not_total : codeCount cube (fun l => l) = 8 ∧ ¬ 8 ≤ 2 ^ 2 ∧
    ∃ side, SideRecovers cube ones (fun l => l) 2 side :=
  ⟨by decide, by decide, cube_two_bits⟩

/-- The side bound is needed: without `side x < 2^1`, an unbounded side value recovers the
records through a table, although one bit does not suffice (`cube_one_bit_fails`). -/
theorem cube_unbounded_side_recovers :
    (∃ x ∈ cube, ¬ sideIndex cube ones (fun l => l) x < 2 ^ 1) ∧
    ∃ d : Nat → Nat → Option (List Bool),
      ∀ x ∈ cube, d (ones x) (sideIndex cube ones (fun l => l) x) = some x :=
  ⟨⟨[true, false, false], by decide, by decide⟩,
    (side_record_attained cube ones (fun l => l) 2 (by decide)).2⟩

/-- A decoder is needed in the code-count floor: the constant encoding attains one code while
the sum attains four values. -/
theorem constant_encoding_undercounts :
    codeCount cube (fun _ => ()) = 1 ∧ codeCount cube ones = 4 ∧
    ¬ ∃ dec : Unit → Nat, ∀ x ∈ cube, dec () = ones x := by
  refine ⟨by decide, by decide, ?_⟩
  intro ⟨dec, h⟩
  have h0 := h [false, false, false] (by decide)
  have h1 := h [true, false, false] (by decide)
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- The PFP Demo 002 witness on `X = [0, 1, 2]` with `e 0 = e 1`: the query `q` is decoded with
two codes, while byte identity needs three and so has no decoder (by the floor). -/
def demoE (x : Nat) : Nat := if x = 2 then 1 else 0
def demoQ (x : Nat) : Nat := if x = 2 then 1 else 0
/-- The added query "is the source `0`?". -/
def demoA (x : Nat) : Bool := x == 0

theorem demo002_query_decoded :
    (∀ x ∈ [0, 1, 2], (fun z => z) (demoE x) = demoQ x) ∧
    codeCount [0, 1, 2] demoQ = 2 ∧ codeCount [0, 1, 2] demoE = 2 :=
  ⟨by decide, by decide, by decide⟩

theorem demo002_identity_not_decodable :
    ¬ ∃ dec : Nat → Nat, ∀ x ∈ [0, 1, 2], dec (demoE x) = x := by
  intro ⟨dec, h⟩
  have := code_count_le_of_decoder [0, 1, 2] (fun x => x) demoE dec h
  exact absurd this (by decide)

theorem demo002_added_query_not_decodable :
    ¬ ∃ dec : Nat → Bool, ∀ x ∈ [0, 1, 2], dec (demoE x) = demoA x := by
  intro ⟨dec, h⟩
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have he : demoE 0 = demoE 1 := by decide
  rw [he, h1] at h0
  exact absurd h0 (by decide)

/-- Duplicate-freeness is needed in the counting floor: `[0, 0]` is covered by one code but has
two entries. -/
theorem cover_needs_ND :
    (∀ v ∈ ([0, 0] : List Nat), ∃ c, c < 1 ∧ (fun _ => some 0) c = some v) ∧
    ¬ ([0, 0] : List Nat).length ≤ 1 :=
  ⟨by decide, by decide⟩

/-! ### The 216 legacy cases, decided -/

/-- All lists of length `n` over `0, ..., k - 1`. -/
def tuples (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range k).flatMap fun a => (tuples k n).map (a :: ·)

/-- Joint fibre constancy of `q` under `(c, side)` on the domain `0, 1, 2`, as a Bool check. -/
def jointConst (c q side : List Nat) : Bool :=
  [0, 1, 2].all fun i => [0, 1, 2].all fun j =>
    !(c.getD i 0 == c.getD j 0 && side.getD i 0 == side.getD j 0) || q.getD i 0 == q.getD j 0

/-- Independent brute force: the least `bits ≤ 2` for which some assignment of side values
below `2^bits` makes `q` jointly fibre constant (`3` if none). -/
def bruteMin (c q : List Nat) : Nat :=
  if (tuples 1 3).any (jointConst c q) then 0
  else if (tuples 2 3).any (jointConst c q) then 1
  else if (tuples 4 3).any (jointConst c q) then 2 else 3

/-- The legacy exhaustive check: for all `2^3` summaries and `3^3` questions on a three-point
domain, `minSideBits` equals the brute-force minimum. -/
theorem exhaustive_216 :
    (tuples 2 3).length * (tuples 3 3).length = 216 ∧
    ((tuples 2 3).all fun c => (tuples 3 3).all fun q =>
      minSideBits [0, 1, 2] (fun i => c.getD i 0) (fun i => q.getD i 0) == bruteMin c q) = true := by
  decide

end SideRecordMinimum
