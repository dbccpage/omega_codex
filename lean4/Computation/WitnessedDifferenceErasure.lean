import Computation.TagColouring
import Computation.SATGraphGadgets

/-!
# Witnessed-Difference Erasure, Punctured-Fano Compression, and Monotone NAE Reduction

Sources:
* Seed formalization `experiments/computation/witnessed_difference_erasure/sources/WitnessedDifferenceErasure_seed.lean`
  (Lean 4.33.0, core-only, zero axioms: `Report`, `Mixed`, `Marked`, `forget_marks`, `six`,
  `six_forces_agreement`, `six_realizes_agreement`, `boundary_iff`, `replace_in_context`,
  `seven_impossible`, `extensionCount`, `extension_count`).
* Omega Codex `Computation.TagColouring` (DER-192) and `WitnessedDifference.SignedGraphBalance` (DER-155)
  for the 1-bit-witnessed bipartiteness / Z/2 gauge equivalence.
* Omega Codex `Computation.LocalTableau` (OWE-52) and `Computation.SATGraphGadgets` (OWE-53)
  for the reduction from clocked nondeterministic machines through signed NAE-3-SAT to pure
  monotone 3-occurrence difference reports (using the punctured-Fano negation gadget).

Layer: formal distinction and structural compression on finite two-pole difference reports.
No claim is made about OWE-51 (P versus NP); the reduction shows only that deciding compatibility
of erased 3-occurrence difference reports captures clocked machine acceptance, whereas retaining
one witness bit per report reduces compatibility to Z/2 signed-graph balance (bipartiteness).
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.WitnessedDifferenceErasure

open OmegaCodex.Computation
open WitnessedDifference.SignedGraphBalance

/-! ## Part 1. Core witness-erasure definitions and Fano seed (axiom-free) -/

structure Report (α : Type) where
  anchor : α
  left : α
  right : α
  deriving DecidableEq, Repr

/-- An erased 3-occurrence difference report: not all three readings coincide. -/
def Mixed {α : Type} (readout : α → Bool) (row : Report α) : Prop :=
  readout row.anchor ≠ readout row.left ∨ readout row.anchor ≠ readout row.right

/-- A 1-bit-witnessed difference report selecting which pair with `anchor` differs. -/
def Marked {α : Type} (readout : α → Bool) (row : Report α) (selectRight : Bool) : Prop :=
  if selectRight then readout row.anchor ≠ readout row.right else readout row.anchor ≠ readout row.left

private theorem choose_mark (a b c : Bool) :
    (a ≠ b ∨ a ≠ c) → (if a == b then a ≠ c else a ≠ b) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem drop_mark (a b c selectRight : Bool) :
    (if selectRight then a ≠ c else a ≠ b) → (a ≠ b ∨ a ≠ c) := by
  cases selectRight
  · exact Or.inl
  · exact Or.inr

/-- Erasing the one-bit witness per report preserves existence of a compatible two-pole readout
    iff one existentially quantifies over the erased witness bits. -/
theorem forget_marks {α : Type} {n : Nat} (rows : Fin n → Report α) :
    (∃ readout : α → Bool, ∀ i, Mixed readout (rows i)) ↔
      ∃ mark : Fin n → Bool, ∃ readout : α → Bool, ∀ i, Marked readout (rows i) (mark i) := by
  constructor
  · intro ⟨readout, mixed⟩
    let mark (i : Fin n) := readout (rows i).anchor == readout (rows i).left
    refine ⟨mark, readout, ?_⟩
    intro i
    exact choose_mark _ _ _ (mixed i)
  · intro ⟨mark, readout, h⟩
    refine ⟨readout, ?_⟩
    intro i
    exact drop_mark _ _ _ (mark i) (h i)

def mixedBit (a b c : Bool) : Bool := (a != b) || (a != c)

theorem mixedBit_iff {α : Type} (readout : α → Bool) (r : Report α) :
    mixedBit (readout r.anchor) (readout r.left) (readout r.right) = true ↔ Mixed readout r := by
  unfold mixedBit Mixed
  cases readout r.anchor <;> cases readout r.left <;> cases readout r.right <;> decide

theorem mixedBit_eq_nae (a b c : Bool) :
    mixedBit a b c = SATGraphGadgets.nae a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- The six surviving reports of the Fano plane with boundary triple `(a, b, c)` removed. -/
def six (a b c u v w z : Bool) : Bool :=
  mixedBit a u v && mixedBit a w z &&
  mixedBit b u w && mixedBit b v z &&
  mixedBit c u z && mixedBit c v w

theorem six_forces_agreement (a b c u v w z : Bool) :
    six a b c u v w z = true → a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> cases z <;> decide

theorem six_realizes_agreement (a : Bool) :
    six a a a (!a) (!a) (!a) (!a) = true := by
  cases a <;> decide

theorem boundary_iff (a b c : Bool) :
    (∃ u v w z : Bool, six a b c u v w z = true) ↔ a = b ∧ b = c := by
  constructor
  · intro ⟨u, v, w, z, h⟩
    exact six_forces_agreement a b c u v w z h
  · intro ⟨rfl, rfl⟩
    exact ⟨_, _, _, _, six_realizes_agreement _⟩

theorem replace_in_context (outside : Bool → Bool → Bool → Prop) (a b c : Bool) :
    (∃ u v w z : Bool, outside a b c ∧ six a b c u v w z = true) ↔
      outside a b c ∧ a = b ∧ b = c := by
  constructor
  · intro ⟨u, v, w, z, h, yes⟩
    exact ⟨h, (boundary_iff a b c).mp ⟨u, v, w, z, yes⟩⟩
  · intro ⟨h, same⟩
    obtain ⟨u, v, w, z, yes⟩ := (boundary_iff a b c).mpr same
    exact ⟨u, v, w, z, h, yes⟩

theorem seven_impossible (a b c u v w z : Bool) :
    ¬ (six a b c u v w z = true ∧ mixedBit a b c = true) := by
  intro ⟨h, mixed⟩
  obtain ⟨rfl, rfl⟩ := six_forces_agreement _ _ _ _ _ _ _ h
  cases a <;> contradiction

def extensionCount (a b c : Bool) : Nat :=
  let bits := [false, true]
  let values := bits.flatMap fun u => bits.flatMap fun v =>
    bits.flatMap fun w => bits.map fun z => six a b c u v w z
  (values.filter id).length

theorem extension_count (a b c : Bool) :
    extensionCount a b c = (if a = b ∧ b = c then 5 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## Part 2. Hypergraph report-list replacement and exact x5 counting compression -/

def AllMixed {α : Type} (readout : α → Bool) (rs : List (Report α)) : Prop :=
  ∀ r ∈ rs, Mixed readout r

theorem allMixed_append {α : Type} (readout : α → Bool) (rs₁ rs₂ : List (Report α)) :
    AllMixed readout (rs₁ ++ rs₂) ↔ AllMixed readout rs₁ ∧ AllMixed readout rs₂ := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append_left rs₂ hr),
           fun r hr => h r (List.mem_append_right rs₁ hr)⟩
  · rintro ⟨h₁, h₂⟩ r hr
    rcases List.mem_append.mp hr with hr₁ | hr₂
    · exact h₁ r hr₁
    · exact h₂ r hr₂

def fanoPatch {α : Type} (a b c u v w z : α) : List (Report α) :=
  [⟨a, u, v⟩, ⟨a, w, z⟩, ⟨b, u, w⟩, ⟨b, v, z⟩, ⟨c, u, z⟩, ⟨c, v, w⟩]

def fanoComplete {α : Type} (a b c u v w z : α) : List (Report α) :=
  ⟨a, b, c⟩ :: fanoPatch a b c u v w z

theorem fanoPatch_iff_six {α : Type} (readout : α → Bool) (a b c u v w z : α) :
    AllMixed readout (fanoPatch a b c u v w z) ↔
      six (readout a) (readout b) (readout c) (readout u) (readout v) (readout w) (readout z) = true := by
  unfold AllMixed fanoPatch six
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Bool.and_eq_true, ← mixedBit_iff, and_assoc]

theorem fanoComplete_unsat {α : Type} (a b c u v w z : α) :
    ¬ ∃ readout : α → Bool, AllMixed readout (fanoComplete a b c u v w z) := by
  rintro ⟨readout, h⟩
  have h7 : Mixed readout ⟨a, b, c⟩ := h ⟨a, b, c⟩ (List.mem_cons_self ..)
  have h6 : AllMixed readout (fanoPatch a b c u v w z) :=
    fun r hr => h r (List.mem_cons_of_mem _ hr)
  exact seven_impossible _ _ _ _ _ _ _
    ⟨(fanoPatch_iff_six readout a b c u v w z).mp h6, (mixedBit_iff readout ⟨a, b, c⟩).mpr h7⟩

def PortIn {α : Type} (x : α) (r : Report α) : Prop :=
  x = r.anchor ∨ x = r.left ∨ x = r.right

def FreshIn {α : Type} (x : α) (rs : List (Report α)) : Prop :=
  ∀ r ∈ rs, ¬ PortIn x r

def mergePort {α : Type} [DecidableEq α] (a b c x : α) : α :=
  if x = b ∨ x = c then a else x

def mergeReport {α : Type} [DecidableEq α] (a b c : α) (r : Report α) : Report α :=
  ⟨mergePort a b c r.anchor, mergePort a b c r.left, mergePort a b c r.right⟩

theorem mergePort_eq_of_agree {α : Type} [DecidableEq α] (readout : α → Bool) {a b c : α}
    (hab : readout a = readout b) (hbc : readout b = readout c) (x : α) :
    readout (mergePort a b c x) = readout x := by
  unfold mergePort
  split
  · rename_i h
    rcases h with rfl | rfl
    · exact hab
    · exact hab.trans hbc
  · rfl

/-- Replacing a punctured-Fano patch with fresh interior ports by merging its three boundary ports
    preserves compatibility identically in any ambient report list. -/
theorem replace_fano_in_reports {α : Type} [DecidableEq α]
    (a b c u v w z : α) (outside : List (Report α))
    (hu_a : u ≠ a) (hu_b : u ≠ b) (hu_c : u ≠ c)
    (hv_a : v ≠ a) (hv_b : v ≠ b) (hv_c : v ≠ c)
    (hw_a : w ≠ a) (hw_b : w ≠ b) (hw_c : w ≠ c)
    (hz_a : z ≠ a) (hz_b : z ≠ b) (hz_c : z ≠ c)
    (hfu : FreshIn u outside) (hfv : FreshIn v outside)
    (hfw : FreshIn w outside) (hfz : FreshIn z outside) :
    (∃ readout : α → Bool, AllMixed readout (fanoPatch a b c u v w z ++ outside)) ↔
      (∃ readout : α → Bool, AllMixed readout (outside.map (mergeReport a b c))) := by
  constructor
  · rintro ⟨readout, h⟩
    obtain ⟨h6, hout⟩ := (allMixed_append readout _ _).mp h
    obtain ⟨hab, hbc⟩ := six_forces_agreement _ _ _ _ _ _ _ ((fanoPatch_iff_six ..).mp h6)
    refine ⟨readout, ?_⟩
    intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    have hm := hout r₀ hr₀
    unfold Mixed mergeReport
    rw [mergePort_eq_of_agree readout hab hbc r₀.anchor,
        mergePort_eq_of_agree readout hab hbc r₀.left,
        mergePort_eq_of_agree readout hab hbc r₀.right]
    exact hm
  · rintro ⟨readout, hout⟩
    let r' : α → Bool := fun x =>
      if x = u ∨ x = v ∨ x = w ∨ x = z then !(readout a) else readout (mergePort a b c x)
    have h_a : r' a = readout a := by
      have hn : ¬ (a = u ∨ a = v ∨ a = w ∨ a = z) := by
        rintro (rfl | rfl | rfl | rfl) <;> contradiction
      simp only [r', hn, if_false, mergePort]
      split <;> rfl
    have h_b : r' b = readout a := by
      have hn : ¬ (b = u ∨ b = v ∨ b = w ∨ b = z) := by
        rintro (rfl | rfl | rfl | rfl) <;> contradiction
      simp [r', hn, mergePort]
    have h_c : r' c = readout a := by
      have hn : ¬ (c = u ∨ c = v ∨ c = w ∨ c = z) := by
        rintro (rfl | rfl | rfl | rfl) <;> contradiction
      simp [r', hn, mergePort]
    have h_u : r' u = !(readout a) := by simp [r']
    have h_v : r' v = !(readout a) := by simp [r']
    have h_w : r' w = !(readout a) := by simp [r']
    have h_z : r' z = !(readout a) := by simp [r']
    refine ⟨r', (allMixed_append r' _ _).mpr ⟨?_, ?_⟩⟩
    · rw [fanoPatch_iff_six, h_a, h_b, h_c, h_u, h_v, h_w, h_z]
      exact six_realizes_agreement (readout a)
    · intro r hr
      have hm := hout (mergeReport a b c r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
      have notInt (x : α) (hx : PortIn x r) : ¬ (x = u ∨ x = v ∨ x = w ∨ x = z) := by
        rintro (rfl | rfl | rfl | rfl)
        · exact hfu r hr hx
        · exact hfv r hr hx
        · exact hfw r hr hx
        · exact hfz r hr hx
      have eqAt (x : α) (hx : PortIn x r) : r' x = readout (mergePort a b c x) := by
        simp [r', notInt x hx]
      unfold Mixed
      rw [eqAt r.anchor (Or.inl rfl),
          eqAt r.left (Or.inr (Or.inl rfl)),
          eqAt r.right (Or.inr (Or.inr rfl))]
      exact hm

/-- Exact finite enumeration of all `2^n` Boolean assignments of length `n`. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap fun env => [env ++ [false], env ++ [true]]

def evalList (env : List Bool) (i : Nat) : Bool := env.getD i false

def checkAllMixed (env : List Bool) (rs : List (Report Nat)) : Bool :=
  rs.all fun r => mixedBit (evalList env r.anchor) (evalList env r.left) (evalList env r.right)

def countModels (n : Nat) (rs : List (Report Nat)) : Nat :=
  ((allBits n).filter fun env => checkAllMixed env rs).length

private theorem flatMap_filter_length {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    ((xs.flatMap f).filter p).length = (xs.map fun x => ((f x).filter p).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih]

private theorem allBits_add_four (n : Nat) :
    allBits (n + 4) =
      (allBits n).flatMap fun env =>
        let bits := [false, true]
        bits.flatMap fun u => bits.flatMap fun v =>
          bits.flatMap fun w => bits.map fun z => env ++ [u, v, w, z] := by
  simp only [allBits, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append]

private theorem allBits_length (n : Nat) : ∀ env ∈ allBits n, env.length = n := by
  induction n with
  | zero =>
    intro env h
    simp only [allBits, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    rfl
  | succ n ih =>
    intro env h
    obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp h
    have hl := ih e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [hl]

private theorem getD_append_left {env ext : List Bool} {i : Nat} (hi : i < env.length) :
    (env ++ ext).getD i false = env.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_four (env : List Bool) (u v w z : Bool) :
    evalList (env ++ [u, v, w, z]) env.length = u ∧
    evalList (env ++ [u, v, w, z]) (env.length + 1) = v ∧
    evalList (env ++ [u, v, w, z]) (env.length + 2) = w ∧
    evalList (env ++ [u, v, w, z]) (env.length + 3) = z := by
  unfold evalList
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [List.getD_eq_getElem?_getD]

private theorem checkAllMixed_append_lt {env ext : List Bool} {rs : List (Report Nat)}
    (hb : ∀ r ∈ rs, r.anchor < env.length ∧ r.left < env.length ∧ r.right < env.length) :
    checkAllMixed (env ++ ext) rs = checkAllMixed env rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hb r (List.mem_cons_self ..)
    have hrs := fun r' hr' => hb r' (List.mem_cons_of_mem _ hr')
    simp only [checkAllMixed, List.all_cons, evalList,
      getD_append_left hr.1, getD_append_left hr.2.1, getD_append_left hr.2.2]
    exact congrArg _ (ih hrs)

private theorem block_count_eq (ok a b c : Bool) :
    let bits := [false, true]
    ((bits.flatMap fun u => bits.flatMap fun v =>
      bits.flatMap fun w => bits.map fun z =>
        six a b c u v w z && ok).filter id).length =
      if (ok && (a == b) && (b == c)) = true then 5 else 0 := by
  cases ok <;> cases a <;> cases b <;> cases c <;> decide

private theorem sum_if_five {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map fun x => if p x = true then 5 else 0).sum = 5 * (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, Nat.mul_succ, Nat.add_comm]

private theorem filter_length_eq_of_eq {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → Bool)
    (h : xs.map p = ys.map q) : (xs.filter p).length = (ys.filter q).length := by
  have aux {γ : Type} (zs : List γ) (r : γ → Bool) :
      (zs.filter r).length = ((zs.map r).filter id).length := by
    induction zs with
    | nil => rfl
    | cons z zs ih => cases hr : r z <;> simp [hr, ih]
  rw [aux xs p, aux ys q, h]

/-- Exact multiplicative x5 counting compression for any finite ambient report list `outside`
    supported on ports `< n` when a punctured-Fano patch is attached on boundary ports `a, b, c < n`
    with fresh interior ports `n, n+1, n+2, n+3`. -/
theorem countModels_fano_compression (n a b c : Nat) (outside : List (Report Nat))
    (ha : a < n) (hb : b < n) (hc : c < n)
    (hout : ∀ r ∈ outside, r.anchor < n ∧ r.left < n ∧ r.right < n) :
    countModels (n + 4) (fanoPatch a b c n (n + 1) (n + 2) (n + 3) ++ outside) =
      5 * ((allBits n).filter fun env =>
        checkAllMixed env outside &&
        (evalList env a == evalList env b) &&
        (evalList env b == evalList env c)).length := by
  unfold countModels
  rw [allBits_add_four, flatMap_filter_length]
  have hmap :
      ((allBits n).map fun env =>
        ((([false, true].flatMap fun u => [false, true].flatMap fun v =>
          [false, true].flatMap fun w => [false, true].map fun z => env ++ [u, v, w, z]).filter
          fun full => checkAllMixed full (fanoPatch a b c n (n + 1) (n + 2) (n + 3) ++ outside)).length)) =
      ((allBits n).map fun env =>
        if (checkAllMixed env outside &&
            (evalList env a == evalList env b) &&
            (evalList env b == evalList env c)) = true then 5 else 0) := by
    apply List.map_congr_left
    intro env henv
    have hlen : env.length = n := allBits_length n env henv
    have hsub : ∀ u v w z : Bool,
        checkAllMixed (env ++ [u, v, w, z]) (fanoPatch a b c n (n + 1) (n + 2) (n + 3) ++ outside) =
          (six (evalList env a) (evalList env b) (evalList env c) u v w z &&
            checkAllMixed env outside) := by
      intro u v w z
      have h4 := getD_append_four env u v w z
      rw [hlen] at h4
      have hpa : evalList (env ++ [u, v, w, z]) a = evalList env a :=
        getD_append_left (hlen.symm ▸ ha)
      have hpb : evalList (env ++ [u, v, w, z]) b = evalList env b :=
        getD_append_left (hlen.symm ▸ hb)
      have hpc : evalList (env ++ [u, v, w, z]) c = evalList env c :=
        getD_append_left (hlen.symm ▸ hc)
      have hout' : checkAllMixed (env ++ [u, v, w, z]) outside = checkAllMixed env outside :=
        checkAllMixed_append_lt (fun r hr => by rw [hlen]; exact hout r hr)
      have hpatch : checkAllMixed (env ++ [u, v, w, z]) (fanoPatch a b c n (n + 1) (n + 2) (n + 3)) =
          six (evalList env a) (evalList env b) (evalList env c) u v w z := by
        simp only [checkAllMixed, fanoPatch, List.all_cons, List.all_nil, Bool.and_true,
          six, hpa, hpb, hpc, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, Bool.and_assoc]
      unfold checkAllMixed
      rw [List.all_append]
      change (checkAllMixed (env ++ [u, v, w, z]) (fanoPatch a b c n (n + 1) (n + 2) (n + 3)) &&
          checkAllMixed (env ++ [u, v, w, z]) outside) = _
      rw [hpatch, hout']
      rfl
    have hfilt :
        ((([false, true].flatMap fun u => [false, true].flatMap fun v =>
          [false, true].flatMap fun w => [false, true].map fun z => env ++ [u, v, w, z]).filter
          fun full => checkAllMixed full (fanoPatch a b c n (n + 1) (n + 2) (n + 3) ++ outside)).length) =
        ((([false, true].flatMap fun u => [false, true].flatMap fun v =>
          [false, true].flatMap fun w => [false, true].map fun z =>
            six (evalList env a) (evalList env b) (evalList env c) u v w z &&
              checkAllMixed env outside).filter id).length) := by
      apply filter_length_eq_of_eq
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, List.cons_append, List.nil_append, hsub, id]
    rw [hfilt]
    exact block_count_eq (checkAllMixed env outside) (evalList env a) (evalList env b) (evalList env c)
  rw [hmap]
  exact sum_if_five (allBits n) _

/-! ## Part 3. Retained 1-bit witness = bipartiteness / Z/2 gauge (DER-155 & DER-192) -/

def markedEdge {α : Type} (r : Report α) (selectRight : Bool) : α × α :=
  if selectRight then (r.anchor, r.right) else (r.anchor, r.left)

def markedEdges {α : Type} (pairs : List (Report α × Bool)) : List (α × α) :=
  pairs.map fun p => markedEdge p.1 p.2

private theorem xor_eq_true_iff_ne (a b : Bool) : (a ^^ b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- Retaining the 1-bit witness per report makes compatibility identical to Z/2 signed-graph
    balance on the all-negative edge list (`TagColouring.negSign`), hence to graph 2-colourability
    (bipartiteness) and absence of odd closed walks (`SignedGraphBalance.gauge_iff_even_closed`). -/
theorem marked_iff_gauge (readout : Nat → Bool) (pairs : List (Report Nat × Bool)) :
    (∀ p ∈ pairs, Marked readout p.1 p.2) ↔
      Gauge (TagColouring.negSign (markedEdges pairs)) readout := by
  unfold Gauge TagColouring.negSign markedEdges
  constructor
  · intro h e he
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hm := h q hq
    subst hpe
    rcases q with ⟨r, sel⟩
    unfold Marked at hm
    unfold markedEdge
    cases sel
    · exact (xor_eq_true_iff_ne _ _).mpr hm
    · exact (xor_eq_true_iff_ne _ _).mpr hm
  · intro hg p hp
    have hmem : Edge.mk (markedEdge p.1 p.2).1 (markedEdge p.1 p.2).2 true ∈
        (pairs.map fun q => markedEdge q.1 q.2).map (fun e => Edge.mk e.1 e.2 true) := by
      exact List.mem_map.mpr ⟨markedEdge p.1 p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
    have he := hg _ hmem
    rcases p with ⟨r, sel⟩
    unfold markedEdge at he
    unfold Marked
    cases sel
    · exact (xor_eq_true_iff_ne _ _).mp he
    · exact (xor_eq_true_iff_ne _ _).mp he

/-- Direct corollary via `TagColouring.colourable_two_iff_gauge`: on well-formed vertex indices
    `< n`, a 1-bit-marked report family is compatible iff its witnessed graph is 2-colourable
    (bipartite). -/
theorem marked_sat_iff_two_colourable (n : Nat) (pairs : List (Report Nat × Bool))
    (hwf : TagColouring.WF n (markedEdges pairs)) :
    (∃ readout : Nat → Bool, ∀ p ∈ pairs, Marked readout p.1 p.2) ↔
      TagColouring.Colourable n 2 (markedEdges pairs) := by
  constructor
  · rintro ⟨readout, h⟩
    exact (TagColouring.colourable_two_iff_gauge n (markedEdges pairs) hwf).mpr
      ⟨readout, (marked_iff_gauge readout pairs).mp h⟩
  · intro hc
    obtain ⟨readout, hg⟩ := (TagColouring.colourable_two_iff_gauge n (markedEdges pairs) hwf).mp hc
    exact ⟨readout, (marked_iff_gauge readout pairs).mpr hg⟩

/-- Direct corollary via `SignedGraphBalance.even_of_gauge`: any odd closed walk in the witnessed
    graph obstructs compatibility of a 1-bit-marked report family. -/
theorem marked_sat_implies_even_closed (pairs : List (Report Nat × Bool)) :
    (∃ readout : Nat → Bool, ∀ p ∈ pairs, Marked readout p.1 p.2) →
      EvenClosed (TagColouring.negSign (markedEdges pairs)) := by
  rintro ⟨readout, h⟩
  exact even_of_gauge _ readout ((marked_iff_gauge readout pairs).mp h)

/-! ## Part 4. Erased witness captures clocked nondeterministic machines (`LocalTableau` -> Monotone NAE) -/

/-- Port carrier for eliminating negations from signed NAE-3-SAT using one punctured-Fano
    negation gadget per variable. -/
inductive MonoPort (α : Type) where
  | lit (l : SATGraphGadgets.Lit α)
  | dup (x : α) (k : Fin 2)
  | fano (x : α) (j : Fin 4)
  deriving DecidableEq

/-- Seven pure monotone 3-occurrence reports on 8 distinct ports that force opposite poles on
    `.lit (x, true)` and `.lit (x, false)` while remaining strictly 3-uniform and linear. -/
def negGadget {α : Type} (x : α) : List (Report (MonoPort α)) :=
  Report.mk (.lit (x, true)) (.dup x 0) (.lit (x, false)) ::
    fanoPatch (.lit (x, true)) (.dup x 0) (.dup x 1)
      (.fano x 0) (.fano x 1) (.fano x 2) (.fano x 3)

theorem negGadget_length {α : Type} (x : α) : (negGadget x).length = 7 := rfl

theorem negGadget_forces_opposite {α : Type} (r : MonoPort α → Bool) (x : α)
    (h : AllMixed r (negGadget x)) :
    r (.lit (x, false)) = !(r (.lit (x, true))) := by
  have hneg : Mixed r ⟨.lit (x, true), .dup x 0, .lit (x, false)⟩ :=
    h _ (List.mem_cons_self ..)
  have h6 : AllMixed r (fanoPatch (.lit (x, true)) (.dup x 0) (.dup x 1)
      (.fano x 0) (.fano x 1) (.fano x 2) (.fano x 3)) :=
    fun row hrow => h row (List.mem_cons_of_mem _ hrow)
  obtain ⟨heq, _⟩ := six_forces_agreement _ _ _ _ _ _ _ ((fanoPatch_iff_six ..).mp h6)
  unfold Mixed at hneg
  rw [← heq] at hneg
  cases ht : r (.lit (x, true)) <;> cases hf : r (.lit (x, false)) <;> simp_all

def liftAssignment {α : Type} (b : α → Bool) : MonoPort α → Bool
  | .lit (x, true) => b x
  | .lit (x, false) => !(b x)
  | .dup x _ => b x
  | .fano x _ => !(b x)

theorem negGadget_satisfied_by_lift {α : Type} (b : α → Bool) (x : α) :
    AllMixed (liftAssignment b) (negGadget x) := by
  intro row hrow
  rcases List.mem_cons.mp hrow with rfl | h6
  · unfold Mixed liftAssignment
    cases hb : b x <;> simp [hb]
  · exact (fanoPatch_iff_six (liftAssignment b) (.lit (x, true)) (.dup x 0) (.dup x 1)
      (.fano x 0) (.fano x 1) (.fano x 2) (.fano x 3)).mpr
      (six_realizes_agreement (b x)) row h6

def tripleToMonotone {α : Type} (t : SATGraphGadgets.Triple α) : List (Report (MonoPort α)) :=
  Report.mk (.lit t.1) (.lit t.2.1) (.lit t.2.2) ::
    (negGadget t.1.1 ++ negGadget t.2.1.1 ++ negGadget t.2.2.1)

def signedToMonotone {α : Type} (ts : List (SATGraphGadgets.Triple α)) : List (Report (MonoPort α)) :=
  ts.flatMap tripleToMonotone

theorem tripleToMonotone_length {α : Type} (t : SATGraphGadgets.Triple α) :
    (tripleToMonotone t).length = 22 := rfl

theorem signedToMonotone_length {α : Type} (ts : List (SATGraphGadgets.Triple α)) :
    (signedToMonotone ts).length = 22 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold signedToMonotone at *
    simp only [List.flatMap_cons, List.length_append, tripleToMonotone_length, ih,
      List.length_cons, Nat.mul_succ]
    omega

private theorem liftAssignment_lit {α : Type} (b : α → Bool) (l : SATGraphGadgets.Lit α) :
    liftAssignment b (.lit l) = SATGraphGadgets.val b l := by
  rcases l with ⟨x, pol⟩
  cases pol <;> rfl

private theorem val_from_opposite {α : Type} (r : MonoPort α → Bool) (l : SATGraphGadgets.Lit α)
    (hopp : r (.lit (l.1, false)) = !(r (.lit (l.1, true)))) :
    SATGraphGadgets.val (fun x => r (.lit (x, true))) l = r (.lit l) := by
  rcases l with ⟨x, pol⟩
  cases pol
  · exact hopp.symm
  · rfl

/-- Pure monotone 3-occurrence difference reports (fixed two poles, no negations) are
    equisatisfiable with signed NAE-3-SAT (`SATGraphGadgets.holds`) with exact 22x linear size. -/
theorem signed_nae_iff_monotone_mixed {α : Type} (ts : List (SATGraphGadgets.Triple α)) :
    (∃ b : α → Bool, ∀ t ∈ ts, SATGraphGadgets.holds b t) ↔
      (∃ r : MonoPort α → Bool, AllMixed r (signedToMonotone ts)) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨liftAssignment b, ?_⟩
    intro row hrow
    obtain ⟨t, ht, hmt⟩ := List.mem_flatMap.mp hrow
    rcases List.mem_cons.mp hmt with rfl | hrest
    · have hholds := hb t ht
      unfold SATGraphGadgets.holds at hholds
      rw [← mixedBit_iff, liftAssignment_lit, liftAssignment_lit, liftAssignment_lit,
          mixedBit_eq_nae]
      exact hholds
    · simp only [List.mem_append] at hrest
      rcases hrest with (h1 | h2) | h3
      · exact negGadget_satisfied_by_lift b t.1.1 row h1
      · exact negGadget_satisfied_by_lift b t.2.1.1 row h2
      · exact negGadget_satisfied_by_lift b t.2.2.1 row h3
  · rintro ⟨r, hr⟩
    refine ⟨fun x => r (.lit (x, true)), ?_⟩
    intro t ht
    have hall : AllMixed r (tripleToMonotone t) :=
      fun row hrow => hr row (List.mem_flatMap.mpr ⟨t, ht, hrow⟩)
    have hmain : Mixed r ⟨.lit t.1, .lit t.2.1, .lit t.2.2⟩ :=
      hall _ (List.mem_cons_self ..)
    have hrest : AllMixed r (negGadget t.1.1 ++ negGadget t.2.1.1 ++ negGadget t.2.2.1) :=
      fun row hrow => hall row (List.mem_cons_of_mem _ hrow)
    obtain ⟨h12, h3⟩ := (allMixed_append r _ _).mp hrest
    obtain ⟨h1, h2⟩ := (allMixed_append r _ _).mp h12
    have opp1 := negGadget_forces_opposite r t.1.1 h1
    have opp2 := negGadget_forces_opposite r t.2.1.1 h2
    have opp3 := negGadget_forces_opposite r t.2.2.1 h3
    unfold SATGraphGadgets.holds
    rw [val_from_opposite r t.1 opp1, val_from_opposite r t.2.1 opp2,
        val_from_opposite r t.2.2 opp3, ← mixedBit_eq_nae]
    exact (mixedBit_iff r _).mpr hmain

/-- End-to-end core-only reduction from clocked nondeterministic machine acceptance
    (`LocalTableau.Machine`) through CNF and signed NAE-3-SAT to pure monotone witnessed-difference
    erasure (`AllMixed`). -/
theorem local_machine_iff_monotone_mixed {w : Nat} (m : LocalTableau.Machine w)
    (s : Fin w → Bool) (t : Nat) :
    (∃ choices, LocalTableau.run m s choices t m.accept = true) ↔
      ∃ r : MonoPort (SATGraphGadgets.Wire (LocalTableau.Var w)) → Bool,
        AllMixed r (signedToMonotone (SATGraphGadgets.clauses (LocalTableau.formula m s t))) := by
  have h1 := (LocalTableau.tableau_iff m s t).symm
  simp only [SATGraphGadgets.tableau_sat] at h1
  exact h1.trans ((SATGraphGadgets.cnf_to_nae _).trans (signed_nae_iff_monotone_mixed _))

/-! ## Part 5. Strict 3-uniformity and linearity of `negGadget` (at most 1 shared port per pair) -/

def portsOf {α : Type} (r : Report α) : List α := [r.anchor, r.left, r.right]

def DistinctPorts {α : Type} (r : Report α) : Prop :=
  r.anchor ≠ r.left ∧ r.anchor ≠ r.right ∧ r.left ≠ r.right

def OverlapAtMostOne {α : Type} [DecidableEq α] (r₁ r₂ : Report α) : Bool :=
  ((portsOf r₁).filter fun x => (portsOf r₂).contains x).length ≤ 1

def negGadgetAt {α : Type} (x : α) : Fin 7 → Report (MonoPort α)
  | ⟨0, _⟩ => ⟨.lit (x, true), .dup x 0, .lit (x, false)⟩
  | ⟨1, _⟩ => ⟨.lit (x, true), .fano x 0, .fano x 1⟩
  | ⟨2, _⟩ => ⟨.lit (x, true), .fano x 2, .fano x 3⟩
  | ⟨3, _⟩ => ⟨.dup x 0, .fano x 0, .fano x 2⟩
  | ⟨4, _⟩ => ⟨.dup x 0, .fano x 1, .fano x 3⟩
  | ⟨5, _⟩ => ⟨.dup x 1, .fano x 0, .fano x 3⟩
  | ⟨6, _⟩ => ⟨.dup x 1, .fano x 1, .fano x 2⟩

theorem negGadget_eq_ofFn {α : Type} (x : α) :
    List.ofFn (negGadgetAt x) = negGadget x := rfl

private theorem negGadgetAt_distinct {α : Type} (x : α) (i : Fin 7) :
    DistinctPorts (negGadgetAt x i) := by
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    simp [negGadgetAt, DistinctPorts]

private theorem negGadgetAt_linear {α : Type} [DecidableEq α] (x : α) (i j : Fin 7) (hij : i ≠ j) :
    OverlapAtMostOne (negGadgetAt x i) (negGadgetAt x j) = true := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hne : i ≠ j := fun h => hij (Fin.ext h)
  match i, hi, j, hj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ | 6, _, 6, _ =>
    exact absurd rfl hne
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _ | 4, _, 6, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 6, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ =>
    simp [negGadgetAt, OverlapAtMostOne, portsOf]

/-- Every report in `negGadget x` has three distinct ports, and every pair of distinct reports in
    `negGadget x` overlaps in at most one port (strict linearity preserved by the erased Fano line). -/
theorem negGadget_uniform_and_linear {α : Type} [DecidableEq α] (x : α) :
    (∀ i : Fin 7, DistinctPorts (negGadgetAt x i)) ∧
    (∀ i j : Fin 7, i ≠ j → OverlapAtMostOne (negGadgetAt x i) (negGadgetAt x j) = true) :=
  ⟨negGadgetAt_distinct x, negGadgetAt_linear x⟩

end OmegaCodex.Computation.WitnessedDifferenceErasure
