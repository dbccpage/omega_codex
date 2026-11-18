import WitnessedDifference.SignedGraphBalance

/-!
# Tags, colourings, the apex reduction and the frustration index of the all-negative signing

Source: Omega Codex atlas at revision `416cd75994001b7f4e0c30de1b728c6dbdd88215` (the two files
were last changed at `a3bf192c1471f4ac98f5b65a3b144a76bce3c269`). Paths used:
* `atlas/090_computation_complexity_pvnp/p_vs_np_and_eth_from_genesis.md`, Section 3
  (Proposition 3.1 and the apex remark of Conditional 3.2) and Section 4.2 (Proposition 4.3;
  Proposition 4.2, the switching normal form and the class count `2^(|E|-|V|+c)`, is cited for
  context and not carried);
* `atlas/090_computation_complexity_pvnp/checks/complexity_checks.py` (`tag_exists`,
  `chromatic_number`, `bipartite`, `check_tags`, `frustration_index`, `max_cut`,
  `check_frustration_maxcut`).
The TFQM clone at `fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d` has no copy of these files and no
Lean for them; the atlas states them as Prose plus Imported. This module is a Lean 4.33 core-only
reconstruction of the statements, not a copy. Balance and cycle parity are not re-derived: they are
imported from `WitnessedDifference.SignedGraphBalance` (DER-155).

Layer: formal distinction (a b-bit tag and a 2^b-colouring are the same data under explicit
coding maps) and structural obstruction (odd closed walks block one-bit tags; the apex
reduction; the frustration identity). It is not a complexity statement: no running time is
measured and nothing about P versus NP or ETH is claimed.

Carrier. Vertices are `Nat`; a graph is `n` with an edge list `es : List (Nat × Nat)` (loops
and repeated edges allowed). A proper `k`-colouring is `c : Nat → Nat` with `c v < k` for every
`v < n` and `c u ≠ c v` on every edge; a `b`-bit tag is `t : Nat → List Bool` with
`(t v).length = b` for every `v < n` and `t u ≠ t v` on every edge. Vertices at or above `n`
carry no palette bound (in both notions alike), so edges leaving `range n` behave as edges to
vertices with unbounded palettes; `WF n es` (every endpoint below `n`) is a hypothesis exactly
where it is needed, each time with a countermodel.

Theorems.
* Coding: `val` (little-endian value of a bit list), `bits b m` (the `b` low bits of `m`),
  `bits_length`, `val_lt`, `val_bits`, `bits_val`, `val_inj`; `enc` (bijective base-2 code
  of all bit lists), `enc_inj`.
* `tag_iff_colourable`: for every `n`, `b`, `es`: a `b`-bit tag exists iff a proper
  `2^b`-colouring exists. The maps are explicit: `tagAsColour` (`val` below `n`,
  `2^b + enc` above) and `colourAsTag` (`bits b` below `n`, a false-run of length
  `b + 1 + c v` above); `tagAsColour_proper`, `colourAsTag_tag`. No hypothesis.
* Apex: `apex n es` adds vertex `n` adjacent to every `v < n` (`apex_length`: `n` new edges).
  `apex_forward`, `apex_reverse`, `apex_iff`: `es` is `k`-colourable on `n` vertices iff
  `apex n es` is `(k+1)`-colourable on `n+1` vertices. No hypothesis.
* One-bit tags. Exhaustive procedure `twoColB n es` over the explicit list `allAssign n` of
  all `2^n` bit lists of length `n` (`allAssign_length`, `mem_allAssign`):
  `twoColB_iff` (under `WF`) and `oneBit_decide`: `twoColB n es = true ↔ Tagged n 1 es`.
  Certificate procedure through DER-155: `negSign es` is the all-negative signing,
  `colourable_two_iff_gauge` (under `WF`): 2-colourable iff the all-negative signing has a
  Z/2 gauge; `gaugeCheckB` checks the candidate `parity (path v)` on every edge (one pass
  over the edges, given the paths); `oneBit_check_iff` (under `WF` and DER-155's
  `RootPaths`): a one-bit tag exists iff `gaugeCheckB (negSign es) path = true`.
  Root paths are constructed for every edge list: `forestRP` merges root classes edge by edge
  (`mergeRP`, `mergeRP_inv`, `forestRP_inv`, `forestRP_rootPaths`, `rootPaths_exist`), so
  `oneBit_forest_check` (under `WF` only): a one-bit tag exists iff
  `gaugeCheckB (negSign es) (forestRP (negSign es)).2 = true`, and
  `oneBit_iff_even_closed` (under `WF` only): iff every closed walk of the all-negative
  signing is even.
* Frustration. `negCount sg s` counts edges negative after switching at `s` (edge `e` is
  negative iff `e.c ^^ s e.u ^^ s e.v`); `gauge_iff_negCount_zero`: `s` is a gauge iff no
  edge is negative after switching at `s`. `cutSize es s` counts edges cut by `s`.
  `neg_add_cut`, `negCount_allNeg`: for every switching `s : Nat → Bool`,
  `negCount (negSign es) s = es.length - cutSize es s`. Over the enumeration `allAssign n`
  (switching `sw a v = a.getD v false`), `frustration` is a `foldr min` and `maxCut` a
  `foldr max`; `frustration_allNeg`: `frustration n (negSign es) = es.length - maxCut n es`.
  `frustration_le`, `frustration_attained`, `frustration_le_all` (under endpoints below `n`),
  `maxCut_ge`, `maxCut_attained`, `maxCut_ge_all` (under `WF`). So with `WF` the identity
  of Proposition 4.3 holds with minimum and maximum over every `s : Nat → Bool`.
* Fixtures (by `decide`): triangle `tri` has no one-bit tag (`tri_no_one_bit`) and has a
  two-bit tag (`tri_two_bit`); `negSign tri` is DER-155's `triOdd` (`tri_negSign`,
  `tri_no_gauge`); the 4-cycle `c4` has a one-bit tag (`c4_one_bit`, `c4_twoColB`);
  `tri_frustration` (1), `tri_maxCut` (2), `k4_frustration` (2), `k4_maxCut` (4),
  `c4_frustration` (0).

Countermodels for the hypotheses. `twoColB_needs_wf` and `gauge_link_needs_wf`: with `n = 0`
the triangle is 2-colourable (no palette bound applies) while `twoColB` is false and the
all-negative triangle has no gauge. `check_needs_wf`: the same triangle with root paths that
satisfy `RootPaths` still fails the check and has an odd closed walk, although a one-bit tag
exists on `n = 0` vertices. `check_needs_rootPaths`: on one edge with empty
paths the check fails although a one-bit tag exists. `forest_check_needs_wf`: on `n = 0`
the constructed forest check fails on the triangle although a one-bit tag exists.
`maxCut_ge_all_needs_wf`: with `n = 0` the enumeration misses the cut of edge `(0, 1)`. `frustration_le_all_needs_wf`: with
`n = 0` the enumeration only sees the constant switching.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen carrier: vertices `Nat`, edges `Nat × Nat`, colours `Nat`, tags `List Bool`,
  switchings `Nat → Bool` or bit lists read by `getD _ false`; signs are DER-155 `Edge`
  records with `c = true` for negative.
* `RootPaths` (DER-155) is a hypothesis only of `oneBit_check_iff`, where arbitrary paths
  are allowed and it is needed (`check_needs_rootPaths`). It is discharged for every edge list
  by `forestRP_rootPaths`, so `oneBit_forest_check` and `oneBit_iff_even_closed` carry no
  path admission.
* `karp_np_completeness` (owed item O03, imported, not carried): 3-colouring, hence
  q-colouring for every fixed q ≥ 3 and so 2-bit tags (q = 4, through the apex reduction),
  and MAX-CUT are NP-complete (Karp 1972; Garey, Johnson and Stockmeyer 1976). This module
  states the reductions' combinatorial cores only; the NP-hardness of `b`-bit tags (b ≥ 2) and
  of the frustration index is a consequence of this imported item, not a theorem here.

Minimum. `frustration` with `frustration_le` and `frustration_attained`: TASK switch the signing
`sg` to as few negative edges as possible; COMPARISON CLASS all `2^n` switchings in
`allAssign n` (read on `range n`; by `frustration_le_all` and `maxCut_ge_all` this covers every
`s : Nat → Bool` when all endpoints are below `n`); COST MEASURE the number of negative edges after switching
(`negCount`, unit weights, F2 coefficients). `maxCut` is the matching maximum of `cutSize`
over the same class. No other class or cost is claimed.

Differences from the legacy. The atlas reads the tag criterion as a remark; here it is an
explicit pair of maps with both directions. The atlas one-bit procedure is breadth-first
two-colouring with O(n+m) time; here two procedures are stated correct both ways: an
exhaustive one (`twoColB`, exponential, no time claim) and a certificate check that is a
single pass over the edges with paths built by `forestRP` (an edge-by-edge class merge in
place of breadth-first search; no time bound is stated as a theorem). The atlas apex remark adds
`q-3` mutually adjacent apex vertices; here one apex step is stated, and its iteration is
left to the reader of `apex_iff`. The checks sample random graphs with at most 6 or 7
vertices; here the identities are stated for every edge list and the fixtures are decided.
-/

namespace OmegaCodex.Computation.TagColouring

open WitnessedDifference.SignedGraphBalance

/-! ## Colourings and tags -/

def Colouring (n k : Nat) (es : List (Nat × Nat)) (c : Nat → Nat) : Prop :=
  (∀ v, v < n → c v < k) ∧ ∀ e ∈ es, c e.1 ≠ c e.2

def Colourable (n k : Nat) (es : List (Nat × Nat)) : Prop := ∃ c, Colouring n k es c

def Tag (n b : Nat) (es : List (Nat × Nat)) (t : Nat → List Bool) : Prop :=
  (∀ v, v < n → (t v).length = b) ∧ ∀ e ∈ es, t e.1 ≠ t e.2

def Tagged (n b : Nat) (es : List (Nat × Nat)) : Prop := ∃ t, Tag n b es t

def WF (n : Nat) (es : List (Nat × Nat)) : Prop := ∀ e ∈ es, e.1 < n ∧ e.2 < n

instance (n : Nat) (es : List (Nat × Nat)) : Decidable (WF n es) := by
  unfold WF
  infer_instance

/-! ## Bit coding -/

def val : List Bool → Nat
  | [] => 0
  | x :: l => b2n x + 2 * val l

def bits : Nat → Nat → List Bool
  | 0, _ => []
  | b + 1, m => (m % 2 == 1) :: bits b (m / 2)

theorem b2n_le (x : Bool) : b2n x ≤ 1 := by cases x <;> decide

theorem bits_length : ∀ b m, (bits b m).length = b := by
  intro b
  induction b with
  | zero => intro m; rfl
  | succ b ih => intro m; simp only [bits, List.length_cons, ih]

theorem val_lt : ∀ l : List Bool, val l < 2 ^ l.length := by
  intro l
  induction l with
  | nil => decide
  | cons x t ih =>
    simp only [val, List.length_cons, Nat.pow_succ]
    have := b2n_le x
    omega

theorem b2n_mod (m : Nat) : b2n (m % 2 == 1) = m % 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> rfl

theorem val_bits : ∀ b m, m < 2 ^ b → val (bits b m) = m := by
  intro b
  induction b with
  | zero => intro m h; simp only [Nat.pow_zero] at h; simp only [bits, val]; omega
  | succ b ih =>
    intro m h
    simp only [Nat.pow_succ] at h
    simp only [bits, val]
    rw [ih (m / 2) (by omega), b2n_mod]
    omega

theorem bits_val : ∀ l : List Bool, bits l.length (val l) = l := by
  intro l
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.length_cons, bits, val]
    have h1 : (b2n x + 2 * val t) / 2 = val t := by have := b2n_le x; omega
    have h2 : ((b2n x + 2 * val t) % 2 == 1) = x := by
      cases x <;> simp only [b2n] <;> (rw [show ∀ a b : Nat, a + 2 * b = a + b * 2 from by intros; omega, Nat.add_mul_mod_self_right]; decide)
    rw [h1, h2, ih]

theorem val_inj (l1 l2 : List Bool) (hl : l1.length = l2.length) (hv : val l1 = val l2) :
    l1 = l2 := by
  rw [← bits_val l1, ← bits_val l2, hl, hv]

def enc : List Bool → Nat
  | [] => 0
  | x :: l => 2 * enc l + 1 + b2n x

theorem enc_inj : ∀ l1 l2 : List Bool, enc l1 = enc l2 → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons y m => simp only [enc] at h; omega
  | cons x t ih =>
    intro l2 h
    cases l2 with
    | nil => simp only [enc] at h; omega
    | cons y m =>
      simp only [enc] at h
      have hx := b2n_le x
      have hy := b2n_le y
      have hxy : b2n x = b2n y := by omega
      have htm : enc t = enc m := by omega
      have : x = y := by revert hxy; cases x <;> cases y <;> decide
      rw [this, ih m htm]

/-! ## A b-bit tag is a 2^b-colouring -/

def tagAsColour (n b : Nat) (t : Nat → List Bool) (v : Nat) : Nat :=
  if v < n then val (t v) else 2 ^ b + enc (t v)

def colourAsTag (n b : Nat) (c : Nat → Nat) (v : Nat) : List Bool :=
  if v < n then bits b (c v) else List.replicate (b + 1 + c v) false

theorem tagAsColour_proper (n b : Nat) (es : List (Nat × Nat)) (t : Nat → List Bool)
    (ht : Tag n b es t) : Colouring n (2 ^ b) es (tagAsColour n b t) := by
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · simp only [tagAsColour, hv, if_true]
    have := val_lt (t v)
    rw [ht.1 v hv] at this
    exact this
  · have hne := ht.2 e he
    intro hc
    apply hne
    unfold tagAsColour at hc
    by_cases h1 : e.1 < n <;> by_cases h2 : e.2 < n <;> simp only [h1, h2, if_true, if_false] at hc
    · exact val_inj _ _ ((ht.1 _ h1).trans (ht.1 _ h2).symm) hc
    · have := val_lt (t e.1); rw [ht.1 _ h1] at this; omega
    · have := val_lt (t e.2); rw [ht.1 _ h2] at this; omega
    · exact enc_inj _ _ (by omega)

theorem colourAsTag_tag (n b : Nat) (es : List (Nat × Nat)) (c : Nat → Nat)
    (hc : Colouring n (2 ^ b) es c) : Tag n b es (colourAsTag n b c) := by
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · simp only [colourAsTag, hv, if_true, bits_length]
  · have hne := hc.2 e he
    intro ht
    apply hne
    unfold colourAsTag at ht
    by_cases h1 : e.1 < n <;> by_cases h2 : e.2 < n <;> simp only [h1, h2, if_true, if_false] at ht
    · rw [← val_bits b (c e.1) (hc.1 _ h1), ← val_bits b (c e.2) (hc.1 _ h2), ht]
    · have := congrArg List.length ht
      simp only [bits_length, List.length_replicate] at this; omega
    · have := congrArg List.length ht
      simp only [bits_length, List.length_replicate] at this; omega
    · have := congrArg List.length ht
      simp only [List.length_replicate] at this; omega

theorem tag_iff_colourable (n b : Nat) (es : List (Nat × Nat)) :
    Tagged n b es ↔ Colourable n (2 ^ b) es :=
  ⟨fun ⟨t, ht⟩ => ⟨_, tagAsColour_proper n b es t ht⟩,
   fun ⟨c, hc⟩ => ⟨_, colourAsTag_tag n b es c hc⟩⟩

/-! ## The apex reduction -/

def apex (n : Nat) (es : List (Nat × Nat)) : List (Nat × Nat) :=
  es ++ (List.range n).map (fun v => (n, v))

theorem apex_length (n : Nat) (es : List (Nat × Nat)) :
    (apex n es).length = es.length + n := by
  simp [apex]

theorem apex_forward (n k : Nat) (es : List (Nat × Nat)) :
    Colourable n k es → Colourable (n + 1) (k + 1) (apex n es) := by
  intro ⟨c, hb, he⟩
  refine ⟨fun v => if v < n then c v else if v = n then k else k + 1 + v, ?_, ?_⟩
  · intro v hv
    by_cases h1 : v < n
    · simp only [h1, if_true]; have := hb v h1; omega
    · have : v = n := by omega
      subst this
      simp only [Nat.lt_irrefl, if_false, if_true]; omega
  · intro e hm
    rcases List.mem_append.1 hm with h | h
    · have hne := he e h
      by_cases h1 : e.1 < n <;> by_cases h2 : e.2 < n <;>
        simp only [h1, h2, if_true, if_false]
      · exact hne
      · have := hb _ h1; split <;> omega
      · have := hb _ h2; split <;> omega
      · by_cases h3 : e.1 = e.2
        · exact absurd (congrArg c h3) hne
        · split <;> split <;> omega
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      have hv' := List.mem_range.1 hv
      simp only [Nat.lt_irrefl, if_false, if_true, hv']
      have := hb v hv'; omega

theorem apex_reverse (n k : Nat) (es : List (Nat × Nat)) :
    Colourable (n + 1) (k + 1) (apex n es) → Colourable n k es := by
  intro ⟨c, hb, he⟩
  have hapex : ∀ v, v < n → c n ≠ c v := fun v hv =>
    he (n, v) (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩)))
  have ha := hb n (Nat.lt_succ_self n)
  refine ⟨fun v => if v < n then (if c v < c n then c v else c v - 1) else k + 1 + v, ?_, ?_⟩
  · intro v hv
    have h1 := hb v (by omega)
    have h2 := hapex v hv
    simp only [hv, if_true]
    split <;> omega
  · intro e hm
    have hne := he e (List.mem_append.2 (Or.inl hm))
    by_cases h1 : e.1 < n <;> by_cases h2 : e.2 < n <;> simp only [h1, h2, if_true, if_false]
    · have a1 := hapex _ h1
      have a2 := hapex _ h2
      split <;> split <;> omega
    · have := hb _ (by omega : e.1 < n + 1); have := hapex _ h1; split <;> omega
    · have := hb _ (by omega : e.2 < n + 1); have := hapex _ h2; split <;> omega
    · intro h5; apply hne; rw [show e.1 = e.2 by omega]

theorem apex_iff (n k : Nat) (es : List (Nat × Nat)) :
    Colourable n k es ↔ Colourable (n + 1) (k + 1) (apex n es) :=
  ⟨apex_forward n k es, apex_reverse n k es⟩

/-! ## One-bit tags: an exhaustive procedure -/

def allAssign : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allAssign n).map (false :: ·) ++ (allAssign n).map (true :: ·)

theorem allAssign_length : ∀ n, (allAssign n).length = 2 ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [allAssign, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem mem_allAssign : ∀ n (a : List Bool), a.length = n → a ∈ allAssign n := by
  intro n
  induction n with
  | zero => intro a h; cases a with
    | nil => exact List.mem_singleton.2 rfl
    | cons _ _ => simp only [List.length_cons] at h; omega
  | succ n ih =>
    intro a h
    cases a with
    | nil => simp only [List.length_nil] at h; omega
    | cons x t =>
      have ht : t.length = n := by simp only [List.length_cons] at h; omega
      simp only [allAssign, List.mem_append, List.mem_map]
      cases x
      · exact Or.inl ⟨t, ih t ht, rfl⟩
      · exact Or.inr ⟨t, ih t ht, rfl⟩

/-- The table of a switching on `range n`, index 0 first. -/
def tab (s : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => s 0 :: tab (fun v => s (v + 1)) n

theorem tab_length : ∀ n (s : Nat → Bool), (tab s n).length = n := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; simp only [tab, List.length_cons, ih]

theorem tab_getD : ∀ n (s : Nat → Bool) v, v < n → (tab s n).getD v false = s v := by
  intro n
  induction n with
  | zero => intro s v h; omega
  | succ n ih =>
    intro s v h
    cases v with
    | zero => rfl
    | succ w => simp only [tab, List.getD_cons_succ]; exact ih _ w (by omega)

def sw (a : List Bool) (v : Nat) : Bool := a.getD v false

theorem tab_mem (n : Nat) (s : Nat → Bool) : tab s n ∈ allAssign n :=
  mem_allAssign n _ (tab_length n s)

def okB (es : List (Nat × Nat)) (a : List Bool) : Bool :=
  es.all (fun e => sw a e.1 != sw a e.2)

def twoColB (n : Nat) (es : List (Nat × Nat)) : Bool := (allAssign n).any (okB es)

theorem bne_b2n (x y : Bool) : (x != y) = true → b2n x ≠ b2n y := by
  cases x <;> cases y <;> decide

theorem two_vals : ∀ x y : Nat, x < 2 → y < 2 → x ≠ y →
    ((x == 1) != (y == 1)) = true ∧ ((x == 1) ^^ (y == 1)) = true
  | 0, 0, _, _, h => absurd rfl h
  | 0, 1, _, _, _ => ⟨rfl, rfl⟩
  | 1, 0, _, _, _ => ⟨rfl, rfl⟩
  | 1, 1, _, _, h => absurd rfl h
  | _ + 2, _, hx, _, _ => absurd hx (by omega)
  | 0, _ + 2, _, hy, _ => absurd hy (by omega)
  | 1, _ + 2, _, hy, _ => absurd hy (by omega)

theorem twoColB_sound (n : Nat) (es : List (Nat × Nat)) :
    twoColB n es = true → Colourable n 2 es := by
  intro h
  obtain ⟨a, _, ha⟩ := List.any_eq_true.1 h
  refine ⟨fun v => b2n (sw a v), fun v _ => by
    show b2n (sw a v) < 2
    have := b2n_le (sw a v); omega, ?_⟩
  intro e he
  exact bne_b2n _ _ (List.all_eq_true.1 ha e he)

theorem twoColB_complete (n : Nat) (es : List (Nat × Nat)) (hwf : WF n es) :
    Colourable n 2 es → twoColB n es = true := by
  intro ⟨c, hb, he⟩
  refine List.any_eq_true.2 ⟨tab (fun v => c v == 1) n, tab_mem _ _, ?_⟩
  refine List.all_eq_true.2 (fun e hm => ?_)
  have ⟨h1, h2⟩ := hwf e hm
  simp only [sw, tab_getD n _ _ h1, tab_getD n _ _ h2]
  have := hb _ h1
  have := hb _ h2
  have := he e hm
  exact (two_vals _ _ (by assumption) (by assumption) (by assumption)).1

theorem twoColB_iff (n : Nat) (es : List (Nat × Nat)) (hwf : WF n es) :
    twoColB n es = true ↔ Colourable n 2 es :=
  ⟨twoColB_sound n es, twoColB_complete n es hwf⟩

theorem oneBit_decide (n : Nat) (es : List (Nat × Nat)) (hwf : WF n es) :
    twoColB n es = true ↔ Tagged n 1 es := by
  rw [tag_iff_colourable]
  exact twoColB_iff n es hwf

/-! ## One-bit tags through DER-155: the all-negative signing -/

def negSign (es : List (Nat × Nat)) : List Edge :=
  es.map (fun e => { u := e.1, v := e.2, c := true })

theorem colourable_two_iff_gauge (n : Nat) (es : List (Nat × Nat)) (hwf : WF n es) :
    Colourable n 2 es ↔ ∃ α, Gauge (negSign es) α := by
  constructor
  · intro ⟨c, hb, he⟩
    refine ⟨fun v => c v == 1, fun e' hm => ?_⟩
    obtain ⟨e, he1, rfl⟩ := List.mem_map.1 hm
    have ⟨h1, h2⟩ := hwf e he1
    have := hb _ h1
    have := hb _ h2
    have := he e he1
    exact (two_vals _ _ (by assumption) (by assumption) (by assumption)).2
  · intro ⟨α, hg⟩
    refine ⟨fun v => b2n (α v), fun v _ => by
      show b2n (α v) < 2
      have := b2n_le (α v); omega, fun e he => ?_⟩
    have := hg _ (List.mem_map.2 ⟨e, he, rfl⟩)
    simp only at this
    show b2n (α e.1) ≠ b2n (α e.2)
    revert this
    generalize α e.1 = x
    generalize α e.2 = y
    revert x y
    decide

def gaugeCheckB (sg : List Edge) (path : Nat → List Step) : Bool :=
  sg.all (fun e => (parity (path e.u) ^^ parity (path e.v)) == e.c)

theorem gaugeCheckB_iff (sg : List Edge) (path : Nat → List Step) :
    gaugeCheckB sg path = true ↔ Gauge sg (fun v => parity (path v)) := by
  unfold gaugeCheckB Gauge
  rw [List.all_eq_true]
  exact ⟨fun h e he => beq_iff_eq.1 (h e he), fun h e he => beq_iff_eq.2 (h e he)⟩

theorem oneBit_check_iff (n : Nat) (es : List (Nat × Nat)) (hwf : WF n es)
    (rt : Nat → Nat) (path : Nat → List Step) (hp : RootPaths (negSign es) rt path) :
    Tagged n 1 es ↔ gaugeCheckB (negSign es) path = true := by
  rw [tag_iff_colourable, show (2 : Nat) ^ 1 = 2 from rfl, colourable_two_iff_gauge n es hwf,
    gaugeCheckB_iff]
  constructor
  · intro hex
    rcases gauge_or_odd_closed_walk _ rt path hp with h | ⟨e, _, h1, h2, h3⟩
    · exact h
    · exact absurd hex (odd_closed_walk_no_gauge _ _ _ h1 h2 h3)
  · intro h
    exact ⟨_, h⟩

/-! ## Root paths for every edge list: an edge-by-edge class merge

`forestRP` processes the edges from the last to the first. Every vertex starts as its own
root with the empty path. An edge whose ends have equal roots changes nothing; otherwise the
class of the root of `e.v` is merged into the class of the root of `e.u`, and each vertex `v`
of the merged class gets the walk `path e.u`, then `e`, then `path e.v` reversed, then its old
`path v`. -/

def mergeRt (rt : Nat → Nat) (e : Edge) (v : Nat) : Nat :=
  if rt v = rt e.v then rt e.u else rt v

def mergePath (rt : Nat → Nat) (path : Nat → List Step) (e : Edge) (v : Nat) : List Step :=
  if rt v = rt e.v then path e.u ++ ({ e := e, fwd := true } :: (revW (path e.v) ++ path v))
  else path v

def mergeRP (e : Edge) (p : (Nat → Nat) × (Nat → List Step)) :
    (Nat → Nat) × (Nat → List Step) :=
  if p.1 e.u = p.1 e.v then p else (mergeRt p.1 e, mergePath p.1 p.2 e)

def forestRP : List Edge → (Nat → Nat) × (Nat → List Step)
  | [] => (fun v => v, fun _ => [])
  | e :: t => mergeRP e (forestRP t)

/-- The invariant: roots constant on edges, and for every vertex a walk on the graph from its
root to it. -/
def RPInv (sg : List Edge) (p : (Nat → Nat) × (Nat → List Step)) : Prop :=
  (∀ e ∈ sg, p.1 e.u = p.1 e.v) ∧ ∀ v, OnGraph sg (p.2 v) ∧ walkB (p.1 v) v (p.2 v) = true

theorem onGraph_cons (e : Edge) (t : List Edge) (w : List Step) (h : OnGraph t w) :
    OnGraph (e :: t) w := fun s hs => List.mem_cons_of_mem _ (h s hs)

theorem mergeRP_inv (e : Edge) (t : List Edge) (p : (Nat → Nat) × (Nat → List Step))
    (h : RPInv t p) : RPInv (e :: t) (mergeRP e p) := by
  obtain ⟨hc, hw⟩ := h
  unfold mergeRP
  by_cases hr : p.1 e.u = p.1 e.v
  · rw [if_pos hr]
    refine ⟨fun x hx => ?_, fun v => ⟨onGraph_cons e t _ (hw v).1, (hw v).2⟩⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact hr
    · exact hc x hx'
  · rw [if_neg hr]
    refine ⟨fun x hx => ?_, fun v => ?_⟩
    · show mergeRt p.1 e x.u = mergeRt p.1 e x.v
      rcases List.mem_cons.1 hx with rfl | hx'
      · unfold mergeRt
        rw [if_neg hr, if_pos rfl]
      · unfold mergeRt
        rw [hc x hx']
    · show OnGraph (e :: t) (mergePath p.1 p.2 e v) ∧
        walkB (mergeRt p.1 e v) v (mergePath p.1 p.2 e v) = true
      unfold mergeRt mergePath
      by_cases hv : p.1 v = p.1 e.v
      · rw [if_pos hv, if_pos hv]
        refine ⟨fun s hs => ?_, ?_⟩
        · rcases List.mem_append.1 hs with h1 | h1
          · exact onGraph_cons e t _ (hw e.u).1 s h1
          · rcases List.mem_cons.1 h1 with h2 | h2
            · rw [h2]; exact List.mem_cons_self ..
            · rcases List.mem_append.1 h2 with h3 | h3
              · exact onGraph_cons e t _ (onGraph_revW t _ (hw e.v).1) s h3
              · exact onGraph_cons e t _ (hw v).1 s h3
        · apply walkB_append _ _ (p.1 e.u) e.u v (hw e.u).2
          simp only [walkB, Bool.and_eq_true]
          refine ⟨beq_iff_eq.2 rfl, ?_⟩
          have h4 := (hw v).2
          rw [hv] at h4
          exact walkB_append _ _ e.v (p.1 e.v) v (walkB_revW _ _ _ (hw e.v).2) h4
      · rw [if_neg hv, if_neg hv]
        exact ⟨onGraph_cons e t _ (hw v).1, (hw v).2⟩

theorem forestRP_inv : ∀ sg : List Edge, RPInv sg (forestRP sg) := by
  intro sg
  induction sg with
  | nil =>
    exact ⟨fun e he => absurd he (List.not_mem_nil),
      fun v => ⟨fun s hs => absurd hs (List.not_mem_nil), beq_iff_eq.2 rfl⟩⟩
  | cons e t ih => exact mergeRP_inv e t _ ih

theorem forestRP_rootPaths (sg : List Edge) :
    RootPaths sg (forestRP sg).1 (forestRP sg).2 :=
  ⟨(forestRP_inv sg).1, fun v _ => (forestRP_inv sg).2 v⟩

theorem rootPaths_exist (sg : List Edge) : ∃ rt path, RootPaths sg rt path :=
  ⟨_, _, forestRP_rootPaths sg⟩

theorem oneBit_forest_check (n : Nat) (es : List (Nat × Nat)) (hwf : WF n es) :
    Tagged n 1 es ↔ gaugeCheckB (negSign es) (forestRP (negSign es)).2 = true :=
  oneBit_check_iff n es hwf _ _ (forestRP_rootPaths _)

theorem oneBit_iff_even_closed (n : Nat) (es : List (Nat × Nat)) (hwf : WF n es) :
    Tagged n 1 es ↔ EvenClosed (negSign es) := by
  rw [tag_iff_colourable, show (2 : Nat) ^ 1 = 2 from rfl, colourable_two_iff_gauge n es hwf]
  exact gauge_iff_even_closed _ _ _ (forestRP_rootPaths _)

/-! ## Frustration index of the all-negative signing and max cut -/

def negCount : List Edge → (Nat → Bool) → Nat
  | [], _ => 0
  | e :: t, s => b2n (e.c ^^ (s e.u ^^ s e.v)) + negCount t s

def cutSize : List (Nat × Nat) → (Nat → Bool) → Nat
  | [], _ => 0
  | e :: t, s => b2n (s e.1 != s e.2) + cutSize t s

theorem gauge_iff_negCount_zero (sg : List Edge) (s : Nat → Bool) :
    Gauge sg s ↔ negCount sg s = 0 := by
  induction sg with
  | nil => exact ⟨fun _ => rfl, fun _ e he => absurd he (by simp)⟩
  | cons e t ih =>
    have k : ∀ x y c : Bool, (b2n (c ^^ (x ^^ y)) = 0) ↔ ((x ^^ y) = c) := by decide
    simp only [negCount]
    constructor
    · intro hg
      have h1 := hg e (List.mem_cons_self ..)
      have h2 := ih.1 (fun e' he' => hg e' (List.mem_cons_of_mem _ he'))
      have := (k _ _ _).2 h1
      omega
    · intro h e' he'
      rcases List.mem_cons.1 he' with rfl | h'
      · exact (k _ _ _).1 (by omega)
      · exact ih.2 (by omega) e' h'

theorem cut_le (es : List (Nat × Nat)) (s : Nat → Bool) : cutSize es s ≤ es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e t ih => simp only [cutSize, List.length_cons]; have := b2n_le (s e.1 != s e.2); omega

theorem neg_add_cut (es : List (Nat × Nat)) (s : Nat → Bool) :
    negCount (negSign es) s + cutSize es s = es.length := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [negSign, List.map_cons, negCount, cutSize, List.length_cons] at ih ⊢
    have k : ∀ x y : Bool, b2n (true ^^ (x ^^ y)) + b2n (x != y) = 1 := by decide
    have := k (s e.1) (s e.2)
    omega

theorem negCount_allNeg (es : List (Nat × Nat)) (s : Nat → Bool) :
    negCount (negSign es) s = es.length - cutSize es s := by
  have := neg_add_cut es s
  omega

def frustration (n : Nat) (sg : List Edge) : Nat :=
  (allAssign n).foldr (fun a m => min (negCount sg (sw a)) m) sg.length

def maxCut (n : Nat) (es : List (Nat × Nat)) : Nat :=
  (allAssign n).foldr (fun a m => max (cutSize es (sw a)) m) 0

theorem foldr_min_sub (L : List (List Bool)) (len : Nat) (g : List Bool → Nat)
    (hg : ∀ a, g a ≤ len) :
    L.foldr (fun a m => min (len - g a) m) len = len - L.foldr (fun a m => max (g a) m) 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, ih]
    have := hg a
    have : t.foldr (fun a m => max (g a) m) 0 ≤ len := by
      clear ih
      induction t with
      | nil => exact Nat.zero_le _
      | cons b u ihu => simp only [List.foldr_cons]; have := hg b; omega
    omega

theorem frustration_allNeg (n : Nat) (es : List (Nat × Nat)) :
    frustration n (negSign es) = es.length - maxCut n es := by
  unfold frustration maxCut
  have hl : (negSign es).length = es.length := List.length_map ..
  rw [hl]
  have : (fun a m => min (negCount (negSign es) (sw a)) m) =
      (fun a m => min (es.length - cutSize es (sw a)) m) := by
    funext a m; rw [negCount_allNeg]
  rw [this]
  exact foldr_min_sub _ _ _ (fun a => cut_le es (sw a))

theorem foldr_min_le (L : List (List Bool)) (f : List Bool → Nat) (init : Nat) :
    ∀ a ∈ L, L.foldr (fun a m => min (f a) m) init ≤ f a := by
  induction L with
  | nil => intro a h; simp at h
  | cons b t ih =>
    intro a h
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · omega
    · have := ih a h'; omega

theorem foldr_min_attained (L : List (List Bool)) (f : List Bool → Nat) (init : Nat)
    (hne : L ≠ []) (hle : ∀ a ∈ L, f a ≤ init) :
    ∃ a ∈ L, f a = L.foldr (fun a m => min (f a) m) init := by
  induction L with
  | nil => exact absurd rfl hne
  | cons b t ih =>
    simp only [List.foldr_cons]
    cases t with
    | nil => exact ⟨b, List.mem_cons_self .., by have := hle b (List.mem_cons_self ..); simp; omega⟩
    | cons c u =>
      obtain ⟨a, ha, hfa⟩ := ih (by simp) (fun a h => hle a (List.mem_cons_of_mem _ h))
      by_cases hc : f b ≤ (c :: u).foldr (fun a m => min (f a) m) init
      · exact ⟨b, List.mem_cons_self .., by omega⟩
      · exact ⟨a, List.mem_cons_of_mem _ ha, by omega⟩

theorem foldr_max_ge (L : List (List Bool)) (f : List Bool → Nat) (init : Nat) :
    ∀ a ∈ L, f a ≤ L.foldr (fun a m => max (f a) m) init := by
  induction L with
  | nil => intro a h; simp at h
  | cons b t ih =>
    intro a h
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · omega
    · have := ih a h'; omega

theorem foldr_max_attained (L : List (List Bool)) (f : List Bool → Nat)
    (hne : L ≠ []) :
    ∃ a ∈ L, f a = L.foldr (fun a m => max (f a) m) 0 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons b t ih =>
    simp only [List.foldr_cons]
    cases t with
    | nil => exact ⟨b, List.mem_cons_self .., by simp⟩
    | cons c u =>
      obtain ⟨a, ha, hfa⟩ := ih (by simp)
      by_cases hc : (c :: u).foldr (fun a m => max (f a) m) 0 ≤ f b
      · exact ⟨b, List.mem_cons_self .., by omega⟩
      · exact ⟨a, List.mem_cons_of_mem _ ha, by omega⟩

theorem allAssign_ne (n : Nat) : allAssign n ≠ [] := by
  intro h
  have h1 := allAssign_length n
  rw [h, List.length_nil] at h1
  have := Nat.two_pow_pos n
  omega

theorem negCount_le (sg : List Edge) (s : Nat → Bool) : negCount sg s ≤ sg.length := by
  induction sg with
  | nil => exact Nat.le_refl _
  | cons e t ih =>
    simp only [negCount, List.length_cons]; have := b2n_le (e.c ^^ (s e.u ^^ s e.v)); omega

theorem frustration_le (n : Nat) (sg : List Edge) :
    ∀ a ∈ allAssign n, frustration n sg ≤ negCount sg (sw a) :=
  foldr_min_le _ _ _

theorem frustration_attained (n : Nat) (sg : List Edge) :
    ∃ a ∈ allAssign n, negCount sg (sw a) = frustration n sg :=
  foldr_min_attained _ _ _ (allAssign_ne n) (fun a _ => negCount_le sg (sw a))

theorem maxCut_ge (n : Nat) (es : List (Nat × Nat)) :
    ∀ a ∈ allAssign n, cutSize es (sw a) ≤ maxCut n es :=
  foldr_max_ge _ _ _

theorem maxCut_attained (n : Nat) (es : List (Nat × Nat)) :
    ∃ a ∈ allAssign n, cutSize es (sw a) = maxCut n es :=
  foldr_max_attained _ _ (allAssign_ne n)

theorem negCount_congr (sg : List Edge) (s1 s2 : Nat → Bool)
    (h : ∀ e ∈ sg, s1 e.u = s2 e.u ∧ s1 e.v = s2 e.v) : negCount sg s1 = negCount sg s2 := by
  induction sg with
  | nil => rfl
  | cons e t ih =>
    simp only [negCount]
    have ⟨h1, h2⟩ := h e (List.mem_cons_self ..)
    rw [h1, h2, ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]

theorem cutSize_congr (es : List (Nat × Nat)) (s1 s2 : Nat → Bool)
    (h : ∀ e ∈ es, s1 e.1 = s2 e.1 ∧ s1 e.2 = s2 e.2) : cutSize es s1 = cutSize es s2 := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [cutSize]
    have ⟨h1, h2⟩ := h e (List.mem_cons_self ..)
    rw [h1, h2, ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]

theorem maxCut_ge_all (n : Nat) (es : List (Nat × Nat)) (hwf : WF n es) :
    ∀ s : Nat → Bool, cutSize es s ≤ maxCut n es := by
  intro s
  have h := maxCut_ge n es (tab s n) (tab_mem n s)
  rw [cutSize_congr es (sw (tab s n)) s (fun e he =>
    ⟨tab_getD n s _ (hwf e he).1, tab_getD n s _ (hwf e he).2⟩)] at h
  exact h

theorem frustration_le_all (n : Nat) (sg : List Edge) (hwf : ∀ e ∈ sg, e.u < n ∧ e.v < n) :
    ∀ s : Nat → Bool, frustration n sg ≤ negCount sg s := by
  intro s
  have h := frustration_le n sg (tab s n) (tab_mem n s)
  rw [negCount_congr sg (sw (tab s n)) s (fun e he =>
    ⟨tab_getD n s _ (hwf e he).1, tab_getD n s _ (hwf e he).2⟩)] at h
  exact h

/-! ## Fixtures -/

def tri : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0)]
def c4 : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 0)]
def k4 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem tri_twoColB : twoColB 3 tri = false := by decide

theorem tri_no_one_bit : ¬ Tagged 3 1 tri := by
  intro h
  have := (oneBit_decide 3 tri (by decide)).2 h
  rw [tri_twoColB] at this
  exact absurd this (by decide)

theorem tri_two_bit : Tagged 3 2 tri :=
  ⟨fun v => bits 2 v, fun v _ => bits_length 2 v, by decide⟩

theorem tri_negSign : negSign tri = triOdd := rfl

theorem tri_no_gauge : ¬ ∃ α, Gauge (negSign tri) α := by
  rw [tri_negSign]
  exact odd_triangle_no_gauge

theorem c4_twoColB : twoColB 4 c4 = true := by decide

theorem c4_one_bit : Tagged 4 1 c4 :=
  ⟨fun v => [v % 2 == 1], fun _ _ => rfl, by decide⟩

theorem tri_frustration : frustration 3 (negSign tri) = 1 := by decide
theorem tri_maxCut : maxCut 3 tri = 2 := by decide
theorem k4_frustration : frustration 4 (negSign k4) = 2 := by decide
theorem k4_maxCut : maxCut 4 k4 = 4 := by decide
theorem c4_frustration : frustration 4 (negSign c4) = 0 := by decide

/-! ## Countermodels for the hypotheses -/

theorem tri_colourable_zero : Colourable 0 2 tri :=
  ⟨fun v => v, fun _ h => absurd h (Nat.not_lt_zero _), by decide⟩

theorem twoColB_needs_wf : twoColB 0 tri = false ∧ Colourable 0 2 tri :=
  ⟨by decide, tri_colourable_zero⟩

theorem gauge_link_needs_wf : Colourable 0 2 tri ∧ ¬ ∃ α, Gauge (negSign tri) α :=
  ⟨tri_colourable_zero, tri_no_gauge⟩

def triPath : Nat → List Step
  | 1 => [{ e := { u := 0, v := 1, c := true }, fwd := true }]
  | 2 => [{ e := { u := 0, v := 1, c := true }, fwd := true },
          { e := { u := 1, v := 2, c := true }, fwd := true }]
  | _ => []

theorem triPath_rootPaths : RootPaths (negSign tri) (fun _ => 0) triPath := by
  refine ⟨by decide, fun v hv => ?_⟩
  obtain ⟨e, he, h⟩ := hv
  have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by
    simp only [negSign, tri, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only at h <;> omega
  rcases hv3 with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem check_needs_wf :
    Tagged 0 1 tri ∧ RootPaths (negSign tri) (fun _ => 0) triPath ∧
      gaugeCheckB (negSign tri) triPath = false ∧ ¬ EvenClosed (negSign tri) :=
  ⟨(tag_iff_colourable 0 1 tri).2 tri_colourable_zero, triPath_rootPaths, by decide,
    fun hev => tri_no_gauge (gauge_of_even_closed _ _ _ triPath_rootPaths hev)⟩

theorem check_needs_rootPaths :
    WF 2 [(0, 1)] ∧ Tagged 2 1 [(0, 1)] ∧ gaugeCheckB (negSign [(0, 1)]) (fun _ => []) = false :=
  ⟨by decide, ⟨fun v => [v == 1], fun _ _ => rfl, by decide⟩, by decide⟩

theorem forest_check_needs_wf :
    Tagged 0 1 tri ∧ gaugeCheckB (negSign tri) (forestRP (negSign tri)).2 = false :=
  ⟨(tag_iff_colourable 0 1 tri).2 tri_colourable_zero, by decide⟩

theorem c4_forest_check : gaugeCheckB (negSign c4) (forestRP (negSign c4)).2 = true := by decide

theorem maxCut_ge_all_needs_wf :
    maxCut 0 [(0, 1)] = 0 ∧ cutSize [(0, 1)] (fun v => v == 1) = 1 :=
  ⟨by decide, by decide⟩

theorem frustration_le_all_needs_wf :
    frustration 0 (negSign [(0, 1)]) = 1 ∧ negCount (negSign [(0, 1)]) (fun v => v == 1) = 0 :=
  ⟨by decide, by decide⟩

end OmegaCodex.Computation.TagColouring
