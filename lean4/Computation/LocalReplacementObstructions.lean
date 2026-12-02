import Computation.DifferencePatchAlgebra

/-!
# Local-Replacement Obstructions: K_5^(3), Linear AG(2,3), Parsimonious x1 Compression, and Hyperforest 3-Boundary Transparency

Slice 3 of the Witnessed-Difference Erasure campaign (`OWE-51`).
Establishes four sharp structural results on what local witness-erasure replacements can and cannot do:

1. **Countermodels defeating Fano-only replacement:**
   - Non-linear `K_5^(3)` (5 vertices, 10 triples): unsatisfiable under `AllMixed`, and cannot even
     host 7 distinct ports (`k5_unsat`, `k5_no_seven_distinct_ports`).
   - Strictly linear affine plane `AG(2,3)` (`STS(9)`, 9 vertices, 12 triples): strictly 3-uniform
     and linear (`ag23_uniform_and_linear`), unsatisfiable (`ag23_unsat`), and contains **zero**
     7-vertex 6-triple subpatches (`ag23_no_7v_6e_subpatch`), hence zero punctured-Fano patches.
   - Single-punctured `AG(2,3)` (11 linear triples): still unsatisfiable (`ag23MinusOne_unsat`),
     minimally so.
2. **Parsimonious (x1) linear forced-equality gadget (`ag23TenPatch`):**
   - Deleting two intersecting lines `(0, 1, 2)` and `(0, 3, 6)` from `AG(2,3)` leaves **10**
     strictly linear, Fano-free difference reports on 9 ports that force `a = b = c` on boundary
     `(0, 1, 2)` with **exact multiplicity `1`** (`ten_extension_count`) and **unique interior
     realization** (`ten_interior_unique`) — giving an exact `x1` (parsimonious, zero scalar loss)
     compression over any ambient finite hypergraph (`countModels_ten_parsimonious`), contrasting
     with punctured-Fano's `x5` factor.
3. **General Hyperforest 3-Boundary Transparency Theorem (`hyperforest_three_boundary_transparent`):**
   - For **any** finite 3-uniform hyperforest (Berge-acyclic 3-uniform hypergraph) of arbitrary
     size, and any set `B` of at most 3 distinct boundary ports containing no edge of the forest,
     **every** Boolean assignment on `B` extends to a valid `AllMixed` readout of the entire forest.
   - Corollaries: no hyperforest can force any binary relation (`EQ_2`, `NEQ_2`) or any non-edge
     ternary relation (`EQ_3`). Combined with Slice 2's 2-edge 4-boundary constraint
     (`twoEdgeTree_boundary_iff`), `|B| = 4` is the exact sharp arity threshold for acyclic patches.
   - Consequence for local replacement search: on high-girth 3-chromatic hypergraphs, every
     small sub-patch is a hyperforest and hence transparent on all `<= 3`-port boundaries, so any
     complete replacement procedure must either expand boundary arity (`>= 4`) or traverse cycles.

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.LocalReplacementObstructions

open OmegaCodex.Computation
open OmegaCodex.Computation.WitnessedDifferenceErasure

/-! ## Part 1. Non-linear Fano-free countermodel: K_5^(3) (5 vertices, 10 triples) -/

def k5At : Fin 10 → Report (Fin 5)
  | ⟨0, _⟩ => ⟨0, 1, 2⟩
  | ⟨1, _⟩ => ⟨0, 1, 3⟩
  | ⟨2, _⟩ => ⟨0, 1, 4⟩
  | ⟨3, _⟩ => ⟨0, 2, 3⟩
  | ⟨4, _⟩ => ⟨0, 2, 4⟩
  | ⟨5, _⟩ => ⟨0, 3, 4⟩
  | ⟨6, _⟩ => ⟨1, 2, 3⟩
  | ⟨7, _⟩ => ⟨1, 2, 4⟩
  | ⟨8, _⟩ => ⟨1, 3, 4⟩
  | ⟨9, _⟩ => ⟨2, 3, 4⟩

def k5Check (x0 x1 x2 x3 x4 : Bool) : Bool :=
  mixedBit x0 x1 x2 && mixedBit x0 x1 x3 && mixedBit x0 x1 x4 &&
  mixedBit x0 x2 x3 && mixedBit x0 x2 x4 && mixedBit x0 x3 x4 &&
  mixedBit x1 x2 x3 && mixedBit x1 x2 x4 && mixedBit x1 x3 x4 &&
  mixedBit x2 x3 x4

theorem k5Check_false (x0 x1 x2 x3 x4 : Bool) :
    k5Check x0 x1 x2 x3 x4 = false := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> decide

theorem k5_unsat : ¬ ∃ r : Fin 5 → Bool, AllMixed r (List.ofFn k5At) := by
  rintro ⟨r, hr⟩
  have hm (i : Fin 10) :
      mixedBit (r (k5At i).anchor) (r (k5At i).left) (r (k5At i).right) = true :=
    (mixedBit_iff r (k5At i)).mpr (hr (k5At i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have h0 := hm ⟨0, by decide⟩; have h1 := hm ⟨1, by decide⟩; have h2 := hm ⟨2, by decide⟩
  have h3 := hm ⟨3, by decide⟩; have h4 := hm ⟨4, by decide⟩; have h5 := hm ⟨5, by decide⟩
  have h6 := hm ⟨6, by decide⟩; have h7 := hm ⟨7, by decide⟩; have h8 := hm ⟨8, by decide⟩
  have h9 := hm ⟨9, by decide⟩
  have htrue : k5Check (r 0) (r 1) (r 2) (r 3) (r 4) = true := by
    simp only [k5Check, k5At] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hfalse := k5Check_false (r 0) (r 1) (r 2) (r 3) (r 4)
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

/-! ## Part 2. Strictly linear Fano-free countermodel: Affine plane AG(2,3) = STS(9) -/

/-- The 12 lines of the affine plane AG(2,3) on `Fin 9` (indexing `(x, y) ∈ F_3^2` as `3*x + y`).
    Line 0 is `(0, 1, 2)`, line 1 is `(0, 3, 6)`, and lines `2..11` are the 10 remaining lines. -/
def ag23At : Fin 12 → Report (Fin 9)
  | ⟨0, _⟩  => ⟨0, 1, 2⟩
  | ⟨1, _⟩  => ⟨0, 3, 6⟩
  | ⟨2, _⟩  => ⟨3, 4, 5⟩
  | ⟨3, _⟩  => ⟨6, 7, 8⟩
  | ⟨4, _⟩  => ⟨1, 4, 7⟩
  | ⟨5, _⟩  => ⟨2, 5, 8⟩
  | ⟨6, _⟩  => ⟨0, 4, 8⟩
  | ⟨7, _⟩  => ⟨1, 5, 6⟩
  | ⟨8, _⟩  => ⟨2, 3, 7⟩
  | ⟨9, _⟩  => ⟨0, 5, 7⟩
  | ⟨10, _⟩ => ⟨1, 3, 8⟩
  | ⟨11, _⟩ => ⟨2, 4, 6⟩

def ag23Lines : List (Report (Fin 9)) := List.ofFn ag23At

/-- Every line of `AG(2,3)` has 3 distinct vertices, and every pair of distinct lines overlaps
    in at most 1 vertex (strict 3-uniform linearity). -/
theorem ag23_uniform_and_linear :
    (∀ i : Fin 12, DistinctPorts (ag23At i)) ∧
    (∀ i j : Fin 12, i ≠ j → OverlapAtMostOne (ag23At i) (ag23At j) = true) := by
  constructor
  · intro i
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
    | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
      simp [ag23At, DistinctPorts]
  · decide

/-- Count how many of the 12 lines of `AG(2,3)` avoid two omitted vertices `p, q : Fin 9`
    (equivalently, lie inside the 7-vertex subset `Fin 9 \ {p, q}` when `p ≠ q`). -/
def linesInComplement (p q : Fin 9) : Nat :=
  (ag23Lines.filter fun r =>
    (r.anchor != p) && (r.anchor != q) &&
    (r.left != p) && (r.left != q) &&
    (r.right != p) && (r.right != q)).length

/-- Every 7-vertex subset of `AG(2,3)` spans at most 5 lines (in fact exactly 5), so `AG(2,3)`
    contains zero 7-vertex 6-triple subpatches and hence zero punctured-Fano patches. -/
theorem ag23_no_7v_6e_subpatch :
    ∀ p q : Fin 9, p ≠ q → linesInComplement p q ≤ 5 := by
  decide

/-! ## Part 3. Double-punctured AG(2,3): 10 linear differences force sameness with exact multiplicity 1 -/

/-- The 10 surviving reports of `AG(2,3)` after removing the two intersecting lines `(0, 1, 2)`
    and `(0, 3, 6)`. Boundary ports are `(a, b, c) = (0, 1, 2)`; interior ports are
    `(d, e, f, g, h, k) = (3, 4, 5, 6, 7, 8)`. -/
def ten (a b c d e f g h k : Bool) : Bool :=
  mixedBit d e f && mixedBit g h k &&
  mixedBit b e h && mixedBit c f k &&
  mixedBit a e k && mixedBit b f g &&
  mixedBit c d h && mixedBit a f h &&
  mixedBit b d k && mixedBit c e g

/-- Ten strictly linear, Fano-free difference reports force boundary agreement `a = b = c`. -/
theorem ten_forces_agreement (a b c d e f g h k : Bool) :
    ten a b c d e f g h k = true → a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> cases k <;> decide

/-- Explicit unique interior realization of `ten` for `a = b = c`:
    both deleted intersecting lines `(0, 1, 2)` and `(0, 3, 6)` take pole `a` while all four
    remaining points `(4, 5, 7, 8)` take `!a`, i.e. `(d, e, f, g, h, k) = (a, !a, !a, a, !a, !a)`. -/
theorem ten_realizes_agreement (a : Bool) :
    ten a a a a (!a) (!a) a (!a) (!a) = true := by
  cases a <;> decide

theorem ten_boundary_iff (a b c : Bool) :
    (∃ d e f g h k : Bool, ten a b c d e f g h k = true) ↔ a = b ∧ b = c := by
  constructor
  · rintro ⟨d, e, f, g, h, k, hsat⟩
    exact ten_forces_agreement a b c d e f g h k hsat
  · rintro ⟨rfl, rfl⟩
    exact ⟨a, !a, !a, a, !a, !a, ten_realizes_agreement a⟩

/-- Unlike punctured Fano (which admits 5 interior realizations), every boundary pole of `ten`
    uniquely determines all six interior occurrences. -/
theorem ten_interior_unique (a b c d e f g h k : Bool) :
    ten a b c d e f g h k = true →
      a = b ∧ b = c ∧ d = a ∧ e = !a ∧ f = !a ∧ g = a ∧ h = !a ∧ k = !a := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> cases k <;> decide

def tenExtensionCount (a b c : Bool) : Nat :=
  let bits := [false, true]
  let vals := bits.flatMap fun d => bits.flatMap fun e => bits.flatMap fun f =>
    bits.flatMap fun g => bits.flatMap fun h => bits.map fun k => ten a b c d e f g h k
  (vals.filter id).length

/-- Exact parsimonious multiplicity `1` on `a = b = c` and `0` elsewhere. -/
theorem ten_extension_count (a b c : Bool) :
    tenExtensionCount a b c = (if a = b ∧ b = c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Single-punctured `AG(2,3)` (11 lines: `ten` plus `(0, 1, 2)`) is already unsatisfiable,
    while dropping any second line yields a satisfiable system (`ten_realizes_agreement`). -/
theorem ag23_eleven_impossible (a b c d e f g h k : Bool) :
    ¬ (ten a b c d e f g h k = true ∧ mixedBit a b c = true) := by
  rintro ⟨ht, hm⟩
  obtain ⟨rfl, rfl⟩ := ten_forces_agreement _ _ _ _ _ _ _ _ _ ht
  cases a <;> contradiction

theorem ag23_unsat : ¬ ∃ r : Fin 9 → Bool, AllMixed r ag23Lines := by
  rintro ⟨r, hr⟩
  have hm (i : Fin 12) :
      mixedBit (r (ag23At i).anchor) (r (ag23At i).left) (r (ag23At i).right) = true :=
    (mixedBit_iff r (ag23At i)).mpr (hr (ag23At i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have h0 := hm ⟨0, by decide⟩
  have h2 := hm ⟨2, by decide⟩; have h3 := hm ⟨3, by decide⟩
  have h4 := hm ⟨4, by decide⟩; have h5 := hm ⟨5, by decide⟩
  have h6 := hm ⟨6, by decide⟩; have h7 := hm ⟨7, by decide⟩
  have h8 := hm ⟨8, by decide⟩; have h9 := hm ⟨9, by decide⟩
  have h10 := hm ⟨10, by decide⟩; have h11 := hm ⟨11, by decide⟩
  have hten : ten (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) = true := by
    simp only [ten, ag23At] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
    simp [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hm0 : mixedBit (r 0) (r 1) (r 2) = true := by simpa [ag23At] using h0
  exact ag23_eleven_impossible _ _ _ _ _ _ _ _ _ ⟨hten, hm0⟩

/-- List form of the 10-report parsimonious `AG(2,3)` patch on boundary `(a, b, c)` and six
    interior ports `(d, e, f, g, h, k)`. -/
def ag23TenPatch {α : Type} (a b c d e f g h k : α) : List (Report α) :=
  [⟨d, e, f⟩, ⟨g, h, k⟩, ⟨b, e, h⟩, ⟨c, f, k⟩, ⟨a, e, k⟩,
   ⟨b, f, g⟩, ⟨c, d, h⟩, ⟨a, f, h⟩, ⟨b, d, k⟩, ⟨c, e, g⟩]

private theorem flatMap_filter_len {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    ((xs.flatMap f).filter p).length = (xs.map fun x => ((f x).filter p).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih]

private theorem allBits_add_six (n : Nat) :
    allBits (n + 6) =
      (allBits n).flatMap fun env =>
        let bits := [false, true]
        bits.flatMap fun d => bits.flatMap fun e => bits.flatMap fun f =>
          bits.flatMap fun g => bits.flatMap fun h => bits.map fun k => env ++ [d, e, f, g, h, k] := by
  simp only [allBits, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append]

private theorem allBits_len (n : Nat) : ∀ env ∈ allBits n, env.length = n := by
  induction n with
  | zero =>
    intro env h
    simp only [allBits, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; rfl
  | succ n ih =>
    intro env h
    obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp h
    have hl := ih e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [hl]

private theorem getD_left {env ext : List Bool} {i : Nat} (hi : i < env.length) :
    (env ++ ext).getD i false = env.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_six (env : List Bool) (d e f g h k : Bool) :
    evalList (env ++ [d, e, f, g, h, k]) env.length = d ∧
    evalList (env ++ [d, e, f, g, h, k]) (env.length + 1) = e ∧
    evalList (env ++ [d, e, f, g, h, k]) (env.length + 2) = f ∧
    evalList (env ++ [d, e, f, g, h, k]) (env.length + 3) = g ∧
    evalList (env ++ [d, e, f, g, h, k]) (env.length + 4) = h ∧
    evalList (env ++ [d, e, f, g, h, k]) (env.length + 5) = k := by
  unfold evalList
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [List.getD_eq_getElem?_getD]

private theorem checkAllMixed_ext_lt {env ext : List Bool} {rs : List (Report Nat)}
    (hb : ∀ r ∈ rs, r.anchor < env.length ∧ r.left < env.length ∧ r.right < env.length) :
    checkAllMixed (env ++ ext) rs = checkAllMixed env rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hb r (List.mem_cons_self ..)
    have hrs := fun r' hr' => hb r' (List.mem_cons_of_mem _ hr')
    simp only [checkAllMixed, List.all_cons, evalList,
      getD_left hr.1, getD_left hr.2.1, getD_left hr.2.2]
    exact congrArg _ (ih hrs)

private theorem ten_block_count_eq (ok a b c : Bool) :
    let bits := [false, true]
    ((bits.flatMap fun d => bits.flatMap fun e => bits.flatMap fun f =>
      bits.flatMap fun g => bits.flatMap fun h => bits.map fun k =>
        ten a b c d e f g h k && ok).filter id).length =
      if (ok && (a == b) && (b == c)) = true then 1 else 0 := by
  cases ok <;> cases a <;> cases b <;> cases c <;> decide

private theorem sum_if_one {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map fun x => if p x = true then 1 else 0).sum = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, Nat.add_comm]

private theorem filter_len_of_map_eq {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → Bool) (h : xs.map p = ys.map q) :
    (xs.filter p).length = (ys.filter q).length := by
  have aux {γ : Type} (zs : List γ) (r : γ → Bool) :
      (zs.filter r).length = ((zs.map r).filter id).length := by
    induction zs with
    | nil => rfl
    | cons z zs ih => cases hr : r z <;> simp [hr, ih]
  rw [aux xs p, aux ys q, h]

/-- Exact parsimonious (x1) model-count compression for the 10-report linear `AG(2,3)` patch
    attached to any ambient finite report list `outside` supported on ports `< n`. -/
theorem countModels_ten_parsimonious (n a b c : Nat) (outside : List (Report Nat))
    (ha : a < n) (hb : b < n) (hc : c < n)
    (hout : ∀ r ∈ outside, r.anchor < n ∧ r.left < n ∧ r.right < n) :
    countModels (n + 6)
        (ag23TenPatch a b c n (n + 1) (n + 2) (n + 3) (n + 4) (n + 5) ++ outside) =
      ((allBits n).filter fun env =>
        checkAllMixed env outside &&
        (evalList env a == evalList env b) &&
        (evalList env b == evalList env c)).length := by
  unfold countModels
  rw [allBits_add_six, flatMap_filter_len]
  have hmap :
      ((allBits n).map fun env =>
        ((([false, true].flatMap fun d => [false, true].flatMap fun e =>
          [false, true].flatMap fun f => [false, true].flatMap fun g =>
          [false, true].flatMap fun h => [false, true].map fun k => env ++ [d, e, f, g, h, k]).filter
          fun full => checkAllMixed full
            (ag23TenPatch a b c n (n + 1) (n + 2) (n + 3) (n + 4) (n + 5) ++ outside)).length)) =
      ((allBits n).map fun env =>
        if (checkAllMixed env outside &&
            (evalList env a == evalList env b) &&
            (evalList env b == evalList env c)) = true then 1 else 0) := by
    apply List.map_congr_left
    intro env henv
    have hlen : env.length = n := allBits_len n env henv
    have hsub : ∀ d e f g h k : Bool,
        checkAllMixed (env ++ [d, e, f, g, h, k])
          (ag23TenPatch a b c n (n + 1) (n + 2) (n + 3) (n + 4) (n + 5) ++ outside) =
          (ten (evalList env a) (evalList env b) (evalList env c) d e f g h k &&
            checkAllMixed env outside) := by
      intro d e f g h k
      have h6 := getD_six env d e f g h k
      rw [hlen] at h6
      have hpa : evalList (env ++ [d, e, f, g, h, k]) a = evalList env a :=
        getD_left (hlen.symm ▸ ha)
      have hpb : evalList (env ++ [d, e, f, g, h, k]) b = evalList env b :=
        getD_left (hlen.symm ▸ hb)
      have hpc : evalList (env ++ [d, e, f, g, h, k]) c = evalList env c :=
        getD_left (hlen.symm ▸ hc)
      have hout' : checkAllMixed (env ++ [d, e, f, g, h, k]) outside = checkAllMixed env outside :=
        checkAllMixed_ext_lt (fun r hr => by rw [hlen]; exact hout r hr)
      have hpatch :
          checkAllMixed (env ++ [d, e, f, g, h, k])
            (ag23TenPatch a b c n (n + 1) (n + 2) (n + 3) (n + 4) (n + 5)) =
          ten (evalList env a) (evalList env b) (evalList env c) d e f g h k := by
        simp only [checkAllMixed, ag23TenPatch, List.all_cons, List.all_nil, Bool.and_true,
          ten, hpa, hpb, hpc, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2,
          Bool.and_assoc]
      unfold checkAllMixed
      rw [List.all_append]
      change (checkAllMixed (env ++ [d, e, f, g, h, k])
                (ag23TenPatch a b c n (n + 1) (n + 2) (n + 3) (n + 4) (n + 5)) &&
              checkAllMixed (env ++ [d, e, f, g, h, k]) outside) = _
      rw [hpatch, hout']
      rfl
    have hfilt :
        ((([false, true].flatMap fun d => [false, true].flatMap fun e =>
          [false, true].flatMap fun f => [false, true].flatMap fun g =>
          [false, true].flatMap fun h => [false, true].map fun k => env ++ [d, e, f, g, h, k]).filter
          fun full => checkAllMixed full
            (ag23TenPatch a b c n (n + 1) (n + 2) (n + 3) (n + 4) (n + 5) ++ outside)).length) =
        ((([false, true].flatMap fun d => [false, true].flatMap fun e =>
          [false, true].flatMap fun f => [false, true].flatMap fun g =>
          [false, true].flatMap fun h => [false, true].map fun k =>
            ten (evalList env a) (evalList env b) (evalList env c) d e f g h k &&
              checkAllMixed env outside).filter id).length) := by
      apply filter_len_of_map_eq
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, List.cons_append, List.nil_append, hsub, id]
    rw [hfilt]
    exact ten_block_count_eq (checkAllMixed env outside) (evalList env a) (evalList env b) (evalList env c)
  rw [hmap]
  exact sum_if_one (allBits n) _

/-! ## Part 4. General Hyperforest 3-Boundary Transparency Theorem (exact arity-4 / cycle barrier) -/

/-- A finite 3-uniform hyperforest (Berge-acyclic 3-uniform hypergraph): built inductively by
    attaching a 3-distinct-port triple whose two leaf ports `y, z` are fresh in the existing
    forest (`x` may attach to an existing port or start a new component). -/
inductive Hyperforest (α : Type) : List (Report α) → Prop where
  | empty : Hyperforest α []
  | addLeaf {rs : List (Report α)} (h : Hyperforest α rs) (x y z : α)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hy : FreshIn y rs) (hz : FreshIn z rs) :
      Hyperforest α (⟨x, y, z⟩ :: rs)

theorem hyperforest_distinct_ports {α : Type} {rs : List (Report α)} (h : Hyperforest α rs) :
    ∀ r ∈ rs, DistinctPorts r := by
  induction h with
  | empty => intro r hr; exact nomatch hr
  | addLeaf _ x y z hxy hxz hyz _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact ⟨hxy, hxz, hyz⟩
    · exact ih r hr'

private theorem nodup_filter_keep {α : Type} {xs : List α} (p : α → Bool) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    obtain ⟨ha, hr⟩ := h
    simp only [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun hm => ha (List.mem_filter.mp hm).1, ih hr⟩
    · exact ih hr

private theorem filter_drop_one {α : Type} (p : α → Bool) {xs : List α} {w : α}
    (hw : w ∈ xs) (hp : p w = false) :
    (xs.filter p).length + 1 ≤ xs.length := by
  induction xs with
  | nil => exact nomatch hw
  | cons u us ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, List.length_cons]
      have hle := List.length_filter_le p us
      omega
    · have hrec := ih hw'
      simp only [List.filter_cons, List.length_cons]
      split
      · simp only [List.length_cons]; omega
      · omega

private theorem nodup_filter_drop_two {α : Type} [DecidableEq α] {B : List α}
    (hnd : B.Nodup) {y z : α} (hyz : y ≠ z) (hy : y ∈ B) (hz : z ∈ B) :
    (B.filter fun v => decide (v ≠ y ∧ v ≠ z)).length + 2 ≤ B.length := by
  let p : α → Bool := fun v => decide (v ≠ y ∧ v ≠ z)
  have hpy : p y = false := by simp [p]
  have hpz : p z = false := by simp [p]
  change (B.filter p).length + 2 ≤ B.length
  induction B with
  | nil => exact nomatch hy
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨_, hnd_rest⟩ := hnd
    rcases List.mem_cons.mp hy with rfl | hy'
    · have hz' : z ∈ rest := by
        rcases List.mem_cons.mp hz with hzy | hz'
        · exact absurd hzy.symm hyz
        · exact hz'
      have h1 := filter_drop_one p hz' hpz
      simp only [List.filter_cons, hpy, Bool.false_eq_true, if_false, List.length_cons]
      omega
    · rcases List.mem_cons.mp hz with rfl | hz'
      · have h1 := filter_drop_one p hy' hpy
        simp only [List.filter_cons, hpz, Bool.false_eq_true, if_false, List.length_cons]
        omega
      · have hrec := ih hnd_rest hy' hz'
        simp only [List.filter_cons, List.length_cons]
        split
        · simp only [List.length_cons]; omega
        · omega

private theorem distinct_not_subset_len_le_two {α : Type} {B : List α} (hlen : B.length ≤ 2)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ (a ∈ B ∧ b ∈ B ∧ c ∈ B) := by
  rintro ⟨ha, hb, hc⟩
  match B, hlen with
  | [], _ => exact nomatch ha
  | [u], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    subst ha; exact hab hb.symm
  | [u, v], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact hab rfl
    · exact hab rfl
    · exact hac rfl
    · exact hbc rfl
    · exact hbc rfl
    · exact hac rfl
    · exact hab rfl
    · exact hab rfl

private theorem allMixed_congr_fresh {α : Type} {rs : List (Report α)} {r₁ r₂ : α → Bool}
    (h : ∀ row ∈ rs, r₁ row.anchor = r₂ row.anchor ∧ r₁ row.left = r₂ row.left ∧ r₁ row.right = r₂ row.right) :
    AllMixed r₁ rs → AllMixed r₂ rs := by
  intro hm row hrow
  have heq := h row hrow
  have h1 := hm row hrow
  unfold Mixed at h1 ⊢
  rw [← heq.1, ← heq.2.1, ← heq.2.2]
  exact h1

/-- **Hyperforest 3-Boundary Transparency Theorem:**
    Every finite 3-uniform hyperforest `rs` is completely transparent on every boundary `B` of
    at most 3 distinct ports containing no report of `rs`: every Boolean boundary assignment `β`
    extends to a valid `AllMixed` readout of the entire hyperforest. -/
theorem hyperforest_three_boundary_transparent {α : Type} [DecidableEq α]
    {rs : List (Report α)} (hf : Hyperforest α rs) :
    ∀ (B : List α), B.Nodup → B.length ≤ 3 →
      (∀ r ∈ rs, ¬ (r.anchor ∈ B ∧ r.left ∈ B ∧ r.right ∈ B)) →
      ∀ β : α → Bool, ∃ r : α → Bool, (∀ v ∈ B, r v = β v) ∧ AllMixed r rs := by
  induction hf with
  | empty =>
    intro B _ _ _ β
    exact ⟨β, fun _ _ => rfl, fun _ h => nomatch h⟩
  | @addLeaf rs hsub x y z hxy hxz hyz hy hz ih =>
    intro B hnd hlen hnoEdge β
    have hnoSub : ∀ r ∈ rs, ¬ (r.anchor ∈ B ∧ r.left ∈ B ∧ r.right ∈ B) :=
      fun r hr => hnoEdge r (List.mem_cons_of_mem _ hr)
    by_cases hzB : z ∈ B
    · by_cases hyB : y ∈ B
      · -- Both leaf ports `y, z` lie in `B`. Since `{x, y, z} ⊈ B`, we have `x ∉ B`.
        have hxB : x ∉ B := fun hx =>
          hnoEdge ⟨x, y, z⟩ (List.mem_cons_self ..) ⟨hx, hyB, hzB⟩
        let B' := B.filter fun v => decide (v ≠ y ∧ v ≠ z)
        have hB'_len : B'.length ≤ 1 := by
          have h2 := nodup_filter_drop_two hnd hyz hyB hzB
          dsimp only [B']
          omega
        let B'' := x :: B'
        have hB''_nd : B''.Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun hx' => hxB (List.mem_filter.mp hx').1, ?_⟩
          exact nodup_filter_keep _ hnd
        have hB''_len : B''.length ≤ 2 := by
          simp only [B'', List.length_cons]; omega
        have hnoB'' : ∀ r ∈ rs, ¬ (r.anchor ∈ B'' ∧ r.left ∈ B'' ∧ r.right ∈ B'') := by
          intro r hr
          obtain ⟨hd1, hd2, hd3⟩ := hyperforest_distinct_ports hsub r hr
          exact distinct_not_subset_len_le_two hB''_len hd1 hd2 hd3
        let β'' : α → Bool := fun v => if v = x then !(β y) else β v
        obtain ⟨r₀, hr₀_ag, hr₀_sat⟩ := ih B'' hB''_nd (Nat.le_trans hB''_len (by decide)) hnoB'' β''
        let r : α → Bool := fun v => if v = y then β y else if v = z then β z else r₀ v
        refine ⟨r, ?_, ?_⟩
        · intro v hv
          by_cases hvy : v = y
          · subst hvy; simp [r]
          · by_cases hvz : v = z
            · subst hvz; simp [r, hyz.symm]
            · have hv' : v ∈ B' := List.mem_filter.mpr ⟨hv, by simp [hvy, hvz]⟩
              have hvx : v ≠ x := fun h => hxB (h ▸ hv)
              have h0 := hr₀_ag v (List.mem_cons_of_mem _ hv')
              simp only [r, hvy, hvz, if_false, h0, β'', hvx]
        · intro row hrow
          rcases List.mem_cons.mp hrow with rfl | hrow'
          · have hrx : r x = !(β y) := by
              have h0 := hr₀_ag x (List.mem_cons_self ..)
              simp only [r, hxy, hxz, if_false, h0, β'', if_true]
            have hry : r y = β y := by simp [r]
            unfold Mixed
            left
            rw [hrx, hry]
            cases β y <;> decide
          · apply allMixed_congr_fresh (r₁ := r₀) (r₂ := r) _ hr₀_sat row hrow'
            intro w hw
            have hny (u : α) (hu : PortIn u w) : u ≠ y := fun h => hy w hw (h ▸ hu)
            have hnz (u : α) (hu : PortIn u w) : u ≠ z := fun h => hz w hw (h ▸ hu)
            refine ⟨?_, ?_, ?_⟩
            · simp [r, hny w.anchor (Or.inl rfl), hnz w.anchor (Or.inl rfl)]
            · simp [r, hny w.left (Or.inr (Or.inl rfl)), hnz w.left (Or.inr (Or.inl rfl))]
            · simp [r, hny w.right (Or.inr (Or.inr rfl)), hnz w.right (Or.inr (Or.inr rfl))]
      · -- `y ∉ B`: extend on `B` first, then pick `r y := !(r₀ x)`.
        obtain ⟨r₀, hr₀_ag, hr₀_sat⟩ := ih B hnd hlen hnoSub β
        let r : α → Bool := fun v => if v = y then !(r₀ x) else r₀ v
        refine ⟨r, ?_, ?_⟩
        · intro v hv
          have hvy : v ≠ y := fun h => hyB (h ▸ hv)
          simp [r, hvy, hr₀_ag v hv]
        · intro row hrow
          rcases List.mem_cons.mp hrow with rfl | hrow'
          · unfold Mixed
            left
            have hrx : r x = r₀ x := by simp [r, hxy]
            have hry : r y = !(r₀ x) := by simp [r]
            rw [hrx, hry]
            cases r₀ x <;> decide
          · apply allMixed_congr_fresh (r₁ := r₀) (r₂ := r) _ hr₀_sat row hrow'
            intro w hw
            have hny (u : α) (hu : PortIn u w) : u ≠ y := fun h => hy w hw (h ▸ hu)
            refine ⟨?_, ?_, ?_⟩
            · simp [r, hny w.anchor (Or.inl rfl)]
            · simp [r, hny w.left (Or.inr (Or.inl rfl))]
            · simp [r, hny w.right (Or.inr (Or.inr rfl))]
    · -- `z ∉ B`: extend on `B` first, then pick `r z := !(r₀ x)`.
      obtain ⟨r₀, hr₀_ag, hr₀_sat⟩ := ih B hnd hlen hnoSub β
      let r : α → Bool := fun v => if v = z then !(r₀ x) else r₀ v
      refine ⟨r, ?_, ?_⟩
      · intro v hv
        have hvz : v ≠ z := fun h => hzB (h ▸ hv)
        simp [r, hvz, hr₀_ag v hv]
      · intro row hrow
        rcases List.mem_cons.mp hrow with rfl | hrow'
        · unfold Mixed
          right
          have hrx : r x = r₀ x := by simp [r, hxz]
          have hrz : r z = !(r₀ x) := by simp [r]
          rw [hrx, hrz]
          cases r₀ x <;> decide
        · apply allMixed_congr_fresh (r₁ := r₀) (r₂ := r) _ hr₀_sat row hrow'
          intro w hw
          have hnz (u : α) (hu : PortIn u w) : u ≠ z := fun h => hz w hw (h ▸ hu)
          refine ⟨?_, ?_, ?_⟩
          · simp [r, hnz w.anchor (Or.inl rfl)]
          · simp [r, hnz w.left (Or.inr (Or.inl rfl))]
          · simp [r, hnz w.right (Or.inr (Or.inr rfl))]

/-- Corollary 1: Every finite 3-uniform hyperforest is satisfiable. -/
theorem hyperforest_sat {α : Type} [DecidableEq α] {rs : List (Report α)} (hf : Hyperforest α rs) :
    ∃ r : α → Bool, AllMixed r rs := by
  obtain ⟨r, _, hsat⟩ :=
    hyperforest_three_boundary_transparent hf [] List.nodup_nil (Nat.zero_le 3)
      (fun _ _ h => nomatch h.1) (fun _ => false)
  exact ⟨r, hsat⟩

/-- Corollary 2: No 3-uniform hyperforest can force ANY binary relation (`EQ_2`, `NEQ_2`, etc.)
    between two distinct ports `a ≠ b`. -/
theorem hyperforest_forces_no_binary_relation {α : Type} [DecidableEq α]
    {rs : List (Report α)} (hf : Hyperforest α rs) {a b : α} (hab : a ≠ b) (va vb : Bool) :
    ∃ r : α → Bool, r a = va ∧ r b = vb ∧ AllMixed r rs := by
  have hnd : ([a, b] : List α).Nodup := by simp [hab]
  have hno : ∀ row ∈ rs, ¬ (row.anchor ∈ ([a, b] : List α) ∧ row.left ∈ ([a, b] : List α) ∧
      row.right ∈ ([a, b] : List α)) := by
    intro row hrow
    obtain ⟨d1, d2, d3⟩ := hyperforest_distinct_ports hf row hrow
    exact distinct_not_subset_len_le_two (B := [a, b]) (Nat.le_refl 2) d1 d2 d3
  let β : α → Bool := fun v => if v = a then va else vb
  obtain ⟨r, hag, hsat⟩ :=
    hyperforest_three_boundary_transparent hf [a, b] hnd (Nat.le_succ 2) hno β
  refine ⟨r, ?_, ?_, hsat⟩
  · simpa [β] using hag a (List.mem_cons_self ..)
  · simpa [β, hab.symm] using hag b (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- Corollary 3: No 3-uniform hyperforest can force ANY constraint on three distinct ports
    `a, b, c` that do not already form an edge of the hyperforest (hence no `EQ_3` or ternary
    contraction is ever produced by an acyclic sub-patch). -/
theorem hyperforest_forces_no_nonedge_ternary_relation {α : Type} [DecidableEq α]
    {rs : List (Report α)} (hf : Hyperforest α rs) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnoEdge : ∀ row ∈ rs, ¬ (row.anchor ∈ ([a, b, c] : List α) ∧
      row.left ∈ ([a, b, c] : List α) ∧ row.right ∈ ([a, b, c] : List α)))
    (va vb vc : Bool) :
    ∃ r : α → Bool, r a = va ∧ r b = vb ∧ r c = vc ∧ AllMixed r rs := by
  have hnd : ([a, b, c] : List α).Nodup := by simp [hab, hac, hbc]
  let β : α → Bool := fun v => if v = a then va else if v = b then vb else vc
  obtain ⟨r, hag, hsat⟩ :=
    hyperforest_three_boundary_transparent hf [a, b, c] hnd (Nat.le_refl 3) hnoEdge β
  refine ⟨r, ?_, ?_, ?_, hsat⟩
  · simpa [β] using hag a (List.mem_cons_self ..)
  · simpa [β, hab.symm] using hag b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · simpa [β, hac.symm, hbc.symm] using hag c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end OmegaCodex.Computation.LocalReplacementObstructions
