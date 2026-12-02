import Computation.LocalReplacementObstructions
import Computation.SignCancellation

/-!
# Counting-Factor Semiring, Pole-Flip Involution, and Parity/Mod-5 Blindness

Slice 4 of the Witnessed-Difference Erasure campaign (`OWE-51`).
Connects the counting multiplicities of Slices 1–3 (`x5` for punctured Fano, `x4` for the
5-vertex non-linear `EQ_2` patch, `x1` for double-punctured `AG(2,3)`) directly to
`Computation.SignCancellation` (DER-12901):

1. **Global pole-flip involution & even model counts (`totalCountHead_eq_two_mul_halfCount`):**
   On any nonempty finite port carrier `n + 1`, bitwise pole-flip `flipVec` reverses `allBitsHead (n + 1)`
   and preserves `checkAllMixed`, so `totalCountHead (n + 1) rs = 2 * halfCount n rs` (always even),
   and via `SignCancellation.involution_cancel` the pole-antisymmetrized signed sum vanishes
   identically (`signed_sum_vanishes`).
2. **Symmetry-broken half-count (`halfCount`) and modular blindness countermodels:**
   Fixing port `0` to `false` breaks global pole-flip symmetry. Yet modular counting on `halfCount`
   still cannot separate satisfiable from unsatisfiable instances:
   - **Mod-2 blindness (`mod2_blindness_countermodel`):** the 5-vertex non-linear `EQ_2` patch is
     satisfiable (`halfCount = 4`, `0 mod 2`) while `fanoComplete` is unsatisfiable (`halfCount = 0`).
   - **Mod-5 blindness (`mod5_blindness_countermodel`):** punctured Fano is satisfiable
     (`halfCount = 5`, `0 mod 5`) while `fanoComplete` is unsatisfiable (`halfCount = 0`).
   - By contrast, double-punctured `AG(2,3)` (`ag23TenPatch`) has `halfCount = 1`, preserving
     half-counts faithfully modulo every modulus `m >= 2`.
3. **Exact hypertree counts:** 1-edge report has `total = 6` (`half = 3`) and 2-edge hypertree
   has `total = 18` (`half = 9`), matching `2 * 3^m`.

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.ErasureCountingAndBarriers

open OmegaCodex.Computation
open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.DifferencePatchAlgebra
open OmegaCodex.Computation.LocalReplacementObstructions
open OmegaCodex.Computation.SignCancellation

/-! ## Part 1. Bitwise pole-flip symmetry, even total counts, and SignCancellation bridge -/

def flipVec (v : List Bool) : List Bool := v.map (!·)

theorem flipVec_invol (v : List Bool) : flipVec (flipVec v) = v := by
  induction v with
  | nil => rfl
  | cons b bs ih =>
    unfold flipVec at ih ⊢
    simp [ih]

theorem flipVec_length (v : List Bool) : (flipVec v).length = v.length := by
  simp [flipVec]

theorem flipVec_ne_self_of_nonempty {v : List Bool} (h : v ≠ []) : flipVec v ≠ v := by
  cases v with
  | nil => exact absurd rfl h
  | cons b bs =>
    intro heq
    have h0 : (!b) = b := (List.cons.inj heq).1
    cases b <;> exact Bool.noConfusion h0

theorem evalList_flipVec {v : List Bool} {i : Nat} (hi : i < v.length) :
    evalList (flipVec v) i = !(evalList v i) := by
  unfold evalList flipVec
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

private theorem mixedBit_flip (a b c : Bool) : mixedBit (!a) (!b) (!c) = mixedBit a b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem checkAllMixed_flipVec {v : List Bool} {rs : List (Report Nat)}
    (hb : ∀ r ∈ rs, r.anchor < v.length ∧ r.left < v.length ∧ r.right < v.length) :
    checkAllMixed (flipVec v) rs = checkAllMixed v rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hb r (List.mem_cons_self ..)
    have hrs := fun r' hr' => hb r' (List.mem_cons_of_mem _ hr')
    simp only [checkAllMixed, List.all_cons, evalList_flipVec hr.1,
      evalList_flipVec hr.2.1, evalList_flipVec hr.2.2, mixedBit_flip]
    exact congrArg _ (ih hrs)

/-- Prepend-ordered enumeration of all `2^n` Boolean vectors of length `n` (port `0` at head). -/
def allBitsHead : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBitsHead n).map (false :: ·) ++ (allBitsHead n).map (true :: ·)

theorem allBitsHead_length (n : Nat) : ∀ v ∈ allBitsHead n, v.length = n := by
  induction n with
  | zero =>
    intro v hv
    simp only [allBitsHead, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; rfl
  | succ n ih =>
    intro v hv
    simp only [allBitsHead, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih u hu]

private theorem nodup_map_cons (b : Bool) {xs : List (List Bool)} (h : xs.Nodup) :
    (xs.map (b :: ·)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact h.1 ((List.cons.inj heq).2 ▸ hy)

theorem allBitsHead_nodup (n : Nat) : (allBitsHead n).Nodup := by
  induction n with
  | zero =>
    rw [allBitsHead, List.nodup_cons]
    exact ⟨fun h => List.not_mem_nil h, List.nodup_nil⟩
  | succ n ih =>
    unfold allBitsHead
    rw [List.nodup_append]
    refine ⟨nodup_map_cons false ih, nodup_map_cons true ih, ?_⟩
    intro x hx y hy heq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact Bool.noConfusion (List.cons.inj heq).1

theorem flipVec_mem_allBitsHead (n : Nat) : ∀ v ∈ allBitsHead n, flipVec v ∈ allBitsHead n := by
  induction n with
  | zero =>
    intro v hv
    simp only [allBitsHead, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; exact List.mem_cons_self ..
  | succ n ih =>
    intro v hv
    simp only [allBitsHead, List.mem_append, List.mem_map] at hv ⊢
    rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · right; exact ⟨flipVec u, ih u hu, rfl⟩
    · left; exact ⟨flipVec u, ih u hu, rfl⟩

/-- Bitwise pole-flip reverses `allBitsHead n` exactly. -/
theorem allBitsHead_map_flip (n : Nat) :
    (allBitsHead n).map flipVec = (allBitsHead n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold allBitsHead
    rw [List.map_append, List.reverse_append, List.map_map, List.map_map,
        ← List.map_reverse, ← List.map_reverse, ← ih, List.map_map, List.map_map]
    have h1 : (flipVec ∘ (false :: ·)) = ((true :: ·) ∘ flipVec) := by funext u; rfl
    have h2 : (flipVec ∘ (true :: ·)) = ((false :: ·) ∘ flipVec) := by funext u; rfl
    rw [h1, h2]

private theorem filter_reverse_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.reverse.filter p).length = (xs.filter p).length := by
  rw [List.filter_reverse, List.length_reverse]

private theorem filter_map_eq_length {α β : Type} (xs : List α) (f : α → β)
    (p : β → Bool) (q : α → Bool) (heq : ∀ x ∈ xs, p (f x) = q x) :
    ((xs.map f).filter p).length = (xs.filter q).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := heq x (List.mem_cons_self ..)
    have hxs := fun y hy => heq y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.filter_cons, hx]
    cases hq : q x <;> simp [ih hxs]

/-- Symmetry-broken model count fixing port `0` to `false` (each antipodal pair counted once). -/
def halfCount (n : Nat) (rs : List (Report Nat)) : Nat :=
  (((allBitsHead n).map (false :: ·)).filter fun v => checkAllMixed v rs).length

def totalCountHead (n : Nat) (rs : List (Report Nat)) : Nat :=
  ((allBitsHead n).filter fun v => checkAllMixed v rs).length

/-- Every nonempty finite witness-erasure instance has an even total number of compatible
    two-pole readouts, equal to `2 * halfCount n rs`. -/
theorem totalCountHead_eq_two_mul_halfCount (n : Nat) (rs : List (Report Nat))
    (hb : ∀ r ∈ rs, r.anchor < n + 1 ∧ r.left < n + 1 ∧ r.right < n + 1) :
    totalCountHead (n + 1) rs = 2 * halfCount n rs := by
  unfold totalCountHead halfCount
  simp only [allBitsHead]
  rw [List.filter_append, List.length_append]
  have htrue :
      (((allBitsHead n).map (true :: ·)).filter fun v => checkAllMixed v rs).length =
      (((allBitsHead n).map (false :: ·)).filter fun v => checkAllMixed v rs).length := by
    have hrev :
        (((allBitsHead n).map (true :: ·)).filter fun v => checkAllMixed v rs).length =
        ((((allBitsHead n).reverse).map (true :: ·)).filter fun v => checkAllMixed v rs).length := by
      rw [List.map_reverse, filter_reverse_length]
    rw [hrev, ← allBitsHead_map_flip n, List.map_map]
    rw [filter_map_eq_length (allBitsHead n) ((true :: ·) ∘ flipVec)
          (fun v => checkAllMixed v rs) (fun u => checkAllMixed (false :: u) rs)]
    · symm
      exact filter_map_eq_length (allBitsHead n) (false :: ·)
        (fun v => checkAllMixed v rs) (fun u => checkAllMixed (false :: u) rs) (fun _ _ => rfl)
    · intro u hu
      have hlen : (false :: u).length = n + 1 := by simp [allBitsHead_length n u hu]
      have hfl := checkAllMixed_flipVec (v := false :: u) (rs := rs)
        (fun r hr => by rw [hlen]; exact hb r hr)
      simpa [flipVec] using hfl
  rw [htrue, Nat.two_mul]

theorem totalCountHead_mod_two_zero (n : Nat) (rs : List (Report Nat))
    (hb : ∀ r ∈ rs, r.anchor < n + 1 ∧ r.left < n + 1 ∧ r.right < n + 1) :
    totalCountHead (n + 1) rs % 2 = 0 := by
  rw [totalCountHead_eq_two_mul_halfCount n rs hb]
  exact Nat.mul_mod_right 2 _

/-- Antisymmetrized weight on length-`(n + 1)` vectors assigning `+1` to compatible readouts
    with port `0 = false`, `-1` to those with port `0 = true`, and `0` otherwise. -/
def poleSignedWeight (n : Nat) (rs : List (Report Nat)) (v : List Bool) : Int :=
  if v.length == n + 1 && checkAllMixed v rs then (if v.getD 0 false then -1 else 1) else 0

/-- Direct bridge to `Computation.SignCancellation.involution_cancel` (DER-12901):
    bitwise pole-flip is a fixed-point-free sign-reversing involution on `allBitsHead (n + 1)`,
    so the pole-antisymmetrized signed sum vanishes identically on every instance. -/
theorem signed_sum_vanishes (n : Nat) (rs : List (Report Nat))
    (hb : ∀ r ∈ rs, r.anchor < n + 1 ∧ r.left < n + 1 ∧ r.right < n + 1) :
    ((allBitsHead (n + 1)).map (poleSignedWeight n rs)).sum = 0 := by
  have hrev : ∀ v : List Bool, flipVec v ≠ v →
      poleSignedWeight n rs (flipVec v) = - poleSignedWeight n rs v := by
    intro v _
    unfold poleSignedWeight
    cases hbeq : (v.length == n + 1) with
    | false =>
      have hfl_beq : ((flipVec v).length == n + 1) = false := by rw [flipVec_length]; exact hbeq
      simp [hfl_beq]
    | true =>
      have hlen : v.length = n + 1 := beq_iff_eq.mp hbeq
      have hfl_len : (flipVec v).length = n + 1 := by rw [flipVec_length, hlen]
      have hfl_beq : ((flipVec v).length == n + 1) = true := beq_iff_eq.mpr hfl_len
      have hchk : checkAllMixed (flipVec v) rs = checkAllMixed v rs :=
        checkAllMixed_flipVec (fun r hr => by rw [hlen]; exact hb r hr)
      have h0 : (flipVec v).getD 0 false = !(v.getD 0 false) := by
        have hpos : 0 < v.length := hlen.symm ▸ Nat.zero_lt_succ n
        have := evalList_flipVec (v := v) (i := 0) hpos
        simpa [evalList] using this
      simp only [hfl_beq, Bool.true_and, hchk, h0]
      cases checkAllMixed v rs <;> cases v.getD 0 false <;> rfl
  have hcancel := SignCancellation.involution_cancel flipVec (poleSignedWeight n rs)
    flipVec_invol hrev (allBitsHead (n + 1)) (allBitsHead_nodup (n + 1))
    (flipVec_mem_allBitsHead (n + 1))
  rw [hcancel]
  have hzero : ∀ v ∈ allBitsHead (n + 1),
      SignCancellation.fixedPart flipVec (poleSignedWeight n rs) v = 0 := by
    intro v hv
    have hlen : v.length = n + 1 := allBitsHead_length (n + 1) v hv
    have hne : v ≠ [] := by intro h; subst h; exact Nat.noConfusion hlen
    have hnotfix : flipVec v ≠ v := flipVec_ne_self_of_nonempty hne
    unfold SignCancellation.fixedPart
    simp [hnotfix]
  have hmap : (allBitsHead (n + 1)).map (SignCancellation.fixedPart flipVec (poleSignedWeight n rs)) =
      (allBitsHead (n + 1)).map (fun _ => (0 : Int)) :=
    List.map_congr_left hzero
  rw [hmap]
  induction (allBitsHead (n + 1)) with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-! ## Part 2. Concrete modular blindness countermodels & exact hypertree counts (zero axioms) -/

def fanoCompleteNat : List (Report Nat) := fanoComplete 0 1 2 3 4 5 6
def fanoPatchNat : List (Report Nat) := fanoPatch 0 1 2 3 4 5 6
def ag23TenNat : List (Report Nat) := ag23TenPatch 0 1 2 3 4 5 6 7 8
def eq2NonLinearNat : List (Report Nat) :=
  [⟨0, 2, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 4⟩, ⟨1, 2, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 4⟩]

/-- Mod-2 half-count blindness: `eq2NonLinearNat` is satisfiable with `halfCount = 4` (`0 mod 2`),
    while `fanoCompleteNat` is unsatisfiable with `halfCount = 0` (`0 mod 2`). -/
theorem mod2_blindness_countermodel :
    halfCount 4 eq2NonLinearNat = 4 ∧
    halfCount 4 eq2NonLinearNat % 2 = 0 ∧
    halfCount 6 fanoCompleteNat = 0 ∧
    halfCount 6 fanoCompleteNat % 2 = 0 := by
  decide

/-- Mod-5 half-count blindness: `fanoPatchNat` is satisfiable with `halfCount = 5` (`0 mod 5`),
    while `fanoCompleteNat` is unsatisfiable with `halfCount = 0` (`0 mod 5`). -/
theorem mod5_blindness_countermodel :
    halfCount 6 fanoPatchNat = 5 ∧
    halfCount 6 fanoPatchNat % 5 = 0 ∧
    halfCount 6 fanoCompleteNat = 0 ∧
    halfCount 6 fanoCompleteNat % 5 = 0 := by
  decide

/-- Parsimonious contrast: `ag23TenNat` (10 linear reports on 9 ports) has `halfCount = 1`,
    leaving `1 mod m ≠ 0` for every modulus `m >= 2`. -/
theorem ag23Ten_halfCount_one :
    halfCount 8 ag23TenNat = 1 ∧ totalCountHead 9 ag23TenNat = 2 := by
  decide +kernel

/-- Exact hypertree model counts (`2 * 3^m`) for `m = 1` and `m = 2`. -/
theorem hypertree_small_counts :
    totalCountHead 3 [⟨0, 1, 2⟩] = 6 ∧
    halfCount 2 [⟨0, 1, 2⟩] = 3 ∧
    totalCountHead 5 [⟨0, 1, 2⟩, ⟨2, 3, 4⟩] = 18 ∧
    halfCount 4 [⟨0, 1, 2⟩, ⟨2, 3, 4⟩] = 9 := by
  decide

/-! ## Part 3. Sealed-Interior Scope Boundary for Mod-5 Compression -/

/-- Unsealed 7-report countermodel (`fanoPatch` plus `NAE(0, 1, 3)` touching interior port `3`):
    breaks interior interchangeability, leaving `totalCountHead = 8` and `halfCount = 4 ≢ 0 (mod 5)`. -/
def fanoBreached7Nat : List (Report Nat) :=
  fanoPatch 0 1 2 3 4 5 6 ++ [⟨0, 1, 3⟩]

/-- Strictly 3-uniform, strictly linear 14-vertex, 16-report countermodel attaching
    `ag23TenPatch` equality wire `(0, 3)` between boundary port `0` and interior port `3` with fresh
    ports `7..13` (since `(0, 1, 2)` is deleted in `ag23TenPatch`, no triple of the equality block
    contains both `0` and `3`, preserving pairwise intersection `≤ 1`). -/
def fanoBreachedLinear14Nat : List (Report Nat) :=
  fanoPatch 0 1 2 3 4 5 6 ++ ag23TenPatch 0 3 7 8 9 10 11 12 13

private def checkStrictlyLinearNat (rs : List (Report Nat)) : Bool :=
  rs.all (fun r => decide (r.anchor ≠ r.left) && decide (r.anchor ≠ r.right) && decide (r.left ≠ r.right)) &&
  rs.all (fun r₁ => rs.all fun r₂ =>
    decide (r₁ = r₂) ||
    decide ((([r₁.anchor, r₁.left, r₁.right]).filter fun x =>
      decide (x ∈ [r₂.anchor, r₂.left, r₂.right])).length ≤ 1))

section UnsealedFanoMod5
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- **Unsealed Punctured-Fano Mod-5 Counterexamples (`[propext, Quot.sound]`):**
    1. Adding `NAE(0, 1, 3)` to `fanoPatch` yields `8` models (`halfCount = 4 ≢ 0 mod 5`).
    2. Attaching `ag23TenPatch 0 3 7..13` to `fanoPatch` yields a **strictly 3-uniform, strictly
       linear** 14-vertex, 16-report instance containing `fanoPatch` as a sub-hypergraph whose
       total model count is `2` (`halfCount = 1 ≢ 0 mod 5`).
    Thus the `×5` / `mod 5 = 0` factor holds when the ambient context meets `fanoPatch` ONLY
    through its declared boundary `{0, 1, 2}` (`countModels_fano_compression` in `DER-44977`), and
    is no longer guaranteed once external reports touch interior ports `{3, 4, 5, 6}` (it can fail,
    as below, though e.g. adjoining `NAE(3, 7, 8)` with fresh `7, 8` gives `30` models and
    `halfCount = 15`). -/
theorem fano_unsealed_interior_breaks_mod5 :
    fanoBreached7Nat.length = 7 ∧
    totalCountHead 7 fanoBreached7Nat = 8 ∧
    halfCount 6 fanoBreached7Nat = 4 ∧
    halfCount 6 fanoBreached7Nat % 5 ≠ 0 ∧
    fanoBreachedLinear14Nat.length = 16 ∧
    checkStrictlyLinearNat fanoBreachedLinear14Nat = true ∧
    totalCountHead 14 fanoBreachedLinear14Nat = 2 ∧
    halfCount 13 fanoBreachedLinear14Nat = 1 ∧
    halfCount 13 fanoBreachedLinear14Nat % 5 ≠ 0 := by
  decide +kernel

end UnsealedFanoMod5

end OmegaCodex.Computation.ErasureCountingAndBarriers
