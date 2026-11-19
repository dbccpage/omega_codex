import BlackHoles.ReportFibre
/-!
# Fibre sizes kept by a reversible step on every finite carrier (Milestone 8, OWE-10800)

`BlackHoles.ReportFibre` (DER-12800) carries read-back existence across any `Reversible`
step on an arbitrary carrier, and checks fibre counts on its four-state `(Bool × Bool)`
fixture. This module establishes the general finite-carrier fibre-size invariance statement
(`OWE-10800`) in core Lean 4.33 without imports beyond `BlackHoles.ReportFibre`.

Terms (what must hold for the result to count):
* `α` is a carrier listed without duplicates by `L : List α` (`L.Nodup` and `∀ x : α, x ∈ L`);
* `U : Reversible α` is a full-state step with an explicitly supplied two-sided inverse;
* `r : α → β` is a report into a type with decidable equality (or a Boolean test `P : α → Bool`).

Results:
* `nodup_sub_length_le`: if `L1` has no duplicates and every member of `L1` lies in `L2`,
  then `L1.length ≤ L2.length` (established by splitting `L2` at the head of `L1`, with no
  decidable-equality requirement on the carrier `α`).
* `reversible_pred_count_eq`: for every Boolean predicate `P : α → Bool`,
  `(L.filter (fun s => P (U.step s))).length = (L.filter P).length`.
* `reversible_fibre_size_eq` and `reversible_beq_fibre_size_eq`: for every report `r : α → β`
  and every report value `b : β`, the fibre of `fun s => r (U.step s)` over `b` has the same
  count on `L` as the fibre of `r` over `b`.
* `mergeBool_changes_fibre_size`: without reversibility, a step on `Bool × Bool` changes fibre
  sizes even on the same four-state carrier list.

Finite only; no claim about astrophysical black holes, Hawking radiation, or real-valued entropy.
-/

namespace BlackHoles.FibreSizeInvariance

open BlackHoles.ReportFibre

universe u v

/-- Reversing the roles of `step` and `back` gives the inverse `Reversible` step. -/
def reversibleSymm {α : Type u} (U : Reversible α) : Reversible α where
  step := U.back
  back := U.step
  back_step := U.step_back
  step_back := U.back_step

/-- Any membership witness in a list splits the list around that occurrence. -/
theorem mem_split {α : Type u} {x : α} : ∀ {L : List α}, x ∈ L →
    ∃ A B : List α, L = A ++ x :: B
  | [], h => nomatch h
  | _ :: ys, .head _ => ⟨[], ys, rfl⟩
  | y :: _, .tail _ hm =>
    let ⟨A, B, hAB⟩ := mem_split hm
    ⟨y :: A, B, by rw [hAB]; rfl⟩

theorem mem_append_of_mem_cons_ne {α : Type u} {y x : α} (hne : y ≠ x) :
    ∀ {A B : List α}, y ∈ A ++ x :: B → y ∈ A ++ B
  | [], B, h => by
    cases h with
    | head _ => exact absurd rfl hne
    | tail _ hm => exact hm
  | z :: A, B, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hm => exact .tail z (mem_append_of_mem_cons_ne hne hm)

theorem length_append_cons {α : Type u} (A : List α) (x : α) (B : List α) :
    (A ++ x :: B).length = (A ++ B).length + 1 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.cons_append, List.length_cons, ih]

/-- A duplicate-free list contained in `L2` is no longer than `L2`. -/
theorem nodup_sub_length_le {α : Type u} :
    ∀ (L1 L2 : List α), L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hxs_nd⟩ := hnd
    obtain ⟨A, B, rfl⟩ := mem_split (hsub x (.head xs))
    have hxs_sub : ∀ y ∈ xs, y ∈ A ++ B := by
      intro y hy
      have hne : y ≠ x := fun e => hx_not (e ▸ hy)
      exact mem_append_of_mem_cons_ne hne (hsub y (.tail x hy))
    have ih := nodup_sub_length_le xs (A ++ B) hxs_nd hxs_sub
    rw [List.length_cons, length_append_cons]
    exact Nat.succ_le_succ ih

theorem nodup_filter {α : Type u} (P : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter P).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hxs_nd⟩ := hnd
    rw [List.filter_cons]
    cases hP : P x
    · exact nodup_filter P hxs_nd
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, nodup_filter P hxs_nd⟩
      intro hm
      exact hx_not ((List.mem_filter.mp hm).1)

theorem nodup_map_of_injective {α : Type u} {β : Type v} {f : α → β} (hf : Injective f) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hxs_nd⟩ := hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_of_injective hf hxs_nd⟩
    rintro ⟨y, hy, hfy⟩
    exact hx_not (hf y x hfy ▸ hy)

theorem reversible_pred_count_le {α : Type u} (U : Reversible α) (L : List α)
    (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L) (P : α → Bool) :
    (L.filter (fun s => P (U.step s))).length ≤ (L.filter P).length := by
  let L1 := (L.filter (fun s => P (U.step s))).map U.step
  have hlen : L1.length = (L.filter (fun s => P (U.step s))).length := List.length_map _
  rw [← hlen]
  apply nodup_sub_length_le L1 (L.filter P)
  · exact nodup_map_of_injective (reversible_injective U) (nodup_filter _ hnd)
  · intro y hy
    rcases List.mem_map.mp hy with ⟨s, hs, rfl⟩
    have hPs : P (U.step s) = true := (List.mem_filter.mp hs).2
    exact List.mem_filter.mpr ⟨hall (U.step s), hPs⟩

/-- Every Boolean test keeps its count across a reversible step on a complete duplicate-free
carrier list. -/
theorem reversible_pred_count_eq {α : Type u} (U : Reversible α) (L : List α)
    (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L) (P : α → Bool) :
    (L.filter (fun s => P (U.step s))).length = (L.filter P).length := by
  have h1 := reversible_pred_count_le U L hnd hall P
  have h2 := reversible_pred_count_le (reversibleSymm U) L hnd hall (fun s => P (U.step s))
  have heq : (fun s => P (U.step ((reversibleSymm U).step s))) = P := by
    funext s
    exact congrArg P (U.step_back s)
  rw [heq] at h2
  exact Nat.le_antisymm h1 h2

/-- General finite-carrier fibre-size invariance (`OWE-10800`): for any report `r : α → β`
into a type with decidable equality, a reversible step keeps the size of every fibre on `L`. -/
theorem reversible_fibre_size_eq {α : Type u} {β : Type v} [DecidableEq β]
    (U : Reversible α) (L : List α) (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L)
    (r : α → β) (b : β) :
    (L.filter (fun s => decide (r (U.step s) = b))).length =
      (L.filter (fun s => decide (r s = b))).length :=
  reversible_pred_count_eq U L hnd hall (fun s => decide (r s = b))

/-- `BEq` presentation matching `ReportFibre.fibreCount`. -/
theorem reversible_beq_fibre_size_eq {α : Type u} {β : Type v} [BEq β]
    (U : Reversible α) (L : List α) (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L)
    (r : α → β) (b : β) :
    (L.filter (fun s => r (U.step s) == b)).length =
      (L.filter (fun s => r s == b)).length :=
  reversible_pred_count_eq U L hnd hall (fun s => r s == b)

/-- Specialised to `ReportFibre.allStates`: recovers the `tangleRev` fibre-count equality for
every report `r : Bool × Bool → Bool` and value `b : Bool`. -/
theorem allStates_nodup : allStates.Nodup := by decide

theorem tangle_preserves_any_bool_fibre (r : Bool × Bool → Bool) (b : Bool) :
    fibreCount (fun s => r (tangleRev.step s)) b = fibreCount r b :=
  reversible_beq_fibre_size_eq tangleRev allStates allStates_nodup allStates_complete r b

/-- Negative control: a non-reversible step on `Bool × Bool` alters report fibre sizes on the
same duplicate-free complete carrier list. -/
def mergeBool (s : Bool × Bool) : Bool × Bool := (false, s.1 || s.2)

theorem mergeBool_changes_fibre_size :
    fibreCount (fun s => outside (mergeBool s)) false = 1 ∧
    fibreCount outside false = 2 := by decide

end BlackHoles.FibreSizeInvariance
