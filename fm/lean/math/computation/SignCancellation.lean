/-!
# Sign cancellation as a cheap presentation: a sign-reversing involution

Milestone 9 of `dag/derivations/08_spine/milestones/top_ten_milestones.md` (P versus NP:
search against checking), sub-derivation 7: finite cases where a signed sum has a sign-free
presentation. New statements, written from the idea of TFQM
`FSP-INVOLUTION-PAIR-CANCELLATION`; the TFQM source was not read for this module and nothing is
copied from it.

Setting. A finite enumeration is a duplicate-free list `l`. An involution `ι` maps `l` into
itself (`ι (ι x) = x`). A weight `f : α → Int` is reversed by `ι` off its fixed points:
`ι x ≠ x → f (ι x) = - f x`.

* `sum_map_erase`: removing one listed element removes its weight from the sum.
* `involution_cancel` (the cancellation, by induction on a length bound in `involution_cancel_le`): the signed sum of `f` over `l` equals the sum of the
  weight kept only at fixed points, `fixedPart ι f x = if ι x = x then f x else 0`.
* `involution_cancel_filter`: the same sum over the fixed points listed alone.
* `sum_fixedPart_filter`, `sum_map_one`, `sum_map_eq_one`: bookkeeping for the two forms below.
* `involution_cancel_count`: when `f` is `1` at every fixed point, the signed sum is the number
  of fixed points, a sign-free count.

Fixtures (decided). `cube3` lists the 8 Bool triples. The weight of the cubic `x0 x1 x2`,
`(-1)^(x0 x1 x2)`, is reversed by the involution that flips `x2` when `x0 x1` holds and fixes
every other triple (`cubic_hyps`). The signed sum is 6 (`cubic_signed_sum`), the 6 fixed
points each carry `+1` (`cubic_fixed_count`), so the signed sum is the count of triples with
`x0 x1` false (`cubic_cheap`). The same sum is `S = 6` of DER-193 (`SignedSumCount`,
`x012_counts`). Countermodel (decided): the involution that flips `x0` everywhere has no fixed
points, but it does not reverse this weight (`flip0_not_reversing`); the signed sum is 6, not
the empty fixed sum 0 (`flip0_breaks_cancellation`). So the reversing hypothesis carries the
identity.

What this does not say. The involution is supplied. Finding a sign-reversing involution, or
deciding whether one with few fixed points exists, is not addressed; for general degree-3
signed sums that would bear on #P-hard counting (cited in DER-193). Nothing here bears on the
fermion sign problem or on P versus NP (OWE-51).

Terms: Lean 4.33 core host; a duplicate-free list as the finite enumeration; a supplied
involution; integer weights. Rust replay: `code/rust/src/spine/sign_cancellation.rs`.
-/

namespace OmegaCodex.Computation.SignCancellation

variable {α : Type} [DecidableEq α]

/-- The weight kept only at fixed points. -/
def fixedPart (ι : α → α) (f : α → Int) (x : α) : Int := if ι x = x then f x else 0

theorem sum_map_erase (g : α → Int) :
    ∀ (l : List α) (a : α), a ∈ l → (l.map g).sum = g a + ((l.erase a).map g).sum
  | [], a, h => by cases h
  | b :: l, a, h => by
    by_cases hb : b = a
    · subst hb
      rw [List.erase_cons_head]
      simp
    · have ha : a ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      rw [List.erase_cons_tail (by simpa using hb)]
      simp only [List.map_cons, List.sum_cons]
      rw [sum_map_erase g l a ha]
      omega

/-- Core-only replacement for `List.length_erase_of_mem` (which uses `Classical.choice`). -/
theorem length_erase_mem : ∀ (l : List α) (a : α), a ∈ l → (l.erase a).length + 1 = l.length
  | [], a, h => by cases h
  | b :: l, a, h => by
    by_cases hb : b = a
    · subst hb; rw [List.erase_cons_head]; rfl
    · have ha : a ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      rw [List.erase_cons_tail (by simpa using hb), List.length_cons, List.length_cons,
        length_erase_mem l a ha]

/-- Core-only replacement for `List.Nodup.mem_erase_iff` (which uses `Classical.choice`). -/
theorem mem_erase_nodup : ∀ (l : List α) (a b : α), l.Nodup → (a ∈ l.erase b ↔ a ≠ b ∧ a ∈ l)
  | [], a, b, _ => by simp
  | c :: l, a, b, hnd => by
    have ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hcb : c = b
    · subst hcb
      rw [List.erase_cons_head]
      constructor
      · intro h; exact ⟨fun he => hc (he ▸ h), List.mem_cons_of_mem _ h⟩
      · rintro ⟨hne, h⟩
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hne
        · exact h
    · rw [List.erase_cons_tail (by simpa using hcb), List.mem_cons, List.mem_cons,
        mem_erase_nodup l a b hnd']
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨fun he => hcb (h ▸ he), Or.inl h⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h⟩

theorem involution_cancel_le (ι : α → α) (f : α → Int) (hinv : ∀ x, ι (ι x) = x)
    (hrev : ∀ x, ι x ≠ x → f (ι x) = - f x) :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.Nodup → (∀ x ∈ l, ι x ∈ l) →
      (l.map f).sum = (l.map (fixedPart ι f)).sum
  | _, [], _, _, _ => rfl
  | 0, _ :: _, hn, _, _ => by simp at hn
  | n + 1, x :: rest, hn, hnd, hcl => by
    have hn' : rest.length ≤ n := by simp at hn; omega
    have ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hfix : ι x = x
    · have hcl' : ∀ y ∈ rest, ι y ∈ rest := by
        intro y hy
        rcases List.mem_cons.mp (hcl y (List.mem_cons_of_mem _ hy)) with h | h
        · have : y = x := by rw [← hinv y, h, hfix]
          subst this; exact absurd hy hx
        · exact h
      simp only [List.map_cons, List.sum_cons]
      rw [involution_cancel_le ι f hinv hrev n rest hn' hnd' hcl']
      simp [fixedPart, hfix]
    · have hix : ι x ∈ rest := by
        rcases List.mem_cons.mp (hcl x List.mem_cons_self) with h | h
        · exact absurd h hfix
        · exact h
      have hnd'' : (rest.erase (ι x)).Nodup := hnd'.erase _
      have hcl'' : ∀ y ∈ rest.erase (ι x), ι y ∈ rest.erase (ι x) := by
        intro y hy
        have ⟨hy1, hy2⟩ := (mem_erase_nodup rest _ _ hnd').mp hy
        refine (mem_erase_nodup rest _ _ hnd').mpr ⟨fun h => hx (by
          have hyx : y = x := by rw [← hinv y, h, hinv]
          exact hyx ▸ hy2), ?_⟩
        rcases List.mem_cons.mp (hcl y (List.mem_cons_of_mem _ hy2)) with h | h
        · exact absurd (by rw [← hinv y, h] : y = ι x) hy1
        · exact h
      have hlen : (rest.erase (ι x)).length ≤ n := by
        have := length_erase_mem rest (ι x) hix; omega
      have hrec := involution_cancel_le ι f hinv hrev n (rest.erase (ι x)) hlen hnd'' hcl''
      have h1 := sum_map_erase f rest (ι x) hix
      have h2 := sum_map_erase (fixedPart ι f) rest (ι x) hix
      have hfx : fixedPart ι f x = 0 := by simp [fixedPart, hfix]
      have hfix' : ι (ι x) ≠ ι x := by rw [hinv]; exact fun h => hfix h.symm
      have hfix2 : fixedPart ι f (ι x) = 0 := by simp [fixedPart, hfix']
      have hneg := hrev x hfix
      simp only [List.map_cons, List.sum_cons]
      rw [h1, h2, hrec, hfx, hfix2, hneg]
      omega

theorem involution_cancel (ι : α → α) (f : α → Int) (hinv : ∀ x, ι (ι x) = x)
    (hrev : ∀ x, ι x ≠ x → f (ι x) = - f x) (l : List α) (hnd : l.Nodup)
    (hcl : ∀ x ∈ l, ι x ∈ l) : (l.map f).sum = (l.map (fixedPart ι f)).sum :=
  involution_cancel_le ι f hinv hrev l.length l (Nat.le_refl _) hnd hcl

theorem sum_fixedPart_filter (ι : α → α) (f : α → Int) :
    ∀ l : List α, (l.map (fixedPart ι f)).sum = ((l.filter (fun x => ι x = x)).map f).sum
  | [] => rfl
  | x :: l => by
    by_cases h : ι x = x
    · simp [fixedPart, h, List.filter_cons, sum_fixedPart_filter ι f l]
    · simp [fixedPart, h, List.filter_cons, sum_fixedPart_filter ι f l]

theorem involution_cancel_filter (ι : α → α) (f : α → Int) (hinv : ∀ x, ι (ι x) = x)
    (hrev : ∀ x, ι x ≠ x → f (ι x) = - f x) (l : List α) (hnd : l.Nodup)
    (hcl : ∀ x ∈ l, ι x ∈ l) :
    (l.map f).sum = ((l.filter (fun x => ι x = x)).map f).sum := by
  rw [involution_cancel ι f hinv hrev l hnd hcl, sum_fixedPart_filter]

theorem sum_map_one : ∀ l : List α, (l.map (fun _ => (1 : Int))).sum = l.length
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, sum_map_one l, List.length_cons]; omega

theorem sum_map_eq_one (f : α → Int) :
    ∀ l : List α, (∀ x ∈ l, f x = 1) → (l.map f).sum = l.length
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h x List.mem_cons_self, sum_map_eq_one f l (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    omega

theorem involution_cancel_count (ι : α → α) (f : α → Int) (hinv : ∀ x, ι (ι x) = x)
    (hrev : ∀ x, ι x ≠ x → f (ι x) = - f x) (hone : ∀ x, ι x = x → f x = 1) (l : List α)
    (hnd : l.Nodup) (hcl : ∀ x ∈ l, ι x ∈ l) :
    (l.map f).sum = (l.filter (fun x => ι x = x)).length := by
  rw [involution_cancel_filter ι f hinv hrev l hnd hcl]
  apply sum_map_eq_one
  intro x hx
  exact hone x (by simpa using (List.mem_filter.mp hx).2)

/-! ### Fixtures: the cubic `x0 x1 x2` on Bool triples -/

/-- The 8 Bool triples. -/
def cube3 : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)

/-- The weight `(-1)^(x0 x1 x2)`. -/
def cubicSign (x : Bool × Bool × Bool) : Int := if x.1 && x.2.1 && x.2.2 then -1 else 1

/-- Flip `x2` when `x0 x1` holds; fix every other triple. -/
def flipWhen (x : Bool × Bool × Bool) : Bool × Bool × Bool :=
  if x.1 && x.2.1 then (x.1, x.2.1, !x.2.2) else x

/-- Flip `x0` everywhere. -/
def flip0 (x : Bool × Bool × Bool) : Bool × Bool × Bool := (!x.1, x.2.1, x.2.2)

theorem cube3_nodup : cube3.Nodup := by decide

theorem mem_cube3 : ∀ x, x ∈ cube3 := by
  intro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide

theorem cubic_hyps :
    (∀ x, flipWhen (flipWhen x) = x) ∧
    (∀ x, flipWhen x ≠ x → cubicSign (flipWhen x) = - cubicSign x) ∧
    (∀ x, flipWhen x = x → cubicSign x = 1) ∧
    (∀ x ∈ cube3, flipWhen x ∈ cube3) := by
  refine ⟨?_, ?_, ?_, fun x _ => mem_cube3 _⟩ <;>
    (intro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide)

theorem cubic_signed_sum : (cube3.map cubicSign).sum = 6 := by decide

theorem cubic_fixed_count : (cube3.filter (fun x => flipWhen x = x)).length = 6 := by decide

theorem cubic_cheap :
    (cube3.map cubicSign).sum = (cube3.filter (fun x => flipWhen x = x)).length :=
  involution_cancel_count flipWhen cubicSign cubic_hyps.1 cubic_hyps.2.1 cubic_hyps.2.2.1 cube3
    cube3_nodup cubic_hyps.2.2.2

theorem flip0_not_reversing : ¬ (∀ x, flip0 x ≠ x → cubicSign (flip0 x) = - cubicSign x) :=
  fun h => absurd (h (false, false, false) (by decide)) (by decide)

theorem flip0_breaks_cancellation :
    (cube3.filter (fun x => flip0 x = x)).length = 0 ∧ (cube3.map cubicSign).sum ≠ 0 := by
  decide

end OmegaCodex.Computation.SignCancellation
