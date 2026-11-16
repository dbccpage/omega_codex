import WitnessedDifference.AdditiveReachContainment

/-!
# Third and fourth seeds: up to writing, and the two-term closed form

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources (read-only pin):
* `lean4/Third/Rename.lean` (`Step2.rename`, `Reach2.rename`, `result2_iff_A`,
  `result2_iff_B`, `fewest_changes2_every_writing_A`,
  `fewest_changes2_every_writing_B`, `reach2_iff_some_writing`)
* `paper/third/paper.md` D8, D9, D11, D12
* `paper/fourth/paper.md` D17, D18 and `paper/fourth/claim_ledger.md` D17, D18

Carrier: `WitnessedDifference.AdditiveReachContainment` (DER-149), imported and
not edited. A writing is a `Bij` with a supplied inverse, in place of
`Equiv.Perm`. Size counts below the bound `N`. Step commutation, the
every-writing cost, and `result_iff_A` / `result_iff_B` ask `Preserves N`.
`reach_iff_some_writing` quantifies over every `Bij`, as the pin's two-line
argument does.

Task: reach a legal well-formed state from a bound-preserving writing of
`givenA` or `givenB`, and count two-term rounds, binomial words, the bra-once
image, and the free unordered pairs of the two multiplicities.
Comparison class: chains of `Step N` from `rename π givenA` or `rename π givenB`
for `Preserves N π`, and the counted states `twoA` / `twoB` of round `r`.
Cost measure: the number of steps, the size difference `n + 3` or `n + 4`, and
the number of states, words, and unordered pairs.
The ninth two-relation count is not identified with the twenty-fourth L1 walk.
Each theorem carries one layer, named on the theorem.
Core Lean only. No Mathlib. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedThirdFourth

open WitnessedDifference.AdditiveReachContainment

/-! ## Writings -/

/-- A bijection of names, with the inverse supplied. -/
structure Bij where
  fwd : Nat → Nat
  bwd : Nat → Nat
  fwd_bwd : ∀ i, fwd (bwd i) = i
  bwd_fwd : ∀ i, bwd (fwd i) = i

def swapFun (x y i : Nat) : Nat :=
  if i = x then y else if i = y then x else i

theorem swapFun_left (x y : Nat) : swapFun x y x = y := by
  unfold swapFun
  rw [if_pos rfl]

theorem swapFun_right (x y : Nat) : swapFun x y y = x := by
  unfold swapFun
  by_cases h : y = x
  · rw [h, if_pos rfl]
  · rw [if_neg h, if_pos rfl]

theorem swapFun_other {x y i : Nat} (hx : i ≠ x) (hy : i ≠ y) : swapFun x y i = i := by
  unfold swapFun
  rw [if_neg hx, if_neg hy]

theorem swapFun_invol (x y i : Nat) : swapFun x y (swapFun x y i) = i := by
  by_cases hx : i = x
  · subst hx
    rw [swapFun_left, swapFun_right]
  · by_cases hy : i = y
    · subst hy
      rw [swapFun_right, swapFun_left]
    · rw [swapFun_other hx hy, swapFun_other hx hy]

def Bij.swap (x y : Nat) : Bij where
  fwd := swapFun x y
  bwd := swapFun x y
  fwd_bwd := swapFun_invol x y
  bwd_fwd := swapFun_invol x y

def Bij.id : Bij where
  fwd := fun i => i
  bwd := fun i => i
  fwd_bwd := fun _ => rfl
  bwd_fwd := fun _ => rfl

/-- `π.comp σ` applies `σ` first. -/
def Bij.comp (π σ : Bij) : Bij where
  fwd := fun i => π.fwd (σ.fwd i)
  bwd := fun i => σ.bwd (π.bwd i)
  fwd_bwd := fun i => by
    show π.fwd (σ.fwd (σ.bwd (π.bwd i))) = i
    rw [σ.fwd_bwd, π.fwd_bwd]
  bwd_fwd := fun i => by
    show σ.bwd (π.bwd (π.fwd (σ.fwd i))) = i
    rw [π.bwd_fwd, σ.bwd_fwd]

theorem Bij.fwd_inj (π : Bij) {i j : Nat} (h : π.fwd i = π.fwd j) : i = j := by
  have h' := congrArg π.bwd h
  rw [π.bwd_fwd, π.bwd_fwd] at h'
  exact h'

/-- Both directions send the initial segment `i < N` into itself. -/
def Preserves (N : Nat) (π : Bij) : Prop :=
  (∀ i, i < N → π.fwd i < N) ∧ (∀ i, i < N → π.bwd i < N)

theorem preserves_id (N : Nat) : Preserves N Bij.id :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem preserves_comp {N : Nat} {π σ : Bij} (hπ : Preserves N π) (hσ : Preserves N σ) :
    Preserves N (π.comp σ) :=
  ⟨fun i hi => hπ.1 _ (hσ.1 i hi), fun i hi => hσ.2 _ (hπ.2 i hi)⟩

theorem swapFun_lt {N x y i : Nat} (hx : x < N) (hy : y < N) (hi : i < N) :
    swapFun x y i < N := by
  unfold swapFun
  by_cases h1 : i = x
  · subst h1
    rw [if_pos rfl]
    exact hy
  · by_cases h2 : i = y
    · subst h2
      rw [if_neg h1, if_pos rfl]
      exact hx
    · rw [if_neg h1, if_neg h2]
      exact hi

theorem preserves_swap {N x y : Nat} (hx : x < N) (hy : y < N) : Preserves N (Bij.swap x y) :=
  ⟨fun i hi => swapFun_lt hx hy hi, fun i hi => swapFun_lt hx hy hi⟩

/-- Send `0` to `a` and `1` to `b`. Requires `a ≠ b`. -/
def place (a b : Nat) (_hne : a ≠ b) : Bij :=
  if ha : a = 0 then
    if hb : b = 1 then
      Bij.id
    else
      Bij.swap 1 b
  else if hb : b = 1 then
    Bij.swap 0 a
  else if ha1 : a = 1 then
    if hb0 : b = 0 then
      Bij.swap 0 1
    else
      Bij.comp (Bij.swap 0 b) (Bij.swap 0 1)
  else if hb0 : b = 0 then
    Bij.comp (Bij.swap 1 a) (Bij.swap 0 1)
  else
    Bij.comp (Bij.swap 1 b) (Bij.swap 0 a)

theorem place_fwd_zero (a b : Nat) (hne : a ≠ b) : (place a b hne).fwd 0 = a := by
  unfold place
  split
  · next ha =>
    split
    · next hb =>
      subst ha
      subst hb
      rfl
    · next _hb =>
      subst ha
      exact swapFun_other (x := 1) (y := b) (i := 0) (by decide) hne
  · next _ha =>
    split
    · next hb =>
      subst hb
      exact swapFun_left 0 a
    · next hb =>
      split
      · next ha1 =>
        split
        · next hb0 =>
          subst ha1
          subst hb0
          exact swapFun_left 0 1
        · next _hb0 =>
          subst ha1
          show swapFun 0 b (swapFun 0 1 0) = 1
          rw [swapFun_left]
          exact swapFun_other (by decide) (fun h => hb h.symm)
      · next ha1 =>
        split
        · next hb0 =>
          subst hb0
          show swapFun 1 a (swapFun 0 1 0) = a
          rw [swapFun_left]
          exact swapFun_left 1 a
        · next _hb0 =>
          show swapFun 1 b (swapFun 0 a 0) = a
          rw [swapFun_left]
          exact swapFun_other (x := 1) (y := b) (i := a) ha1 hne

theorem place_fwd_one (a b : Nat) (hne : a ≠ b) : (place a b hne).fwd 1 = b := by
  unfold place
  split
  · next ha =>
    split
    · next hb =>
      subst ha
      subst hb
      rfl
    · next hb =>
      subst ha
      exact swapFun_left 1 b
  · next ha =>
    split
    · next hb =>
      subst hb
      exact swapFun_other (x := 0) (y := a) (i := 1) (by decide) hne.symm
    · next hb =>
      split
      · next ha1 =>
        split
        · next hb0 =>
          subst ha1
          subst hb0
          exact swapFun_right 0 1
        · next hb0 =>
          subst ha1
          show swapFun 0 b (swapFun 0 1 1) = b
          rw [swapFun_right]
          exact swapFun_left 0 b
      · next ha1 =>
        split
        · next hb0 =>
          subst hb0
          show swapFun 1 a (swapFun 0 1 1) = 0
          rw [swapFun_right]
          exact swapFun_other (by decide) (fun h => ha h.symm)
        · next hb0 =>
          show swapFun 1 b (swapFun 0 a 1) = b
          have h1a : 1 ≠ a := fun h => ha1 h.symm
          rw [swapFun_other (by decide) h1a]
          exact swapFun_left 1 b

theorem place_preserves {N a b : Nat} (hN : 1 < N) (ha : a < N) (hb : b < N) (hne : a ≠ b) :
    Preserves N (place a b hne) := by
  unfold place
  split
  · next _ha0 =>
    split
    · next _hb1 => exact preserves_id N
    · next _hb1 => exact preserves_swap (by omega) hb
  · next _ha0 =>
    split
    · next _hb1 => exact preserves_swap (by omega) ha
    · next _hb1 =>
      split
      · next _ha1 =>
        split
        · next _hb0 => exact preserves_swap (by omega) hN
        · next _hb0 => exact preserves_comp (preserves_swap (by omega) hb) (preserves_swap (by omega) hN)
      · next _ha1 =>
        split
        · next _hb0 => exact preserves_comp (preserves_swap hN ha) (preserves_swap (by omega) hN)
        · next _hb0 => exact preserves_comp (preserves_swap hN hb) (preserves_swap (by omega) ha)

/-- Rewrite every index by `π`: the term at `π i` is the old term at `i`. -/
def rename (π : Bij) (s : St) : St where
  T := fun i => s.T (π.bwd i)
  A := fun x y => s.A (π.bwd x) (π.bwd y)
  a := π.fwd s.a
  b := π.fwd s.b

theorem rename_addTerm (π : Bij) (s : St) (t : Nat) :
    rename π (s.addTerm t) = (rename π s).addTerm (π.fwd t) := by
  apply St.ext
  · funext i
    show (if π.bwd i = t then true else s.T (π.bwd i)) =
        if i = π.fwd t then true else s.T (π.bwd i)
    by_cases hi : i = π.fwd t
    · subst hi
      rw [if_pos rfl, π.bwd_fwd, if_pos rfl]
    · have hne : π.bwd i ≠ t := fun e => hi (by rw [← e, π.fwd_bwd])
      rw [if_neg hi, if_neg hne]
  · rfl
  · rfl
  · rfl

theorem rename_addAssertion (π : Bij) (s : St) (x y : Nat) :
    rename π (s.addAssertion x y) = (rename π s).addAssertion (π.fwd x) (π.fwd y) := by
  apply St.ext
  · rfl
  · funext i j
    show (if π.bwd i = x ∧ π.bwd j = y then true else s.A (π.bwd i) (π.bwd j)) =
        if i = π.fwd x ∧ j = π.fwd y then true else s.A (π.bwd i) (π.bwd j)
    by_cases h : i = π.fwd x ∧ j = π.fwd y
    · obtain ⟨hi, hj⟩ := h
      subst hi
      subst hj
      rw [π.bwd_fwd, π.bwd_fwd]
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
    · have h' : ¬ (π.bwd i = x ∧ π.bwd j = y) := by
        intro ⟨hx, hy⟩
        exact h ⟨by rw [← hx, π.fwd_bwd], by rw [← hy, π.fwd_bwd]⟩
      rw [if_neg h, if_neg h']
  · rfl
  · rfl

/-- Operational specification. A bound-preserving writing sends a `Step N` to a `Step N`. -/
theorem step_rename {N : Nat} {π : Bij} (hp : Preserves N π) {s t : St} (h : Step N s t) :
    Step N (rename π s) (rename π t) := by
  cases h with
  | addTerm t ht hn =>
    rw [rename_addTerm]
    exact Step.addTerm (rename π s) (π.fwd t) (hp.1 t ht) (by
      show s.T (π.bwd (π.fwd t)) = false
      rw [π.bwd_fwd]
      exact hn)
  | addAssertion x y hx hy hxt hyt hxy hn =>
    rw [rename_addAssertion]
    exact Step.addAssertion (rename π s) (π.fwd x) (π.fwd y) (hp.1 x hx) (hp.1 y hy)
      (by show s.T (π.bwd (π.fwd x)) = true; rw [π.bwd_fwd]; exact hxt)
      (by show s.T (π.bwd (π.fwd y)) = true; rw [π.bwd_fwd]; exact hyt)
      (fun e => hxy (Bij.fwd_inj π e))
      (by
        show s.A (π.bwd (π.fwd x)) (π.bwd (π.fwd y)) = false
        rw [π.bwd_fwd, π.bwd_fwd]
        exact hn)

/-- Operational specification. The same writing preserves the length of a chain. -/
theorem reach_rename {N : Nat} {π : Bij} (hp : Preserves N π) {s t : St} {n : Nat}
    (h : Reach N s t n) : Reach N (rename π s) (rename π t) n := by
  induction h with
  | refl => exact Chain.refl _
  | step _ st ih => exact Chain.step ih (step_rename hp st)

theorem rename_keeps_names_apart {π : Bij} {s : St} (hne : s.a ≠ s.b) :
    (rename π s).a ≠ (rename π s).b :=
  fun h => hne (Bij.fwd_inj π h)

theorem step_bound {N : Nat} {s t : St} (h : Step N s t)
    (hs : ∀ i, s.T i = true → i < N) : ∀ i, t.T i = true → i < N := by
  cases h with
  | addTerm t ht _hn =>
    intro i hi
    by_cases e : i = t
    · subst e
      exact ht
    · rw [show (s.addTerm t).T i = (if i = t then true else s.T i) from rfl, if_neg e] at hi
      exact hs i hi
  | addAssertion => exact hs

theorem reach_bound {N : Nat} {s t : St} {n : Nat} (h : Reach N s t n)
    (hs : ∀ i, s.T i = true → i < N) : ∀ i, t.T i = true → i < N := by
  induction h with
  | refl => exact hs
  | step _ st ih => exact step_bound st ih

theorem reach_wf {N : Nat} {s t : St} {n : Nat} (h : Reach N s t n) (hs : Wf N s) : Wf N t :=
  ⟨reach_bound h hs.1, reach_closed h hs.2⟩

theorem legal_rename {π : Bij} {s : St} (hl : Legal s) : Legal (rename π s) :=
  fun x => hl (π.bwd x)

theorem wf_rename {N : Nat} {π : Bij} (hp : Preserves N π) {s : St} (hw : Wf N s) :
    Wf N (rename π s) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hlt := hw.1 _ hi
    have hfwd := hp.1 _ hlt
    rw [π.fwd_bwd] at hfwd
    exact hfwd
  · intro x y hxy
    exact hw.2 _ _ hxy

/-! ## The two anchored beginnings -/

def term01 (i : Nat) : Bool := if i = 0 ∨ i = 1 then true else false

def arb01 (x y : Nat) : Bool := if x = 0 ∧ y = 1 then true else false

def both01 (x y : Nat) : Bool :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then true else false

def givenA : St where
  T := term01
  A := arb01
  a := 0
  b := 1

def givenB : St where
  T := term01
  A := both01
  a := 0
  b := 1

theorem term01_zero : term01 0 = true := by
  unfold term01
  rw [if_pos (Or.inl rfl)]

theorem term01_one : term01 1 = true := by
  unfold term01
  rw [if_pos (Or.inr rfl)]

theorem term01_iff (i : Nat) : term01 i = true ↔ i = 0 ∨ i = 1 := by
  constructor
  · intro h
    by_cases hi : i = 0 ∨ i = 1
    · exact hi
    · unfold term01 at h
      rw [if_neg hi] at h
      cases h
  · intro hi
    unfold term01
    rw [if_pos hi]

theorem givenA_legal : Legal givenA := by
  intro x
  show arb01 x x = false
  unfold arb01
  have : ¬ (x = 0 ∧ x = 1) := fun ⟨h0, h1⟩ => absurd (h0.symm.trans h1) (by decide)
  rw [if_neg this]

theorem givenB_legal : Legal givenB := by
  intro x
  show both01 x x = false
  unfold both01
  have : ¬ ((x = 0 ∧ x = 1) ∨ (x = 1 ∧ x = 0)) := by
    intro h
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact absurd (h0.symm.trans h1) (by decide)
    · exact absurd (h1.symm.trans h0) (by decide)
  rw [if_neg this]

theorem givenA_wf {N : Nat} (hN : 1 < N) : Wf N givenA := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases (term01_iff i).1 hi with rfl | rfl
    · omega
    · omega
  · intro x y hxy
    have hxy' : arb01 x y = true := by simpa [givenA] using hxy
    unfold arb01 at hxy'
    by_cases h : x = 0 ∧ y = 1
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨term01_zero, term01_one⟩
    · rw [if_neg h] at hxy'
      cases hxy'

theorem givenB_wf {N : Nat} (hN : 1 < N) : Wf N givenB := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases (term01_iff i).1 hi with rfl | rfl
    · omega
    · omega
  · intro x y hxy
    have hxy' : both01 x y = true := by simpa [givenB] using hxy
    unfold both01 at hxy'
    by_cases h : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨term01_zero, term01_one⟩
      · exact ⟨term01_one, term01_zero⟩
    · rw [if_neg h] at hxy'
      cases hxy'

def bit0 (i : Nat) : Nat := if i = 0 then 1 else 0

def bit1 (i : Nat) : Nat := if i = 1 then 1 else 0

theorem cnt_zero : ∀ n, cnt (fun _ : Nat => 0) n = 0
  | 0 => rfl
  | n + 1 => by
    show cnt (fun _ => 0) n + 0 = 0
    rw [cnt_zero n]

theorem cnt2_zero : ∀ n m, cnt2 (fun _ _ : Nat => 0) n m = 0
  | _, 0 => rfl
  | n, m + 1 => by
    show cnt2 (fun _ _ => 0) n m + cnt (fun _ => 0) n = 0
    rw [cnt2_zero n m, cnt_zero]

theorem ind_term01 (i : Nat) : ind (term01 i) = bit0 i + bit1 i := by
  by_cases h0 : i = 0
  · subst h0
    have ht : term01 0 = true := term01_zero
    rw [ht, show bit0 0 = 1 from by unfold bit0; rw [if_pos rfl],
      show bit1 0 = 0 from by unfold bit1; rw [if_neg (by decide)]]
    rfl
  · by_cases h1 : i = 1
    · subst h1
      rw [term01_one, show bit0 1 = 0 from by unfold bit0; rw [if_neg (by decide)],
        show bit1 1 = 1 from by unfold bit1; rw [if_pos rfl]]
      rfl
    · have ht : term01 i = false := by
        unfold term01
        rw [if_neg (fun h => h.elim h0 h1)]
      rw [ht, show bit0 i = 0 from by unfold bit0; rw [if_neg h0],
        show bit1 i = 0 from by unfold bit1; rw [if_neg h1]]
      rfl

theorem cnt_bits01 {N : Nat} (hN : 1 < N) : cnt (fun i => bit0 i + bit1 i) N = 2 := by
  have h0 : cnt bit0 N = 1 := by
    have e := cnt_bump (f := fun _ => 0) (f' := bit0) (t := 0) (n := N)
      (fun i => by unfold bit0; rw [Nat.zero_add]) (by omega)
    rw [cnt_zero] at e
    exact e
  have h1 := cnt_bump (f := bit0) (f' := fun i => bit0 i + bit1 i) (t := 1) (n := N)
    (fun _ => rfl) (by omega)
  rw [h0] at h1
  exact h1

theorem cnt_terms {N : Nat} (hN : 1 < N) : cnt (fun i => ind (term01 i)) N = 2 := by
  rw [cnt_congr (fun i _ => ind_term01 i), cnt_bits01 hN]

def cell (p q i j : Nat) : Nat := if i = p ∧ j = q then 1 else 0

theorem ind_arb01 (x y : Nat) : ind (arb01 x y) = cell 0 1 x y := by
  unfold arb01 cell
  by_cases h : x = 0 ∧ y = 1
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

theorem cnt2_cell {N x y : Nat} (hx : x < N) (hy : y < N) :
    cnt2 (fun i j => cell x y i j) N N = 1 := by
  have e := cnt2_bump (g := fun _ _ => 0) (g' := fun i j => cell x y i j) (x := x) (y := y)
    (n := N) (m := N) (fun i j => by unfold cell; rw [Nat.zero_add]) hx hy
  rw [cnt2_zero] at e
  exact e

theorem cells_apart {p q u v : Nat} (hne : ¬ (p = u ∧ q = v)) (i j : Nat) :
    ind (if (i = p ∧ j = q) ∨ (i = u ∧ j = v) then true else false) =
      cell p q i j + cell u v i j := by
  by_cases h1 : i = p ∧ j = q
  · have h2 : ¬ (i = u ∧ j = v) := fun h => hne ⟨h1.1.symm.trans h.1, h1.2.symm.trans h.2⟩
    unfold cell
    rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]
    rfl
  · by_cases h2 : i = u ∧ j = v
    · unfold cell
      rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]
      rfl
    · unfold cell
      rw [if_neg (fun h => h.elim h1 h2), if_neg h1, if_neg h2]
      rfl

theorem cnt2_two_cells {N p q u v : Nat} (hp : p < N) (hq : q < N) (hu : u < N) (hv : v < N)
    (hne : ¬ (p = u ∧ q = v)) :
    cnt2 (fun i j => cell p q i j + cell u v i j) N N = 2 := by
  have h1 : cnt2 (fun i j => cell p q i j) N N = 1 := cnt2_cell hp hq
  have h2 := cnt2_bump (g := fun i j => cell p q i j)
    (g' := fun i j => cell p q i j + cell u v i j) (x := u) (y := v) (n := N) (m := N)
    (fun _ _ => rfl) hu hv
  rw [h1] at h2
  exact h2

theorem size_givenA {N : Nat} (hN : 1 < N) : size N givenA = 3 := by
  unfold size
  have hT : cnt (fun i => ind (givenA.T i)) N = 2 := by
    have e : (fun i => ind (givenA.T i)) = (fun i => ind (term01 i)) := by
      funext i
      rfl
    rw [e]
    exact cnt_terms hN
  have hA : cnt2 (fun i j => ind (givenA.A i j)) N N = 1 := by
    have e : (fun i j => ind (givenA.A i j)) = (fun i j => ind (arb01 i j)) := by
      funext i j
      rfl
    rw [e]
    have hc := cnt2_congr (n := N) (m := N) (g := fun i j => ind (arb01 i j))
      (g' := fun i j => cell 0 1 i j) (fun i j _ _ => ind_arb01 i j)
    rw [hc]
    exact cnt2_cell (by omega) hN
  rw [hT, hA]

theorem size_givenB {N : Nat} (hN : 1 < N) : size N givenB = 4 := by
  unfold size
  have hT : cnt (fun i => ind (givenB.T i)) N = 2 := cnt_terms hN
  have hA : cnt2 (fun i j => ind (givenB.A i j)) N N = 2 := by
    have e : (fun i j => ind (givenB.A i j)) = (fun i j => ind (both01 i j)) := by
      funext i j
      rfl
    rw [e]
    have hdis : ¬ (0 = 1 ∧ 1 = 0) := fun h => absurd h.1 (by decide)
    have hc := cnt2_congr (n := N) (m := N)
      (g := fun i j => ind (both01 i j))
      (g' := fun i j => cell 0 1 i j + cell 1 0 i j)
      (fun i j _ _ => by
        unfold both01
        exact cells_apart (p := 0) (q := 1) (u := 1) (v := 0) hdis i j)
    rw [hc]
    exact cnt2_two_cells (by omega) hN hN (by omega) hdis
  rw [hT, hA]

theorem rename_term_iff (π : Bij) (i : Nat) :
    (rename π givenA).T i = true ↔ i = π.fwd 0 ∨ i = π.fwd 1 := by
  constructor
  · intro hi
    rcases (term01_iff (π.bwd i)).1 hi with h | h
    · exact Or.inl (by rw [← π.fwd_bwd i, h])
    · exact Or.inr (by rw [← π.fwd_bwd i, h])
  · intro h
    rcases h with rfl | rfl
    · show term01 (π.bwd (π.fwd 0)) = true
      rw [π.bwd_fwd]
      exact term01_zero
    · show term01 (π.bwd (π.fwd 1)) = true
      rw [π.bwd_fwd]
      exact term01_one

theorem rename_arb_iff (π : Bij) (x y : Nat) :
    (rename π givenA).A x y = true ↔ x = π.fwd 0 ∧ y = π.fwd 1 := by
  constructor
  · intro h
    have h' : arb01 (π.bwd x) (π.bwd y) = true := by simpa [rename, givenA] using h
    unfold arb01 at h'
    by_cases hc : π.bwd x = 0 ∧ π.bwd y = 1
    · exact ⟨by rw [← π.fwd_bwd x, hc.1], by rw [← π.fwd_bwd y, hc.2]⟩
    · rw [if_neg hc] at h'
      cases h'
  · rintro ⟨rfl, rfl⟩
    show arb01 (π.bwd (π.fwd 0)) (π.bwd (π.fwd 1)) = true
    rw [π.bwd_fwd, π.bwd_fwd]
    unfold arb01
    rw [if_pos ⟨rfl, rfl⟩]

theorem rename_both_iff (π : Bij) (x y : Nat) :
    (rename π givenB).A x y = true ↔
      (x = π.fwd 0 ∧ y = π.fwd 1) ∨ (x = π.fwd 1 ∧ y = π.fwd 0) := by
  constructor
  · intro h
    have h' : both01 (π.bwd x) (π.bwd y) = true := by simpa [rename, givenB] using h
    unfold both01 at h'
    by_cases hc : (π.bwd x = 0 ∧ π.bwd y = 1) ∨ (π.bwd x = 1 ∧ π.bwd y = 0)
    · rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨by rw [← π.fwd_bwd x, hx], by rw [← π.fwd_bwd y, hy]⟩
      · exact Or.inr ⟨by rw [← π.fwd_bwd x, hx], by rw [← π.fwd_bwd y, hy]⟩
    · rw [if_neg hc] at h'
      cases h'
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show both01 (π.bwd (π.fwd 0)) (π.bwd (π.fwd 1)) = true
      rw [π.bwd_fwd, π.bwd_fwd]
      unfold both01
      rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
    · show both01 (π.bwd (π.fwd 1)) (π.bwd (π.fwd 0)) = true
      rw [π.bwd_fwd, π.bwd_fwd]
      unfold both01
      rw [if_pos (Or.inr ⟨rfl, rfl⟩)]

theorem ind_iff {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) :
    ind b = if p then 1 else 0 := by
  cases b with
  | true =>
    rw [if_pos (h.mp rfl)]
    rfl
  | false =>
    have hp : ¬ p := fun hp => by cases h.mpr hp
    rw [if_neg hp]
    rfl

theorem ind_decide {p : Prop} [Decidable p] :
    ind (if p then true else false) = if p then 1 else 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos hp]
    rfl
  · rw [if_neg hp, if_neg hp]
    rfl

theorem cnt_or_two {N p q : Nat} (hp : p < N) (hq : q < N) (hne : p ≠ q) :
    cnt (fun i => if i = p ∨ i = q then 1 else 0) N = 2 := by
  have h0 : cnt (fun i => if i = p then 1 else 0) N = 1 := by
    have e := cnt_bump (f := fun _ => 0) (f' := fun i => if i = p then 1 else 0) (t := p)
      (n := N) (fun i => by rw [Nat.zero_add]) hp
    rw [cnt_zero] at e
    exact e
  have hsum : ∀ i, (if i = p then 1 else 0) + (if i = q then 1 else 0) =
      if i = p ∨ i = q then 1 else 0 := by
    intro i
    by_cases hip : i = p
    · subst hip
      rw [if_pos rfl, if_neg hne, if_pos (Or.inl rfl)]
    · by_cases hiq : i = q
      · subst hiq
        rw [if_neg hip, if_pos rfl, if_pos (Or.inr rfl)]
      · rw [if_neg hip, if_neg hiq, if_neg (fun h => h.elim hip hiq)]
  have h1 := cnt_bump (f := fun i => if i = p then 1 else 0)
    (f' := fun i => (if i = p then 1 else 0) + (if i = q then 1 else 0)) (t := q) (n := N)
    (fun _ => rfl) hq
  have hc := cnt_congr (n := N)
    (f := fun i => (if i = p then 1 else 0) + (if i = q then 1 else 0))
    (f' := fun i => if i = p ∨ i = q then 1 else 0) (fun i _ => hsum i)
  rw [h0] at h1
  rw [← hc]
  exact h1

theorem size_rename_givenA {N : Nat} {π : Bij} (hN : 1 < N) (hp : Preserves N π) :
    size N (rename π givenA) = 3 := by
  have h0 : π.fwd 0 < N := hp.1 0 (by omega)
  have h1 : π.fwd 1 < N := hp.1 1 (by omega)
  have hne : π.fwd 0 ≠ π.fwd 1 := fun e => absurd (Bij.fwd_inj π e) (by decide)
  unfold size
  have hT := cnt_congr (n := N) (f := fun i => ind ((rename π givenA).T i))
    (f' := fun i => if i = π.fwd 0 ∨ i = π.fwd 1 then 1 else 0)
    (fun i _ => ind_iff (rename_term_iff π i))
  have hT2 := cnt_or_two h0 h1 hne
  have hA := cnt2_congr (n := N) (m := N) (g := fun i j => ind ((rename π givenA).A i j))
    (g' := fun i j => cell (π.fwd 0) (π.fwd 1) i j)
    (fun i j _ _ => by
      rw [ind_iff (rename_arb_iff π i j)]
      rfl)
  rw [hT, hT2, hA, cnt2_cell h0 h1]

theorem size_rename_givenB {N : Nat} {π : Bij} (hN : 1 < N) (hp : Preserves N π) :
    size N (rename π givenB) = 4 := by
  have h0 : π.fwd 0 < N := hp.1 0 (by omega)
  have h1 : π.fwd 1 < N := hp.1 1 (by omega)
  have hne : π.fwd 0 ≠ π.fwd 1 := fun e => absurd (Bij.fwd_inj π e) (by decide)
  unfold size
  have hT := cnt_congr (n := N) (f := fun i => ind ((rename π givenB).T i))
    (f' := fun i => if i = π.fwd 0 ∨ i = π.fwd 1 then 1 else 0)
    (fun i _ => ind_iff (rename_term_iff π i))
  have hT2 := cnt_or_two h0 h1 hne
  have hdis : ¬ (π.fwd 0 = π.fwd 1 ∧ π.fwd 1 = π.fwd 0) := fun h => hne h.1
  have hA := cnt2_congr (n := N) (m := N)
    (g := fun i j => ind ((rename π givenB).A i j))
    (g' := fun i j => cell (π.fwd 0) (π.fwd 1) i j + cell (π.fwd 1) (π.fwd 0) i j)
    (fun i j _ _ => by
      have hiff := rename_both_iff π i j
      rw [ind_iff hiff, ← ind_decide]
      exact cells_apart hdis i j)
  rw [hT, hT2, hA, cnt2_two_cells h0 h1 h1 h0 hdis]

theorem rename_givenA_arb (π : Bij) : (rename π givenA).A (π.fwd 0) (π.fwd 1) = true :=
  (rename_arb_iff π (π.fwd 0) (π.fwd 1)).2 ⟨rfl, rfl⟩

theorem rename_givenB_arb (π : Bij) : (rename π givenB).A (π.fwd 0) (π.fwd 1) = true :=
  (rename_both_iff π (π.fwd 0) (π.fwd 1)).2 (Or.inl ⟨rfl, rfl⟩)

theorem rename_givenB_bra (π : Bij) : (rename π givenB).A (π.fwd 1) (π.fwd 0) = true :=
  (rename_both_iff π (π.fwd 1) (π.fwd 0)).2 (Or.inr ⟨rfl, rfl⟩)

/-- Formal distinction. Names of a writing of `givenA` stay apart. -/
theorem rename_givenA_apart (π : Bij) : (rename π givenA).a ≠ (rename π givenA).b :=
  rename_keeps_names_apart (by decide : givenA.a ≠ givenA.b)

theorem contains_rename_givenA {N : Nat} {g : St} (hw : Wf N g) (hne : g.a ≠ g.b)
    (hab : g.A g.a g.b = true) :
    Contains (rename (place g.a g.b hne) givenA) g := by
  let π := place g.a g.b hne
  have h0 : π.fwd 0 = g.a := place_fwd_zero g.a g.b hne
  have h1 : π.fwd 1 = g.b := place_fwd_one g.a g.b hne
  have hterms := hw.2 g.a g.b hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases (rename_term_iff π i).1 hi with hi | hi
    · rw [hi, h0]
      exact hterms.1
    · rw [hi, h1]
      exact hterms.2
  · intro x y hxy
    obtain ⟨hx, hy⟩ := (rename_arb_iff π x y).1 hxy
    rw [hx, hy, h0, h1]
    exact hab
  · show π.fwd givenA.a = g.a
    rw [show givenA.a = 0 from rfl, h0]
  · show π.fwd givenA.b = g.b
    rw [show givenA.b = 1 from rfl, h1]

theorem contains_rename_givenB {N : Nat} {g : St} (hw : Wf N g) (hne : g.a ≠ g.b)
    (hab : g.A g.a g.b = true) (hba : g.A g.b g.a = true) :
    Contains (rename (place g.a g.b hne) givenB) g := by
  let π := place g.a g.b hne
  have h0 : π.fwd 0 = g.a := place_fwd_zero g.a g.b hne
  have h1 : π.fwd 1 = g.b := place_fwd_one g.a g.b hne
  have hterms := hw.2 g.a g.b hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases (rename_term_iff π i).1 hi with hi | hi
    · rw [hi, h0]
      exact hterms.1
    · rw [hi, h1]
      exact hterms.2
  · intro x y hxy
    rcases (rename_both_iff π x y).1 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy, h0, h1]
      exact hab
    · rw [hx, hy, h1, h0]
      exact hba
  · show π.fwd givenB.a = g.a
    rw [show givenB.a = 0 from rfl, h0]
  · show π.fwd givenB.b = g.b
    rw [show givenB.b = 1 from rfl, h1]

/-- Formal distinction.
Pin `reach2_iff_some_writing`: a legal well-formed `t` is reached from some
writing of `s` exactly when it contains some writing of `s`. -/
theorem reach_iff_some_writing {N : Nat} {s t : St} (ht : Legal t) (hw : Wf N t) :
    (∃ π : Bij, ∃ n : Nat, Reach N (rename π s) t n) ↔ ∃ π : Bij, Contains (rename π s) t := by
  constructor
  · rintro ⟨π, n, h⟩
    exact ⟨π, reach_contains h⟩
  · rintro ⟨π, h⟩
    obtain ⟨n, hn⟩ := reach_of_contains h ht hw
    exact ⟨π, n, hn⟩

/-- Formal distinction.
Pin `result2_iff_A`: reached from some bound-preserving writing of `givenA`
exactly when legal, well formed, names apart, and `arb` is asserted. -/
theorem result_iff_A {N : Nat} (hN : 1 < N) (g : St) :
    (∃ π : Bij, Preserves N π ∧ ∃ n, Reach N (rename π givenA) g n) ↔
      Legal g ∧ Wf N g ∧ g.a ≠ g.b ∧ g.A g.a g.b = true := by
  constructor
  · rintro ⟨π, hp, n, h⟩
    have hl0 : Legal (rename π givenA) := legal_rename givenA_legal
    have hw0 : Wf N (rename π givenA) := wf_rename hp (givenA_wf hN)
    have hc := reach_contains h
    refine ⟨reach_legal h hl0, reach_wf h hw0, ?_, ?_⟩
    · rw [← hc.2.2.1, ← hc.2.2.2]
      exact rename_givenA_apart π
    · rw [← hc.2.2.1, ← hc.2.2.2]
      exact hc.2.1 _ _ (rename_givenA_arb π)
  · rintro ⟨hl, hw, hne, hab⟩
    have hterms := hw.2 g.a g.b hab
    have hp := place_preserves hN (hw.1 _ hterms.1) (hw.1 _ hterms.2) hne
    have hc := contains_rename_givenA hw hne hab
    obtain ⟨n, hn⟩ := reach_of_contains hc hl hw
    exact ⟨place g.a g.b hne, hp, n, hn⟩

/-- Formal distinction.
Pin `result2_iff_B`: the same, with `bra` asserted as well. -/
theorem result_iff_B {N : Nat} (hN : 1 < N) (g : St) :
    (∃ π : Bij, Preserves N π ∧ ∃ n, Reach N (rename π givenB) g n) ↔
      Legal g ∧ Wf N g ∧ g.a ≠ g.b ∧ g.A g.a g.b = true ∧ g.A g.b g.a = true := by
  constructor
  · rintro ⟨π, hp, n, h⟩
    have hl0 : Legal (rename π givenB) := legal_rename givenB_legal
    have hw0 : Wf N (rename π givenB) := wf_rename hp (givenB_wf hN)
    have hc := reach_contains h
    refine ⟨reach_legal h hl0, reach_wf h hw0, ?_, ?_, ?_⟩
    · rw [← hc.2.2.1, ← hc.2.2.2]
      exact rename_keeps_names_apart (by decide : givenB.a ≠ givenB.b)
    · rw [← hc.2.2.1, ← hc.2.2.2]
      exact hc.2.1 _ _ (rename_givenB_arb π)
    · rw [← hc.2.2.1, ← hc.2.2.2]
      exact hc.2.1 _ _ (rename_givenB_bra π)
  · rintro ⟨hl, hw, hne, hab, hba⟩
    have hterms := hw.2 g.a g.b hab
    have hp := place_preserves hN (hw.1 _ hterms.1) (hw.1 _ hterms.2) hne
    have hc := contains_rename_givenB hw hne hab hba
    obtain ⟨n, hn⟩ := reach_of_contains hc hl hw
    exact ⟨place g.a g.b hne, hp, n, hn⟩

/-!
Layer: structural obstruction.
Lower bound.
Task: reach `g` from a writing of `givenA`.
Comparison class: chains of `Step N` starting at `rename π givenA` for bijections
`π` with `Preserves N π`.
Cost measure: the number of steps.
The exact value is the size difference `n + 3 = size N g`.
-/
theorem fewest_changes_every_writing_A {N : Nat} (hN : 1 < N) {g : St}
    (hl : Legal g) (hw : Wf N g) (hne : g.a ≠ g.b) (hab : g.A g.a g.b = true) :
    (∃ π : Bij, Preserves N π ∧ ∃ n, Reach N (rename π givenA) g n ∧ n + 3 = size N g) ∧
      ∀ π : Bij, Preserves N π → ∀ n, Reach N (rename π givenA) g n → n + 3 = size N g := by
  constructor
  · have hterms := hw.2 g.a g.b hab
    have hp := place_preserves hN (hw.1 _ hterms.1) (hw.1 _ hterms.2) hne
    have hc := contains_rename_givenA hw hne hab
    obtain ⟨n, hn, he, _⟩ := exact_length hc hl hw
    have hs : size N (rename (place g.a g.b hne) givenA) = 3 := size_rename_givenA hN hp
    exact ⟨place g.a g.b hne, hp, n, hn, by omega⟩
  · intro π hp n h
    have e := reach_size h
    have hs : size N (rename π givenA) = 3 := size_rename_givenA hN hp
    omega

/-!
Layer: structural obstruction.
Lower bound.
Task: reach `g` from a writing of `givenB`.
Comparison class: chains of `Step N` starting at `rename π givenB` for bijections
`π` with `Preserves N π`.
Cost measure: the number of steps.
The exact value is the size difference `n + 4 = size N g`.
-/
theorem fewest_changes_every_writing_B {N : Nat} (hN : 1 < N) {g : St}
    (hl : Legal g) (hw : Wf N g) (hne : g.a ≠ g.b) (hab : g.A g.a g.b = true)
    (hba : g.A g.b g.a = true) :
    (∃ π : Bij, Preserves N π ∧ ∃ n, Reach N (rename π givenB) g n ∧ n + 4 = size N g) ∧
      ∀ π : Bij, Preserves N π → ∀ n, Reach N (rename π givenB) g n → n + 4 = size N g := by
  constructor
  · have hterms := hw.2 g.a g.b hab
    have hp := place_preserves hN (hw.1 _ hterms.1) (hw.1 _ hterms.2) hne
    have hc := contains_rename_givenB hw hne hab hba
    obtain ⟨n, hn, he, _⟩ := exact_length hc hl hw
    have hs : size N (rename (place g.a g.b hne) givenB) = 4 := size_rename_givenB hN hp
    exact ⟨place g.a g.b hne, hp, n, hn, by omega⟩
  · intro π hp n h
    have e := reach_size h
    have hs : size N (rename π givenB) = 4 := size_rename_givenB hN hp
    omega

/-! ## Two-term counted states -/

/-- `arb` held `i + 1` times and `bra` held `j` times. `i + 1 = 1 + i`. -/
def twoA (i j : Nat) : MSt where
  T := term01
  M := fun x y => if x = 0 ∧ y = 1 then i + 1 else if x = 1 ∧ y = 0 then j else 0
  a := 0
  b := 1

/-- Both directions at least once: `arb` is `i + 1`, `bra` is `j + 1`. -/
def twoB (i j : Nat) : MSt where
  T := term01
  M := fun x y => if x = 0 ∧ y = 1 then i + 1 else if x = 1 ∧ y = 0 then j + 1 else 0
  a := 0
  b := 1

def anchorA : MSt := twoA 0 0

def anchorB : MSt := twoB 0 0

theorem raise_at (s : MSt) (x y i j : Nat) :
    (s.raise x y).M i j = if i = x ∧ j = y then s.M i j + 1 else s.M i j := rfl

theorem twoA_M (i j x y : Nat) :
    (twoA i j).M x y = if x = 0 ∧ y = 1 then i + 1 else if x = 1 ∧ y = 0 then j else 0 := rfl

theorem twoB_M (i j x y : Nat) :
    (twoB i j).M x y = if x = 0 ∧ y = 1 then i + 1 else if x = 1 ∧ y = 0 then j + 1 else 0 := rfl

theorem twoA_T0 (i j : Nat) : (twoA i j).T 0 = true := term01_zero

theorem twoA_T1 (i j : Nat) : (twoA i j).T 1 = true := term01_one

theorem twoA_arb (i j : Nat) : (twoA i j).M 0 1 = i + 1 := by
  rw [twoA_M, if_pos ⟨rfl, rfl⟩]

theorem twoA_arb_pin (i j : Nat) : (twoA i j).M 0 1 = 1 + i := by
  rw [twoA_arb, Nat.add_comm]

theorem twoA_bra (i j : Nat) : (twoA i j).M 1 0 = j := by
  have h1 : ¬ (1 = 0 ∧ 0 = 1) := fun h => absurd h.1 (by decide)
  rw [twoA_M, if_neg h1, if_pos ⟨rfl, rfl⟩]

theorem twoB_arb (i j : Nat) : (twoB i j).M 0 1 = 1 + i := by
  rw [twoB_M, if_pos ⟨rfl, rfl⟩, Nat.add_comm]

theorem twoB_bra (i j : Nat) : (twoB i j).M 1 0 = 1 + j := by
  have h1 : ¬ (1 = 0 ∧ 0 = 1) := fun h => absurd h.1 (by decide)
  rw [twoB_M, if_neg h1, if_pos ⟨rfl, rfl⟩, Nat.add_comm]

theorem raise_arb (i j : Nat) : (twoA i j).raise 0 1 = twoA (i + 1) j := by
  apply MSt.ext
  · rfl
  · funext x y
    by_cases h : x = 0 ∧ y = 1 <;> simp [MSt.raise, twoA, h]
  · rfl
  · rfl

theorem raise_bra (i j : Nat) : (twoA i j).raise 1 0 = twoA i (j + 1) := by
  apply MSt.ext
  · rfl
  · funext x y
    by_cases h : x = 1 ∧ y = 0 <;> simp [MSt.raise, twoA, h]
  · rfl
  · rfl

theorem step_arb {N : Nat} (hN : 1 < N) (i j : Nat) : Step4 N (twoA i j) (twoA (i + 1) j) := by
  rw [← raise_arb]
  exact Step4.raise (twoA i j) 0 1 (by omega) (by omega) (twoA_T0 i j) (twoA_T1 i j) (by decide)

theorem step_bra {N : Nat} (hN : 1 < N) (i j : Nat) : Step4 N (twoA i j) (twoA i (j + 1)) := by
  rw [← raise_bra]
  exact Step4.raise (twoA i j) 1 0 (by omega) (by omega) (twoA_T1 i j) (twoA_T0 i j) (by decide)

theorem reach_twoA {N : Nat} (hN : 1 < N) : ∀ i j, Reach4 N anchorA (twoA i j) (i + j) := by
  intro i
  induction i with
  | zero =>
    intro j
    induction j with
    | zero => exact Chain.refl _
    | succ j ih =>
      have h := Chain.step ih (step_bra hN 0 j)
      have he : (0 + j) + 1 = 0 + (j + 1) := by omega
      rw [he] at h
      exact h
  | succ i ih =>
    intro j
    have h := Chain.step (ih j) (step_arb hN i j)
    have he : (i + j) + 1 = i + 1 + j := by omega
    rw [he] at h
    exact h

theorem twoA_inj {i j i' j' : Nat} (h : twoA i j = twoA i' j') : i = i' ∧ j = j' := by
  have hM := congrArg MSt.M h
  have h1 : (twoA i j).M 0 1 = (twoA i' j').M 0 1 := congrFun (congrFun hM 0) 1
  have h2 : (twoA i j).M 1 0 = (twoA i' j').M 1 0 := congrFun (congrFun hM 1) 0
  rw [twoA_arb, twoA_arb] at h1
  rw [twoA_bra, twoA_bra] at h2
  exact ⟨Nat.add_right_cancel h1, h2⟩

structure TwoTerm (s : MSt) : Prop where
  term : ∀ i, s.T i = true ↔ i = 0 ∨ i = 1
  off : ∀ x y, ¬ (x = 0 ∧ y = 1) → ¬ (x = 1 ∧ y = 0) → s.M x y = 0
  name_a : s.a = 0
  name_b : s.b = 1

theorem twoA_twoTerm (i j : Nat) : TwoTerm (twoA i j) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro k
    exact term01_iff k
  · intro x y h1 h2
    rw [twoA_M, if_neg h1, if_neg h2]

theorem chain_succ_split {S : Type} {Step : S → S → Prop} {s u : S} {n : Nat}
    (h : Chain Step s u (n + 1)) : ∃ t, Chain Step s t n ∧ Step t u := by
  cases h with
  | step h' st => exact ⟨_, h', st⟩

theorem twoTerm_prev {N : Nat} {t u : MSt} (hu : TwoTerm u) (hc : Contains4 anchorA t)
    (h : Step4 N t u) : TwoTerm t ∧ (u = t.raise 0 1 ∨ u = t.raise 1 0) := by
  have hT0 : t.T 0 = true := hc.1 0 (twoA_T0 0 0)
  have hT1 : t.T 1 = true := hc.1 1 (twoA_T1 0 0)
  cases h with
  | addTerm k _hk hn =>
    have hTu : (t.addTerm k).T k = true := by
      show (if k = k then true else t.T k) = true
      rw [if_pos rfl]
    have hk01 := (hu.term k).1 hTu
    rcases hk01 with rfl | rfl
    · rw [hT0] at hn
      cases hn
    · rw [hT1] at hn
      cases hn
  | raise x y _hx _hy _hxt _hyt hxy =>
    have hcell : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
      by_cases h1 : x = 0 ∧ y = 1
      · exact Or.inl h1
      · by_cases h2 : x = 1 ∧ y = 0
        · exact Or.inr h2
        · have hM : (t.raise x y).M x y = t.M x y + 1 := by rw [raise_at, if_pos ⟨rfl, rfl⟩]
          have h0 := hu.off x y h1 h2
          rw [h0] at hM
          omega
    refine ⟨⟨hu.term, ?_, hc.2.2.1.symm, hc.2.2.2.symm⟩, ?_⟩
    · intro p q hp hq
      have hne : ¬ (p = x ∧ q = y) := by
        intro e
        rcases hcell with hcell | hcell
        · exact hp (by rw [e.1, e.2]; exact hcell)
        · exact hq (by rw [e.1, e.2]; exact hcell)
      have hM : (t.raise x y).M p q = t.M p q := by rw [raise_at, if_neg hne]
      rw [← hM]
      exact hu.off p q hp hq
    · rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem reach_twoTerm_classify {N : Nat} :
    ∀ n u, Reach4 N anchorA u n → TwoTerm u → ∃ i j, i + j = n ∧ u = twoA i j := by
  intro n
  induction n with
  | zero =>
    intro u h _hu
    have e := Chain.eq_of_zero h
    subst e
    exact ⟨0, 0, rfl, rfl⟩
  | succ n ih =>
    intro u h hu
    obtain ⟨t, ht, st⟩ := chain_succ_split h
    have hc := reach4_contains ht
    obtain ⟨htt, hor⟩ := twoTerm_prev hu hc st
    obtain ⟨i, j, hij, et⟩ := ih t ht htt
    subst et
    rcases hor with hor | hor
    · refine ⟨i + 1, j, ?_, ?_⟩
      · omega
      · rw [hor, raise_arb]
    · refine ⟨i, j + 1, ?_, ?_⟩
      · omega
      · rw [hor, raise_bra]

/-- Operational specification.
Counted objects: two-term results of round `r` with names kept and `bra` not
given, the states `twoA i (r - i)` for `i ≤ r`. Comparison class: those states.
Cost measure: their number, which is `r + 1`, and the step-count `r` of each. -/
theorem two_term_round_A {N : Nat} (hN : 1 < N) (r : Nat) :
    (∀ i, i ≤ r → Reach4 N anchorA (twoA i (r - i)) r ∧
        (twoA i (r - i)).M 0 1 = 1 + i ∧ (twoA i (r - i)).M 1 0 = r - i) ∧
      (∀ i j, i ≤ r → j ≤ r → i ≠ j → twoA i (r - i) ≠ twoA j (r - j)) ∧
      (∀ u, Reach4 N anchorA u r → TwoTerm u → ∃ i, i ≤ r ∧ u = twoA i (r - i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hlen : i + (r - i) = r := Nat.add_sub_of_le hi
    have h := reach_twoA hN i (r - i)
    rw [hlen] at h
    exact ⟨h, twoA_arb_pin i (r - i), twoA_bra i (r - i)⟩
  · intro i j _hi _hj hne he
    exact hne (twoA_inj he).1
  · intro u h hu
    obtain ⟨i, j, hij, eu⟩ := reach_twoTerm_classify r u h hu
    have hi : i ≤ r := by omega
    have hj : j = r - i := by omega
    exact ⟨i, hi, by rw [hj] at eu; exact eu⟩

/-! ## Words of arb-adds and bra-adds -/

/-- `pascal n k` is the binomial coefficient `C(n, k)`. -/
def pascal : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => pascal n k + pascal n (k + 1)

/-- Words of length `n` with exactly `k` entries `false` (`false` adds `arb`). -/
def enumWords : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (enumWords n 0).map (fun w => true :: w)
  | n + 1, k + 1 =>
      (enumWords n k).map (fun w => false :: w) ++
        (enumWords n (k + 1)).map (fun w => true :: w)

def countFalse : List Bool → Nat
  | [] => 0
  | false :: w => countFalse w + 1
  | true :: w => countFalse w

def countTrue : List Bool → Nat
  | [] => 0
  | true :: w => countTrue w + 1
  | false :: w => countTrue w

theorem count_length (w : List Bool) : countFalse w + countTrue w = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      rw [show countFalse (false :: w) = countFalse w + 1 from rfl,
        show countTrue (false :: w) = countTrue w from rfl, List.length_cons]
      omega
    | true =>
      rw [show countFalse (true :: w) = countFalse w from rfl,
        show countTrue (true :: w) = countTrue w + 1 from rfl, List.length_cons]
      omega

theorem nodup_singleton (a : List Bool) : [a].Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_, List.nodup_nil⟩
  intro h
  cases h

theorem nodup_map_cons (b : Bool) {l : List (List Bool)} (h : l.Nodup) :
    (l.map (fun w => b :: w)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    have hc := (List.nodup_cons).1 h
    rw [List.map_cons]
    apply (List.nodup_cons).2
    refine ⟨?_, ih hc.2⟩
    intro hm
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hm
    injection he with _ ea
    exact hc.1 (ea ▸ ht)

theorem nodup_append_of {l1 l2 : List (List Bool)} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hdis : ∀ x, x ∈ l1 → x ∈ l2 → False) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a l ih =>
    have hc := (List.nodup_cons).1 h1
    apply (List.nodup_cons).2
    refine ⟨?_, ih hc.2 ?_⟩
    · intro hm
      rcases (List.mem_append).1 hm with hm | hm
      · exact hc.1 hm
      · exact hdis a List.mem_cons_self hm
    · intro x hx hy
      exact hdis x ((List.mem_cons).2 (Or.inr hx)) hy

theorem ends_differ {l1 l2 : List (List Bool)} {b1 b2 : Bool} (hb : b1 ≠ b2) (x : List Bool)
    (h1 : x ∈ l1.map (fun w => b1 :: w)) (h2 : x ∈ l2.map (fun w => b2 :: w)) : False := by
  obtain ⟨t1, _, e1⟩ := List.mem_map.1 h1
  obtain ⟨t2, _, e2⟩ := List.mem_map.1 h2
  rw [← e1] at e2
  injection e2 with h _
  exact hb h.symm

theorem enum_nodup : ∀ n k, (enumWords n k).Nodup := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      rw [show enumWords 0 0 = [[]] from rfl]
      exact nodup_singleton []
    | succ k =>
      rw [show enumWords 0 (k + 1) = [] from rfl]
      exact List.nodup_nil
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      rw [show enumWords (n + 1) 0 = (enumWords n 0).map (fun w => true :: w) from rfl]
      exact nodup_map_cons true (ih 0)
    | succ k =>
      rw [show enumWords (n + 1) (k + 1) =
          (enumWords n k).map (fun w => false :: w) ++
            (enumWords n (k + 1)).map (fun w => true :: w) from rfl]
      exact nodup_append_of (nodup_map_cons false (ih k)) (nodup_map_cons true (ih (k + 1)))
        (fun x hx hy => ends_differ (by decide : false ≠ true) x hx hy)

theorem pascal_base : ∀ n, pascal n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem enum_length : ∀ n k, (enumWords n k).length = pascal n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ _ => rfl
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      rw [show enumWords (n + 1) 0 = (enumWords n 0).map (fun w => true :: w) from rfl,
        List.length_map, ih 0, pascal_base n, pascal_base (n + 1)]
    | succ k =>
      rw [show enumWords (n + 1) (k + 1) =
          (enumWords n k).map (fun w => false :: w) ++
            (enumWords n (k + 1)).map (fun w => true :: w) from rfl,
        List.length_append, List.length_map, List.length_map, ih k, ih (k + 1)]
      rfl

theorem enum_spec : ∀ n k w, w ∈ enumWords n k → w.length = n ∧ countFalse w = k := by
  intro n
  induction n with
  | zero =>
    intro k w hw
    cases k with
    | zero =>
      rw [show enumWords 0 0 = [[]] from rfl, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨rfl, rfl⟩
      · cases hw
    | succ k =>
      rw [show enumWords 0 (k + 1) = [] from rfl] at hw
      cases hw
  | succ n ih =>
    intro k w hw
    cases k with
    | zero =>
      rw [show enumWords (n + 1) 0 = (enumWords n 0).map (fun w => true :: w) from rfl] at hw
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
      obtain ⟨hlen, hcf⟩ := ih 0 t ht
      refine ⟨?_, ?_⟩
      · rw [List.length_cons, hlen]
      · rw [show countFalse (true :: t) = countFalse t from rfl, hcf]
    | succ k =>
      rw [show enumWords (n + 1) (k + 1) =
          (enumWords n k).map (fun w => false :: w) ++
            (enumWords n (k + 1)).map (fun w => true :: w) from rfl] at hw
      rcases (List.mem_append).1 hw with hw | hw
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
        obtain ⟨hlen, hcf⟩ := ih k t ht
        refine ⟨?_, ?_⟩
        · rw [List.length_cons, hlen]
        · rw [show countFalse (false :: t) = countFalse t + 1 from rfl, hcf]
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
        obtain ⟨hlen, hcf⟩ := ih (k + 1) t ht
        refine ⟨?_, ?_⟩
        · rw [List.length_cons, hlen]
        · rw [show countFalse (true :: t) = countFalse t from rfl, hcf]

theorem enum_complete : ∀ n k w, w.length = n → countFalse w = k → w ∈ enumWords n k := by
  intro n
  induction n with
  | zero =>
    intro k w hl hc
    cases w with
    | nil =>
      cases k with
      | zero =>
        rw [show enumWords 0 0 = [[]] from rfl]
        exact List.mem_cons_self
      | succ k => cases hc
    | cons _ _ => cases hl
  | succ n ih =>
    intro k w hl hc
    cases w with
    | nil => cases hl
    | cons b t =>
      have hlen : t.length = n := by rw [List.length_cons] at hl; exact Nat.succ.inj hl
      cases b with
      | false =>
        have hk : countFalse t + 1 = k := by
          rw [show countFalse (false :: t) = countFalse t + 1 from rfl] at hc
          exact hc
        cases k with
        | zero => omega
        | succ k =>
          have ht : t ∈ enumWords n k := ih k t hlen (by omega)
          rw [show enumWords (n + 1) (k + 1) =
              (enumWords n k).map (fun w => false :: w) ++
                (enumWords n (k + 1)).map (fun w => true :: w) from rfl]
          exact (List.mem_append).2 (Or.inl ((List.mem_map).2 ⟨t, ht, rfl⟩))
      | true =>
        have hk : countFalse t = k := by
          rw [show countFalse (true :: t) = countFalse t from rfl] at hc
          exact hc
        have ht : t ∈ enumWords n k := ih k t hlen hk
        cases k with
        | zero =>
          rw [show enumWords (n + 1) 0 = (enumWords n 0).map (fun w => true :: w) from rfl]
          exact (List.mem_map).2 ⟨t, ht, rfl⟩
        | succ k =>
          rw [show enumWords (n + 1) (k + 1) =
              (enumWords n k).map (fun w => false :: w) ++
                (enumWords n (k + 1)).map (fun w => true :: w) from rfl]
          exact (List.mem_append).2 (Or.inr ((List.mem_map).2 ⟨t, ht, rfl⟩))

def applyMove (s : MSt) : Bool → MSt
  | false => s.raise 0 1
  | true => s.raise 1 0

def applyWord (s : MSt) : List Bool → MSt
  | [] => s
  | b :: w => applyWord (applyMove s b) w

def trace (s : MSt) : List Bool → List MSt
  | [] => [s]
  | b :: w => s :: trace (applyMove s b) w

theorem apply_move_arb (i j : Nat) : applyMove (twoA i j) false = twoA (i + 1) j := raise_arb i j

theorem apply_move_bra (i j : Nat) : applyMove (twoA i j) true = twoA i (j + 1) := raise_bra i j

theorem apply_twoA (i j : Nat) (w : List Bool) :
    applyWord (twoA i j) w = twoA (i + countFalse w) (j + countTrue w) := by
  induction w generalizing i j with
  | nil =>
    show twoA i j = twoA (i + 0) (j + 0)
    rw [Nat.add_zero, Nat.add_zero]
  | cons b t ih =>
    cases b with
    | false =>
      rw [show applyWord (twoA i j) (false :: t) =
          applyWord (applyMove (twoA i j) false) t from rfl, apply_move_arb, ih]
      rw [show countFalse (false :: t) = countFalse t + 1 from rfl,
        show countTrue (false :: t) = countTrue t from rfl]
      have : (i + 1) + countFalse t = i + (countFalse t + 1) := by omega
      rw [this]
    | true =>
      rw [show applyWord (twoA i j) (true :: t) =
          applyWord (applyMove (twoA i j) true) t from rfl, apply_move_bra, ih]
      rw [show countFalse (true :: t) = countFalse t from rfl,
        show countTrue (true :: t) = countTrue t + 1 from rfl]
      have : (j + 1) + countTrue t = j + (countTrue t + 1) := by omega
      rw [this]

theorem move_read {s : MSt} {b1 b2 : Bool} (h : applyMove s b1 = applyMove s b2) : b1 = b2 := by
  cases b1 <;> cases b2
  · rfl
  · have hM := congrFun (congrFun (congrArg MSt.M h) 0) 1
    rw [show applyMove s false = s.raise 0 1 from rfl,
      show applyMove s true = s.raise 1 0 from rfl] at hM
    rw [raise_at, raise_at, if_pos ⟨rfl, rfl⟩] at hM
    have hn : ¬ (0 = 1 ∧ 1 = 0) := fun hc => absurd hc.1 (by decide)
    rw [if_neg hn] at hM
    exact absurd hM (Nat.succ_ne_self (s.M 0 1))
  · have hM := congrFun (congrFun (congrArg MSt.M h) 0) 1
    rw [show applyMove s true = s.raise 1 0 from rfl,
      show applyMove s false = s.raise 0 1 from rfl] at hM
    rw [raise_at, raise_at] at hM
    have hn : ¬ (0 = 1 ∧ 1 = 0) := fun hc => absurd hc.1 (by decide)
    rw [if_neg hn, if_pos ⟨rfl, rfl⟩] at hM
    exact absurd hM.symm (Nat.succ_ne_self (s.M 0 1))
  · rfl

theorem trace_len (s : MSt) (w : List Bool) : (trace s w).length = w.length + 1 := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [show trace s (b :: w) = s :: trace (applyMove s b) w from rfl]
    rw [List.length_cons, List.length_cons, ih]

theorem trace_head_rest (s : MSt) (w : List Bool) : ∃ rest, trace s w = s :: rest := by
  cases w with
  | nil => exact ⟨[], rfl⟩
  | cons b w => exact ⟨trace (applyMove s b) w, rfl⟩

/-- Different words are different sequences: the bit is which multiplicity rose. -/
theorem trace_inj (s : MSt) (w1 w2 : List Bool) (h : trace s w1 = trace s w2) : w1 = w2 := by
  induction w1 generalizing s w2 with
  | nil =>
    cases w2 with
    | nil => rfl
    | cons b w =>
      have hl := congrArg List.length h
      rw [trace_len, trace_len, List.length_nil, List.length_cons] at hl
      omega
  | cons b1 t1 ih =>
    cases w2 with
    | nil =>
      have hl := congrArg List.length h
      rw [trace_len, trace_len, List.length_nil, List.length_cons] at hl
      omega
    | cons b2 t2 =>
      rw [show trace s (b1 :: t1) = s :: trace (applyMove s b1) t1 from rfl,
        show trace s (b2 :: t2) = s :: trace (applyMove s b2) t2 from rfl] at h
      injection h with _ ht
      have ht0 := ht
      obtain ⟨r1, hr1⟩ := trace_head_rest (applyMove s b1) t1
      obtain ⟨r2, hr2⟩ := trace_head_rest (applyMove s b2) t2
      rw [hr1, hr2] at ht
      injection ht with hmove _
      have hb : b1 = b2 := move_read hmove
      subst hb
      exact congrArg (fun t => b1 :: t) (ih (applyMove s b1) t2 ht0)

theorem reach_word_from {N : Nat} (hN : 1 < N) (i j : Nat) (w : List Bool) :
    Reach4 N (twoA i j) (applyWord (twoA i j) w) w.length := by
  induction w generalizing i j with
  | nil => exact Chain.refl _
  | cons b t ih =>
    cases b with
    | false =>
      have hstep : Step4 N (twoA i j) (applyMove (twoA i j) false) := by
        rw [apply_move_arb]
        exact step_arb hN i j
      have hrest := ih (i + 1) j
      rw [← apply_move_arb i j] at hrest
      have htrans := Chain.trans (Chain.step (Chain.refl _) hstep) hrest
      have he : 1 + t.length = (false :: t).length := by rw [List.length_cons]; omega
      rw [he] at htrans
      exact htrans
    | true =>
      have hstep : Step4 N (twoA i j) (applyMove (twoA i j) true) := by
        rw [apply_move_bra]
        exact step_bra hN i j
      have hrest := ih i (j + 1)
      rw [← apply_move_bra i j] at hrest
      have htrans := Chain.trans (Chain.step (Chain.refl _) hstep) hrest
      have he : 1 + t.length = (true :: t).length := by rw [List.length_cons]; omega
      rw [he] at htrans
      exact htrans

/-- Operational specification.
Words of length `i + j` with `i` entries `false` are duplicate-free, there are
`C(i + j, i)` of them, each evaluates to `twoA i j`, and each is a real chain
of that length from `anchorA`. -/
theorem word_count_pascal (i j : Nat) :
    (enumWords (i + j) i).Nodup ∧
      (enumWords (i + j) i).length = pascal (i + j) i ∧
      (∀ w, w ∈ enumWords (i + j) i →
        countFalse w = i ∧ countTrue w = j ∧ applyWord anchorA w = twoA i j) ∧
      (∀ w, w ∈ enumWords (i + j) i → ∀ {N : Nat}, 1 < N →
        Reach4 N anchorA (twoA i j) (i + j)) := by
  refine ⟨enum_nodup (i + j) i, enum_length (i + j) i, ?_, ?_⟩
  · intro w hw
    obtain ⟨hlen, hcf⟩ := enum_spec (i + j) i w hw
    have hct : countTrue w = j := by
      have hc := count_length w
      omega
    refine ⟨hcf, hct, ?_⟩
    rw [show anchorA = twoA 0 0 from rfl, apply_twoA 0 0 w, hcf, hct, Nat.zero_add,
      Nat.zero_add]
  · intro w hw N hN
    obtain ⟨hlen, hcf⟩ := enum_spec (i + j) i w hw
    have hct : countTrue w = j := by
      have hc := count_length w
      omega
    have happ : applyWord (twoA 0 0) w = twoA i j := by
      rw [apply_twoA, hcf, hct, Nat.zero_add, Nat.zero_add]
    have h := reach_word_from hN 0 0 w
    rw [happ, hlen] at h
    exact h

def binomAcc (n start count : Nat) : Nat :=
  match count with
  | 0 => 0
  | count + 1 => pascal n start + binomAcc n (start + 1) count

/-- Sum of `pascal n k` for `k ≤ m`. -/
def sumPascal (n m : Nat) : Nat := binomAcc n 0 (m + 1)

theorem binomAcc_succ (n s c : Nat) :
    binomAcc n s (c + 1) = binomAcc n s c + pascal n (s + c) := by
  induction c generalizing s with
  | zero =>
    rw [show binomAcc n s 1 = pascal n s + binomAcc n (s + 1) 0 from rfl,
      show binomAcc n (s + 1) 0 = 0 from rfl, show binomAcc n s 0 = 0 from rfl,
      Nat.add_zero, Nat.zero_add]
    rfl
  | succ c ih =>
    rw [show binomAcc n s ((c + 1) + 1) = pascal n s + binomAcc n (s + 1) (c + 1) from rfl, ih (s + 1)]
    rw [show binomAcc n s (c + 1) = pascal n s + binomAcc n (s + 1) c from rfl]
    have hs : (s + 1) + c = s + (c + 1) := by omega
    rw [hs]
    omega

theorem pascal_gt : ∀ n k, n < k → pascal n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [show pascal (n + 1) (k + 1) = pascal n k + pascal n (k + 1) from rfl,
        ih k (by omega), ih (k + 1) (by omega)]

theorem binomAcc_rec (n s c : Nat) :
    binomAcc (n + 1) (s + 1) c = binomAcc n s c + binomAcc n (s + 1) c := by
  induction c generalizing s with
  | zero => rfl
  | succ c ih =>
    rw [show binomAcc (n + 1) (s + 1) (c + 1) =
        pascal (n + 1) (s + 1) + binomAcc (n + 1) (s + 2) c from rfl,
      show pascal (n + 1) (s + 1) = pascal n s + pascal n (s + 1) from rfl, ih (s + 1)]
    rw [show binomAcc n s (c + 1) = pascal n s + binomAcc n (s + 1) c from rfl,
      show binomAcc n (s + 1) (c + 1) = pascal n (s + 1) + binomAcc n ((s + 1) + 1) c from rfl]
    have hs : (s + 1) + 1 = s + 2 := by omega
    rw [hs]
    omega

theorem row_double (n : Nat) :
    binomAcc (n + 1) 0 (n + 2) = binomAcc n 0 (n + 1) + binomAcc n 0 (n + 1) := by
  have hz : pascal n (n + 1) = 0 := pascal_gt n (n + 1) (by omega)
  have htail : binomAcc n 1 (n + 1) = binomAcc n 1 n := by
    have h := binomAcc_succ n 1 n
    have hs : 1 + n = n + 1 := by omega
    rw [hs, hz, Nat.add_zero] at h
    exact h
  have hS : binomAcc n 0 (n + 1) = 1 + binomAcc n 1 n := by
    rw [show binomAcc n 0 (n + 1) = pascal n 0 + binomAcc n 1 n from rfl, pascal_base n]
  have hrec : binomAcc (n + 1) 1 (n + 1) = binomAcc n 0 (n + 1) + binomAcc n 1 (n + 1) := by
    simpa [Nat.zero_add] using binomAcc_rec n 0 (n + 1)
  rw [show binomAcc (n + 1) 0 (n + 2) = pascal (n + 1) 0 + binomAcc (n + 1) 1 (n + 1) from rfl,
    pascal_base (n + 1), hrec, htail, hS]
  omega

theorem sumPascal_pow : ∀ n, sumPascal n n = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [show sumPascal (n + 1) (n + 1) = binomAcc (n + 1) 0 (n + 2) from rfl, row_double,
      show binomAcc n 0 (n + 1) = sumPascal n n from rfl, sumPascal_pow n, Nat.pow_succ,
      Nat.mul_comm, ← Nat.two_mul]

/-- Operational specification. The sequences of round `r` number `2 ^ r`. -/
theorem round_sequence_total (r : Nat) :
    (∀ i, (enumWords r i).length = pascal r i) ∧ sumPascal r r = 2 ^ r :=
  ⟨fun i => enum_length r i, sumPascal_pow r⟩

def sumSucc : Nat → Nat
  | 0 => 1
  | R + 1 => sumSucc R + (R + 2)

theorem sumSucc_double : ∀ R, 2 * sumSucc R = (R + 1) * (R + 2)
  | 0 => rfl
  | R + 1 => by
    rw [sumSucc, Nat.mul_add, sumSucc_double R, ← Nat.add_mul]
    have : (R + 1) + 2 = R + 3 := by omega
    rw [this, Nat.mul_comm]

/-- Operational specification. Through round 100 the anchored two-term results number 5151. -/
theorem pin_results_100 : sumSucc 100 = 5151 := by
  have h := sumSucc_double 100
  have hnum : (100 + 1) * (100 + 2) = 10302 := by decide
  have h2 : 2 * 5151 = 10302 := by decide
  rw [hnum] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [h, h2])

def sumPow : Nat → Nat
  | 0 => 1
  | R + 1 => sumPow R + 2 ^ (R + 1)

theorem sumPow_closed : ∀ R, sumPow R + 1 = 2 ^ (R + 1)
  | 0 => rfl
  | R + 1 => by
    have ih := sumPow_closed R
    rw [sumPow, Nat.add_assoc, Nat.add_comm (2 ^ (R + 1)) 1, ← Nat.add_assoc, ih,
      ← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]

/-- Operational specification. The sequences of 100 rounds number `2 ^ 101 - 1`. -/
theorem pin_sequences_100 : sumPow 100 + 1 = 2 ^ 101 ∧ sumPow 100 = 2 ^ 101 - 1 := by
  have h := sumPow_closed 100
  refine ⟨h, ?_⟩
  have hpos : 1 ≤ 2 ^ 101 := Nat.succ_le_of_lt (Nat.two_pow_pos 101)
  have hback := Nat.sub_add_cancel hpos
  have he : sumPow 100 + 1 = (2 ^ 101 - 1) + 1 := by rw [h, hback]
  exact Nat.add_right_cancel he

/-! ## Bra once -/

def addBra (s : MSt) : MSt := s.raise 1 0

def lowerBra (s : MSt) : MSt where
  T := s.T
  M := fun x y => if x = 1 ∧ y = 0 then s.M x y - 1 else s.M x y
  a := s.a
  b := s.b

theorem addBra_M (s : MSt) (x y : Nat) :
    (addBra s).M x y = if x = 1 ∧ y = 0 then s.M x y + 1 else s.M x y := rfl

theorem lowerBra_M (s : MSt) (x y : Nat) :
    (lowerBra s).M x y = if x = 1 ∧ y = 0 then s.M x y - 1 else s.M x y := rfl

theorem addBra_lower (s : MSt) : lowerBra (addBra s) = s := by
  apply MSt.ext
  · rfl
  · funext x y
    rw [lowerBra_M, addBra_M]
    by_cases hc : x = 1 ∧ y = 0
    · rw [if_pos hc, if_pos hc]
      exact Nat.add_sub_cancel _ _
    · rw [if_neg hc, if_neg hc]
  · rfl
  · rfl

theorem lower_addBra (s : MSt) (h : 1 ≤ s.M 1 0) : addBra (lowerBra s) = s := by
  apply MSt.ext
  · rfl
  · funext x y
    rw [addBra_M, lowerBra_M]
    by_cases hc : x = 1 ∧ y = 0
    · rw [if_pos hc, if_pos hc]
      exact Nat.sub_add_cancel (by rw [hc.1, hc.2]; exact h)
    · rw [if_neg hc, if_neg hc]
  · rfl
  · rfl

theorem addBra_inj {s t : MSt} (h : addBra s = addBra t) : s = t := by
  have h' := congrArg lowerBra h
  rw [addBra_lower, addBra_lower] at h'
  exact h'

theorem addBra_twoA (i j : Nat) : addBra (twoA i j) = twoB i j := by
  apply MSt.ext
  · rfl
  · funext x y
    by_cases h2 : x = 1 ∧ y = 0 <;> simp [addBra, MSt.raise, twoA, twoB, h2]
  · rfl
  · rfl

theorem lower_twoB (i j : Nat) : lowerBra (twoB i j) = twoA i j := by
  apply MSt.ext
  · rfl
  · funext x y
    by_cases h2 : x = 1 ∧ y = 0 <;> simp [lowerBra, twoB, twoA, h2]
  · rfl
  · rfl

theorem addBra_anchor : addBra anchorA = anchorB := addBra_twoA 0 0

theorem twoB_inj {i j i' j' : Nat} (h : twoB i j = twoB i' j') : i = i' ∧ j = j' := by
  have h' : twoA i j = twoA i' j' := by
    have hl := congrArg lowerBra h
    rw [lower_twoB, lower_twoB] at hl
    exact hl
  exact twoA_inj h'

/-- Operational specification. `+bra` commutes with raising one cell. -/
theorem addBra_comm_raise (s : MSt) (x y : Nat) :
    addBra (s.raise x y) = (addBra s).raise x y := by
  apply MSt.ext
  · rfl
  · funext i j
    by_cases hb : i = 1 ∧ j = 0
    · by_cases hr : i = x ∧ j = y
      · rw [addBra_M, if_pos hb, raise_at, if_pos hr, raise_at, if_pos hr, addBra_M, if_pos hb]
      · rw [addBra_M, if_pos hb, raise_at, if_neg hr, raise_at, if_neg hr, addBra_M, if_pos hb]
    · by_cases hr : i = x ∧ j = y
      · rw [addBra_M, if_neg hb, raise_at, if_pos hr, raise_at, if_pos hr, addBra_M, if_neg hb]
      · rw [addBra_M, if_neg hb, raise_at, if_neg hr, raise_at, if_neg hr, addBra_M, if_neg hb]
  · rfl
  · rfl

/-- Operational specification. `+bra` commutes with adding a term. -/
theorem addBra_comm_addTerm (s : MSt) (t : Nat) :
    addBra (s.addTerm t) = (addBra s).addTerm t := by
  apply MSt.ext
  · rfl
  · funext x y
    rfl
  · rfl
  · rfl

theorem step_addBra {N : Nat} {s t : MSt} (h0 : s.T 0 = true) (h1 : s.T 1 = true)
    (ha : 0 < N) (hb : 1 < N) (h : Step4 N s t) : Step4 N (addBra s) (addBra t) := by
  cases h with
  | addTerm k ht hn =>
    rw [addBra_comm_addTerm]
    exact Step4.addTerm (addBra s) k ht hn
  | raise x y hx hy hxt hyt hxy =>
    rw [addBra_comm_raise]
    exact Step4.raise (addBra s) x y hx hy hxt hyt hxy

theorem reach_addBra {N : Nat} {s t : MSt} {n : Nat} (hs0 : s.T 0 = true) (hs1 : s.T 1 = true)
    (ha : 0 < N) (hb : 1 < N) (h : Reach4 N s t n) : Reach4 N (addBra s) (addBra t) n := by
  induction h with
  | refl => exact Chain.refl _
  | step hprev st ih =>
    have hc := reach4_contains hprev
    exact Chain.step ih (step_addBra (hc.1 0 hs0) (hc.1 1 hs1) ha hb st)

theorem anchorB_bra : anchorB.M 1 0 = 1 := twoB_bra 0 0

theorem anchorB_T0 : anchorB.T 0 = true := term01_zero

theorem anchorB_T1 : anchorB.T 1 = true := term01_one

theorem step_lower {N : Nat} {s t : MSt} (h : Step4 N s t) (hb : 1 ≤ s.M 1 0)
    (h0 : s.T 0 = true) (h1 : s.T 1 = true) (h0N : 0 < N) (h1N : 1 < N) :
    Step4 N (lowerBra s) (lowerBra t) := by
  cases h with
  | addTerm k ht hn =>
    have e : lowerBra (s.addTerm k) = (lowerBra s).addTerm k := by
      apply MSt.ext
      · rfl
      · funext x y
        rfl
      · rfl
      · rfl
    rw [e]
    exact Step4.addTerm (lowerBra s) k ht hn
  | raise x y hx hy hxt hyt hxy =>
    by_cases hbra : x = 1 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hbra
      have et : lowerBra (s.raise 1 0) = (lowerBra s).raise 1 0 := by
        calc
          lowerBra (s.raise 1 0) = lowerBra (addBra s) := rfl
          _ = s := addBra_lower s
          _ = addBra (lowerBra s) := (lower_addBra s hb).symm
          _ = (lowerBra s).raise 1 0 := rfl
      rw [et]
      exact Step4.raise (lowerBra s) 1 0 h1N h0N h1 h0 (by decide)
    · have e : lowerBra (s.raise x y) = (lowerBra s).raise x y := by
        apply MSt.ext
        · rfl
        · funext i j
          by_cases hbij : i = 1 ∧ j = 0 <;> by_cases hr : i = x ∧ j = y
          · exact absurd ⟨(hbij.1.symm.trans hr.1).symm, (hbij.2.symm.trans hr.2).symm⟩ hbra
          · have hne : ¬ (1 = x ∧ 0 = y) := by
              rw [← hbij.1, ← hbij.2]
              exact hr
            simp [lowerBra, MSt.raise, hbij, hne]
          · have hne : ¬ (x = 1 ∧ y = 0) := by
              intro hc
              exact hbij ⟨hr.1.trans hc.1, hr.2.trans hc.2⟩
            simp [lowerBra, MSt.raise, hr, hne]
          · simp [lowerBra, MSt.raise, hbij, hr]
        · rfl
        · rfl
      rw [e]
      exact Step4.raise (lowerBra s) x y hx hy hxt hyt hxy

theorem reach_lowerBra {N : Nat} (hN : 1 < N) :
    ∀ n t, Reach4 N anchorB t n → Reach4 N anchorA (lowerBra t) n := by
  intro n
  induction n with
  | zero =>
    intro t h
    have e := Chain.eq_of_zero h
    subst e
    rw [show anchorB = twoB 0 0 from rfl, lower_twoB]
    exact Chain.refl _
  | succ n ih =>
    intro t h
    obtain ⟨mid, hm, st⟩ := chain_succ_split h
    have hb : 1 ≤ mid.M 1 0 := by
      have hle := reach4_mult_le hm 1 0
      have : anchorB.M 1 0 = 1 := anchorB_bra
      omega
    have hc := reach4_contains hm
    exact Chain.step (ih mid hm)
      (step_lower st hb (hc.1 0 anchorB_T0) (hc.1 1 anchorB_T1) (by omega) hN)

theorem lower_twoTerm {s : MSt} (hs : TwoTerm s) : TwoTerm (lowerBra s) := by
  refine ⟨hs.term, ?_, hs.name_a, hs.name_b⟩
  intro x y h1 h2
  rw [lowerBra_M]
  by_cases hc : x = 1 ∧ y = 0
  · exact absurd hc h2
  · rw [if_neg hc]
    exact hs.off x y h1 h2

theorem addBra_twoTerm {s : MSt} (hs : TwoTerm s) : TwoTerm (addBra s) := by
  refine ⟨hs.term, ?_, hs.name_a, hs.name_b⟩
  intro x y h1 h2
  rw [addBra_M]
  by_cases hc : x = 1 ∧ y = 0
  · exact absurd hc h2
  · rw [if_neg hc]
    exact hs.off x y h1 h2

theorem twoB_twoTerm (i j : Nat) : TwoTerm (twoB i j) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro k
    exact term01_iff k
  · intro x y h1 h2
    rw [twoB_M, if_neg h1, if_neg h2]

/-- Operational specification.
Counted objects: two-term results of round `r` with names kept and `bra` given,
the states `twoB i (r - i)` for `i ≤ r`. Comparison class: those states.
Cost measure: their number, which is `r + 1`, and the step-count `r` of each.
Pin: `arb` held `1 + i` times and `bra` held `1 + (r - i)` times. -/
theorem two_term_round_B {N : Nat} (hN : 1 < N) (r : Nat) :
    (∀ i, i ≤ r → Reach4 N anchorB (twoB i (r - i)) r ∧
        (twoB i (r - i)).M 0 1 = 1 + i ∧
        (twoB i (r - i)).M 1 0 = 1 + (r - i)) ∧
      (∀ i j, i ≤ r → j ≤ r → i ≠ j → twoB i (r - i) ≠ twoB j (r - j)) ∧
      (∀ u, Reach4 N anchorB u r → TwoTerm u → ∃ i, i ≤ r ∧ u = twoB i (r - i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hA := (two_term_round_A hN r).1 i hi
    have hr := reach_addBra (twoA_T0 0 0) (twoA_T1 0 0) (by omega) hN hA.1
    have hanch : addBra (twoA 0 0) = anchorB := addBra_anchor
    rw [hanch, addBra_twoA i (r - i)] at hr
    exact ⟨hr, twoB_arb i (r - i), twoB_bra i (r - i)⟩
  · intro i j _hi _hj hne he
    exact hne (twoB_inj he).1
  · intro u h hu
    have hl := reach_lowerBra hN r u h
    have hlow := lower_twoTerm hu
    obtain ⟨i, hi, eu⟩ := (two_term_round_A hN r).2.2 (lowerBra u) hl hlow
    have hb : 1 ≤ u.M 1 0 := by
      have hle := reach4_mult_le h 1 0
      have : anchorB.M 1 0 = 1 := anchorB_bra
      omega
    have hback := lower_addBra u hb
    rw [eu, addBra_twoA] at hback
    exact ⟨i, hi, hback.symm⟩

/-- Formal distinction.
Pin D18: `+bra` is a one-to-one correspondence between the two-term results of
round `r` without `bra` and those of round `r` with `bra`. -/
theorem bra_once_bijection {N : Nat} (hN : 1 < N) (r : Nat) :
    (∀ u, Reach4 N anchorA u r → TwoTerm u →
      Reach4 N anchorB (addBra u) r ∧ TwoTerm (addBra u)) ∧
    (∀ v, Reach4 N anchorB v r → TwoTerm v →
      ∃ u, Reach4 N anchorA u r ∧ TwoTerm u ∧ addBra u = v) ∧
    (∀ s t : MSt, addBra s = addBra t → s = t) ∧
    (∀ i j, addBra (twoA i j) = twoB i j) := by
  refine ⟨?_, ?_, fun s t hst => addBra_inj hst, fun i j => addBra_twoA i j⟩
  · intro u h hu
    have hr := reach_addBra (twoA_T0 0 0) (twoA_T1 0 0) (by omega) hN h
    have hanch : addBra (twoA 0 0) = anchorB := addBra_anchor
    rw [hanch] at hr
    exact ⟨hr, addBra_twoTerm hu⟩
  · intro v h hv
    have hl := reach_lowerBra hN r v h
    have hlow := lower_twoTerm hv
    have hb : 1 ≤ v.M 1 0 := by
      have hle := reach4_mult_le h 1 0
      have : anchorB.M 1 0 = 1 := anchorB_bra
      omega
    exact ⟨lowerBra v, hl, hlow, lower_addBra v hb⟩

theorem no_loop_step {N : Nat} {s t : MSt} {x : Nat} (h : Step4 N s t)
    (e : t = s.raise x x) : False := by
  cases h with
  | addTerm k _ht _hn =>
    have hM : (s.addTerm k).M x x = (s.raise x x).M x x :=
      congrFun (congrFun (congrArg MSt.M e) x) x
    rw [raise_at, if_pos ⟨rfl, rfl⟩] at hM
    exact Nat.succ_ne_self (s.M x x) hM.symm
  | raise y z _hx _hy _hxt _hyt hxy =>
    by_cases hdiag : y = x ∧ z = x
    · exact hxy (hdiag.1.trans hdiag.2.symm)
    · have hM : (s.raise y z).M y z = (s.raise x x).M y z :=
        congrFun (congrFun (congrArg MSt.M e) y) z
      rw [raise_at, if_pos ⟨rfl, rfl⟩, raise_at, if_neg hdiag] at hM
      exact Nat.succ_ne_self (s.M y z) hM

/-- Formal distinction.
Pin D18: the same pair is obstructed on both sides of `+bra`. Adding `xrx`
is not a counted step. -/
theorem loop_obstructed {N : Nat} (s : MSt) (x : Nat) :
    (¬ ∃ t, Step4 N s t ∧ t = s.raise x x) ∧
      (¬ ∃ t, Step4 N (addBra s) t ∧ t = (addBra s).raise x x) := by
  constructor
  · rintro ⟨t, ht, e⟩
    exact no_loop_step ht e
  · rintro ⟨t, ht, e⟩
    exact no_loop_step ht e

/-- Formal distinction.
Pin D18: a state whose `bra` multiplicity is zero is outside the image of `+bra`.
Under the third seed that map is undefined once `bra` is already asserted; here
the counted raise is defined and lands on multiplicity at least one. -/
theorem bra_zero_outside (s t : MSt) (h : s.M 1 0 = 0) : addBra t ≠ s := by
  intro e
  have hM := congrFun (congrFun (congrArg MSt.M e) 1) 0
  rw [addBra_M, if_pos ⟨rfl, rfl⟩, h] at hM
  omega

/-! ## FREE orbits of the two multiplicities -/

theorem half_split (r : Nat) : r - r / 2 = (r + 1) / 2 := by
  omega

theorem two_div_le (r : Nat) : 2 * (r / 2) ≤ r := by
  omega

/-- The two ordered pairs are the same unordered pair of multiplicities. -/
def SamePair (a b c d : Nat) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Canonical index for `{1 + i, r - i}`: the index at least `r / 2`. -/
def noBraCanon (r i : Nat) : Nat :=
  if r / 2 ≤ i then i else r - 1 - i

/-- Canonical index for `{1 + i, 1 + (r - i)}`: the index at most `r / 2`. -/
def braCanon (r i : Nat) : Nat :=
  if i ≤ r / 2 then i else r - i

theorem noBra_ge (r i : Nat) (_hi : i ≤ r) (hlt : ¬ r / 2 ≤ i) : r / 2 ≤ r - 1 - i := by
  omega

theorem swapped_pair (r i : Nat) (hi : i ≤ r) (hlt : ¬ r / 2 ≤ i) :
    1 + (r - 1 - i) = r - i ∧ r - (r - 1 - i) = 1 + i := by
  have hiLt : i < r / 2 := Nat.lt_of_not_ge hlt
  have hle1 : i + 1 ≤ r := Nat.le_trans (Nat.add_one_le_of_lt hiLt) (Nat.div_le_self r 2)
  have hpos : 1 ≤ r - i := (Nat.le_sub_iff_add_le hi).2 (Nat.add_comm i 1 ▸ hle1)
  have hre : (r - i) - 1 = r - 1 - i := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm]
  refine ⟨?_, ?_⟩
  · rw [← hre]
    exact Nat.add_sub_of_le hpos
  · rw [Nat.sub_sub, Nat.add_comm]
    exact Nat.sub_sub_self (Nat.add_comm i 1 ▸ hle1)

theorem noBraCanon_spec (r : Nat) : ∀ i, i ≤ r →
    r / 2 ≤ noBraCanon r i ∧ noBraCanon r i ≤ r ∧
      SamePair (1 + i) (r - i) (1 + noBraCanon r i) (r - noBraCanon r i) := by
  intro i hi
  unfold noBraCanon
  by_cases h : r / 2 ≤ i
  · rw [if_pos h]
    exact ⟨h, hi, Or.inl ⟨rfl, rfl⟩⟩
  · rw [if_neg h]
    obtain ⟨h1, h2⟩ := swapped_pair r i hi h
    exact ⟨noBra_ge r i hi h, Nat.le_trans (Nat.sub_le (r - 1) i) (Nat.sub_le r 1),
      Or.inr ⟨h2.symm, h1.symm⟩⟩

theorem noBra_unique (r : Nat) : ∀ i j, r / 2 ≤ i → i ≤ r → r / 2 ≤ j → j ≤ r →
    SamePair (1 + i) (r - i) (1 + j) (r - j) → i = j := by
  intro i j hi1 hi2 hj1 hj2 hsp
  rcases hsp with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact Nat.add_left_cancel heq
  · omega

theorem noBra_index (r : Nat) : ∀ k, k ≤ r - r / 2 →
    r / 2 ≤ r / 2 + k ∧ r / 2 + k ≤ r ∧ noBraCanon r (r / 2 + k) = r / 2 + k := by
  intro k hk
  have hge : r / 2 ≤ r / 2 + k := Nat.le_add_right _ _
  have hle : r / 2 + k ≤ r := by
    have hstep : r / 2 + k ≤ r / 2 + (r - r / 2) := Nat.add_le_add_left hk _
    rw [Nat.add_sub_of_le (Nat.div_le_self r 2)] at hstep
    exact hstep
  unfold noBraCanon
  rw [if_pos hge]
  exact ⟨hge, hle, rfl⟩

theorem noBra_from_canon (r : Nat) : ∀ i, r / 2 ≤ i → i ≤ r →
    i - r / 2 ≤ r - r / 2 ∧ i = r / 2 + (i - r / 2) := by
  intro i hge hle
  exact ⟨Nat.sub_le_sub_right hle _, (Nat.add_sub_of_le hge).symm⟩

theorem no_bra_count (r : Nat) : r - r / 2 + 1 = (r + 1) / 2 + 1 := by
  rw [half_split]

/-- Formal distinction.
Task: name one representative of each unordered pair `{1 + i, r − i}` with
`i ≤ r` (`bra` not given, names forgotten).
Comparison class: those pairs.
Cost measure: the number of pairs. It equals `(r + 1) / 2 + 1`,
the pin's `⌊(r + 1) / 2⌋ + 1`. -/
theorem free_no_bra_orbit (r : Nat) :
    (∀ i, i ≤ r →
      r / 2 ≤ noBraCanon r i ∧ noBraCanon r i ≤ r ∧
        SamePair (1 + i) (r - i) (1 + noBraCanon r i) (r - noBraCanon r i)) ∧
      (∀ i j, r / 2 ≤ i → i ≤ r → r / 2 ≤ j → j ≤ r →
        SamePair (1 + i) (r - i) (1 + j) (r - j) → i = j) ∧
      (∀ k, k ≤ r - r / 2 →
        r / 2 ≤ r / 2 + k ∧ r / 2 + k ≤ r ∧ noBraCanon r (r / 2 + k) = r / 2 + k) ∧
      (∀ i, r / 2 ≤ i → i ≤ r →
        i - r / 2 ≤ r - r / 2 ∧ i = r / 2 + (i - r / 2)) ∧
      r - r / 2 + 1 = (r + 1) / 2 + 1 :=
  ⟨noBraCanon_spec r, noBra_unique r, noBra_index r, noBra_from_canon r, no_bra_count r⟩

theorem braCanon_le (r i : Nat) (hi : i ≤ r) : braCanon r i ≤ r / 2 := by
  unfold braCanon
  by_cases h : i ≤ r / 2
  · rw [if_pos h]
    exact h
  · rw [if_neg h]
    omega

theorem braCanon_pair (r i : Nat) (hi : i ≤ r) :
    SamePair (1 + i) (1 + (r - i)) (1 + braCanon r i) (1 + (r - braCanon r i)) := by
  unfold braCanon
  by_cases h : i ≤ r / 2
  · rw [if_pos h]
    exact Or.inl ⟨rfl, rfl⟩
  · rw [if_neg h]
    have hback : r - (r - i) = i :=
      (Nat.sub_eq_iff_eq_add (Nat.sub_le r i)).mpr (Nat.add_sub_of_le hi).symm
    refine Or.inr ⟨?_, rfl⟩
    show 1 + i = 1 + (r - (r - i))
    rw [hback]

theorem bra_unique (r : Nat) : ∀ i j, i ≤ r / 2 → j ≤ r / 2 →
    SamePair (1 + i) (1 + (r - i)) (1 + j) (1 + (r - j)) → i = j := by
  intro i j hi hj hsp
  rcases hsp with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact Nat.add_left_cancel heq
  · have hi_sub : i = r - j := Nat.add_left_cancel heq
    omega

theorem bra_index (r : Nat) : ∀ k, k ≤ r / 2 → braCanon r k = k ∧ k ≤ r := by
  intro k hk
  unfold braCanon
  rw [if_pos hk]
  exact ⟨rfl, Nat.le_trans hk (Nat.div_le_self r 2)⟩

/-- Formal distinction.
Task: name one representative of each unordered pair `{1 + i, 1 + (r − i)}`
with `i ≤ r` (`bra` given, names forgotten).
Comparison class: those pairs.
Cost measure: the number of pairs. The canonical indices are exactly the
`k ≤ r / 2`, so the number is `r / 2 + 1`, the pin's `⌊r / 2⌋ + 1`. -/
theorem free_bra_orbit (r : Nat) :
    (∀ i, i ≤ r → braCanon r i ≤ r / 2 ∧
      SamePair (1 + i) (1 + (r - i)) (1 + braCanon r i) (1 + (r - braCanon r i))) ∧
      (∀ i j, i ≤ r / 2 → j ≤ r / 2 →
        SamePair (1 + i) (1 + (r - i)) (1 + j) (1 + (r - j)) → i = j) ∧
      (∀ k, k ≤ r / 2 → braCanon r k = k ∧ k ≤ r) := by
  refine ⟨?_, bra_unique r, bra_index r⟩
  intro i hi
  exact ⟨braCanon_le r i hi, braCanon_pair r i hi⟩

end WitnessedDifference.H3SeedThirdFourth
