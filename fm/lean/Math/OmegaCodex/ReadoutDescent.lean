import OmegaCodex.Presentation

/-!
# Which readouts descend along which maps: reduction in the Z/N family (DER-12200)

Milestone 2, first slice of the maps test (`dag/derivations/08_spine/milestones/
top_ten_milestones.md`, sub-derivations 1, 2 and 6). Vocabulary from DER-600
(`OmegaCodex.Presentation`).

## Terms (supplied, never derived here)

* A report `q : X → Q` and a readout `r : X → R` on one carrier.
* For the constructive factor, a section `s` of the report on its declared image,
  given as data (as in DER-600's `quotient_coarsest_of_section`).
* The family: carrier `Fin N` with `0 < N`, one context (the step `x ↦ x + 1 mod N`),
  readout `x ↦ x mod d`. The divisibility terms `m ∣ N` (the reduction is a map of the
  family) and `d ∣ N` (the readout belongs to `Z/N`, not to its representatives) are
  stated on each theorem that uses them.

## Derived

* `descends_of_factor`, `not_descends_of_pair`: a factor through the report gives
  descent; one pair with equal report and unequal readout refutes it.
* `factor_of_descends`: with a section as data, a descended readout has the explicit
  factor `r ∘ s`, so `r = (r ∘ s) ∘ q`. Fibre constancy plus a section, no choice.
* `Compression.observe_descends`, `compression_of_descends`: a DER-600 compression is
  exactly a surjective, action-commuting report along which the readout descends,
  given a section.
* `mod_descends_iff`: on `Fin N`, with `m ∣ N` and `d ∣ N`, the readout `x mod d`
  descends along the report `x mod m` iff `d ∣ m`; the refuting pair is `(0, m)`.
* `mod_descends_iff_general`: with no divisibility terms, descent holds iff `d ∣ m` or
  `N ≤ m` (the report is injective). The first run of the maps test found this: every
  off-terms descent with `¬ d ∣ m` had `m = N`.
* `mod_descends_without_dvd_N`: the control for `mod_descends_iff`: at `N = m = 4`, `d = 3`
  the readout descends although `¬ 3 ∣ 4`, so that theorem needs `d ∣ N` (or `m < N`).
* `compression_exists_iff`: with the same terms, some compression of the cyclic
  presentation `(Z/N, step, mod d)` onto `(Z/m, step, mod d)` exists iff `d ∣ m`;
  when `¬ d ∣ m` no carrier map at all is a compression, not only the reduction.

## Not claimed

Anything about number families other than `Z/N` with reduction (Z[ζ_N], Z[√2], Q and
the dyadic tower are owed, OWE-10200), costs beyond the Rust checker's count, or the
working hypothesis that the world is nothing but maps.
-/

namespace OmegaCodex.ReadoutDescent

open OmegaCodex.Presentation

universe u v w

section General

variable {X : Type u} {Q : Type v} {R : Type w}

/-- The readout `r` descends along the report `q`: equal reports force equal readouts. -/
def Descends (q : X → Q) (r : X → R) : Prop :=
  ∀ x y : X, q x = q y → r x = r y

theorem descends_of_factor (q : X → Q) (r : X → R) (rbar : Q → R)
    (h : ∀ x, r x = rbar (q x)) : Descends q r := by
  intro x y hxy
  rw [h x, h y, hxy]

theorem not_descends_of_pair (q : X → Q) (r : X → R) (x y : X)
    (hq : q x = q y) (hr : r x ≠ r y) : ¬ Descends q r :=
  fun h => hr (h x y hq)

/-- With a section `s` of `q` as data, a descended readout factors as `(r ∘ s) ∘ q`. -/
theorem factor_of_descends (q : X → Q) (r : X → R) (s : Q → X)
    (hs : ∀ a, q (s a) = a) (h : Descends q r) : ∀ x, r x = r (s (q x)) := by
  intro x
  exact h x (s (q x)) (hs (q x)).symm

theorem descends_iff_factor (q : X → Q) (r : X → R) (s : Q → X)
    (hs : ∀ a, q (s a) = a) : Descends q r ↔ ∃ rbar : Q → R, ∀ x, r x = rbar (q x) :=
  ⟨fun h => ⟨fun a => r (s a), factor_of_descends q r s hs h⟩,
   fun ⟨rbar, hf⟩ => descends_of_factor q r rbar hf⟩

end General

section Compressions

variable {Context : Type u} {Readout : Type v}

/-- The observer of a compression's source descends along its carrier map. -/
theorem Compression.observe_descends {P : Presentation.{u, v, w} Context Readout}
    {Q : Presentation.{u, v, w} Context Readout} (f : Compression P Q) :
    Descends f.map P.observe :=
  descends_of_factor f.map P.observe Q.observe (fun x => (f.map_observe x).symm)

/-- Conversely: an action-commuting carrier map with a section, along which the observer
descends, is a compression onto the target presentation with observer `P.observe ∘ s`. -/
def compression_of_descends (P : Presentation.{u, v, w} Context Readout) {T : Type w}
    (act : Context → T → T) (g : P.State → T) (s : T → P.State) (hs : ∀ t, g (s t) = t)
    (hact : ∀ c x, g (P.act c x) = act c (g x)) (h : Descends g P.observe) :
    Compression P ⟨T, act, fun t => P.observe (s t)⟩ where
  map := g
  surjective := fun t => ⟨s t, hs t⟩
  map_act := hact
  map_observe := fun x => (factor_of_descends g P.observe s hs h x).symm

end Compressions

section ZmodFamily

/-- Report and readout on `Fin N` by remainders. -/
def modRead (N k : Nat) (x : Fin N) : Nat := x.val % k

theorem mod_descends_of_dvd (N m d : Nat) (hdm : d ∣ m) :
    Descends (modRead N m) (modRead N d) := by
  intro x y hxy
  unfold modRead at *
  rw [← Nat.mod_mod_of_dvd x.val hdm, ← Nat.mod_mod_of_dvd y.val hdm, hxy]

theorem lt_of_dvd_of_not_dvd {N m d : Nat} (hN : 0 < N) (hm : m ∣ N) (hd : d ∣ N)
    (h : ¬ d ∣ m) : m < N := by
  have hle : m ≤ N := Nat.le_of_dvd hN hm
  cases Nat.lt_or_ge m N with
  | inl hlt => exact hlt
  | inr hge =>
    have : m = N := Nat.le_antisymm hle hge
    subst this
    exact absurd hd h

/-- The refuting pair `(0, m)`: equal reports `0 mod m`, readouts `0` and `m mod d ≠ 0`. -/
theorem mod_not_descends (N m d : Nat) (hmN : m < N) (h : ¬ d ∣ m) :
    ¬ Descends (modRead N m) (modRead N d) := by
  apply not_descends_of_pair (modRead N m) (modRead N d) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hmN⟩
    ⟨m, hmN⟩
  · simp [modRead]
  · intro heq
    apply h
    simp [modRead] at heq
    exact Nat.dvd_of_mod_eq_zero heq.symm

theorem mod_descends_iff (N m d : Nat) (hN : 0 < N) (hm : m ∣ N) (hd : d ∣ N) :
    Descends (modRead N m) (modRead N d) ↔ d ∣ m := by
  constructor
  · intro h
    by_cases hdm : d ∣ m
    · exact hdm
    · exact absurd h (mod_not_descends N m d (lt_of_dvd_of_not_dvd hN hm hd hdm) hdm)
  · exact mod_descends_of_dvd N m d

/-- Without divisibility terms: for `0 < m`, the readout `x mod d` descends along the report
`x mod m` on `Fin N` iff `d ∣ m` or the report is injective (`N ≤ m`). Found from the first
run of the maps test, whose off-terms descents all had `m = N`. -/
theorem mod_descends_iff_general (N m d : Nat) :
    Descends (modRead N m) (modRead N d) ↔ d ∣ m ∨ N ≤ m := by
  constructor
  · intro h
    by_cases hdm : d ∣ m
    · exact Or.inl hdm
    · cases Nat.lt_or_ge m N with
      | inl hlt => exact absurd h (mod_not_descends N m d hlt hdm)
      | inr hge => exact Or.inr hge
  · intro h
    cases h with
    | inl hdm => exact mod_descends_of_dvd N m d hdm
    | inr hle =>
      intro x y hxy
      unfold modRead at *
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hle),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hle)] at hxy
      rw [hxy]

/-- Dropping the term `d ∣ N`: the report `x mod 4` on `Fin 4` is injective, so the
readout `x mod 3` descends although `3` does not divide `4`. -/
theorem mod_descends_without_dvd_N :
    Descends (modRead 4 4) (modRead 4 3) ∧ ¬ (3 ∣ 4) := by
  refine ⟨?_, by decide⟩
  intro x y hxy
  have hx := Nat.mod_eq_of_lt x.isLt
  have hy := Nat.mod_eq_of_lt y.isLt
  unfold modRead at *
  rw [hx, hy] at hxy
  rw [hxy]

/-- The cyclic presentation `(Z/N, step, mod d)` with one context. -/
abbrev cyc (N d : Nat) (hN : 0 < N) : Presentation.{0, 0, 0} Unit Nat where
  State := Fin N
  act := fun _ x => ⟨(x.val + 1) % N, Nat.mod_lt _ hN⟩
  observe := fun x => x.val % d

/-- Running `k` steps adds `k` modulo `N`. -/
theorem run_replicate (N d : Nat) (hN : 0 < N) (k : Nat) (x : Fin N) :
    (run (cyc N d hN) (List.replicate k ()) x).val = (x.val + k) % N := by
  induction k generalizing x with
  | zero =>
    show (run (cyc N d hN) [] x).val = (x.val + 0) % N
    rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
    rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show (run (cyc N d hN) (List.replicate k ()) ((cyc N d hN).act () x)).val = _
    rw [ih]
    show ((x.val + 1) % N + k) % N = (x.val + (k + 1)) % N
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

/-- The reduction `Z/N → Z/m`, a compression when `m ∣ N` and `d ∣ m`. -/
def reduction (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m) (hm : m ∣ N) (hdm : d ∣ m) :
    Compression (cyc N d hN) (cyc m d hm0) where
  map := fun x => ⟨x.val % m, Nat.mod_lt _ hm0⟩
  surjective := fun y =>
    ⟨⟨y.val, Nat.lt_of_lt_of_le y.isLt (Nat.le_of_dvd hN hm)⟩,
     Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩
  map_act := fun _ x => by
    apply Fin.ext
    show (x.val + 1) % N % m = (x.val % m + 1) % m
    rw [Nat.mod_mod_of_dvd _ hm, Nat.mod_add_mod]
  map_observe := fun x => by
    show x.val % m % d = x.val % d
    exact Nat.mod_mod_of_dvd _ hdm

/-- When `¬ d ∣ m` (and `m < N`), no carrier map is a compression: `m` steps return every
point of `Z/m` to itself but move `0` to `m` in `Z/N`, whose readout `m mod d` is not `0`. -/
theorem no_compression (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m) (hmN : m < N)
    (h : ¬ d ∣ m) (f : Compression (cyc N d hN) (cyc m d hm0)) : False := by
  have hrun := Compression.map_run f (List.replicate m ()) ⟨0, hN⟩
  have hP : run (cyc N d hN) (List.replicate m ()) ⟨0, hN⟩ = ⟨m, hmN⟩ := by
    apply Fin.ext
    rw [run_replicate]
    show (0 + m) % N = m
    rw [Nat.zero_add, Nat.mod_eq_of_lt hmN]
  have hQ : run (cyc m d hm0) (List.replicate m ()) (f.map ⟨0, hN⟩) = f.map ⟨0, hN⟩ := by
    apply Fin.ext
    rw [run_replicate]
    show ((f.map ⟨0, hN⟩).val + m) % m = (f.map ⟨0, hN⟩).val
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (f.map ⟨0, hN⟩).isLt]
  rw [hP, hQ] at hrun
  have h1 := f.map_observe ⟨m, hmN⟩
  have h0 := f.map_observe ⟨0, hN⟩
  rw [hrun] at h1
  have hm : m % d = 0 % d := h1.symm.trans h0
  apply h
  rw [Nat.zero_mod] at hm
  exact Nat.dvd_of_mod_eq_zero hm

theorem compression_exists_iff (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m) (hm : m ∣ N)
    (hd : d ∣ N) : Nonempty (Compression (cyc N d hN) (cyc m d hm0)) ↔ d ∣ m := by
  constructor
  · intro ⟨f⟩
    by_cases hdm : d ∣ m
    · exact hdm
    · exact (no_compression N m d hN hm0 (lt_of_dvd_of_not_dvd hN hm hd hdm) hdm f).elim
  · intro hdm
    exact ⟨reduction N m d hN hm0 hm hdm⟩

/-- Fixtures: `Z/12`, report mod 4. Readout mod 2 descends; readout mod 3 is refuted by
the pair `(0, 4)`. -/
theorem fixture_twelve_four_two : Descends (modRead 12 4) (modRead 12 2) :=
  mod_descends_of_dvd 12 4 2 ⟨2, rfl⟩

theorem fixture_twelve_four_three :
    modRead 12 4 ⟨0, by decide⟩ = modRead 12 4 ⟨4, by decide⟩ ∧
    modRead 12 3 ⟨0, by decide⟩ ≠ modRead 12 3 ⟨4, by decide⟩ ∧
    ¬ Descends (modRead 12 4) (modRead 12 3) :=
  ⟨by decide, by decide, mod_not_descends 12 4 3 (by decide) (by decide)⟩


/-! ### Existence off the terms (OWE-10201, run 004) -/

/-- `N` steps return every point of `Z/N` to itself, so a compression onto `Z/m` forces
`m ∣ N`: `f 0 + N ≡ f 0 (mod m)`. -/
theorem dvd_of_compression (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m)
    (f : Compression (cyc N d hN) (cyc m d hm0)) : m ∣ N := by
  have hrun := Compression.map_run f (List.replicate N ()) ⟨0, hN⟩
  have hP : run (cyc N d hN) (List.replicate N ()) ⟨0, hN⟩ = ⟨0, hN⟩ := by
    apply Fin.ext
    rw [run_replicate]
    show (0 + N) % N = 0
    rw [Nat.zero_add, Nat.mod_self]
  rw [hP] at hrun
  have hv := congrArg Fin.val hrun
  rw [run_replicate] at hv
  -- hv : (f 0).val = ((f 0).val + N) % m
  have hdiv := Nat.mod_add_div ((f.map ⟨0, hN⟩).val + N) m
  rw [← hv] at hdiv
  exact ⟨((f.map ⟨0, hN⟩).val + N) / m, (Nat.add_left_cancel hdiv).symm⟩

/-- Existence with no divisibility terms: for `0 < N` and `0 < m`, some compression of
`(Z/N, step, mod d)` onto `(Z/m, step, mod d)` exists iff `m ∣ N` and either `d ∣ m` or
`m = N` (the identity). Conjectured from run 002, whose off-terms compressions were all the
identity at `m = N`. -/
theorem compression_exists_iff_general (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m) :
    Nonempty (Compression (cyc N d hN) (cyc m d hm0)) ↔ m ∣ N ∧ (d ∣ m ∨ m = N) := by
  constructor
  · intro ⟨f⟩
    have hm := dvd_of_compression N m d hN hm0 f
    refine ⟨hm, ?_⟩
    by_cases hdm : d ∣ m
    · exact Or.inl hdm
    · cases Nat.lt_or_ge m N with
      | inl hlt => exact (no_compression N m d hN hm0 hlt hdm f).elim
      | inr hge => exact Or.inr (Nat.le_antisymm (Nat.le_of_dvd hN hm) hge)
  · intro ⟨hm, h⟩
    cases h with
    | inl hdm => exact ⟨reduction N m d hN hm0 hm hdm⟩
    | inr heq =>
      subst heq
      exact ⟨Compression.refl _⟩

/-- Fixtures from run 002: `Z/6 → Z/4` has no compression for any readout (`4 ∤ 6`), and
`Z/4 → Z/4` with readout `mod 3` has one, the identity, although `3 ∤ 4`. -/
theorem fixture_six_four_none (d : Nat) :
    ¬ Nonempty (Compression (cyc 6 d (by decide)) (cyc 4 d (by decide))) := by
  rw [compression_exists_iff_general]
  intro ⟨h, _⟩
  exact absurd h (by decide)

theorem fixture_four_four_three :
    Nonempty (Compression (cyc 4 3 (by decide)) (cyc 4 3 (by decide))) ∧ ¬ (3 ∣ 4) :=
  ⟨(compression_exists_iff_general 4 4 3 _ _).mpr ⟨Nat.dvd_refl 4, Or.inr rfl⟩, by decide⟩

end ZmodFamily

end OmegaCodex.ReadoutDescent
