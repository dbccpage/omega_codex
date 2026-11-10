/-!
# Representative calibration: completeness, sharpness and the minimum number of probes

Source: LGGR (local_green_global_red_lggr) at revision
`0b026fac77076df047bcc77f2dfd6533d9e91f11`, path
`papers/030_authority_firewall_and_verification_limits/lean4/Calibration.lean`
(`calibration_from_representatives`, `representatives_from_calibration`, `sharpness`,
`example_complete`, `example_sharpness`); PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, path
`papers/non_pfp/011_authority_firewall_and_verification_limits/lean4/Calibration.lean`
(a byte-identical mirror, checked with `diff`) and
`workflows/wf41_detector_adequacy_and_two_signal_admission/README.md` (the sentence
"finite calibration completeness"). This module is a Lean 4.33 core-only reconstruction,
not a copy: the legacy file is already core-only, but the definitions, the disjointness
notion and every proof here are written anew, and the minimum is added.

Layer: operational specification (calibration of a declared detector on declared
classes). It is not an authority claim, not a statement that the specification is
correct, and says nothing about detectors that are not class-constant. LGGR ships
an axiom report for paper 030 and the PFP mirror ships none, so the census of this module
is produced here on Lean 4.33 and nothing is inherited from either report.

Content. `calibration_complete` states: if spec and detector are constant on every
listed class and the probe list meets every class, agreement on the probes gives
agreement on every element of every class. `calibration_converse` states that agreement
on every listed element gives agreement on every probe that lies in some class.
`sharpness` states: for a class-constant spec and a listed class `miss` that no probe
meets and that every other listed class is apart from, the detector flipping spec exactly
on `miss` is class-constant, agrees with spec on all probes and differs from spec on an
element of `miss`. `valid_iff_meets` states that when distinct class values are apart
(`DistinctApart`, the legacy notion) and classes are nonempty, a probe list is valid
exactly when it meets every class. `meets_length` states that a probe list
meeting every class of a pairwise disjoint list has at least `classes.length` elements;
`heads_meets` and `heads_length` state that the list of class heads meets every class and
has exactly that length. `min_probes` combines them.

Minimum. Task: certify `det = spec` on every listed element, for every class-constant
`det` (a probe list `R` is valid when agreement on `R` forces agreement on every listed
element, for all class-constant `spec` and `det`). Comparison class: all probe lists
`R : List Nat`. Cost: `R.length`. For pairwise disjoint nonempty classes the minimum
cost is `classes.length`, attained by the list of class heads (`min_probes`).

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Classes are a declared finite listing `List (List Nat)` over `Nat`; they are not
  derived from any mechanism.
* Spec and detector are `Bool`-valued functions on `Nat`.
* Class-constancy of both spec and detector is assumed as a hypothesis, never checked
  against a mechanism.
* Two disjointness notions, each used only where it is needed. `sharpness` assumes only
  that every listed class other than `miss` is apart from `miss`; `valid_iff_meets`
  assumes `DistinctApart` (distinct class values are apart); the counting statements
  (`meets_length`, `min_probes`) assume position-wise disjointness `Disj`, which is
  `List.Pairwise` on the class list with the relation "no element of the first lies in
  the second", and `disj_apart` states that it gives `DistinctApart`. Nonempty classes
  are assumed for `valid_iff_meets` and the minimum.
* Decidable equality and membership on `Nat` lists, used by `flipOn` and by `decide`.

Restated. The legacy `disjointClasses` quantifies over class values `c1 != c2`; a list
with a repeated class such as `[[1], [1]]` satisfies it vacuously, yet one probe point
hits both entries, so "the minimum is the number of classes" is false under it.
The counting statements here therefore use `List.Pairwise`, which makes a repeated
nonempty class fail (`repeated_not_disjoint`). Sharpness does not need that: it is
stated under a hypothesis that the legacy notion gives, so it covers every case the
legacy `sharpness` covers. The legacy `example_complete` compares `zeroSpec` with itself
(an `x = x` statement); the fixture here uses a detector that is a different function
from the spec (`fixture_det_differs`). The legacy `carrier` list is not needed: the
conclusions are stated per listed class. The converse states the hypothesis it uses (each
probe lies in some class). The legacy file has no minimum; here it is added, with the
lower bound by induction on the class list.

Left out: classes that are not listed (elements outside every class are unconstrained,
`fixture_det_differs` shows a detector differing from the spec there), multi-valued
detectors, and any probabilistic or cost-weighted version of the minimum.

Negative fixtures. `overlap_flip_not_constant` decides that apartness is needed in
`sharpness` (two overlapping classes; flipping on one breaks constancy of the other);
`overlap_valid_not_meets` decides that it is needed in `valid_iff_meets` (for classes
`[[1, 2], [2]]` the probe list `[1]` is valid yet misses the class `[2]`);
`repeated_legacy_disjoint`, `repeated_not_disjoint` and `repeated_one_probe` decide the
repeated-class countermodel (the legacy disjointness holds, one probe meets both
entries, so the count of classes is not a lower bound); `nonconstant_det_fails` decides
that class-constancy of the detector is needed in `calibration_complete`;
`fixture_sharp` decides the sharpness example with one class missed.
-/

namespace WitnessedDifference.RepresentativeCalibration

/-- `f` takes one value on each listed class. -/
abbrev ClassConst (classes : List (List Nat)) (f : Nat → Bool) : Prop :=
  ∀ c, c ∈ classes → ∀ a, a ∈ c → ∀ b, b ∈ c → f a = f b

/-- The probe list `R` contains an element of every listed class. -/
abbrev Meets (classes : List (List Nat)) (R : List Nat) : Prop :=
  ∀ c, c ∈ classes → ∃ r, r ∈ R ∧ r ∈ c

/-- `f` and `g` agree on every element of `xs`. -/
abbrev AgreeOn (xs : List Nat) (f g : Nat → Bool) : Prop :=
  ∀ x, x ∈ xs → f x = g x

/-- No element of `c` lies in `d`. -/
abbrev Apart (c d : List Nat) : Prop := ∀ x, x ∈ c → x ∉ d

/-- Position-wise disjointness of the class list. -/
abbrev Disj (classes : List (List Nat)) : Prop := classes.Pairwise Apart

/-- Distinct class values are apart: the notion of the legacy `disjointClasses`. It is enough
for `valid_iff_meets`; it is not enough for the count (`repeated_one_probe`). -/
abbrev DistinctApart (classes : List (List Nat)) : Prop :=
  ∀ c, c ∈ classes → ∀ d, d ∈ classes → c ≠ d → Apart c d

/-- Flip `spec` exactly on the elements of `miss`. -/
def flipOn (miss : List Nat) (spec : Nat → Bool) (x : Nat) : Bool :=
  if x ∈ miss then !spec x else spec x

/-- `R` is a valid probe list: agreement on `R` forces agreement on every listed element,
for all class-constant spec and detector. -/
def Valid (classes : List (List Nat)) (R : List Nat) : Prop :=
  ∀ spec det : Nat → Bool, ClassConst classes spec → ClassConst classes det →
    AgreeOn R spec det → ∀ c, c ∈ classes → AgreeOn c spec det

/-- One representative per class: the head, or `0` for an empty class. -/
def heads : List (List Nat) → List Nat
  | [] => []
  | c :: cs => c.headD 0 :: heads cs

/-- Remove the first occurrence of `r` (the module's own `erase`, with elementary lemmas). -/
def del (r : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = r then xs else x :: del r xs

theorem mem_del (r s : Nat) (hne : s ≠ r) : ∀ R : List Nat, s ∈ R → s ∈ del r R
  | [], h => by cases h
  | x :: xs, h => by
    unfold del
    by_cases hx : x = r
    · rw [if_pos hx]
      rw [List.mem_cons] at h
      rcases h with h | h
      · exact absurd (h.trans hx) hne
      · exact h
    · rw [if_neg hx, List.mem_cons] at *
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (mem_del r s hne xs h)

theorem length_del (r : Nat) : ∀ R : List Nat, r ∈ R → (del r R).length + 1 = R.length
  | [], h => by cases h
  | x :: xs, h => by
    unfold del
    by_cases hx : x = r
    · rw [if_pos hx]
      rfl
    · rw [if_neg hx]
      have hr : r ∈ xs := by
        rw [List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm hx
        · exact h
      have := length_del r xs hr
      simp only [List.length_cons]
      omega

theorem calibration_complete (classes : List (List Nat)) (R : List Nat)
    (spec det : Nat → Bool) (hs : ClassConst classes spec) (hd : ClassConst classes det)
    (hm : Meets classes R) (ha : AgreeOn R spec det) :
    ∀ c, c ∈ classes → AgreeOn c spec det := by
  intro c hc x hx
  obtain ⟨r, hr, hrc⟩ := hm c hc
  rw [hs c hc x hx r hrc, hd c hc x hx r hrc]
  exact ha r hr

theorem calibration_converse (classes : List (List Nat)) (R : List Nat)
    (spec det : Nat → Bool)
    (hR : ∀ r, r ∈ R → ∃ c, c ∈ classes ∧ r ∈ c)
    (h : ∀ c, c ∈ classes → AgreeOn c spec det) : AgreeOn R spec det := by
  intro r hr
  obtain ⟨c, hc, hrc⟩ := hR r hr
  exact h c hc r hrc

theorem disj_apart : ∀ (classes : List (List Nat)), Disj classes → DistinctApart classes
  | [], _, _, hc, _, _, _ => by cases hc
  | e :: es, h, c, hc, d, hd, hne => by
    unfold Disj at h
    rw [List.pairwise_cons] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.mem_cons] at hc hd
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact absurd (hc.trans hd.symm) hne
    · rw [hc]
      exact h1 d hd
    · rw [hd]
      intro x hx hxe
      exact h1 c hc x hxe hx
    · exact disj_apart es h2 c hc d hd hne

theorem flip_const (classes : List (List Nat)) (spec : Nat → Bool) (miss : List Nat)
    (hs : ClassConst classes spec) (hap : ∀ c, c ∈ classes → c ≠ miss → Apart c miss)
    (hmiss : miss ∈ classes) :
    ClassConst classes (flipOn miss spec) := by
  intro c hc a ha b hb
  by_cases hcm : c = miss
  · rw [hcm] at ha hb
    have e := hs miss hmiss a ha b hb
    unfold flipOn
    rw [if_pos ha, if_pos hb, e]
  · have haO : a ∉ miss := hap c hc hcm a ha
    have hbO : b ∉ miss := hap c hc hcm b hb
    unfold flipOn
    rw [if_neg haO, if_neg hbO]
    exact hs c hc a ha b hb

theorem flip_agree (R miss : List Nat) (spec : Nat → Bool)
    (hmissed : ∀ r, r ∈ R → r ∉ miss) : AgreeOn R spec (flipOn miss spec) := by
  intro r hr
  unfold flipOn
  rw [if_neg (hmissed r hr)]

theorem flip_differs (miss : List Nat) (spec : Nat → Bool) (w : Nat) (hw : w ∈ miss) :
    spec w ≠ flipOn miss spec w := by
  intro h
  unfold flipOn at h
  rw [if_pos hw] at h
  cases hb : spec w <;> simp [hb] at h

theorem sharpness (classes : List (List Nat)) (R : List Nat) (spec : Nat → Bool)
    (miss : List Nat) (w : Nat) (hs : ClassConst classes spec)
    (hap : ∀ c, c ∈ classes → c ≠ miss → Apart c miss)
    (hmiss : miss ∈ classes) (hw : w ∈ miss) (hmissed : ∀ r, r ∈ R → r ∉ miss) :
    ClassConst classes (flipOn miss spec) ∧ AgreeOn R spec (flipOn miss spec) ∧
      spec w ≠ flipOn miss spec w :=
  ⟨flip_const classes spec miss hs hap hmiss, flip_agree R miss spec hmissed,
    flip_differs miss spec w hw⟩

theorem valid_of_meets (classes : List (List Nat)) (R : List Nat) (hm : Meets classes R) :
    Valid classes R :=
  fun spec det hs hd ha => calibration_complete classes R spec det hs hd hm ha

theorem meets_of_valid (classes : List (List Nat)) (R : List Nat) (hd : DistinctApart classes)
    (hne : ∀ c, c ∈ classes → c ≠ []) (hv : Valid classes R) : Meets classes R := by
  intro c hc
  by_cases h : ∃ r, r ∈ R ∧ r ∈ c
  · exact h
  · exfalso
    have hw : ∃ w, w ∈ c := by
      cases c with
      | nil => exact absurd rfl (hne [] hc)
      | cons w ws => exact ⟨w, by simp⟩
    obtain ⟨w, hwc⟩ := hw
    have hmissed : ∀ r, r ∈ R → r ∉ c := fun r hr hrc => h ⟨r, hr, hrc⟩
    have hconst : ClassConst classes (fun _ => false) := fun _ _ _ _ _ _ => rfl
    obtain ⟨hfc, hfa, hfd⟩ := sharpness classes R (fun _ => false) c w hconst
      (fun d hdc hdne => hd d hdc c hc hdne) hc hwc hmissed
    exact hfd (hv (fun _ => false) (flipOn c (fun _ => false)) hconst hfc hfa c hc w hwc)

theorem valid_iff_meets (classes : List (List Nat)) (R : List Nat) (hd : DistinctApart classes)
    (hne : ∀ c, c ∈ classes → c ≠ []) : Valid classes R ↔ Meets classes R :=
  ⟨meets_of_valid classes R hd hne, valid_of_meets classes R⟩

theorem meets_length : ∀ (classes : List (List Nat)) (R : List Nat), Disj classes →
    Meets classes R → classes.length ≤ R.length
  | [], R, _, _ => Nat.zero_le _
  | c :: cs, R, hd, hm => by
    unfold Disj at hd
    rw [List.pairwise_cons] at hd
    obtain ⟨h1, h2⟩ := hd
    obtain ⟨r, hr, hrc⟩ := hm c (by simp)
    have hm' : Meets cs (del r R) := by
      intro d hdc
      obtain ⟨s, hs, hsd⟩ := hm d (by simp [hdc])
      have hne : s ≠ r := fun e => h1 d hdc r hrc (by rw [← e]; exact hsd)
      exact ⟨s, mem_del r s hne R hs, hsd⟩
    have ih := meets_length cs (del r R) h2 hm'
    have hl := length_del r R hr
    simp only [List.length_cons]
    omega

theorem headD_mem (c : List Nat) (h : c ≠ []) : c.headD 0 ∈ c := by
  cases c with
  | nil => exact absurd rfl h
  | cons w ws => simp

theorem heads_length : ∀ classes : List (List Nat), (heads classes).length = classes.length
  | [] => rfl
  | c :: cs => by simp [heads, heads_length cs]

theorem heads_meets : ∀ classes : List (List Nat), (∀ c, c ∈ classes → c ≠ []) →
    Meets classes (heads classes)
  | [], _ => fun c hc => by cases hc
  | e :: es, hne => by
    intro c hc
    rw [List.mem_cons] at hc
    rcases hc with hc | hc
    · rw [hc]
      exact ⟨e.headD 0, by simp [heads], headD_mem e (hne e (by simp))⟩
    · obtain ⟨r, hr, hrc⟩ :=
        heads_meets es (fun d hd => hne d (by simp [hd])) c hc
      exact ⟨r, by simp [heads, hr], hrc⟩

theorem min_probes (classes : List (List Nat)) (hd : Disj classes)
    (hne : ∀ c, c ∈ classes → c ≠ []) :
    Valid classes (heads classes) ∧ (heads classes).length = classes.length ∧
      ∀ R, Valid classes R → classes.length ≤ R.length :=
  ⟨valid_of_meets classes _ (heads_meets classes hne), heads_length classes,
    fun R hv => meets_length classes R hd (meets_of_valid classes R (disj_apart classes hd) hne hv)⟩

/-! ### Countermodels -/

theorem overlap_flip_not_constant :
    ClassConst [[1, 2], [2, 3]] (fun _ => false) ∧ ([1, 2] : List Nat) ∈ [[1, 2], [2, 3]] ∧
      (1 : Nat) ∈ ([1, 2] : List Nat) ∧ (∀ r, r ∈ ([3] : List Nat) → r ∉ ([1, 2] : List Nat)) ∧
      ¬ ClassConst [[1, 2], [2, 3]] (flipOn [1, 2] (fun _ => false)) := by
  decide

theorem overlap_valid_not_meets : Valid [[1, 2], [2]] [1] ∧ ¬ Meets [[1, 2], [2]] [1] := by
  refine ⟨?_, by decide⟩
  intro spec det hs hd ha c hc x hx
  have es := hs [1, 2] (by decide) 1 (by decide) 2 (by decide)
  have ed := hd [1, 2] (by decide) 1 (by decide) 2 (by decide)
  have e1 := ha 1 (by decide)
  have hx12 : x = 1 ∨ x = 2 := by
    rw [List.mem_cons, List.mem_cons] at hc
    rcases hc with hc | hc | hc
    · rw [hc, List.mem_cons, List.mem_cons] at hx
      rcases hx with hx | hx | hx
      · exact Or.inl hx
      · exact Or.inr hx
      · cases hx
    · rw [hc, List.mem_cons] at hx
      rcases hx with hx | hx
      · exact Or.inr hx
      · cases hx
    · cases hc
  rcases hx12 with h | h
  · rw [h]
    exact e1
  · rw [h, ← es, ← ed]
    exact e1

theorem repeated_legacy_disjoint : DistinctApart [[1], [1]] := by decide

theorem repeated_not_disjoint : ¬ Disj [[1], [1]] := by decide

theorem repeated_one_probe :
    Meets [[1], [1]] [1] ∧ ([1] : List Nat).length < ([[1], [1]] : List (List Nat)).length := by
  decide

theorem nonconstant_det_fails :
    ClassConst [[0, 1]] (fun _ => false) ∧ Meets [[0, 1]] [0] ∧
      AgreeOn [0] (fun _ => false) (fun x => x == 1) ∧
      ¬ ClassConst [[0, 1]] (fun x => x == 1) ∧
      ¬ AgreeOn [0, 1] (fun _ => false) (fun x => x == 1) := by
  decide

/-! ### Fixtures -/

/-- Three classes. -/
def fxClasses : List (List Nat) := [[0], [1, 2], [3, 4]]

/-- Spec: true below 3. -/
def fxSpec (x : Nat) : Bool := decide (x < 3)

/-- A detector that is a different function: it also fires at 7, outside every class. -/
def fxDet (x : Nat) : Bool := x == 0 || x == 1 || x == 2 || x == 7

theorem fixture_det_differs : ¬ ∀ x, fxSpec x = fxDet x := by
  intro h
  have := h 7
  revert this
  decide

theorem fixture_hypotheses :
    Disj fxClasses ∧ ClassConst fxClasses fxSpec ∧ ClassConst fxClasses fxDet ∧
      Meets fxClasses [0, 1, 3] ∧ AgreeOn [0, 1, 3] fxSpec fxDet := by
  decide

theorem fixture_complete : ∀ c, c ∈ fxClasses → AgreeOn c fxSpec fxDet := by
  obtain ⟨_, hs, hd, hm, ha⟩ := fixture_hypotheses
  exact calibration_complete fxClasses [0, 1, 3] fxSpec fxDet hs hd hm ha

theorem fixture_sharp :
    ClassConst fxClasses (flipOn [3, 4] fxSpec) ∧ AgreeOn [0, 1] fxSpec (flipOn [3, 4] fxSpec) ∧
      fxSpec 3 ≠ flipOn [3, 4] fxSpec 3 ∧ ¬ Meets fxClasses [0, 1] := by
  obtain ⟨hdj, hs, _, _, _⟩ := fixture_hypotheses
  have h := sharpness fxClasses [0, 1] fxSpec [3, 4] 3 hs
    (fun c hc hne => disj_apart fxClasses hdj c hc [3, 4] (by decide) hne)
    (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2.1, h.2.2, by decide⟩

theorem fixture_min :
    (heads fxClasses).length = 3 ∧ Valid fxClasses (heads fxClasses) := by
  obtain ⟨hdj, _, _, _, _⟩ := fixture_hypotheses
  have h := min_probes fxClasses hdj (by decide)
  exact ⟨by rw [h.2.1]; rfl, h.1⟩

end WitnessedDifference.RepresentativeCalibration
