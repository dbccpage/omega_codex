/-!
# Observer-bundle coverage bound and blind-mode countermodels

Source: LGGR (github.com/dbccpage/local_green_global_red_lggr) at revision
`0b026fac77076df047bcc77f2dfd6533d9e91f11`, folder
`papers/019_observer_robust_control_of_obstruction_diagnostics`:
`lean4/ObserverRobustControlCore.lean` (`weightedNorm`, `BundleAdmissible`,
`coord_le_weightedNorm`, `observer_bounds_coordinate`), `lean4/JointDetectorAdequacy.lean`
(`JointlyAdequate`, `bundle_relative_non_tearing`, `bundle_non_tearing_unit_bound`,
`blind_transfer_admitted`, `adequate_bundle_rejects_transfer`,
`adequateBundle_is_jointly_adequate`, `blindBundle_unmonitored_coord2`, `worstPhi_ge_mem`,
`ceiling_bounds_each`, `excess_not_ceiling`, `empty_not_jointly_adequate`) and
`code/tests/test_coordinate_scope.py`
(`test_exact_one_edge_counterexample_to_raw_coordinate_bound`). The PFP mirror
`papers/non_pfp/008_observer_robust_control_of_obstruction_diagnostics` at
`8050c66900899771766f33e8f5fdd200b7dd9120` carries a `lean4` folder whose files are
identical to the LGGR ones (a recursive `diff` shows only the extra `lean-toolchain` file on
the LGGR side) and `observer_control.md` (Counterexample 4.2). This module is a Lean 4.33
core-only reconstruction, not a copy: coordinates are read with `l[k]?`, an observer is a
record without a name field, the ceiling uses a fold, the proofs are new.

Layer: structural obstruction (what a bundle of weighted observers can and cannot bound).
It is not an operational specification of a controller, not a performed witnessing, and not
a statement about any detector, system or institution.

Content, theorem by theorem.
* `coord_le_weightedNorm`: a coordinate with weight `w` and value `v` satisfies
  `w * |v| <= wnorm ws cs`. `observer_bounds_coordinate`: if
  `wnorm ws c' <= wnorm ws c + tol` then `w * |c'_k| <= wnorm ws c + tol`.
* `bundle_relative_non_tearing` (Proposition 4.3): under `JointlyAdequate bundle m` and
  `BundleAdmissible bundle c c'`, each `k < m` with `c'_k = v'` has an observer in the bundle
  and its weight `w > 0` on coordinate `k` (`o.weights[k]? = some w`) with
  `w * |v'| <= wnorm weights c + tol`.
  `bundle_non_tearing_unit_bound`: since `w >= 1`, `|v'| <= wnorm weights c + tol` itself.
  `transfer_rejected_on_excess` (legacy `transfer_detected_and_rejected`): an excess on one
  observer's coordinate rejects the bundle.
* Blind-mode countermodel: `blindBundle` (weights `[1,0,0]`, `[0,1,0]`, tolerance 0)
  gives `blind_transfer_admitted` (K : Nat): `[1,1,0] -> [0,0,K]` is admitted for every `K`;
  `blindBundle_unmonitored_coord2`; `adequateBundle` adds `[0,0,1]`:
  `adequateBundle_is_jointly_adequate` and `adequate_bundle_rejects_transfer` (every
  `K >= 1` is rejected). `blindBundle_bound_fails` states the coordinate bound fails for
  the blind bundle when `K >= 2`. `blindBundle_not_jointly_adequate` states the blind bundle is not
  jointly adequate on 3 coordinates, so the coverage hypothesis is needed.
* Ceiling lemmas: `worstPhi` is the maximum of the observers' norms;
  `worstPhi_ge_mem`, `max_bounds_each` (a maximum bounds each member; the legacy
  `ceiling_bounds_each` took a ceiling-admitted hypothesis whose admissibility part was
  unused, so it is restated from the ceiling alone), `excess_not_ceiling`,
  `empty_not_jointly_adequate`.
* Quotient versus raw (Counterexample 4.2): one edge, coboundary `d0 (p0, p1) = p1 - p0`
  (matrix `B = (-1, 1)`). `quotient_zero_for_every_t`: for every `t : Int` the cochain
  `t` has residual zero against the potential `(0, t)`; `raw_coordinate_of_every_t`: the raw
  weight-1 norm of `[t]` is `|t|`; `quotient_residual_bounds_no_raw_coordinate`: for every
  `M` there is a `t` with quotient residual zero and raw coordinate above `M`;
  `raw_bundle_rejects_shift`: the raw weight-1 observer rejects `0 -> [t]` for `t >= 1`.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Nat weights and Int cochains carried as lists; rational data would be scaled to Int, and
  no real-valued version is claimed.
* `wnorm_truncates_to_shorter_list`: `wnorm` stops at the end of the shorter of the weight
  list and the cochain (coordinates beyond the weights are not counted), stated as a
  fixture theorem.
* Raw weighted input norm, no quotient minimisation; `DecidableEq`-free statements apart
  from `decide` on named constants.
* Declared 3-coordinate bundle with zero tolerances for the blind-mode fixture.
* The one-edge incidence map `d0` and the potential `(0, t)` are supplied by hand.

Restated. The legacy `bundle_relative_non_tearing` quantified the weight `w` without tying
it to the observer's weight on coordinate `k`, so it only gave the unit bound; here the
conclusion carries `o.weights[k]? = some w`, which is the weighted estimate of
Proposition 4.3. The legacy `ceiling_bounds_each` is restated as `max_bounds_each`
(see above). The legacy `getCoord` is replaced by `l[k]?`; observers carry no name. The legacy
quotient-vs-raw claim is python-checked only (exact Fraction residual plus a float LP
illustration); here it is a statement over `Int` for all `t`, with the residual taken
against a hand-supplied potential (zero residual means exactness, the quotient seminorm of the
class is zero because a zero-residual potential exists). The residual minimisation itself
is not defined. Cochain values are `Int`, so the Fraction check is carried after
clearing denominators only.

Left out: the covered-transfer-and-drift prose of the source (documentation, not Lean),
any LP observer, floats, the legacy `totalNorm`, the unit-weight observer model of the
python controller, and the `SemiringTransport` dependency listed in the spec (not needed).

Negative fixtures: `blindBundle_not_jointly_adequate`, `blind_transfer_admitted` and
`blindBundle_bound_fails` show coverage is needed for the coordinate bound (coordinate 2
is not covered, the blind bundle admits the transfer, and the unit bound fails there for
`K >= 2`);
`wnorm_truncates_to_shorter_list` fixes the truncation admission;
`empty_not_jointly_adequate` shows an empty bundle covers nothing;
`quotient_residual_bounds_no_raw_coordinate` shows a zero quotient residual gives no raw
bound.

Minima and bounds. `bundle_relative_non_tearing`: TASK bound a coordinate of the image
cochain `c'`; COMPARISON CLASS all pairs `c, c'` of Int lists with an adequate bundle and a
bundle-admissible transition; COST MEASURE the weighted L1 norm of `c` plus the tolerance
of the chosen observer. No minimum is claimed. `max_bounds_each`: TASK bound
each observer norm of an image; COMPARISON CLASS all bundles and cochains; COST MEASURE the
maximum observer norm.
-/

namespace WitnessedDifference.ObserverCoverage

/-- Weighted L1 norm; it stops at the end of the shorter list (truncation admission). -/
def wnorm : List Nat → List Int → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, c :: cs => w * c.natAbs + wnorm ws cs

/-- An observer: coordinate weights and a resolution tolerance. -/
structure Observer where
  weights : List Nat
  tol : Nat

/-- A bundle is a list of observers. -/
abbrev Bundle := List Observer

/-- Descent law of one observer. -/
def ObsAdmissible (o : Observer) (c c' : List Int) : Prop :=
  wnorm o.weights c' ≤ wnorm o.weights c + o.tol

/-- Every observer of the bundle satisfies its descent law. -/
def BundleAdmissible (b : Bundle) (c c' : List Int) : Prop :=
  ∀ o, o ∈ b → ObsAdmissible o c c'

/-- Each coordinate below `m` has an observer with a positive weight on it. -/
def JointlyAdequate (b : Bundle) (m : Nat) : Prop :=
  ∀ k, k < m → ∃ o, o ∈ b ∧ ∃ w, o.weights[k]? = some w ∧ 0 < w

theorem coord_le_weightedNorm (k : Nat) (ws : List Nat) (cs : List Int) (w : Nat) (v : Int)
    (hw : ws[k]? = some w) (hc : cs[k]? = some v) :
    w * v.natAbs ≤ wnorm ws cs := by
  induction ws generalizing k cs with
  | nil => cases k <;> simp at hw
  | cons a ws ih =>
    cases cs with
    | nil => cases k <;> simp at hc
    | cons x cs =>
      cases k with
      | zero =>
        have h1 : a = w := by simpa using hw
        have h2 : x = v := by simpa using hc
        subst h1; subst h2
        show a * x.natAbs ≤ a * x.natAbs + wnorm ws cs
        omega
      | succ j =>
        have := ih j cs (by simpa using hw) (by simpa using hc)
        show w * v.natAbs ≤ a * x.natAbs + wnorm ws cs
        omega

theorem observer_bounds_coordinate (o : Observer) (c c' : List Int) (k : Nat) (w : Nat)
    (v : Int) (hadm : ObsAdmissible o c c') (hw : o.weights[k]? = some w)
    (hc : c'[k]? = some v) :
    w * v.natAbs ≤ wnorm o.weights c + o.tol := by
  have h := coord_le_weightedNorm k o.weights c' w v hw hc
  unfold ObsAdmissible at hadm
  omega

/-- Proposition 4.3 on raw weighted norms (no quotient minimisation). -/
theorem bundle_relative_non_tearing (b : Bundle) (m : Nat) (c c' : List Int)
    (hadeq : JointlyAdequate b m) (hadm : BundleAdmissible b c c') :
    ∀ k, k < m → ∀ v, c'[k]? = some v →
      ∃ o, o ∈ b ∧ ∃ w, o.weights[k]? = some w ∧ 0 < w ∧
        w * v.natAbs ≤ wnorm o.weights c + o.tol := by
  intro k hk v hv
  obtain ⟨o, ho, w, hw, hpos⟩ := hadeq k hk
  exact ⟨o, ho, w, hw, hpos, observer_bounds_coordinate o c c' k w v (hadm o ho) hw hv⟩

/-- Weight at least one bounds the coordinate itself. -/
theorem bundle_non_tearing_unit_bound (b : Bundle) (m : Nat) (c c' : List Int)
    (hadeq : JointlyAdequate b m) (hadm : BundleAdmissible b c c') :
    ∀ k, k < m → ∀ v, c'[k]? = some v →
      ∃ o, o ∈ b ∧ v.natAbs ≤ wnorm o.weights c + o.tol := by
  intro k hk v hv
  obtain ⟨o, ho, w, _, hpos, hb⟩ := bundle_relative_non_tearing b m c c' hadeq hadm k hk v hv
  have : 1 * v.natAbs ≤ w * v.natAbs := Nat.mul_le_mul_right _ hpos
  exact ⟨o, ho, by omega⟩

/-- An excess on one observer's coordinate rejects the transition. -/
theorem transfer_rejected_on_excess (b : Bundle) (o : Observer) (c c' : List Int) (k w : Nat)
    (v : Int) (ho : o ∈ b) (hw : o.weights[k]? = some w) (hc : c'[k]? = some v)
    (hex : wnorm o.weights c + o.tol < w * v.natAbs) : ¬ BundleAdmissible b c c' := by
  intro hadm
  have := observer_bounds_coordinate o c c' k w v (hadm o ho) hw hc
  omega

/-! ### Blind-mode countermodel -/

def O1 : Observer := ⟨[1, 0, 0], 0⟩
def O2 : Observer := ⟨[0, 1, 0], 0⟩
def O3 : Observer := ⟨[0, 0, 1], 0⟩

def blindBundle : Bundle := [O1, O2]
def adequateBundle : Bundle := [O1, O2, O3]

theorem blindBundle_unmonitored_coord2 : ∀ o, o ∈ blindBundle → o.weights[2]? = some 0 := by
  intro o ho
  cases ho with
  | head => rfl
  | tail _ h2 =>
    cases h2 with
    | head => rfl
    | tail _ h3 => cases h3

/-- The transfer to `[0,0,K]` is admitted for every `K`. -/
theorem blind_transfer_admitted (K : Nat) :
    BundleAdmissible blindBundle [1, 1, 0] [0, 0, (K : Int)] := by
  intro o ho
  cases ho with
  | head => dsimp only [ObsAdmissible, O1, wnorm]; omega
  | tail _ h2 =>
    cases h2 with
    | head => dsimp only [ObsAdmissible, O2, wnorm]; omega
    | tail _ h3 => cases h3

theorem adequateBundle_is_jointly_adequate : JointlyAdequate adequateBundle 3 := by
  intro k hk
  match k, hk with
  | 0, _ => exact ⟨O1, List.Mem.head _, 1, rfl, by decide⟩
  | 1, _ => exact ⟨O2, List.Mem.tail _ (List.Mem.head _), 1, rfl, by decide⟩
  | 2, _ => exact ⟨O3, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), 1, rfl, by decide⟩

/-- Adding the third observer rejects every `K >= 1`. -/
theorem adequate_bundle_rejects_transfer (K : Nat) (hK : 1 ≤ K) :
    ¬ BundleAdmissible adequateBundle [1, 1, 0] [0, 0, (K : Int)] := by
  intro hadm
  have h : ObsAdmissible O3 [1, 1, 0] [0, 0, (K : Int)] :=
    hadm O3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  dsimp only [ObsAdmissible, O3, wnorm] at h
  have h3 : (K : Int).natAbs = K := Int.natAbs_natCast K
  omega

/-- The coordinate bound fails for the blind bundle: no observer bounds `|K|` for `K >= 2`. -/
theorem blindBundle_bound_fails (K : Nat) (hK : 2 ≤ K) :
    ¬ ∃ o, o ∈ blindBundle ∧ (K : Int).natAbs ≤ wnorm o.weights [1, 1, 0] + o.tol := by
  intro ⟨o, ho, hb⟩
  have h3 : (K : Int).natAbs = K := Int.natAbs_natCast K
  cases ho with
  | head => dsimp only [O1, wnorm] at hb; omega
  | tail _ h2 =>
    cases h2 with
    | head => dsimp only [O2, wnorm] at hb; omega
    | tail _ h3 => cases h3

/-- The blind bundle is not jointly adequate on 3 coordinates. -/
theorem blindBundle_not_jointly_adequate : ¬ JointlyAdequate blindBundle 3 := by
  intro h
  obtain ⟨o, ho, w, hw, hpos⟩ := h 2 (by decide)
  have := blindBundle_unmonitored_coord2 o ho
  rw [this] at hw
  have hw0 : (0 : Nat) = w := Option.some.inj hw
  omega

/-- Truncation admission: weights beyond the cochain, and cochain beyond the weights,
count for nothing. -/
theorem wnorm_truncates_to_shorter_list :
    wnorm [1, 5] [3] = 3 ∧ wnorm [2] [1, 7, 9] = 2 := by decide

/-! ### Ceiling lemmas -/

/-- Worst observer norm over a bundle. -/
def worstPhi : Bundle → List Int → Nat
  | [], _ => 0
  | o :: os, c => max (wnorm o.weights c) (worstPhi os c)

/-- Bundle-admissible with every observer norm of the image at most `M`. -/
def CeilingAdmitted (b : Bundle) (c c' : List Int) (M : Nat) : Prop :=
  BundleAdmissible b c c' ∧ worstPhi b c' ≤ M

theorem worstPhi_ge_mem (b : Bundle) (c : List Int) (o : Observer) (h : o ∈ b) :
    wnorm o.weights c ≤ worstPhi b c := by
  induction b with
  | nil => cases h
  | cons a rest ih =>
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- A maximum bounds each member: this uses only the ceiling conjunct, not admissibility. -/
theorem max_bounds_each (b : Bundle) (c' : List Int) (M : Nat) (o : Observer)
    (hc : worstPhi b c' ≤ M) (ho : o ∈ b) : wnorm o.weights c' ≤ M :=
  Nat.le_trans (worstPhi_ge_mem b c' o ho) hc

theorem excess_not_ceiling (b : Bundle) (c c' : List Int) (M : Nat) (o : Observer)
    (ho : o ∈ b) (hex : M < wnorm o.weights c') : ¬ CeilingAdmitted b c c' M := by
  intro hc
  have := max_bounds_each b c' M o hc.2 ho
  omega

theorem empty_not_jointly_adequate (m : Nat) (hm : 0 < m) : ¬ JointlyAdequate [] m := by
  intro h
  obtain ⟨o, ho, _⟩ := h 0 hm
  cases ho

/-! ### Quotient versus raw: one edge -/

/-- One-edge coboundary, `B = (-1, 1)`. -/
def d0 (p : Int × Int) : Int := p.2 - p.1

/-- Residual of the cochain `c` against the potential `p`. -/
def resid (c : Int) (p : Int × Int) : Nat := (c - d0 p).natAbs

/-- The raw weight-1 observer. -/
def rawObs : Observer := ⟨[1], 0⟩

theorem quotient_zero_for_every_t (t : Int) : resid t (0, t) = 0 := by
  unfold resid d0
  show (t - (t - 0)).natAbs = 0
  omega

theorem raw_coordinate_of_every_t (t : Int) : wnorm rawObs.weights [t] = t.natAbs := by
  show 1 * t.natAbs + 0 = t.natAbs
  omega

/-- A zero quotient residual gives no raw coordinate bound, however large the bound. -/
theorem quotient_residual_bounds_no_raw_coordinate (M : Nat) :
    ∃ t : Int, resid t (0, t) = 0 ∧ M < wnorm rawObs.weights [t] := by
  refine ⟨(M : Int) + 1, quotient_zero_for_every_t _, ?_⟩
  rw [raw_coordinate_of_every_t]
  omega

/-- The raw observer rejects the shift from `0` to `[t]` for `t >= 1`. -/
theorem raw_bundle_rejects_shift (t : Int) (ht : 1 ≤ t) :
    ¬ BundleAdmissible [rawObs] [0] [t] := by
  intro hadm
  have h : ObsAdmissible rawObs [0] [t] := hadm rawObs (List.Mem.head _)
  have h2 : 1 * t.natAbs + 0 ≤ 1 * (0 : Int).natAbs + 0 + 0 := h
  omega

end WitnessedDifference.ObserverCoverage
