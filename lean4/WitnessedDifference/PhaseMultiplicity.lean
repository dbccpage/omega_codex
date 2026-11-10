import WitnessedDifference.GaussianIntQuantumReadout

/-!
# Reversal-invariant readouts separate at most `N / 2 + 1` values

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b.
* `research/qm_bridge/lean/ResearchQmBridge/Multiplicity.lean`: `readout_factors`,
  `multiplicity_bound`, `nodup_le`, `rep_separates`, `realizable_iff`, `signs_iff`,
  `three_needs_four`, `finite_order_suffices`.
* `research/qm_bridge/lean/ResearchQmBridge/Gauss.lean`: `sign_pair`, `mu4_triple`,
  `mu4_readout_invariant`, `mu4_readout_values`.
This module is a Lean 4.33 core reconstruction. Its only import is
`WitnessedDifference.GaussianIntQuantumReadout`, used for the Gaussian-integer witnesses
(`gone`, `gi`, `gadd`, `gmul`, `gnorm`) in the last section; sections 1 to 3 use `Nat`,
`Int` and `List` only.

Layer: formal distinction (a finite counting statement about integer-valued functions on
an index set with a reversal). It is not a physical statement, not a statement about
amplitudes, and not progress on any amplitude or quantum bridge. This is a standalone
node: the bound is a count of orbits of an involution and nothing more.

Task, comparison class, cost measure. The task is to give every one of `k` chosen indices
a different readout value. The comparison class is all integer readouts `r : Nat → Int`
that are reversal-invariant on the indices below `N` (`Invariant N r`), together with all
lists of `k` indices below `N`. The cost measure is the order `N` (equivalently the number
`k` of separated values). Results: no invariant readout separates more than `N / 2 + 1`
indices (`multiplicity_bound`); for `N ≥ 1`, some invariant readout separates
`k` indices of order `N` exactly when `2 * k - 2 ≤ N` (`realizable_iff`), so the least
order for `k ≥ 2` separated values is `2 * k - 2`. The bound is sharp: the readout `rep`
(the orbit representative) attains it.

Why the bound holds. `neg N` is an involution on the indices below `N` (`neg_neg`,
`neg_lt`). Its orbits are the pairs `{j, N - j}` and the fixed points `0` and, for even
`N`, `N / 2`. `orbit_count` states in one place that, for `N ≥ 1`, the representative
`rep N j` always lies in `0, …, N / 2`, attains each of these values, and has as its
fibres exactly the reversal orbits; so there are exactly `N / 2 + 1` orbits. An invariant
readout is constant on each orbit (`readout_factors`), so distinct readout values need
distinct orbits, and a pigeonhole on `N / 2 + 1` slots (`distinct_below_card`) bounds the
count.

Instances: order `2` carries exactly two separated values (`signs_iff`); three separated
values need order at least `4` (`three_needs_four`); every `k` is realized at some finite
order, namely `2 * k + 1` (`finite_order_suffices`). The Gaussian-integer witnesses
(`sign_pair`, `mu4_triple`, `mu4_readout_invariant`, `mu4_readout_values`,
`mu4_realizes_three`) show the order-`4` case with the readout `4, 2, 0` on `j = 0, 1, 2`.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* chosen carrier: the cyclic order is `Nat` indices `j < N` with reversal
  `j ↦ (N - j) % N`; no group structure is used, only this involution.
* chosen readout class: integer-valued, `Invariant N r` required on indices below `N`
  only (values at indices `≥ N` are unconstrained and unused).
* chosen cost measure: the order `N`, or the number `k` of separated values.
* chosen witness pairs for the Gaussian-integer section: `(1, 1)`, `(1, i)`, `(1, -1)`
  with readout `gnorm (a + b)`; they are supplied, not derived.

Restated against the legacy source: (a) `readout_factors` is stated for indices below `N`
exactly as in the source; (b) `three_needs_four` is stated as `Realizable N 3 ↔ 4 ≤ N`
for every `N`, which is stronger than the source's three instances `N = 2, 3, 4`;
(c) the orbit statements `neg_neg`, `rep_eq_iff` and `orbit_count` are added so that the
"count of orbits" reading is a theorem and not a remark; (c') `realizable_iff` and
`signs_iff` drop the source's hypothesis `1 ≤ k` (both hold at `k = 0`), and
`three_needs_four` drops `0 < N` (it holds at `N = 0`); `0 < N` stays in `realizable_iff`,
where it is needed at `k = 1`; (d) the Gaussian-integer witnesses reuse
`GaussianInt` from the existing module instead of the source's own `GI`, and
`mu4_realizes_three` ties them to `Realizable 4 3`; (e) the source's `Gauss.lean`
polarization and fiber lemmas are not carried here.

Provenance. About a quarter of the code lines equal a line of the source (reviewer's count:
26 percent). The following follow the legacy text closely: the definitions `neg`, `rep`,
`Invariant`, `Separates`, `Realizable` (same names and bodies); the statements `rep_le`,
`rep_eq_self`, `rep_invariant`, `readout_factors`, `rep_separates`, `multiplicity_bound`,
`realizable_iff`, `finite_order_suffices`; the one-line proofs of `rep_le` and `rep_eq_self`;
the proof of `realizable_iff`, which is the legacy argument with its index list renamed, and
the forward half of `three_needs_four`, which reuses it; and the `decide` checks `sign_pair`,
`mu4_triple`, `mu4_readout_invariant`, `mu4_readout_values`. Restructured proofs: the
pigeonhole `distinct_below_card` inducts on the list and shifts entries down past the head
instead of filtering by the top value; `multiplicity_bound` factors the readout through `rep`
with `List.map_map` and `List.pairwise_map`; `rep_separates` uses an ascending index list
`idx` where the source uses a descending one. New here (not in the source):
`neg_cases`, `neg_neg`, `neg_lt`, `rep_cases`, `rep_eq_iff`, `orbit_count`,
`order_four_boundary`, `invariance_needed`, `index_bound_needed`, `mu4_realizes_three`, the
`Decidable` instances, and the all-`N` form of `three_needs_four`.

Left out: that the real part of a primitive `N`-th root of unity is injective on orbit
representatives for every `N` (a fact about the cosine; only `N = 4` is carried, over
`ℤ[i]`); any reading of the readout as a physical measurement; the `Gauss.lean` lemmas
`polarization`, `separates_iff_cross`, `fiber_necessary`.

Negative fixtures, decided: `invariance_needed` (the identity readout on indices below `4`
is not invariant and separates `4 > 4 / 2 + 1` indices); `index_bound_needed` (at `N = 2`
the identity readout is invariant and separates the three indices `0, 1, 2`, but `2` is
not below `2`); `realizable_iff` at `N = 4`, `k = 4` and `three_needs_four` at
`N = 3` state that one value too many is refused.
-/

namespace WitnessedDifference.PhaseMultiplicity

/-! ## 1. The reversal involution, its orbit representative, and the orbit count -/

/-- Reversal on the indices of the order-`N` cyclic set. -/
def neg (N j : Nat) : Nat := (N - j) % N

/-- The orbit representative of `j` under reversal. -/
def rep (N j : Nat) : Nat := min j (N - j)

/-- A readout is invariant when it is constant on reversal pairs below `N`. -/
def Invariant (N : Nat) (r : Nat → Int) : Prop := ∀ j, j < N → r (neg N j) = r j

/-- `ps` is a list of indices below `N` on which `r` takes pairwise distinct values. -/
def Separates (N : Nat) (r : Nat → Int) (ps : List Nat) : Prop :=
  (∀ j ∈ ps, j < N) ∧ (ps.map r).Nodup

instance (N : Nat) (r : Nat → Int) : Decidable (Invariant N r) :=
  inferInstanceAs (Decidable (∀ j, j < N → r (neg N j) = r j))

instance (N : Nat) (r : Nat → Int) (ps : List Nat) : Decidable (Separates N r ps) :=
  inferInstanceAs (Decidable ((∀ j ∈ ps, j < N) ∧ (ps.map r).Nodup))

/-- Some invariant readout separates `k` indices of the order-`N` set. -/
def Realizable (N k : Nat) : Prop :=
  ∃ r : Nat → Int, Invariant N r ∧ ∃ ps : List Nat, ps.length = k ∧ Separates N r ps

theorem neg_lt {N j : Nat} (h : 0 < N) : neg N j < N := by
  unfold neg; exact Nat.mod_lt _ h

/-- Reversal fixes `0` and sends a positive index `j` to `N - j`. -/
theorem neg_cases {N j : Nat} (h : j < N) :
    (j = 0 ∧ neg N j = 0) ∨ (0 < j ∧ neg N j = N - j) := by
  unfold neg
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · exact Or.inl ⟨rfl, by simp⟩
  · exact Or.inr ⟨hp, Nat.mod_eq_of_lt (by omega)⟩

/-- Reversal is an involution on the indices below `N`. -/
theorem neg_neg {N j : Nat} (h : j < N) : neg N (neg N j) = j := by
  rcases neg_cases h with ⟨hz, hn⟩ | ⟨hp, hn⟩
  · rw [hn, ← hz]; exact hn.trans hz.symm
  · rw [hn]
    rcases neg_cases (N := N) (j := N - j) (by omega) with ⟨h2, _⟩ | ⟨_, h3⟩
    · omega
    · omega

theorem rep_le {N j : Nat} (h : j < N) : rep N j ≤ N / 2 := by
  unfold rep; omega

theorem rep_eq_self {N j : Nat} (h : 2 * j ≤ N) : rep N j = j := by
  unfold rep; omega

/-- The representative of `j` is `j` itself or its reversal. -/
theorem rep_cases {N j : Nat} (h : j < N) : rep N j = j ∨ rep N j = neg N j := by
  unfold rep
  rcases neg_cases h with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rw [hn] <;> omega

/-- `rep` identifies exactly the reversal orbits. -/
theorem rep_eq_iff {N j j' : Nat} (hj : j < N) (hj' : j' < N) :
    rep N j = rep N j' ↔ j' = j ∨ j' = neg N j := by
  unfold rep
  rcases neg_cases hj with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rw [hn] <;> constructor <;> intro h <;> omega

/-- The orbit count in one statement. For `N ≥ 1`: the representative lies in
`0, …, N / 2`; each of these values is attained; and two indices have the same
representative exactly when they lie in one reversal orbit. Hence there are exactly
`N / 2 + 1` orbits. -/
theorem orbit_count {N : Nat} (hN : 0 < N) :
    (∀ j, j < N → rep N j ≤ N / 2) ∧
    (∀ m, m ≤ N / 2 → ∃ j, j < N ∧ rep N j = m) ∧
    (∀ j j', j < N → j' < N → (rep N j = rep N j' ↔ j' = j ∨ j' = neg N j)) :=
  ⟨fun _ hj => rep_le hj,
   fun m hm => ⟨m, by omega, rep_eq_self (by omega)⟩,
   fun _ _ hj hj' => rep_eq_iff hj hj'⟩

/-- The representative readout is invariant (orbit-mates share a representative). -/
theorem rep_invariant (N : Nat) : Invariant N (fun j => (rep N j : Int)) := by
  intro j hj
  have hl : neg N j < N := by
    rcases neg_cases hj with ⟨_, hn⟩ | ⟨_, hn⟩ <;> omega
  have := (rep_eq_iff hl hj).mpr (Or.inr (neg_neg hj).symm)
  exact congrArg (fun m : Nat => (m : Int)) this

/-- An invariant readout is a function of the orbit representative. -/
theorem readout_factors {N : Nat} {r : Nat → Int} (hr : Invariant N r) {j : Nat}
    (hj : j < N) : r (rep N j) = r j := by
  rcases rep_cases hj with h | h
  · rw [h]
  · rw [h]; exact hr j hj

/-! ## 2. A pigeonhole on lists of naturals, and an index list -/

/-- A duplicate-free list of naturals below `m` has at most `m` entries. Proof by
induction on the list: the head `a` is below `m`, and the tail avoids `a`, so closing the
gap at `a` (shifting every larger entry down by one) maps the tail injectively into the
naturals below `m - 1`. -/
theorem distinct_below_card : ∀ (l : List Nat) (m : Nat),
    l.Nodup → (∀ x ∈ l, x < m) → l.length ≤ m
  | [], _, _, _ => Nat.zero_le _
  | a :: t, m, hn, hl => by
    obtain ⟨hat, htn⟩ := List.pairwise_cons.mp hn
    have ham : a < m := hl a (List.mem_cons_self ..)
    have hmap : (t.map (fun x => x - min 1 (x - a))).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy hne => by
        have h1 := hat x hx
        have h2 := hat y hy
        omega) htn)
    have h := distinct_below_card _ (m - 1) hmap (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      have h1 := hat x hx
      have h2 := hl x (List.mem_cons_of_mem a hx)
      omega)
    rw [List.length_map] at h
    rw [List.length_cons]
    omega

/-- The indices `s, s + 1, …, s + n - 1`. -/
def idx : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => s :: idx n (s + 1)

theorem mem_idx : ∀ (n s x : Nat), x ∈ idx n s → s ≤ x ∧ x < s + n
  | 0, _, _, h => absurd h (List.not_mem_nil)
  | n + 1, s, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Nat.le_refl _, by omega⟩
    · have := mem_idx n (s + 1) x h
      exact ⟨by omega, by omega⟩

theorem length_idx : ∀ (n s : Nat), (idx n s).length = n
  | 0, _ => rfl
  | n + 1, s => by rw [idx, List.length_cons, length_idx n]

/-- The index list is strictly increasing, hence has no repeats. -/
theorem idx_pairwise : ∀ (n s : Nat), (idx n s).Pairwise (fun a b => a < b)
  | 0, _ => List.Pairwise.nil
  | n + 1, s => by
    rw [idx]
    exact List.pairwise_cons.mpr
      ⟨fun b hb => by have := mem_idx n (s + 1) b hb; omega, idx_pairwise n (s + 1)⟩

/-! ## 3. The bound, its tightness, and the instances -/

/-- Necessity: indices below `N` with pairwise distinct values of a reversal-invariant
readout number at most `N / 2 + 1`, the number of reversal orbits. -/
theorem multiplicity_bound {N : Nat} {r : Nat → Int} (hr : Invariant N r) {ps : List Nat}
    (hs : Separates N r ps) : ps.length ≤ N / 2 + 1 := by
  obtain ⟨hlt, hd⟩ := hs
  have hfac : ps.map r = (ps.map (rep N)).map r := by
    rw [List.map_map]
    exact List.map_congr_left (fun j hj => (readout_factors hr (hlt j hj)).symm)
  rw [hfac] at hd
  have h := distinct_below_card _ (N / 2 + 1) ((List.pairwise_map.mp hd).imp (fun h e => h (congrArg r e))) (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact Nat.lt_succ_of_le (rep_le (hlt j hj)))
  rwa [List.length_map] at h

/-- Sufficiency: when `k ≤ N / 2 + 1`, the representative readout separates the indices
`0, …, k - 1`. The hypothesis `0 < N` is needed: at `N = 0`, `k = 1` no index is below `N`. -/
theorem rep_separates {N k : Nat} (hN : 0 < N) (hk : k ≤ N / 2 + 1) :
    Separates N (fun j => (rep N j : Int)) (idx k 0) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have := mem_idx k 0 j hj; omega
  · refine List.pairwise_map.mpr
      (List.Pairwise.imp_of_mem (fun {x y} hx hy hlt hxy => ?_) (idx_pairwise k 0))
    have hx' := mem_idx k 0 x hx
    have hy' := mem_idx k 0 y hy
    have e1 := rep_eq_self (N := N) (j := x) (by omega)
    have e2 := rep_eq_self (N := N) (j := y) (by omega)
    have : rep N x = rep N y := Int.ofNat.inj hxy
    omega

/-- For `N ≥ 1`, some invariant readout separates `k` indices of order `N` exactly when
`2 * k - 2 ≤ N`. -/
theorem realizable_iff {N k : Nat} (hN : 0 < N) : Realizable N k ↔ 2 * k - 2 ≤ N := by
  constructor
  · rintro ⟨r, hr, ps, hlen, hs⟩
    have := multiplicity_bound hr hs
    omega
  · intro h
    exact ⟨_, rep_invariant N, idx k 0, length_idx k 0, rep_separates hN (by omega)⟩

/-- Order `2` carries exactly two separated values. -/
theorem signs_iff {k : Nat} : Realizable 2 k ↔ k ≤ 2 :=
  (realizable_iff (by decide)).trans ⟨fun h => by omega, fun h => by omega⟩

/-- Three separated values need order at least `4`, and order `4` suffices. -/
theorem three_needs_four {N : Nat} : Realizable N 3 ↔ 4 ≤ N := by
  constructor
  · rintro ⟨r, hr, ps, hlen, hs⟩
    have := multiplicity_bound hr hs
    omega
  · intro h
    exact (realizable_iff (by omega)).mpr (by omega)

/-- Every finite multiplicity is realized at some finite order, namely `2 * k + 1`. -/
theorem finite_order_suffices (k : Nat) : ∃ N, 0 < N ∧ Realizable N k :=
  ⟨2 * k + 1, by omega, (realizable_iff (by omega)).mpr (by omega)⟩

/-! ## 4. Negative fixtures -/

/-- Invariance is needed: the identity readout is not invariant at `N = 4` and separates
four indices, more than `4 / 2 + 1 = 3`. -/
theorem invariance_needed :
    ¬ Invariant 4 (fun j => (j : Int)) ∧
      Separates 4 (fun j => (j : Int)) [0, 1, 2, 3] ∧ ¬ ([0, 1, 2, 3].length ≤ 4 / 2 + 1) := by
  decide

/-- The bound on indices is needed: at `N = 2` the identity readout is invariant and
takes three distinct values on `0, 1, 2`, but `2` is not an index below `2`. -/
theorem index_bound_needed :
    Invariant 2 (fun j : Nat => (j : Int)) ∧
      ((([0, 1, 2] : List Nat).map (fun j : Nat => (j : Int))).Nodup) ∧
      ¬ (∀ j ∈ ([0, 1, 2] : List Nat), j < 2) ∧ ¬ ([0, 1, 2].length ≤ 2 / 2 + 1) := by
  decide

/-- Sharpness at order `4`: three values are separated, four are not. -/
theorem order_four_boundary : Realizable 4 3 ∧ ¬ Realizable 4 4 := by
  refine ⟨?_, ?_⟩
  · exact (realizable_iff (by decide)).mpr (by decide)
  · rw [realizable_iff (by decide)]; decide

/-! ## 5. Gaussian-integer witnesses at order 4 -/

open WitnessedDifference.GaussianIntQuantumReadout

/-- The two sector moduli of an amplitude pair. -/
def weights (p : GaussianInt × GaussianInt) : Int × Int := (gnorm p.1, gnorm p.2)

/-- The modulus of the sum of the two amplitudes. -/
def mix (p : GaussianInt × GaussianInt) : Int := gnorm (gadd p.1 p.2)

/-- Powers of `i`: the four units of `ℤ[i]`. -/
def ipow : Nat → GaussianInt
  | 0 => gone
  | j + 1 => gmul gi (ipow j)

/-- The readout of the pair `(1, i ^ j)`. -/
def mu4Readout (j : Nat) : Int := mix (gone, ipow j)

/-- Two pairs with equal weights and readouts `4` and `0`. -/
theorem sign_pair :
    weights (gone, gone) = weights (gone, gneg gone) ∧ mix (gone, gone) = 4 ∧
      mix (gone, gneg gone) = 0 := by
  decide

/-- Three pairs with equal weights and readouts `4`, `2`, `0`. -/
theorem mu4_triple :
    weights (gone, gone) = weights (gone, gi) ∧ weights (gone, gi) = weights (gone, gneg gone) ∧
      mix (gone, gone) = 4 ∧ mix (gone, gi) = 2 ∧ mix (gone, gneg gone) = 0 := by
  decide

/-- The readout `j ↦ mix (1, i ^ j)` is reversal-invariant at order `4`. -/
theorem mu4_readout_invariant : Invariant 4 mu4Readout := by
  decide

/-- Its values on `j = 0, 1, 2` are `4, 2, 0`. -/
theorem mu4_readout_values : (List.range 3).map mu4Readout = [4, 2, 0] := by
  decide

/-- The Gaussian-integer readout is an explicit witness of `Realizable 4 3`. -/
theorem mu4_realizes_three : Realizable 4 3 :=
  ⟨mu4Readout, mu4_readout_invariant, [0, 1, 2], rfl,
    by decide, by rw [show [0, 1, 2].map mu4Readout = [4, 2, 0] from mu4_readout_values]; decide⟩

end WitnessedDifference.PhaseMultiplicity
