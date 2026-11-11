import WitnessedDifference.WdpBatch2

/-!
# Mod-m torsion pairing certificates on finite integer incidence tables

Sources (Omega Codex files, and one legacy statement of the certificate shape):
- `lean4/WitnessedDifference/WdpBatch2.lean`, section 3 (`SimplicialAndTorsion`): the tables
  `rp2Delta1Table` (10 x 15, the coboundary `δ¹` of the 6-vertex triangulation of `RP²`) and
  `rp2DoubleRightInvTable` (15 x 10, with `δ¹ * R = 2 I₁₀`), the helper `matEntry`, and the
  theorems `rp2_column_sum_even`, `rp2_delta1_double_right_inverse` and
  `rp2_single_triangle_not_integer_coboundary`. Both tables are imported, not copied.
- `lean4/WitnessedDifference/GuardedChainTransport.lean`:
  `Cochain.nonzero_pairing_not_boundary` (a closed integer cochain with nonzero value on `z`
  shows `z` is not a boundary), the exact (modulus `0`) case of the statement here with the
  roles of chain and cochain exchanged. Cited, not imported.
- `scripts/check_cycle_balance_phi1.py`, function `verify_cocycle_witness` (a row `u` with
  `u d2 = 0 (mod M)` and `u . z ≠ 0 (mod M)`, modulus `M = 0` for a free row and `M > 1` for a
  torsion row); there the torsion case was checked in Python only.
- `research/integration/legacy_2026-11-10/WAVEB_REPORT.md`, section 8 item 2 and the
  sections on `WdpBatch2` and on the cycle-balance script. The mode Z certificate of that
  report traces back to PFP (proposal_fidelity_protocol_pfp) at revision
  `8050c66900899771766f33e8f5fdd200b7dd9120`, path
  `workflows/tasks/certified_challenges/c019_h2_obstruction_extension/CHALLENGE.md`
  (read in full; section 3, mode Z: a modulus `m ≥ 2` and an integer chain `Z` with
  `∂₂Z ≡ 0 (mod m)` and `⟨B, Z⟩ ≢ 0 (mod m)`, with the one-line reason
  `⟨B, Z⟩ = ⟨A, ∂₂Z⟩ ≡ 0`). Only that certificate statement is carried; the challenge itself
  (solvers, budgets, arms, the `Φ₂` duality of mode Q) is not.

Layer: structural obstruction. A certificate is a finite integer chain and a modulus; the
obstruction is a divisibility count. It is not an algorithm that finds certificates.

Content. An incidence table is `D : Nat → Nat → Int`, read on rows `t < r` (upper cells) and
columns `e < c` (lower cells). The coboundary of an integer cochain `h` on columns is
`coboundary c D h t = Σ_{e<c} D t e * h e`; the boundary of an integer chain `u` on rows is
`boundary r D u e = Σ_{t<r} u t * D t e`; `pairing r u g = Σ_{t<r} u t * g t`.
`pairing_coboundary_eq` is the adjoint identity `⟨u, δh⟩ = ⟨∂u, h⟩`.
`not_int_coboundary_of_mod_certificate`: for every table, every modulus `m : Int`, every chain
`u` and every cochain `g`, if `boundary r D u e % m = 0` for every column `e < c` and
`pairing r u g % m ≠ 0`, then `g` is not `δ h` (on the rows `t < r`) for any integer cochain
`h`. Because `x % 0 = x` in Lean, `m = 0` is the exact certificate
(`not_int_coboundary_of_exact_certificate`); for `m = 1` (and `m = -1`) the pairing hypothesis
never holds, so the legacy restriction `m ≥ 2` is not needed for soundness. `pairing_mod_invariant` states that under the
boundary condition the residue of the pairing mod `m` does not change when a coboundary is
added, so it is a function of the class of `g` in the cokernel of `δ`. The transposed form
(`not_int_boundary_of_mod_certificate`): a cochain `f` on columns with `δ f ≡ 0 (mod m)` on
every row and `Σ_e f e * z e ≢ 0 (mod m)` shows that `z` is not an integer boundary.

`RP²` instance, on `rp2D = matEntry rp2Delta1Table` from `WdpBatch2`, with the chain
`allOnes` (the sum of the ten triangles) and `m = 2`: the boundary is even on every edge
(`rp2_allOnes_boundary_even`), so every 2-cochain with odd total is not an integer coboundary
(`rp2_odd_total_not_int_coboundary`), in particular each of the ten single-triangle
indicators (`rp2_indicator_not_int_coboundary`). With the supplied integer repair table
`rp2RepairTable` (row `j` is a 1-cochain with `δ¹ = e_j - e_0`, decided in
`rp2_repair_table_spec`) and column `0` of `rp2DoubleRightInvTable` (`δ¹ = 2 e_0`,
`rp2_double_indicator_int_coboundary`), `rp2_int_coboundary_iff_even` states: an integer
2-cochain `g` on the ten triangles is an integer coboundary of the table if and only if
`Σ_t g t` is even. So on this table the cokernel of `δ¹` over `Int` is `Z/2`, read off by the
total mod 2, and the single certificate `(allOnes, 2)` decides every instance.
`rp2_two_mul_int_coboundary`: twice every integer 2-cochain is an integer coboundary.

Admissions: `S0_lean_core_host`; the chosen carrier (cells are `Nat` indices, tables are
`Nat → Nat → Int` read below declared sizes, chains and cochains are `Nat → Int`, values
outside the declared range are ignored); the supplied data `rp2Delta1Table` and
`rp2DoubleRightInvTable` (from `WdpBatch2`) and `rp2RepairTable` (computed outside Lean by a
Smith normal form solve and checked here by `decide`); that `rp2Delta1Table` is the coboundary
of a triangulation of `RP²` is by construction of the data and is not a theorem; `DecidableEq`
on `Int` and `Nat` for the decided fixtures. All values are integers; nothing is claimed over
the rationals or the reals.

No minimum or lower bound is claimed.

Range bounds for `decide`: the bounds `e < 15` in `rp2_allOnes_boundary_even` and `t < 10` in
`rp2_repair_table_spec` and `rp2_double_indicator_spec` are there only so that `decide`
terminates; those statements stay true beyond the range, where every table entry is `0`.

Negative fixtures: `rp2_out_of_range_indicator_int_coboundary` (the indicator of index `10`
is a coboundary, so the range bound on the indicator is needed); `certificate_needs_boundary_condition` (on the `RP²` table, the chain
`e_0` pairs oddly with the integer coboundary `e_1 - e_0`, and its boundary is odd on some
edge, so the boundary hypothesis cannot be dropped); `certificate_needs_nonzero_pairing`
(the chain `allOnes` has even boundary and pairs evenly with the integer coboundary `2 e_0`,
so the pairing hypothesis cannot be dropped).

Differences from the legacy and the sources. (0) c019 is a planned challenge (status: planned); its
judge is specified for hidden complexes but nothing has been checked on them. Its certificate
asks for `m ≥ 2` on one complex at a time; here it is a statement for every finite integer table and every
modulus. (1) `WdpBatch2` states the non-coboundary statement for the
single indicator `e_0` by a hand computation of the total; here it follows from the general
certificate, for every odd-total cochain. (2) `WdpBatch2` marks `H²(RP²; Int) = Z/2` as the
standard value, not derived; here the cokernel of the integer table is shown to be `Z/2`
(the iff), which is a statement about the table, still not about a space. (3) The Python
check finds certificates by Smith normal form and checks them; only the soundness of a given
certificate is carried here. Not carried: completeness of mod-m certificates over `Int` (every
non-coboundary has one, by Smith normal form), the search, free ranks and torsion
coefficient lists. (4) `Cochain.nonzero_pairing_not_boundary` is stated for linear cochains on
`Fin n → Int` vectors; the exact case here is the same idea on incidence tables and is not
derived from it.
-/

namespace WitnessedDifference.TorsionPairingCertificate

open WitnessedDifference.WdpBatch2 (matEntry rp2Delta1Table rp2DoubleRightInvTable)

/-! ## Finite sums -/

/-- `sumBelow n f = f 0 + ... + f (n - 1)`. -/
def sumBelow : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumBelow n f + f n

theorem sumBelow_congr (n : Nat) {f g : Nat → Int} (hfg : ∀ i, i < n → f i = g i) :
    sumBelow n f = sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumBelow n f + f n = sumBelow n g + g n
    rw [ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg n (Nat.lt_succ_self n)]

theorem sumBelow_add (n : Nat) (f g : Nat → Int) :
    sumBelow n (fun i => f i + g i) = sumBelow n f + sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumBelow n (fun i => f i + g i) + (f n + g n) =
      (sumBelow n f + f n) + (sumBelow n g + g n)
    rw [ih]
    omega

theorem sumBelow_mul_left (n : Nat) (a : Int) (f : Nat → Int) :
    sumBelow n (fun i => a * f i) = a * sumBelow n f := by
  induction n with
  | zero => exact (Int.mul_zero a).symm
  | succ n ih =>
    show sumBelow n (fun i => a * f i) + a * f n = a * (sumBelow n f + f n)
    rw [ih, Int.mul_add]

theorem sumBelow_mul_right (n : Nat) (a : Int) (f : Nat → Int) :
    sumBelow n (fun i => f i * a) = sumBelow n f * a := by
  rw [Int.mul_comm, ← sumBelow_mul_left]
  exact sumBelow_congr n (fun i _ => Int.mul_comm (f i) a)

/-- Exchange of a finite double sum. -/
theorem sumBelow_comm (r c : Nat) (F : Nat → Nat → Int) :
    sumBelow r (fun t => sumBelow c (fun e => F t e)) =
      sumBelow c (fun e => sumBelow r (fun t => F t e)) := by
  induction r with
  | zero =>
    show (0 : Int) = sumBelow c (fun _ => 0)
    induction c with
    | zero => rfl
    | succ c ihc =>
      show (0 : Int) = sumBelow c (fun _ => 0) + 0
      rw [← ihc]
      rfl
  | succ r ih =>
    show sumBelow r (fun t => sumBelow c (fun e => F t e)) + sumBelow c (fun e => F r e) =
      sumBelow c (fun e => sumBelow r (fun t => F t e) + F r e)
    rw [ih, sumBelow_add]

theorem sumBelow_dvd (n : Nat) (m : Int) {f : Nat → Int} (hf : ∀ i, i < n → m ∣ f i) :
    m ∣ sumBelow n f := by
  induction n with
  | zero => exact ⟨0, (Int.mul_zero m).symm⟩
  | succ n ih =>
    exact Int.dvd_add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf n (Nat.lt_succ_self n))

/-! ## Incidence tables, boundary, coboundary, pairing -/

/-- Coboundary of an integer cochain `h` on the columns `e < c` of `D`, at row `t`. -/
def coboundary (c : Nat) (D : Nat → Nat → Int) (h : Nat → Int) (t : Nat) : Int :=
  sumBelow c (fun e => D t e * h e)

/-- Boundary of an integer chain `u` on the rows `t < r` of `D`, at column `e`. -/
def boundary (r : Nat) (D : Nat → Nat → Int) (u : Nat → Int) (e : Nat) : Int :=
  sumBelow r (fun t => u t * D t e)

/-- Pairing of a chain `u` with a cochain `g` on the rows `t < r`. -/
def pairing (r : Nat) (u g : Nat → Int) : Int :=
  sumBelow r (fun t => u t * g t)

/-- `g` agrees with `δ h` on every row `t < r` for some integer cochain `h`. -/
def IsIntCoboundary (r c : Nat) (D : Nat → Nat → Int) (g : Nat → Int) : Prop :=
  ∃ h : Nat → Int, ∀ t, t < r → coboundary c D h t = g t

/-- `z` agrees with `∂ u` on every column `e < c` for some integer chain `u`. -/
def IsIntBoundary (r c : Nat) (D : Nat → Nat → Int) (z : Nat → Int) : Prop :=
  ∃ u : Nat → Int, ∀ e, e < c → boundary r D u e = z e

/-- The transposed table. -/
def transpose (D : Nat → Nat → Int) : Nat → Nat → Int := fun e t => D t e

theorem boundary_eq_coboundary_transpose (r : Nat) (D : Nat → Nat → Int) (u : Nat → Int)
    (e : Nat) : boundary r D u e = coboundary r (transpose D) u e :=
  sumBelow_congr r (fun t _ => Int.mul_comm (u t) (D t e))

theorem pairing_congr (r : Nat) (u : Nat → Int) {g g' : Nat → Int}
    (hg : ∀ t, t < r → g t = g' t) : pairing r u g = pairing r u g' :=
  sumBelow_congr r (fun t ht => by rw [hg t ht])

/-- Adjoint identity `⟨u, δ h⟩ = ⟨∂ u, h⟩` on a finite integer table. -/
theorem pairing_coboundary_eq (r c : Nat) (D : Nat → Nat → Int) (u h : Nat → Int) :
    pairing r u (coboundary c D h) = sumBelow c (fun e => boundary r D u e * h e) := by
  unfold pairing coboundary boundary
  have h1 : sumBelow r (fun t => u t * sumBelow c (fun e => D t e * h e)) =
      sumBelow r (fun t => sumBelow c (fun e => u t * (D t e * h e))) :=
    sumBelow_congr r (fun t _ => (sumBelow_mul_left c (u t) _).symm)
  rw [h1, sumBelow_comm]
  exact sumBelow_congr c (fun e _ => by
    rw [← sumBelow_mul_right]
    exact sumBelow_congr r (fun t _ => (Int.mul_assoc _ _ _).symm))

/-- Under the boundary condition mod `m`, the pairing of `u` with every coboundary is
divisible by `m`. -/
theorem pairing_coboundary_dvd (r c : Nat) (D : Nat → Nat → Int) (u : Nat → Int) (m : Int)
    (hbd : ∀ e, e < c → boundary r D u e % m = 0) (h : Nat → Int) :
    m ∣ pairing r u (coboundary c D h) := by
  rw [pairing_coboundary_eq]
  exact sumBelow_dvd c m (fun e he =>
    Int.dvd_trans (Int.dvd_of_emod_eq_zero (hbd e he)) (Int.dvd_mul_right _ _))

/-- Mod-`m` torsion certificate: an integer chain `u` whose boundary is `0 mod m` on every
column and whose pairing with `g` is nonzero mod `m` shows that `g` is not an integer
coboundary of the table. Every modulus is allowed; `m = 0` is the exact certificate. -/
theorem not_int_coboundary_of_mod_certificate (r c : Nat) (D : Nat → Nat → Int)
    (u g : Nat → Int) (m : Int)
    (hbd : ∀ e, e < c → boundary r D u e % m = 0)
    (hpair : pairing r u g % m ≠ 0) : ¬ IsIntCoboundary r c D g := by
  intro ⟨h, hh⟩
  apply hpair
  rw [← pairing_congr r u hh]
  exact Int.emod_eq_zero_of_dvd (pairing_coboundary_dvd r c D u m hbd h)

/-- The exact case (`m = 0`): a chain with zero boundary and nonzero pairing. -/
theorem not_int_coboundary_of_exact_certificate (r c : Nat) (D : Nat → Nat → Int)
    (u g : Nat → Int)
    (hbd : ∀ e, e < c → boundary r D u e = 0)
    (hpair : pairing r u g ≠ 0) : ¬ IsIntCoboundary r c D g :=
  not_int_coboundary_of_mod_certificate r c D u g 0
    (fun e he => by rw [Int.emod_zero]; exact hbd e he)
    (by rw [Int.emod_zero]; exact hpair)

/-- Under the boundary condition the residue of the pairing mod `m` is unchanged by adding a
coboundary: it is an invariant of the cokernel class. -/
theorem pairing_mod_invariant (r c : Nat) (D : Nat → Nat → Int) (u : Nat → Int) (m : Int)
    (hbd : ∀ e, e < c → boundary r D u e % m = 0) (g h : Nat → Int) :
    pairing r u (fun t => g t + coboundary c D h t) % m = pairing r u g % m := by
  obtain ⟨k, hk⟩ := pairing_coboundary_dvd r c D u m hbd h
  have hsplit : pairing r u (fun t => g t + coboundary c D h t) =
      pairing r u g + pairing r u (coboundary c D h) := by
    unfold pairing
    rw [← sumBelow_add]
    exact sumBelow_congr r (fun t _ => Int.mul_add _ _ _)
  rw [hsplit, hk]
  exact Int.add_mul_emod_self_left _ _ _

/-- Transposed certificate: a cochain `f` on columns whose coboundary is `0 mod m` on every
row and whose pairing with `z` is nonzero mod `m` shows that `z` is not an integer boundary. -/
theorem not_int_boundary_of_mod_certificate (r c : Nat) (D : Nat → Nat → Int)
    (f z : Nat → Int) (m : Int)
    (hcob : ∀ t, t < r → coboundary c D f t % m = 0)
    (hpair : sumBelow c (fun e => f e * z e) % m ≠ 0) : ¬ IsIntBoundary r c D z := by
  intro ⟨u, hu⟩
  apply hpair
  have hz : sumBelow c (fun e => f e * z e) = pairing r u (coboundary c D f) := by
    rw [pairing_coboundary_eq]
    exact sumBelow_congr c (fun e he => by rw [hu e he, Int.mul_comm])
  rw [hz]
  unfold pairing
  exact Int.emod_eq_zero_of_dvd (sumBelow_dvd r m (fun t ht =>
    Int.dvd_trans (Int.dvd_of_emod_eq_zero (hcob t ht)) (Int.dvd_mul_left _ _)))

/-! ## The `RP²` instance on the `WdpBatch2` tables -/

/-- The coboundary table `δ¹` of `WdpBatch2` (10 triangles, 15 edges). -/
def rp2D : Nat → Nat → Int := matEntry rp2Delta1Table

/-- The chain that takes every triangle once. -/
def allOnes : Nat → Int := fun _ => 1

/-- The indicator of the cell `t0`. -/
def indicator (t0 : Nat) : Nat → Int := fun t => if t = t0 then 1 else 0

/-- Supplied integer repair table: row `j` is an integer 1-cochain whose coboundary is
`e_j - e_0` (row `0` is zero). Computed outside Lean, checked by `rp2_repair_table_spec`. -/
def rp2RepairTable : List (List Int) :=
  [ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0] ]

/-- Row `j` of `rp2RepairTable` as a 1-cochain. -/
def rp2W (j : Nat) : Nat → Int := fun e => matEntry rp2RepairTable j e

/-- Column `0` of `rp2DoubleRightInvTable` as a 1-cochain. -/
def rp2P : Nat → Int := fun e => matEntry rp2DoubleRightInvTable e 0

/-- The sum of the ten triangles has even boundary on every edge. -/
theorem rp2_allOnes_boundary_even :
    ∀ e, e < 15 → boundary 10 rp2D allOnes e % 2 = 0 := by
  decide

theorem rp2_repair_table_spec :
    ∀ j, j < 10 → ∀ t, t < 10 →
      coboundary 15 rp2D (rp2W j) t = indicator j t - indicator 0 t := by
  decide

theorem rp2_double_indicator_spec :
    ∀ t, t < 10 → coboundary 15 rp2D rp2P t = 2 * indicator 0 t := by
  decide

theorem rp2_double_indicator_int_coboundary :
    IsIntCoboundary 10 15 rp2D (fun t => 2 * indicator 0 t) :=
  ⟨rp2P, rp2_double_indicator_spec⟩

theorem pairing_allOnes (r : Nat) (g : Nat → Int) : pairing r allOnes g = sumBelow r g :=
  sumBelow_congr r (fun t _ => Int.one_mul (g t))

/-- Every integer 2-cochain on the ten triangles with odd total is not an integer coboundary,
by the certificate `(allOnes, 2)`. -/
theorem rp2_odd_total_not_int_coboundary (g : Nat → Int) (hodd : sumBelow 10 g % 2 ≠ 0) :
    ¬ IsIntCoboundary 10 15 rp2D g :=
  not_int_coboundary_of_mod_certificate 10 15 rp2D allOnes g 2 rp2_allOnes_boundary_even
    (by rw [pairing_allOnes]; exact hodd)

theorem rp2_indicator_not_int_coboundary :
    ∀ t0, t0 < 10 → ¬ IsIntCoboundary 10 15 rp2D (indicator t0) := by
  intro t0 ht0
  apply rp2_odd_total_not_int_coboundary
  revert t0
  decide

theorem sumBelow_mul_indicator_of_le (n t : Nat) (g : Nat → Int) (hnt : n ≤ t) :
    sumBelow n (fun j => g j * indicator j t) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumBelow n (fun j => g j * indicator j t) + g n * indicator n t = 0
    have hne : t ≠ n := by omega
    rw [ih (Nat.le_of_succ_le hnt)]
    simp only [indicator, if_neg hne, Int.mul_zero, Int.add_zero]

theorem sumBelow_mul_indicator (n t : Nat) (g : Nat → Int) (htn : t < n) :
    sumBelow n (fun j => g j * indicator j t) = g t := by
  induction n with
  | zero => exact absurd htn (Nat.not_lt_zero t)
  | succ n ih =>
    show sumBelow n (fun j => g j * indicator j t) + g n * indicator n t = g t
    by_cases htn' : t = n
    · subst htn'
      rw [sumBelow_mul_indicator_of_le t t g (Nat.le_refl t)]
      unfold indicator
      rw [if_pos rfl, Int.mul_one, Int.zero_add]
    · have hlt : t < n := by omega
      rw [ih hlt]
      simp only [indicator, if_neg htn', Int.mul_zero, Int.add_zero]

theorem coboundary_combination (c n : Nat) (D : Nat → Nat → Int) (a : Nat → Int)
    (W : Nat → Nat → Int) (k : Int) (P : Nat → Int) (t : Nat) :
    coboundary c D (fun e => sumBelow n (fun j => a j * W j e) + k * P e) t =
      sumBelow n (fun j => a j * coboundary c D (W j) t) + k * coboundary c D P t := by
  unfold coboundary
  have h1 : sumBelow c (fun e => D t e * (sumBelow n (fun j => a j * W j e) + k * P e)) =
      sumBelow c (fun e => sumBelow n (fun j => a j * (D t e * W j e))) +
        sumBelow c (fun e => k * (D t e * P e)) := by
    rw [← sumBelow_add]
    refine sumBelow_congr c (fun e _ => ?_)
    rw [Int.mul_add, ← sumBelow_mul_left]
    congr 1
    · exact sumBelow_congr n (fun j _ => by
        rw [← Int.mul_assoc, Int.mul_comm (D t e) (a j), Int.mul_assoc])
    · rw [← Int.mul_assoc, Int.mul_comm (D t e) k, Int.mul_assoc]
  rw [h1, sumBelow_comm, sumBelow_mul_left]
  congr 1
  exact sumBelow_congr n (fun j _ => sumBelow_mul_left c (a j) _)

/-- On the `RP²` table an integer 2-cochain is an integer coboundary exactly when its total
over the ten triangles is even: the cokernel of `δ¹` over `Int` is `Z/2`. -/
theorem rp2_int_coboundary_iff_even (g : Nat → Int) :
    IsIntCoboundary 10 15 rp2D g ↔ sumBelow 10 g % 2 = 0 := by
  constructor
  · intro hg
    by_cases h2 : sumBelow 10 g % 2 = 0
    · exact h2
    · exact absurd hg (rp2_odd_total_not_int_coboundary g h2)
  · intro heven
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero heven
    refine ⟨fun e => sumBelow 10 (fun j => g j * rp2W j e) + k * rp2P e, ?_⟩
    intro t ht
    rw [coboundary_combination]
    have hW : sumBelow 10 (fun j => g j * coboundary 15 rp2D (rp2W j) t) =
        sumBelow 10 (fun j => g j * indicator j t) - sumBelow 10 g * indicator 0 t := by
      rw [← sumBelow_mul_right]
      have h3 : sumBelow 10 (fun j => g j * coboundary 15 rp2D (rp2W j) t) =
          sumBelow 10 (fun j => g j * indicator j t + (-(g j * indicator 0 t))) :=
        sumBelow_congr 10 (fun j hj => by
          rw [rp2_repair_table_spec j hj t ht, Int.mul_sub, Int.sub_eq_add_neg])
      rw [h3, sumBelow_add, Int.sub_eq_add_neg]
      congr 1
      have h4 : sumBelow 10 (fun j => -(g j * indicator 0 t)) =
          sumBelow 10 (fun j => (-1) * (g j * indicator 0 t)) :=
        sumBelow_congr 10 (fun j _ => (Int.neg_one_mul _).symm)
      rw [h4, sumBelow_mul_left, Int.neg_one_mul]
    rw [hW, rp2_double_indicator_spec t ht, sumBelow_mul_indicator 10 t g ht, hk]
    by_cases ht0 : t = 0
    · simp only [indicator, if_pos ht0]
      omega
    · simp only [indicator, if_neg ht0]
      omega

/-- Twice every integer 2-cochain on the ten triangles is an integer coboundary. -/
theorem rp2_two_mul_int_coboundary (g : Nat → Int) :
    IsIntCoboundary 10 15 rp2D (fun t => 2 * g t) := by
  rw [rp2_int_coboundary_iff_even, sumBelow_mul_left]
  exact Int.mul_emod_right 2 _

/-! ## Negative fixtures: both hypotheses of the certificate are needed -/

/-- Without the boundary condition the conclusion fails: the single-triangle chain `e_0`
pairs to `-1` with the integer coboundary `e_1 - e_0`, and its boundary is odd on edge `0`. -/
theorem certificate_needs_boundary_condition :
    boundary 10 rp2D (indicator 0) 0 % 2 ≠ 0 ∧
    pairing 10 (indicator 0) (fun t => indicator 1 t - indicator 0 t) % 2 ≠ 0 ∧
    IsIntCoboundary 10 15 rp2D (fun t => indicator 1 t - indicator 0 t) :=
  ⟨by decide, by decide, ⟨rp2W 1, fun t ht => rp2_repair_table_spec 1 (by decide) t ht⟩⟩

/-- Without the pairing condition the conclusion fails: `allOnes` has even boundary and pairs
to `2` with the integer coboundary `2 e_0`. -/
theorem certificate_needs_nonzero_pairing :
    (∀ e, e < 15 → boundary 10 rp2D allOnes e % 2 = 0) ∧
    pairing 10 allOnes (fun t => 2 * indicator 0 t) % 2 = 0 ∧
    IsIntCoboundary 10 15 rp2D (fun t => 2 * indicator 0 t) :=
  ⟨rp2_allOnes_boundary_even, by decide, rp2_double_indicator_int_coboundary⟩

/-- The range bound of `rp2_indicator_not_int_coboundary` is needed: the indicator of an index
outside the ten triangles is zero on every row, so it is the coboundary of `0`. -/
theorem rp2_out_of_range_indicator_int_coboundary :
    IsIntCoboundary 10 15 rp2D (indicator 10) :=
  ⟨fun _ => 0, by decide⟩

end WitnessedDifference.TorsionPairingCertificate
