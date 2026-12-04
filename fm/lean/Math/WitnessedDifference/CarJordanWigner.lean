import WitnessedDifference.PauliStrings
import WitnessedDifference.ClassicalCorner

/-!
# CAR and Jordan-Wigner parity on Pauli strings, for every number of modes

Sources (read-only; reconstructed from the stated claims, nothing is copied):
- PFP (proposal_fidelity_protocol_pfp) at revision `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/tests/core_majorana/majorana_parity_algebra.rs` (the Clifford, CAR and parity
  tests for 1 to 4 modes and the stringless family), `code/rust/core_majorana/src/
  majorana_fock_algebra.rs` (`FockCarrier`: `majoranas`, `lowering`, `parity`),
  `code/rust/core_lie_theory/src/clifford.rs` (`jordan_wigner_operator`, `euclidean`),
  `code/rust/core_quantum_physics/src/pauli_spin_statistics_graph.rs` (two-mode CAR),
  `code/rust/tests/core_wdp/derivation_controls/wdp_21_16_fsp.rs` (star witness twin).
- TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
  `code/rust/src/majorana/majorana_fock_algebra.rs` (tests for 1 to 3 modes),
  `code/python/src/majorana/majorana_fock_algebra.py`, `code/python/src/majorana/
  majorana_modes.py` (`car_nilpotency_witness`), `code/python/src/qm/pauli_spin_stat.py`
  (`verify_two_mode_jordan_wigner_car`), `code/rust/src/fsp/fock.rs` (`preceding_count`,
  `car_create`, `car_annihilate`), `code/rust/tests/test_fsp.rs`, `code/rust/src/fsp/
  witness.rs` (star exchange), `code/rust/src/fsp/foliated_fracton_lineon.rs` and
  `code/rust/tests/foliated_fracton_lineon_test.rs` (Y-junction trajectory),
  `dag/derivations/independent/fsp-majorana-clifford-parity.md`,
  `dag/derivations/26_fsp/tfq_1184_fsp_car_exterior_fock.md`,
  `dag/derivations/26_fsp/tfq_1186_fsp_majorana_clifford_parity.md`,
  `dag/derivations/independent/tfq-0010.md`.

Layer: formal distinction (operators as finite data with a stated action) plus two structural
obstructions (the stringless family is not a Clifford family; a path graph admits no exchange).
No performed witnessing, no physical superselection law, no Hilbert-space completion.

Content, for every number of modes `n` (no size bound):
* Majoranas. `jw n a` is the Jordan-Wigner string of the 0-based index `a`: mode `j` has
  `jw n (2j) = Z^j X I^(n-j-1)` and `jw n (2j+1) = Z^j Y I^(n-j-1)`, site 0 first (the first
  mode is the most significant bit, as in the legacy). `jw n (2n) = Z^n` is the parity string
  and the odd generator of the Euclidean family with `2n + 1` members.
  `jw_symp`: for `a, b ≤ 2n` the strings anticommute iff `a ≠ b`; `jw_mul_self`: each squares
  to the identity; `jw_hermitian`. Together (`jw_clifford`): `γ_a γ_b + γ_b γ_a = 2 δ_ab I`.
* Parity. `localParity n j = -i γ_(2j) γ_(2j+1)` is `Z` on site `j` (`localParity_eq`), the
  ordered product over all modes is `Z^n` (`parityProd_eq`), and `Z^n` acts as
  `(-1)^(number of occupied modes)` on each basis state (`parity_act`). It is Hermitian, squares
  to `I`, anticommutes with every Majorana (`parity_anticomm`) and commutes with every bilinear
  `γ_a γ_b` (`parity_comm_bilinear`); each parity sector of `n + 1` modes has `2^n` basis states
  (`even_sector_card`, `odd_sector_card`).
* CAR on occupation lists. `op false j` (annihilation `c_j`) and `op true j` (creation `c_j*`)
  are the sign rule: act on mode `j` of the occupation list with sign `(-1)^(occupied modes
  before j)`. `car_anticommute_ne`: for `j ≠ k` the two orders of any two of these operators
  give opposite signs on the same basis state or both vanish; `car_square_zero`:
  `c_j^2 = (c_j*)^2 = 0`; `car_mixed_eq`: exactly one of `c_j c_j*` and `c_j* c_j` keeps each
  basis state, with sign `+1`. `car_matrix` restates these as the matrix entries of
  `{c_j, c_k*} = δ_jk I` and `{c_j, c_k} = 0`. `number_op`: `c_j* c_j` is the projector onto
  occupied mode `j`; `low_cre_transpose`: `c_j*` is the transpose of `c_j`.
* Majoranas to CAR. `two_lowering` and `two_raising`: on every basis state of length `n`
  the two Majoranas of mode `j` reach the same basis state, and their phases cancel exactly
  where `c_j` (resp. `c_j*`) vanishes and add up to its sign otherwise. `lowering_gauss` and
  `raising_gauss` read this in `Z[i]` (`GaussInt` of `ClassicalCorner`):
  `2 c_j = γ_(2j) + i γ_(2j+1)` and `2 c_j* = γ_(2j) - i γ_(2j+1)`: both Majoranas reach the
  same basis state, that state is the target of `c_j` (resp. `c_j*`), and the entry agrees.
Decided fixtures: `jw_words` (the strings are the legacy words for `n = 3`), `one_mode_fixture`
(`γ_1 = X`, `γ_2 = Y`, `P = diag(1, -1)`), `clifford_failure_none` (the legacy first-failure scan
finds no failing pair for `n = 1..4`), `stringless_first_failure` (without `Z` strings the first
failing pair is `(γ_1, γ_3)`, 0-based `(0, 2)`, and they commute), `single_mode_car` (2x2 over
`Int`: `c^2 = 0`, `(c*)^2 = 0`, `{c, c*} = I`, `N^2 = N`, `tr N = 1`, `det N = 0`; these are
the sign-rule matrices of one mode by `one_mode_matrix`),
`two_mode_car` (the 4x4 integer matrices of the TFQM Python check are the sign-rule matrices of
two modes, with all CAR identities and number trace 4), `superselection_countermodel` (one
mode: `J = 2 rho` is the all-ones matrix, symmetric, `tr J = 2`, `J^2 = 2J`, `J = w w^T`, and
`P J - J P = 2 [[0, 1], [-1, 0]] ≠ 0`; `rho_psd` states `v^T J v = (v_0 + v_1)^2 ≥ 0`).
`op_fixtures` (pinned values of the sign rule on three modes), `matOf_comp_two` and
`matOf_comp_three` (for two and three modes, the matrix of `comp f g` is the product of the
matrices of `f` and `g`, for every pair of creation and annihilation operators, so the entrywise
CAR statements are the matrix identities). Occupation masks: `mask_rule_matches` (the TFQM `car_create`/`car_annihilate` on masks below
16 is the list rule with bit `i` read as mode `i`), `fock_sign_fixtures` (the TFQM test:
`c_1* c_0* |0⟩ = - c_0* c_1* |0⟩` through `twoCre`, creation on an occupied site and
annihilation on an empty site refused).
Star `K_(1,3)`: `star_exchange` (the six hops visit the six two-particle masks once and close;
the CAR hop signs are `(1, -1, 1, 1, -1, -1)` with product `-1`), `star_is_tree` (every hop
uses the center; three edges on four vertices), `star_gauge_invariant` (the parity sum of the
hop signs around the 6-cycle stays odd under all 64 vertex gauges), `y_junction_exchange` (the
legacy trajectory is collision-free, uses star edges, exchanges the two particles and passes
through exactly the six masks, so its exchange sign is the computed `-1`), `path_no_exchange`
(on a path graph, one particle moving one step at a time without collision keeps the order,
so no exchange).

Admissions: `S0_lean_core_host`; the Pauli-string carrier of `WitnessedDifference.PauliStrings`
and its reading `Y = i X Z`, `Z = diag(1, -1)`; occupation lists with `true` = occupied and
site 0 = mode 0; the Jordan-Wigner ordering (the `Z` string on the modes before `j`); the sign
`(-1)^(occupied modes before j)`; `DecidableEq` on the carriers; `GaussInt` as `Int × Int`.

Restated: (1) the legacy checks every relation numerically for `n ≤ 3` or `n ≤ 4` with dense
`GaussianRat` matrices; here the Clifford, parity and CAR relations hold for every `n`, on the
Pauli-string carrier and on occupation lists. (2) The `1/2` in `c_j` is cleared only where it
appears: `c_j` itself has integer entries (it is `Z^j ⊗ |0⟩⟨1| ⊗ I`), so CAR needs no scaling,
and the Majorana link is stated for `2 c_j`. (3) The CAR identities are stated per basis state
(both operator orders cancel or exactly one keeps the state), which is the entrywise form of the
matrix identities (`car_matrix`); composition is matrix product by `matOf_comp_two` and
`matOf_comp_three` for two and three modes, and `neg` is the negative matrix by `act_neg`. (4) The legacy first-failure index `(0, 2)` is 0-based.
(5) The parity product is ordered by mode, as in the legacy loop; no permutation independence
is claimed. (6) `superselection_countermodel` works with `J = 2 rho` over `Int`.
(7) The legacy `gauges_removing_holonomy = 0` loop is the telescoping fact that a vertex gauge
enters each cycle sum twice; it is carried as such, not as evidence. (8) The Y-junction
exchange sign is set by fiat in the legacy (`exchange_sign = -1`); here it is the CAR product.

Left out: the volume-element sign, chirality and full span of the Clifford monomials for
`n = 1..7`, and the minimal central projections of the even two-mode algebra; they are exact
Python checks (`scripts/check_car_jordan_wigner.py`). Not carried: an abstract Clifford-algebra
identification, the exterior-algebra Fock construction, spin-statistics, any parity
superselection postulate, and the Majorana braids and Kitaev chain (a later slice). No minimum
or bound is claimed.
-/

set_option linter.unusedSimpArgs false

namespace WitnessedDifference.CarJordanWigner

open WitnessedDifference.PauliStrings
open WitnessedDifference.ClassicalCorner

/-! ## Jordan-Wigner strings -/

/-- Prepend a `Z` site. -/
def consZ (p : Pauli) : Pauli := ⟨p.phase, false :: p.x, true :: p.z⟩

/-- Prepend an identity site. -/
def consI (p : Pauli) : Pauli := ⟨p.phase, false :: p.x, false :: p.z⟩

/-- The Jordan-Wigner string of 0-based Majorana index `a` on `n` modes. -/
def jw : Nat → Nat → Pauli
  | 0, _ => ident 0
  | n + 1, 0 => ⟨0, true :: List.replicate n false, false :: List.replicate n false⟩
  | n + 1, 1 => ⟨1, true :: List.replicate n false, true :: List.replicate n false⟩
  | n + 1, a + 2 => consZ (jw n a)

/-- The parity string `Z^n`. -/
def parityString (n : Nat) : Pauli := ⟨0, List.replicate n false, List.replicate n true⟩

theorem jw_sized : ∀ n a, Sized n (jw n a)
  | 0, _ => sized_ident 0
  | n + 1, 0 => by simp [Sized, jw]
  | n + 1, 1 => by simp [Sized, jw]
  | n + 1, a + 2 => by
      have h := jw_sized n a
      exact ⟨by simp [jw, consZ, h.1], by simp [jw, consZ, h.2]⟩

theorem parityString_sized (n : Nat) : Sized n (parityString n) := by
  simp [Sized, parityString]

theorem jw_top : ∀ n, jw n (2 * n) = parityString n
  | 0 => rfl
  | n + 1 => by
      have e : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [e]
      simp only [jw, jw_top n, consZ, parityString, List.replicate_succ]

theorem symp_consZ (p q : Pauli) : symp (consZ p) (consZ q) = symp p q := by
  simp only [symp, consZ, dot, Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.false_xor]

/-- The `2n + 1` strings `jw n 0, ..., jw n (2n)` anticommute pairwise. -/
theorem jw_symp : ∀ (n a b : Nat), a ≤ 2 * n → b ≤ 2 * n →
    (symp (jw n a) (jw n b) = true ↔ a ≠ b)
  | 0, a, b, ha, hb => by
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      exact ⟨fun h => absurd h (by decide), fun h => absurd rfl h⟩
  | n + 1, 0, 0, _, _ => by
      simp only [jw, symp, dot, dot_zero_left, dot_zero_right]
      exact ⟨fun h => absurd h (by decide), fun h => absurd rfl h⟩
  | n + 1, 0, 1, _, _ => by
      simp only [jw, symp, dot, dot_zero_left, dot_zero_right]
      exact ⟨fun _ => by decide, fun _ => rfl⟩
  | n + 1, 1, 0, _, _ => by
      simp only [jw, symp, dot, dot_zero_left, dot_zero_right]
      exact ⟨fun _ => by decide, fun _ => rfl⟩
  | n + 1, 1, 1, _, _ => by
      simp only [jw, symp, dot, dot_zero_left, dot_zero_right]
      exact ⟨fun h => absurd h (by decide), fun h => absurd rfl h⟩
  | n + 1, 0, b + 2, _, _ => by
      simp only [jw, consZ, symp, dot, dot_zero_left]
      exact ⟨fun _ => by omega, fun _ => by decide⟩
  | n + 1, 1, b + 2, _, _ => by
      simp only [jw, consZ, symp, dot, dot_zero_left]
      exact ⟨fun _ => by omega, fun _ => by decide⟩
  | n + 1, a + 2, 0, _, _ => by
      simp only [jw, consZ, symp, dot, dot_zero_right]
      exact ⟨fun _ => by omega, fun _ => by decide⟩
  | n + 1, a + 2, 1, _, _ => by
      simp only [jw, consZ, symp, dot, dot_zero_right]
      exact ⟨fun _ => by omega, fun _ => by decide⟩
  | n + 1, a + 2, b + 2, ha, hb => by
      simp only [jw]
      rw [symp_consZ, jw_symp n a b (by omega) (by omega)]
      exact ⟨fun h e => h (Nat.add_right_cancel e), fun h e => h (by rw [e])⟩

theorem herm_consZ (p : Pauli) : herm (consZ p) = herm p := by
  simp only [herm, consZ, dot, Bool.false_and, Bool.false_xor]

theorem jw_herm : ∀ n a, herm (jw n a) = true
  | 0, _ => rfl
  | n + 1, 0 => by simp only [herm, jw, dot, dot_zero_left]; decide
  | n + 1, 1 => by simp only [herm, jw, dot, dot_zero_left]; decide
  | n + 1, a + 2 => by simp only [jw]; rw [herm_consZ]; exact jw_herm n a

theorem jw_hermitian (n a : Nat) : adj (jw n a) = jw n a :=
  (adj_eq_self_iff _).2 (jw_herm n a)

theorem jw_mul_self (n a : Nat) : mul (jw n a) (jw n a) = ident n := by
  rw [mul_self n _ (jw_sized n a), jw_herm]; rfl

theorem jw_anticomm (n a b : Nat) (ha : a ≤ 2 * n) (hb : b ≤ 2 * n) (hab : a ≠ b) :
    mul (jw n b) (jw n a) = neg (mul (jw n a) (jw n b)) :=
  anticommute_of_symp_true ((jw_symp n a b ha hb).2 hab)

/-- The Clifford relations `γ_a γ_b + γ_b γ_a = 2 δ_ab I` for the `2n` Majoranas (and the odd
generator `Z^n`): equal indices square to `I`, distinct indices anticommute. -/
theorem jw_clifford (n a b : Nat) (ha : a ≤ 2 * n) (hb : b ≤ 2 * n) :
    (a = b → mul (jw n a) (jw n b) = ident n) ∧
    (a ≠ b → mul (jw n b) (jw n a) = neg (mul (jw n a) (jw n b))) :=
  ⟨fun h => by rw [h]; exact jw_mul_self n b, jw_anticomm n a b ha hb⟩

/-! ## Parity -/

/-- The local parity `-i γ_(2j) γ_(2j+1)`. -/
def localParity (n j : Nat) : Pauli := smul 3 (mul (jw n (2 * j)) (jw n (2 * j + 1)))

/-- `Z` on site `j`, identity elsewhere. -/
def zAt : Nat → Nat → Pauli
  | 0, _ => ident 0
  | n + 1, 0 => ⟨0, List.replicate (n + 1) false, true :: List.replicate n false⟩
  | n + 1, j + 1 => consI (zAt n j)

theorem mul_consZ (p q : Pauli) : mul (consZ p) (consZ q) = consI (mul p q) := by
  simp only [mul, consZ, consI, dot, Bool.true_and, Bool.false_xor, xorL, Bool.xor_self]

theorem smul_consI (k : Fin 4) (p : Pauli) : smul k (consI p) = consI (smul k p) := rfl

theorem localParity_eq : ∀ n j, j < n → localParity n j = zAt n j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by
      simp only [localParity, jw, mul, smul, dot, dot_zero_left, xorL, xorL_self,
        List.length_replicate, zAt, Bool.xor_self, Bool.false_xor, List.replicate_succ]
      refine pauli_ext ?_ ?_ ?_
      · rfl
      · simp [List.replicate_succ]
      · rfl
  | n + 1, j + 1, h => by
      have e1 : 2 * (j + 1) = 2 * j + 2 := by omega
      have e2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      simp only [localParity, zAt]
      rw [e2, e1]
      simp only [jw]
      rw [mul_consZ, smul_consI]
      exact congrArg consI (localParity_eq n j (by omega))

/-- The ordered parity product `q_0 (q_1 (⋯ (q_(n-1) I)))`, `q_j = -i γ_(2j) γ_(2j+1)`. -/
def parityProd (n : Nat) : Pauli :=
  (List.range n).foldr (fun j acc => mul (localParity n j) acc) (ident n)

theorem mul_consI (p q : Pauli) : mul (consI p) (consI q) = consI (mul p q) := by
  simp only [mul, consI, dot, Bool.false_and, Bool.false_xor, xorL, Bool.xor_self]

theorem foldr_consI (f : Nat → Pauli) (e : Pauli) : ∀ L : List Nat,
    L.foldr (fun j acc => mul (consI (f j)) acc) (consI e) =
      consI (L.foldr (fun j acc => mul (f j) acc) e)
  | [] => rfl
  | j :: L => by simp only [List.foldr, foldr_consI f e L, mul_consI]

theorem foldr_congr_mem (f g : Nat → Pauli) (e : Pauli) : ∀ L : List Nat,
    (∀ j ∈ L, f j = g j) →
    L.foldr (fun j acc => mul (f j) acc) e = L.foldr (fun j acc => mul (g j) acc) e
  | [], _ => rfl
  | j :: L, h => by
      simp only [List.foldr]
      rw [h j (by simp), foldr_congr_mem f g e L (fun k hk => h k (by simp [hk]))]

/-- The ordered product of the local parities is `Z^n`. -/
theorem parityProd_eq : ∀ n, parityProd n = parityString n
  | 0 => rfl
  | n + 1 => by
      unfold parityProd
      rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
      have hsucc : ∀ j ∈ List.range n, localParity (n + 1) (j + 1) = consI (localParity n j) :=
        fun j hj => by
          have hj' : j < n := List.mem_range.1 hj
          rw [localParity_eq (n + 1) (j + 1) (by omega), localParity_eq n j hj']
          rfl
      rw [foldr_congr_mem (fun j => localParity (n + 1) (Nat.succ j))
        (fun j => consI (localParity n j)) (ident (n + 1)) (List.range n) hsucc]
      have hid : ident (n + 1) = consI (ident n) := rfl
      rw [hid, foldr_consI]
      have ih := parityProd_eq n
      unfold parityProd at ih
      rw [ih, localParity_eq (n + 1) 0 (by omega)]
      simp only [zAt, consI, parityString, mul, dot, dot_zero_left, xorL, Bool.xor_self,
        List.replicate_succ, Bool.false_and, Bool.false_xor, Bool.xor_false]
      apply pauli_ext (by rfl)
      · simp only [List.cons.injEq, true_and]
        have := xorL_zero_left (List.replicate n false)
        rw [List.length_replicate] at this
        exact this
      · simp only [List.cons.injEq, true_and]
        have := xorL_zero_left (List.replicate n true)
        rw [List.length_replicate] at this
        exact this

/-- `Z^n` multiplies each basis state by `(-1)^(number of occupied modes)`. -/
theorem parity_act (c : List Bool) :
    act (parityString c.length) (0, c) = (sgn (par c), c) := by
  simp only [act, parityString, dot_ones, xorL_zero_left]
  have : ∀ u : Bool, (0 : Fin 4) + 0 + sgn u = sgn u := by decide
  rw [this]

theorem parity_hermitian (n : Nat) : adj (parityString n) = parityString n := by
  rw [← jw_top]; exact jw_hermitian n _

theorem parity_sq (n : Nat) : mul (parityString n) (parityString n) = ident n := by
  rw [← jw_top]; exact jw_mul_self n _

theorem parity_anticomm (n a : Nat) (ha : a < 2 * n) :
    mul (parityString n) (jw n a) = neg (mul (jw n a) (parityString n)) := by
  rw [← jw_top]; exact jw_anticomm n a (2 * n) (by omega) (Nat.le_refl _) (by omega)

theorem parity_comm_bilinear (n a b : Nat) (ha : a < 2 * n) (hb : b < 2 * n) :
    mul (mul (jw n a) (jw n b)) (parityString n) =
      mul (parityString n) (mul (jw n a) (jw n b)) := by
  apply commute_of_symp_false
  rw [← jw_top, symp_mul_right n _ _ _ (jw_sized n a) (jw_sized n b)]
  have h1 := (jw_symp n (2 * n) a (Nat.le_refl _) (by omega)).2 (by omega)
  have h2 := (jw_symp n (2 * n) b (Nat.le_refl _) (by omega)).2 (by omega)
  rw [h1, h2]; rfl

/-- All occupation lists of length `n`. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).map (false :: ·) ++ (allBits n).map (true :: ·)

theorem allBits_length : ∀ n, (allBits n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allBits, List.length_append, List.length_map, allBits_length n]
      omega

theorem mem_allBits : ∀ n (c : List Bool), c ∈ allBits n → c.length = n
  | 0, c, h => by simp only [allBits, List.mem_singleton] at h; rw [h]; rfl
  | n + 1, c, h => by
      simp only [allBits, List.mem_append, List.mem_map] at h
      rcases h with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ <;> simp [mem_allBits n d hd]

theorem sector_counts : ∀ n,
    ((allBits n).filter (fun c => !par c)).length +
      ((allBits n).filter (fun c => par c)).length = 2 ^ n ∧
    ((allBits (n + 1)).filter (fun c => !par c)).length = 2 ^ n ∧
    ((allBits (n + 1)).filter (fun c => par c)).length = 2 ^ n
  | n => by
      have split : ∀ L : List (List Bool),
          (L.filter (fun c => !par c)).length + (L.filter (fun c => par c)).length =
            L.length := by
        intro L
        induction L with
        | nil => rfl
        | cons c L ih =>
            cases h : par c <;> simp [List.filter_cons, h] <;> omega
      have hf : ∀ (p : List Bool → Bool) (b : Bool) (L : List (List Bool)),
          ((L.map (b :: ·)).filter p).length = (L.filter (fun c => p (b :: c))).length := by
        intro p b L
        rw [List.filter_map, List.length_map]
        rfl
      have hE : ((allBits (n + 1)).filter (fun c => !par c)).length =
          ((allBits n).filter (fun c => !par c)).length +
            ((allBits n).filter (fun c => par c)).length := by
        simp only [allBits, List.filter_append, List.length_append, hf, par, Bool.false_xor,
          Bool.true_xor, Bool.not_not]
      have hO : ((allBits (n + 1)).filter (fun c => par c)).length =
          ((allBits n).filter (fun c => par c)).length +
            ((allBits n).filter (fun c => !par c)).length := by
        simp only [allBits, List.filter_append, List.length_append, hf, par, Bool.false_xor,
          Bool.true_xor]
      have hs := split (allBits n)
      rw [allBits_length] at hs
      exact ⟨hs, by rw [hE, hs], by rw [hO, Nat.add_comm, hs]⟩

theorem even_sector_card (n : Nat) :
    ((allBits (n + 1)).filter (fun c => !par c)).length = 2 ^ n := (sector_counts n).2.1

theorem odd_sector_card (n : Nat) :
    ((allBits (n + 1)).filter (fun c => par c)).length = 2 ^ n := (sector_counts n).2.2

/-! ## CAR on occupation lists -/

/-- `op false j` is the annihilator `c_j`, `op true j` the creator `c_j*`: they act on mode
`j` (refusing an occupied mode for creation and an empty one for annihilation) with sign
`(-1)^(occupied modes before j)`; the result is `(sign is negative, new list)`. -/
def op (e : Bool) : Nat → List Bool → Option (Bool × List Bool)
  | 0, b :: cs => if b == e then none else some (false, e :: cs)
  | 0, [] => none
  | j + 1, b :: cs =>
      match op e j cs with
      | none => none
      | some (s, d) => some (s ^^ b, b :: d)
  | _ + 1, [] => none

/-- Operator product `f g`: first `g`, then `f`, multiplying the signs. -/
def comp (f g : List Bool → Option (Bool × List Bool)) (c : List Bool) :
    Option (Bool × List Bool) :=
  match g c with
  | none => none
  | some (s, d) =>
      match f d with
      | none => none
      | some (t, d') => some (t ^^ s, d')

/-- Two operator orders cancel on a basis state: both vanish, or they reach the same basis
state with opposite signs. -/
def AntiCancel (p q : Option (Bool × List Bool)) : Prop :=
  (p = none ∧ q = none) ∨ ∃ s d, p = some (s, d) ∧ q = some (!s, d)

/-- Prefix a site to a result. -/
def pre (b : Bool) : Option (Bool × List Bool) → Option (Bool × List Bool)
  | none => none
  | some (s, d) => some (s, b :: d)

theorem op_nil (e : Bool) (j : Nat) : op e j [] = none := by cases j <;> rfl

theorem comp_succ (e1 e2 : Bool) (j k : Nat) (b : Bool) (cs : List Bool) :
    comp (op e1 (j + 1)) (op e2 (k + 1)) (b :: cs) = pre b (comp (op e1 j) (op e2 k) cs) := by
  simp only [comp, op]
  cases h : op e2 k cs with
  | none => rfl
  | some r =>
      obtain ⟨s, d⟩ := r
      simp only [op]
      cases h' : op e1 j d with
      | none => rfl
      | some r' =>
          obtain ⟨t, d'⟩ := r'
          simp only [pre]
          have : ∀ t s b : Bool, ((t ^^ b) ^^ (s ^^ b)) = (t ^^ s) := by decide
          rw [this]

theorem antiCancel_pre {p q : Option (Bool × List Bool)} (b : Bool) (h : AntiCancel p q) :
    AntiCancel (pre b p) (pre b q) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨s, d, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨s, b :: d, rfl, rfl⟩

theorem antiCancel_symm {p q : Option (Bool × List Bool)} (h : AntiCancel p q) :
    AntiCancel q p := by
  rcases h with ⟨rfl, rfl⟩ | ⟨s, d, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨!s, d, rfl, by rw [Bool.not_not]⟩

/-- Mode `0` against mode `k + 1`. -/
theorem car_zero_succ (e1 e2 : Bool) (k : Nat) (b : Bool) (cs : List Bool) :
    AntiCancel (comp (op e1 0) (op e2 (k + 1)) (b :: cs))
      (comp (op e2 (k + 1)) (op e1 0) (b :: cs)) := by
  simp only [comp, op]
  cases h : op e2 k cs with
  | none =>
      left
      cases hb : (b == e1) <;> simp [hb, op, h]
  | some r =>
      obtain ⟨s, d⟩ := r
      cases b <;> cases e1
      · left; simp [op, h]
      · right
        refine ⟨s, true :: d, ?_, ?_⟩
        · simp [op]
        · simp [op, h]
      · right
        refine ⟨!s, false :: d, ?_, ?_⟩
        · simp [op]
        · simp [op, h]
      · left; simp [op, h]

/-- CAR for distinct modes: for any two of `c_j, c_j*, c_k, c_k*` with `j ≠ k`, the two
orders cancel on every basis state. -/
theorem car_anticommute_ne (e1 e2 : Bool) : ∀ (j k : Nat) (c : List Bool), j ≠ k →
    AntiCancel (comp (op e1 j) (op e2 k) c) (comp (op e2 k) (op e1 j) c)
  | j, k, [], _ => by
      left
      constructor <;> simp [comp, op_nil]
  | 0, 0, _ :: _, h => absurd rfl h
  | 0, k + 1, b :: cs, _ => car_zero_succ e1 e2 k b cs
  | j + 1, 0, b :: cs, _ => antiCancel_symm (car_zero_succ e2 e1 j b cs)
  | j + 1, k + 1, b :: cs, h => by
      rw [comp_succ, comp_succ]
      exact antiCancel_pre b (car_anticommute_ne e1 e2 j k cs (fun e => h (by rw [e])))

/-- `c_j^2 = 0` and `(c_j*)^2 = 0`. -/
theorem car_square_zero (e : Bool) : ∀ (j : Nat) (c : List Bool), comp (op e j) (op e j) c = none
  | _, [] => by simp [comp, op_nil]
  | 0, b :: cs => by
      cases b <;> cases e <;> simp [comp, op]
  | j + 1, b :: cs => by
      rw [comp_succ, car_square_zero e j cs]; rfl

/-- `c_j c_j*` and `c_j* c_j` on a basis state: exactly one keeps it, with sign `+1`. -/
theorem car_mixed_eq (e : Bool) : ∀ (j : Nat) (c : List Bool), j < c.length →
    (comp (op e j) (op (!e) j) c = some (false, c) ∧ comp (op (!e) j) (op e j) c = none) ∨
    (comp (op e j) (op (!e) j) c = none ∧ comp (op (!e) j) (op e j) c = some (false, c))
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, b :: cs, _ => by
      cases b <;> cases e <;> simp [comp, op]
  | j + 1, b :: cs, h => by
      rw [comp_succ, comp_succ]
      rcases car_mixed_eq e j cs (by simp at h; omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]; exact ⟨rfl, rfl⟩
      · right; rw [h1, h2]; exact ⟨rfl, rfl⟩

/-- Coefficient of a result at the basis state `t`. -/
def val (p : Option (Bool × List Bool)) (t : List Bool) : Int :=
  match p with
  | none => 0
  | some (s, d) => if d = t then (if s then -1 else 1) else 0

theorem val_antiCancel {p q : Option (Bool × List Bool)} (h : AntiCancel p q) (t : List Bool) :
    val p t + val q t = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨s, d, rfl, rfl⟩
  · rfl
  · simp only [val]
    cases hd : decide (d = t) <;> cases s <;> simp_all

/-- Matrix entries of `{c_j, c_k*} = δ_jk I` (`e = false`) and `{c_j*, c_k} = δ_jk I`
(`e = true`): column `c`, row `t`. -/
theorem car_matrix (e : Bool) (j k : Nat) (c t : List Bool) (hj : j < c.length) :
    val (comp (op e j) (op (!e) k) c) t + val (comp (op (!e) k) (op e j) c) t =
      if j = k ∧ c = t then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rcases car_mixed_eq e j c hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · rw [h1, h2]
      by_cases hct : c = t <;> simp [val, hct]
  · rw [val_antiCancel (car_anticommute_ne e (!e) j k c hjk)]
    simp [hjk]

/-- Matrix entries of `{c_j, c_k} = 0` and `{c_j*, c_k*} = 0`. -/
theorem car_matrix_same (e : Bool) (j k : Nat) (c t : List Bool) :
    val (comp (op e j) (op e k) c) t + val (comp (op e k) (op e j) c) t = 0 := by
  by_cases hjk : j = k
  · subst hjk; rw [car_square_zero]; rfl
  · exact val_antiCancel (car_anticommute_ne e e j k c hjk) t

/-- The number operator `c_j* c_j` is the projector onto occupied mode `j`. -/
theorem number_op : ∀ (j : Nat) (c : List Bool),
    comp (op true j) (op false j) c = if c.getD j false then some (false, c) else none
  | _, [] => by simp [comp, op_nil]
  | 0, b :: cs => by cases b <;> simp [comp, op]
  | j + 1, b :: cs => by
      rw [comp_succ, number_op j cs]
      simp only [List.getD_cons_succ]
      cases cs.getD j false <;> rfl

/-- `c_j*` is the transpose of `c_j` (both have integer entries). -/
theorem low_cre_transpose : ∀ (j : Nat) (c d : List Bool) (s : Bool),
    op false j c = some (s, d) ↔ op true j d = some (s, c)
  | j, [], d, s => by
      rw [op_nil]
      constructor
      · intro h; cases h
      · intro h
        cases j with
        | zero =>
            cases d with
            | nil => cases h
            | cons b ds => cases b <;> simp [op] at h
        | succ j =>
            cases d with
            | nil => cases h
            | cons b ds =>
                simp only [op] at h
                cases h' : op true j ds with
                | none => rw [h'] at h; cases h
                | some r => rw [h'] at h; cases h
  | 0, b :: cs, d, s => by
      cases d with
      | nil => cases b <;> simp [op]
      | cons b' ds => cases b <;> cases b' <;> cases s <;> simp [op, eq_comm]
  | j + 1, b :: cs, d, s => by
      cases d with
      | nil =>
          simp only [op, op_nil]
          constructor
          · intro h
            cases h' : op false j cs with
            | none => rw [h'] at h; cases h
            | some r => rw [h'] at h; cases h
          · intro h; cases h
      | cons b' ds =>
          simp only [op]
          constructor
          · intro h
            cases h' : op false j cs with
            | none => rw [h'] at h; cases h
            | some r =>
                obtain ⟨s', d'⟩ := r
                rw [h'] at h
                simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h
                obtain ⟨hs, hb, hd⟩ := h
                rw [← hd]
                have := (low_cre_transpose j cs d' s').1 h'
                rw [this, ← hb, ← hs]
          · intro h
            cases h' : op true j ds with
            | none => rw [h'] at h; cases h
            | some r =>
                obtain ⟨s', d'⟩ := r
                rw [h'] at h
                simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h
                obtain ⟨hs, hb, hd⟩ := h
                rw [hd] at h'
                have := (low_cre_transpose j cs ds s').2 h'
                rw [this, ← hs, hb]

/-! ## Majoranas to CAR -/

theorem act_consZ (g : Pauli) (k : Fin 4) (b : Bool) (cs : List Bool) :
    act (consZ g) (k, b :: cs) = ((act g (k, cs)).1 + sgn b, b :: (act g (k, cs)).2) := by
  simp only [act, consZ, dot, xorL, Bool.true_and, Bool.false_xor]
  have : ∀ (q p : Fin 4) (u v : Bool), q + p + sgn (u ^^ v) = q + p + sgn v + sgn u := by
    decide
  rw [this]

/-- `2 c_j = γ_(2j) + i γ_(2j+1)` on each basis state: the two Majoranas reach the same basis
state; their phases cancel when `c_j` vanishes, and add to `2 (-1)^s` when `c_j` gives sign
`s`. -/
theorem two_lowering : ∀ (n j : Nat) (c : List Bool), j < n → c.length = n →
    (act (jw n (2 * j)) (0, c)).2 = (act (jw n (2 * j + 1)) (0, c)).2 ∧
    match op false j c with
    | none => (act (jw n (2 * j + 1)) (0, c)).1 + 1 = (act (jw n (2 * j)) (0, c)).1 + 2
    | some (s, d) => d = (act (jw n (2 * j)) (0, c)).2 ∧
        (act (jw n (2 * j)) (0, c)).1 = sgn s ∧
        (act (jw n (2 * j + 1)) (0, c)).1 + 1 = (act (jw n (2 * j)) (0, c)).1
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, _, [], _, hc => absurd hc.symm (Nat.succ_ne_zero _)
  | n + 1, 0, b :: cs, _, hc => by
      have hcs : cs.length = n := Nat.succ.inj hc
      have hx : xorL (List.replicate n false) cs = cs := by
        rw [← hcs]; exact xorL_zero_left cs
      simp only [Nat.mul_zero, Nat.zero_add, jw, act, dot, xorL, dot_zero_left, hx]
      cases b <;> simp (config := { decide := true }) [op, sgn]
  | n + 1, j + 1, b :: cs, hj, hc => by
      have hcs : cs.length = n := Nat.succ.inj hc
      have e1 : 2 * (j + 1) = 2 * j + 2 := by omega
      have e2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [e2, e1]
      simp only [jw]
      rw [act_consZ, act_consZ]
      obtain ⟨ih1, ih2⟩ := two_lowering n j cs (by omega) hcs
      refine ⟨by rw [ih1], ?_⟩
      simp only [op]
      revert ih2
      cases op false j cs with
      | none =>
          intro ih2
          have : ∀ (p q : Fin 4) (u : Bool), q + 1 = p + 2 → q + sgn u + 1 = p + sgn u + 2 := by
            decide
          exact this _ _ _ ih2
      | some r =>
          obtain ⟨s, d⟩ := r
          intro ih2
          obtain ⟨hd, hp, hq⟩ := ih2
          refine ⟨by rw [hd], ?_, ?_⟩
          · rw [hp]
            have : ∀ (s u : Bool), sgn s + sgn u = sgn (s ^^ u) := by decide
            exact this _ _
          · have : ∀ (p q : Fin 4) (u : Bool), q + 1 = p → q + sgn u + 1 = p + sgn u := by decide
            exact this _ _ _ hq

/-- `2 c_j* = γ_(2j) - i γ_(2j+1)` on each basis state (`i^3 = -i`). -/
theorem two_raising : ∀ (n j : Nat) (c : List Bool), j < n → c.length = n →
    (act (jw n (2 * j)) (0, c)).2 = (act (jw n (2 * j + 1)) (0, c)).2 ∧
    match op true j c with
    | none => (act (jw n (2 * j + 1)) (0, c)).1 + 3 = (act (jw n (2 * j)) (0, c)).1 + 2
    | some (s, d) => d = (act (jw n (2 * j)) (0, c)).2 ∧
        (act (jw n (2 * j)) (0, c)).1 = sgn s ∧
        (act (jw n (2 * j + 1)) (0, c)).1 + 3 = (act (jw n (2 * j)) (0, c)).1
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, _, [], _, hc => absurd hc.symm (Nat.succ_ne_zero _)
  | n + 1, 0, b :: cs, _, hc => by
      have hcs : cs.length = n := Nat.succ.inj hc
      have hx : xorL (List.replicate n false) cs = cs := by
        rw [← hcs]; exact xorL_zero_left cs
      simp only [Nat.mul_zero, Nat.zero_add, jw, act, dot, xorL, dot_zero_left, hx]
      cases b <;> simp (config := { decide := true }) [op, sgn]
  | n + 1, j + 1, b :: cs, hj, hc => by
      have hcs : cs.length = n := Nat.succ.inj hc
      have e1 : 2 * (j + 1) = 2 * j + 2 := by omega
      have e2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [e2, e1]
      simp only [jw]
      rw [act_consZ, act_consZ]
      obtain ⟨ih1, ih2⟩ := two_raising n j cs (by omega) hcs
      refine ⟨by rw [ih1], ?_⟩
      simp only [op]
      revert ih2
      cases op true j cs with
      | none =>
          intro ih2
          have : ∀ (p q : Fin 4) (u : Bool), q + 3 = p + 2 → q + sgn u + 3 = p + sgn u + 2 := by
            decide
          exact this _ _ _ ih2
      | some r =>
          obtain ⟨s, d⟩ := r
          intro ih2
          obtain ⟨hd, hp, hq⟩ := ih2
          refine ⟨by rw [hd], ?_, ?_⟩
          · rw [hp]
            have : ∀ (s u : Bool), sgn s + sgn u = sgn (s ^^ u) := by decide
            exact this _ _
          · have : ∀ (p q : Fin 4) (u : Bool), q + 3 = p → q + sgn u + 3 = p + sgn u := by decide
            exact this _ _ _ hq

/-- The power `i^p` in `Z[i]`. -/
def unitG : Fin 4 → GaussInt
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | 3 => ⟨0, -1⟩

/-- `i^p + i^(q+k)` in `Z[i]`. -/
def coeff (k p q : Fin 4) : GaussInt := ⟨(unitG p).re + (unitG (q + k)).re,
  (unitG p).im + (unitG (q + k)).im⟩

/-- Entry of `2 c_j` (`k = 1`) or `2 c_j*` (`k = 3`) read from an operator result. -/
def twice (p : Option (Bool × List Bool)) : GaussInt :=
  match p with
  | none => ⟨0, 0⟩
  | some (s, _) => if s then ⟨-2, 0⟩ else ⟨2, 0⟩

/-- `2 c_j = γ_(2j) + i γ_(2j+1)` in `Z[i]` on every basis state of length `n`: the entry
and the target basis state agree. -/
theorem lowering_gauss (n j : Nat) (c : List Bool) (hj : j < n) (hc : c.length = n) :
    (act (jw n (2 * j)) (0, c)).2 = (act (jw n (2 * j + 1)) (0, c)).2 ∧
    coeff 1 (act (jw n (2 * j)) (0, c)).1 (act (jw n (2 * j + 1)) (0, c)).1 =
      twice (op false j c) ∧
    ∀ s d, op false j c = some (s, d) → d = (act (jw n (2 * j)) (0, c)).2 := by
  refine ⟨(two_lowering n j c hj hc).1, ?_⟩
  have h := (two_lowering n j c hj hc).2
  revert h
  cases op false j c with
  | none =>
      intro h
      have : ∀ p q : Fin 4, q + 1 = p + 2 → coeff 1 p q = ⟨0, 0⟩ := by decide
      exact ⟨this _ _ h, fun _ _ e => absurd e (by simp)⟩
  | some r =>
      obtain ⟨s, d⟩ := r
      intro h
      obtain ⟨hd, hp, hq⟩ := h
      have : ∀ (p q : Fin 4) (s : Bool), p = sgn s → q + 1 = p →
          coeff 1 p q = (if s then ⟨-2, 0⟩ else ⟨2, 0⟩) := by decide
      refine ⟨this _ _ _ hp hq, fun s' d' e => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.2]; exact hd

/-- `2 c_j* = γ_(2j) - i γ_(2j+1)` in `Z[i]`. -/
theorem raising_gauss (n j : Nat) (c : List Bool) (hj : j < n) (hc : c.length = n) :
    (act (jw n (2 * j)) (0, c)).2 = (act (jw n (2 * j + 1)) (0, c)).2 ∧
    coeff 3 (act (jw n (2 * j)) (0, c)).1 (act (jw n (2 * j + 1)) (0, c)).1 =
      twice (op true j c) ∧
    ∀ s d, op true j c = some (s, d) → d = (act (jw n (2 * j)) (0, c)).2 := by
  refine ⟨(two_raising n j c hj hc).1, ?_⟩
  have h := (two_raising n j c hj hc).2
  revert h
  cases op true j c with
  | none =>
      intro h
      have : ∀ p q : Fin 4, q + 3 = p + 2 → coeff 3 p q = ⟨0, 0⟩ := by decide
      exact ⟨this _ _ h, fun _ _ e => absurd e (by simp)⟩
  | some r =>
      obtain ⟨s, d⟩ := r
      intro h
      obtain ⟨hd, hp, hq⟩ := h
      have : ∀ (p q : Fin 4) (s : Bool), p = sgn s → q + 3 = p →
          coeff 3 p q = (if s then ⟨-2, 0⟩ else ⟨2, 0⟩) := by decide
      refine ⟨this _ _ _ hp hq, fun s' d' e => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.2]; exact hd

/-! ## Decided fixtures: words, one mode, the first-failure scan, the stringless family -/

/-- The strings are the legacy words `Z^(j) X I^(n-j-1)`, `Z^(j) Y I^(n-j-1)` for `n = 3`. -/
theorem jw_words :
    jw 3 0 = ofWord [.X, .I, .I] ∧ jw 3 1 = ofWord [.Y, .I, .I] ∧
    jw 3 2 = ofWord [.Z, .X, .I] ∧ jw 3 3 = ofWord [.Z, .Y, .I] ∧
    jw 3 4 = ofWord [.Z, .Z, .X] ∧ jw 3 5 = ofWord [.Z, .Z, .Y] ∧
    parityString 3 = ofWord [.Z, .Z, .Z] := by decide

theorem one_mode_fixture :
    jw 1 0 = ofWord [.X] ∧ jw 1 1 = ofWord [.Y] ∧ parityProd 1 = ofWord [.Z] ∧
    act (parityProd 1) (0, [false]) = (0, [false]) ∧
    act (parityProd 1) (0, [true]) = (2, [true]) := by decide

/-- The pair `(a, b)`, `a ≤ b`, of the first failing Clifford relation, scanning
`(0,0), (0,1), …` as the legacy does; `none` when every pair holds. -/
def firstFailure (g : List Pauli) (n : Nat) : Option (Nat × Nat) :=
  let idx := List.range g.length
  let pairs := idx.flatMap (fun a => (idx.filter (fun b => a ≤ b)).map (fun b => (a, b)))
  pairs.find? (fun ab =>
    let p := g.getD ab.1 (ident n)
    let q := g.getD ab.2 (ident n)
    if ab.1 = ab.2 then mul p q != ident n else !(symp p q))

/-- The `2n` Majoranas on `n` modes. -/
def majoranas (n : Nat) : List Pauli := (List.range (2 * n)).map (jw n)

theorem clifford_failure_none :
    firstFailure (majoranas 1) 1 = none ∧ firstFailure (majoranas 2) 2 = none ∧
    firstFailure (majoranas 3) 3 = none ∧ firstFailure (majoranas 4) 4 = none := by decide

/-- The family `X I, Y I, I X, I Y` without Jordan-Wigner strings. -/
def stringless : List Pauli :=
  [ofWord [.X, .I], ofWord [.Y, .I], ofWord [.I, .X], ofWord [.I, .Y]]

theorem stringless_first_failure :
    firstFailure stringless 2 = some (0, 2) ∧
    mul (ofWord [.I, .X]) (ofWord [.X, .I]) = mul (ofWord [.X, .I]) (ofWord [.I, .X]) := by
  decide

/-! ## Decided fixtures: integer matrices -/

/-- 2x2 integer matrix `[[a, b], [c, d]]`. -/
structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def M2.mul (m n : M2) : M2 :=
  ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d, m.c * n.a + m.d * n.c, m.c * n.b + m.d * n.d⟩
def M2.add (m n : M2) : M2 := ⟨m.a + n.a, m.b + n.b, m.c + n.c, m.d + n.d⟩
def M2.sub (m n : M2) : M2 := ⟨m.a - n.a, m.b - n.b, m.c - n.c, m.d - n.d⟩
def M2.tr (m : M2) : Int := m.a + m.d
def M2.det (m : M2) : Int := m.a * m.d - m.b * m.c
def M2.T (m : M2) : M2 := ⟨m.a, m.c, m.b, m.d⟩
def M2.zero : M2 := ⟨0, 0, 0, 0⟩
def M2.one : M2 := ⟨1, 0, 0, 1⟩

/-- One-mode CAR over `Int`: `c = [[0, 1], [0, 0]]`, `c* = [[0, 0], [1, 0]]`. -/
theorem single_mode_car :
    let c : M2 := ⟨0, 1, 0, 0⟩
    let cs : M2 := ⟨0, 0, 1, 0⟩
    let N := cs.mul c
    cs = c.T ∧ c.mul c = M2.zero ∧ cs.mul cs = M2.zero ∧ (c.mul cs).add (cs.mul c) = M2.one ∧
    N.mul N = N ∧ N.tr = 1 ∧ N.det = 0 := by decide

/-- Parity superselection is not forced by one-mode CAR: `J = 2 rho` is the all-ones matrix. -/
theorem superselection_countermodel :
    let P : M2 := ⟨1, 0, 0, -1⟩
    let J : M2 := ⟨1, 1, 1, 1⟩
    J.T = J ∧ J.tr = 2 ∧ J.mul J = ⟨2, 2, 2, 2⟩ ∧ J = ⟨1 * 1, 1 * 1, 1 * 1, 1 * 1⟩ ∧
    (P.mul J).sub (J.mul P) = ⟨0, 2, -2, 0⟩ ∧ (P.mul J).sub (J.mul P) ≠ M2.zero ∧
    P.mul P = M2.one := by decide

/-- `J = w w^T` with `w = (1, 1)`, so `v^T J v = (v_0 + v_1)^2 ≥ 0` for every integer vector. -/
theorem rho_psd (v0 v1 : Int) :
    v0 * (v0 + v1) + v1 * (v0 + v1) = (v0 + v1) * (v0 + v1) ∧
    0 ≤ v0 * (v0 + v1) + v1 * (v0 + v1) := by
  have e : v0 * (v0 + v1) + v1 * (v0 + v1) = (v0 + v1) * (v0 + v1) := by
    rw [← Int.add_mul]
  refine ⟨e, ?_⟩
  rw [e]
  rcases Int.le_total 0 (v0 + v1) with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

/-- Occupation list of a basis index, the first mode as the most significant bit. -/
def bitsMSB : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, r => (r / 2 ^ n % 2 == 1) :: bitsMSB n r

/-- Dense matrix of an operator on `n` modes, rows and columns indexed by `0..2^n - 1`. -/
def matOf (n : Nat) (f : List Bool → Option (Bool × List Bool)) : List (List Int) :=
  (List.range (2 ^ n)).map (fun r => (List.range (2 ^ n)).map (fun s =>
    val (f (bitsMSB n s)) (bitsMSB n r)))

def matT (m : List (List Int)) (k : Nat) : List (List Int) :=
  (List.range k).map (fun i => (List.range k).map (fun j => (m.getD j []).getD i 0))

def matMul (m p : List (List Int)) (k : Nat) : List (List Int) :=
  (List.range k).map (fun i => (List.range k).map (fun j =>
    (List.range k).foldl (fun acc l => acc + (m.getD i []).getD l 0 * (p.getD l []).getD j 0) 0))

def matAdd (m p : List (List Int)) (k : Nat) : List (List Int) :=
  (List.range k).map (fun i => (List.range k).map (fun j =>
    (m.getD i []).getD j 0 + (p.getD i []).getD j 0))

def matId (k : Nat) : List (List Int) :=
  (List.range k).map (fun i => (List.range k).map (fun j => if i = j then 1 else 0))

def matZero (k : Nat) : List (List Int) := (List.range k).map (fun _ => List.replicate k 0)

def matTr (m : List (List Int)) (k : Nat) : Int :=
  (List.range k).foldl (fun acc i => acc + (m.getD i []).getD i 0) 0

/-- The two-mode matrices of the TFQM Python check (`c1[0][2] = c1[1][3] = 1`,
`c2[0][1] = 1`, `c2[2][3] = -1`). -/
def tfqmC1 : List (List Int) := [[0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0]]
def tfqmC2 : List (List Int) := [[0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, -1], [0, 0, 0, 0]]

/-- The one-mode sign-rule matrices are the 2x2 matrices of `single_mode_car`. -/
theorem one_mode_matrix :
    matOf 1 (op false 0) = [[0, 1], [0, 0]] ∧ matOf 1 (op true 0) = [[0, 0], [1, 0]] := by
  decide

/-- Pinned sign-rule values: the sign is the parity of the occupied modes before `j`. -/
theorem op_fixtures :
    op false 1 [true, true, false] = some (true, [true, false, false]) ∧
    op true 2 [true, true, false] = some (false, [true, true, true]) ∧
    op true 1 [true, false, true] = some (true, [true, true, true]) ∧
    op false 2 [false, true, true] = some (true, [false, true, false]) ∧
    op false 0 [false, true] = none ∧ op true 1 [false, true] = none := by decide

/-- Composition reads as the matrix product on two modes, for every pair of the four
operators `c_0, c_1, c_0*, c_1*`. -/
theorem matOf_comp_two :
    ∀ e f : Bool, ∀ j k : Fin 2,
      matOf 2 (comp (op e j.val) (op f k.val)) =
        matMul (matOf 2 (op e j.val)) (matOf 2 (op f k.val)) 4 := by decide +kernel

/-- The same reading on three modes, for every pair of the six operators. -/
theorem matOf_comp_three :
    ∀ e f : Bool, ∀ j k : Fin 3,
      matOf 3 (comp (op e j.val) (op f k.val)) =
        matMul (matOf 3 (op e j.val)) (matOf 3 (op f k.val)) 8 := by decide +kernel

theorem two_mode_car :
    matOf 2 (op false 0) = tfqmC1 ∧ matOf 2 (op false 1) = tfqmC2 ∧
    matOf 2 (op true 0) = matT tfqmC1 4 ∧ matOf 2 (op true 1) = matT tfqmC2 4 ∧
    matMul tfqmC1 tfqmC1 4 = matZero 4 ∧ matMul tfqmC2 tfqmC2 4 = matZero 4 ∧
    matMul (matT tfqmC1 4) (matT tfqmC1 4) 4 = matZero 4 ∧
    matMul (matT tfqmC2 4) (matT tfqmC2 4) 4 = matZero 4 ∧
    matAdd (matMul tfqmC1 (matT tfqmC1 4) 4) (matMul (matT tfqmC1 4) tfqmC1 4) 4 = matId 4 ∧
    matAdd (matMul tfqmC2 (matT tfqmC2 4) 4) (matMul (matT tfqmC2 4) tfqmC2 4) 4 = matId 4 ∧
    matAdd (matMul tfqmC1 (matT tfqmC2 4) 4) (matMul (matT tfqmC2 4) tfqmC1 4) 4 = matZero 4 ∧
    matAdd (matMul tfqmC1 tfqmC2 4) (matMul tfqmC2 tfqmC1 4) 4 = matZero 4 ∧
    matMul (matMul (matT tfqmC1 4) (matT tfqmC2 4) 4) (matT tfqmC1 4) 4 = matZero 4 ∧
    matTr (matAdd (matMul (matT tfqmC1 4) tfqmC1 4) (matMul (matT tfqmC2 4) tfqmC2 4) 4) 4 = 4 := by
  decide

/-! ## Occupation masks (TFQM `fock.rs`) -/

/-- Occupation list of a mask, bit `i` read as mode `i`. -/
def bitsLSB : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, m => (m % 2 == 1) :: bitsLSB n (m / 2)

/-- Number of occupied sites strictly before `site` (`preceding_count`). -/
def preceding (mask site : Nat) : Nat := ((bitsLSB site mask).filter id).length

/-- `car_annihilate` on one spin species: `(sign, new mask)` or a refusal. -/
def carAnn (mask site : Nat) : Option (Int × Nat) :=
  if mask / 2 ^ site % 2 == 1 then
    some (if preceding mask site % 2 == 1 then -1 else 1, mask - 2 ^ site)
  else none

/-- `car_create` on one spin species. -/
def carCre (mask site : Nat) : Option (Int × Nat) :=
  if mask / 2 ^ site % 2 == 1 then none
  else some (if preceding mask site % 2 == 1 then -1 else 1, mask + 2 ^ site)

/-- The mask rule is the list rule: for four sites and every mask, annihilation and creation
agree in refusal, sign and target. -/
theorem mask_rule_matches :
    ∀ m : Fin 16, ∀ i : Fin 4,
      (match carAnn m.val i.val, op false i.val (bitsLSB 4 m.val) with
       | none, none => true
       | some (s, m'), some (t, d) => (s == (if t then -1 else 1)) && (bitsLSB 4 m' == d)
       | _, _ => false) = true ∧
      (match carCre m.val i.val, op true i.val (bitsLSB 4 m.val) with
       | none, none => true
       | some (s, m'), some (t, d) => (s == (if t then -1 else 1)) && (bitsLSB 4 m' == d)
       | _, _ => false) = true := by decide

/-- `c_k* c_i* |0⟩` on masks: create `i`, then `k`, multiplying the signs. -/
def twoCre (i k : Nat) : Option (Int × Nat) :=
  match carCre 0 i with
  | none => none
  | some (s, m) =>
      match carCre m k with
      | none => none
      | some (t, m') => some (s * t, m')

/-- The TFQM CAR test: `c_1* c_0* |0⟩ = - c_0* c_1* |0⟩`, and the two refusals. -/
theorem fock_sign_fixtures :
    carCre 0 0 = some (1, 1) ∧ carCre 1 1 = some (-1, 3) ∧
    carCre 0 1 = some (1, 2) ∧ carCre 2 0 = some (1, 3) ∧
    twoCre 0 1 = some (-1, 3) ∧ twoCre 1 0 = some (1, 3) ∧
    carAnn 3 0 = some (1, 2) ∧ carCre 2 1 = none ∧ carAnn 2 0 = none := by decide

/-! ## Star graph `K_(1,3)`: exchange sign of two fermions on a tree -/

def starMasks : List Nat := [6, 5, 12, 9, 10, 3, 6]
def starHops : List (Nat × Nat) := [(1, 0), (0, 3), (2, 0), (0, 1), (3, 0), (0, 2)]

/-- CAR hop sign `c_dst* c_src` on a mask: `(sign, new mask)`. -/
def hop (mask src dst : Nat) : Option (Int × Nat) :=
  match carAnn mask src with
  | none => none
  | some (s, m) =>
      match carCre m dst with
      | none => none
      | some (t, m') => some (s * t, m')

def popcount4 (m : Nat) : Nat := ((bitsLSB 4 m).filter id).length

theorem star_exchange :
    (List.range 6).map (fun i => hop (starMasks.getD i 0) (starHops.getD i (0, 0)).1
      (starHops.getD i (0, 0)).2) =
      [some (1, 5), some (-1, 12), some (1, 9), some (1, 10), some (-1, 3), some (-1, 6)] ∧
    starMasks.getD 6 0 = starMasks.getD 0 0 ∧
    (starMasks.take 6).Nodup ∧
    (starMasks.take 6).all (fun m => popcount4 m == 2) = true ∧
    ((List.range 16).filter (fun m => popcount4 m == 2)).length = 6 ∧
    ((List.range 6).filterMap (fun i => (hop (starMasks.getD i 0) (starHops.getD i (0, 0)).1
      (starHops.getD i (0, 0)).2).map Prod.fst)).foldl (· * ·) 1 = -1 := by decide

theorem star_is_tree :
    starHops.all (fun h => h.1 == 0 || h.2 == 0) = true ∧
    [1, 2, 3].all (fun v => starHops.any (fun h => h.1 == v || h.2 == v)) = true ∧
    (starHops.map (fun h => h.1 + h.2)).eraseDups.length = 3 := by decide

/-- A vertex gauge `g` enters every edge of a 6-cycle at both endpoints, so the parity sum of
the hop signs `(0, 1, 0, 0, 1, 1)` is unchanged by all 64 gauges (none removes it). -/
theorem star_gauge_invariant : ∀ g0 g1 g2 g3 g4 g5 : Bool,
    ((false ^^ g0 ^^ g1) ^^ (true ^^ g1 ^^ g2) ^^ (false ^^ g2 ^^ g3) ^^
      (false ^^ g3 ^^ g4) ^^ (true ^^ g4 ^^ g5) ^^ (true ^^ g5 ^^ g0)) = true := by decide

/-- One hard-core step on a graph given by `adj`: exactly one particle moves along an edge. -/
def stepOn (adj : Nat → Nat → Bool) (p q : Nat × Nat) : Bool :=
  (p.1 == q.1 && adj p.2 q.2) || (p.2 == q.2 && adj p.1 q.1)

def starAdj (u v : Nat) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) || (v == 0 && (u == 1 || u == 2 || u == 3))

def yTraj : List (Nat × Nat) := [(1, 2), (0, 2), (3, 2), (3, 0), (3, 1), (0, 1), (2, 1)]

/-- The legacy Y-junction trajectory: collision-free, star steps, exchanged; its unordered
configurations are the star masks, so its CAR exchange sign is the product `-1` above. -/
theorem y_junction_exchange :
    yTraj.all (fun p => p.1 != p.2) = true ∧
    (List.range 6).all (fun i => stepOn starAdj (yTraj.getD i (0, 0))
      (yTraj.getD (i + 1) (0, 0))) = true ∧
    (yTraj.getD 6 (0, 0)) = ((yTraj.getD 0 (0, 0)).2, (yTraj.getD 0 (0, 0)).1) ∧
    yTraj.map (fun p => 2 ^ p.1 + 2 ^ p.2) = starMasks := by decide

/-- A path-graph step: one particle moves by one site, the other stays. -/
def PathStep (p q : Nat × Nat) : Prop :=
  (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1)) ∨ (p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1))

/-- Path steps between collision-free configurations. -/
def ValidPath : List (Nat × Nat) → Prop
  | [] => True
  | [p] => p.1 ≠ p.2
  | p :: q :: r => p.1 ≠ p.2 ∧ PathStep p q ∧ ValidPath (q :: r)

/-- On a path graph two hard-core particles keep their order, so they cannot exchange. -/
theorem path_order_preserved : ∀ (p : Nat × Nat) (r : List (Nat × Nat)),
    ValidPath (p :: r) → p.1 < p.2 → ∀ t ∈ p :: r, t.1 < t.2
  | p, [], _, hp, t, ht => by
      simp only [List.mem_singleton] at ht; rw [ht]; exact hp
  | p, q :: r, hv, hp, t, ht => by
      obtain ⟨_, hs, hrest⟩ := hv
      have hq1 : q.1 ≠ q.2 := by
        cases r with
        | nil => exact hrest
        | cons _ _ => exact hrest.1
      have hq : q.1 < q.2 := by
        unfold PathStep at hs
        omega
      rcases List.mem_cons.1 ht with h | h
      · rw [h]; exact hp
      · exact path_order_preserved q r hrest hq t h

theorem path_no_exchange (a b : Nat) (r : List (Nat × Nat)) (hab : a < b)
    (hv : ValidPath ((a, b) :: r)) : (b, a) ∉ (a, b) :: r := by
  intro h
  have := path_order_preserved (a, b) r hv hab (b, a) h
  simp only at this
  omega

end WitnessedDifference.CarJordanWigner
