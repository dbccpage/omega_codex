import WitnessedDifference.RelativePhaseWitness
import WitnessedDifference.FiniteCommutatorTrace
import WitnessedDifference.PauliStrings

/-!
# Weyl-Heisenberg in dimension 3, the qutrit discrete Wigner function, the characteristic-p CCR and Sp(2, F2)

Sources (read-only, reconstructed, not copied):
* PFP (proposal_fidelity_protocol_pfp) at revision `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_lie_theory/src/heisenberg.rs` (the displacement `D(a,b) = tau^(ab) X^a Z^b`,
  `displaced_parity`, `reconstruct_operator`, `prime_characteristic_ccr`),
  `code/rust/tests/core_lie_theory/heisenberg.rs` (the dagger, product and orthogonality laws,
  spanning, the characteristic-p replay),
  `code/rust/core_lie_theory/src/pauli_symplectic.rs` (`generate_sp2_f2`, `preserves_form`),
  `code/rust/tests/core_lie_theory/clifford_regression.rs` (the order 6),
  `code/rust/core_quantum_physics/src/wigner.rs` (phase-point operators as displaced parities)
  and `code/rust/core_quantum_physics/src/quantum_import_finite_maps/finite_qm_expressibility_and_measurement.rs`
  (`wigner_phase_point_z3`, `build_qutrit_mubs`, the magic state `(1, 1, -1)`).
* TFQM (theory_of_finite_quantum_mechanics) at revision
  `127b1519ded2786543d727ecb666dcdf079c1795`: `lean4/WeylCommutant.lean`
  (`clock_shift_commutant_scalar`, stated there with a weakened shift hypothesis and `grind`),
  `code/rust/quality/category_homology/proofs/BraidTensorActions.lean`
  (`run_append`, `reachable_mul`, `closed_exploration_exact`, Mathlib), `code/python/src/qm/page_wootters.py`
  (`wigner_phase_point_operator_z3`, the state `|0> - |1>`),
  `code/python/src/qm/weyl_ccr_residual.py` (`char_p_weyl_representation`) and
  `dag/derivations/10_finite_qm_core/sources/finite_quantum_mechanics_proofs.md` section 4.1.

Layer: formal distinction (exact identities of explicit matrices over `Z[omega]`, `Int` and
`Fin p`) and structural obstruction (commutant scalarity; the characteristic-p boundary of the
trace obstruction). Nothing here is an operational specification, a performed witnessing, a
statement about a physical system, or a statement about a continuum or real-valued version.

Carriers. `Eis` (`Z[omega]` as `Int x Int` with `omega^2 = -1 - omega`) with `eAdd`, `eMul`
from `RelativePhaseWitness` (DER-173); `EMat`, 3 x 3 matrices over `Eis`; `Mat n`, `mul`,
`comm`, `trace`, `scalarId`, `fsum` and `no_ccr` from `FiniteCommutatorTrace` (DER-113);
`Pauli` and `symp` from `PauliStrings`.

Content.

A. Weyl pair in dimension 3. `shift` (`X e_j = e_(j+1)`), `clock` (`Z e_j = omega^j e_j`),
`disp a b` with entries `tau^(ab) omega^(bc)` at `(c + a, c)`, `tau = omega^2` (so `tau^2 = omega`).
`weyl_relation` (`Z X = omega X Z`, `X^3 = Z^3 = I`), `disp_factor` (`disp a b = tau^(ab) X^a Z^b`),
`disp_dagger` (`D(a,b)* = D(-a,-b)`), `disp_product` (`D(a,b) D(c,e) = tau^(bc - ae) D(a+c, b+e)`,
all 81 label pairs), `disp_trace_orthogonality` (`Tr(D(a,b)* D(c,e)) = 3 delta`) and
`disp_span_units` (each matrix unit `E` satisfies `3 E = sum_(a,b) Tr(D(a,b)* E) D(a,b)`, so the
nine displacements span the 3 x 3 matrices over `Z[omega][1/3]`).

B. Commutant. `weyl_commutant_scalar`: a 3 x 3 matrix over `Eis` commuting with `clock` and
`shift` is scalar. `clock_shift_commutant_scalar`: for every `n`, an `(n+1) x (n+1)` `Int`
matrix commuting (as a matrix product) with a diagonal matrix of distinct entries and with the
cyclic shift is scalar; the sums are evaluated by `fsum_single` (a sum supported on one index)
and `fsum_zero`. Each hypothesis is needed: `weyl_commutant_needs_clock` (`shift` itself),
`weyl_commutant_needs_shift` (`clock` itself), `commutant_needs_distinct` (a constant clock
and the shift on two points), `commutant_needs_shift` (`diag(0, 1)`).

C. Qutrit phase space. `ppo q p` has entries `omega^(p(x - y))` where `x + y = 2q mod 3`.
`ppo_displaced_parity` (`A(q,p) = D(q,p) P D(q,p)*` with the parity `P`), `ppo_laws` (Hermitian,
`A^2 = I`, trace 1), `ppo_orthogonality` (`Tr(A(u) A(v)) = 3 delta`), `ppo_resolution`
(`sum_u A(u) = 3 I`), `ppo_marginals` (`sum_p A(q,p) = 3 |q><q|`). For a vector `psi` over
`Eis`, `wnum psi q p = <psi| A(q,p) |psi>`; the Wigner value is `W = wnum / (3 <psi|psi>)`, so
the statements are the cleared forms. `stab` lists the 12 stabilizer vectors (three basis
vectors and `omega^(s x^2 + k x)`); `stabilizer_mubs`: they form four mutually unbiased bases
(cleared overlap `3 |<psi|phi>|^2 = <psi|psi> <phi|phi>` across bases, orthogonality within).
`stabilizer_wigner`: every stabilizer `wnum` is real, equals `0` or `<psi|psi>`, and the nine
values sum to `3 <psi|psi>`; so each stabilizer Wigner function is nonnegative, takes the
value `1/3` where it is nonzero, and sums to 1. `magic_wigner` (`psi = (1, 1, -1)`, norm 3):
the table of numerators `(-1, 2, 2; -1, 2, 2; 3, 0, 0)`, so `W(0,0) = W(1,0) = -1/9`, and the
cleared sum of absolute values `wabs` is 13 against the cleared total 9, with difference 4
(`sum |W| - 1 = 4/9`). `minus_wigner` (`psi = (1, -1, 0)`, norm 2): `wnum = -2` at `(2, 0)` and
`1` elsewhere, so `W(2,0) = -1/3`; `wabs` is 10 against 6, difference 4 (`sum |W| - 1 = 2/3`).

D. Characteristic p. `derivM p` (`D x^c = c x^(c-1)`) and `multM p` (`X x^c = x^(c+1)`,
`x^p = 0`) over `Int`. `charp_commutator`: for every `p >= 1`, `D X - X D = I - p E_(p-1,p-1)`
over `Int`. `charp_ccr_mod`: every entry of `D X - X D - I` is divisible by `p`, so in
`Z/p` the relation `[D, X] = I` holds in dimension `p`. `charp_trace` checks it against
`trace_commutator`. `charp_sharpness`: over `Int` no `p x p` pair has `[Q, P] = I` (`no_ccr`),
while modulo `p` the pair `(D, X)` does. `ccr_mod_instances`: the same relation computed in
`Fin p` arithmetic for `p = 2, 3, 4, 5, 6` (composite moduli included). Hence the
hypothesis "characteristic 0" of the trace obstruction (more exactly: `n` not a zero divisor)
is needed. `ccr_residual_trace` and `ccr_residual_diag_l1`: for every `Int` pair and every
`lambda`, `R = QP - PQ - lambda I` has `Tr R = -n lambda` and `n |lambda| <= sum_i |R_ii|`.

E. Closed exploration and Sp(2, F2). For any type with an operation `op` and a unit, `run`,
`Reachable` (words over a generator list), `run_append`, `reachable_mul` (under associativity
and a right unit) and `closed_exploration_exact`: a list containing the unit, closed under right
multiplication by the generators and consisting of reachable elements has exactly the
reachable elements as members. `sp2_census`: of the 16 matrices over `Bool`, exactly the six of
`sp2List` preserve the symplectic form `x z' + z x'`; `sp2_generated`: the elements reachable
from the generators `H = [[0,1],[1,0]]`, `S = [[1,0],[1,1]]` are exactly these six (BFS closure
is exact by `closed_exploration_exact`); `sp2_inverses`: every element has finite order 1, 2
or 3 (the finite-inverse property, decided); `sp2_preserves_symp`: each element preserves
`PauliStrings.symp` on one-site Pauli labels.

Admissions, by name: `S0_lean_core_host`; the chosen carriers (`Eis` pairs for `Z[omega]`,
`Int` matrices, `Fin p` arithmetic, `Bool` matrices for F2); the conventions `X e_j = e_(j+1)`,
`Z e_j = omega^j e_j`, `tau = omega^2`, `Y = i X Z` for the Pauli labels; the reading of a
Wigner value as `wnum / (3 <psi|psi>)` (cleared denominators, rational data only); `DecidableEq`
on the carriers.

Restated. (1) The legacy states commutant scalarity over every field with a hypothesis on the
diagonal only (`A_(i+1,i+1) = A_(i,i)`); here the hypothesis is commutation with the actual
cyclic shift as a matrix product, over `Int` for every `n`, and over `Z[omega]` with the actual
Weyl clock for `n = 3`. (2) The legacy states the characteristic-p countermodel for a prime
`p`; the computation needs no primality: `charp_ccr_mod` holds for every `p >= 1` and the
instances include `p = 4, 6`. (3) The legacy `[D, X] = I` mod `p` is carried with its integer
form `I - p E_(p-1,p-1)`, which shows where `no_ccr` bites. (4) The legacy "total negativity
4/9" of the magic state is `sum |W| - 1`; its negative values sum to `-2/9`. (5) Sp(2, F2) is
both filtered from all 16 matrices and closed from the two generators.

Left out (Python check `scripts/check_weyl_heisenberg_wigner.py`, or not carried): odd `d`
other than 3, the even-d label period `2d`, Sp(4, F2) = 720, the 192-element one-qubit Clifford
group and its 32-element fibres, the finite Heisenberg group law, the Weyl intertwiner
reconstruction, the Gross phase space at `p = 5`, the twisted group algebra centers and the
d = 6 cyclic Weyl classes are Python replays. The finite Stone-von Neumann census of the
sources is a declared formula and is not carried. Irreducibility in the sense of Schur's
lemma is not derived; only the commutant statement is. No minimum is claimed except the
lower bound `ccr_residual_diag_l1`: task, approximate `[Q, P] = lambda I` by `n x n` `Int`
matrices; comparison class, every pair `Q, P`; cost measure, the sum of absolute diagonal
entries of the residual.
-/

namespace WitnessedDifference.WeylHeisenbergWigner

open WitnessedDifference.RelativePhaseWitness
open WitnessedDifference.FiniteCommutatorTrace

/-! ## Eisenstein matrices of size 3 -/

/-- Complex conjugate in `Z[omega]`: `conj (a + b omega) = a + b omega^2 = (a - b) - b omega`. -/
def eConj (z : Eis) : Eis := (z.1 - z.2, -z.2)

/-- `omega^k`. -/
def wpow (k : Nat) : Eis :=
  match k % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

/-- Square matrices of size 3 over `Z[omega]`. -/
abbrev EMat := Fin 3 → Fin 3 → Eis

/-- Matrix product. -/
def emul (A B : EMat) : EMat := fun i j =>
  eAdd (eAdd (eMul (A i 0) (B 0 j)) (eMul (A i 1) (B 1 j))) (eMul (A i 2) (B 2 j))

/-- Conjugate transpose. -/
def dagger (A : EMat) : EMat := fun i j => eConj (A j i)

/-- Trace. -/
def etr (A : EMat) : Eis := eAdd (eAdd (A 0 0) (A 1 1)) (A 2 2)

/-- Scalar multiple. -/
def escale (z : Eis) (A : EMat) : EMat := fun i j => eMul z (A i j)

/-- Entrywise sum. -/
def eadd (A B : EMat) : EMat := fun i j => eAdd (A i j) (B i j)

/-- Identity matrix. -/
def eOne : EMat := fun i j => if i = j then (1, 0) else (0, 0)

/-- Matrix powers. -/
def mpow (A : EMat) : Nat → EMat
  | 0 => eOne
  | k + 1 => emul (mpow A k) A

/-- The nine labels `(a, b)` of `Z/3 x Z/3`. -/
def labels : List (Fin 3 × Fin 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- Sum of a list in `Z[omega]`. -/
def esum : List Eis → Eis
  | [] => (0, 0)
  | z :: zs => eAdd z (esum zs)

/-- Sum of the matrices `F a b` over the nine labels. -/
def labelSum (F : Fin 3 → Fin 3 → EMat) : EMat := fun i j =>
  esum (labels.map (fun u => F u.1 u.2 i j))

/-- Negation of a label in `Z/3`. -/
def fneg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩

/-! ## A. The Weyl pair and the displacements in dimension 3 -/

/-- Shift `X e_j = e_(j+1)`. -/
def shift : EMat := fun r c => if r.val = (c.val + 1) % 3 then (1, 0) else (0, 0)

/-- Clock `Z e_j = omega^j e_j`. -/
def clock : EMat := fun r c => if r = c then wpow c.val else (0, 0)

/-- `D(a,b) = tau^(ab) X^a Z^b` with `tau = omega^2`, built as a monomial matrix: the entry at
`(c + a, c)` is `omega^(2ab + bc)`. -/
def disp (a b : Fin 3) : EMat := fun r c =>
  if r.val = (c.val + a.val) % 3 then wpow (2 * a.val * b.val + b.val * c.val) else (0, 0)

/-- `Z X = omega X Z`, `X^3 = I`, `Z^3 = I`, and `tau^2 = omega`. -/
theorem weyl_relation :
    (∀ i j, emul clock shift i j = escale (wpow 1) (emul shift clock) i j) ∧
    (∀ i j, mpow shift 3 i j = eOne i j) ∧ (∀ i j, mpow clock 3 i j = eOne i j) ∧
    eMul (wpow 2) (wpow 2) = wpow 1 := by
  decide

/-- The monomial `disp a b` is `tau^(ab) X^a Z^b`, computed with matrix powers. -/
theorem disp_factor : ∀ a b : Fin 3, ∀ i j,
    disp a b i j = escale (wpow (2 * a.val * b.val)) (emul (mpow shift a.val) (mpow clock b.val)) i j := by
  decide

/-- `D(a,b)* = D(-a,-b)`. -/
theorem disp_dagger : ∀ a b : Fin 3, ∀ i j, dagger (disp a b) i j = disp (fneg a) (fneg b) i j := by
  decide

/-- `D(a,b) D(c,e) = tau^(bc - ae) D(a+c, b+e)` for all 81 label pairs; the exponent of
`tau = omega^2` is `bc - ae = bc + 2ae` modulo 3. -/
theorem disp_product : ∀ a b c e : Fin 3, ∀ i j,
    emul (disp a b) (disp c e) i j =
      escale (wpow (2 * ((b.val * c.val + 2 * a.val * e.val) % 3))) (disp (a + c) (b + e)) i j := by
  decide

/-- `Tr(D(a,b)* D(c,e)) = 3` if `(a,b) = (c,e)` and `0` otherwise. -/
theorem disp_trace_orthogonality : ∀ a b c e : Fin 3,
    etr (emul (dagger (disp a b)) (disp c e)) = (if a = c ∧ b = e then (3, 0) else (0, 0)) := by
  decide

/-- Matrix unit `E_(r,c)`. -/
def unit (r c : Fin 3) : EMat := fun i j => if i = r ∧ j = c then (1, 0) else (0, 0)

/-- Reconstruction of every matrix unit from its displacement coefficients:
`3 E = sum_(a,b) Tr(D(a,b)* E) D(a,b)`. So the nine displacements span the 3 x 3 matrices
over `Z[omega][1/3]`. -/
theorem disp_span_units : ∀ r c : Fin 3, ∀ i j,
    labelSum (fun a b => escale (etr (emul (dagger (disp a b)) (unit r c))) (disp a b)) i j =
      escale (3, 0) (unit r c) i j := by
  decide

/-! ## B. The commutant of the clock and the shift -/

/-- Case split on `Fin 3`. -/
theorem fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- A 3 x 3 matrix over `Z[omega]` that commutes with the Weyl clock and the shift is scalar. -/
theorem weyl_commutant_scalar (A : EMat)
    (hZ : ∀ i j, emul clock A i j = emul A clock i j)
    (hX : ∀ i j, emul shift A i j = emul A shift i j) :
    ∀ i j, A i j = if i = j then A 0 0 else (0, 0) := by
  have z01 := hZ 0 1; have z02 := hZ 0 2; have z10 := hZ 1 0
  have z12 := hZ 1 2; have z20 := hZ 2 0; have z21 := hZ 2 1
  have x00 := hX 1 0; have x11 := hX 2 1
  simp [emul, clock, shift, eMul, eAdd, wpow, Prod.ext_iff] at z01 z02 z10 z12 z20 z21 x00 x11
  refine fin3_cases _ (fin3_cases _ ?_ ?_ ?_) (fin3_cases _ ?_ ?_ ?_) (fin3_cases _ ?_ ?_ ?_) <;>
    simp only [Prod.ext_iff, if_pos, if_neg, Fin.reduceEq, not_false_eq_true] <;>
    exact ⟨by omega, by omega⟩

/-- Without the clock the conclusion fails: `shift` commutes with the shift and is not scalar. -/
theorem weyl_commutant_needs_clock :
    ¬ ∀ A : EMat, (∀ i j, emul shift A i j = emul A shift i j) →
      ∀ i j, A i j = if i = j then A 0 0 else (0, 0) :=
  fun h => absurd (h shift (fun _ _ => rfl) 1 0) (by decide)

/-- Without the shift the conclusion fails: `clock` commutes with the clock and is not scalar. -/
theorem weyl_commutant_needs_shift :
    ¬ ∀ A : EMat, (∀ i j, emul clock A i j = emul A clock i j) →
      ∀ i j, A i j = if i = j then A 0 0 else (0, 0) :=
  fun h => absurd (h clock (fun _ _ => rfl) 1 1) (by decide)

/-- Sum over `Fin (n+1)` splits off the first index. -/
theorem lsum_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    lsum (l.map g) f = lsum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map, lsum, ih]

theorem fsum_succ (n : Nat) (f : Fin (n + 1) → Int) :
    fsum (n + 1) f = f 0 + fsum n (fun k => f k.succ) := by
  unfold fsum
  rw [List.finRange_succ]
  simp only [lsum, lsum_map]

/-- A sum whose summands vanish off one index is that summand. -/
theorem fsum_single : ∀ (n : Nat) (f : Fin n → Int) (a : Fin n),
    (∀ k, k ≠ a → f k = 0) → fsum n f = f a
  | 0, _, a, _ => a.elim0
  | n + 1, f, a, h => by
    rw [fsum_succ]
    refine Fin.cases ?_ ?_ a h
    · intro h0
      have hz : fsum n (fun k => f k.succ) = fsum n (fun _ => 0) :=
        lsum_congr _ _ _ (fun k => h0 k.succ (Fin.succ_ne_zero k))
      rw [hz]
      unfold fsum
      rw [lsum_const]
      omega
    · intro a' h'
      have h1 : f 0 = 0 := h' 0 (fun e => Fin.succ_ne_zero a' e.symm)
      rw [h1, fsum_single n (fun k => f k.succ) a'
        (fun k hk => h' k.succ (fun e => hk (Fin.succ_inj.mp e)))]
      omega

/-- A sum of zeros. -/
theorem fsum_zero (n : Nat) (f : Fin n → Int) (h : ∀ k, f k = 0) : fsum n f = 0 := by
  have hz : fsum n f = fsum n (fun _ => 0) := lsum_congr _ _ _ h
  rw [hz]; unfold fsum; rw [lsum_const]; omega

/-- Diagonal matrix with entries `lam`. -/
def diagM {n : Nat} (lam : Fin n → Int) : Mat n := fun i j => if i = j then lam i else 0

/-- Cyclic shift `e_j -> e_(j+1 mod n)`. -/
def cyc (n : Nat) : Mat n := fun r c => if r.val = (c.val + 1) % n then 1 else 0

theorem mul_diag_left {n : Nat} (lam : Fin n → Int) (A : Mat n) (i j : Fin n) :
    mul (diagM lam) A i j = lam i * A i j := by
  unfold mul
  rw [fsum_single n _ i (fun k hk => by simp [diagM, Ne.symm hk])]
  simp [diagM]

theorem mul_diag_right {n : Nat} (lam : Fin n → Int) (A : Mat n) (i j : Fin n) :
    mul A (diagM lam) i j = A i j * lam j := by
  unfold mul
  rw [fsum_single n _ j (fun k hk => by simp [diagM, hk])]
  simp [diagM]

/-- `(X A)_(k+1, k) = A_(k, k)` for the cyclic shift `X`. -/
theorem cyc_left_sub {n : Nat} (A : Mat (n + 1)) (k : Fin n) :
    mul (cyc (n + 1)) A k.succ k.castSucc = A k.castSucc k.castSucc := by
  unfold mul
  rw [fsum_single (n + 1) _ k.castSucc (fun m hm => by
    simp only [cyc, Fin.val_succ]
    have : ¬ (k.val + 1 = (m.val + 1) % (n + 1)) := by
      intro e
      apply hm
      apply Fin.ext
      simp only [Fin.val_castSucc]
      have hm2 := m.isLt
      have hk2 := k.isLt
      by_cases hmn : m.val + 1 = n + 1
      · rw [hmn, Nat.mod_self] at e; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at e; omega
    simp [this])]
  have hk2 := k.isLt
  have hm : (k.val + 1) % (n + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
  simp [cyc, hm]

/-- `(A X)_(k+1, k) = A_(k+1, k+1)` for the cyclic shift `X`. -/
theorem cyc_right_sub {n : Nat} (A : Mat (n + 1)) (k : Fin n) :
    mul A (cyc (n + 1)) k.succ k.castSucc = A k.succ k.succ := by
  unfold mul
  have hk2 := k.isLt
  rw [fsum_single (n + 1) _ k.succ (fun m hm => by
    simp only [cyc, Fin.val_castSucc]
    have : ¬ (m.val = (k.val + 1) % (n + 1)) := by
      intro e
      apply hm
      apply Fin.ext
      rw [Nat.mod_eq_of_lt (by omega)] at e
      simp only [Fin.val_succ]; omega
    simp [this])]
  have hm : (k.val + 1) % (n + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
  simp [cyc, hm]

/-- For every `n`, an `(n+1) x (n+1)` `Int` matrix commuting with a diagonal matrix of
distinct entries and with the cyclic shift (both as matrix products) is scalar. -/
theorem clock_shift_commutant_scalar {n : Nat} (A : Mat (n + 1)) (lam : Fin (n + 1) → Int)
    (distinct : ∀ i j, lam i = lam j → i = j)
    (hclock : ∀ i j, mul (diagM lam) A i j = mul A (diagM lam) i j)
    (hshift : ∀ i j, mul (cyc (n + 1)) A i j = mul A (cyc (n + 1)) i j) :
    ∀ i j, A i j = scalarId (n + 1) (A 0 0) i j := by
  have diag : ∀ i, A i i = A 0 0 := by
    apply Fin.induction
    · rfl
    · intro k hk
      have h := hshift k.succ k.castSucc
      rw [cyc_left_sub, cyc_right_sub] at h
      rw [← h, hk]
  intro i j
  unfold scalarId
  by_cases hij : i = j
  · subst hij; simp [diag]
  · simp only [hij, if_false]
    have h := hclock i j
    rw [mul_diag_left, mul_diag_right] at h
    have h2 : (lam i - lam j) * A i j = 0 := by
      rw [Int.sub_mul, h, Int.mul_comm (A i j) (lam j)]; omega
    rcases Int.mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (distinct i j (by omega)) hij
    · exact h3

/-- Without distinct clock entries the conclusion fails: with a constant clock, the shift on
two points commutes with both and is not scalar. -/
theorem commutant_needs_distinct :
    ¬ ∀ (A : Mat 2) (lam : Fin 2 → Int),
      (∀ i j, mul (diagM lam) A i j = mul A (diagM lam) i j) →
      (∀ i j, mul (cyc 2) A i j = mul A (cyc 2) i j) →
      ∀ i j, A i j = scalarId 2 (A 0 0) i j := by
  intro h
  have := h (cyc 2) (fun _ => 1)
    (fun i j => by rw [mul_diag_left, mul_diag_right, Int.one_mul, Int.mul_one]) (fun _ _ => rfl) 1 0
  exact absurd this (by decide)

/-- Without the shift the conclusion fails: `diag(0, 1)` commutes with itself and is not
scalar. -/
theorem commutant_needs_shift :
    ¬ ∀ (A : Mat 2) (lam : Fin 2 → Int), (∀ i j, lam i = lam j → i = j) →
      (∀ i j, mul (diagM lam) A i j = mul A (diagM lam) i j) →
      ∀ i j, A i j = scalarId 2 (A 0 0) i j := by
  intro h
  have := h (diagM (fun i => (i.val : Int))) (fun i => (i.val : Int))
    (fun i j e => Fin.ext (by omega)) (fun _ _ => rfl) 1 1
  exact absurd this (by decide)

/-! ## C. Qutrit phase-point operators and the discrete Wigner function -/

/-- Phase-point operator `A(q,p)`: entry `omega^(p(x - y))` where `x + y = 2q` modulo 3. -/
def ppo (q p : Fin 3) : EMat := fun x y =>
  if (x.val + y.val) % 3 = (2 * q.val) % 3 then wpow (p.val * (x.val + 3 - y.val)) else (0, 0)

/-- Parity `P e_j = e_(-j)`. -/
def parity : EMat := fun r c => if r.val = (3 - c.val) % 3 then (1, 0) else (0, 0)

/-- `A(q,p) = D(q,p) P D(q,p)*`. -/
theorem ppo_displaced_parity : ∀ q p : Fin 3, ∀ i j,
    ppo q p i j = emul (emul (disp q p) parity) (dagger (disp q p)) i j := by
  decide

/-- Each `A(q,p)` is Hermitian, squares to the identity and has trace 1. -/
theorem ppo_laws : ∀ q p : Fin 3,
    (∀ i j, dagger (ppo q p) i j = ppo q p i j) ∧
    (∀ i j, emul (ppo q p) (ppo q p) i j = eOne i j) ∧ etr (ppo q p) = (1, 0) := by
  decide

/-- `Tr(A(u) A(v)) = 3 delta_(u,v)`. -/
theorem ppo_orthogonality : ∀ q p q' p' : Fin 3,
    etr (emul (ppo q p) (ppo q' p')) = (if q = q' ∧ p = p' then (3, 0) else (0, 0)) := by
  decide

/-- `sum_u A(u) = 3 I`. -/
theorem ppo_resolution : ∀ i j, labelSum ppo i j = escale (3, 0) eOne i j := by
  decide

/-- Position marginal: `sum_p A(q,p) = 3 |q><q|`. -/
theorem ppo_marginals : ∀ q : Fin 3, ∀ i j,
    eAdd (eAdd (ppo q 0 i j) (ppo q 1 i j)) (ppo q 2 i j) =
      (if i = q ∧ j = q then (3, 0) else (0, 0)) := by
  decide

/-- Vectors of length 3 over `Z[omega]`. -/
abbrev EVec := Fin 3 → Eis

/-- `<psi|psi>`. -/
def vnorm (psi : EVec) : Eis :=
  eAdd (eAdd (eMul (eConj (psi 0)) (psi 0)) (eMul (eConj (psi 1)) (psi 1)))
    (eMul (eConj (psi 2)) (psi 2))

/-- `(M psi)_r`. -/
def mvec (M : EMat) (psi : EVec) : EVec := fun r =>
  eAdd (eAdd (eMul (M r 0) (psi 0)) (eMul (M r 1) (psi 1))) (eMul (M r 2) (psi 2))

/-- Wigner numerator `<psi| A(q,p) |psi>`; the Wigner value is `wnum / (3 <psi|psi>)`. -/
def wnum (psi : EVec) (q p : Fin 3) : Eis :=
  eAdd (eAdd (eMul (eConj (psi 0)) (mvec (ppo q p) psi 0))
    (eMul (eConj (psi 1)) (mvec (ppo q p) psi 1))) (eMul (eConj (psi 2)) (mvec (ppo q p) psi 2))

/-- Sum of the nine Wigner numerators. -/
def wsum (psi : EVec) : Eis := esum (labels.map (fun u => wnum psi u.1 u.2))

/-- The 12 stabilizer vectors: the basis vectors (`k < 3`) and `omega^(s x^2 + j x)` with
`k = 3 + 3 s + j`. -/
def stab (k : Fin 12) : EVec := fun x =>
  if k.val < 3 then (if x.val = k.val then (1, 0) else (0, 0))
  else wpow (((k.val - 3) / 3) * x.val * x.val + ((k.val - 3) % 3) * x.val)

/-- Every stabilizer Wigner numerator is real and equals `0` or `<psi|psi>`, and the nine
numerators sum to `3 <psi|psi>`: each stabilizer Wigner function is nonnegative, is `1/3` on
the points where it is nonzero, and sums to 1. -/
theorem stabilizer_wigner : ∀ k : Fin 12,
    (∀ q p, wnum (stab k) q p = (0, 0) ∨ wnum (stab k) q p = vnorm (stab k)) ∧
    (vnorm (stab k)).2 = 0 ∧ 0 < (vnorm (stab k)).1 ∧
    wsum (stab k) = eMul (3, 0) (vnorm (stab k)) := by
  decide

/-- Hermitian inner product `<psi|phi>`. -/
def eip (psi phi : EVec) : Eis :=
  eAdd (eAdd (eMul (eConj (psi 0)) (phi 0)) (eMul (eConj (psi 1)) (phi 1)))
    (eMul (eConj (psi 2)) (phi 2))

/-- Basis index of a stabilizer vector: `0` for the computational basis, `1 + s` otherwise. -/
def basisOf (k : Fin 12) : Nat := if k.val < 3 then 0 else 1 + (k.val - 3) / 3

/-- The 12 stabilizer vectors form four mutually unbiased bases: distinct vectors of one
basis are orthogonal, and vectors of different bases satisfy the cleared overlap
`3 |<psi|phi>|^2 = <psi|psi> <phi|phi>`. -/
theorem stabilizer_mubs : ∀ k l : Fin 12,
    (basisOf k = basisOf l → k ≠ l → eip (stab k) (stab l) = (0, 0)) ∧
    (basisOf k ≠ basisOf l →
      eMul (3, 0) (eMul (eConj (eip (stab k) (stab l))) (eip (stab k) (stab l))) =
        eMul (vnorm (stab k)) (vnorm (stab l))) := by
  decide

/-- Sum of the absolute values of the integer parts of the nine Wigner numerators. It is the
cleared `sum |W|` (denominator `3 <psi|psi>`) when every numerator is an integer, as
`magic_wigner` and `minus_wigner` state for their vectors. -/
def wabs (psi : EVec) : Nat := (labels.map (fun u => (wnum psi u.1 u.2).1.natAbs)).sum

/-- The magic vector `(1, 1, -1)`. -/
def magic : EVec := fun x => if x.val = 2 then (-1, 0) else (1, 0)

/-- The vector `(1, -1, 0)`. -/
def minusVec : EVec := fun x => if x.val = 0 then (1, 0) else if x.val = 1 then (-1, 0) else (0, 0)

/-- Magic vector: norm 3 and Wigner numerators `(-1, 2, 2; -1, 2, 2; 3, 0, 0)` (rows `q`,
columns `p`), so `W(0,0) = -1/9`. The cleared sum of absolute values is 13 against the
cleared total 9, so `9 (sum |W| - 1) = 13 - 9 = 4`, that is `sum |W| - 1 = 4/9`. By
`stabilizer_wigner` no stabilizer vector has a negative numerator. -/
theorem magic_wigner :
    vnorm magic = (3, 0) ∧
    wnum magic 0 0 = (-1, 0) ∧ wnum magic 0 1 = (2, 0) ∧ wnum magic 0 2 = (2, 0) ∧
    wnum magic 1 0 = (-1, 0) ∧ wnum magic 1 1 = (2, 0) ∧ wnum magic 1 2 = (2, 0) ∧
    wnum magic 2 0 = (3, 0) ∧ wnum magic 2 1 = (0, 0) ∧ wnum magic 2 2 = (0, 0) ∧
    wsum magic = (9, 0) ∧ wabs magic = 13 ∧ (wabs magic : Int) - (wsum magic).1 = 4 := by
  decide

/-- `(1, -1, 0)`: norm 2, numerator `-2` at `(2, 0)` and `1` elsewhere, so `W(2,0) = -1/3`;
cleared absolute sum 10 against the cleared total 6, so `6 (sum |W| - 1) = 10 - 6 = 4`, that is
`sum |W| - 1 = 2/3`. -/
theorem minus_wigner :
    vnorm minusVec = (2, 0) ∧ wnum minusVec 2 0 = (-2, 0) ∧
    (∀ q p : Fin 3, ¬ (q = 2 ∧ p = 0) → wnum minusVec q p = (1, 0)) ∧
    wsum minusVec = (6, 0) ∧ wabs minusVec = 10 ∧ (wabs minusVec : Int) - (wsum minusVec).1 = 4 := by
  decide

/-! ## D. The characteristic-p boundary of the trace obstruction -/

/-- Derivative on `x^0, ..., x^(p-1)`: `D x^c = c x^(c-1)`, entry `c` at `(c - 1, c)`. -/
def derivM (p : Nat) : Mat p := fun r c => if c.val = r.val + 1 then (c.val : Int) else 0

/-- Multiplication by `x` with `x^p = 0`: entry `1` at `(c + 1, c)`. -/
def multM (p : Nat) : Mat p := fun r c => if r.val = c.val + 1 then 1 else 0

theorem derivM_mult_entry (p : Nat) (r c : Fin p) :
    mul (derivM p) (multM p) r c =
      if r = c ∧ r.val + 1 < p then (r.val : Int) + 1 else 0 := by
  unfold mul
  by_cases hr : r.val + 1 < p
  · rw [fsum_single p _ ⟨r.val + 1, hr⟩ (fun k hk => by
      have : ¬ (k.val = r.val + 1) := fun e => hk (Fin.ext e)
      simp [derivM, this])]
    simp only [derivM, multM, if_true]
    by_cases hrc : r = c
    · subst hrc; simp [hr] <;> omega
    · have : ¬ (r.val = c.val) := fun e => hrc (Fin.ext e)
      simp [this, hrc]
  · rw [fsum_zero p _ (fun k => by
      have : ¬ (k.val = r.val + 1) := fun e => hr (e ▸ k.isLt)
      simp [derivM, this])]
    simp [hr]

theorem multM_deriv_entry (p : Nat) (r c : Fin p) :
    mul (multM p) (derivM p) r c = if r = c then (r.val : Int) else 0 := by
  unfold mul
  by_cases hr : 0 < r.val
  · rw [fsum_single p _ ⟨r.val - 1, by omega⟩ (fun k hk => by
      have : ¬ (r.val = k.val + 1) := fun e => hk (Fin.ext (by simp; omega))
      simp [multM, this])]
    simp only [multM]
    have h1 : r.val = r.val - 1 + 1 := by omega
    simp only [← h1, if_true, Int.one_mul, derivM]
    by_cases hrc : r = c
    · subst hrc; simp
    · have : ¬ (c.val = r.val) := fun e => hrc (Fin.ext e.symm)
      simp [this, hrc]
  · rw [fsum_zero p _ (fun k => by
      have : ¬ (r.val = k.val + 1) := by omega
      simp [multM, this])]
    by_cases hrc : r = c
    · subst hrc; simp; omega
    · simp [hrc]

/-- Over `Int`, for every `p`: `D X - X D = I - p E_(p-1,p-1)`. -/
theorem charp_commutator (p : Nat) (r c : Fin p) :
    comm (derivM p) (multM p) r c =
      scalarId p 1 r c - (if r = c ∧ r.val + 1 = p then (p : Int) else 0) := by
  unfold comm
  rw [derivM_mult_entry, multM_deriv_entry]
  unfold scalarId
  by_cases hrc : r = c
  · subst hrc
    have hl := r.isLt
    by_cases h : r.val + 1 < p
    · have : ¬ (r.val + 1 = p) := by omega
      simp [h, this]; omega
    · have : r.val + 1 = p := by omega
      simp [this]; omega
  · simp [hrc]

/-- Modulo `p`, `[D, X] = I` in dimension `p`: every entry of `D X - X D - I` is a multiple
of `p`. No primality is used. -/
theorem charp_ccr_mod (p : Nat) (r c : Fin p) :
    (comm (derivM p) (multM p) r c - scalarId p 1 r c) % (p : Int) = 0 := by
  rw [charp_commutator]
  split
  · rw [show ∀ a b : Int, a - b - a = -b from fun a b => by omega]
    simp
  · simp

/-- The trace of `D X - X D` is `0`, as `trace_commutator` requires; in the integer form it is
`p - p`. -/
theorem charp_trace (p : Nat) : trace (comm (derivM p) (multM p)) = 0 :=
  trace_commutator _ _

/-- The trace obstruction is sharp in its coefficients: over `Int` no `p x p` pair satisfies
`[Q, P] = I` for `p >= 1`, while the pair `(D, X)` satisfies it modulo `p`. -/
theorem charp_sharpness (p : Nat) (hp : 0 < p) :
    (∀ Q P : Mat p, ¬ IsCCR 1 Q P) ∧
    (∀ r c, (comm (derivM p) (multM p) r c - scalarId p 1 r c) % (p : Int) = 0) :=
  ⟨fun Q P => no_ccr hp (by decide) Q P, charp_ccr_mod p⟩

/-- Square matrices over `Fin (n+1)` (arithmetic modulo `n + 1`). -/
def FMat (p : Nat) := Fin p → Fin p → Fin p

/-- `k` modulo `n + 1`. -/
def mkF (n k : Nat) : Fin (n + 1) := ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Sum in `Fin (n+1)`. -/
def fsumF (n : Nat) (f : Fin (n + 1) → Fin (n + 1)) : Fin (n + 1) :=
  (List.finRange (n + 1)).foldl (fun s k => s + f k) (mkF n 0)

/-- Product in `Fin (n+1)`. -/
def fmulF (n : Nat) (A B : FMat (n + 1)) : FMat (n + 1) := fun i j =>
  fsumF n (fun k => A i k * B k j)

/-- Derivative modulo `n + 1`. -/
def derivF (n : Nat) : FMat (n + 1) := fun r c => if c.val = r.val + 1 then mkF n c.val else mkF n 0

/-- Multiplication by `x` modulo `n + 1`. -/
def multF (n : Nat) : FMat (n + 1) := fun r c => if r.val = c.val + 1 then mkF n 1 else mkF n 0

/-- `[D, X] = I` computed in `Fin (n+1)` arithmetic. -/
def CcrF (n : Nat) : Prop := ∀ r c : Fin (n + 1),
  fmulF n (derivF n) (multF n) r c - fmulF n (multF n) (derivF n) r c =
    if r = c then mkF n 1 else mkF n 0

instance (n : Nat) : Decidable (CcrF n) := by unfold CcrF; infer_instance

/-- `[D, X] = I` in `Fin p` arithmetic for `p = 2, 3, 4, 5, 6`; the composite moduli show that
primality is not needed. -/
theorem ccr_mod_instances : CcrF 1 ∧ CcrF 2 ∧ CcrF 3 ∧ CcrF 4 ∧ CcrF 5 := by
  decide

/-- The CCR residual `R = Q P - P Q - lambda I`. -/
def residual {n : Nat} (lam : Int) (Q P : Mat n) : Mat n := fun i j =>
  comm Q P i j - scalarId n lam i j

/-- `Tr R = -n lambda` for every `Int` pair. -/
theorem ccr_residual_trace {n : Nat} (lam : Int) (Q P : Mat n) :
    trace (residual lam Q P) = -((n : Int) * lam) := by
  have h : trace (residual lam Q P) = trace (comm Q P) - trace (scalarId n lam) := by
    unfold trace residual fsum
    exact lsum_sub _ _ _
  rw [h, trace_commutator, trace_scalar]
  omega

theorem lsum_abs_le {α : Type} (l : List α) (f : α → Int) :
    (lsum l f).natAbs ≤ lsum l (fun x => ((f x).natAbs : Int)) := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih => simp only [lsum]; omega

/-- `n |lambda| <= sum_i |R_ii|`: the residual cannot be small on the diagonal. -/
theorem ccr_residual_diag_l1 {n : Nat} (lam : Int) (Q P : Mat n) :
    (n : Int) * (lam.natAbs : Int) ≤ fsum n (fun i => ((residual lam Q P i i).natAbs : Int)) := by
  have h1 := lsum_abs_le (List.finRange n) (fun i => residual lam Q P i i)
  have h2 := ccr_residual_trace lam Q P
  unfold trace fsum at h2
  unfold fsum
  rw [h2] at h1
  have h3 : (-((n : Int) * lam)).natAbs = n * lam.natAbs := by
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  rw [h3] at h1
  have h4 : ((n * lam.natAbs : Nat) : Int) = (n : Int) * (lam.natAbs : Int) := by
    simp
  omega

/-! ## E. Closed exploration and the binary symplectic group Sp(2, F2) -/

/-- Right action of a word on a start element. -/
def run {α : Type} (op : α → α → α) (x : α) : List α → α
  | [] => x
  | a :: w => run op (op x a) w

/-- `x` is the value of a word over the generators, started at the unit. -/
def Reachable {α : Type} (op : α → α → α) (one : α) (gens : List α) (x : α) : Prop :=
  ∃ w : List α, (∀ a ∈ w, a ∈ gens) ∧ run op one w = x

theorem run_append {α : Type} (op : α → α → α) (x : α) (u v : List α) :
    run op x (u ++ v) = run op (run op x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, run, ih]

theorem run_op_left {α : Type} (op : α → α → α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (a x : α) (w : List α) :
    run op (op a x) w = op a (run op x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => simp only [run]; rw [assoc, ih]

/-- Reachable elements are closed under the operation, under associativity and a right unit. -/
theorem reachable_mul {α : Type} (op : α → α → α) (one : α) (gens : List α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (unit_right : ∀ a, op a one = a)
    {x y : α} (hx : Reachable op one gens x) (hy : Reachable op one gens y) :
    Reachable op one gens (op x y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨u ++ v, fun a ha => ?_, ?_⟩
  · rcases List.mem_append.mp ha with h | h
    · exact hu a h
    · exact hv a h
  · rw [run_append, ← run_op_left op assoc (run op one u) one v, unit_right]

/-- A closed set contains the value of every generator word started inside it. -/
theorem closed_run {α : Type} (op : α → α → α) (gens S : List α)
    (step : ∀ x ∈ S, ∀ a ∈ gens, op x a ∈ S) :
    ∀ (w : List α) (x : α), x ∈ S → (∀ a ∈ w, a ∈ gens) → run op x w ∈ S
  | [], _, hx, _ => hx
  | a :: w, x, hx, hw =>
    closed_run op gens S step w (op x a) (step x hx a (hw a (List.mem_cons_self ..)))
      (fun b hb => hw b (List.mem_cons_of_mem a hb))

/-- Closed exploration is exact: a list that contains the unit, is closed under right
multiplication by the generators and consists of reachable elements has exactly the
reachable elements as members. No group law is used. -/
theorem closed_exploration_exact {α : Type} (op : α → α → α) (one : α) (gens S : List α)
    (hone : one ∈ S) (step : ∀ x ∈ S, ∀ a ∈ gens, op x a ∈ S)
    (sound : ∀ x ∈ S, Reachable op one gens x) :
    ∀ x, x ∈ S ↔ Reachable op one gens x := by
  intro x
  constructor
  · exact sound x
  · rintro ⟨w, hw, rfl⟩
    exact closed_run op gens S step w one hone hw

/-- 2 x 2 matrices over F2, row-major `(m00, m01, m10, m11)`, acting on labels `(x, z)`. -/
abbrev B2 := Bool × Bool × Bool × Bool

/-- Product over F2. -/
def bmul (A B : B2) : B2 :=
  let (a, b, c, d) := A
  let (e, f, g, h) := B
  ((a && e) ^^ (b && g), (a && f) ^^ (b && h), (c && e) ^^ (d && g), (c && f) ^^ (d && h))

/-- Identity. -/
def bone : B2 := (true, false, false, true)

/-- Action on a label `(x, z)`. -/
def bapp (M : B2) (u : Bool × Bool) : Bool × Bool :=
  let (a, b, c, d) := M
  ((a && u.1) ^^ (b && u.2), (c && u.1) ^^ (d && u.2))

/-- Symplectic form `x z' + z x'` on labels. -/
def form (u v : Bool × Bool) : Bool := (u.1 && v.2) ^^ (u.2 && v.1)

/-- The four labels. -/
def labs : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

theorem mem_labs (u : Bool × Bool) : u ∈ labs := by
  obtain ⟨a, b⟩ := u; cases a <;> cases b <;> decide

/-- `M` preserves the form on all pairs of labels. -/
def Preserves (M : B2) : Prop :=
  ∀ u ∈ labs, ∀ v ∈ labs, form (bapp M u) (bapp M v) = form u v

instance (M : B2) : Decidable (Preserves M) := by unfold Preserves; infer_instance

/-- All 16 matrices. -/
def allB2 : List B2 :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
    [false, true].flatMap fun c => [false, true].map fun d => (a, b, c, d)

/-- The generators `H = [[0,1],[1,0]]` and `S = [[1,0],[1,1]]`. -/
def hGen : B2 := (false, true, true, false)
def sGen : B2 := (true, false, true, true)

/-- The six elements found by closing `{H, S}` from the identity. -/
def sp2List : List B2 :=
  [bone, hGen, sGen, bmul hGen sGen, bmul sGen hGen, bmul hGen (bmul sGen hGen)]

/-- Of the 16 matrices exactly the six of `sp2List` preserve the form; they are distinct and
`allB2` lists 16 distinct matrices. -/
theorem sp2_census :
    allB2.length = 16 ∧ allB2.Nodup ∧ sp2List.Nodup ∧ sp2List.length = 6 ∧
    (∀ M ∈ allB2, Preserves M ↔ M ∈ sp2List) ∧ (allB2.filter (fun M => decide (Preserves M))).length = 6 := by
  decide

/-- The words reaching each listed element. -/
theorem sp2_sound : ∀ M ∈ sp2List, Reachable bmul bone [hGen, sGen] M := by
  intro M hM
  simp only [sp2List, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], by decide, rfl⟩
  · exact ⟨[hGen], by decide, by decide⟩
  · exact ⟨[sGen], by decide, by decide⟩
  · exact ⟨[hGen, sGen], by decide, by decide⟩
  · exact ⟨[sGen, hGen], by decide, by decide⟩
  · exact ⟨[hGen, sGen, hGen], by decide, by decide⟩

/-- The elements reachable from `H` and `S` are exactly the six of `sp2List`, which are
exactly the form-preserving matrices: `|Sp(2, F2)| = 6`, and closing the generators gives
the whole group. -/
theorem sp2_generated : ∀ M : B2, Reachable bmul bone [hGen, sGen] M ↔ (M ∈ allB2 ∧ Preserves M) := by
  intro M
  rw [← closed_exploration_exact bmul bone [hGen, sGen] sp2List (by decide) (by decide) sp2_sound M]
  have hall : M ∈ allB2 := by
    obtain ⟨a, b, c, d⟩ := M
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  rw [sp2_census.2.2.2.2.1 M hall]
  exact ⟨fun h => ⟨hall, h⟩, fun h => h.2⟩

/-- Every element of `sp2List` has order 1, 2 or 3, so each inverse is a power. -/
theorem sp2_inverses : ∀ M ∈ sp2List, M = bone ∨ bmul M M = bone ∨ bmul M (bmul M M) = bone := by
  decide

/-- One-site Pauli label `X^x Z^z` as a `PauliStrings.Pauli`. -/
def lab (u : Bool × Bool) : WitnessedDifference.PauliStrings.Pauli := ⟨0, [u.1], [u.2]⟩

/-- Each element of `Sp(2, F2)` preserves the Pauli commutation form `PauliStrings.symp` on
one-site labels. -/
theorem sp2_preserves_symp : ∀ M ∈ sp2List, ∀ u v : Bool × Bool,
    WitnessedDifference.PauliStrings.symp (lab (bapp M u)) (lab (bapp M v)) =
      WitnessedDifference.PauliStrings.symp (lab u) (lab v) := by
  have h : ∀ M ∈ sp2List, ∀ u ∈ labs, ∀ v ∈ labs,
      WitnessedDifference.PauliStrings.symp (lab (bapp M u)) (lab (bapp M v)) =
        WitnessedDifference.PauliStrings.symp (lab u) (lab v) := by decide
  exact fun M hM u v => h M hM u (mem_labs u) v (mem_labs v)

end WitnessedDifference.WeylHeisenbergWigner
