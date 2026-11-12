import WitnessedDifference.RelativePhaseWitness
import WitnessedDifference.PauliStrings
import WitnessedDifference.AmplitudeBridge

/-!
# Odd-prime mutually unbiased bases: four bases of C^3 over Z[omega], Gauss sums at q = 3,
# isotropic lines of (Z/p)^2 and of F_2^4, and MUB tomography inversion

Sources (read-only references at pinned revisions; statements reconstructed, nothing copied):
* TFQM (theory_of_finite_quantum_mechanics) at revision
  `127b1519ded2786543d727ecb666dcdf079c1795`: `lean4/MubPrimePowerOddCharacteristic.lean`
  (`mub_family`, `weil_sum_mul_star`, `pair_qvec_same`, `pair_std_qvec_mul_star`; Mathlib,
  `AddChar`, `Classical.choice`), `dag/derivations/independent/mub-prime-power-construction-odd.md`,
  `checks/independent/mub-prime-power-construction-odd.py`, `lean4/MubTomographyInversion.lean`,
  `lean4/Mub4GaloisFieldContextuality.lean`, `dag/derivations/25_mub/tfq_0404_mub_tomography_inversion.md`,
  `code/rust/quality/category_homology/proofs/WeylBundles.lean` (`unique_direction`,
  `ray_isotropic`, `basis_count_bound`), `code/rust/src/combinatorics/weyl_systems.rs`
  (`certify_ray_partition`), `code/rust/src/qm/campaigns/mub_reports.rs`
  (`evaluate_all_1024_clifton_kent_valuations`), `code/python/src/qm/expressibility.py`
  (`_build_and_check_qutrit_mubs`), `vendor/engine/engine_quantum_physics/src/mub/odd_prime.rs`.
* PFP (proposal_fidelity_protocol_pfp) at revision
  `8050c66900899771766f33e8f5fdd200b7dd9120`: `code/rust/core_quantum_physics/src/mub/odd_prime.rs`
  (`build_odd_prime_mub_d3`), `code/rust/core_combinatorics/src/weyl_systems.rs`
  (`isotropic_rays`), `code/rust/core_number_theory/src/character_sums.rs`,
  `code/rust/core_number_theory/src/cyclotomic_field.rs` (`gauss_sum`),
  `code/rust/core_quantum_physics/src/tomography.rs`.

Layer: formal distinction (exact identities over `Int`, Eisenstein and Gaussian integer pairs,
and decided finite tables). The bases are given vectors with given entries; no physical system,
no measurement and no performed witnessing is described. The tomography statement is an
operational specification at the level of numbers only: it states which integer combination
of the twelve scaled Born weights returns each weight; it does not state that a device
produces those weights.

Carriers. `Eis = Int × Int` (from `RelativePhaseWitness`, DER-173) for `a + b omega` with
`omega^2 = -1 - omega`; the conjugation `eConj (a, b) = (a - b, -b)` is new here. The cube
roots of unity `w3 k = omega^(k mod 3)`. `GaussianInt` (DER-62) for Z[i]. Pauli strings
`Pauli`, `symp`, `act`, `dot` (`PauliStrings`, DER-260). The tactic `int_ring`
(`AmplitudeBridge`).

Content.
* Eisenstein carrier: `eConj_eConj`, `eConj_eAdd`, `eConj_eMul`, `eMul_eConj`
  (`z * conj z = (eNorm z, 0)`), `eNorm_eMul`; `w3_mul` (`w3 j * w3 k = w3 (j + k)`),
  `w3_conj` (`conj (w3 k) = w3 (2 k)`), `w3_table` (`omega^2 = -1 - omega`,
  `1 + omega + omega^2 = 0`, norms `1`).
* Gauss sums at `q = 3`: `linear_sum_q3` (`sum_x omega^(c x)` is `3` at `c = 0`, else `0`),
  `weil_sum_q3` (`|sum_x omega^(c x^2 + d x)|^2 = 3` for `c != 0`, every `d`), `gauss_g3`
  (`g_3 = 1 + 2 omega`, `g_3^2 = -3 = (-1)^((3-1)/2) 3`, so `-3` has the square root
  `1 + 2 omega` in Z[omega]). Negative control `char_two_gauss_fails`: over Z/2 with
  `psi(t) = (-1)^t` the quadratic sums are `0` and `2`, so `|G|^2` is `0` or `4`, never `q = 2`.
* Four bases of C^3 (`qvec`): the standard basis `e_k` and, for `a` in Z/3, the vectors
  `v_{a,k}(x) = omega^(a x^2 + k x)`. `qutrit_orthogonal`: inside each basis the Hermitian
  pairings are `nrm3 b [j = k]` (`1` for the standard basis, `3` otherwise).
  `qutrit_unbiased`: across bases `3 |<u, v>|^2 = |u|^2 |v|^2`, i.e. normalised overlap `1/3`
  (unnormalised `|<u,v>|^2` is `1` against the standard basis and `3` between chirp bases).
  `qutrit_cross_is_gauss_sum`: the pairing of `v_{a,j}` and `v_{a',k}` is the Gauss sum
  `gsum3 (a' - a) (k - j)`, which is how the general proof reduces unbiasedness to
  `weil_sum_q3`.
* Projector Gram table: `ptr b j c k = 3 tr(P_{b,j} P_{c,k})`, computed from the vectors as
  `3 |<u,v>|^2 / (|u|^2 |v|^2)`; `ptr_exact` states that the division is exact and
  `ptr_table` that the table is `3 [j = k]` inside a basis and `1` across bases. The table is
  derived from the vectors, not supplied as a literal.
* Tomography inversion (`mub_inversion`): for a scale `N` and integer weights `p b j`
  (`3 N` times the Born weights `tr(rho P_{b,j})`, so rational weights with common
  denominator dividing `3 N` are covered) with `sum_j p b j = 3 N` in every basis, the
  operator `A = sum_{b,j} p_{b,j}/(3N) P_{b,j} - I` satisfies `tr(A P_{c,k}) = p_{c,k}/(3N)`
  for all twelve `(c, k)`, stated as `sum_{b,j} p b j ptr b j c k - 9 N = 3 p c k`;
  `mub_inversion_trace` states `tr A = 1` as `sum p b j ptr b j b j - 27 N = 9 N`. `projector_weights_replay`: the weights of each of the twelve projectors
  are normalised and are reproduced by the inversion.
* Pseudo-density identity (`pseudo_density_identity`): for every choice of one vector per
  basis (81 choices), `rho = sum_b P_b - I` has `tr rho = 1` and `tr rho^2 = 3 = d`, written
  `sum_b ptr - 9 = 3` and `sum_{b,c} ptr - 2 sum_b ptr + 9 = 9` (three times the traces).
* Isotropic lines of `(Z/p)^2`: the form `sympl p u v = u.1 v.2 - u.2 v.1 mod p`, lines
  `{q = 0}` and `{y = m q}`. `sympl_alternating`, `line_isotropic` and `line_closed` hold
  for every modulus `p > 0`. `ray_partition_3`, `ray_partition_5`, `ray_partition_7`: the
  `p + 1` lines each meet the nonzero points in `p - 1` points and every nonzero point lies
  on exactly one line (`p^2 - 1` points). Negative fixtures `composite_four_not_partition`
  (in Z/4 the point `(2, 0)` lies on two lines) and `composite_six_not_partition`.
  `bundle_count_bound`: the arithmetic step of the counting bound, `k (d - 1) <= d^2 - 1`
  and `d >= 2` give `k <= d + 1`.
* Characteristic two, d = 4: labels `(x1, z1, x2, z2)` in F_2^4 with the form of
  `PauliStrings.symp` (`spL_formula` states it is `x1 z1' + z1 x1' + x2 z2' + z2 x2'`).
  `d4_lines_isotropic`, `d4_lines_closed`, `d4_partition` (five lines of three nonzero
  labels; each of the 15 nonzero labels on exactly one line), `d4_lines_maximal` (a nonzero
  label commuting with a whole line lies on it), `isotropic_triple_closed` (three distinct
  nonzero pairwise commuting labels are closed under addition) and
  `commuting_pair_off_lines` (a commuting pair need not lie on one of the five lines: the
  five lines are 5 of the 15 isotropic planes). Vector lift over Z[i]:
  `d4_eigenvectors` (each of the 20 vectors is a common eigenvector, eigenvalue `+1` or
  `-1`, of the three Hermitian Pauli strings of its line, through `PauliStrings.act`),
  `d4_orthogonal` (pairings `nrm4 b [j = k]`, `1` or `4`), `d4_unbiased`
  (`4 |<u,v>|^2 = |u|^2 |v|^2`). So these are five MUBs of C^4 with normalised overlap `1/4`.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen carriers: `Eis` pairs with the product `eMul` and the conjugation `eConj` (the
  reading of `(a, b)` as a complex number `a + b e^{2 pi i/3}` is not formalised);
  `GaussianInt`; Pauli strings with the phase convention of `PauliStrings`; points of
  `(Z/p)^2` as pairs of `Nat`, residues below `p`.
* Supplied data: the twelve qutrit vectors are defined by the formula `omega^(a x^2 + k x)`;
  the five d = 4 lines are the lines of the TFQM file, and the twenty d = 4 vectors are given
  entries, checked here.
* Scaling: probabilities and traces are multiplied by `3` (and `9`) so that every statement
  is over `Int`; rational data only after clearing denominators. Nothing is stated over the
  reals.
* Imported reading, not derived: that `tr(P_u P_v) = |<u,v>|^2 / (|u|^2 |v|^2)` for the
  projector `P_u = u u^* / |u|^2`, that `tr rho^2 > (tr rho)^2 = 1` excludes a density
  matrix (a trace-one positive semidefinite matrix has `tr rho^2 <= 1`), and that equal
  traces against a spanning family force equal operators.

Bounds. `bundle_count_bound` is only the arithmetic step of a counting bound: from
`k (d - 1) <= d^2 - 1` and `d >= 2` it gives `k <= d + 1`. The counting bound it serves has
task: count pairwise disjoint sets of `d - 1` nonzero points of `(Fin d)^2`; comparison
class: every family of such sets that avoids one fixed point; cost measure: the number `k`
of sets. The step from disjointness to `k (d - 1) <= d^2 - 1` (TFQM `bundle_mass_bound`, over
Finset) is not carried. It is not a bound on the number of mutually unbiased bases, and no
statement here concerns dimension 6.

Not carried (OWED or Python only): the odd-characteristic theorem for every finite field
(the TFQM module needs Mathlib and `Classical.choice`; here only q = 3 is in Lean, q = 5, 7
and the prime powers are exact Python checks in `scripts/check_odd_prime_mubs.py`); the
spanning argument that makes `A = rho` an operator equality (Python checks the rank of the
twelve traceless projectors, `d^2 - 1 = 8`); the general-d pseudo-density identity (Python
for d = 2, 3, 5); the frame potential; any normalised vector or square root; the
existence of `d + 1` MUBs in composite dimensions; the discrete Wigner function and the
Weyl-Heisenberg displacement operators (T23); the `if-then-else` overlap literals of
`MubTomographyInversion.lean` and `Mub4GaloisFieldContextuality.lean`, which are replaced by
tables computed from vectors; the 1024-valuation census of `mub_reports.rs`, which the trace
identity replaces.
-/

namespace WitnessedDifference.OddPrimeMubs

open WitnessedDifference.RelativePhaseWitness (Eis eNorm eAdd eMul)
open WitnessedDifference.GaussianIntQuantumReadout (GaussianInt gadd gmul gconj gnorm gneg)
open WitnessedDifference.PauliStrings (Pauli symp act dot)

/-! ## 1. Eisenstein conjugation and the cube roots of unity -/

/-- Complex conjugation on `a + b omega`: `conj omega = omega^2 = -1 - omega`. -/
def eConj (z : Eis) : Eis := (z.1 - z.2, -z.2)

theorem eConj_eConj (z : Eis) : eConj (eConj z) = z := by
  obtain ⟨a, b⟩ := z
  simp only [eConj, Int.neg_neg, Int.sub_neg, Int.sub_add_cancel]

theorem eConj_eAdd (z w : Eis) : eConj (eAdd z w) = eAdd (eConj z) (eConj w) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  refine Prod.ext ?_ ?_ <;> simp only [eConj, eAdd] <;> omega

theorem eConj_eMul (z w : Eis) : eConj (eMul z w) = eMul (eConj z) (eConj w) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only [eConj, eMul, Prod.mk.injEq]
  constructor <;> int_ring

/-- `z * conj z` is the real number `eNorm z`. -/
theorem eMul_eConj (z : Eis) : eMul z (eConj z) = (eNorm z, 0) := by
  obtain ⟨a, b⟩ := z
  simp only [eConj, eMul, eNorm, Prod.mk.injEq]
  constructor <;> int_ring

theorem eNorm_eMul (z w : Eis) : eNorm (eMul z w) = eNorm z * eNorm w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only [eNorm, eMul]
  int_ring

/-- `omega^(k mod 3)`. -/
def w3 (k : Nat) : Eis :=
  match k % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

theorem w3_table :
    eMul (w3 1) (w3 1) = (-1, -1) ∧ eAdd (eAdd (w3 0) (w3 1)) (w3 2) = (0, 0) ∧
    (∀ k, k < 3 → eNorm (w3 k) = 1) := by
  decide

theorem mod3_cases (n : Nat) : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega

/-- The table is a character of `Nat` (hence of Z/3). -/
theorem w3_mul (j k : Nat) : eMul (w3 j) (w3 k) = w3 (j + k) := by
  unfold w3
  rw [Nat.add_mod]
  rcases mod3_cases j with h | h | h <;> rcases mod3_cases k with h' | h' | h' <;>
    simp only [h, h'] <;> decide

/-- Unitarity: `conj (omega^k) = omega^(2k) = omega^(-k)`. -/
theorem w3_conj (k : Nat) : eConj (w3 k) = w3 (2 * k) := by
  unfold w3
  rw [Nat.mul_mod]
  rcases mod3_cases k with h | h | h <;> simp only [h] <;> decide

/-! ## 2. Gauss sums over Z/3 and the characteristic-two failure -/

/-- `sum_{x in Z/3} omega^(c x^2 + d x)`. -/
def gsum3 (c d : Nat) : Eis :=
  eAdd (eAdd (w3 (c * 0 * 0 + d * 0)) (w3 (c * 1 * 1 + d * 1))) (w3 (c * 2 * 2 + d * 2))

/-- Linear character sums: `3` for the trivial character, `0` otherwise. -/
theorem linear_sum_q3 : ∀ c : Fin 3, gsum3 0 c.val = if c = 0 then (3, 0) else (0, 0) := by
  decide

/-- The Weil-sum identity at `q = 3`: `|G(c, d)|^2 = 3` for `c != 0` and every `d`. -/
theorem weil_sum_q3 : ∀ c d : Fin 3, c ≠ 0 →
    eMul (gsum3 c.val d.val) (eConj (gsum3 c.val d.val)) = (3, 0) ∧
    eNorm (gsum3 c.val d.val) = 3 := by
  decide

/-- `g_3 = 1 + 2 omega` and `g_3^2 = -3`. -/
theorem gauss_g3 : gsum3 1 0 = (1, 2) ∧ eMul (gsum3 1 0) (gsum3 1 0) = (-3, 0) ∧
    eNorm (gsum3 1 0) = 3 := by
  decide

/-- The character `(-1)^t` of Z/2. -/
def sgn2 (t : Nat) : Int := if t % 2 = 0 then 1 else -1

/-- `sum_{x in Z/2} (-1)^(c x^2 + d x)`. -/
def gsum2 (c d : Nat) : Int := sgn2 (c * 0 * 0 + d * 0) + sgn2 (c * 1 * 1 + d * 1)

/-- In characteristic two the quadratic sums have `|G|^2` in `{0, 4}`, never `q = 2`. -/
theorem char_two_gauss_fails :
    gsum2 1 0 = 0 ∧ gsum2 1 1 = 2 ∧ ∀ d : Fin 2, gsum2 1 d.val * gsum2 1 d.val ≠ 2 := by
  decide

/-! ## 3. Four mutually unbiased bases of C^3 over Z[omega] -/

/-- Basis `0` is the standard basis; basis `a + 1` has vectors `x ↦ omega^(a x^2 + k x)`. -/
def qvec : Fin 4 → Fin 3 → Fin 3 → Eis
  | ⟨0, _⟩, k, x => if x = k then (1, 0) else (0, 0)
  | ⟨a + 1, _⟩, k, x => w3 (a * x.val * x.val + k.val * x.val)

/-- The Hermitian pairing `sum_x conj (u x) * v x`. -/
def ip3 (u v : Fin 3 → Eis) : Eis :=
  eAdd (eAdd (eMul (eConj (u 0)) (v 0)) (eMul (eConj (u 1)) (v 1))) (eMul (eConj (u 2)) (v 2))

/-- Squared norm of the members of basis `b`. -/
def nrm3 (b : Fin 4) : Int := if b = 0 then 1 else 3

/-- Each basis is orthogonal, with squared norms `1` (standard) or `3` (chirp). -/
theorem qutrit_orthogonal : ∀ (b : Fin 4) (j k : Fin 3),
    ip3 (qvec b j) (qvec b k) = if j = k then (nrm3 b, 0) else (0, 0) := by
  decide

/-- Members of different bases are unbiased: `3 |<u, v>|^2 = |u|^2 |v|^2`. -/
theorem qutrit_unbiased : ∀ b c : Fin 4, b ≠ c → ∀ j k : Fin 3,
    3 * eNorm (ip3 (qvec b j) (qvec c k)) = nrm3 b * nrm3 c := by
  decide

/-- The pairing of two chirp vectors is a Gauss sum in the differences of the labels. -/
theorem qutrit_cross_is_gauss_sum : ∀ a a' j k : Fin 3,
    ip3 (qvec a.succ j) (qvec a'.succ k) = gsum3 (a' - a).val (k - j).val := by
  decide

/-! ## 4. The projector Gram table and tomography inversion -/

/-- `3 tr(P_{b,j} P_{c,k})`, computed from the vectors as `3 |<u,v>|^2 / (|u|^2 |v|^2)`. -/
def ptr (b : Fin 4) (j : Fin 3) (c : Fin 4) (k : Fin 3) : Int :=
  3 * eNorm (ip3 (qvec b j) (qvec c k)) / (nrm3 b * nrm3 c)

/-- The expected table: `3 [j = k]` inside a basis, `1` across bases. -/
def gram3 (b : Fin 4) (j : Fin 3) (c : Fin 4) (k : Fin 3) : Int :=
  if b = c then (if j = k then 3 else 0) else 1

/-- The division in `ptr` is exact. -/
theorem ptr_exact : ∀ b j c k,
    nrm3 b * nrm3 c * ptr b j c k = 3 * eNorm (ip3 (qvec b j) (qvec c k)) := by
  decide

theorem ptr_table : ∀ b j c k, ptr b j c k = gram3 b j c k := by
  decide

/-- Sums over the four bases and over the three members. -/
def sum4 (g : Fin 4 → Int) : Int := g 0 + g 1 + g 2 + g 3
def sum3 (g : Fin 3 → Int) : Int := g 0 + g 1 + g 2

/-- `3 · 3 tr(A P_{c,k})` up to the identity term: `sum_{b,j} p b j * ptr b j c k`. -/
def recon (p : Fin 4 → Fin 3 → Int) (c : Fin 4) (k : Fin 3) : Int :=
  sum4 fun b => sum3 fun j => p b j * ptr b j c k

theorem fin4_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  obtain ⟨c, hc⟩ := c
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> simp

theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  obtain ⟨k, hk⟩ := k
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp

/-- MUB tomography inversion at d = 3. With `p b j = 3 N tr(rho P_{b,j})` (so each basis sums
to `3 N`; rational weights after clearing a denominator), `A = sum p_{b,j}/(3N) P_{b,j} - I`
has `tr(A P_{c,k}) = p_{c,k}/(3N)` for all twelve `(c, k)`; times `9 N` this reads
`recon p c k - 9 N = 3 p c k`. -/
theorem mub_inversion (N : Int) (p : Fin 4 → Fin 3 → Int) (hp : ∀ b, sum3 (p b) = 3 * N)
    (c : Fin 4) (k : Fin 3) : recon p c k - 9 * N = 3 * p c k := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  simp only [sum3] at h0 h1 h2 h3
  simp only [recon, sum4, sum3, ptr_table, gram3]
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [ite_true, ite_false, Int.mul_one, Int.mul_zero] <;>
    omega

/-- The trace of the reconstruction is one: `9 N tr A = sum p b j ptr b j b j - 27 N = 9 N`. -/
theorem mub_inversion_trace (N : Int) (p : Fin 4 → Fin 3 → Int) (hp : ∀ b, sum3 (p b) = 3 * N) :
    (sum4 fun b => sum3 fun j => p b j * ptr b j b j) - 27 * N = 9 * N := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  simp only [sum3] at h0 h1 h2 h3
  simp only [sum4, sum3, ptr_table, gram3]
  simp (config := { decide := true }) only [ite_true, Int.mul_comm _ 3]
  omega

/-- The Born weights `3 tr(P_{b0,j0} P_{b,j})` of each of the twelve projectors are normalised
in every basis and are returned by the inversion. -/
theorem projector_weights_replay (b0 : Fin 4) (j0 : Fin 3) :
    (∀ b, sum3 (fun j => ptr b j b0 j0) = 3) ∧
    ∀ c k, recon (fun b j => ptr b j b0 j0) c k - 9 = 3 * ptr c k b0 j0 := by
  have hp : ∀ b, sum3 (fun j => ptr b j b0 j0) = 3 := by
    revert b0 j0
    decide
  exact ⟨hp, fun c k => mub_inversion 1 _ hp c k⟩

/-! ## 5. One vector from each basis: the pseudo-density identity -/

/-- One member `j_b` of each basis. -/
def pick (j0 j1 j2 j3 : Fin 3) : Fin 4 → Fin 3
  | ⟨0, _⟩ => j0
  | ⟨1, _⟩ => j1
  | ⟨2, _⟩ => j2
  | ⟨_, _⟩ => j3

/-- For `rho = sum_b P_{b, j_b} - I`: `3 tr rho = sum_b ptr - 9 = 3` and
`3 tr rho^2 = sum_{b,c} ptr - 2 sum_b ptr + 9 = 9`, i.e. `tr rho = 1`, `tr rho^2 = 3`. -/
theorem pseudo_density_identity : ∀ j0 j1 j2 j3 : Fin 3,
    (sum4 fun b => ptr b (pick j0 j1 j2 j3 b) b (pick j0 j1 j2 j3 b)) - 9 = 3 ∧
    (sum4 fun b => sum4 fun c => ptr b (pick j0 j1 j2 j3 b) c (pick j0 j1 j2 j3 c)) -
      2 * (sum4 fun b => ptr b (pick j0 j1 j2 j3 b) b (pick j0 j1 j2 j3 b)) + 9 = 9 := by
  simp only [ptr_table]
  decide

/-! ## 6. Isotropic lines of (Z/p)^2 -/

/-- The symplectic form `u.1 v.2 - u.2 v.1 mod p`, with `-1` written as `p - 1`. -/
def sympl (p : Nat) (u v : Nat × Nat) : Nat := (u.1 * v.2 + (p - 1) * (u.2 * v.1)) % p

/-- Lines through the origin: `none` is `{q = 0}`, `some m` is `{y = m q}`. -/
def onLine (p : Nat) : Option Nat → Nat × Nat → Prop
  | none, u => u.1 = 0
  | some m, u => u.2 = m * u.1 % p

instance (p : Nat) (d : Option Nat) (u : Nat × Nat) : Decidable (onLine p d u) := by
  cases d <;> unfold onLine <;> infer_instance

theorem mul_sub_one_add (p a : Nat) (hp : 0 < p) : a + (p - 1) * a = p * a := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sympl_alternating (p : Nat) (hp : 0 < p) (u : Nat × Nat) : sympl p u u = 0 := by
  unfold sympl
  rw [Nat.mul_comm u.2 u.1, mul_sub_one_add p _ hp, Nat.mul_mod_right]

theorem line_isotropic (p : Nat) (hp : 0 < p) (d : Option Nat) (u v : Nat × Nat)
    (hu : onLine p d u) (hv : onLine p d v) : sympl p u v = 0 := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  cases d with
  | none =>
    simp only [onLine] at hu hv
    simp [sympl, hu, hv]
  | some m =>
    simp only [onLine] at hu hv
    simp only [sympl, hu, hv]
    have hA : u1 * (m * v1 % p) % p = u1 * (m * v1) % p := Nat.mul_mod_mod _ _ _
    have hB : (p - 1) * (m * u1 % p * v1) % p = (p - 1) * (m * u1 * v1) % p := by
      rw [← Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
    rw [Nat.add_mod, hA, hB, ← Nat.add_mod]
    have hc : u1 * (m * v1) = m * u1 * v1 := by
      rw [Nat.mul_comm m u1, Nat.mul_assoc]
    rw [hc, mul_sub_one_add p _ hp, Nat.mul_mod_right]

/-- Each line is closed under addition mod `p`. -/
theorem line_closed (p : Nat) (d : Option Nat) (u v : Nat × Nat)
    (hu : onLine p d u) (hv : onLine p d v) :
    onLine p d ((u.1 + v.1) % p, (u.2 + v.2) % p) := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  cases d with
  | none =>
    simp only [onLine] at hu hv ⊢
    simp [hu, hv]
  | some m =>
    simp only [onLine] at hu hv ⊢
    rw [hu, hv, Nat.mul_mod_mod, ← Nat.add_mod, Nat.mul_add]

/-- The points of `(Z/p)^2`, its nonzero points and its `p + 1` lines. -/
def pts (p : Nat) : List (Nat × Nat) :=
  (List.range p).flatMap fun a => (List.range p).map fun b => (a, b)
def nonzeroPts (p : Nat) : List (Nat × Nat) := (pts p).filter fun u => u ≠ (0, 0)
def lines (p : Nat) : List (Option Nat) := none :: (List.range p).map some

/-- The lines partition the nonzero points: `p + 1` lines of `p - 1` nonzero points each, and
every one of the `p^2 - 1` nonzero points on exactly one line. -/
def RayPartition (p : Nat) : Prop :=
  (lines p).length = p + 1 ∧ (nonzeroPts p).length = p * p - 1 ∧
  (∀ d ∈ lines p, ((nonzeroPts p).filter fun u => decide (onLine p d u)).length = p - 1) ∧
  ∀ u ∈ nonzeroPts p, ((lines p).filter fun d => decide (onLine p d u)).length = 1

instance (p : Nat) : Decidable (RayPartition p) := by unfold RayPartition; infer_instance

theorem ray_partition_3 : RayPartition 3 := by decide
theorem ray_partition_5 : RayPartition 5 := by decide
theorem ray_partition_7 : RayPartition 7 := by decide

/-- In Z/4 the point `(2, 0)` lies on the lines `y = 0` and `y = 2 q`. -/
theorem composite_four_not_partition :
    onLine 4 (some 0) (2, 0) ∧ onLine 4 (some 2) (2, 0) ∧ ¬ RayPartition 4 := by
  decide

theorem composite_six_not_partition : ¬ RayPartition 6 := by decide

/-- The arithmetic step of the counting bound: `k (d - 1) <= d^2 - 1` and `d >= 2` give
`k <= d + 1`. -/
theorem bundle_count_bound (d k : Nat) (hd : 2 ≤ d) (h : k * (d - 1) ≤ d * d - 1) :
    k ≤ d + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hsq : (n + 2) * (n + 2) - 1 = (n + 3) * (n + 1) := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  rw [hsq, show n + 2 - 1 = n + 1 by omega] at h
  have := Nat.le_of_mul_le_mul_right h (by omega : 0 < n + 1)
  omega

/-! ## 7. Characteristic two, d = 4: five isotropic lines -/

/-- A label `(x1, z1, x2, z2)` in F_2^4. -/
abbrev Lab := Bool × Bool × Bool × Bool

/-- The Hermitian Pauli string of a label: `i^(x·z) X^x Z^z`. -/
def toPauli (l : Lab) : Pauli :=
  ⟨if dot [l.1, l.2.2.1] [l.2.1, l.2.2.2] then 1 else 0, [l.1, l.2.2.1], [l.2.1, l.2.2.2]⟩

/-- The symplectic form of the labels, read through `PauliStrings.symp`. -/
def spL (u v : Lab) : Bool := symp (toPauli u) (toPauli v)

def addL (u v : Lab) : Lab := (u.1 ^^ v.1, u.2.1 ^^ v.2.1, u.2.2.1 ^^ v.2.2.1, u.2.2.2 ^^ v.2.2.2)

def zeroL : Lab := (false, false, false, false)

def allLabs : List Lab :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].flatMap fun c =>
    [false, true].map fun d => (a, b, c, d)

def nzLabs : List Lab := allLabs.filter fun l => l ≠ zeroL

/-- `spL` is `x1 z1' + z1 x1' + x2 z2' + z2 x2'` mod 2. -/
theorem spL_formula : ∀ u ∈ allLabs, ∀ v ∈ allLabs,
    spL u v = ((u.1 && v.2.1) ^^ (u.2.1 && v.1) ^^ (u.2.2.1 && v.2.2.2) ^^ (u.2.2.2 && v.2.2.1)) := by
  decide

/-- The five lines (the TFQM `line0` to `line4`). -/
def d4line : Fin 5 → List Lab
  | ⟨0, _⟩ => [(false, true, false, false), (false, false, false, true), (false, true, false, true)]
  | ⟨1, _⟩ => [(true, false, false, false), (false, false, true, false), (true, false, true, false)]
  | ⟨2, _⟩ => [(true, true, false, false), (false, false, true, true), (true, true, true, true)]
  | ⟨3, _⟩ => [(false, true, true, false), (true, false, true, true), (true, true, false, true)]
  | ⟨_, _⟩ => [(false, true, true, true), (true, true, true, false), (true, false, false, true)]

theorem d4_lines_isotropic : ∀ b, ∀ u ∈ d4line b, ∀ v ∈ d4line b, spL u v = false := by
  decide

theorem d4_lines_closed : ∀ b, ∀ u ∈ d4line b, ∀ v ∈ d4line b, u ≠ v → addL u v ∈ d4line b := by
  decide

theorem d4_partition :
    nzLabs.length = 15 ∧ (∀ b, (d4line b).length = 3 ∧ zeroL ∉ d4line b) ∧
    ∀ u ∈ nzLabs, ((List.finRange 5).filter fun b => decide (u ∈ d4line b)).length = 1 := by
  decide

/-- Each line is a maximal commuting set: a nonzero label commuting with the line lies on it. -/
theorem d4_lines_maximal :
    ∀ b, ∀ u ∈ nzLabs, (∀ v ∈ d4line b, spL u v = false) → u ∈ d4line b := by
  decide

/-! ## 8. Characteristic two, d = 4: the twenty eigenvectors over Z[i] -/

/-- Computational basis states of two sites, in the order `00, 01, 10, 11`. -/
def bits : List (List Bool) := [[false, false], [false, true], [true, false], [true, true]]

/-- `i^k` in Z[i]. -/
def ipow : Fin 4 → GaussianInt
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨0, 1⟩
  | ⟨2, _⟩ => ⟨-1, 0⟩
  | ⟨_, _⟩ => ⟨0, -1⟩

/-- A vector of C^4 with Z[i] entries, indexed by basis states. -/
def mk4 (a b c d : GaussianInt) : List Bool → GaussianInt
  | [false, false] => a
  | [false, true] => b
  | [true, false] => c
  | [true, true] => d
  | _ => ⟨0, 0⟩

def gOne : GaussianInt := ⟨1, 0⟩
def gMinus : GaussianInt := ⟨-1, 0⟩
def gImag : GaussianInt := ⟨0, 1⟩
def gNegImag : GaussianInt := ⟨0, -1⟩
def gZero : GaussianInt := ⟨0, 0⟩

/-- Twenty unnormalised vectors: four for each line. -/
def d4vec : Fin 5 → Fin 4 → List Bool → GaussianInt
  | ⟨0, _⟩, ⟨0, _⟩ => mk4 gOne gZero gZero gZero
  | ⟨0, _⟩, ⟨1, _⟩ => mk4 gZero gOne gZero gZero
  | ⟨0, _⟩, ⟨2, _⟩ => mk4 gZero gZero gOne gZero
  | ⟨0, _⟩, ⟨_, _⟩ => mk4 gZero gZero gZero gOne
  | ⟨1, _⟩, ⟨0, _⟩ => mk4 gOne gOne gOne gOne
  | ⟨1, _⟩, ⟨1, _⟩ => mk4 gOne gOne gMinus gMinus
  | ⟨1, _⟩, ⟨2, _⟩ => mk4 gOne gMinus gOne gMinus
  | ⟨1, _⟩, ⟨_, _⟩ => mk4 gOne gMinus gMinus gOne
  | ⟨2, _⟩, ⟨0, _⟩ => mk4 gOne gImag gImag gMinus
  | ⟨2, _⟩, ⟨1, _⟩ => mk4 gOne gImag gNegImag gOne
  | ⟨2, _⟩, ⟨2, _⟩ => mk4 gOne gNegImag gImag gOne
  | ⟨2, _⟩, ⟨_, _⟩ => mk4 gOne gNegImag gNegImag gMinus
  | ⟨3, _⟩, ⟨0, _⟩ => mk4 gOne gOne gImag gNegImag
  | ⟨3, _⟩, ⟨1, _⟩ => mk4 gOne gOne gNegImag gImag
  | ⟨3, _⟩, ⟨2, _⟩ => mk4 gOne gMinus gImag gImag
  | ⟨3, _⟩, ⟨_, _⟩ => mk4 gOne gMinus gNegImag gNegImag
  | ⟨_, _⟩, ⟨0, _⟩ => mk4 gOne gImag gOne gNegImag
  | ⟨_, _⟩, ⟨1, _⟩ => mk4 gOne gImag gMinus gImag
  | ⟨_, _⟩, ⟨2, _⟩ => mk4 gOne gNegImag gOne gImag
  | ⟨_, _⟩, ⟨_, _⟩ => mk4 gOne gNegImag gMinus gNegImag

/-- `P v = (-1)^s v` for the Pauli string `a`, read through `act`: the basis state `c` goes to
`i^k |c'⟩`, so the condition is `i^k v(c) = (-1)^s v(c')` for every `c`. -/
def Eigen (a : Pauli) (v : List Bool → GaussianInt) (s : Bool) : Prop :=
  ∀ c ∈ bits, gmul (ipow (act a (0, c)).1) (v c) =
    if s then gneg (v (act a (0, c)).2) else v (act a (0, c)).2

instance (a : Pauli) (v : List Bool → GaussianInt) (s : Bool) : Decidable (Eigen a v s) := by
  unfold Eigen; infer_instance

theorem d4_eigenvectors : ∀ b k, ∀ u ∈ d4line b,
    Eigen (toPauli u) (d4vec b k) true ∨ Eigen (toPauli u) (d4vec b k) false := by
  decide

/-- The Hermitian pairing on C^4. -/
def ip4 (u v : List Bool → GaussianInt) : GaussianInt :=
  bits.foldr (fun s acc => gadd (gmul (gconj (u s)) (v s)) acc) ⟨0, 0⟩

def nrm4 (b : Fin 5) : Int := if b = 0 then 1 else 4

theorem d4_orthogonal : ∀ (b : Fin 5) (j k : Fin 4),
    ip4 (d4vec b j) (d4vec b k) = if j = k then ⟨nrm4 b, 0⟩ else ⟨0, 0⟩ := by
  decide

theorem d4_unbiased : ∀ b c : Fin 5, b ≠ c → ∀ j k : Fin 4,
    4 * gnorm (ip4 (d4vec b j) (d4vec c k)) = nrm4 b * nrm4 c := by
  decide

/-! ## 9. Three commuting labels in F_2^4 -/

/-- Three distinct nonzero pairwise commuting labels are closed under addition: a
two-dimensional isotropic subspace of F_2^4 is its own symplectic complement. Two commuting
labels need not share one of the five lines (for example `(0,1,0,0)` and `(0,0,1,0)`). -/
theorem isotropic_triple_closed : ∀ u ∈ nzLabs, ∀ v ∈ nzLabs, ∀ w ∈ nzLabs,
    (u ≠ v ∧ w ≠ u ∧ w ≠ v ∧ spL u v = false ∧ spL u w = false ∧ spL v w = false) →
    w = addL u v := by
  decide

/-- The pair `(0,1,0,0)`, `(0,0,1,0)` (the strings `Z I` and `I X`) commutes and lies on no
common line. -/
theorem commuting_pair_off_lines :
    spL (false, true, false, false) (false, false, true, false) = false ∧
    ∀ b, ¬ ((false, true, false, false) ∈ d4line b ∧ (false, false, true, false) ∈ d4line b) := by
  decide

end WitnessedDifference.OddPrimeMubs
