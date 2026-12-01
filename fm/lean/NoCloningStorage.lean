import WitnessedDifference.GaussianIntQuantumReadout

/-!
# No-cloning over Z[i] and the 3/4 bound for classical storage of a qubit

Sources (read-only; this module is a Lean 4.33 core-only reconstruction from the stated
claims, not a copy of any legacy proof):
* PFP (proposal_fidelity_protocol_pfp) at revision `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_quantum_physics/src/no_cloning.rs` (`exact_obstruction` t(1 - t),
  `cloning_witness`), `code/rust/core_quantum_physics/src/classical_storage.rs` (module
  text: the bound S <= 3/4 and the identity 3/4 - S = sum_l d_l / 8),
  `code/rust/tests/core_quantum_physics/classical_storage.rs` (Z storage, rotated storage
  along (3/5) X + (4/5) Z, refined letters, Y storage) and
  `code/rust/tests/core_quantum_physics/states_channels_exact_tests.rs` (test
  `no_cloning_obstruction_and_broadcasting_are_phase_independent`).
* TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
  `dag/derivations/13_finite_qm_information/tfq_2612_qi_no_cloning_pair.md` (Gram argument,
  status CONDITIONAL), `code/python/src/majorana/test_no_cloning.py` (linearity witness,
  classical product copy), `dag/derivations/30_constructor_theory/tfq_2009_ct_qubit_no_cloning_finite_target.md`
  and `dag/derivations/19_finite_qg/sources/frontier_finite_targets_proofs.md` section 1.2
  (six Pauli eigenstates), `dag/derivations/10_finite_qm_core/sources/finite_quantum_mechanics.md`
  (the sharp classical-storage obstruction, written proof only).

Layer: structural obstruction. Parts B to D are obstructions to cloning maps under stated
hypotheses (Gram preservation, additivity); Part E is a sharp bound on a finite score with an
attaining fixture. None of it is an operational specification or a performed witnessing.

Content.
* Part A, Z[i] arithmetic on `GaussianInt` of `GaussianIntQuantumReadout`: `gnorm_gmul`,
  `gmul_eq_zero` (Z[i] has no zero divisors), `gram_cases` (z z = z m forces z = 0 or z = m),
  `idempotent_cases` (z = z ^ 2 forces z in {0, 1}).
* Part B, vector cloning: vectors are lists over Z[i], `ip` the Hermitian inner product,
  `tensor` the Kronecker product; `ip_tensor` states that inner products of Kronecker
  products factor. `no_cloning_gram`: if a map `U` preserves the inner product of the inputs
  `ψ ⊗ e`, `φ ⊗ e` and sends them to `ψ ⊗ ψ`, `φ ⊗ φ`, then z z = z <e, e> for z = <ψ, φ>.
  `no_cloning_pair`: if `U` preserves the Gram matrix of the two inputs and clones both, then
  `ψ`, `φ` are orthogonal or equal (no normalisation or linearity of `U` is assumed; equal
  norms are forced). `no_cloning_up_to_scalar`: if `U` preserves the whole Gram matrix of the
  two inputs, the blank is nonzero and the outputs are `α (ψ ⊗ ψ)`, `β (φ ⊗ φ)` for any
  scalars (in particular phases), then t = |<ψ, φ>|^2 is 0 or <ψ, ψ> <φ, φ>, the cleared form
  of t (1 - t) = 0 for the transition probability. Instances: `pair_50_34_values`,
  `pair_50_34_not_clonable`, `pair_50_34_not_clonable_up_to_scalar` (ψ = (5, 0), φ = (3, 4):
  overlap 15, norms 25, 15 * 25 != 15 ^ 2, t = 225 != 625), `cnot_clones_basis` (positive
  control).
* Part C, linearity: `additive_copy_forced` (every additive map on Z^4 copying |0>, |1> into
  the blank |0> sends |+>|0> to |00> + |11>, never a multiple of |+>|+>), `cnot_instance`
  (CNOT satisfies the hypotheses and is injective), `basisCloner_not_injective` (the legacy
  toy map merges |10> and |11>), `copy_broadcasts_not_clones` (the linear classical copy has
  both marginals w but is not the product w ⊗ w on a mixed weight; the product copy is
  quadratic).
* Part D, six Pauli eigenstates: `xz_completeness_and_clone_defect`,
  `no_additive_xz_cloner` (no additive map clones |0>, |1>, |+>, |->; the cloner is written
  as Ψ = 2 Φ, an `Int`-valued additive map on integer real 2 x 2 matrices, so a Q(i)-additive
  cloner is covered only when 2 Φ is integer valued on integer real matrices),
  `three_states_clonable` (an additive map clones |0>, |1>, |+>, so all four are needed),
  `cloneZ_facts` (Z measure-and-prepare is additive, clones |0>, |1>, not |+>, preserves
  trace),
  `six_state_overlaps` (squared overlaps 1, 0, 1/2), `six_state_census` (10 of the 64 subsets
  are pairwise equal-or-orthogonal: empty, 6 singletons, 3 antipodal pairs), and
  `le_square_endpoint` (x <= x ^ 2 on [0, 1] forces x in {0, 1}).
* Part E, classical storage. A letter is an effect F = [[a, br + i bi], [br - i bi, d]] / D and
  a preparation σ = [[qa, qr + i qi], [qr - i qi, qd]] / E with integer entries (common
  denominators D for effects and E for preparations, which covers all rational data). The
  effect scale is fixed by the data: with T = `traceSum` (the cleared total effect trace),
  D = T / 2 makes Σ_l tr F_l = 2; every preparation has cleared trace E. The channel is
  Φ(ρ) = Σ_l tr(F_l ρ) σ_l, and `total` is 16 D E S = 8 E T S with S the average of
  tr(P Φ(P)) over P in Z+, Z-, X+, X-. `storage_gap_identity`: 6 E T - total = 2 Σ_l D E d_l,
  that is 3/4 - S = (1/8) Σ_l d_l, d_l = w_l - f_X s_X - f_Z s_Z.
  `slack_nonneg`: positivity of F and σ gives d_l >= 0 (a Cauchy-Schwarz step without square
  roots). `storage_bound`: total <= 6 E T, that is S <= 3/4.
  `identity_storage_not_classical`: no such list reaches S = 1, the value of the identity
  channel. Refusals (`storage_refusals`, `mixedTrace_no_common_E`): a nonpositive effect
  reaches S = 1, a nonpositive preparation exceeds 3/4, and preparations of different traces
  have no common E.
  Fixtures: `z_storage_attains` (survivals 1, 1, 1/2, 1/2), `rotated_storage_attains`
  (41/50, 41/50, 17/25, 17/25), `refined_storage_attains` (all 3/4, with an extra zero
  letter), `y_storage_margin` (S = 1/2, gap 1/4, slacks 1).

Bound (Part E). Task: transfer an unknown qubit through a finite classical alphabet and back,
scored on the four equiprobable inputs Z+, Z-, X+, X-. Comparison class: every finite list of
letters with positive semidefinite rational effects of total trace 2 and positive
semidefinite rational preparations of trace 1 (this contains every measure-and-prepare qubit
channel; only the trace of Σ_l F_l = I is used). Cost measure: the average survival S, a score
to be maximised. Value: max S = 3/4, attained (`z_storage_attains`).

Admissions: `S0_lean_core_host`; `composite_tensor_pairing_admission` (the composite of two
registers is the Kronecker list `tensor`, with its inner product); `frame_additivity_admission`
(the additivity hypothesis on cloning maps in Parts C and D); the chosen carriers (`GaussianInt`
from `GaussianIntQuantumReadout`, lists for vectors, `Int` with cleared denominators for
rationals, unnormalised integer vectors and doubled projectors); positivity of a 2 x 2
Hermitian matrix read as nonnegative diagonal and nonnegative determinant; the measure-and-
prepare form of a classical storage protocol, taken from the source, not derived.

Restated: (1) the PFP doc says a non-orthogonal, non-identical pair "cannot be cloned by any
linear unitary"; here the hypothesis is weaker (only the Gram matrix of the two inputs is
preserved) and vector cloning is distinguished from cloning up to output scalars
(`no_cloning_up_to_scalar`).
(2) The source pair theorem assumes normalised vectors; here norms are free and equal norms
follow. (3) The legacy linearity harness checks one map, `basisCloner`, which is not a CNOT;
here the statement covers every additive map, and CNOT is the named instance. (4) The legacy
classical countermodel product-copies weights; here broadcasting (the linear copy, correlated
output) is separated from product cloning (quadratic). (5) The six-state record's note says
13 subsets; the census gives 10. (6) The storage bound is stated for any positive effects
(scaled to total trace 2), not only for POVMs. (7) The six-state no-cloner is stated for
`Int`-valued Ψ = 2 Φ on integer real matrices, not for Q(i)-valued maps.

Not carried: the converse of `no_cloning_pair` for families (an orthogonal family can be
cloned by some unitary) beyond the CNOT instance; the Barnum et al. broadcasting theorem; the
optimal symmetric 1 to 2 qubit cloning fidelity 5/6 (a cited formula, recomputed as a value by
`scripts/check_no_cloning_storage.py`); complete positivity and trace preservation of the X
and Y measure-and-prepare maps; fidelity monotonicity under channels (the premise x <= x ^ 2);
the operational derivation of the measure-and-prepare form; real or continuum versions; the
static classical table of the PFP tests.
-/

namespace WitnessedDifference.NoCloningStorage

open WitnessedDifference.GaussianIntQuantumReadout

set_option linter.unusedSimpArgs false

/-- Integer ring normalisation: expand, sort monomials, close by linear arithmetic. -/
macro "zring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; (try simp only [← Int.mul_assoc]); try omega))

/-- `zring` applied to every hypothesis and the goal. -/
macro "zring_all" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add] at *; (try simp only [← Int.mul_assoc] at *); try omega))

/-! ### Part A: Gaussian-integer arithmetic -/

def gsub (z w : GaussianInt) : GaussianInt := gadd z (gneg w)

theorem gnorm_gmul (z w : GaussianInt) : gnorm (gmul z w) = gnorm z * gnorm w := by
  cases z; cases w
  simp only [gnorm, gmul]
  zring

theorem gnorm_eq_zero (z : GaussianInt) (h : gnorm z = 0) : z = gzero := by
  cases z with
  | mk a b =>
    simp only [gnorm] at h
    have ha := int_sq_nonneg a
    have hb := int_sq_nonneg b
    have h1 : a * a = 0 := by omega
    have h2 : b * b = 0 := by omega
    have e1 : a = 0 := by
      rcases Int.mul_eq_zero.mp h1 with h | h <;> exact h
    have e2 : b = 0 := by
      rcases Int.mul_eq_zero.mp h2 with h | h <;> exact h
    subst e1; subst e2; rfl

theorem gmul_eq_zero {z w : GaussianInt} (h : gmul z w = gzero) : z = gzero ∨ w = gzero := by
  have hn : gnorm z * gnorm w = 0 := by rw [← gnorm_gmul, h]; rfl
  rcases Int.mul_eq_zero.mp hn with h0 | h0
  · exact Or.inl (gnorm_eq_zero z h0)
  · exact Or.inr (gnorm_eq_zero w h0)

/-- The Gram ring lemma: `z * z = z * m` forces `z = 0` or `z = m` in `Z[i]`. -/
theorem gram_cases {z m : GaussianInt} (h : gmul z z = gmul z m) : z = gzero ∨ z = m := by
  have h1 := congrArg GaussianInt.re h
  have h2 := congrArg GaussianInt.im h
  have h0 : gmul z (gsub z m) = gzero := by
    cases z; cases m
    simp only [gmul] at h1 h2
    apply gaussian_ext
    · simp only [gmul, gsub, gadd, gneg, gzero]; zring_all
    · simp only [gmul, gsub, gadd, gneg, gzero]; zring_all
  rcases gmul_eq_zero h0 with hz | hz
  · exact Or.inl hz
  · right
    cases z; cases m
    have r := congrArg GaussianInt.re hz
    have i := congrArg GaussianInt.im hz
    simp only [gsub, gadd, gneg, gzero] at r i
    apply gaussian_ext
    · dsimp only at r i ⊢; omega
    · dsimp only at r i ⊢; omega

/-- Normalised form of the obstruction: an overlap with `z = z ^ 2` is `0` or `1`. -/
theorem idempotent_cases (z : GaussianInt) (h : gmul z z = z) : z = gzero ∨ z = gone := by
  apply gram_cases
  rw [h]
  cases z
  apply gaussian_ext <;> simp only [gmul, gone] <;> omega

/-! ### Part B: Gram obstruction for vector cloning over `Z[i]` -/

/-- Finite vectors over `Z[i]`. -/
abbrev GVec := List GaussianInt

/-- Hermitian inner product, conjugate-linear in the first slot. -/
def ip : GVec → GVec → GaussianInt
  | a :: as, b :: bs => gadd (gmul (gconj a) b) (ip as bs)
  | _, _ => gzero

def smul (c : GaussianInt) (v : GVec) : GVec := v.map (gmul c)

/-- Kronecker product of coordinate vectors (first factor is the outer index). -/
def tensor : GVec → GVec → GVec
  | [], _ => []
  | a :: as, v => smul a v ++ tensor as v

def vsub : GVec → GVec → GVec
  | a :: as, b :: bs => gsub a b :: vsub as bs
  | _, _ => []

theorem gzero_gadd (z : GaussianInt) : gadd gzero z = z := by
  cases z; apply gaussian_ext <;> simp only [gadd, gzero] <;> omega

theorem gadd_assoc (x y z : GaussianInt) : gadd (gadd x y) z = gadd x (gadd y z) := by
  cases x; cases y; cases z; apply gaussian_ext <;> simp only [gadd] <;> omega

theorem ip_append {x x' : GVec} (y y' : GVec) (h : x.length = x'.length) :
    ip (x ++ y) (x' ++ y') = gadd (ip x x') (ip y y') := by
  induction x generalizing x' with
  | nil =>
    cases x' with
    | nil => exact (gzero_gadd _).symm
    | cons b bs => cases h
  | cons a as ih =>
    cases x' with
    | nil => cases h
    | cons b bs =>
      simp only [List.cons_append, ip]
      rw [ih (by simpa using h), gadd_assoc]

theorem ip_smul (c d : GaussianInt) (v w : GVec) :
    ip (smul c v) (smul d w) = gmul (gmul (gconj c) d) (ip v w) := by
  induction v generalizing w with
  | nil =>
    cases c; cases d
    apply gaussian_ext <;> simp only [smul, List.map, ip, gmul, gconj, gzero] <;> zring
  | cons a as ih =>
    cases w with
    | nil =>
      cases c; cases d
      apply gaussian_ext <;> simp only [smul, List.map, ip, gmul, gconj, gzero] <;> zring
    | cons b bs =>
      have hs : ip (smul c (a :: as)) (smul d (b :: bs)) =
          gadd (gmul (gconj (gmul c a)) (gmul d b)) (ip (smul c as) (smul d bs)) := rfl
      rw [hs, ih bs]
      simp only [ip]
      generalize ip as bs = t
      cases c; cases d; cases a; cases b; cases t
      apply gaussian_ext <;> simp only [gadd, gmul, gconj] <;> zring

theorem length_smul (c : GaussianInt) (v : GVec) : (smul c v).length = v.length := by
  simp [smul]

/-- Inner products of Kronecker products factor. -/
theorem ip_tensor (u u' v w : GVec) (hu : u.length = u'.length) (hv : v.length = w.length) :
    ip (tensor u v) (tensor u' w) = gmul (ip u u') (ip v w) := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil =>
      apply gaussian_ext <;> simp only [tensor, ip, gmul, gzero] <;> zring
    | cons b bs => cases hu
  | cons a as ih =>
    cases u' with
    | nil => cases hu
    | cons b bs =>
      simp only [tensor]
      rw [ip_append _ _ (by rw [length_smul, length_smul, hv]), ip_smul,
        ih bs (by simpa using hu)]
      simp only [ip]
      generalize ip as bs = t
      generalize ip v w = s
      cases a; cases b; cases t; cases s
      apply gaussian_ext <;> simp only [gadd, gmul, gconj] <;> zring

theorem ip_self_parts (v : GVec) : (ip v v).im = 0 ∧ 0 ≤ (ip v v).re := by
  induction v with
  | nil => exact ⟨rfl, Int.le_refl 0⟩
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := ih
    have hn := gnorm_nonneg a
    cases a with
    | mk x y =>
      simp only [ip, gadd, gmul, gconj, gnorm] at h1 h2 hn ⊢
      constructor
      · zring
      · zring

theorem ip_self_eq_zero (v : GVec) (h : ip v v = gzero) : v = List.replicate v.length gzero := by
  induction v with
  | nil => rfl
  | cons a as ih =>
    have hp := ip_self_parts as
    have hn := gnorm_nonneg a
    have hr := congrArg GaussianInt.re h
    have hre : gnorm a + (ip as as).re = 0 := by
      have e1 : (ip (a :: as) (a :: as)).re = (gmul (gconj a) a).re + (ip as as).re := rfl
      have e2 : (gmul (gconj a) a).re = gnorm a := by
        cases a; simp only [gmul, gconj, gnorm]; zring
      have e3 : gzero.re = 0 := rfl
      omega
    have ha : a = gzero := gnorm_eq_zero a (by omega)
    have has : ip as as = gzero := by
      apply gaussian_ext
      · show _ = (0 : Int); omega
      · exact hp.1
    rw [ha]
    conv => lhs; rw [ih has]
    rfl

theorem ip_zero_left (n : Nat) (y : GVec) : ip (List.replicate n gzero) y = gzero := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    cases y with
    | nil => rfl
    | cons b bs =>
      simp only [List.replicate, ip]
      rw [ih bs]
      cases b; apply gaussian_ext <;> simp only [gadd, gmul, gconj, gzero] <;> zring

theorem ip_conj (x y : GVec) : ip y x = gconj (ip x y) := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a as ih =>
    cases y with
    | nil => rfl
    | cons b bs =>
      simp only [ip]
      rw [ih bs]
      generalize ip as bs = t
      cases a; cases b; cases t
      apply gaussian_ext <;> simp only [gadd, gmul, gconj] <;> zring

theorem ip_vsub (x y : GVec) (h : x.length = y.length) :
    ip (vsub x y) (vsub x y) = gadd (gsub (ip x x) (ip x y)) (gsub (ip y y) (ip y x)) := by
  induction x generalizing y with
  | nil => cases y with
    | nil => apply gaussian_ext <;> simp only [vsub, ip, gadd, gsub, gneg, gzero] <;> omega
    | cons b bs => cases h
  | cons a as ih =>
    cases y with
    | nil => cases h
    | cons b bs =>
      simp only [vsub, ip]
      rw [ih bs (by simpa using h)]
      generalize ip as as = p
      generalize ip as bs = q
      generalize ip bs bs = r
      generalize ip bs as = s
      cases a; cases b; cases p; cases q; cases r; cases s
      apply gaussian_ext <;> simp only [gadd, gsub, gneg, gmul, gconj] <;> zring

theorem vsub_zero_eq (x y : GVec) (h : x.length = y.length)
    (hz : vsub x y = List.replicate x.length gzero) : x = y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons b bs => cases h
  | cons a as ih =>
    cases y with
    | nil => cases h
    | cons b bs =>
      simp only [vsub, List.length_cons, List.replicate, List.cons.injEq] at hz
      obtain ⟨h1, h2⟩ := hz
      have hab : a = b := by
        cases a; cases b
        have r := congrArg GaussianInt.re h1
        have i := congrArg GaussianInt.im h1
        simp only [gsub, gadd, gneg, gzero] at r i
        apply gaussian_ext
        · dsimp only at r i ⊢; omega
        · dsimp only at r i ⊢; omega
      rw [hab, ih bs (by simpa using h) h2]

/-- Gram identity of a cloner. If `U` preserves the inner product of the two inputs
`ψ ⊗ e`, `φ ⊗ e` and sends them to `ψ ⊗ ψ`, `φ ⊗ φ`, then the overlap `z = <ψ, φ>`
satisfies `z * z = z * <e, e>`. No linearity of `U` is used. -/
theorem no_cloning_gram (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)
    (hU : ip (U (tensor ψ e)) (U (tensor φ e)) = ip (tensor ψ e) (tensor φ e))
    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ) :
    gmul (ip ψ φ) (ip ψ φ) = gmul (ip ψ φ) (ip e e) := by
  rw [hψ, hφ, ip_tensor _ _ _ _ hlen hlen, ip_tensor _ _ _ _ hlen rfl] at hU
  exact hU

/-- No-cloning for a pair. A map that preserves the Gram matrix of `{ψ ⊗ e, φ ⊗ e}` and
clones `ψ` and `φ` exists only if `ψ` and `φ` are orthogonal or equal. -/
theorem no_cloning_pair (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)
    (hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],
      ip (U x) (U y) = ip x y)
    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ) :
    ip ψ φ = gzero ∨ ψ = φ := by
  have hψψ := no_cloning_gram ψ ψ e rfl U (hU _ (by simp) _ (by simp)) hψ hψ
  have hφφ := no_cloning_gram φ φ e rfl U (hU _ (by simp) _ (by simp)) hφ hφ
  have hψφ := no_cloning_gram ψ φ e hlen U (hU _ (by simp) _ (by simp)) hψ hφ
  rcases gram_cases hψφ with h | h
  · exact Or.inl h
  rcases gram_cases hψψ with h1 | h1
  · left
    rw [ip_self_eq_zero ψ h1, ip_zero_left]
  rcases gram_cases hφφ with h2 | h2
  · left
    rw [ip_self_eq_zero φ h2, ip_conj, ip_zero_left]
    rfl
  right
  have hM := (ip_self_parts e).1
  have hconj : ip φ ψ = ip e e := by
    rw [ip_conj, h]
    apply gaussian_ext
    · rfl
    · show -(ip e e).im = (ip e e).im; omega
  have hz : ip (vsub ψ φ) (vsub ψ φ) = gzero := by
    rw [ip_vsub ψ φ hlen, h1, h2, h, hconj]
    apply gaussian_ext <;> simp only [gadd, gsub, gneg, gzero] <;> omega
  have hv := ip_self_eq_zero _ hz
  apply vsub_zero_eq ψ φ hlen
  rw [hv]
  congr 1
  clear hv hz hU hψ hφ hψψ hφφ hψφ h h1 h2 hconj
  induction ψ generalizing φ with
  | nil => cases φ <;> rfl
  | cons a as ih =>
    cases φ with
    | nil => cases hlen
    | cons b bs =>
      simp only [vsub, List.length_cons]
      rw [ih bs (by simpa using hlen)]

theorem conj_mul_self (α : GaussianInt) : gmul (gconj α) α = ⟨gnorm α, 0⟩ := by
  cases α; apply gaussian_ext <;> simp only [gmul, gconj, gnorm] <;> zring

theorem gmul_real (z w : GaussianInt) (hz : z.im = 0) (hw : w.im = 0) :
    gmul z w = ⟨z.re * w.re, 0⟩ := by
  cases z; cases w
  simp only at hz hw
  subst hz; subst hw
  apply gaussian_ext <;> simp only [gmul] <;> zring

theorem gnorm_gconj (α : GaussianInt) : gnorm (gconj α) = gnorm α := by
  cases α; simp only [gnorm, gconj]; zring

/-- Gram identity of a cloner up to output scalars `γ`, `δ`. -/
theorem scalar_clone_gram (x y e : GVec) (hl : x.length = y.length) (U : GVec → GVec)
    (γ δ : GaussianInt) (h1 : U (tensor x e) = smul γ (tensor x x))
    (h2 : U (tensor y e) = smul δ (tensor y y))
    (h : ip (U (tensor x e)) (U (tensor y e)) = ip (tensor x e) (tensor y e)) :
    gmul (gmul (gconj γ) δ) (gmul (ip x y) (ip x y)) = gmul (ip x y) (ip e e) := by
  rw [h1, h2, ip_smul, ip_tensor _ _ _ _ hl hl, ip_tensor _ _ _ _ hl rfl] at h
  exact h

/-- Cloning up to output scalars (in particular up to phases). If `U` preserves the Gram
matrix of `ψ ⊗ e`, `φ ⊗ e` (all four entries), the blank is nonzero, and the outputs are
`α (ψ ⊗ ψ)` and `β (φ ⊗ φ)` for any scalars `α`, `β`, then the squared overlap
`t = |<ψ, φ>|^2` is `0` or `<ψ, ψ> <φ, φ>`: the cleared form of `t (1 - t) = 0` for the
transition probability. -/
theorem no_cloning_up_to_scalar (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)
    (α β : GaussianInt) (he : ip e e ≠ gzero)
    (hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],
      ip (U x) (U y) = ip x y)
    (hψ : U (tensor ψ e) = smul α (tensor ψ ψ)) (hφ : U (tensor φ e) = smul β (tensor φ φ)) :
    gnorm (ip ψ φ) = 0 ∨ gnorm (ip ψ φ) = (ip ψ ψ).re * (ip φ φ).re := by
  have dψ := scalar_clone_gram ψ ψ e rfl U α α hψ hψ (hU _ (by simp) _ (by simp))
  have dφ := scalar_clone_gram φ φ e rfl U β β hφ hφ (hU _ (by simp) _ (by simp))
  have cr := scalar_clone_gram ψ φ e hlen U α β hψ hφ (hU _ (by simp) _ (by simp))
  obtain ⟨i1, _⟩ := ip_self_parts ψ
  obtain ⟨i2, _⟩ := ip_self_parts φ
  obtain ⟨i3, _⟩ := ip_self_parts e
  rw [conj_mul_self, gmul_real _ _ i1 i1, gmul_real _ _ rfl rfl, gmul_real _ _ i1 i3] at dψ
  rw [conj_mul_self, gmul_real _ _ i2 i2, gmul_real _ _ rfl rfl, gmul_real _ _ i2 i3] at dφ
  have eψ := congrArg GaussianInt.re dψ
  have eφ := congrArg GaussianInt.re dφ
  simp only at eψ eφ
  have hn := congrArg gnorm cr
  simp only [gnorm_gmul, gnorm_gconj] at hn
  have hM : gnorm (ip e e) = (ip e e).re * (ip e e).re := by
    unfold gnorm; rw [i3]; zring
  rw [hM] at hn
  if h1 : (ip ψ ψ).re = 0 then
    left
    have hz : ip ψ ψ = gzero := gaussian_ext h1 i1
    rw [ip_self_eq_zero ψ hz, ip_zero_left]; rfl
  else if h2 : (ip φ φ).re = 0 then
    left
    have hz : ip φ φ = gzero := gaussian_ext h2 i2
    rw [ip_self_eq_zero φ hz, ip_conj, ip_zero_left]; rfl
  else if ht : gnorm (ip ψ φ) = 0 then
    exact Or.inl ht
  else
    right
    have hm : (ip e e).re ≠ 0 := fun h => he (gaussian_ext h i3)
    generalize (ip ψ ψ).re = n1 at eψ h1 ⊢
    generalize (ip φ φ).re = n2 at eφ h2 ⊢
    generalize (ip e e).re = m at eψ eφ hn hm
    generalize gnorm (ip ψ φ) = t at hn ht ⊢
    generalize gnorm α = A at eψ hn
    generalize gnorm β = B at eφ hn
    have k1 : n1 * (A * n1) = n1 * m := by rw [← eψ]; zring
    have k2 : n2 * (B * n2) = n2 * m := by rw [← eφ]; zring
    have a1 := Int.eq_of_mul_eq_mul_left h1 k1
    have a2 := Int.eq_of_mul_eq_mul_left h2 k2
    have k3 : t * (A * B * t) = t * (m * m) := by rw [← hn]; zring
    have a3 := Int.eq_of_mul_eq_mul_left ht k3
    have hA : A ≠ 0 := fun h => hm (by rw [← a1, h, Int.zero_mul])
    have hB : B ≠ 0 := fun h => hm (by rw [← a2, h, Int.zero_mul])
    have k4 : A * B * t = A * B * (n1 * n2) := by
      have hmm : m * m = (A * n1) * (B * n2) := by rw [a1, a2]
      rw [a3, hmm]
      zring
    exact (Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hA hB) k4)

/-! Cleared integer instance: `ψ = (5, 0)`, `φ = (3, 4)`, overlap `15`, norms `25`. -/

def psi50 : GVec := [⟨5, 0⟩, ⟨0, 0⟩]
def phi34 : GVec := [⟨3, 0⟩, ⟨4, 0⟩]

theorem pair_50_34_values :
    ip psi50 phi34 = ⟨15, 0⟩ ∧ ip psi50 psi50 = ⟨25, 0⟩ ∧ ip phi34 phi34 = ⟨25, 0⟩ ∧
    gmul (ip psi50 phi34) (ip psi50 phi34) ≠ gmul (ip psi50 phi34) (ip psi50 psi50) := by
  decide

theorem pair_50_34_not_clonable : ¬ ∃ (e : GVec) (U : GVec → GVec),
    (∀ x ∈ [tensor psi50 e, tensor phi34 e], ∀ y ∈ [tensor psi50 e, tensor phi34 e],
      ip (U x) (U y) = ip x y) ∧
    U (tensor psi50 e) = tensor psi50 psi50 ∧ U (tensor phi34 e) = tensor phi34 phi34 := by
  rintro ⟨e, U, hU, h1, h2⟩
  rcases no_cloning_pair psi50 phi34 e rfl U hU h1 h2 with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The cleared pair is not clonable up to any output scalars either: `t = 225`, while
`<ψ, ψ> <φ, φ> = 625`. -/
theorem pair_50_34_not_clonable_up_to_scalar : ¬ ∃ (e : GVec) (U : GVec → GVec)
    (α β : GaussianInt), ip e e ≠ gzero ∧
    (∀ x ∈ [tensor psi50 e, tensor phi34 e], ∀ y ∈ [tensor psi50 e, tensor phi34 e],
      ip (U x) (U y) = ip x y) ∧
    U (tensor psi50 e) = smul α (tensor psi50 psi50) ∧
    U (tensor phi34 e) = smul β (tensor phi34 phi34) := by
  rintro ⟨e, U, α, β, he, hU, h1, h2⟩
  rcases no_cloning_up_to_scalar psi50 phi34 e rfl U α β he hU h1 h2 with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Positive control: an orthogonal pair is cloned by the CNOT permutation. -/
def ket0 : GVec := [⟨1, 0⟩, ⟨0, 0⟩]
def ket1 : GVec := [⟨0, 0⟩, ⟨1, 0⟩]

def cnotL : GVec → GVec
  | [a, b, c, d] => [a, b, d, c]
  | v => v

theorem cnot_clones_basis :
    cnotL (tensor ket0 ket0) = tensor ket0 ket0 ∧
    cnotL (tensor ket1 ket0) = tensor ket1 ket1 ∧
    (∀ x ∈ [tensor ket0 ket0, tensor ket1 ket0], ∀ y ∈ [tensor ket0 ket0, tensor ket1 ket0],
      ip (cnotL x) (cnotL y) = ip x y) ∧
    ip ket0 ket1 = gzero := by
  decide

/-! ### Part C: the linearity witness, and classical copying -/

/-- Unnormalised two-qubit amplitudes over `Int`, index order `00, 01, 10, 11`. -/
structure V4 where
  c00 : Int
  c01 : Int
  c10 : Int
  c11 : Int
deriving DecidableEq, Repr

def V4.add (u v : V4) : V4 := ⟨u.c00 + v.c00, u.c01 + v.c01, u.c10 + v.c10, u.c11 + v.c11⟩
def V4.scale (c : Int) (u : V4) : V4 := ⟨c * u.c00, c * u.c01, c * u.c10, c * u.c11⟩

def ket00 : V4 := ⟨1, 0, 0, 0⟩
def ket10 : V4 := ⟨0, 0, 1, 0⟩
def ket11 : V4 := ⟨0, 0, 0, 1⟩
/-- `|+>|0>` with `|+> = |0> + |1>` unnormalised. -/
def plusBlank : V4 := ⟨1, 0, 1, 0⟩
/-- `|+>|+>` unnormalised. -/
def plusPlus : V4 := ⟨1, 1, 1, 1⟩

/-- Any additive map that copies `|0>` and `|1>` into a blank `|0>` sends `|+>|0>` to
`|00> + |11>`, which is not a multiple of `|+>|+>`: so no additive map copies `|0>`, `|1>`
and `|+>`, at any normalisation of `|+>`. -/
theorem additive_copy_forced (L : V4 → V4) (hadd : ∀ u v, L (V4.add u v) = V4.add (L u) (L v))
    (h0 : L ket00 = ket00) (h1 : L ket10 = ket11) :
    L plusBlank = ⟨1, 0, 0, 1⟩ ∧ ∀ c : Int, L plusBlank ≠ V4.scale c plusPlus := by
  have hsplit : plusBlank = V4.add ket00 ket10 := rfl
  have hval : L plusBlank = ⟨1, 0, 0, 1⟩ := by rw [hsplit, hadd, h0, h1]; rfl
  refine ⟨hval, fun c hc => ?_⟩
  rw [hval] at hc
  simp only [V4.scale, plusPlus, V4.mk.injEq] at hc
  obtain ⟨ha, hb, _, _⟩ := hc
  omega

/-- The CNOT permutation (control first) as an additive map on `V4`. -/
def cnot (u : V4) : V4 := ⟨u.c00, u.c01, u.c11, u.c10⟩

theorem cnot_instance :
    (∀ u v, cnot (V4.add u v) = V4.add (cnot u) (cnot v)) ∧
    cnot ket00 = ket00 ∧ cnot ket10 = ket11 ∧ cnot plusBlank = ⟨1, 0, 0, 1⟩ ∧
    (∀ u v, cnot u = cnot v → u = v) := by
  refine ⟨fun u v => rfl, rfl, rfl, rfl, fun u v h => ?_⟩
  cases u; cases v
  simp only [cnot, V4.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h4, h3⟩

/-- The legacy toy map `basisCloner` copies the computational basis and is additive, but
it is not injective (it merges `|10>` and `|11>`), so it is not a CNOT. -/
def basisCloner (u : V4) : V4 := ⟨u.c00, u.c01, 0, u.c10 + u.c11⟩

theorem basisCloner_not_injective :
    basisCloner ket10 = basisCloner ket11 ∧ ket10 ≠ ket11 ∧
    basisCloner plusBlank = ⟨1, 0, 0, 1⟩ := by
  decide

/-- Classical bit weights and joint weights. -/
structure W2 where
  w0 : Int
  w1 : Int
deriving DecidableEq, Repr

def copyLinear (w : W2) : V4 := ⟨w.w0, 0, 0, w.w1⟩
def productClone (w : W2) : V4 := ⟨w.w0 * w.w0, w.w0 * w.w1, w.w1 * w.w0, w.w1 * w.w1⟩
def margA (j : V4) : W2 := ⟨j.c00 + j.c01, j.c10 + j.c11⟩
def margB (j : V4) : W2 := ⟨j.c00 + j.c10, j.c01 + j.c11⟩

/-- Broadcasting is not cloning. The linear classical copy `δx ↦ δx ⊗ δx` has both
marginals equal to `w` for every weight `w`, but on the mixed weight `(1, 1)` its joint is
correlated, not the product `w ⊗ w`. The product map has marginals `w` scaled by the total
weight and is quadratic, not additive. -/
theorem copy_broadcasts_not_clones :
    (∀ w : W2, margA (copyLinear w) = w ∧ margB (copyLinear w) = w) ∧
    copyLinear ⟨1, 1⟩ ≠ productClone ⟨1, 1⟩ ∧
    (∀ w : W2, margA (productClone w) = ⟨w.w0 * (w.w0 + w.w1), w.w1 * (w.w0 + w.w1)⟩) ∧
    productClone ⟨2, 2⟩ ≠ V4.add (productClone ⟨1, 1⟩) (productClone ⟨1, 1⟩) := by
  refine ⟨fun w => ⟨?_, ?_⟩, by decide, fun w => ?_, by decide⟩
  · cases w; simp only [copyLinear, margA, W2.mk.injEq]
    exact ⟨Int.add_zero _, Int.zero_add _⟩
  · cases w; simp only [copyLinear, margB, W2.mk.injEq]
    exact ⟨Int.add_zero _, Int.zero_add _⟩
  · cases w; simp only [productClone, margA, W2.mk.injEq]
    constructor <;> zring

/-! ### Part D: the six Pauli eigenstates -/

/-- Integer `2 x 2` matrices. -/
structure M2 where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
deriving DecidableEq, Repr

def M2.add (A B : M2) : M2 := ⟨A.m00 + B.m00, A.m01 + B.m01, A.m10 + B.m10, A.m11 + B.m11⟩

def M2.entry (A : M2) : Nat → Nat → Int
  | 0, 0 => A.m00
  | 0, 1 => A.m01
  | 1, 0 => A.m10
  | _, _ => A.m11

/-- Integer `4 x 4` matrices as functions. -/
abbrev M4 := Fin 4 → Fin 4 → Int

def M4.add (A B : M4) : M4 := fun i j => A i j + B i j
def M4.scale (c : Int) (A : M4) : M4 := fun i j => c * A i j

/-- Kronecker product, outer index first. -/
def kron (A B : M2) : M4 := fun i j =>
  A.entry (i.val / 2) (j.val / 2) * B.entry (i.val % 2) (j.val % 2)

/-- The four X/Z eigenstates. -/
inductive XZ
  | zp | zm | xp | xm
deriving DecidableEq, Repr

/-- Twice the projector: `2|0><0|`, `2|1><1|`, `2|+><+|`, `2|-><-|`. -/
def proj2 : XZ → M2
  | .zp => ⟨2, 0, 0, 0⟩
  | .zm => ⟨0, 0, 0, 2⟩
  | .xp => ⟨1, 1, 1, 1⟩
  | .xm => ⟨1, -1, -1, 1⟩

/-- `|0><0| + |1><1| = |+><+| + |-><-|`, and the clone sums differ by `-1/2` at
`(00, 11)` and `(11, 00)` (here scaled by 4). -/
theorem xz_completeness_and_clone_defect :
    M2.add (proj2 .zp) (proj2 .zm) = M2.add (proj2 .xp) (proj2 .xm) ∧
    M4.add (kron (proj2 .zp) (proj2 .zp)) (kron (proj2 .zm) (proj2 .zm)) 0 3 -
      M4.add (kron (proj2 .xp) (proj2 .xp)) (kron (proj2 .xm) (proj2 .xm)) 0 3 = -2 ∧
    M4.add (kron (proj2 .zp) (proj2 .zp)) (kron (proj2 .zm) (proj2 .zm)) 3 0 -
      M4.add (kron (proj2 .xp) (proj2 .xp)) (kron (proj2 .xm) (proj2 .xm)) 3 0 = -2 := by
  decide

/-- No additive map on `2 x 2` matrices clones all four of `|0>, |1>, |+>, |->`. A cloner
`Φ(ρ) = ρ ⊗ ρ` is written on doubled projectors `P = 2ρ` through `Ψ = 2 Φ`, which is
integer valued and satisfies `Ψ(P) = P ⊗ P`. -/
theorem no_additive_xz_cloner : ¬ ∃ Φ : M2 → M4,
    (∀ A B, Φ (M2.add A B) = M4.add (Φ A) (Φ B)) ∧
    ∀ s : XZ, Φ (proj2 s) = kron (proj2 s) (proj2 s) := by
  rintro ⟨Φ, hadd, hc⟩
  have e := congrArg Φ xz_completeness_and_clone_defect.1
  rw [hadd, hadd, hc, hc, hc, hc] at e
  have k := congrFun (congrFun e 0) 3
  exact absurd k (by decide)

/-- Three of the four states can be cloned by an additive map, so the obstruction needs all
four: `Ψ(A) = 2 A00 |00><00| + 2 A11 |11><11| + A01 (J - 2|00><00| - 2|11><11|)`, with `J`
the all-ones matrix. -/
def clone3 (A : M2) : M4 := fun i j =>
  (if i.val = 0 ∧ j.val = 0 then 2 * A.m00 else 0) +
  (if i.val = 3 ∧ j.val = 3 then 2 * A.m11 else 0) +
  A.m01 * (1 - (if i.val = 0 ∧ j.val = 0 then 2 else 0) - (if i.val = 3 ∧ j.val = 3 then 2 else 0))

theorem three_states_clonable :
    (∀ A B, clone3 (M2.add A B) = M4.add (clone3 A) (clone3 B)) ∧
    clone3 (proj2 .zp) = kron (proj2 .zp) (proj2 .zp) ∧
    clone3 (proj2 .zm) = kron (proj2 .zm) (proj2 .zm) ∧
    clone3 (proj2 .xp) = kron (proj2 .xp) (proj2 .xp) ∧
    clone3 (proj2 .xm) ≠ kron (proj2 .xm) (proj2 .xm) := by
  refine ⟨fun A B => ?_, ?_, ?_, ?_, fun h => ?_⟩
  · funext i j
    simp only [clone3, M2.add, M4.add]
    (repeat' split) <;> zring
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · have := congrFun (congrFun h 0) 3
    exact absurd this (by decide)

/-- Measure-and-prepare in the Z basis, `ρ ↦ ρ00 |00><00| + ρ11 |11><11|`, written as
`Ψ = 2 Φ`. -/
def cloneZ (A : M2) : M4 := fun i j =>
  if i.val = 0 ∧ j.val = 0 then 2 * A.m00 else if i.val = 3 ∧ j.val = 3 then 2 * A.m11 else 0

def trace4 (A : M4) : Int := A 0 0 + A 1 1 + A 2 2 + A 3 3

theorem cloneZ_facts :
    (∀ A B, cloneZ (M2.add A B) = M4.add (cloneZ A) (cloneZ B)) ∧
    cloneZ (proj2 .zp) = kron (proj2 .zp) (proj2 .zp) ∧
    cloneZ (proj2 .zm) = kron (proj2 .zm) (proj2 .zm) ∧
    cloneZ (proj2 .xp) ≠ kron (proj2 .xp) (proj2 .xp) ∧
    (∀ A, trace4 (cloneZ A) = 2 * (A.m00 + A.m11)) := by
  refine ⟨fun A B => ?_, ?_, ?_, fun h => ?_, fun A => ?_⟩
  · funext i j
    simp only [cloneZ, M2.add, M4.add]
    (repeat' split) <;> omega
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · have := congrFun (congrFun h 0) 3
    exact absurd this (by decide)
  · show 2 * A.m00 + 0 + 0 + 2 * A.m11 = _
    omega

/-- The six eigenstates of Z, X, Y (unnormalised vectors of `GaussianIntQuantumReadout`). -/
def six : List GVec2 := [z0, z1, xPlus, xMinus, yPlus, yMinus]

def nsq (u : GVec2) : Int := (inner2 u u).re

/-- Equal-or-orthogonal: squared overlap `0` or `1` after normalisation. -/
def compat (u v : GVec2) : Bool :=
  overlapSq u v == 0 || overlapSq u v == nsq u * nsq v

/-- Squared overlaps of the six states: `1` if equal, `0` if antipodal, `1/2` otherwise
(written as `2 |<u,v>|^2 = k |u|^2 |v|^2` with `k = 2, 0, 1`). -/
theorem six_state_overlaps : ∀ i j : Fin 6,
    2 * overlapSq (six.getD i.val z0) (six.getD j.val z0) =
      (if i = j then 2 else if i.val / 2 = j.val / 2 then 0 else 1) *
        (nsq (six.getD i.val z0) * nsq (six.getD j.val z0)) := by
  decide

/-- A subset of the six states, as a bit mask below 64, is pairwise equal-or-orthogonal. -/
def subsetOK (m : Nat) : Bool :=
  (List.range 6).all fun i => (List.range 6).all fun j =>
    !(m.testBit i && m.testBit j) || compat (six.getD i z0) (six.getD j z0)

def popcount (m : Nat) : Nat := ((List.range 6).filter fun i => m.testBit i).length

/-- Census of the 64 subsets: exactly 10 are pairwise equal-or-orthogonal (the empty set,
6 singletons, and the 3 antipodal pairs, masks 3, 12, 48); none has 3 or more states. -/
theorem six_state_census :
    ((List.range 64).filter subsetOK).length = 10 ∧
    (List.range 64).filter (fun m => subsetOK m && popcount m == 2) = [3, 12, 48] ∧
    (List.range 64).all (fun m => !(subsetOK m) || popcount m ≤ 2) = true := by
  decide

/-- Arithmetic step behind fidelity: for `x = p / q` in `[0, 1]`, `x ≤ x ^ 2` (cleared:
`p q ≤ p p`) forces `x = 0` or `x = 1`. -/
theorem le_square_endpoint (p q : Int) (h0 : 0 ≤ p) (h1 : p ≤ q) (h : p * q ≤ p * p) :
    p = 0 ∨ p = q := by
  have hn : 0 ≤ p * (q - p) := Int.mul_nonneg h0 (by omega)
  have he : p * (q - p) = p * q - p * p := Int.mul_sub p q p
  have hz : p * (q - p) = 0 := by omega
  rcases Int.mul_eq_zero.mp hz with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (by omega)

/-! ### Part E: classical storage of an unknown qubit has average survival at most 3/4 -/

/-- One classical letter of a measure-and-prepare channel, with cleared denominators.
The effect is `F = [[a, br + i bi], [br - i bi, d]] / D`, the preparation is
`σ = [[qa, qr + i qi], [qr - i qi, qd]] / E`. -/
structure Letter where
  a : Int
  d : Int
  br : Int
  bi : Int
  qa : Int
  qd : Int
  qr : Int
  qi : Int
deriving DecidableEq, Repr

/-- Positivity of the effect matrix (diagonal entries and determinant). -/
def EffectPSD (l : Letter) : Prop := 0 ≤ l.a ∧ 0 ≤ l.d ∧ l.br * l.br + l.bi * l.bi ≤ l.a * l.d

/-- Positivity of the preparation matrix. -/
def PrepPSD (l : Letter) : Prop := 0 ≤ l.qa ∧ 0 ≤ l.qd ∧ l.qr * l.qr + l.qi * l.qi ≤ l.qa * l.qd

instance (l : Letter) : Decidable (EffectPSD l) := by unfold EffectPSD; infer_instance
instance (l : Letter) : Decidable (PrepPSD l) := by unfold PrepPSD; infer_instance

/-- `2 D tr(F P)` for the probe projector `P` in `Z+, Z-, X+, X-`. -/
def effOv (l : Letter) : XZ → Int
  | .zp => 2 * l.a
  | .zm => 2 * l.d
  | .xp => l.a + l.d + 2 * l.br
  | .xm => l.a + l.d - 2 * l.br

/-- `2 E tr(σ P)`. -/
def prepOv (l : Letter) : XZ → Int
  | .zp => 2 * l.qa
  | .zm => 2 * l.qd
  | .xp => l.qa + l.qd + 2 * l.qr
  | .xm => l.qa + l.qd - 2 * l.qr

/-- `4 D E tr(P Φ(P))` for `Φ(ρ) = Σ_l tr(F_l ρ) σ_l`. -/
def surv (L : List Letter) (s : XZ) : Int := (L.map fun l => effOv l s * prepOv l s).sum

/-- `16 D E S`, with `S` the average survival over the four probes. -/
def total (L : List Letter) : Int := surv L .zp + surv L .zm + surv L .xp + surv L .xm

/-- `D E d_l` with the source's slack `d_l = w_l - f_X s_X - f_Z s_Z` in Bloch form:
`w = (a + d) / D`, `f_Z = (a - d) / D`, `f_X = 2 br / D`, `s_Z = (qa - qd) / E`,
`s_X = 2 qr / E`. -/
def blochSlack (E : Int) (l : Letter) : Int :=
  (l.a + l.d) * E - (l.a - l.d) * (l.qa - l.qd) - (2 * l.br) * (2 * l.qr)

def traceSum (L : List Letter) : Int := (L.map fun l => l.a + l.d).sum

def slackSum (E : Int) (L : List Letter) : Int := (L.map (blochSlack E)).sum

theorem total_cons (l : Letter) (L : List Letter) :
    total (l :: L) = (effOv l .zp * prepOv l .zp + effOv l .zm * prepOv l .zm +
      effOv l .xp * prepOv l .xp + effOv l .xm * prepOv l .xm) + total L := by
  simp only [total, surv, List.map_cons, List.sum_cons]
  omega

theorem total_aux (E : Int) (L : List Letter) (hσ : ∀ l ∈ L, l.qa + l.qd = E) :
    total L + 2 * slackSum E L = 6 * E * traceSum L := by
  induction L with
  | nil => simp [total, surv, slackSum, traceSum]
  | cons l L ih =>
    have hl := hσ l (by simp)
    have ih' := ih (fun m hm => hσ m (by simp [hm]))
    rw [total_cons]
    simp only [slackSum, traceSum, List.map_cons, List.sum_cons] at ih' ⊢
    have key : effOv l .zp * prepOv l .zp + effOv l .zm * prepOv l .zm +
        effOv l .xp * prepOv l .xp + effOv l .xm * prepOv l .xm + 2 * blochSlack E l =
        6 * E * (l.a + l.d) := by
      subst hl
      simp only [effOv, prepOv, blochSlack]
      zring
    have dist : 6 * E * ((l.a + l.d) + (L.map fun l => l.a + l.d).sum) =
        6 * E * (l.a + l.d) + 6 * E * (L.map fun l => l.a + l.d).sum := Int.mul_add _ _ _
    rw [dist]
    omega

/-- Exact gap identity. Write `T = traceSum L`; the effect denominator is `D = T / 2`, so
that `Σ_l tr F_l = 2`, and every preparation has trace `E` (trace 1 after clearing). Then
`total = 16 D E S = 8 E T S` and `6 E T - 8 E T S = 2 Σ_l D E d_l`, that is,
`3/4 - S = (1/8) Σ_l d_l`. -/
theorem storage_gap_identity (L : List Letter) (E : Int) (hσ : ∀ l ∈ L, l.qa + l.qd = E) :
    6 * E * traceSum L - total L = 2 * slackSum E L := by
  have h := total_aux E L hσ
  omega

/-- Per-letter Cauchy-Schwarz: positivity of `F` and `σ` gives `d_l ≥ 0`. -/
theorem slack_nonneg (E : Int) (l : Letter) (hF : EffectPSD l) (hσ : PrepPSD l)
    (hE : l.qa + l.qd = E) : 0 ≤ blochSlack E l := by
  obtain ⟨ha, hd, hb⟩ := hF
  obtain ⟨hqa, hqd, hq⟩ := hσ
  have hs : blochSlack E l = 2 * (l.a * l.qd + l.d * l.qa) - 4 * (l.br * l.qr) := by
    subst hE; simp only [blochSlack]; zring
  generalize hx : l.a * l.qd + l.d * l.qa = x at hs
  generalize hy : l.br * l.qr = y at hs
  rw [hs]
  have hx0 : 0 ≤ x := by
    rw [← hx]; exact Int.add_nonneg (Int.mul_nonneg ha hqd) (Int.mul_nonneg hd hqa)
  have hbi := int_sq_nonneg l.bi
  have hqi := int_sq_nonneg l.qi
  have hbr := int_sq_nonneg l.br
  have hqr := int_sq_nonneg l.qr
  have h1 : l.br * l.br ≤ l.a * l.d := by omega
  have h2 : l.qr * l.qr ≤ l.qa * l.qd := by omega
  have h3 : (l.br * l.br) * (l.qr * l.qr) ≤ (l.a * l.d) * (l.qa * l.qd) :=
    Int.mul_le_mul h1 h2 hqr (by omega)
  have hsq := int_sq_nonneg (l.a * l.qd - l.d * l.qa)
  have hxx : x * x = (l.a * l.qd - l.d * l.qa) * (l.a * l.qd - l.d * l.qa) +
      4 * ((l.a * l.d) * (l.qa * l.qd)) := by rw [← hx]; zring
  have hyy : (2 * y) * (2 * y) = 4 * ((l.br * l.br) * (l.qr * l.qr)) := by rw [← hy]; zring
  have hle : (2 * y) * (2 * y) ≤ x * x := by omega
  rcases Int.lt_or_le x (2 * y) with hlt | hge
  · have := Int.mul_self_lt_mul_self hx0 hlt
    omega
  · omega

theorem slackSum_nonneg (E : Int) (L : List Letter)
    (h : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l ∧ l.qa + l.qd = E) : 0 ≤ slackSum E L := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons l L ih =>
    obtain ⟨h1, h2, h3⟩ := h l (by simp)
    have hl := slack_nonneg E l h1 h2 h3
    have hL := ih (fun m hm => h m (by simp [hm]))
    simp only [slackSum, List.map_cons, List.sum_cons] at hL ⊢
    omega

/-- The classical-storage bound. For every finite list of letters with positive effects of
total trace `2` and positive normalised preparations, the average survival over
`Z+, Z-, X+, X-` is at most `3/4` (cleared: `8 E T S ≤ 6 E T` with `T = traceSum L`). -/
theorem storage_bound (L : List Letter) (E : Int)
    (hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :
    total L ≤ 6 * E * traceSum L := by
  have hid := storage_gap_identity L E hσ
  have hnn := slackSum_nonneg E L (fun l hl => ⟨(hpos l hl).1, (hpos l hl).2, hσ l hl⟩)
  omega

/-- Quantum storage is not classical storage: the identity channel has survival `1` on each
probe (`total = 8 E T`), which no measure-and-prepare list reaches when `E, T > 0`. -/
theorem identity_storage_not_classical (L : List Letter) (E : Int) (hE : 0 < E)
    (htr : 0 < traceSum L) (hσ : ∀ l ∈ L, l.qa + l.qd = E)
    (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) : total L ≠ 8 * E * traceSum L := by
  have hb := storage_bound L E hσ hpos
  have hde : 0 < E * traceSum L := Int.mul_pos hE htr
  have e1 : 6 * E * traceSum L = 6 * (E * traceSum L) := Int.mul_assoc _ _ _
  have e2 : 8 * E * traceSum L = 8 * (E * traceSum L) := Int.mul_assoc _ _ _
  omega

/-! Fixtures (each row: effect `a d br bi`, preparation `qa qd qr qi`). -/

/-- Measure Z and prepare the outcome: `D = E = 1`. -/
def zStorage : List Letter := [⟨1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0, 0⟩]

theorem z_storage_attains :
    (∀ l ∈ zStorage, EffectPSD l ∧ PrepPSD l ∧ l.qa + l.qd = 1) ∧ traceSum zStorage = 2 ∧
    [surv zStorage .zp, surv zStorage .zm, surv zStorage .xp, surv zStorage .xm] = [4, 4, 2, 2] ∧
    total zStorage = 12 * 1 * 1 ∧ zStorage.map (blochSlack 1) = [0, 0] := by
  decide

/-- Projective storage along the rational axis `(3/5) X + (4/5) Z`: `D = E = 10`;
survivals `41/50, 41/50, 17/25, 17/25` (times `4 D E = 400`). -/
def rotatedStorage : List Letter := [⟨9, 1, 3, 0, 9, 1, 3, 0⟩, ⟨1, 9, -3, 0, 1, 9, -3, 0⟩]

theorem rotated_storage_attains :
    (∀ l ∈ rotatedStorage, EffectPSD l ∧ PrepPSD l ∧ l.qa + l.qd = 10) ∧
    traceSum rotatedStorage = 2 * 10 ∧
    [surv rotatedStorage .zp, surv rotatedStorage .zm, surv rotatedStorage .xp,
      surv rotatedStorage .xm] = [328, 328, 272, 272] ∧
    total rotatedStorage = 12 * 10 * 10 ∧ rotatedStorage.map (blochSlack 10) = [0, 0] := by
  decide

/-- Refined letters (effects `1/2` of each probe projector) plus an impossible zero letter:
`D = 4`, `E = 2`; every survival is `3/4` (times `32`). -/
def refinedStorage : List Letter :=
  [⟨2, 0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0, 2, 0, 0⟩, ⟨1, 1, 1, 0, 1, 1, 1, 0⟩,
   ⟨1, 1, -1, 0, 1, 1, -1, 0⟩, ⟨0, 0, 0, 0, 1, 1, 1, 0⟩]

theorem refined_storage_attains :
    (∀ l ∈ refinedStorage, EffectPSD l ∧ PrepPSD l ∧ l.qa + l.qd = 2) ∧
    traceSum refinedStorage = 2 * 4 ∧
    [surv refinedStorage .zp, surv refinedStorage .zm, surv refinedStorage .xp,
      surv refinedStorage .xm] = [24, 24, 24, 24] ∧
    total refinedStorage = 12 * 4 * 2 := by
  decide

/-- Y-basis storage with complex effects: `D = E = 2`; average `1/2`, gap `1/4`,
each slack `d_l = 1` (times `D E = 4`). -/
def yStorage : List Letter := [⟨1, 1, 0, -1, 1, 1, 0, -1⟩, ⟨1, 1, 0, 1, 1, 1, 0, 1⟩]

theorem y_storage_margin :
    (∀ l ∈ yStorage, EffectPSD l ∧ PrepPSD l ∧ l.qa + l.qd = 2) ∧ traceSum yStorage = 2 * 2 ∧
    total yStorage = 32 ∧ 12 * 2 * 2 - total yStorage = 16 ∧
    yStorage.map (blochSlack 2) = [4, 4] := by
  decide

/-- Refusals. A nonpositive effect reaches survival `1` (`total = 8 E T = 32`); a nonpositive
preparation exceeds `6 E T`; preparations of traces `2` and `1` (`mixedTrace`) have no common
`E`, and at `E = 1` the total `18` exceeds `6 E T = 12`. The effect scale is not a refusal:
`T` fixes `D = T / 2`, so effects of any total trace are rescaled to trace `2`. -/
def badEffect : List Letter := [⟨1, 0, 1, 0, 1, 1, 1, 0⟩, ⟨0, 1, -1, 0, 1, 1, -1, 0⟩]
def badPrep : List Letter := [⟨1, 0, 0, 0, 2, -1, 0, 0⟩, ⟨0, 1, 0, 0, -1, 2, 0, 0⟩]
def mixedTrace : List Letter := [⟨1, 0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0, 0⟩]

theorem storage_refusals :
    ((∃ l ∈ badEffect, ¬ EffectPSD l) ∧ (∀ l ∈ badEffect, PrepPSD l ∧ l.qa + l.qd = 2) ∧
      total badEffect = 8 * 2 * traceSum badEffect) ∧
    ((∃ l ∈ badPrep, ¬ PrepPSD l) ∧ (∀ l ∈ badPrep, EffectPSD l ∧ l.qa + l.qd = 1) ∧
      total badPrep = 20 ∧ 6 * 1 * traceSum badPrep = 12) ∧
    ((∀ l ∈ mixedTrace, EffectPSD l ∧ PrepPSD l) ∧
      total mixedTrace = 18 ∧ 6 * 1 * traceSum mixedTrace = 12) := by
  decide

theorem mixedTrace_no_common_E : ¬ ∃ E : Int, ∀ l ∈ mixedTrace, l.qa + l.qd = E := by
  rintro ⟨E, h⟩
  have h1 := h ⟨1, 0, 0, 0, 2, 0, 0, 0⟩ (by decide)
  have h2 := h ⟨0, 1, 0, 0, 0, 1, 0, 0⟩ (by decide)
  simp only at h1 h2
  omega

end WitnessedDifference.NoCloningStorage
