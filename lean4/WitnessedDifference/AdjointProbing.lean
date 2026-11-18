/-!
# Exact adjoint probing: Gram kernel, centred directional probe, sign-cube recovery

Source: LGGR (local_green_global_red_lggr) at revision
`0b026fac77076df047bcc77f2dfd6533d9e91f11`, path
`papers/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lean4/Core.lean`
(namespace `LGGRVI`, 61 declarations), read in full together with `check_axioms.lean`,
`AXIOM_REPORT.txt`, `lakefile.lean` and `lean-toolchain` in the same folder. Declarations
reconstructed: `vsum`, `dot`, `mulVec`, `gram`, `applyGram`, `gram_comm`,
`applyGram_coord`, `dot_apply_eq_obs`, `vsum_sq_eq_zero`, `gram_kernel_iff`, `energy`,
`energy_centered_cleared`, `centered_directional_identity`, `signSum`, `signSum_product`,
`sign_average_coordinate`, `sign_cube_recovers`. This module is a Lean 4.33 core-only
reconstruction, not a copy. The legacy report records `Classical.choice` for its four
headline theorems (Rat lemmas and `grind`); the statements here use at most `propext` and
`Quot.sound`.

Layer: formal distinction (the Gram response separates exactly what the observation
separates) together with an operational specification (a supplied energy oracle, queried
at listed points, returns the Gram response). No performed witnessing: no oracle is run.

Content. For an `r × c` integer matrix `Q` and `x : Fin c → Int`, `applyGram Q x` is
`Qᵀ(Qx)`. `adjoint_pairing` states `⟨y, Qx⟩ = ⟨Qᵀy, x⟩`; `gram_apply` states that
`applyGram` agrees with the symmetric Gram matrix `gram Q` (`gram_symm`).
`gram_kernel_iff` states `Qᵀ Q x = 0 ↔ Q x = 0` for every `r`, `c`, `Q`, `x`
(`gram_detectable_iff` is the same for nonzero responses), by the sum
of squares `⟨x, QᵀQx⟩ = |Qx|²` (`dot_applyGram_self`, `vsum_sq_eq_zero`). With the squared
observation norm `sqNorm Q x = |Qx|²` (twice the legacy energy `|Qx|²/2`),
`centered_cleared` states `N(x + t d) − N(x − t d) = 4 t ⟨d, QᵀQx⟩` for every step `t`,
and `centered_directional_identity` states that for `t ≠ 0` the centred probe
`(N(x + t d) − N(x − t d)) / (4 t)` equals `⟨d, QᵀQx⟩` (this is the legacy
`(E(x+td) − E(x−td)) / (2t)` with denominators cleared). `signSum` sums over the full
sign cube `{1, −1}^c`; `signSum_prod` states `Σ_s s_j s_i = 2^c [j = i]` and
`sign_average_coordinate` states `Σ_s ⟨s, v⟩ s_i = 2^c v_i`. `sign_cube_recovers` states
that for `t ≠ 0` the cube average of the centred probe times `s_i` is `(QᵀQx)_i` exactly.

Query construction. `signCube c` lists the `2^c` sign vectors (`signCube_length`,
entries `±1` by `signCube_entries`); `probeQueries x t` is a list of `2^(c+1)` entries
`x ± t s` (`probeQueries_length`), but only `2^c` distinct points at most: the cube is closed
under the sign flip (`signCube_neg_mem`) and `x + t s = x − t(−s)`
(`shiftPlus_eq_shiftMinus_neg`), so every entry is one of the `2^c` minus-points
`minusQueries x t` (`probeQueries_mem_minus`, `minusQueries_length`;
`fixture_queries_repeat` shows the repetition on `Fin 1`). `recover N x t i` is computed from
an arbitrary supplied oracle `N`; `recover_reads_only_queries` states that it depends on `N`
only through its values on `probeQueries x t`, `recover_reads_only_minus_queries` that the
`2^c` minus-points already suffice, and `recover_exact` states that on the oracle `sqNorm Q`
it returns `(QᵀQx)_i`. So the construction lists `2^(c+1)` queries and reads the oracle at
`2^c` distinct points at most. Neither count is a minimum: `basis_probe_recovers` states that the centred probe
along the coordinate vector `e_i` already returns `(QᵀQx)_i` with 2 queries, so `2c`
queries recover every coordinate. No lower bound is stated, so no task, comparison class or
cost measure is fixed for one.

Admissions: `S0_lean_core_host`; chosen carriers (vectors `Fin n → Int`, matrices
`Fin r → Fin c → Int`, signs as the integers `1` and `−1`); integer data, covering rational
data only after denominators are cleared (scaling `Q` and `x` by nonzero integers does not
change either side of the kernel statement; for a rational step `t = p/q` the probe
identities need `x` and `d` scaled by `q` and the oracle by `q²`; these rescalings are
remarks, not theorems here), and no real-valued version is claimed; Lean core `Int` division `/` read only on
exact quotients; the energy query oracle `N : Vec c → Int` is supplied data; the full sign
cube (every one of the `2^c` sign vectors), not a subsample; `DecidableEq` on `Fin n`.

Differences from the legacy. (1) The legacy works over core `Rat`, whose core lemmas pull
`Classical.choice`. Main has a choice-free rational field,
`WitnessedDifference.FiniteHermitianization.Q`; a version over it is feasible and is not
carried here (it would need its own sums and order lemmas). Here `Int` with denominators
cleared, so the energy is replaced by its
double `|Qx|²` and the division by `2t` by an exact integer division by `4t`.
(2) The legacy energy is `½ xᵀ(QᵀQ)x` with `QᵀQ` as a matrix, and the legacy defines
`applyGram` as the action of the Gram matrix; here `applyGram` is `Qᵀ` after `Q`
(`adjVec ∘ mulVec`) and the oracle returns `|Qx|²` directly. `gram_apply` bridges the two
definitions of `applyGram`, and with `dot_applyGram_self` it states that `|Qx|²` is twice the
legacy energy. (3) The legacy
`GramSystem` structure takes the kernel identity as a field, so its two theorems
(`gram_zero_iff_hidden`, `detectable_has_nonzero_gram`) restate a hypothesis; it is not
carried. `postprocessing_invariance` and `zero_preserving_accepts_hidden` are `congrArg`
and a rewrite and are not carried. `gram_detectable_iff` is carried as a short corollary.
(4) The query list, `recover`, the read-only-queries statements, the repetition of listed
queries and the two-query coordinate probe are added here. The legacy states no query count;
the `2^(c+1)` list length comes from the integration plan. (5) Vectors are summed head first (`Fin.succ`) instead of
last first (`Fin.castSucc`).

Precursor on main: `WitnessedDifference.DaggerObserverPairing.observerPairing_self_zero_iff_kernel`
carries the self-null-iff-kernel statement for an observer into two integer coordinates;
it is cited, not imported. `WitnessedDifference.InstrumentAdapter.gram` states
`|Kv|² = ⟨v, K*K v⟩` for a 2 × 2 Gaussian-rational matrix, also cited. Here the observation space has any finite dimension `r`, and
the statement is the matrix one `QᵀQx = 0 ↔ Qx = 0`.

Negative fixtures: `zero_step_probe_fails` (the probe at `t = 0` is `0` while
`⟨d, QᵀQx⟩ = 1`, so `t ≠ 0` is needed); `mod_two_gram_kernel_fails` (reading the same
data mod 2, `QᵀQx` vanishes while `Qx` does not, so the order on `Int` is used);
`diagonal_subsample_fails` (averaging over the two diagonal signs only returns 2 where the
coordinate is 1, so the full cube is needed); `fixture_probe_value` and
`fixture_gram_value` decide a 2 × 2 instance directly.
-/

namespace WitnessedDifference.AdjointProbing

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (r c : Nat) := Fin r → Fin c → Int

/-! ## Finite sums -/

/-- Sum of the entries of a finite vector, head first. -/
def vsum : {n : Nat} → Vec n → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + vsum (fun i => f i.succ)

theorem vsum_zero_fun : ∀ {n : Nat}, vsum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
    rw [vsum.eq_2, vsum_zero_fun (n := n)]
    rfl

theorem vsum_add : ∀ {n : Nat} (f g : Vec n),
    vsum (fun i => f i + g i) = vsum f + vsum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    rw [vsum.eq_2, vsum.eq_2 (f := f), vsum.eq_2 (f := g),
      vsum_add (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem vsum_sub : ∀ {n : Nat} (f g : Vec n),
    vsum (fun i => f i - g i) = vsum f - vsum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    rw [vsum.eq_2, vsum.eq_2 (f := f), vsum.eq_2 (f := g),
      vsum_sub (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem vsum_mul_left : ∀ {n : Nat} (a : Int) (f : Vec n),
    vsum (fun i => a * f i) = a * vsum f
  | 0, a, _ => (Int.mul_zero a).symm
  | n + 1, a, f => by
    rw [vsum.eq_2, vsum.eq_2 (f := f), vsum_mul_left a (fun i => f i.succ), Int.mul_add]

theorem vsum_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    vsum (fun i => vsum (fun j => f i j)) = vsum (fun j => vsum (fun i => f i j))
  | 0, _, _ => vsum_zero_fun.symm
  | m + 1, n, f => by
    rw [vsum.eq_2, vsum_comm (fun i j => f i.succ j), ← vsum_add]
    rfl

theorem vsum_nonneg : ∀ {n : Nat} (f : Vec n), (∀ i, 0 ≤ f i) → 0 ≤ vsum f
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, h => by
    rw [vsum.eq_2]
    exact Int.add_nonneg (h 0) (vsum_nonneg _ (fun i => h i.succ))

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- A sum of squares vanishes only when every entry vanishes. -/
theorem vsum_sq_eq_zero : ∀ {n : Nat} (f : Vec n),
    vsum (fun i => f i * f i) = 0 → ∀ i, f i = 0
  | 0, _, _, i => i.elim0
  | n + 1, f, h, i => by
    rw [vsum.eq_2] at h
    have h0 := int_sq_nonneg (f 0)
    have hrest := vsum_nonneg (fun i : Fin n => f i.succ * f i.succ)
      (fun i => int_sq_nonneg (f i.succ))
    have hhead : f 0 * f 0 = 0 := by omega
    have htail : vsum (fun i : Fin n => f i.succ * f i.succ) = 0 := by omega
    cases i using Fin.cases with
    | zero => exact (Int.mul_eq_zero.mp hhead).elim id id
    | succ j => exact vsum_sq_eq_zero (fun i => f i.succ) htail j

/-- Summing against a Kronecker column picks one entry. -/
theorem vsum_kronecker : ∀ {n : Nat} (v : Vec n) (i : Fin n) (a : Int),
    vsum (fun j => v j * (if j = i then a else 0)) = v i * a
  | 0, _, i, _ => i.elim0
  | n + 1, v, i, a => by
    rw [vsum.eq_2]
    cases i using Fin.cases with
    | zero =>
      have htail : ∀ j : Fin n,
          v j.succ * (if j.succ = (0 : Fin (n + 1)) then a else 0) = 0 := by
        intro j
        rw [if_neg (Fin.succ_ne_zero j), Int.mul_zero]
      rw [if_pos rfl, funext htail, vsum_zero_fun, Int.add_zero]
    | succ k =>
      have htail : ∀ j : Fin n,
          v j.succ * (if j.succ = k.succ then a else 0) =
            v j.succ * (if j = k then a else 0) := by
        intro j
        by_cases hjk : j = k
        · rw [if_pos (congrArg Fin.succ hjk), if_pos hjk]
        · rw [if_neg (fun h => hjk (Fin.succ_inj.mp h)), if_neg hjk]
      rw [if_neg (Fin.succ_ne_zero k).symm, Int.mul_zero, Int.zero_add, funext htail,
        vsum_kronecker (fun j => v j.succ) k a]

/-! ## Vectors, matrices and the adjoint -/

def dot {n : Nat} (x y : Vec n) : Int := vsum (fun i => x i * y i)

/-- The observation `Q x`. -/
def mulVec {r c : Nat} (Q : Mat r c) (x : Vec c) : Vec r := fun k => dot (Q k) x

/-- The transpose action `Qᵀ y`. -/
def adjVec {r c : Nat} (Q : Mat r c) (y : Vec r) : Vec c :=
  fun j => vsum (fun k => Q k j * y k)

/-- The Gram response `Qᵀ (Q x)`. -/
def applyGram {r c : Nat} (Q : Mat r c) (x : Vec c) : Vec c := adjVec Q (mulVec Q x)

/-- The Gram matrix `QᵀQ`. -/
def gram {r c : Nat} (Q : Mat r c) : Mat c c :=
  fun i j => vsum (fun k => Q k i * Q k j)

theorem dot_comm {n : Nat} (x y : Vec n) : dot x y = dot y x := by
  unfold dot
  exact congrArg vsum (funext fun i => Int.mul_comm (x i) (y i))

theorem gram_symm {r c : Nat} (Q : Mat r c) (i j : Fin c) : gram Q i j = gram Q j i := by
  unfold gram
  exact congrArg vsum (funext fun k => Int.mul_comm (Q k i) (Q k j))

/-- The transpose is the adjoint for `dot`: `⟨y, Q x⟩ = ⟨Qᵀ y, x⟩`. -/
theorem adjoint_pairing {r c : Nat} (Q : Mat r c) (x : Vec c) (y : Vec r) :
    dot y (mulVec Q x) = dot (adjVec Q y) x := by
  unfold dot mulVec adjVec dot
  have hl : (fun k => y k * vsum (fun j => Q k j * x j)) =
      (fun k => vsum (fun j => y k * (Q k j * x j))) :=
    funext fun k => (vsum_mul_left (y k) _).symm
  have hr : (fun j => vsum (fun k => Q k j * y k) * x j) =
      (fun j => vsum (fun k => x j * (Q k j * y k))) := by
    funext j
    rw [Int.mul_comm, ← vsum_mul_left]
  rw [hl, hr, vsum_comm]
  refine congrArg vsum (funext fun j => congrArg vsum (funext fun k => ?_))
  rw [← Int.mul_assoc, Int.mul_comm (y k) (Q k j), Int.mul_assoc,
    Int.mul_comm (y k) (x j), ← Int.mul_assoc, Int.mul_comm (Q k j) (x j),
    Int.mul_assoc]

/-- The Gram response is the action of the Gram matrix. -/
theorem gram_apply {r c : Nat} (Q : Mat r c) (x : Vec c) (i : Fin c) :
    dot (gram Q i) x = applyGram Q x i := by
  unfold dot gram applyGram adjVec mulVec dot
  have hl : (fun j => vsum (fun k => Q k i * Q k j) * x j) =
      (fun j => vsum (fun k => x j * (Q k i * Q k j))) := by
    funext j
    rw [Int.mul_comm, ← vsum_mul_left]
  have hr : (fun k => Q k i * vsum (fun j => Q k j * x j)) =
      (fun k => vsum (fun j => Q k i * (Q k j * x j))) :=
    funext fun k => (vsum_mul_left (Q k i) _).symm
  rw [hl, hr, vsum_comm]
  refine congrArg vsum (funext fun k => congrArg vsum (funext fun j => ?_))
  rw [Int.mul_comm (x j), Int.mul_assoc]

/-- `⟨x, QᵀQx⟩ = |Qx|²`. -/
theorem dot_applyGram_self {r c : Nat} (Q : Mat r c) (x : Vec c) :
    dot x (applyGram Q x) = dot (mulVec Q x) (mulVec Q x) := by
  rw [adjoint_pairing, dot_comm]
  rfl

/-- Gram probing sees exactly what the observation sees: `QᵀQx = 0 ↔ Qx = 0`. -/
theorem gram_kernel_iff {r c : Nat} (Q : Mat r c) (x : Vec c) :
    applyGram Q x = (fun _ => 0) ↔ mulVec Q x = (fun _ => 0) := by
  constructor
  · intro h
    have hsq : dot (mulVec Q x) (mulVec Q x) = 0 := by
      rw [← dot_applyGram_self, h]
      unfold dot
      rw [funext fun i => Int.mul_zero (x i)]
      exact vsum_zero_fun
    exact funext (vsum_sq_eq_zero (mulVec Q x) hsq)
  · intro h
    funext j
    unfold applyGram adjVec
    rw [h]
    rw [funext fun k => Int.mul_zero (Q k j)]
    exact vsum_zero_fun

/-- The same statement for detection: the Gram response is nonzero exactly when the
observation is nonzero. -/
theorem gram_detectable_iff {r c : Nat} (Q : Mat r c) (x : Vec c) :
    applyGram Q x ≠ (fun _ => 0) ↔ mulVec Q x ≠ (fun _ => 0) :=
  ⟨fun hg hq => hg ((gram_kernel_iff Q x).mpr hq),
    fun hq hg => hq ((gram_kernel_iff Q x).mp hg)⟩

/-! ## The centred directional probe -/

/-- The squared observation norm `|Qx|²`, twice the legacy energy `|Qx|²/2`. -/
def sqNorm {r c : Nat} (Q : Mat r c) (x : Vec c) : Int := dot (mulVec Q x) (mulVec Q x)

def shiftPlus {n : Nat} (x : Vec n) (t : Int) (d : Vec n) : Vec n := fun i => x i + t * d i
def shiftMinus {n : Nat} (x : Vec n) (t : Int) (d : Vec n) : Vec n := fun i => x i - t * d i

/-- The centred probe built from two queries of a supplied energy oracle `N`. -/
def centeredProbe {c : Nat} (N : Vec c → Int) (x : Vec c) (d : Vec c) (t : Int) : Int :=
  (N (shiftPlus x t d) - N (shiftMinus x t d)) / (4 * t)

theorem mulVec_shiftPlus {r c : Nat} (Q : Mat r c) (x d : Vec c) (t : Int) (k : Fin r) :
    mulVec Q (shiftPlus x t d) k = mulVec Q x k + t * mulVec Q d k := by
  unfold mulVec shiftPlus dot
  rw [← vsum_mul_left, ← vsum_add]
  refine congrArg vsum (funext fun j => ?_)
  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (Q k j) t, Int.mul_assoc]

theorem mulVec_shiftMinus {r c : Nat} (Q : Mat r c) (x d : Vec c) (t : Int) (k : Fin r) :
    mulVec Q (shiftMinus x t d) k = mulVec Q x k - t * mulVec Q d k := by
  unfold mulVec shiftMinus dot
  rw [← vsum_mul_left, ← vsum_sub]
  refine congrArg vsum (funext fun j => ?_)
  rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (Q k j) t, Int.mul_assoc]

theorem sq_diff (a b t : Int) :
    (a + t * b) * (a + t * b) - (a - t * b) * (a - t * b) = 4 * (t * (a * b)) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : t * b * a = t * (a * b) := by
    rw [Int.mul_assoc, Int.mul_comm b a]
  have h2 : a * (t * b) = t * (a * b) := by
    rw [← Int.mul_assoc, Int.mul_comm a t, Int.mul_assoc]
  rw [h1, h2]
  omega

/-- Cleared centred identity: `N(x + t d) − N(x − t d) = 4 t ⟨d, QᵀQx⟩` for every `t`. -/
theorem centered_cleared {r c : Nat} (Q : Mat r c) (x d : Vec c) (t : Int) :
    sqNorm Q (shiftPlus x t d) - sqNorm Q (shiftMinus x t d) =
      4 * (t * dot d (applyGram Q x)) := by
  unfold sqNorm
  have hcross : dot d (applyGram Q x) = dot (mulVec Q x) (mulVec Q d) := by
    rw [dot_comm d, applyGram, ← adjoint_pairing]
  rw [hcross]
  unfold dot
  rw [← vsum_sub, ← vsum_mul_left, ← vsum_mul_left]
  refine congrArg vsum (funext fun k => ?_)
  rw [mulVec_shiftPlus, mulVec_shiftMinus, sq_diff]

/-- For a nonzero step the centred probe returns `⟨d, QᵀQx⟩` exactly. -/
theorem centered_directional_identity {r c : Nat} (Q : Mat r c) (x d : Vec c) {t : Int}
    (ht : t ≠ 0) :
    centeredProbe (sqNorm Q) x d t = dot d (applyGram Q x) := by
  unfold centeredProbe
  rw [centered_cleared, ← Int.mul_assoc]
  have h4 : 4 * t ≠ 0 := by
    intro h
    exact ht (by omega)
  exact Int.mul_ediv_cancel_left _ h4

/-- The coordinate vector `e_i`. -/
def basis {n : Nat} (i : Fin n) : Vec n := fun j => if j = i then 1 else 0

/-- Two queries along `e_i` already return `(QᵀQx)_i`. -/
theorem basis_probe_recovers {r c : Nat} (Q : Mat r c) (x : Vec c) {t : Int} (ht : t ≠ 0)
    (i : Fin c) :
    centeredProbe (sqNorm Q) x (basis i) t = applyGram Q x i := by
  rw [centered_directional_identity Q x (basis i) ht, dot_comm]
  unfold dot basis
  rw [vsum_kronecker, Int.mul_one]

/-! ## The full sign cube -/

/-- Prepend a sign. -/
def consSign {n : Nat} (b : Int) (s : Vec n) : Vec (n + 1) :=
  fun i => Fin.cases (motive := fun _ => Int) b s i


/-- Sum over every sign vector in `{1, −1}^n`. -/
def signSum : {n : Nat} → (Vec n → Int) → Int
  | 0, g => g (fun i => i.elim0)
  | _ + 1, g => signSum (fun s => g (consSign 1 s)) + signSum (fun s => g (consSign (-1) s))

theorem signSum_add : ∀ {n : Nat} (g h : Vec n → Int),
    signSum (fun s => g s + h s) = signSum g + signSum h
  | 0, _, _ => rfl
  | n + 1, g, h => by
    show signSum (fun s => g (consSign 1 s) + h (consSign 1 s)) +
        signSum (fun s => g (consSign (-1) s) + h (consSign (-1) s)) = _
    rw [signSum_add (n := n), signSum_add (n := n)]
    show _ = (signSum (fun s => g (consSign 1 s)) + signSum (fun s => g (consSign (-1) s))) +
      (signSum (fun s => h (consSign 1 s)) + signSum (fun s => h (consSign (-1) s)))
    omega

theorem signSum_mul_left : ∀ {n : Nat} (a : Int) (g : Vec n → Int),
    signSum (fun s => a * g s) = a * signSum g
  | 0, _, _ => rfl
  | n + 1, a, g => by
    show signSum (fun s => a * g (consSign 1 s)) + signSum (fun s => a * g (consSign (-1) s)) =
      a * (signSum (fun s => g (consSign 1 s)) + signSum (fun s => g (consSign (-1) s)))
    rw [signSum_mul_left (n := n), signSum_mul_left (n := n), Int.mul_add]

theorem signSum_const : ∀ {n : Nat} (a : Int), signSum (fun _ : Vec n => a) = 2 ^ n * a
  | 0, a => (Int.one_mul a).symm
  | n + 1, a => by
    show signSum (fun _ : Vec n => a) + signSum (fun _ : Vec n => a) = _
    rw [signSum_const (n := n), Int.pow_succ]
    rw [Int.mul_comm (2 ^ n) 2, Int.mul_assoc]
    omega

theorem signSum_vsum : ∀ {n m : Nat} (f : Vec n → Fin m → Int),
    signSum (fun s => vsum (fun j => f s j)) = vsum (fun j => signSum (fun s => f s j))
  | n, 0, _ => by
    show signSum (fun _ : Vec n => (0 : Int)) = 0
    rw [signSum_const, Int.mul_zero]
  | _, m + 1, f => by
    show signSum (fun s => f s 0 + vsum (fun j => f s j.succ)) = _
    rw [signSum_add, signSum_vsum (fun s j => f s j.succ)]
    rfl

/-- Sign products over the full cube: `Σ_s s_j s_i = 2^n [j = i]`. -/
theorem signSum_prod : ∀ {n : Nat} (j i : Fin n),
    signSum (fun s : Vec n => s j * s i) = if j = i then 2 ^ n else 0
  | 0, j, _ => j.elim0
  | n + 1, j, i => by
    show signSum (fun s => consSign 1 s j * consSign 1 s i) +
        signSum (fun s => consSign (-1) s j * consSign (-1) s i) = _
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero =>
        show signSum (fun _ : Vec n => (1 : Int) * 1) +
          signSum (fun _ : Vec n => (-1 : Int) * (-1)) = _
        rw [signSum_const, signSum_const, if_pos rfl, Int.pow_succ]
        show 2 ^ n * 1 + 2 ^ n * 1 = 2 ^ n * 2
        omega
      | succ i =>
        show signSum (fun s : Vec n => 1 * s i) + signSum (fun s : Vec n => (-1) * s i) = _
        rw [signSum_mul_left, signSum_mul_left, if_neg (Fin.succ_ne_zero i).symm]
        omega
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        show signSum (fun s : Vec n => s j * 1) + signSum (fun s : Vec n => s j * (-1)) = _
        rw [funext fun s : Vec n => Int.mul_comm (s j) 1,
          funext fun s : Vec n => Int.mul_comm (s j) (-1),
          signSum_mul_left, signSum_mul_left, if_neg (Fin.succ_ne_zero j)]
        omega
      | succ i =>
        show signSum (fun s : Vec n => s j * s i) + signSum (fun s : Vec n => s j * s i) = _
        rw [signSum_prod j i, Int.pow_succ]
        by_cases hji : j = i
        · rw [if_pos hji, if_pos (congrArg Fin.succ hji)]
          omega
        · rw [if_neg hji, if_neg (fun h => hji (Fin.succ_inj.mp h))]
          rfl

/-- Averaging `⟨s, v⟩ s_i` over the full cube returns `2^n v_i`. -/
theorem sign_average_coordinate {n : Nat} (v : Vec n) (i : Fin n) :
    signSum (fun s => dot s v * s i) = 2 ^ n * v i := by
  have hterm : (fun s : Vec n => dot s v * s i) =
      (fun s => vsum (fun j => v j * (s j * s i))) := by
    funext s
    unfold dot
    rw [Int.mul_comm, ← vsum_mul_left]
    refine congrArg vsum (funext fun j => ?_)
    rw [Int.mul_comm (s j) (v j), Int.mul_comm (s i), Int.mul_assoc]
  rw [hterm, signSum_vsum]
  rw [funext fun j => signSum_mul_left (v j) (fun s : Vec n => s j * s i)]
  rw [funext fun j => congrArg (fun z => v j * z) (signSum_prod j i)]
  rw [vsum_kronecker, Int.mul_comm]

theorem two_pow_ne_zero (n : Nat) : (2 : Int) ^ n ≠ 0 := by
  have h : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  omega

/-- For a nonzero step the full-cube average of the centred probe times `s_i` is
`(QᵀQx)_i` exactly. -/
theorem sign_cube_recovers {r c : Nat} (Q : Mat r c) (x : Vec c) {t : Int} (ht : t ≠ 0)
    (i : Fin c) :
    signSum (fun s => centeredProbe (sqNorm Q) x s t * s i) / 2 ^ c = applyGram Q x i := by
  rw [funext fun s => congrArg (fun z => z * s i) (centered_directional_identity Q x s ht)]
  rw [sign_average_coordinate]
  exact Int.mul_ediv_cancel_left _ (two_pow_ne_zero c)

/-! ## The query construction -/

/-- The `2^n` sign vectors, in the order `signSum` visits them. -/
def signCube : (n : Nat) → List (Vec n)
  | 0 => [fun i => i.elim0]
  | n + 1 => (signCube n).map (consSign 1) ++ (signCube n).map (consSign (-1))

theorem signCube_length : ∀ n : Nat, (signCube n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show ((signCube n).map (consSign 1) ++ (signCube n).map (consSign (-1))).length = _
    rw [List.length_append, List.length_map, List.length_map, signCube_length n,
      Nat.pow_succ]
    omega

theorem signCube_entries : ∀ {n : Nat} (s : Vec n), s ∈ signCube n →
    ∀ i, s i = 1 ∨ s i = -1
  | 0, _, _, i => i.elim0
  | n + 1, s, hs, i => by
    have hs' : s ∈ (signCube n).map (consSign 1) ++ (signCube n).map (consSign (-1)) := hs
    rcases List.mem_append.mp hs' with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact signCube_entries p hp i
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      cases i using Fin.cases with
      | zero => exact Or.inr rfl
      | succ i => exact signCube_entries p hp i

/-- `signSum` reads its summand only on the listed sign vectors. -/
theorem signSum_congr_cube : ∀ {n : Nat} (g h : Vec n → Int),
    (∀ s, s ∈ signCube n → g s = h s) → signSum g = signSum h
  | 0, _, _, hgh => hgh _ (List.mem_singleton.mpr rfl)
  | n + 1, g, h, hgh => by
    show signSum (fun s => g (consSign 1 s)) + signSum (fun s => g (consSign (-1) s)) =
      signSum (fun s => h (consSign 1 s)) + signSum (fun s => h (consSign (-1) s))
    have hp := signSum_congr_cube (fun s => g (consSign 1 s)) (fun s => h (consSign 1 s))
      (fun s hs => hgh _ (List.mem_append_left _ (List.mem_map_of_mem hs)))
    have hm := signSum_congr_cube (fun s => g (consSign (-1) s)) (fun s => h (consSign (-1) s))
      (fun s hs => hgh _ (List.mem_append_right _ (List.mem_map_of_mem hs)))
    rw [hp, hm]

/-- The energy queries of the sign-cube construction: `x + t s` and `x − t s` for every
sign vector `s`. -/
def probeQueries {c : Nat} (x : Vec c) (t : Int) : List (Vec c) :=
  (signCube c).map (shiftPlus x t) ++ (signCube c).map (shiftMinus x t)

/-- The list has `2^(c+1)` entries (a count of this construction, not a minimum); by
`probeQueries_mem_minus` they take at most `2^c` distinct values. -/
theorem probeQueries_length {c : Nat} (x : Vec c) (t : Int) :
    (probeQueries x t).length = 2 ^ (c + 1) := by
  unfold probeQueries
  rw [List.length_append, List.length_map, List.length_map, signCube_length, Nat.pow_succ]
  omega

/-- Sign flip. -/
def negSign {n : Nat} (s : Vec n) : Vec n := fun i => - s i

/-- The plus-point of `s` is the minus-point of `−s`, so the listed queries repeat. -/
theorem shiftPlus_eq_shiftMinus_neg {n : Nat} (x s : Vec n) (t : Int) :
    shiftPlus x t s = shiftMinus x t (negSign s) := by
  funext i
  unfold shiftPlus shiftMinus negSign
  rw [Int.mul_neg, Int.sub_neg]

/-- The sign cube is closed under the sign flip. -/
theorem signCube_neg_mem : ∀ {n : Nat} (s : Vec n), s ∈ signCube n → negSign s ∈ signCube n
  | 0, s, _ => by
    have he : negSign s = (fun i : Fin 0 => i.elim0) := funext fun i => i.elim0
    rw [he]
    exact List.mem_singleton.mpr rfl
  | n + 1, s, hs => by
    have hs' : s ∈ (signCube n).map (consSign 1) ++ (signCube n).map (consSign (-1)) := hs
    show negSign s ∈ (signCube n).map (consSign 1) ++ (signCube n).map (consSign (-1))
    rcases List.mem_append.mp hs' with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have he : negSign (consSign 1 p) = consSign (-1) (negSign p) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rfl
      rw [he]
      exact List.mem_append_right _ (List.mem_map_of_mem (signCube_neg_mem p hp))
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have he : negSign (consSign (-1) p) = consSign 1 (negSign p) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rfl
      rw [he]
      exact List.mem_append_left _ (List.mem_map_of_mem (signCube_neg_mem p hp))

/-- The minus-points `x − t s`, one for each sign vector. -/
def minusQueries {c : Nat} (x : Vec c) (t : Int) : List (Vec c) :=
  (signCube c).map (shiftMinus x t)

theorem minusQueries_length {c : Nat} (x : Vec c) (t : Int) :
    (minusQueries x t).length = 2 ^ c := by
  unfold minusQueries
  rw [List.length_map, signCube_length]

/-- Every listed query is a minus-point: the `2^(c+1)` entries of `probeQueries x t` take at
most `2^c` distinct values. -/
theorem probeQueries_mem_minus {c : Nat} {x : Vec c} {t : Int} {p : Vec c}
    (hp : p ∈ probeQueries x t) : p ∈ minusQueries x t := by
  unfold probeQueries at hp
  unfold minusQueries
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    rw [shiftPlus_eq_shiftMinus_neg]
    exact List.mem_map_of_mem (signCube_neg_mem s hs)
  · exact h

/-- The coordinate read off a supplied energy oracle `N` by the sign-cube construction. -/
def recover {c : Nat} (N : Vec c → Int) (x : Vec c) (t : Int) (i : Fin c) : Int :=
  signSum (fun s => centeredProbe N x s t * s i) / 2 ^ c

/-- Two oracles that agree on the listed queries give the same recovered coordinate. -/
theorem recover_reads_only_queries {c : Nat} (N N' : Vec c → Int) (x : Vec c) (t : Int)
    (i : Fin c) (hN : ∀ p, p ∈ probeQueries x t → N p = N' p) :
    recover N x t i = recover N' x t i := by
  unfold recover
  have hcube := signSum_congr_cube (fun s => centeredProbe N x s t * s i)
    (fun s => centeredProbe N' x s t * s i) (fun s hs => by
      have hp : N (shiftPlus x t s) = N' (shiftPlus x t s) :=
        hN _ (List.mem_append_left _ (List.mem_map_of_mem hs))
      have hm : N (shiftMinus x t s) = N' (shiftMinus x t s) :=
        hN _ (List.mem_append_right _ (List.mem_map_of_mem hs))
      unfold centeredProbe
      rw [hp, hm])
  rw [hcube]

/-- Agreement on the `2^c` minus-points already fixes the recovered coordinate. -/
theorem recover_reads_only_minus_queries {c : Nat} (N N' : Vec c → Int) (x : Vec c)
    (t : Int) (i : Fin c) (hN : ∀ p, p ∈ minusQueries x t → N p = N' p) :
    recover N x t i = recover N' x t i :=
  recover_reads_only_queries N N' x t i (fun p hp => hN p (probeQueries_mem_minus hp))

/-- On the oracle `sqNorm Q` the construction returns `(QᵀQx)_i` for every nonzero step. -/
theorem recover_exact {r c : Nat} (Q : Mat r c) (x : Vec c) {t : Int} (ht : t ≠ 0)
    (i : Fin c) : recover (sqNorm Q) x t i = applyGram Q x i :=
  sign_cube_recovers Q x ht i

/-! ## Fixtures and negative fixtures -/

/-- The 2 × 2 fixture matrix `[[1, 2], [0, 1]]`. -/
def Qf : Mat 2 2 := fun k j => [[1, 2], [0, 1]].getD k.val [] |>.getD j.val 0

def xf : Vec 2 := fun j => [1, -1].getD j.val 0

/-- `QᵀQ x = (-1, -3)` on the fixture, decided directly. -/
theorem fixture_gram_value : applyGram Qf xf 0 = -1 ∧ applyGram Qf xf 1 = -3 :=
  ⟨by decide, by decide⟩

/-- The centred probe along `(1, 1)` with step 1 is `-4`, decided from the oracle values. -/
theorem fixture_probe_value : centeredProbe (sqNorm Qf) xf (fun _ => 1) 1 = -4 := by decide

/-- The cube recovery on the fixture, from the general theorem. -/
theorem fixture_recovers : recover (sqNorm Qf) xf 1 1 = -3 :=
  (recover_exact Qf xf (by decide) 1).trans fixture_gram_value.2

/-- At step 0 the probe along `d = 1`, the probe along `e_0` and the cube recovery are all
0, while `⟨d, QᵀQx⟩ = (QᵀQx)_0 = 1`: the step hypothesis is needed in
`centered_directional_identity`, `basis_probe_recovers`, `sign_cube_recovers` and
`recover_exact`. -/
theorem zero_step_probe_fails :
    centeredProbe (sqNorm (fun _ _ => (1 : Int) : Mat 1 1)) (fun _ => 1) (fun _ => 1) 0 = 0 ∧
      centeredProbe (sqNorm (fun _ _ => (1 : Int) : Mat 1 1)) (fun _ => 1) (basis 0) 0 = 0 ∧
      recover (sqNorm (fun _ _ => (1 : Int) : Mat 1 1)) (fun _ => 1) 0 0 = 0 ∧
      dot (fun _ => 1) (applyGram (fun _ _ => (1 : Int) : Mat 1 1) (fun _ => 1)) = 1 ∧
      applyGram (fun _ _ => (1 : Int) : Mat 1 1) (fun _ => 1) 0 = 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- On `Fin 1` with `x = 0`, `t = 1` the four listed queries are `1, -1, -1, 1`: two
distinct points. -/
theorem fixture_queries_repeat :
    (probeQueries (fun _ : Fin 1 => (0 : Int)) 1).map (fun v => v 0) = [1, -1, -1, 1] := by
  decide

/-- An oracle that answers 0 everywhere gives 0 on the fixture, where `sqNorm Qf` gives
`-3`: the agreement hypothesis of `recover_reads_only_queries` is needed. -/
theorem zero_oracle_recovers_zero : recover (fun _ => 0) xf 1 1 = 0 := by decide

/-- A negative entry makes a sum negative: `vsum_nonneg` needs its hypothesis. -/
theorem negative_entry_sum : vsum (fun _ : Fin 1 => (-1 : Int)) = -1 := by decide

/-- Read mod 2, the column `(1, 1)` has `QᵀQx ≡ 0` while `Qx ≢ 0` at `x = 1`: the kernel
statement uses the order on `Int`. -/
theorem mod_two_gram_kernel_fails :
    (∀ j, applyGram (fun _ _ => (1 : Int) : Mat 2 1) (fun _ => 1) j % 2 = 0) ∧
      ¬ (∀ k, mulVec (fun _ _ => (1 : Int) : Mat 2 1) (fun _ => 1) k % 2 = 0) := by
  decide

/-- Averaging over the two diagonal signs `(1, 1)` and `(-1, -1)` only, with `Q = I`,
`x = (1, 1)`, returns 2 where `(QᵀQx)_0 = 1`: the full cube is needed. -/
theorem diagonal_subsample_fails :
    let Q : Mat 2 2 := fun k j => if k = j then 1 else 0
    let x : Vec 2 := fun _ => 1
    (centeredProbe (sqNorm Q) x (fun _ => 1) 1 * 1 +
        centeredProbe (sqNorm Q) x (fun _ => -1) 1 * (-1)) / 2 = 2 ∧
      applyGram Q x 0 = 1 :=
  ⟨by decide, by decide⟩

end WitnessedDifference.AdjointProbing
