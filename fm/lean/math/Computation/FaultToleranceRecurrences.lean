/-!
# Fault-tolerance recurrences: repair queue, concatenation threshold, overhead criterion

Source: TFQM repository, revision `fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d`, files
`lean4/QcRepairQueue.lean`, `lean4/QcConcatenation.lean`, `lean4/QcSelfObstruction.lean`
(Lean 4.35 with Mathlib), and the atlas text
`atlas/090_computation_complexity_pvnp/computation_proofs.md` sections 2.1 to 2.5. This module is a
core-only Lean 4.33 reconstruction: no Mathlib, no Batteries, no `Classical.choice`.

Layer: formal distinction (exact closed forms and dichotomies of declared recurrences). The models
are recurrences, not physics. Nothing here measures a device, derives a residual gain `g` or an
overhead `c` for any code, or says that any noise model obeys the recurrence `p_{k+1} = c_k p_k^2`;
where an error profile is compared with the recurrence, the comparison is a named hypothesis.

## Carrier: statements over Q with cleared denominators

Core `Rat` lemmas (`Rat.add_zero`, `Rat.mul_le_mul_of_nonneg_left`, ...) depend on
`Classical.choice` in Lean 4.33, and `grind` also introduces it. Every rational quantity is
therefore carried as an integer numerator over an explicit positive denominator, and every
inequality between rationals is carried in its cross-multiplied form. All statements are about
rationals (Q) only; nothing is stated over the reals.

* Repair queue (section 2.1), carrier `Int`. With `lambda = L / D`, `mu = Mu / D`,
  `q_0 = Q_0 / D` and `g = G / H` (`D, H > 0`), the backlog scaled by `D * H` is
  `backlog (rateDrift L G H Mu) (H * Q_0)`, with integer drift `H L + G Mu - H Mu`
  (`backlog_scale` carries that positive scaling commutes with the recurrence). With a fresh
  supply, `lambda = L / D`, `kappa = K / D`, `r = R / D`, `mu = kappa r = K R / D^2`; scaled by
  `D^2 H` the drift is `rateDrift (D * L) G H (K * R)`.
* Recurrences (sections 2.2 to 2.5), carrier `Nat` pairs. A nonnegative rational sequence is a
  numerator sequence `num` and a denominator sequence `den`. The level recurrence
  `p_{k+1} = c_k p_k^2` with `c_k = C k / E k` and `p_0 = P / F` is carried by
  `num = sqRec C P`, `den = sqRec E F`, where `sqRec C P (k+1) = C k * (sqRec C P k)^2`; this is
  the recurrence itself on numerator and denominator, not a reduced fraction.
* Limits become explicit bounds: `TendsToZero num den` is "for every `Q > 0` there is `K` with
  `p_k < 1 / Q` for all `k >= K`" (equivalent over Q to the epsilon form, every positive rational
  exceeding some `1 / Q`); `Diverges num den` is "for every natural bound `B` there is `K` with
  `p_k > B` for all `k >= K`".
* `AmpBounded C E` asks for a natural `U` with `A_k <= U^(2^k)`; as an existence statement this
  is equivalent over Q to asking for a rational `M > 0` (replace `M` by any natural number above
  it). The bounded-overhead statements use a rational bound `c_k <= Dn / Dd` and the legacy
  threshold `max (Dn / Dd) 1 * p_0 < 1`, so no rounding is involved there.

## Admissions (by name)

* `S0_lean_core_host`: Lean 4.33 core, `Int`/`Nat` carriers, `omega`, `simp only` with core
  arithmetic lemmas, `ac_rfl`.
* `ClearedDenominators`: the reading of each `Int`/`Nat` statement as the stated rational
  statement (numerators over positive denominators, cross-multiplied inequalities). The scaling
  step for the queue is carried (`backlog_scale`); the passage from a rational `M` to a natural `U`
  in `AmpBounded` (an existence statement) is argued in the text above, not formalised.

No minimum or lower bound on a cost over a comparison class is claimed. The lower bounds here
(`super_bound`, `dexp_lower`, `level_error_ge`) are lower bounds on terms of a declared sequence.

## Differences from the legacy statements

* Cleared denominators throughout; `Nat` subtraction appears only as `a - b` under `b <= a`.
* Several legacy hypotheses are not needed in the cleared form and are dropped: the queue
  dichotomy `bounded_iff` holds for every initial backlog (legacy `0 <= q0`); the threshold iff
  `tendsToZero_iff_below_threshold` and the trichotomy need no sign or size hypothesis on the
  numerators and denominators (the rational reading needs `E, F > 0`, in particular for
  `super_diverges`); `backlog_linear` needs `0 <= d` instead of `0 < d`; `sub_bound` and
  `super_bound` need `r <= 1` and `r >= 1` only.
* Supply and viability are carried in drift form `H L D <= R (H - G) K` (`supply_bounded_iff`,
  `model_viable_iff`, `conditional_viability`), which drops the legacy `0 <= q0`, `g < 1` and
  `kappa > 0`; it reads as the division form `r >= lambda / ((1 - g) kappa)` only under `g < 1` and
  `kappa > 0`. The legacy `fresh_supply_threshold` is not a separate theorem here.
* Changed forms: the first disjunct of `threshold_trichotomy` carries the bound
  `c p_k <= r^(k+1)` (the exact closed form `c p_k = r^(2^k)` is `conc_closed`, outside the
  disjunct); `level_error_le` compares the profile with the exact recurrence `sqRec C`, not with the
  constant-overhead `conc (max C 1)` of the legacy.
* The overhead criterion needs positive denominators `E k > 0` (`threshold_region_iff`); the
  countermodel `threshold_region_needs_pos_den` shows it fails without them.
* Not carried: legacy `explicit_level`, `conditional_viability_explicit`, `sub_strictAnti_step`,
  `concv_le_conc_of_bounded`; the block-size cases (`blockExp_le`, `ampBounded_of_sizes`,
  `sizes_not_ampBounded`), `capacity_threshold` as a separate statement (it is the rate form of
  `backlog_bounded_iff` with the factor `H - G` moved), and sections 2.6 and 2.7 (trace distance
  and Bloch vectors, `QcEntropySink.lean`), which need complex matrices and remain owed.
-/

namespace OmegaCodex.Computation.FaultToleranceRecurrences

/-- Arithmetic normalisation for `Nat` goals: distribute, then sort products. -/
macro "nnorm" : tactic =>
  `(tactic| (simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_zero,
    Nat.zero_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]))

/-! ## 2.1 The repair queue (carrier `Int`, scaled units) -/

/-- Backlog with integer drift `d` per round, truncated at zero. -/
def backlog (d q0 : Int) : Nat → Int
  | 0 => q0
  | t + 1 => max 0 (backlog d q0 t + d)

/-- The backlog stays below one constant for all rounds. -/
def Bounded (d q0 : Int) : Prop := ∃ B : Int, ∀ t, backlog d q0 t ≤ B

theorem backlog_succ (d q0 : Int) (t : Nat) :
    backlog d q0 (t + 1) = max 0 (backlog d q0 t + d) := rfl

/-- The untruncated line is a lower bound for every initial value: `q_0 + t d <= q_t`. -/
theorem backlog_ge_linear (d q0 : Int) (t : Nat) : q0 + (t : Int) * d ≤ backlog d q0 t := by
  induction t with
  | zero => show q0 + ((0 : Nat) : Int) * d ≤ q0; rw [Int.ofNat_zero, Int.zero_mul]; omega
  | succ t ih =>
    rw [backlog_succ, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- Drift at most zero: the backlog never exceeds `max q_0 0`. -/
theorem backlog_le_of_drift_nonpos {d : Int} (hd : d ≤ 0) (q0 : Int) (t : Nat) :
    backlog d q0 t ≤ max q0 0 := by
  induction t with
  | zero => show q0 ≤ max q0 0; omega
  | succ t ih => rw [backlog_succ]; omega

theorem backlog_nonneg {q0 : Int} (hq : 0 ≤ q0) (d : Int) (t : Nat) : 0 ≤ backlog d q0 t := by
  cases t with
  | zero => exact hq
  | succ t => rw [backlog_succ]; omega

/-- Nonnegative drift from a nonnegative start: the backlog is exactly linear,
`q_t = q_0 + t d`. -/
theorem backlog_linear {q0 : Int} (hq : 0 ≤ q0) {d : Int} (hd : 0 ≤ d) (t : Nat) :
    backlog d q0 t = q0 + (t : Int) * d := by
  induction t with
  | zero => show q0 = q0 + ((0 : Nat) : Int) * d; rw [Int.ofNat_zero, Int.zero_mul]; omega
  | succ t ih =>
    have h0 : 0 ≤ (t : Int) * d := Int.mul_nonneg (Int.natCast_nonneg t) hd
    rw [backlog_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- The start `0 <= q_0` cannot be dropped from `backlog_linear`. -/
theorem backlog_linear_needs_nonneg_start : backlog 1 (-5) 1 ≠ -5 + ((1 : Nat) : Int) * 1 := by
  decide

/-- Net-rate dichotomy in drift form: the backlog is bounded iff the drift is at most zero, for
every initial backlog. -/
theorem bounded_iff (d q0 : Int) : Bounded d q0 ↔ d ≤ 0 := by
  constructor
  · rintro ⟨B, hB⟩
    refine Int.not_lt.mp (fun hd => ?_)
    have h1 := backlog_ge_linear d q0 ((B - q0).toNat + 1)
    have h2 := hB ((B - q0).toNat + 1)
    have h3 : ((((B - q0).toNat + 1 : Nat)) : Int) * 1 ≤ (((B - q0).toNat + 1 : Nat) : Int) * d :=
      Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    rw [Int.mul_one] at h3
    have h4 := Int.self_le_toNat (B - q0)
    omega
  · intro hd
    exact ⟨max q0 0, backlog_le_of_drift_nonpos hd q0⟩

theorem max0_mul {s : Int} (hs : 0 ≤ s) (x : Int) : max 0 (s * x) = s * max 0 x := by
  rcases Int.le_total 0 x with h | h
  · rw [Int.max_eq_right h, Int.max_eq_right (Int.mul_nonneg hs h)]
  · have h1 : s * x ≤ s * 0 := Int.mul_le_mul_of_nonneg_left h hs
    rw [Int.mul_zero] at h1
    rw [Int.max_eq_left h, Int.max_eq_left h1, Int.mul_zero]

/-- Scaling by a nonnegative factor commutes with the queue: the cleared-denominator backlog is
the rational backlog scaled. -/
theorem backlog_scale {s : Int} (hs : 0 ≤ s) (d q0 : Int) (t : Nat) :
    backlog (s * d) (s * q0) t = s * backlog d q0 t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [backlog_succ, backlog_succ, ih, ← Int.mul_add, max0_mul hs]

/-- Scaled drift of the repair queue: `lambda = L / D`, `mu = Mu / D`, `g = G / H`, times `D H`. -/
def rateDrift (L G H Mu : Int) : Int := H * L + G * Mu - H * Mu

/-- Net-rate dichotomy (Q1): bounded iff `lambda <= (1 - g) mu`, cleared: `H L <= (H - G) Mu`. -/
theorem backlog_bounded_iff (L G H Mu Q : Int) :
    Bounded (rateDrift L G H Mu) Q ↔ H * L ≤ (H - G) * Mu := by
  rw [bounded_iff]
  unfold rateDrift
  rw [Int.sub_mul]
  constructor
  · intro h; omega
  · intro h; omega

/-- Unit gain (`g >= 1`, i.e. `G >= H`) with `lambda > 0`: no repair rate `mu >= 0` bounds the
backlog. -/
theorem no_bounded_backlog_if_unit_gain {L G H : Int} (hH : 0 < H) (hL : 0 < L) (hG : H ≤ G)
    (Mu : Int) (hMu : 0 ≤ Mu) (Q : Int) : ¬ Bounded (rateDrift L G H Mu) Q := by
  rw [backlog_bounded_iff]
  intro h
  have h1 : 0 < H * L := Int.mul_pos hH hL
  have h2 : (H - G) * Mu ≤ 0 * Mu := Int.mul_le_mul_of_nonneg_right (by omega) hMu
  rw [Int.zero_mul] at h2
  omega

/-- Fresh supply in drift form: with `mu = kappa r`, bounded iff `D H L <= R (H - G) K`. When
`g < 1` and `kappa > 0` (`G < H`, `K > 0`, so `(H - G) K > 0`) this is the division form
`r >= lambda / ((1 - g) kappa)`; without them it is the drift condition only. -/
theorem supply_bounded_iff (L G H K R D Q : Int) :
    Bounded (rateDrift (D * L) G H (K * R)) Q ↔ H * L * D ≤ R * ((H - G) * K) := by
  rw [backlog_bounded_iff]
  have e1 : H * (D * L) = H * L * D := by
    rw [Int.mul_comm D L, ← Int.mul_assoc]
  have e2 : (H - G) * (K * R) = R * ((H - G) * K) := by
    rw [← Int.mul_assoc, Int.mul_comm]
  rw [e1, e2]

/-- No fresh supply (`r = 0`): the scaled backlog grows exactly linearly with slope `H D L`. -/
theorem no_supply_linear_growth {Q : Int} (hq : 0 ≤ Q) (L G H K D : Int) (hl : 0 ≤ H * (D * L))
    (t : Nat) : backlog (rateDrift (D * L) G H (K * 0)) Q t = Q + (t : Int) * (H * (D * L)) := by
  have e : rateDrift (D * L) G H (K * 0) = H * (D * L) := by
    unfold rateDrift; rw [Int.mul_zero, Int.mul_zero, Int.mul_zero]; omega
  rw [e]
  exact backlog_linear hq hl t

/-! ### Fresh-mark budget (carrier `Nat`) -/

/-- `hsum f n = f 0 + ... + f (n - 1)`. -/
def hsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => hsum f n + f n

theorem le_hsum (f : Nat → Nat) {j n : Nat} (h : j < n) : f j ≤ hsum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    show f j ≤ hsum f n + f n
    rcases Nat.lt_or_ge j n with h' | h'
    · have := ih h'; omega
    · have : j = n := by omega
      subst this; omega

/-- A budget of `B` fresh marks with each round consuming at least `rmin` allows at most
`B / rmin` rounds: `T * rmin <= B`. -/
theorem rounds_le_budget {rmin B : Nat} (use : Nat → Nat) (huse : ∀ t, rmin ≤ use t) (T : Nat)
    (hB : hsum use T ≤ B) : T * rmin ≤ B := by
  have key : ∀ n, n * rmin ≤ hsum use n := by
    intro n
    induction n with
    | zero => simp only [Nat.zero_mul]; exact Nat.zero_le _
    | succ n ih =>
      show (n + 1) * rmin ≤ hsum use n + use n
      rw [Nat.add_mul, Nat.one_mul]
      have := huse n
      omega
  exact Nat.le_trans (key T) hB

/-- A fixed positive consumption per round exhausts every finite budget. -/
theorem budget_exhausted {u : Nat} (hu : 0 < u) (B : Nat) : ∃ T : Nat, B < T * u :=
  ⟨B + 1, by have := Nat.le_mul_of_pos_right (B + 1) hu; omega⟩

/-! ## Power inequalities over `Nat` -/

theorem two_pow_ge_succ (k : Nat) : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self

theorem lt_of_mul_lt_mul_left_nat {c a b : Nat} (h : c * a < c * b) : a < b :=
  Nat.lt_of_not_le (fun hle => Nat.not_le_of_lt h (Nat.mul_le_mul_left c hle))

/-- `(a/b)^n <= (a/b)^m` for `a <= b`, `m <= n`, cross-multiplied. -/
theorem pow_ratio_anti {a b m n : Nat} (hab : a ≤ b) (hmn : m ≤ n) :
    a ^ n * b ^ m ≤ a ^ m * b ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.pow_add, Nat.pow_add]
  calc a ^ m * a ^ j * b ^ m = a ^ m * b ^ m * a ^ j := by ac_rfl
    _ ≤ a ^ m * b ^ m * b ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab j)
    _ = a ^ m * (b ^ m * b ^ j) := by ac_rfl

/-- Gap lemma: for `a + 1 <= b`, `a^n (a + n) <= a b^n` (that is `(b/a)^n >= 1 + n/a`). -/
theorem pow_gap {a b : Nat} (h : a + 1 ≤ b) (n : Nat) : a ^ n * (a + n) ≤ a * b ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, Nat.pow_zero]; omega
  | succ n ih =>
    calc a ^ (n + 1) * (a + (n + 1)) = a ^ n * (a * (a + (n + 1))) := by
          rw [Nat.pow_succ]; ac_rfl
      _ ≤ a ^ n * ((a + 1) * (a + n)) := Nat.mul_le_mul_left _ (by nnorm; omega)
      _ ≤ a ^ n * (b * (a + n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ = b * (a ^ n * (a + n)) := by ac_rfl
      _ ≤ b * (a * b ^ n) := Nat.mul_le_mul_left _ ih
      _ = a * b ^ (n + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- For `a < b`, `X a^n < b^n` as soon as `n >= 1` and `n > X a`. -/
theorem pow_gap_eventually {a b X n : Nat} (h : a < b) (hn1 : 1 ≤ n) (hn : X * a < n) :
    X * a ^ n < b ^ n := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rw [Nat.zero_pow hn1, Nat.mul_zero]
    exact Nat.pow_pos (by omega)
  · have g := pow_gap h n
    have hp : 0 < a ^ n := Nat.pow_pos ha
    have h1 : a ^ n * (X * a) < a ^ n * n := Nat.mul_lt_mul_of_pos_left hn hp
    have h2 : a ^ n * n ≤ a ^ n * (a + n) := Nat.mul_le_mul_left _ (by omega)
    have h3 : a * (X * a ^ n) < a * b ^ n := by
      have e : a * (X * a ^ n) = a ^ n * (X * a) := by ac_rfl
      rw [e]; omega
    exact lt_of_mul_lt_mul_left_nat h3

/-- Bernoulli in cleared form: for `b <= a`, `b^n (b + n (a - b)) <= b a^n`
(that is `(a/b)^n >= 1 + n (a/b - 1)`). -/
theorem bernoulli {a b : Nat} (h : b ≤ a) (n : Nat) : b ^ n * (b + n * (a - b)) ≤ b * a ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero => rw [Nat.pow_zero, Nat.pow_zero, Nat.zero_mul]; omega
  | succ n ih =>
    calc b ^ (n + 1) * (b + (n + 1) * d) = b ^ n * (b * (b + (n + 1) * d)) := by
          rw [Nat.pow_succ]; ac_rfl
      _ ≤ b ^ n * ((b + n * d) * (b + d)) := Nat.mul_le_mul_left _ (by nnorm; omega)
      _ = (b ^ n * (b + n * d)) * (b + d) := by ac_rfl
      _ ≤ (b * (b + d) ^ n) * (b + d) := Nat.mul_le_mul_right _ ih
      _ = b * (b + d) ^ (n + 1) := by rw [Nat.pow_succ]; ac_rfl

/-! ## Rational sequences as numerator and denominator -/

/-- `p_k = num k / den k` tends to zero: for every `Q > 0`, eventually `p_k < 1 / Q`. -/
def TendsToZero (num den : Nat → Nat) : Prop :=
  ∀ Q : Nat, 0 < Q → ∃ K : Nat, ∀ k, K ≤ k → Q * num k < den k

/-- `p_k = num k / den k` diverges: for every natural `B`, eventually `p_k > B`. -/
def Diverges (num den : Nat → Nat) : Prop :=
  ∀ B : Nat, ∃ K : Nat, ∀ k, K ≤ k → B * den k < num k

/-! ## 2.2 Linear recurrences and the cost of repair -/

/-- Numerator (or denominator) of the union-bound recurrence `p_{k+1} = a p_k`, `a = A / B`. -/
def linRec (A P : Nat) : Nat → Nat
  | 0 => P
  | k + 1 => A * linRec A P k

theorem lin_closed (A P k : Nat) : linRec A P k = A ^ k * P := by
  induction k with
  | zero => show P = A ^ 0 * P; rw [Nat.pow_zero, Nat.one_mul]
  | succ k ih => show A * linRec A P k = A ^ (k + 1) * P; rw [ih, Nat.pow_succ]; ac_rfl

/-- With `a = A / B >= 1` the unrepaired error never drops below `p_0 = P / F`:
`p_k >= p_0`, cross-multiplied. -/
theorem lin_ge_initial {A B : Nat} (hBA : B ≤ A) (P F k : Nat) :
    P * linRec B F k ≤ linRec A P k * F := by
  rw [lin_closed, lin_closed]
  have := Nat.pow_le_pow_left hBA k
  calc P * (B ^ k * F) = B ^ k * (P * F) := by ac_rfl
    _ ≤ A ^ k * (P * F) := Nat.mul_le_mul_right _ this
    _ = A ^ k * P * F := by ac_rfl

/-- With `a >= 1` and `p_0 > 0` the unrepaired recurrence does not tend to zero. -/
theorem lin_not_tendsToZero {A B : Nat} (hBA : B ≤ A) {P : Nat} (hP : 0 < P) (F : Nat) :
    ¬ TendsToZero (linRec A P) (linRec B F) := by
  intro hz
  obtain ⟨K, hK⟩ := hz (F + 1) (by omega)
  have h1 := hK K (Nat.le_refl K)
  rw [lin_closed, lin_closed] at h1
  have h2 : B ^ K ≤ A ^ K * P :=
    Nat.le_trans (Nat.pow_le_pow_left hBA K) (Nat.le_mul_of_pos_right _ hP)
  have h3 : (F + 1) * B ^ K ≤ (F + 1) * (A ^ K * P) := Nat.mul_le_mul_left _ h2
  have h4 : B ^ K * F ≤ (F + 1) * B ^ K := by
    rw [Nat.mul_comm (F + 1), Nat.mul_add, Nat.mul_one]; omega
  omega

/-- Number of unordered pairs among `a` fault locations: the constant `c` of a distance-three
level whose extended gadget has `a` locations (declared model). -/
def pairCount (a : Nat) : Nat := a * (a - 1) / 2

theorem pairCount_mono {a b : Nat} (hab : a ≤ b) : pairCount a ≤ pairCount b :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

theorem pairCount_pos {a : Nat} (ha : 2 ≤ a) : 0 < pairCount a := by
  have h : 2 * 1 ≤ a * (a - 1) := Nat.mul_le_mul ha (by omega)
  exact Nat.div_pos h (by omega)

/-- Adding repair locations lowers the certified threshold `1 / c`: both pair counts are
positive and `1 / pairCount b <= 1 / pairCount a` (cross-multiplied). -/
theorem threshold_decreases_with_repair {a b : Nat} (hab : a ≤ b) (ha : 2 ≤ a) :
    0 < pairCount a ∧ 1 * pairCount a ≤ 1 * pairCount b :=
  ⟨pairCount_pos ha, by rw [Nat.one_mul, Nat.one_mul]; exact pairCount_mono hab⟩

/-! ## 2.3 The concatenation threshold -/

/-- Numerator (or denominator) of `p_{k+1} = c_k p_k^2`: `sqRec C P (k+1) = C k * (sqRec C P k)^2`.
With constant `C` this is the constant-overhead recurrence of section 2.3. -/
def sqRec (C : Nat → Nat) (P : Nat) : Nat → Nat
  | 0 => P
  | k + 1 => C k * (sqRec C P k) ^ 2

theorem sqRec_succ (C : Nat → Nat) (P k : Nat) :
    sqRec C P (k + 1) = C k * (sqRec C P k) ^ 2 := rfl

theorem sqRec_pos {C : Nat → Nat} (hC : ∀ k, 0 < C k) {P : Nat} (hP : 0 < P) (k : Nat) :
    0 < sqRec C P k := by
  induction k with
  | zero => exact hP
  | succ k ih => rw [sqRec_succ]; exact Nat.mul_pos (hC k) (Nat.pow_pos ih)

/-- Exact closed form of the constant recurrence: `c p_k = (c p_0)^(2^k)` holds on numerators,
`C * num_k = (C P)^(2^k)`, and (applied to `E`, `F`) on denominators. -/
theorem conc_closed (C P k : Nat) : C * sqRec (fun _ => C) P k = (C * P) ^ (2 ^ k) := by
  induction k with
  | zero => show C * P = (C * P) ^ (2 ^ 0); rw [Nat.pow_zero, Nat.pow_one]
  | succ k ih =>
    show C * (C * (sqRec (fun _ => C) P k) ^ 2) = (C * P) ^ (2 ^ k * 2)
    rw [Nat.pow_mul, ← ih, Nat.mul_pow, Nat.pow_two, Nat.pow_two]
    ac_rfl

/-- Below threshold, `c p_k <= r^(k+1)` with `r = c p_0 = (C P) / (E F) <= 1`. -/
theorem sub_bound {C E P F : Nat} (h : C * P ≤ E * F) (k : Nat) :
    C * sqRec (fun _ => C) P k * (E * F) ^ (k + 1) ≤
      (C * P) ^ (k + 1) * (E * sqRec (fun _ => E) F k) := by
  rw [conc_closed, conc_closed]
  exact pow_ratio_anti h (two_pow_ge_succ k)

/-- Below threshold with `r <= 1/2`: `p_k <= (1/2)^(2^k) / c`, i.e.
`num_k * C * 2^(2^k) <= E * den_k`. -/
theorem sub_half_bound {C E P F : Nat} (h : 2 * (C * P) ≤ E * F) (k : Nat) :
    C * sqRec (fun _ => C) P k * 2 ^ (2 ^ k) ≤ E * sqRec (fun _ => E) F k := by
  rw [conc_closed, conc_closed, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by rw [Nat.mul_comm]; exact h) _

/-- Below threshold (`c p_0 < 1`): `p_k` tends to zero. -/
theorem sub_tendsToZero {C E P F : Nat} (h : C * P < E * F) :
    TendsToZero (sqRec (fun _ => C) P) (sqRec (fun _ => E) F) := by
  intro Q _hQ
  have hEF : 0 < E * F := by omega
  have hE : 0 < E := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hEF; omega)
  have hF : 0 < F := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hEF; omega)
  refine ⟨Q * E * (C * P) + 1, fun k hk => ?_⟩
  have hM : 0 < sqRec (fun _ => E) F k := sqRec_pos (fun _ => hE) hF k
  rcases Nat.eq_zero_or_pos C with hC | hC
  · cases k with
    | zero => omega
    | succ k => rw [sqRec_succ, hC, Nat.zero_mul, Nat.mul_zero]; exact hM
  · have hn := two_pow_ge_succ k
    have g := pow_gap_eventually (X := Q * E) h (by omega) (by omega : Q * E * (C * P) < 2 ^ k)
    rw [← conc_closed, ← conc_closed] at g
    -- g : Q * E * (C * num) < E * den
    have h1 : C * E * (Q * sqRec (fun _ => C) P k) < C * E * sqRec (fun _ => E) F k := by
      have e : C * E * (Q * sqRec (fun _ => C) P k) = Q * E * (C * sqRec (fun _ => C) P k) := by
        ac_rfl
      have h2 : E * sqRec (fun _ => E) F k ≤ C * E * sqRec (fun _ => E) F k := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hC
      omega
    exact lt_of_mul_lt_mul_left_nat h1

/-- The fixed point `c p_0 = 1`: `p_k = 1 / c` for all `k`, i.e. `C * num_k = E * den_k`. -/
theorem fixed_point {C E P F : Nat} (h : C * P = E * F) (k : Nat) :
    C * sqRec (fun _ => C) P k = E * sqRec (fun _ => E) F k := by
  rw [conc_closed, conc_closed, h]

/-- Above threshold, Bernoulli: `c p_k >= 1 + 2^k (r - 1)`, cross-multiplied with `r = a / b`,
`a = C P`, `b = E F`. -/
theorem super_bound {C E P F : Nat} (h : E * F ≤ C * P) (k : Nat) :
    E * sqRec (fun _ => E) F k * (E * F + 2 ^ k * (C * P - E * F)) ≤
      E * F * (C * sqRec (fun _ => C) P k) := by
  rw [conc_closed, conc_closed]
  exact bernoulli h _

theorem sqRec_const_zero_den {E F : Nat} (h : E * F = 0) (k : Nat) :
    sqRec (fun _ => E) F (k + 1) = 0 := by
  rcases Nat.eq_zero_or_pos E with hE | hE
  · rw [sqRec_succ, hE, Nat.zero_mul]
  · have hc := conc_closed E F (k + 1)
    rw [h, Nat.zero_pow (Nat.pow_pos (by omega))] at hc
    rcases Nat.mul_eq_zero.mp hc with h1 | h1
    · omega
    · exact h1

/-- Above threshold (`c p_0 > 1`): `p_k` diverges. The rational reading needs `E, F > 0`; when
`E * F = 0` the pair sequence still satisfies `Diverges` (its denominators vanish from level 1 on)
but no rational sequence is denoted. -/
theorem super_diverges {C E P F : Nat} (h : E * F < C * P) :
    Diverges (sqRec (fun _ => C) P) (sqRec (fun _ => E) F) := by
  intro B
  have hCP : 0 < C * P := by omega
  have hC : 0 < C := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hCP; omega)
  have hP : 0 < P := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hCP; omega)
  have hN : ∀ k, 0 < sqRec (fun _ => C) P k := sqRec_pos (fun _ => hC) hP
  rcases Nat.eq_zero_or_pos (E * F) with hb | hb
  · refine ⟨1, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [sqRec_const_zero_den hb, Nat.mul_zero]
    exact hN _
  · have hE : 0 < E := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hb; omega)
    refine ⟨B * C * (E * F) + 1, fun k hk => ?_⟩
    have hn := two_pow_ge_succ k
    have bern := super_bound (Nat.le_of_lt h) k
    have hbn : 0 < E * sqRec (fun _ => E) F k := by rw [conc_closed]; exact Nat.pow_pos hb
    -- b * (C * B * (E den)) < b * (E * (C num))
    have hstep1 : (E * F) * (B * C) < 2 ^ k := by
      have : (E * F) * (B * C) = B * C * (E * F) := by ac_rfl
      omega
    have hd : 1 ≤ C * P - E * F := by omega
    have h2 : 2 ^ k ≤ 2 ^ k * (C * P - E * F) := Nat.le_mul_of_pos_right _ hd
    have h3 : E * sqRec (fun _ => E) F k * ((E * F) * (B * C)) <
        E * sqRec (fun _ => E) F k * (E * F + 2 ^ k * (C * P - E * F)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hbn
    have h4 : E * F * (C * sqRec (fun _ => C) P k) ≤
        E * F * (E * (C * sqRec (fun _ => C) P k)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hE)
    have h5 : (E * F) * ((C * E) * (B * sqRec (fun _ => E) F k)) <
        (E * F) * ((C * E) * sqRec (fun _ => C) P k) := by
      have e1 : (E * F) * ((C * E) * (B * sqRec (fun _ => E) F k)) =
          E * sqRec (fun _ => E) F k * ((E * F) * (B * C)) := by ac_rfl
      have e2 : (E * F) * ((C * E) * sqRec (fun _ => C) P k) =
          E * F * (E * (C * sqRec (fun _ => C) P k)) := by ac_rfl
      rw [e1, e2]; omega
    exact lt_of_mul_lt_mul_left_nat (lt_of_mul_lt_mul_left_nat h5)

/-- The threshold is exactly `1 / c`: `p_k -> 0` iff `c p_0 < 1`, i.e. `C P < E F`.
No hypothesis on the numerators or denominators is needed. -/
theorem tendsToZero_iff_below_threshold (C E P F : Nat) :
    TendsToZero (sqRec (fun _ => C) P) (sqRec (fun _ => E) F) ↔ C * P < E * F := by
  refine ⟨fun hz => ?_, sub_tendsToZero⟩
  refine Nat.lt_of_not_le (fun hba => ?_)
  obtain ⟨K, hK⟩ := hz (C + 1) (by omega)
  have h1 := hK (K + 1) (by omega)
  have h2 : E * sqRec (fun _ => E) F (K + 1) ≤ C * sqRec (fun _ => C) P (K + 1) := by
    rw [conc_closed, conc_closed]; exact Nat.pow_le_pow_left hba _
  rcases Nat.eq_zero_or_pos E with hE | hE
  · have h0 : sqRec (fun _ => E) F (K + 1) = 0 := by rw [sqRec_succ, hE, Nat.zero_mul]
    rw [h0] at h1; omega
  · have h3 : sqRec (fun _ => E) F (K + 1) ≤ E * sqRec (fun _ => E) F (K + 1) :=
      Nat.le_mul_of_pos_left _ hE
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

/-- The three-way split on `r = c p_0 = (C P) / (E F)`, with the bound in each case. -/
theorem threshold_trichotomy (C E P F : Nat) :
    (C * P < E * F ∧ TendsToZero (sqRec (fun _ => C) P) (sqRec (fun _ => E) F) ∧
      ∀ k, C * sqRec (fun _ => C) P k * (E * F) ^ (k + 1) ≤
        (C * P) ^ (k + 1) * (E * sqRec (fun _ => E) F k)) ∨
    (C * P = E * F ∧ (∀ k, C * sqRec (fun _ => C) P k = E * sqRec (fun _ => E) F k) ∧
      ¬ TendsToZero (sqRec (fun _ => C) P) (sqRec (fun _ => E) F)) ∨
    (E * F < C * P ∧ Diverges (sqRec (fun _ => C) P) (sqRec (fun _ => E) F)) := by
  rcases Nat.lt_trichotomy (C * P) (E * F) with h | h | h
  · exact Or.inl ⟨h, sub_tendsToZero h, sub_bound (Nat.le_of_lt h)⟩
  · refine Or.inr (Or.inl ⟨h, fixed_point h, fun hz => ?_⟩)
    have := (tendsToZero_iff_below_threshold C E P F).mp hz
    omega
  · exact Or.inr (Or.inr ⟨h, super_diverges h⟩)

/-! ## 2.4 Level-dependent overhead -/

/-- Closed form `p_k = p_0^(2^k) A_k` on numerators (and on denominators), where the overhead
amplification is `A_k = sqRec C 1 k / sqRec E 1 k`, `A_0 = 1`, `A_{k+1} = c_k A_k^2`. -/
theorem concv_eq_amp (C : Nat → Nat) (P k : Nat) : sqRec C P k = P ^ (2 ^ k) * sqRec C 1 k := by
  induction k with
  | zero => show P = P ^ (2 ^ 0) * 1; rw [Nat.pow_zero, Nat.pow_one, Nat.mul_one]
  | succ k ih =>
    show C k * (sqRec C P k) ^ 2 = P ^ (2 ^ k * 2) * (C k * (sqRec C 1 k) ^ 2)
    rw [ih, Nat.pow_mul, Nat.mul_pow]
    ac_rfl

/-- The criterion on the overhead: the weighted geometric means of `c` stay bounded,
`A_k <= U^(2^k)` for one natural `U` and all `k` (stated without roots). -/
def AmpBounded (C E : Nat → Nat) : Prop :=
  ∃ U : Nat, ∀ k, sqRec C 1 k ≤ sqRec E 1 k * U ^ (2 ^ k)

/-- The threshold region: some positive physical rate `p_0 = P / F` with `p_k -> 0`. -/
def RegionNonempty (C E : Nat → Nat) : Prop :=
  ∃ P F : Nat, 0 < P ∧ TendsToZero (sqRec C P) (sqRec E F)

theorem ampBounded_region {C E : Nat → Nat} (hE : ∀ k, 0 < E k) (h : AmpBounded C E) :
    RegionNonempty C E := by
  obtain ⟨U, hU⟩ := h
  refine ⟨1, 2 * (U + 1), Nat.one_pos, fun Q _hQ => ⟨Q, fun k hk => ?_⟩⟩
  have hn := two_pow_ge_succ k
  have hn2 := two_pow_ge_succ (2 ^ k)
  have hb : 0 < sqRec E 1 k := sqRec_pos hE Nat.one_pos k
  have hu : 0 < (U + 1) ^ (2 ^ k) := Nat.pow_pos (Nat.succ_pos U)
  rw [concv_eq_amp C 1, concv_eq_amp E (2 * (U + 1)), Nat.one_pow, Nat.one_mul, Nat.mul_pow]
  have h1 : sqRec C 1 k ≤ sqRec E 1 k * (U + 1) ^ (2 ^ k) :=
    Nat.le_trans (hU k) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ U) _))
  have h2 : Q * (sqRec E 1 k * (U + 1) ^ (2 ^ k)) < 2 ^ (2 ^ k) * (sqRec E 1 k * (U + 1) ^ (2 ^ k)) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hb hu)
  have h3 : Q * sqRec C 1 k ≤ Q * (sqRec E 1 k * (U + 1) ^ (2 ^ k)) := Nat.mul_le_mul_left _ h1
  have e : 2 ^ (2 ^ k) * (sqRec E 1 k * (U + 1) ^ (2 ^ k)) =
      2 ^ (2 ^ k) * (U + 1) ^ (2 ^ k) * sqRec E 1 k := by ac_rfl
  omega

theorem region_ampBounded {C E : Nat → Nat} (hE : ∀ k, 0 < E k) (h : RegionNonempty C E) :
    AmpBounded C E := by
  obtain ⟨P, F, hP, hz⟩ := h
  obtain ⟨K, hK⟩ := hz 1 Nat.one_pos
  refine ⟨F + (hsum (sqRec C 1) K + 1), fun k => ?_⟩
  have hb : 1 ≤ sqRec E 1 k := sqRec_pos hE Nat.one_pos k
  have hn : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  rcases Nat.lt_or_ge k K with hk | hk
  · have h1 := le_hsum (sqRec C 1) hk
    have h2 : hsum (sqRec C 1) K + 1 ≤ (hsum (sqRec C 1) K + 1) ^ (2 ^ k) := Nat.le_self_pow hn _
    have h3 : (hsum (sqRec C 1) K + 1) ^ (2 ^ k) ≤ (F + (hsum (sqRec C 1) K + 1)) ^ (2 ^ k) :=
      Nat.pow_le_pow_left (by omega) _
    have h4 : (F + (hsum (sqRec C 1) K + 1)) ^ (2 ^ k) ≤
        sqRec E 1 k * (F + (hsum (sqRec C 1) K + 1)) ^ (2 ^ k) := Nat.le_mul_of_pos_left _ hb
    omega
  · have h1 := hK k hk
    rw [Nat.one_mul, concv_eq_amp C P, concv_eq_amp E F] at h1
    have hp : 1 ≤ P ^ (2 ^ k) := Nat.pow_pos hP
    have h2 : sqRec C 1 k ≤ P ^ (2 ^ k) * sqRec C 1 k := Nat.le_mul_of_pos_left _ hp
    have h3 : F ^ (2 ^ k) * sqRec E 1 k ≤ sqRec E 1 k * (F + (hsum (sqRec C 1) K + 1)) ^ (2 ^ k) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    omega

/-- Exact criterion (Q3): for positive denominators, a positive physical rate with `p_k -> 0`
exists iff `A_k <= U^(2^k)` for some `U`. -/
theorem threshold_region_iff {C E : Nat → Nat} (hE : ∀ k, 0 < E k) :
    RegionNonempty C E ↔ AmpBounded C E :=
  ⟨region_ampBounded hE, ampBounded_region hE⟩

/-- Positive denominators cannot be dropped: with `C = E = 0` the amplification is bounded but no
rate tends to zero (every denominator after level 0 vanishes). -/
theorem threshold_region_needs_pos_den :
    AmpBounded (fun _ => 0) (fun _ => 0) ∧ ¬ RegionNonempty (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨1, fun k => ?_⟩, ?_⟩
  · cases k with
    | zero => exact Nat.le_refl _
    | succ k => rw [sqRec_succ, Nat.zero_mul]; exact Nat.zero_le _
  · rintro ⟨P, F, _, hz⟩
    obtain ⟨K, hK⟩ := hz 1 Nat.one_pos
    have h := hK (K + 1) (by omega)
    rw [sqRec_succ (fun _ => 0) F, Nat.zero_mul] at h
    omega

/-- Empty region: when `AmpBounded` fails, no positive `p_0` has `p_k -> 0`, and conversely. -/
theorem region_empty_iff {C E : Nat → Nat} (hE : ∀ k, 0 < E k) :
    (∀ P F : Nat, 0 < P → ¬ TendsToZero (sqRec C P) (sqRec E F)) ↔ ¬ AmpBounded C E := by
  constructor
  · intro h hb
    obtain ⟨P, F, hP, hz⟩ := (threshold_region_iff hE).mpr hb
    exact h P F hP hz
  · intro hb P F hP hz
    exact hb ((threshold_region_iff hE).mp ⟨P, F, hP, hz⟩)

/-- Level-bounded overhead with a rational bound `c_k <= D = Dn / Dd` (`Dd * C k <= Dn * E k`),
`m = max Dn Dd` (so `max D 1 = m / Dd`): `A_k * max D 1 <= (max D 1)^(2^k)`, cross-multiplied as
`A_k m Dd^(2^k) <= m^(2^k) Dd`. -/
theorem amp_le_of_bounded {C E : Nat → Nat} {Dn Dd : Nat} (hd : 0 < Dd)
    (hC : ∀ k, Dd * C k ≤ Dn * E k) (k : Nat) :
    sqRec C 1 k * max Dn Dd * Dd ^ (2 ^ k) ≤ sqRec E 1 k * (max Dn Dd) ^ (2 ^ k) * Dd := by
  induction k with
  | zero =>
    show 1 * max Dn Dd * Dd ^ (2 ^ 0) ≤ 1 * (max Dn Dd) ^ (2 ^ 0) * Dd
    rw [Nat.pow_zero, Nat.pow_one, Nat.pow_one]; exact Nat.le_refl _
  | succ k ih =>
    have hc : Dd * C k ≤ max Dn Dd * E k :=
      Nat.le_trans (hC k) (Nat.mul_le_mul_right _ (Nat.le_max_left Dn Dd))
    show C k * (sqRec C 1 k) ^ 2 * max Dn Dd * Dd ^ (2 ^ k * 2) ≤
      E k * (sqRec E 1 k) ^ 2 * (max Dn Dd) ^ (2 ^ k * 2) * Dd
    apply Nat.le_of_mul_le_mul_left _ hd
    calc Dd * (C k * (sqRec C 1 k) ^ 2 * max Dn Dd * Dd ^ (2 ^ k * 2))
        = (Dd * C k) * ((sqRec C 1 k) ^ 2 * max Dn Dd * Dd ^ (2 ^ k * 2)) := by ac_rfl
      _ ≤ (max Dn Dd * E k) * ((sqRec C 1 k) ^ 2 * max Dn Dd * Dd ^ (2 ^ k * 2)) :=
          Nat.mul_le_mul_right _ hc
      _ = E k * (sqRec C 1 k * max Dn Dd * Dd ^ (2 ^ k)) ^ 2 := by
          rw [Nat.pow_mul Dd (2 ^ k) 2, Nat.mul_pow, Nat.mul_pow, Nat.pow_two (max Dn Dd)]; ac_rfl
      _ ≤ E k * (sqRec E 1 k * (max Dn Dd) ^ (2 ^ k) * Dd) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih 2)
      _ = Dd * (E k * (sqRec E 1 k) ^ 2 * (max Dn Dd) ^ (2 ^ k * 2) * Dd) := by
          rw [Nat.pow_mul (max Dn Dd) (2 ^ k) 2, Nat.mul_pow, Nat.mul_pow, Nat.pow_two Dd]; ac_rfl

/-- A rational level bound `c_k <= Dn / Dd` keeps the criterion. -/
theorem ampBounded_of_bounded {C E : Nat → Nat} {Dn Dd : Nat} (hd : 0 < Dd)
    (hC : ∀ k, Dd * C k ≤ Dn * E k) : AmpBounded C E := by
  refine ⟨max Dn Dd, fun k => ?_⟩
  have ha := amp_le_of_bounded hd hC k
  have hpd : 0 < Dd ^ (2 ^ k) := Nat.pow_pos hd
  have hm : 0 < max Dn Dd := Nat.lt_of_lt_of_le hd (Nat.le_max_right Dn Dd)
  have h1 : Dd ≤ max Dn Dd * Dd ^ (2 ^ k) :=
    Nat.le_trans (Nat.le_max_right Dn Dd) (Nat.le_mul_of_pos_right _ hpd)
  have h2 : (max Dn Dd * Dd ^ (2 ^ k)) * sqRec C 1 k ≤
      (max Dn Dd * Dd ^ (2 ^ k)) * (sqRec E 1 k * (max Dn Dd) ^ (2 ^ k)) := by
    calc (max Dn Dd * Dd ^ (2 ^ k)) * sqRec C 1 k = sqRec C 1 k * max Dn Dd * Dd ^ (2 ^ k) := by
          ac_rfl
      _ ≤ sqRec E 1 k * (max Dn Dd) ^ (2 ^ k) * Dd := ha
      _ ≤ sqRec E 1 k * (max Dn Dd) ^ (2 ^ k) * (max Dn Dd * Dd ^ (2 ^ k)) :=
          Nat.mul_le_mul_left _ h1
      _ = (max Dn Dd * Dd ^ (2 ^ k)) * (sqRec E 1 k * (max Dn Dd) ^ (2 ^ k)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos hm hpd)

/-- Level-bounded overhead `c_k <= D = Dn / Dd` (rational) and physical rate below
`1 / max D 1`, i.e. `max Dn Dd * P < Dd * F`: the error tends to zero (legacy threshold). -/
theorem bounded_overhead_tendsToZero {C E : Nat → Nat} (hE : ∀ k, 0 < E k) {Dn Dd : Nat}
    (hC : ∀ k, Dd * C k ≤ Dn * E k) {P F : Nat} (hth : max Dn Dd * P < Dd * F) :
    TendsToZero (sqRec C P) (sqRec E F) := by
  have hd : 0 < Dd := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hth; omega)
  intro Q _hQ
  refine ⟨Q * (max Dn Dd * P) + 1, fun k hk => ?_⟩
  have hn := two_pow_ge_succ k
  have hb : 0 < sqRec E 1 k := sqRec_pos hE Nat.one_pos k
  have hpd : 0 < Dd ^ (2 ^ k) := Nat.pow_pos hd
  have hm : 0 < max Dn Dd := Nat.lt_of_lt_of_le hd (Nat.le_max_right Dn Dd)
  have g := pow_gap_eventually (X := Q) hth (by omega) (by omega : Q * (max Dn Dd * P) < 2 ^ k)
  have ha := amp_le_of_bounded hd hC k
  rw [concv_eq_amp C P, concv_eq_amp E F]
  have h1 : (Q * (P ^ (2 ^ k) * sqRec C 1 k)) * (max Dn Dd * Dd ^ (2 ^ k)) ≤
      (sqRec E 1 k * Dd) * (Q * (max Dn Dd * P) ^ (2 ^ k)) := by
    calc (Q * (P ^ (2 ^ k) * sqRec C 1 k)) * (max Dn Dd * Dd ^ (2 ^ k))
        = Q * P ^ (2 ^ k) * (sqRec C 1 k * max Dn Dd * Dd ^ (2 ^ k)) := by ac_rfl
      _ ≤ Q * P ^ (2 ^ k) * (sqRec E 1 k * (max Dn Dd) ^ (2 ^ k) * Dd) :=
          Nat.mul_le_mul_left _ ha
      _ = (sqRec E 1 k * Dd) * (Q * (max Dn Dd * P) ^ (2 ^ k)) := by rw [Nat.mul_pow]; ac_rfl
  have h2 : (sqRec E 1 k * Dd) * (Q * (max Dn Dd * P) ^ (2 ^ k)) <
      (sqRec E 1 k * Dd) * (Dd * F) ^ (2 ^ k) :=
    Nat.mul_lt_mul_of_pos_left g (Nat.mul_pos hb hd)
  have h3 : (sqRec E 1 k * Dd) * (Dd * F) ^ (2 ^ k) ≤
      (F ^ (2 ^ k) * sqRec E 1 k) * (max Dn Dd * Dd ^ (2 ^ k)) := by
    calc (sqRec E 1 k * Dd) * (Dd * F) ^ (2 ^ k)
        = (F ^ (2 ^ k) * sqRec E 1 k) * (Dd * Dd ^ (2 ^ k)) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (F ^ (2 ^ k) * sqRec E 1 k) * (max Dn Dd * Dd ^ (2 ^ k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_max_right Dn Dd))
  have h4 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 h2) h3
  rw [Nat.mul_comm _ (max Dn Dd * Dd ^ (2 ^ k)), Nat.mul_comm _ (max Dn Dd * Dd ^ (2 ^ k))] at h4
  exact lt_of_mul_lt_mul_left_nat h4

/-- The reviewer's instance `c_k = 3/2`, `p_0 = 3/5`: the legacy threshold `max (3/2) 1 * 3/5 < 1`
holds, no natural bound would give it, and the rational form does. -/
theorem bounded_overhead_rational_instance :
    TendsToZero (sqRec (fun _ => 3) 3) (sqRec (fun _ => 2) 5) :=
  bounded_overhead_tendsToZero (Dn := 3) (Dd := 2) (fun _ => by decide) (fun _ => by decide)
    (by decide)

/-- Geometric overhead `c_k <= A B^(k+1)`: `A_k (A B^(k+2)) <= (A B^2)^(2^k)`, cross-multiplied. -/
theorem amp_le_of_geom {C E : Nat → Nat} {A B : Nat} (hC : ∀ k, C k ≤ A * B ^ (k + 1) * E k)
    (k : Nat) : sqRec C 1 k * (A * B ^ (k + 2)) ≤ sqRec E 1 k * (A * B ^ 2) ^ (2 ^ k) := by
  induction k with
  | zero =>
    show 1 * (A * B ^ (0 + 2)) ≤ 1 * (A * B ^ 2) ^ (2 ^ 0); rw [Nat.pow_zero, Nat.pow_one]
    exact Nat.le_refl _
  | succ k ih =>
    show C k * (sqRec C 1 k) ^ 2 * (A * B ^ (k + 1 + 2)) ≤
      E k * (sqRec E 1 k) ^ 2 * (A * B ^ 2) ^ (2 ^ k * 2)
    have e1 : B ^ (k + 1 + 2) = B ^ (k + 1) * B * B := by
      rw [Nat.pow_add, Nat.pow_two, Nat.mul_assoc]
    have e2 : B ^ (k + 2) = B ^ (k + 1) * B := by rw [← Nat.pow_succ]
    calc C k * (sqRec C 1 k) ^ 2 * (A * B ^ (k + 1 + 2))
        ≤ (A * B ^ (k + 1) * E k) * (sqRec C 1 k) ^ 2 * (A * B ^ (k + 1 + 2)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hC k))
      _ = E k * (sqRec C 1 k * (A * B ^ (k + 2))) ^ 2 := by
          rw [e1, e2, Nat.pow_two, Nat.pow_two]; ac_rfl
      _ ≤ E k * (sqRec E 1 k * (A * B ^ 2) ^ (2 ^ k)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih 2)
      _ = E k * (sqRec E 1 k) ^ 2 * (A * B ^ 2) ^ (2 ^ k * 2) := by
          rw [Nat.mul_pow, Nat.pow_mul]; ac_rfl

/-- Geometric growth of the overhead keeps the criterion: `c_k <= A B^(k+1)` gives
`AmpBounded` (no size hypothesis on `A`, `B`). -/
theorem ampBounded_of_geom {C E : Nat → Nat} {A B : Nat} (hC : ∀ k, C k ≤ A * B ^ (k + 1) * E k) :
    AmpBounded C E := by
  have hC' : ∀ k, C k ≤ max A 1 * (max B 1) ^ (k + 1) * E k := fun k =>
    Nat.le_trans (hC k) (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_max_left A 1)
      (Nat.pow_le_pow_left (Nat.le_max_left B 1) _)))
  refine ⟨max A 1 * (max B 1) ^ 2, fun k => ?_⟩
  have h := amp_le_of_geom hC' k
  have h1 : 1 ≤ max A 1 * (max B 1) ^ (k + 2) :=
    Nat.mul_pos (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right A 1))
      (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right B 1)))
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ h1) h

theorem sq_le_two_pow_aux (j : Nat) : (j + 4) ^ 2 ≤ 2 ^ (j + 4) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h : (j + 1 + 4) ^ 2 ≤ 2 * (j + 4) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; simp only [Nat.mul_add, Nat.add_mul]; omega
    have e : 2 ^ (j + 1 + 4) = 2 * 2 ^ (j + 4) := by
      rw [show j + 1 + 4 = (j + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega

theorem sq_succ_le_two_pow : ∀ k : Nat, (k + 1) ^ 2 ≤ 2 ^ (k + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
    have h1 := sq_le_two_pow_aux k
    have h2 : 2 ^ (k + 4) ≤ 2 ^ (k + 3 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have e : k + 3 + 1 = k + 4 := by omega
    rw [e]; omega

/-- Example: the polynomial overhead `c_k = (k+1)^2` keeps the criterion. -/
theorem ampBounded_poly : AmpBounded (fun k => (k + 1) ^ 2) (fun _ => 1) :=
  ampBounded_of_geom (A := 2) (B := 2) (fun k => by
    have h := sq_succ_le_two_pow k
    have e : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    show (k + 1) ^ 2 ≤ 2 * 2 ^ (k + 1) * 1
    omega)

/-- Exponent of `b` in the lower bound for `A_k` under `c_k >= a b^(2^k)`:
`e_0 = 0`, `e_{k+1} = 2 e_k + 2^k`. -/
def dexpExp : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * dexpExp k + 2 ^ k

theorem dexpExp_two_mul (k : Nat) : dexpExp k + dexpExp k = k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (2 * dexpExp k + 2 ^ k) + (2 * dexpExp k + 2 ^ k) = (k + 1) * 2 ^ (k + 1)
    rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, ← ih]
    omega

/-- Lower bound under a double-exponential overhead `c_k >= (1 / ad) b^(2^k)`, `b = bn / bd`:
`A_k >= b^(e_k) / ad^(2^k - 1)`, cross-multiplied. -/
theorem dexp_lower {C E : Nat → Nat} {ad bn bd : Nat} (had : 0 < ad)
    (hge : ∀ k, bn ^ (2 ^ k) * E k ≤ C k * ad * bd ^ (2 ^ k)) (k : Nat) :
    ad * sqRec E 1 k * bn ^ (dexpExp k) ≤ sqRec C 1 k * ad ^ (2 ^ k) * bd ^ (dexpExp k) := by
  induction k with
  | zero =>
    show ad * 1 * bn ^ 0 ≤ 1 * ad ^ (2 ^ 0) * bd ^ 0
    rw [Nat.pow_zero, Nat.pow_zero, Nat.pow_zero, Nat.pow_one]; omega
  | succ k ih =>
    show ad * (E k * (sqRec E 1 k) ^ 2) * bn ^ (2 * dexpExp k + 2 ^ k) ≤
      C k * (sqRec C 1 k) ^ 2 * ad ^ (2 ^ k * 2) * bd ^ (2 * dexpExp k + 2 ^ k)
    apply Nat.le_of_mul_le_mul_left _ had
    have e1 : ad * (ad * (E k * (sqRec E 1 k) ^ 2) * bn ^ (2 * dexpExp k + 2 ^ k)) =
        (bn ^ (2 ^ k) * E k) * (ad * sqRec E 1 k * bn ^ (dexpExp k)) ^ 2 := by
      rw [Nat.pow_add, Nat.mul_comm 2 (dexpExp k), Nat.pow_mul, Nat.pow_two, Nat.pow_two,
        Nat.pow_two]; ac_rfl
    have e2 : ad * (C k * (sqRec C 1 k) ^ 2 * ad ^ (2 ^ k * 2) * bd ^ (2 * dexpExp k + 2 ^ k)) =
        (C k * ad * bd ^ (2 ^ k)) * (sqRec C 1 k * ad ^ (2 ^ k) * bd ^ (dexpExp k)) ^ 2 := by
      rw [Nat.pow_add, Nat.mul_comm 2 (dexpExp k), Nat.pow_mul, Nat.pow_mul, Nat.pow_two,
        Nat.pow_two, Nat.pow_two, Nat.pow_two]; ac_rfl
    rw [e1, e2]
    exact Nat.mul_le_mul (hge k) (Nat.pow_le_pow_left ih 2)

/-- Self-limitation (Q3): an overhead `c_k >= a b^(2^k)` with `a = an / ad > 0` and
`b = bn / bd > 1` violates the criterion. -/
theorem dexp_not_ampBounded {C E : Nat → Nat} (hE : ∀ k, 0 < E k) {an ad bn bd : Nat}
    (han : 1 ≤ an) (hb : bd < bn)
    (hge : ∀ k, an * bn ^ (2 ^ k) * E k ≤ C k * ad * bd ^ (2 ^ k)) : ¬ AmpBounded C E := by
  have hge' : ∀ k, bn ^ (2 ^ k) * E k ≤ C k * ad * bd ^ (2 ^ k) := fun k =>
    Nat.le_trans (by rw [Nat.mul_assoc an]; exact Nat.le_mul_of_pos_left _ han) (hge k)
  have had : 0 < ad := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    have h := hge' 0
    rw [h0, Nat.mul_zero, Nat.zero_mul] at h
    have : 0 < bn ^ (2 ^ 0) * E 0 := Nat.mul_pos (Nat.pow_pos (by omega)) (hE 0)
    omega
  rintro ⟨U, hU⟩
  -- choose k with (U ad)^2 bd^k < bn^k
  have g := pow_gap_eventually (X := (U * ad) ^ 2) (n := (U * ad) ^ 2 * bd + 1) hb (by omega)
    (by omega)
  generalize hk : (U * ad) ^ 2 * bd + 1 = k at g
  have hL := dexp_lower had hge' k
  have hb0 : 0 < sqRec E 1 k := sqRec_pos hE Nat.one_pos k
  have h1 : ad * sqRec E 1 k * bn ^ (dexpExp k) ≤
      sqRec E 1 k * U ^ (2 ^ k) * ad ^ (2 ^ k) * bd ^ (dexpExp k) :=
    Nat.le_trans hL (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hU k)))
  have h2 : sqRec E 1 k * (ad * bn ^ (dexpExp k)) ≤
      sqRec E 1 k * ((U * ad) ^ (2 ^ k) * bd ^ (dexpExp k)) := by
    have e1 : sqRec E 1 k * (ad * bn ^ (dexpExp k)) = ad * sqRec E 1 k * bn ^ (dexpExp k) := by
      ac_rfl
    have e2 : sqRec E 1 k * ((U * ad) ^ (2 ^ k) * bd ^ (dexpExp k)) =
        sqRec E 1 k * U ^ (2 ^ k) * ad ^ (2 ^ k) * bd ^ (dexpExp k) := by
      rw [Nat.mul_pow]; ac_rfl
    rw [e1, e2]; exact h1
  have h3 := Nat.le_of_mul_le_mul_left h2 hb0
  have h4 := Nat.mul_le_mul h3 h3
  have ee := dexpExp_two_mul k
  have e3 : ad * bn ^ (dexpExp k) * (ad * bn ^ (dexpExp k)) = ad * ad * (bn ^ k) ^ (2 ^ k) := by
    rw [← Nat.pow_mul, ← ee, Nat.pow_add]; ac_rfl
  have e4 : (U * ad) ^ (2 ^ k) * bd ^ (dexpExp k) * ((U * ad) ^ (2 ^ k) * bd ^ (dexpExp k)) =
      ((U * ad) ^ 2 * bd ^ k) ^ (2 ^ k) := by
    rw [Nat.mul_pow ((U * ad) ^ 2) (bd ^ k) (2 ^ k), ← Nat.pow_mul (U * ad) 2 (2 ^ k),
      ← Nat.pow_mul bd k (2 ^ k), ← ee, Nat.two_mul, Nat.pow_add, Nat.pow_add]
    ac_rfl
  rw [e3, e4] at h4
  have h5 : (bn ^ k) ^ (2 ^ k) ≤ ad * ad * (bn ^ k) ^ (2 ^ k) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos had had)
  have h6 : bn ^ k ≤ (U * ad) ^ 2 * bd ^ k :=
    (Nat.pow_le_pow_iff_left (Nat.ne_of_gt (Nat.pow_pos (by omega)))).mp (Nat.le_trans h5 h4)
  omega

/-- No positive physical rate lies below threshold under a double-exponential overhead. -/
theorem dexp_region_empty {C E : Nat → Nat} (hE : ∀ k, 0 < E k) {an ad bn bd : Nat}
    (han : 1 ≤ an) (hb : bd < bn)
    (hge : ∀ k, an * bn ^ (2 ^ k) * E k ≤ C k * ad * bd ^ (2 ^ k)) (P F : Nat) (hP : 0 < P) :
    ¬ TendsToZero (sqRec C P) (sqRec E F) :=
  (region_empty_iff hE).mpr (dexp_not_ampBounded hE han hb hge) P F hP

/-- Positive denominators cannot be dropped from `dexp_not_ampBounded`: `C = E = 0` satisfies the
double-exponential hypothesis with `a = 1`, `b = 2` and still has a bounded amplification. -/
theorem dexp_needs_pos_den :
    (∀ k, 1 * 2 ^ (2 ^ k) * (fun _ => 0) k ≤ (fun _ => 0) k * 1 * 1 ^ (2 ^ k)) ∧
      AmpBounded (fun _ => 0) (fun _ => 0) :=
  ⟨fun k => by show 1 * 2 ^ (2 ^ k) * 0 ≤ 0 * 1 * 1 ^ (2 ^ k); rw [Nat.mul_zero]; exact Nat.zero_le _,
    threshold_region_needs_pos_den.1⟩

/-! ## 2.5 Viability needs every requirement -/

/-- A tight error profile `p_{k+1} >= c_k p_k^2` (`p_k = x k / y k`, cross-multiplied) stays above
the recurrence started from `p_0`. -/
theorem level_error_ge {C E : Nat → Nat} (x y : Nat → Nat) (hy : ∀ k, 0 < y k)
    (hrec : ∀ k, C k * (x k) ^ 2 * y (k + 1) ≤ x (k + 1) * (E k * (y k) ^ 2)) (k : Nat) :
    sqRec C (x 0) k * y k ≤ x k * sqRec E (y 0) k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    show C k * (sqRec C (x 0) k) ^ 2 * y (k + 1) ≤ x (k + 1) * (E k * (sqRec E (y 0) k) ^ 2)
    have hy2 : 0 < (y k) ^ 2 := Nat.pow_pos (hy k)
    apply Nat.le_of_mul_le_mul_left _ hy2
    have h1 := Nat.pow_le_pow_left ih 2
    calc (y k) ^ 2 * (C k * (sqRec C (x 0) k) ^ 2 * y (k + 1))
        = C k * y (k + 1) * (sqRec C (x 0) k * y k) ^ 2 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ C k * y (k + 1) * (x k * sqRec E (y 0) k) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (C k * (x k) ^ 2 * y (k + 1)) * (sqRec E (y 0) k) ^ 2 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (x (k + 1) * (E k * (y k) ^ 2)) * (sqRec E (y 0) k) ^ 2 := Nat.mul_le_mul_right _ (hrec k)
      _ = (y k) ^ 2 * (x (k + 1) * (E k * (sqRec E (y 0) k) ^ 2)) := by ac_rfl

/-- An error profile obeying `p_{k+1} <= c_k p_k^2` stays below the recurrence from `p_0`. -/
theorem level_error_le {C E : Nat → Nat} (x y : Nat → Nat) (hy : ∀ k, 0 < y k)
    (hrec : ∀ k, x (k + 1) * (E k * (y k) ^ 2) ≤ C k * (x k) ^ 2 * y (k + 1)) (k : Nat) :
    x k * sqRec E (y 0) k ≤ sqRec C (x 0) k * y k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    show x (k + 1) * (E k * (sqRec E (y 0) k) ^ 2) ≤ C k * (sqRec C (x 0) k) ^ 2 * y (k + 1)
    have hy2 : 0 < (y k) ^ 2 := Nat.pow_pos (hy k)
    apply Nat.le_of_mul_le_mul_left _ hy2
    have h1 := Nat.pow_le_pow_left ih 2
    calc (y k) ^ 2 * (x (k + 1) * (E k * (sqRec E (y 0) k) ^ 2))
        = (x (k + 1) * (E k * (y k) ^ 2)) * (sqRec E (y 0) k) ^ 2 := by ac_rfl
      _ ≤ (C k * (x k) ^ 2 * y (k + 1)) * (sqRec E (y 0) k) ^ 2 := Nat.mul_le_mul_right _ (hrec k)
      _ = C k * y (k + 1) * (x k * sqRec E (y 0) k) ^ 2 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ C k * y (k + 1) * (sqRec C (x 0) k * y k) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (y k) ^ 2 * (C k * (sqRec C (x 0) k) ^ 2 * y (k + 1)) := by rw [Nat.mul_pow]; ac_rfl

/-- Q5, the model: for positive overhead denominators, "backlog bounded and some positive physical
rate has `p_k -> 0`" holds exactly when the supply drift condition `H L D <= R (H - G) K` holds
and the overhead criterion holds. The drift condition reads as `r >= lambda / ((1 - g) kappa)`
only under `g < 1` and `kappa > 0` (`G < H`, `K > 0`), which are not assumed here. -/
theorem model_viable_iff {C E : Nat → Nat} (hE : ∀ k, 0 < E k) (L G H K R D Q : Int) :
    (Bounded (rateDrift (D * L) G H (K * R)) Q ∧ RegionNonempty C E) ↔
      (H * L * D ≤ R * ((H - G) * K) ∧ AmpBounded C E) := by
  rw [supply_bounded_iff, threshold_region_iff hE]

/-- No fresh supply and `lambda > 0`: not viable (the backlog is unbounded). -/
theorem not_viable_without_supply {L H D : Int} (hD : 0 < D) (hH : 0 < H) (hL : 0 < L)
    (G K Q : Int) : ¬ Bounded (rateDrift (D * L) G H (K * 0)) Q := by
  rw [supply_bounded_iff, Int.zero_mul]
  have := Int.mul_pos (Int.mul_pos hH hL) hD
  omega

/-- Unit-gain repair (`g >= 1`): not viable for any nonnegative repair rate `kappa r`. -/
theorem not_viable_unit_gain {L G H D : Int} (hD : 0 < D) (hH : 0 < H) (hL : 0 < L) (hG : H ≤ G)
    (K R Q : Int) (hkr : 0 ≤ K * R) : ¬ Bounded (rateDrift (D * L) G H (K * R)) Q :=
  no_bounded_backlog_if_unit_gain hH (Int.mul_pos hD hL) hG _ hkr Q

/-- A tight error profile under a double-exponential overhead does not tend to zero. -/
theorem not_viable_dexp_profile {C E : Nat → Nat} (hE : ∀ k, 0 < E k) {an ad bn bd : Nat}
    (han : 1 ≤ an) (hb : bd < bn)
    (hge : ∀ k, an * bn ^ (2 ^ k) * E k ≤ C k * ad * bd ^ (2 ^ k))
    (x y : Nat → Nat) (hy : ∀ k, 0 < y k) (hx0 : 0 < x 0)
    (hrec : ∀ k, C k * (x k) ^ 2 * y (k + 1) ≤ x (k + 1) * (E k * (y k) ^ 2)) :
    ¬ TendsToZero x y := by
  intro hz
  apply dexp_region_empty hE han hb hge (x 0) (y 0) hx0
  intro Q hQ
  obtain ⟨K, hK⟩ := hz Q hQ
  refine ⟨K, fun k hk => ?_⟩
  have h1 := hK k hk
  have h2 := level_error_ge x y hy hrec k
  have hM : 0 < sqRec E (y 0) k := sqRec_pos hE (hy 0) k
  have h3 : y k * (Q * sqRec C (x 0) k) ≤ Q * x k * sqRec E (y 0) k := by
    have e : y k * (Q * sqRec C (x 0) k) = Q * (sqRec C (x 0) k * y k) := by ac_rfl
    rw [e, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
  have h4 : Q * x k * sqRec E (y 0) k < y k * sqRec E (y 0) k :=
    Nat.mul_lt_mul_of_pos_right h1 hM
  exact lt_of_mul_lt_mul_left_nat (Nat.lt_of_le_of_lt h3 h4)

/-- Q5, positive half: supply drift condition `H L Dq <= R (H - G) K` (drift form: no `q0 >= 0`,
`g < 1` or `kappa > 0` is needed), rational level bound `c_k <= D = Dn / Dd`, physical rate below
`1 / max D 1`, and an error profile obeying `p_{k+1} <= c_k p_k^2` whenever the backlog is bounded
(a hypothesis about the noise): the backlog is bounded and the profile tends to zero. -/
theorem conditional_viability {C E : Nat → Nat} (hE : ∀ k, 0 < E k) {Dn Dd : Nat}
    (hC : ∀ k, Dd * C k ≤ Dn * E k) (L G H K R Dq Q : Int)
    (hsupply : H * L * Dq ≤ R * ((H - G) * K))
    (x y : Nat → Nat) (hy : ∀ k, 0 < y k)
    (hrec : Bounded (rateDrift (Dq * L) G H (K * R)) Q →
      ∀ k, x (k + 1) * (E k * (y k) ^ 2) ≤ C k * (x k) ^ 2 * y (k + 1))
    (hth : max Dn Dd * x 0 < Dd * y 0) :
    Bounded (rateDrift (Dq * L) G H (K * R)) Q ∧ TendsToZero x y := by
  have hbb := (supply_bounded_iff L G H K R Dq Q).mpr hsupply
  refine ⟨hbb, fun Q' hQ' => ?_⟩
  obtain ⟨K', hK'⟩ := bounded_overhead_tendsToZero hE hC hth Q' hQ'
  refine ⟨K', fun k hk => ?_⟩
  have h1 := hK' k hk
  have h2 := level_error_le x y hy (hrec hbb) k
  have hM : 0 < sqRec E (y 0) k := sqRec_pos hE (hy 0) k
  have h3 : sqRec E (y 0) k * (Q' * x k) ≤ Q' * sqRec C (x 0) k * y k := by
    have e : sqRec E (y 0) k * (Q' * x k) = Q' * (x k * sqRec E (y 0) k) := by ac_rfl
    rw [e, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
  have h4 : Q' * sqRec C (x 0) k * y k < sqRec E (y 0) k * y k :=
    Nat.mul_lt_mul_of_pos_right h1 (hy k)
  exact lt_of_mul_lt_mul_left_nat (Nat.lt_of_le_of_lt h3 h4)

/-- The hypotheses of `conditional_viability` are jointly satisfiable (declared toy numbers, not
a device): `lambda = 1`, `g = 1/2`, `kappa = 1`, `r = 2`, constant overhead `c = 4`,
`p_0 = 1/10` following the recurrence exactly. -/
theorem conditional_viability_instance :
    Bounded (rateDrift (1 * 1) 1 2 (1 * 2)) 0 ∧
      TendsToZero (sqRec (fun _ => 4) 1) (sqRec (fun _ => 1) 10) :=
  conditional_viability (C := fun _ => 4) (E := fun _ => 1) (Dn := 4) (Dd := 1)
    (fun _ => Nat.one_pos)
    (fun _ => Nat.le_refl _) 1 1 2 1 2 1 0 (by decide) _ _
    (fun k => sqRec_pos (fun _ => Nat.one_pos) (by decide) k)
    (fun _ k => Nat.le_of_eq (by
      show 4 * (sqRec (fun _ => 4) 1 k) ^ 2 * (1 * (sqRec (fun _ => 1) 10 k) ^ 2) =
        4 * (sqRec (fun _ => 4) 1 k) ^ 2 * (1 * (sqRec (fun _ => 1) 10 k) ^ 2)
      rfl))
    (by decide)

end OmegaCodex.Computation.FaultToleranceRecurrences
