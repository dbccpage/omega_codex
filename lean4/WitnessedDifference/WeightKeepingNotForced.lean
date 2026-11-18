/-!
# Finite bookkeeping does not force weight keeping under mixing (DER-12302, answers OWE-10300)

OWE-10300 asks why a readout should keep weight, up to one scale, under the two-sector mixing
`M (a, b) = (a + b, a - b)`. This module checks that four bookkeeping requirements do not force
it: finite carriers, additivity over disjoint pieces, reversible recoding and normalisation.

* Finite carriers and reversible recoding: `M` is a bijection from the box
  `C n = {|a| ≤ n, |b| ≤ n}` onto `D n = {u ≡ v mod 2, |u + v| ≤ 2n, |u − v| ≤ 2n}` with the
  integer decoder `I (u, v) = ((u + v) / 2, (u − v) / 2)` (`encode_mem`, `decode_encode`,
  `decode_mem`, `encode_decode`). `M` is not onto the integer pairs (`mix_not_onto`), and
  `M (M s) = 2 s` (`mix_twice`), so no finite set holding a nonzero pair is closed under `M`
  (`no_finite_closed_set`).
* Additivity over disjoint pieces: `R1 (a, b) = |a| + |b|` adds over sign-compatible pieces
  (`r1_additive`) and is normalised (`r1_zero`, `r1_unit_left`, `r1_unit_right`).
* No common scale: there is no rational scale `p / q` with `q · R1 (M s) = p · R1 s` on `C 1`
  (`no_common_scale`): `(1, 0)` needs 2 and `(1, 1)` needs 1.

So weight keeping is a term of its own, not a consequence of these four. Core only, no imports,
axioms within `propext` and `Quot.sound`.
-/

namespace WitnessedDifference.WeightKeepingNotForced

abbrev State := Int × Int

/-- The mixing code. -/
def M (s : State) : State := (s.1 + s.2, s.1 - s.2)
/-- Its integer decoder on the output alphabet. -/
def I (t : State) : State := ((t.1 + t.2) / 2, (t.1 - t.2) / 2)

/-- Input alphabet at capacity `n`. -/
def InC (n : Int) (s : State) : Prop := -n ≤ s.1 ∧ s.1 ≤ n ∧ -n ≤ s.2 ∧ s.2 ≤ n
/-- Output alphabet at capacity `n`. -/
def InD (n : Int) (t : State) : Prop :=
  (t.1 - t.2) % 2 = 0 ∧ -(2 * n) ≤ t.1 + t.2 ∧ t.1 + t.2 ≤ 2 * n ∧
    -(2 * n) ≤ t.1 - t.2 ∧ t.1 - t.2 ≤ 2 * n

/-- The readout that counts marks: `|a| + |b|`. -/
def R1 (s : State) : Nat := s.1.natAbs + s.2.natAbs

theorem encode_mem (n : Int) (s : State) (h : InC n s) : InD n (M s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold InD M
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem decode_encode (s : State) : I (M s) = s := by
  obtain ⟨a, b⟩ := s
  unfold I M
  have e1 : (a + b + (a - b)) / 2 = a := by omega
  have e2 : (a + b - (a - b)) / 2 = b := by omega
  simp only [e1, e2]

theorem decode_mem (n : Int) (t : State) (h : InD n t) : InC n (I t) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  unfold InC I
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem encode_decode (n : Int) (t : State) (h : InD n t) : M (I t) = t := by
  obtain ⟨u, v⟩ := t
  obtain ⟨h0, _⟩ := h
  unfold M I
  have e1 : (u + v) / 2 + (u - v) / 2 = u := by omega
  have e2 : (u + v) / 2 - (u - v) / 2 = v := by omega
  simp only [e1, e2]

/-- **Reversible recoding.** `M` maps `C n` into `D n`, `I` maps `D n` into `C n`, and they are
inverse on these alphabets. -/
theorem bijection (n : Int) :
    (∀ s, InC n s → InD n (M s) ∧ I (M s) = s) ∧
    (∀ t, InD n t → InC n (I t) ∧ M (I t) = t) :=
  ⟨fun s h => ⟨encode_mem n s h, decode_encode s⟩,
   fun t h => ⟨decode_mem n t h, encode_decode n t h⟩⟩

theorem mix_not_onto : ¬ ∃ s : State, M s = (1, 0) := by
  intro ⟨⟨a, b⟩, h⟩
  unfold M at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  omega

theorem mix_twice (s : State) : M (M s) = (2 * s.1, 2 * s.2) := by
  obtain ⟨a, b⟩ := s
  unfold M
  have e1 : a + b + (a - b) = 2 * a := by omega
  have e2 : a + b - (a - b) = 2 * b := by omega
  simp only [e1, e2]

/-- Iterating twice doubles the first coordinate. -/
theorem iterate_first (s : State) (k : Nat) :
    (Nat.repeat (fun x => M (M x)) k s).1 = 2 ^ k * s.1 := by
  induction k with
  | zero => simp [Nat.repeat]
  | succ k ih =>
    simp only [Nat.repeat]
    rw [mix_twice]
    simp only
    rw [ih, Int.pow_succ, Int.mul_comm (2 ^ k) 2, Int.mul_assoc]

/-- **No finite closed alphabet.** A list closed under `M` holds no pair with nonzero first
coordinate: the first coordinates `2^k a` of `M^(2k) s` are unbounded. -/
theorem no_finite_closed_set (L : List State) (hclosed : ∀ x ∈ L, M x ∈ L) (s : State)
    (hs : s ∈ L) (ha : s.1 ≠ 0) : False := by
  -- every iterate stays in L
  have stay : ∀ k, Nat.repeat (fun x => M (M x)) k s ∈ L := by
    intro k
    induction k with
    | zero => exact hs
    | succ k ih => exact hclosed _ (hclosed _ ih)
  -- a bound on first coordinates in L
  let B : Nat := L.foldr (fun x acc => x.1.natAbs + acc) 0
  have bnd : ∀ x ∈ L, x.1.natAbs ≤ B := by
    intro x hx
    simp only [B]
    clear stay hs hclosed
    induction L with
    | nil => cases hx
    | cons y L ih =>
      simp only [List.foldr]
      rcases List.mem_cons.mp hx with h | h
      · subst h; omega
      · have := ih h; omega
  have hk := bnd _ (stay B)
  rw [iterate_first] at hk
  have hpow : B < 2 ^ B := Nat.lt_two_pow_self
  have hge : 2 ^ B ≤ (2 ^ B * s.1).natAbs := by
    rw [Int.natAbs_mul]
    have : 1 ≤ s.1.natAbs := by omega
    have e : (2 ^ B : Int).natAbs = 2 ^ B := by
      rw [Int.natAbs_pow]; rfl
    rw [e]
    exact Nat.le_mul_of_pos_right _ this
  omega

theorem r1_zero : R1 (0, 0) = 0 := rfl
theorem r1_unit_left : R1 (1, 0) = 1 := rfl
theorem r1_unit_right : R1 (0, 1) = 1 := rfl

theorem natAbs_add_compatible (x y : Int) (h : 0 ≤ x * y) :
    (x + y).natAbs = x.natAbs + y.natAbs := by
  rcases Int.lt_trichotomy x 0 with hx | hx | hx
  · rcases Int.lt_or_le 0 y with hy | hy
    · exact absurd h (Int.not_le.mpr (Int.mul_neg_of_neg_of_pos hx hy))
    · exact Int.natAbs_add_of_nonpos (Int.le_of_lt hx) hy
  · subst hx; simp
  · rcases Int.lt_or_le y 0 with hy | hy
    · exact absurd h (Int.not_le.mpr (Int.mul_neg_of_pos_of_neg hx hy))
    · exact Int.natAbs_add_of_nonneg (Int.le_of_lt hx) hy

/-- **Additivity over disjoint pieces.** `R1` adds over pieces whose columns carry no
opposite signs (so no marks cancel). -/
theorem r1_additive (x y : State) (h1 : 0 ≤ x.1 * y.1) (h2 : 0 ≤ x.2 * y.2) :
    R1 (x.1 + y.1, x.2 + y.2) = R1 x + R1 y := by
  unfold R1
  simp only
  rw [natAbs_add_compatible _ _ h1, natAbs_add_compatible _ _ h2]
  omega

theorem r1_table_10 : R1 (M (1, 0)) = 2 ∧ R1 (1, 0) = 1 := ⟨rfl, rfl⟩
theorem r1_table_11 : R1 (M (1, 1)) = 2 ∧ R1 (1, 1) = 2 := ⟨rfl, rfl⟩

/-- **No common scale.** No rational scale `p / q` (`q ≠ 0`) has
`q · R1 (M s) = p · R1 s` for every `s` in `C 1`. -/
theorem no_common_scale :
    ¬ ∃ p q : Int, q ≠ 0 ∧ ∀ s : State, InC 1 s →
      q * Int.ofNat (R1 (M s)) = p * Int.ofNat (R1 s) := by
  intro ⟨p, q, hq, h⟩
  have e1 := h (1, 0) (by unfold InC; exact ⟨by decide, by decide, by decide, by decide⟩)
  have e2 := h (1, 1) (by unfold InC; exact ⟨by decide, by decide, by decide, by decide⟩)
  rw [(r1_table_10).1, (r1_table_10).2] at e1
  rw [(r1_table_11).1, (r1_table_11).2] at e2
  simp only [Int.ofNat_eq_natCast, Int.cast_ofNat_Int] at e1 e2
  omega

/-- **OWE-10300, answered in the negative.** Finite carriers, reversible recoding, additivity over
disjoint pieces and normalisation hold for `R1`, and weight keeping fails. -/
theorem bookkeeping_does_not_force_keeping :
    (∀ n, (∀ s, InC n s → InD n (M s) ∧ I (M s) = s) ∧
      (∀ t, InD n t → InC n (I t) ∧ M (I t) = t)) ∧
    R1 (0, 0) = 0 ∧ R1 (1, 0) = 1 ∧ R1 (0, 1) = 1 ∧
    (∀ x y : State, 0 ≤ x.1 * y.1 → 0 ≤ x.2 * y.2 → R1 (x.1 + y.1, x.2 + y.2) = R1 x + R1 y) ∧
    ¬ ∃ p q : Int, q ≠ 0 ∧ ∀ s : State, InC 1 s →
      q * Int.ofNat (R1 (M s)) = p * Int.ofNat (R1 s) :=
  ⟨bijection, r1_zero, r1_unit_left, r1_unit_right, r1_additive, no_common_scale⟩

end WitnessedDifference.WeightKeepingNotForced
