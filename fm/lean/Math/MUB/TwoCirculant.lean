import Tfqm.SzollosiLaurentPairing

/-!
Laurent exponents for M = [ A B ; B* -A* ], with six independent unit
phases and circ(a)[i,j] = a[(j-i) mod 3]. For a balanced sign charge
the three right columns have negative sign and the three left columns
positive sign. Transposition preserves this split. The theorem matches
their exponent multisets, so evaluation at any six unit phases cancels.
-/
namespace MUB.TwoCirculant

open MUB.SzollosiLaurentPairing

/-- Evaluate the archived signed Laurent exponents on M or its transpose. -/
def word (mask : Fin 64) (transpose : Bool) (col : Fin 6) : List Int :=
  (List.finRange 6).map fun symbol =>
    if transpose then
      ((List.finRange 6).map fun row => maskSign mask row * entryExponent col row symbol).sum
    else columnExponent mask col symbol

def left (mask : Fin 64) (t : Bool) := ([0,1,2] : List (Fin 6)).map (word mask t)
def right (mask : Fin 64) (t : Bool) := ([3,4,5] : List (Fin 6)).map (word mask t)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced_columns_match :
    ∀ (mask : Fin 64) (t : Bool), positiveCount mask = 3 →
      (left mask t).Perm (right mask t) := by decide +kernel

/-- Dilation preserves the matching. In the character sum the right-hand
sign remains negative for odd k. Even k instead gives addition. -/
theorem scaled_words_match (mask : Fin 64) (t : Bool) (h : positiveCount mask = 3) (k : Int) :
    ((left mask t).map (fun w => w.map (k * ·))).Perm
      ((right mask t).map (fun w => w.map (k * ·))) :=
  (balanced_columns_match mask t h).map _

-- ============================================================================
-- Jaswal Proposition 9.12 universal odd-dilation extension & Remark 9.13
-- countermodels (core Lean 4.33.0 only; AuthorityEffect: None)
-- ============================================================================

/-- Exact sign `(-1)^e` determined by the Euclidean parity `e % 2`. -/
def negPow (e : Int) : Int :=
  if e % 2 = 0 then 1 else -1

theorem scaled_bottom_exponent_odd (mask : Fin 64) (m : Int) (hm : m % 2 = 1) :
    (m * bottomExponent mask) % 2 = 1 := by
  rw [Int.mul_emod, hm, bottom_exponent_odd mask]
  decide

theorem scaled_bottom_exponent_even (mask : Fin 64) (m : Int) (hm : m % 2 = 0) :
    (m * bottomExponent mask) % 2 = 0 := by
  rw [Int.mul_emod, hm]
  simp

theorem negPow_of_odd (e : Int) (he : e % 2 = 1) : negPow e = -1 := by
  simp [negPow, he]

theorem negPow_of_even (e : Int) (he : e % 2 = 0) : negPow e = 1 := by
  simp [negPow, he]

/-- Universal signed-adjoint two-circulant cancellation for every odd dilation `m : Int`:
the dilated left and right column-exponent multisets coincide AND the lower-right sign
factor equals `-1`. -/
theorem two_circulant_odd_dilation_cancels
    (mask : Fin 64) (t : Bool) (h : positiveCount mask = 3) (m : Int) (hm : m % 2 = 1) :
    ((left mask t).map (fun w => w.map (m * ·))).Perm
      ((right mask t).map (fun w => w.map (m * ·))) ∧
    negPow (m * bottomExponent mask) = -1 :=
  ⟨scaled_words_match mask t h m, negPow_of_odd _ (scaled_bottom_exponent_odd mask m hm)⟩

/-- Character sum of the signed-adjoint two-circulant matrix when all six phases equal `1`. -/
def allOneTwoCirculantSum (mask : Fin 64) (m : Int) : Int :=
  3 + 3 * negPow (m * bottomExponent mask)

theorem two_circulant_all_one_odd_zero (mask : Fin 64) (m : Int) (hm : m % 2 = 1) :
    allOneTwoCirculantSum mask m = 0 := by
  simp [allOneTwoCirculantSum, negPow_of_odd _ (scaled_bottom_exponent_odd mask m hm)]

/-- Negative control: for every even dilation `m : Int`, the all-ones specialization
evaluates to `6 ≠ 0` (addition rather than cancellation). -/
theorem two_circulant_all_one_even_countermodel (mask : Fin 64) (m : Int) (hm : m % 2 = 0) :
    allOneTwoCirculantSum mask m = 6 := by
  simp [allOneTwoCirculantSum, negPow_of_even _ (scaled_bottom_exponent_even mask m hm)]

-- ----------------------------------------------------------------------------
-- Fourier transpose F(x, y): cancels identically for ALL odd m (including 3 | m)
-- ----------------------------------------------------------------------------

/-- Sign `(-1)^(a * s)` for columns `(0, b)` and `(1, b)` of `F(x, y)` (rows of `F^T(x, y)`),
where `s = m * bottomExponent mask`. -/
def fRowSign (mask : Fin 64) (m : Int) (a : Fin 2) : Int :=
  negPow ((a.val : Int) * (m * bottomExponent mask))

/-- Paired sign sum `(-1)^(0 * s) + (-1)^(1 * s)` pairing columns `(0, b)` and `(1, b)` of `F(x, y)`
(rows of `F^T(x, y)`). -/
def fPairSum (mask : Fin 64) (m : Int) : Int :=
  fRowSign mask m 0 + fRowSign mask m 1

theorem fourier_f_cancels_all_odd (mask : Fin 64) (m : Int) (hm : m % 2 = 1) :
    fPairSum mask m = 0 := by
  have hodd : (m * bottomExponent mask) % 2 = 1 := scaled_bottom_exponent_odd mask m hm
  have h0 : fRowSign mask m 0 = 1 := by simp [fRowSign, negPow]
  have h1 : fRowSign mask m 1 = -1 := by
    simp [fRowSign, negPow, hodd]
  simp [fPairSum, h0, h1]

/-- Negative control: for even `m`, the paired sign sum for columns `(0, b)` and `(1, b)` of `F(x, y)`
(rows of `F^T(x, y)`) is `2 ≠ 0`. -/
theorem fourier_f_even_does_not_cancel (mask : Fin 64) (m : Int) (hm : m % 2 = 0) :
    fPairSum mask m = 2 := by
  have heven : (m * bottomExponent mask) % 2 = 0 := scaled_bottom_exponent_even mask m hm
  have h0 : fRowSign mask m 0 = 1 := by simp [fRowSign, negPow]
  have h1 : fRowSign mask m 1 = 1 := by
    simp [fRowSign, negPow, heven]
  simp [fPairSum, h0, h1]

-- ----------------------------------------------------------------------------
-- Fourier F^T(x, y): exact Z[omega] factorization, 3 ∤ m vanishing, and
-- 3 | m closed-form residual + Remark 9.13 countermodels
-- ----------------------------------------------------------------------------

/-- Exact Eisenstein integer `c0 + c1 * omega` where `omega^2 + omega + 1 = 0`. -/
structure ZOmega where
  c0 : Int
  c1 : Int
  deriving DecidableEq, Repr

def ZOmega.zero : ZOmega := ⟨0, 0⟩

def ZOmega.add (u v : ZOmega) : ZOmega :=
  ⟨u.c0 + v.c0, u.c1 + v.c1⟩

/-- Exact power `omega^e` in `Z[omega]`. -/
def omegaPow (e : Int) : ZOmega :=
  match e % 3 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩

/-- Exact character sum `1 + omega^(-N) + omega^(-2N)` in `Z[omega]`. -/
def omegaSum (N : Int) : ZOmega :=
  (omegaPow 0).add ((omegaPow (-N)).add (omegaPow (-2 * N)))

theorem omegaSum_eq_zero_of_not_dvd (N : Int) (h : N % 3 ≠ 0) :
    omegaSum N = ZOmega.zero := by
  have hcases : N % 3 = 1 ∨ N % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · have hm1 : (-N) % 3 = 2 := by omega
    have hm2 : (-2 * N) % 3 = 1 := by omega
    simp [omegaSum, omegaPow, ZOmega.add, ZOmega.zero, hm1, hm2]
  · have hm1 : (-N) % 3 = 1 := by omega
    have hm2 : (-2 * N) % 3 = 2 := by omega
    simp [omegaSum, omegaPow, ZOmega.add, ZOmega.zero, hm1, hm2]

theorem omegaSum_eq_three_of_dvd (N : Int) (h : N % 3 = 0) :
    omegaSum N = ⟨3, 0⟩ := by
  have hm1 : (-N) % 3 = 0 := by omega
  have hm2 : (-2 * N) % 3 = 0 := by omega
  simp [omegaSum, omegaPow, ZOmega.add, hm1, hm2]

/-- Column-pair charge `n_b = gamma_(0,b) + gamma_(1,b)` for unit balanced sign mask. -/
def nVec (mask : Fin 64) (b : Fin 3) : Int :=
  maskSign mask ⟨b.val, by omega⟩ + maskSign mask ⟨3 + b.val, by omega⟩

/-- Weighted qutrit exponent `N_0 = n_1 + 2 * n_2` governing `sum_{k=0}^2 omega^(-k * m * N_0)`. -/
def nWeighted (mask : Fin 64) : Int :=
  nVec mask 1 + 2 * nVec mask 2

theorem balanced_nVec_dichotomy :
    ∀ mask : Fin 64, positiveCount mask = 3 →
      (nVec mask 1 = 0 ∧ nVec mask 2 = 0) ∨
      ((nVec mask 1, nVec mask 2) ∈
          [(2, 0), (-2, 0), (0, 2), (0, -2), (2, -2), (-2, 2)] ∧
        nWeighted mask % 3 ≠ 0) := by
  decide

theorem balanced_ft_zero_and_residual_counts :
    ((List.finRange 64).filter fun mask =>
      positiveCount mask = 3 && nVec mask 1 == 0 && nVec mask 2 == 0).length = 8 ∧
    ((List.finRange 64).filter fun mask =>
      positiveCount mask = 3 && !(nVec mask 1 == 0 && nVec mask 2 == 0)).length = 12 := by
  decide

/-- For every odd `m` with `3 ∤ m`, every balanced mask makes `g_{F^T(x,y)}(pi(m * gamma_1))`
vanish identically: either `1 + (-1) * x^0 * y^0 = 0` or `omegaSum (m * N_0) = 0`. -/
theorem ft_cancels_odd_not_dvd3
    (mask : Fin 64) (h : positiveCount mask = 3)
    (m : Int) (hm : m % 2 = 1) (hm3 : m % 3 ≠ 0) :
    negPow (m * bottomExponent mask) = -1 ∧
    ((nVec mask 1 = 0 ∧ nVec mask 2 = 0) ∨ omegaSum (m * nWeighted mask) = ZOmega.zero) := by
  refine ⟨negPow_of_odd _ (scaled_bottom_exponent_odd mask m hm), ?_⟩
  rcases balanced_nVec_dichotomy mask h with hzero | ⟨_, hnw⟩
  · exact Or.inl hzero
  · right
    apply omegaSum_eq_zero_of_not_dvd
    have hm_cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hnw_cases : nWeighted mask % 3 = 1 ∨ nWeighted mask % 3 = 2 := by omega
    rw [Int.mul_emod]
    rcases hm_cases with hm1 | hm1 <;> rcases hnw_cases with w1 | w1 <;> simp [hm1, w1]

/-- For every odd `m` with `3 | m`, the 8 zero-pair words still cancel via `1 - 1 = 0`,
while the 12 remaining words have `omegaSum (m * N_0) = 3` and `(m * n_1, m * n_2)` in the
exact six-element closed-form set `{±(2m,0), ±(0,2m), ±(2m,-2m)}`. -/
theorem ft_residual_odd_dvd3
    (mask : Fin 64) (h : positiveCount mask = 3)
    (m : Int) (hm : m % 2 = 1) (hm3 : m % 3 = 0) :
    negPow (m * bottomExponent mask) = -1 ∧
    ((nVec mask 1 = 0 ∧ nVec mask 2 = 0) ∨
      ((m * nVec mask 1, m * nVec mask 2) ∈
          [(2 * m, 0), (-2 * m, 0), (0, 2 * m), (0, -2 * m), (2 * m, -2 * m), (-2 * m, 2 * m)] ∧
        omegaSum (m * nWeighted mask) = ⟨3, 0⟩)) := by
  refine ⟨negPow_of_odd _ (scaled_bottom_exponent_odd mask m hm), ?_⟩
  rcases balanced_nVec_dichotomy mask h with hzero | ⟨hmem, _⟩
  · exact Or.inl hzero
  · right
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem ⊢
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1]; omega, by rw [h2]; omega⟩
      · exact Or.inr (Or.inl ⟨by rw [h1]; omega, by rw [h2]; omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [h1]; omega, by rw [h2]; omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h1]; omega, by rw [h2]; omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h1]; omega, by rw [h2]; omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [h1]; omega, by rw [h2]; omega⟩))))
    · apply omegaSum_eq_three_of_dvd
      rw [Int.mul_emod, hm3]
      simp

/-- Remark 9.13 countermodel at `mask = 50` (`[-1, 1, -1, -1, 1, 1]`, `nVec = (-2, 2, 0)`),
`m = 3`, `x = zeta_12` (`x^6 = -1`), `y = 1`: `g_{F^T(zeta_12, 1)} = 3 * (1 - (-1)) = 6 ≠ 0`,
while `F(zeta_12, 1)` still cancels (`fPairSum = 0`). -/
theorem remark_913_mask50_countermodel :
    positiveCount ⟨50, by decide⟩ = 3 ∧
    nVec ⟨50, by decide⟩ 1 = 2 ∧
    nVec ⟨50, by decide⟩ 2 = 0 ∧
    omegaSum (3 * nWeighted ⟨50, by decide⟩) = ⟨3, 0⟩ ∧
    (3 : Int) * (1 - (-1)) = 6 ∧
    fPairSum ⟨50, by decide⟩ 3 = 0 := by
  decide

/-- Symmetric `y`-coordinate Remark 9.13 countermodel at `mask = 52` (`nVec = (-2, 0, 2)`),
giving `3 * (1 - y^6) = 6 ≠ 0` when `y^6 = -1`. -/
theorem remark_913_mask52_countermodel :
    positiveCount ⟨52, by decide⟩ = 3 ∧
    nVec ⟨52, by decide⟩ 1 = 0 ∧
    nVec ⟨52, by decide⟩ 2 = 2 ∧
    omegaSum (3 * nWeighted ⟨52, by decide⟩) = ⟨3, 0⟩ ∧
    (3 : Int) * (1 - (-1)) = 6 ∧
    fPairSum ⟨52, by decide⟩ 3 = 0 := by
  decide

/-- Clocked-triplet Prop. 9.12 consequence: for every odd dilation `m : Int` and every
balanced mask, BOTH signed-adjoint two-circulant transitions (`t = false, true`) cancel
AND the Fourier transpose `F(x, y)` cancels identically (so at least one factor in
`G_H(pi(m*gamma_1)) * G_{H*}(pi(m*gamma_1))` vanishes for every odd `m`, and both vanish
whenever `3 ∤ m`). -/
theorem clocked_triplet_odd_dilation_cancels
    (mask : Fin 64) (h : positiveCount mask = 3) (m : Int) (hm : m % 2 = 1) :
    (((left mask false).map (fun w => w.map (m * ·))).Perm
        ((right mask false).map (fun w => w.map (m * ·))) ∧
      ((left mask true).map (fun w => w.map (m * ·))).Perm
        ((right mask true).map (fun w => w.map (m * ·))) ∧
      negPow (m * bottomExponent mask) = -1) ∧
    fPairSum mask m = 0 :=
  ⟨⟨scaled_words_match mask false h m, scaled_words_match mask true h m,
    negPow_of_odd _ (scaled_bottom_exponent_odd mask m hm)⟩,
   fourier_f_cancels_all_odd mask m hm⟩

end MUB.TwoCirculant
