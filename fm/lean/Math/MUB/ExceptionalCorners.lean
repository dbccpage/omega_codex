import Std

/-!
Exact `Z[zeta_6]` 800-corner `R`-invariant census (Cárdenes Wuttig–Tindall)
separating `F_6` (`400 × 0`) from Tao's `S_6` (`40 × 0`, `360 × 243`),
plus the sixth-root transition bridge `F^T(e^{i pi/3}, 1)` (`256 × 0`,
`108 × 27`, `36 × 243`) and negative-control countermodels.

Core Lean 4.33.0 only (zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom declarations). AuthorityEffect: None.
-/
namespace MUB.ExceptionalCorners

-- ============================================================================
-- Section 1: Exact Eisenstein / sixth-root integer ring Z[zeta_6]
-- ============================================================================

/-- Exact element `a + b * t` of `Z[zeta_6] = Z[t] / (t^2 - t + 1)` with `t = e^{i pi/3}`. -/
structure Zeta6 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Zeta6

def zero : Zeta6 := ⟨0, 0⟩
def one : Zeta6 := ⟨1, 0⟩

def add (x y : Zeta6) : Zeta6 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Zeta6) : Zeta6 := ⟨-x.a, -x.b⟩

/-- Multiplication using `t^2 = t - 1`. -/
def mul (x y : Zeta6) : Zeta6 :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

/-- Complex conjugation using `conj(t) = 1 - t`. -/
def conj (x : Zeta6) : Zeta6 := ⟨x.a + x.b, -x.b⟩

/-- Exact squared modulus `|a + b t|^2 = a^2 + ab + b^2`. -/
def normSq (x : Zeta6) : Int := x.a * x.a + x.a * x.b + x.b * x.b

/-- Exact `2 Re(a + b t) = 2a + b`. -/
def twoRe (x : Zeta6) : Int := 2 * x.a + x.b

/-- Exact power `t^(k % 6)` in `Z[zeta_6]`. -/
def sixthRoot (k : Nat) : Zeta6 :=
  match k % 6 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨0, -1⟩
  | _ => ⟨1, -1⟩

theorem mul_conj_eq_normSq (x : Zeta6) :
    mul (conj x) x = ⟨normSq x, 0⟩ := by
  cases x with
  | mk a b =>
    simp only [mul, conj, normSq, Zeta6.mk.injEq]
    constructor <;> grind

theorem sixthRoot_normSq_one (k : Nat) : normSq (sixthRoot k) = 1 := by
  have hk : k % 6 < 6 := Nat.mod_lt k (by decide)
  match h : k % 6 with
  | 0 => simp [sixthRoot, h, normSq]
  | 1 => simp [sixthRoot, h, normSq]
  | 2 => simp [sixthRoot, h, normSq]
  | 3 => simp [sixthRoot, h, normSq]
  | 4 => simp [sixthRoot, h, normSq]
  | 5 => simp [sixthRoot, h, normSq]
  | n + 6 => omega

end Zeta6

-- ============================================================================
-- Section 2: Sixth-root 6x6 Hadamard matrices & negative controls
-- ============================================================================

/-- Standard Fourier matrix `F_6`: entry `(i, j)` is `t^((i * j) % 6)`. -/
def f6Exp (i j : Nat) : Nat := (i * j) % 6

/-- Tao's isolated Hadamard matrix `S_6` in sixth-root exponents (`2 * [0,1,2]`). -/
def taoExp (i j : Nat) : Nat :=
  match i, j with
  | 0, _ => 0
  | _, 0 => 0
  | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 4 | 1, 4 => 4 | 1, 5 => 2
  | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 4 | 2, 5 => 4
  | 3, 1 => 4 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 4
  | 4, 1 => 4 | 4, 2 => 4 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 2
  | 5, 1 => 2 | 5, 2 => 4 | 5, 3 => 4 | 5, 4 => 2 | 5, 5 => 0
  | _, _ => 0

/-- Sixth-root transition `F^T(e^{i pi/3}, 1)` arising in Jaswal Appendix A.2 Exception #3 (`T_1`). -/
def ftZeta6OneExp (i j : Nat) : Nat :=
  match i, j with
  | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 4 | 1, 2 => 2 | 1, 3 => 1 | 1, 4 => 5 | 1, 5 => 3
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 4 | 2, 3 => 0 | 2, 4 => 2 | 2, 5 => 4
  | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 3 | 3, 4 => 3 | 3, 5 => 3
  | 4, 0 => 0 | 4, 1 => 4 | 4, 2 => 2 | 4, 3 => 4 | 4, 4 => 2 | 4, 5 => 0
  | 5, 0 => 0 | 5, 1 => 2 | 5, 2 => 4 | 5, 3 => 3 | 5, 4 => 5 | 5, 5 => 1
  | _, _ => 0

/-- Single-entry phase perturbation of `F_6` at `(1, 1)` (`1 -> 2`): non-Hadamard negative control. -/
def perturbedF6Exp (i j : Nat) : Nat :=
  if i = 1 ∧ j = 1 then 2 else f6Exp i j

/-- All-ones 6x6 matrix: trivial non-Hadamard negative control. -/
def allOnesExp (_i _j : Nat) : Nat := 0

/-- Exact row-orthogonality checker `M M^* = 6 I_6` for a sixth-root exponent table. -/
def isSixthRootHadamard (m : Nat → Nat → Nat) : Bool :=
  let idx := [0, 1, 2, 3, 4, 5]
  idx.all fun i =>
    idx.all fun j =>
      let dot := idx.foldl
        (fun acc k => acc.add (Zeta6.sixthRoot ((m i k + 6 - (m j k % 6)) % 6)))
        Zeta6.zero
      if i == j then dot == ⟨6, 0⟩ else dot == Zeta6.zero

-- ============================================================================
-- Section 3: All 20 strictly increasing triples & exact 3x3 corner R-invariant
-- ============================================================================

/-- All `C(6, 3) = 20` strictly increasing triples `(i, j, k)` with `0 <= i < j < k < 6`. -/
def triples : List (Nat × Nat × Nat) :=
  [ (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5),
    (0, 2, 3), (0, 2, 4), (0, 2, 5),
    (0, 3, 4), (0, 3, 5),
    (0, 4, 5),
    (1, 2, 3), (1, 2, 4), (1, 2, 5),
    (1, 3, 4), (1, 3, 5),
    (1, 4, 5),
    (2, 3, 4), (2, 3, 5),
    (2, 4, 5),
    (3, 4, 5) ]

theorem triples_length : triples.length = 20 := rfl

theorem triples_nodup : triples.Nodup := by decide

theorem triples_complete :
    ∀ i j k : Fin 6, i.val < j.val → j.val < k.val →
      (i.val, j.val, k.val) ∈ triples := by
  have h : ((List.finRange 6).all fun i =>
      (List.finRange 6).all fun j =>
        (List.finRange 6).all fun k =>
          !(i.val < j.val && j.val < k.val) || (i.val, j.val, k.val) ∈ triples) = true := by
    decide
  intro i j k hij hjk
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  have hk := List.all_eq_true.mp hj k (List.mem_finRange k)
  simp [hij, hjk] at hk
  exact hk

theorem triples_sound :
    ∀ t ∈ triples, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 6 := by
  decide

/-- Sum `- sum_{c in C} t^{M_{r2, c} - M_{r1, c}}` over a 3-column subset `C`. -/
def cornerNegDiffSum (m : Nat → Nat → Nat) (r1 r2 : Nat) (cols : Nat × Nat × Nat) : Zeta6 :=
  let (c0, c1, c2) := cols
  let t0 := Zeta6.sixthRoot ((m r2 c0 + 6 - (m r1 c0 % 6)) % 6)
  let t1 := Zeta6.sixthRoot ((m r2 c1 + 6 - (m r1 c1 % 6)) % 6)
  let t2 := Zeta6.sixthRoot ((m r2 c2 + 6 - (m r1 c2 % 6)) % 6)
  (t0.add (t1.add t2)).neg

/-- Exact Cárdenes Wuttig–Tindall corner invariant `R = 4 g^2 eta - chi^2` in `Int`. -/
def cornerR (m : Nat → Nat → Nat) (rows cols : Nat × Nat × Nat) : Int :=
  let (i0, i1, i2) := rows
  let s := cornerNegDiffSum m i0 i1 cols
  let t0 := cornerNegDiffSum m i0 i2 cols
  let r := cornerNegDiffSum m i1 i2 cols
  let x := s.normSq
  let y := t0.normSq
  let z := r.normSq
  let p := x + y + z
  let jVal := (s.mul (r.mul t0.conj)).twoRe
  let g := 27 - 3 * p + jVal
  let eta := 9 - p + jVal
  let chi := x * y + x * z + y * z - x * y * z - (p - 9) * (p - 18) + (p - 15) * jVal
  4 * g * g * eta - chi * chi

/-- Count how many of the 20 column-triples for a fixed row-triple achieve `cornerR = target`. -/
def rowTripleCountR (m : Nat → Nat → Nat) (rows : Nat × Nat × Nat) (target : Int) : Nat :=
  triples.foldl (fun acc cols => if cornerR m rows cols == target then acc + 1 else acc) 0

/-- Count how many of the 400 `3x3` corners of `m` achieve `cornerR = target`. -/
def countR (m : Nat → Nat → Nat) (target : Int) : Nat :=
  triples.foldl (fun acc rows => acc + rowTripleCountR m rows target) 0

/-- Boolean universal checker over all `20 * 20 = 400` corners. -/
def allCornersSatisfy (m : Nat → Nat → Nat) (pred : Int → Bool) : Bool :=
  triples.all fun rows => triples.all fun cols => pred (cornerR m rows cols)

theorem allCornersSatisfy_sound (m : Nat → Nat → Nat) (pred : Int → Bool)
    (h : allCornersSatisfy m pred = true) :
    ∀ r ∈ triples, ∀ c ∈ triples, pred (cornerR m r c) = true := by
  intro r hr c hc
  unfold allCornersSatisfy at h
  have hr' : (triples.all fun cols => pred (cornerR m r cols)) = true :=
    List.all_eq_true.mp h r hr
  exact List.all_eq_true.mp hr' c hc

-- ============================================================================
-- Section 4: Exact 800-corner census theorems & countermodels
-- ============================================================================

theorem f6_is_hadamard : isSixthRootHadamard f6Exp = true := rfl

theorem tao_is_hadamard : isSixthRootHadamard taoExp = true := rfl

theorem ft_zeta6_one_is_hadamard : isSixthRootHadamard ftZeta6OneExp = true := rfl

theorem f6_zero_count_400 : countR f6Exp 0 = 400 := rfl

theorem f6_all_corners_zero_bool : allCornersSatisfy f6Exp (fun v => v == 0) = true := rfl

theorem f6_all_corners_zero :
    ∀ r ∈ triples, ∀ c ∈ triples, cornerR f6Exp r c = 0 := by
  intro r hr c hc
  have h := allCornersSatisfy_sound f6Exp (fun v => v == 0) f6_all_corners_zero_bool r hr c hc
  exact beq_iff_eq.mp h

theorem tao_r_census :
    countR taoExp 0 = 40 ∧ countR taoExp 243 = 360 :=
  ⟨rfl, rfl⟩

theorem tao_all_corners_in_0_243_bool :
    allCornersSatisfy taoExp (fun v => v == 0 || v == 243) = true := rfl

theorem tao_all_corners_in_0_243 :
    ∀ r ∈ triples, ∀ c ∈ triples, cornerR taoExp r c = 0 ∨ cornerR taoExp r c = 243 := by
  intro r hr c hc
  have h := allCornersSatisfy_sound taoExp (fun v => v == 0 || v == 243)
    tao_all_corners_in_0_243_bool r hr c hc
  rcases Bool.or_eq_true_iff.mp h with h0 | h243
  · exact Or.inl (beq_iff_eq.mp h0)
  · exact Or.inr (beq_iff_eq.mp h243)

theorem total_800_corners_accounted :
    countR f6Exp 0 + (countR taoExp 0 + countR taoExp 243) = 800 := rfl

theorem f6_ne_tao_by_corner_census :
    countR f6Exp 0 ≠ countR taoExp 0 := by decide

/-- Single-corner countermodel obstructing any single-corner `F_6` classification test:
Tao's `S_6` has concrete zero corner `rows = (0, 1, 2), cols = (0, 3, 5)` with `R = 0`. -/
theorem tao_zero_corner_countermodel :
    cornerR taoExp (0, 1, 2) (0, 3, 5) = 0 := rfl

/-- Single-corner witness separating Tao's `S_6` from `F_6`:
`rows = (0, 1, 2), cols = (0, 1, 2)` achieves `R = 243 ≠ 0`. -/
theorem tao_positive_corner_witness :
    cornerR taoExp (0, 1, 2) (0, 1, 2) = 243 := rfl

/-- Negative control: perturbing `F_6[1, 1]` from `1` to `2` breaks Hadamard orthogonality
and yields strictly negative `R = -1701 < 0` on `(0, 1, 2) × (1, 3, 4)` as well as `R = 243`. -/
theorem perturbed_f6_fails_hadamard_and_nonnegativity :
    isSixthRootHadamard perturbedF6Exp = false ∧
    cornerR perturbedF6Exp (0, 1, 2) (1, 3, 4) = -1701 ∧
    cornerR perturbedF6Exp (0, 1, 2) (0, 1, 2) = 243 :=
  ⟨rfl, rfl, rfl⟩

/-- Negative control: the all-ones 6x6 matrix fails Hadamard orthogonality and gives `R = -5038848 < 0`. -/
theorem all_ones_fails_hadamard_and_nonnegativity :
    isSixthRootHadamard allOnesExp = false ∧
    cornerR allOnesExp (0, 1, 2) (0, 1, 2) = -5038848 :=
  ⟨rfl, rfl⟩

/-- Cross-link to Jaswal Appendix A.2 Exception #3 (`T_1`): the dephased sixth-root transition
`F^T(e^{i pi/3}, 1)` is an exact Hadamard matrix with 400-corner `R`-census `{0: 256, 27: 108, 243: 36}`,
strictly separated from both `F_6` (`{0: 400}`) and Tao (`{0: 40, 243: 360}`). -/
theorem ft_zeta6_one_census :
    countR ftZeta6OneExp 0 = 256 ∧
    countR ftZeta6OneExp 27 = 108 ∧
    countR ftZeta6OneExp 243 = 36 :=
  ⟨rfl, rfl, rfl⟩

theorem ft_zeta6_one_all_corners_bool :
    allCornersSatisfy ftZeta6OneExp (fun v => v == 0 || v == 27 || v == 243) = true := rfl

theorem ft_zeta6_one_all_corners_classified :
    ∀ r ∈ triples, ∀ c ∈ triples,
      cornerR ftZeta6OneExp r c = 0 ∨
      cornerR ftZeta6OneExp r c = 27 ∨
      cornerR ftZeta6OneExp r c = 243 := by
  intro r hr c hc
  have h := allCornersSatisfy_sound ftZeta6OneExp (fun v => v == 0 || v == 27 || v == 243)
    ft_zeta6_one_all_corners_bool r hr c hc
  rcases Bool.or_eq_true_iff.mp h with h027 | h243
  · rcases Bool.or_eq_true_iff.mp h027 with h0 | h27
    · exact Or.inl (beq_iff_eq.mp h0)
    · exact Or.inr (Or.inl (beq_iff_eq.mp h27))
  · exact Or.inr (Or.inr (beq_iff_eq.mp h243))

theorem ft_zeta6_one_separated_from_f6_and_tao :
    countR ftZeta6OneExp 0 ≠ countR f6Exp 0 ∧
    countR ftZeta6OneExp 0 ≠ countR taoExp 0 := by decide

-- ============================================================================
-- Section 5: OWE-4825 225 Cross-Ratio Exponent Spectra in Z/24Z
-- (Ported from `lean4/Reasoning/GradeTwo/SourceChecks.lean` &
--  `lean4/Tfqm/KernelReflectionTaoConfluence.lean`)
-- ============================================================================

/-- Carroll's recorded phase table for Tao's `S_6` in cube-root exponents mod 3. -/
def taoCarrollPhases : List (List Nat) :=
  [[0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 2, 2], [0, 1, 0, 2, 2, 1],
   [0, 1, 2, 0, 1, 2], [0, 2, 2, 1, 0, 1], [0, 2, 1, 2, 1, 0]]

/-- Tao's `S_6` exponents in `Z/24Z` (`8 * phase`). -/
def taoExp24 (i j : Nat) : Nat :=
  8 * ((taoCarrollPhases.getD i []).getD j 0)

/-- Two-circulant Hadamard witness with top circulants `(1, 1, i)` and `(1, 1, -1)`
and bottom blocks `B^*` and `-A^*`, encoded in `Z/24Z` exponents. -/
def twoCirculantExp24 (i j : Nat) : Nat :=
  let circulant (last row col : Nat) := if (col + 3 - row) % 3 == 2 then last else 0
  let r := i % 3
  let c := j % 3
  if i < 3 then circulant (if j < 3 then 6 else 12) r c
  else if j < 3 then (24 - circulant 12 c r) % 24
  else (36 - circulant 6 c r) % 24

/-- Fourier `F_6` exponents embedded in `Z/24Z` (`4 * f6Exp`). -/
def f6Exp24 (i j : Nat) : Nat := (4 * f6Exp i j) % 24

/-- All `C(6, 2) = 15` strictly increasing index pairs `(i, j)` with `0 ≤ i < j < 6`. -/
def indexPairs : List (Nat × Nat) :=
  (List.range 6).flatMap fun i =>
    ((List.range 6).filter (i < ·)).map (i, ·)

/-- All `15 * 15 = 225` cross-ratio exponents `(M_{ik} + M_{jl} - M_{il} - M_{jk}) mod 24`. -/
def crossRatioExponents24 (matrix : Nat → Nat → Nat) : List Nat :=
  indexPairs.flatMap fun (i, j) =>
    indexPairs.map fun (k, l) =>
      (matrix i k % 24 + matrix j l % 24 + (24 - matrix i l % 24) +
        (24 - matrix j k % 24)) % 24

/-- The histogram uses oriented pairs in the given row and column order.
Changing representatives of the phase exponents preserves every entry. -/
theorem crossRatioExponents24_mod (matrix : Nat → Nat → Nat) :
    crossRatioExponents24 (fun i j => matrix i j % 24) = crossRatioExponents24 matrix := by
  simp [crossRatioExponents24]

/-- Histogram counts of `crossRatioExponents24 matrix` at the specified `keys`. -/
def crossRatioBins24 (matrix : Nat → Nat → Nat) (keys : List Nat) : List Nat :=
  keys.map fun k => (crossRatioExponents24 matrix).count k

set_option maxRecDepth 10000 in
/-- OWE-4825: Tao's `S_6` has 225 cross-ratio exponents in `Z/24Z` with
histogram `[0, 8, 16] ↦ [45, 93, 87]`. -/
theorem tao_cross_ratio_spectrum :
    (crossRatioExponents24 taoExp24).length = 225 ∧
    crossRatioBins24 taoExp24 [0, 8, 16] = [45, 93, 87] := by decide

set_option maxRecDepth 10000 in
/-- Every cross-ratio exponent of Tao's `S_6` is a cube root (`3 * e % 24 = 0`)
and never hits `-1` (`e ≠ 12`). -/
theorem tao_cross_ratio_never_minus_one :
    ∀ e ∈ crossRatioExponents24 taoExp24, (3 * e) % 24 = 0 ∧ e ≠ 12 := by decide

set_option maxRecDepth 10000 in
/-- OWE-4825: the two-circulant witness `(1, 1, i) / (1, 1, -1)` has 225
cross-ratio exponents in `Z/24Z` with histogram `[0, 6, 12, 18] ↦ [30, 60, 75, 60]`. -/
theorem two_circulant_cross_ratio_spectrum :
    (crossRatioExponents24 twoCirculantExp24).length = 225 ∧
    crossRatioBins24 twoCirculantExp24 [0, 6, 12, 18] = [30, 60, 75, 60] := by decide

set_option maxRecDepth 10000 in
/-- Exact `Z/24Z` 225 cross-ratio census on `F_6`:
histogram `[0, 4, 8, 12, 16, 20] ↦ [36, 26, 60, 45, 48, 10]`. -/
theorem f6_cross_ratio_spectrum :
    (crossRatioExponents24 f6Exp24).length = 225 ∧
    crossRatioBins24 f6Exp24 [0, 4, 8, 12, 16, 20] = [36, 26, 60, 45, 48, 10] := by decide

set_option maxRecDepth 10000 in
/-- Cross-ratio `-1` (`12 mod 24`) count separates Tao's `S_6` (`0`) from the
two-circulant witness (`75`). -/
theorem tao_ne_two_circulant_by_cross_ratio_spectrum :
    (crossRatioExponents24 taoExp24).count 12 = 0 ∧
    (crossRatioExponents24 twoCirculantExp24).count 12 = 75 ∧
    (crossRatioExponents24 taoExp24).count 12 ≠
      (crossRatioExponents24 twoCirculantExp24).count 12 := by decide

set_option maxRecDepth 10000 in
/-- Cross-ratio `-1` (`12 mod 24`) count separates `F_6` (`45`) from Tao's `S_6` (`0`). -/
theorem f6_ne_tao_by_cross_ratio_spectrum :
    (crossRatioExponents24 f6Exp24).count 12 = 45 ∧
    (crossRatioExponents24 taoExp24).count 12 = 0 ∧
    (crossRatioExponents24 f6Exp24).count 12 ≠
      (crossRatioExponents24 taoExp24).count 12 := by decide

end MUB.ExceptionalCorners
