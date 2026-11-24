import PhaseKernels.PrimeGaussSignLaw
import PhaseKernels.RootOrderAllModuli

/-!
# Cyclotomic Quadratic Radicals, Conductor Criterion, and Necessity Countermodel (`DER-11518` / `OWE-3850`)

Establishes on core Lean 4.33.0 terms (`S0_lean_core_host`, zero proof placeholders,
zero choice):
1. Signed integer scalar multiples `intMul S d` (`intMul_zero`, `intMul_one`, `intMul_nat`,
   `intMul_neg`, `intMul_mul`) and computable primality witnesses `isPrimeNat` / `isOddPrime`
   with constructive Euclid lemmas (`euclid_nat_of_isPrime`, `euclid_int_of_isPrime`).
2. Subroot order descent `exactOrder_subroot` (`m ∣ n` gives `ExactOrder S m (w^(n/m))`) and
   fourth/eighth-root quadratic building blocks:
   - `fourth_root_sq_eq_neg_one`: `z₄² = -1`;
   - `eighth_root_sqrt_two` / `eighth_root_sqrt_two_sub`: `(z₈ + z₈⁷)² = (z₈ - z₈³)² = 2`;
   - `eighth_root_sqrt_neg_two` / `eighth_root_sqrt_neg_two_sub`: `(z₈ + z₈³)² = (z₈ - z₈⁷)² = -2`.
3. Quadratic field conductor `quadConductor d` (`1` if `d = 1`, `|d|` if `d % 4 = 1`, else `4 |d|`)
   and general constructive cyclotomic square-root theorem `cyclotomic_sqrt_of_conductor_dvd`
   (plus existential `cyclotomic_sqrt_exists_of_conductor_dvd` and square-factor scaling
   `cyclotomic_sqrt_scaled`) assembling odd-prime Gauss sums `g_p² = (-1)^((p-1)/2) p` with
   `z₄` and `z₈ + z₈⁷` whenever `quadConductor d ∣ n`.
4. Concrete fixtures (`d = -3, 5, 2, -2, -1`), necessity countermodel `sqrt3_not_in_q_omega`
   and `sqrt3_not_in_q_omega_rat` (`√3 ∉ ℚ(ζ₆) = ℚ(ω)` despite `3 ∣ 6`, obstructing naive
   `|d| ∣ n`), and verified least-missing-prime search `first_missing_quadratic_prime_120_eq_7`.
-/

namespace PhaseKernels.CyclotomicQuadraticSqrt

open MassKeeping
open PhaseKernels.FiniteFieldGaussNorm
open PhaseKernels.PrimeGaussSignLaw
open PhaseKernels.RootOrderAllModuli

/-! ## Section 1: Signed integer scalar multiples `intMul` -/

/-- Signed integer multiple `d · 1_S` in any commutative ring `S : Scalars R`. -/
def intMul {R : Type} (S : Scalars R) (d : Int) : R :=
  if 0 ≤ d then natMul S d.natAbs else S.neg (natMul S d.natAbs)

theorem neg_mul_S {R : Type} (S : Scalars R) (a b : R) :
    S.mul (S.neg a) b = S.neg (S.mul a b) := by
  rw [S.mul_comm, PhaseKernels.FiniteFieldGaussNorm.mul_neg, S.mul_comm]

theorem neg_mul_neg_S {R : Type} (S : Scalars R) (a b : R) :
    S.mul (S.neg a) (S.neg b) = S.mul a b := by
  rw [neg_mul_S, PhaseKernels.FiniteFieldGaussNorm.mul_neg, neg_neg_S]

theorem neg_add_S {R : Type} (S : Scalars R) (a b : R) :
    S.neg (S.add a b) = S.add (S.neg a) (S.neg b) := by
  have : Std.Associative S.add := ⟨S.add_assoc⟩
  have : Std.Commutative S.add := ⟨S.add_comm⟩
  symm
  apply MassKeeping.neg_unique S
  have hz : S.add (S.add a (S.neg a)) (S.add b (S.neg b)) = S.zero := by
    rw [S.add_neg, S.add_neg, S.add_zero]
  rw [← hz]
  ac_rfl

theorem intMul_zero {R : Type} (S : Scalars R) : intMul S 0 = S.zero := rfl

theorem intMul_one {R : Type} (S : Scalars R) : intMul S 1 = S.one :=
  natMul_one S

theorem intMul_nat {R : Type} (S : Scalars R) (n : Nat) :
    intMul S (n : Int) = natMul S n := by
  unfold intMul
  have hnn : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  simp only [hnn, ↓reduceIte, Int.natAbs_natCast]

theorem intMul_neg {R : Type} (S : Scalars R) (d : Int) :
    intMul S (-d) = S.neg (intMul S d) := by
  if hd0 : d = 0 then
    subst hd0
    change intMul S 0 = S.neg (intMul S 0)
    rw [intMul_zero]
    exact (neg_zero_S S).symm
  else if hpos : 0 ≤ d then
    have hlt : ¬ (0 ≤ -d) := by omega
    unfold intMul
    simp only [hpos, hlt, ↓reduceIte, Int.natAbs_neg]
  else
    have hpos' : 0 ≤ -d := by omega
    unfold intMul
    simp only [hpos, hpos', ↓reduceIte, Int.natAbs_neg, neg_neg_S]

theorem intMul_mul {R : Type} (S : Scalars R) (a b : Int) :
    S.mul (intMul S a) (intMul S b) = intMul S (a * b) := by
  if ha : 0 ≤ a then
    obtain ⟨m, rfl⟩ : ∃ m : Nat, a = (m : Int) := ⟨a.toNat, (Int.toNat_of_nonneg ha).symm⟩
    if hb : 0 ≤ b then
      obtain ⟨k, rfl⟩ : ∃ k : Nat, b = (k : Int) := ⟨b.toNat, (Int.toNat_of_nonneg hb).symm⟩
      have hm : ((m : Int) * (k : Int)) = ((m * k : Nat) : Int) := (Int.natCast_mul m k).symm
      rw [intMul_nat, intMul_nat, hm, intMul_nat, mul_natMul_one]
    else
      obtain ⟨k, hk⟩ : ∃ k : Nat, b = -(k : Int) := ⟨(-b).toNat, by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ -b); omega⟩
      subst hk
      have hm : (m : Int) * -(k : Int) = -(((m * k : Nat) : Int)) := by
        rw [Int.mul_neg, Int.natCast_mul]
      rw [intMul_nat, intMul_neg, intMul_nat, PhaseKernels.FiniteFieldGaussNorm.mul_neg,
          mul_natMul_one, hm, intMul_neg, intMul_nat]
  else
    obtain ⟨m, hm⟩ : ∃ m : Nat, a = -(m : Int) := ⟨(-a).toNat, by
      have := Int.toNat_of_nonneg (by omega : 0 ≤ -a); omega⟩
    subst hm
    if hb : 0 ≤ b then
      obtain ⟨k, rfl⟩ : ∃ k : Nat, b = (k : Int) := ⟨b.toNat, (Int.toNat_of_nonneg hb).symm⟩
      have hmul : -(m : Int) * (k : Int) = -(((m * k : Nat) : Int)) := by
        rw [Int.neg_mul, Int.natCast_mul]
      rw [intMul_neg, intMul_nat, intMul_nat, neg_mul_S, mul_natMul_one,
          hmul, intMul_neg, intMul_nat]
    else
      obtain ⟨k, hk⟩ : ∃ k : Nat, b = -(k : Int) := ⟨(-b).toNat, by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ -b); omega⟩
      subst hk
      have hmul : -(m : Int) * -(k : Int) = ((m * k : Nat) : Int) := by
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [intMul_neg, intMul_neg, intMul_nat, intMul_nat, neg_mul_neg_S,
          mul_natMul_one, hmul, intMul_nat]

theorem intMul_neg_one {R : Type} (S : Scalars R) :
    intMul S (-1) = S.neg S.one := by
  have h : (-1 : Int) = -(1 : Int) := rfl
  rw [h, intMul_neg, intMul_one]

theorem intMul_two {R : Type} (S : Scalars R) :
    intMul S 2 = S.add S.one S.one := by
  change intMul S ((2 : Nat) : Int) = S.add S.one S.one
  rw [intMul_nat]
  simp only [natMul, MassKeeping.zero_add]

theorem intMul_neg_two {R : Type} (S : Scalars R) :
    intMul S (-2) = S.neg (S.add S.one S.one) := by
  have h : (-2 : Int) = -(2 : Int) := rfl
  rw [h, intMul_neg, intMul_two]

/-! ## Section 2: Computable primality and constructive Euclid lemmas -/

/-- Executable trial-divisor primality test on `Nat`. -/
def isPrimeNat (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range (p + 1)).all (fun d => decide (¬ (d ∣ p) ∨ d = 1 ∨ d = p))

/-- Executable odd-prime test (`p ≥ 3`, `p % 2 = 1`, `isPrimeNat p`). -/
def isOddPrime (p : Nat) : Bool :=
  decide (3 ≤ p ∧ p % 2 = 1) && isPrimeNat p

theorem isPrimeNat_ge_two {p : Nat} (hp : isPrimeNat p = true) : 2 ≤ p := by
  unfold isPrimeNat at hp
  rcases Bool.and_eq_true_iff.mp hp with ⟨h2, _⟩
  exact of_decide_eq_true h2

theorem isPrimeNat_dvd_eq {p d : Nat} (hp : isPrimeNat p = true) (hd : d ∣ p) :
    d = 1 ∨ d = p := by
  have hp2 : 2 ≤ p := isPrimeNat_ge_two hp
  have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
  unfold isPrimeNat at hp
  rcases Bool.and_eq_true_iff.mp hp with ⟨_, hall⟩
  have hmem : d ∈ List.range (p + 1) := List.mem_range.mpr (by omega)
  have hd_prop := of_decide_eq_true (List.all_eq_true.mp hall d hmem)
  rcases hd_prop with hnd | h1p
  · exact False.elim (hnd hd)
  · exact h1p

/-- Constructive Euclid's lemma over `Nat` from `isPrimeNat p = true`. -/
theorem euclid_nat_of_isPrime {p a b : Nat} (hp : isPrimeNat p = true) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  if ha : p ∣ a then
    exact Or.inl ha
  else
    have hgp : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rcases isPrimeNat_dvd_eq hp hgp with h1 | hpq
    · have hcop : Nat.Coprime p a := h1
      exact Or.inr (hcop.dvd_of_dvd_mul_left h)
    · rw [hpq] at hga
      exact False.elim (ha hga)

/-- Constructive Euclid's lemma over `Int` from `isPrimeNat p = true`. -/
theorem euclid_int_of_isPrime {p : Nat} (hp : isPrimeNat p = true) :
    ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v := by
  intro u v huv
  have hp2 : 2 ≤ p := isPrimeNat_ge_two hp
  have hp_pos : 0 < p := by omega
  let ru := (u % (p : Int)).toNat
  let rv := (v % (p : Int)).toNat
  have hru_cast : ((ru : Nat) : Int) = u % (p : Int) := toNat_emod hp_pos u
  have hrv_cast : ((rv : Nat) : Int) = v % (p : Int) := toNat_emod hp_pos v
  have hru_lt : ru < p := by
    have hlt := Int.emod_lt_of_pos u (by omega : (0 : Int) < p)
    omega
  have hrv_lt : rv < p := by
    have hlt := Int.emod_lt_of_pos v (by omega : (0 : Int) < p)
    omega
  have hmod0 : ((ru * rv : Nat) : Int) % (p : Int) = 0 := by
    rw [Int.natCast_mul, hru_cast, hrv_cast, ← Int.mul_emod]
    exact Int.emod_eq_zero_of_dvd huv
  have hmod_nat : (ru * rv) % p = 0 := by
    have : (((ru * rv) % p : Nat) : Int) = 0 := by
      rw [Int.natCast_emod]
      exact hmod0
    omega
  rcases euclid_nat_of_isPrime hp (Nat.dvd_of_mod_eq_zero hmod_nat) with hdu | hdv
  · left
    have hru0 : ru = 0 := by
      if h0 : ru = 0 then exact h0
      else have := Nat.le_of_dvd (by omega) hdu; omega
    have : u % (p : Int) = 0 := by rw [← hru_cast, hru0]; rfl
    exact Int.dvd_of_emod_eq_zero this
  · right
    have hrv0 : rv = 0 := by
      if h0 : rv = 0 then exact h0
      else have := Nat.le_of_dvd (by omega) hdv; omega
    have : v % (p : Int) = 0 := by rw [← hrv_cast, hrv0]; rfl
    exact Int.dvd_of_emod_eq_zero this

theorem isOddPrime_ge_three {p : Nat} (hp : isOddPrime p = true) :
    3 ≤ p ∧ p % 2 = 1 ∧ isPrimeNat p = true := by
  unfold isOddPrime at hp
  rcases Bool.and_eq_true_iff.mp hp with ⟨h1, h2⟩
  rcases of_decide_eq_true h1 with ⟨hge3, hodd⟩
  exact ⟨hge3, hodd, h2⟩

theorem not_dvd_two_of_isOddPrime {p : Nat} (hp : isOddPrime p = true) :
    ¬ (p : Int) ∣ 2 := by
  intro hd
  have hge3 := (isOddPrime_ge_three hp).1
  have hle := Int.le_of_dvd (by omega : (0 : Int) < 2) hd
  omega

/-! ## Section 3: Subroots and 4th / 8th root quadratic radical building blocks -/

/-- Subroot order descent: if `w` has exact order `n` and `m ∣ n` (`0 < m`),
then `w^(n / m)` has exact order `m`. -/
theorem exactOrder_subroot {R : Type} (S : Scalars R) {n m : Nat} {w : R}
    (hord : ExactOrder S n w) (hm : 0 < m) (hdvd : m ∣ n) :
    ExactOrder S m (pow S w (n / m)) := by
  have hkm : (n / m) * m = n := Nat.div_mul_cancel hdvd
  have hk_pos : 0 < n / m := by
    if hk0 : n / m = 0 then
      rw [hk0, Nat.zero_mul] at hkm
      have := hord.pos
      omega
    else
      exact Nat.pos_of_ne_zero hk0
  refine ⟨hm, ?_, ?_⟩
  · rw [← pow_mul S w (n / m) m, hkm]
    exact hord.period
  · intro j hj0 hjm
    rw [← pow_mul S w (n / m) j]
    have hkj_pos : 0 < (n / m) * j := Nat.mul_pos hk_pos hj0
    have hkj_lt : (n / m) * j < n :=
      calc
        (n / m) * j < (n / m) * m := Nat.mul_lt_mul_of_pos_left hjm hk_pos
        _ = n := hkm
    exact hord.exact ((n / m) * j) hkj_pos hkj_lt

/-- Any element `z₄` of exact order `4` in a domain satisfies `z₄² = -1`. -/
theorem fourth_root_sq_eq_neg_one {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {z4 : R} (hord : ExactOrder S 4 z4) :
    S.mul z4 z4 = intMul S (-1) := by
  have hz2 : pow S z4 2 = S.mul z4 z4 := by
    simp only [pow, one_mul S]
  have hsq : S.mul (pow S z4 2) (pow S z4 2) = S.one := by
    rw [← pow_add S z4 2 2]
    exact hord.period
  rcases sq_eq_one_dichotomy S hz (pow S z4 2) hsq with h1 | hm1
  · exact False.elim (hord.exact 2 (by omega) (by omega) h1)
  · rw [← hz2, hm1, intMul_neg_one]

theorem eighth_root_pow4_eq_neg_one {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {z8 : R} (hord : ExactOrder S 8 z8) :
    pow S z8 4 = S.neg S.one := by
  have hsub : ExactOrder S 4 (pow S z8 (8 / 4)) :=
    exactOrder_subroot S hord (by omega) ⟨2, rfl⟩
  have h4 := fourth_root_sq_eq_neg_one S hz hsub
  have hd : 8 / 4 = 2 := rfl
  rw [hd, ← pow_add S z8 2 2, intMul_neg_one] at h4
  exact h4

theorem eighth_root_pow7_eq_neg_pow3 {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {z8 : R} (hord : ExactOrder S 8 z8) :
    pow S z8 7 = S.neg (pow S z8 3) := by
  have h7 : (7 : Nat) = 4 + 3 := rfl
  rw [h7, pow_add S z8 4 3, eighth_root_pow4_eq_neg_one S hz hord, neg_mul_S, one_mul S]

theorem eighth_root_pow6_eq_neg_pow2 {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {z8 : R} (hord : ExactOrder S 8 z8) :
    pow S z8 6 = S.neg (pow S z8 2) := by
  have h6 : (6 : Nat) = 4 + 2 := rfl
  rw [h6, pow_add S z8 4 2, eighth_root_pow4_eq_neg_one S hz hord, neg_mul_S, one_mul S]

/-- For an exact 8th root `z₈` in a domain, `(z₈ + z₈⁷)² = 2`. -/
theorem eighth_root_sqrt_two {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {z8 : R} (hord : ExactOrder S 8 z8) :
    S.mul (S.add z8 (pow S z8 7)) (S.add z8 (pow S z8 7)) = intMul S 2 := by
  have : Std.Associative S.add := ⟨S.add_assoc⟩
  have : Std.Commutative S.add := ⟨S.add_comm⟩
  have hz1 : z8 = pow S z8 1 := (one_mul S z8).symm
  have h11 : S.mul z8 z8 = pow S z8 2 := by
    conv => lhs; rw [hz1]
    exact (pow_add S z8 1 1).symm
  have h17 : S.mul z8 (pow S z8 7) = S.one := by
    have hleft : S.mul z8 (pow S z8 7) = S.mul (pow S z8 1) (pow S z8 7) :=
      congrArg (fun t => S.mul t (pow S z8 7)) hz1
    rw [hleft, ← pow_add S z8 1 7]
    exact hord.period
  have h71 : S.mul (pow S z8 7) z8 = S.one := by
    rw [S.mul_comm, h17]
  have h77 : S.mul (pow S z8 7) (pow S z8 7) = S.neg (pow S z8 2) := by
    rw [← pow_add S z8 7 7]
    have h14 : (7 + 7 : Nat) = 8 + 6 := rfl
    rw [h14, pow_add S z8 8 6, hord.period, one_mul S,
        eighth_root_pow6_eq_neg_pow2 S hz hord]
  rw [add_mul S, S.mul_add, S.mul_add, h11, h17, h71, h77, intMul_two]
  calc
    S.add (S.add (pow S z8 2) S.one) (S.add S.one (S.neg (pow S z8 2)))
      = S.add (S.add (pow S z8 2) (S.neg (pow S z8 2))) (S.add S.one S.one) := by ac_rfl
    _ = S.add S.one S.one := by rw [S.add_neg, MassKeeping.zero_add]

/-- Alternate 8th-root form `(z₈ - z₈³)² = 2` (since `z₈⁷ = -z₈³`). -/
theorem eighth_root_sqrt_two_sub {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {z8 : R} (hord : ExactOrder S 8 z8) :
    S.mul (S.add z8 (S.neg (pow S z8 3))) (S.add z8 (S.neg (pow S z8 3))) = intMul S 2 := by
  rw [← eighth_root_pow7_eq_neg_pow3 S hz hord]
  exact eighth_root_sqrt_two S hz hord

/-- For an exact 8th root `z₈` in a domain, `(z₈ + z₈³)² = -2`. -/
theorem eighth_root_sqrt_neg_two {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {z8 : R} (hord : ExactOrder S 8 z8) :
    S.mul (S.add z8 (pow S z8 3)) (S.add z8 (pow S z8 3)) = intMul S (-2) := by
  have : Std.Associative S.add := ⟨S.add_assoc⟩
  have : Std.Commutative S.add := ⟨S.add_comm⟩
  have hz1 : z8 = pow S z8 1 := (one_mul S z8).symm
  have h11 : S.mul z8 z8 = pow S z8 2 := by
    conv => lhs; rw [hz1]
    exact (pow_add S z8 1 1).symm
  have h13 : S.mul z8 (pow S z8 3) = S.neg S.one := by
    have hleft : S.mul z8 (pow S z8 3) = S.mul (pow S z8 1) (pow S z8 3) :=
      congrArg (fun t => S.mul t (pow S z8 3)) hz1
    rw [hleft, ← pow_add S z8 1 3]
    exact eighth_root_pow4_eq_neg_one S hz hord
  have h31 : S.mul (pow S z8 3) z8 = S.neg S.one := by
    rw [S.mul_comm, h13]
  have h33 : S.mul (pow S z8 3) (pow S z8 3) = S.neg (pow S z8 2) := by
    rw [← pow_add S z8 3 3]
    exact eighth_root_pow6_eq_neg_pow2 S hz hord
  rw [add_mul S, S.mul_add, S.mul_add, h11, h13, h31, h33, intMul_neg_two, neg_add_S]
  calc
    S.add (S.add (pow S z8 2) (S.neg S.one)) (S.add (S.neg S.one) (S.neg (pow S z8 2)))
      = S.add (S.add (pow S z8 2) (S.neg (pow S z8 2))) (S.add (S.neg S.one) (S.neg S.one)) := by
          ac_rfl
    _ = S.add (S.neg S.one) (S.neg S.one) := by rw [S.add_neg, MassKeeping.zero_add]

/-- Alternate 8th-root form `(z₈ - z₈⁷)² = -2` (since `-z₈⁷ = z₈³`). -/
theorem eighth_root_sqrt_neg_two_sub {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {z8 : R} (hord : ExactOrder S 8 z8) :
    S.mul (S.add z8 (S.neg (pow S z8 7))) (S.add z8 (S.neg (pow S z8 7))) = intMul S (-2) := by
  rw [eighth_root_pow7_eq_neg_pow3 S hz hord, neg_neg_S]
  exact eighth_root_sqrt_neg_two S hz hord

/-! ## Section 4: Conductor `quadConductor` and general cyclotomic quadratic radical theorem -/

/-- Conductor of `ℚ(√d)` for squarefree `d`: `1` if `d = 1`, `|d|` if `d % 4 = 1`, else `4 |d|`. -/
def quadConductor (d : Int) : Nat :=
  if d = 1 then 1 else if d % 4 = 1 then d.natAbs else 4 * d.natAbs

def natProd : List Nat → Nat
  | [] => 1
  | p :: ps => p * natProd ps

theorem natProd_pos :
    ∀ {ps : List Nat}, (∀ p, p ∈ ps → isOddPrime p = true) → 0 < natProd ps
  | [], _ => by decide
  | p :: ps, hall => by
    have hp := (isOddPrime_ge_three (hall p (List.mem_cons.mpr (Or.inl rfl)))).1
    have hps := natProd_pos (fun q hq => hall q (List.mem_cons.mpr (Or.inr hq)))
    exact Nat.mul_pos (by omega) hps

theorem dvd_natProd_of_mem {q : Nat} :
    ∀ {ps : List Nat}, q ∈ ps → q ∣ natProd ps
  | _ :: ps, hmem => by
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact Nat.dvd_mul_right q (natProd ps)
    · exact Nat.dvd_trans (dvd_natProd_of_mem htail) (Nat.dvd_mul_left (natProd ps) _)

/-- Explicit signed prime-factor specification for a nonzero squarefree integer `d`. -/
structure SignedSquarefreeSpec where
  neg : Bool
  has2 : Bool
  oddPrimes : List Nat
  hallOddPrime : ∀ p, p ∈ oddPrimes → isOddPrime p = true
  hnodup : oddPrimes.Nodup

def SignedSquarefreeSpec.absVal (spec : SignedSquarefreeSpec) : Nat :=
  (if spec.has2 then 2 else 1) * natProd spec.oddPrimes

def SignedSquarefreeSpec.val (spec : SignedSquarefreeSpec) : Int :=
  if spec.neg then -(spec.absVal : Int) else (spec.absVal : Int)

theorem spec_val_natAbs (spec : SignedSquarefreeSpec) :
    (spec.val).natAbs = spec.absVal := by
  unfold SignedSquarefreeSpec.val
  cases spec.neg <;> simp [Int.natAbs_neg, Int.natAbs_natCast]

theorem spec_absVal_pos (spec : SignedSquarefreeSpec) : 0 < spec.absVal := by
  unfold SignedSquarefreeSpec.absVal
  have hprod := natProd_pos spec.hallOddPrime
  cases spec.has2 <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.one_mul]
  · exact hprod
  · omega

theorem spec_absVal_dvd_conductor (spec : SignedSquarefreeSpec) :
    spec.absVal ∣ quadConductor spec.val := by
  unfold quadConductor
  rw [spec_val_natAbs]
  if h1 : spec.val = 1 then
    simp only [h1, ↓reduceIte]
    have habs : spec.absVal = 1 := by
      have := spec_val_natAbs spec
      rw [h1] at this
      exact this.symm
    rw [habs]
    exact Nat.dvd_refl 1
  else if h4 : spec.val % 4 = 1 then
    simp only [h1, h4, ↓reduceIte]
    exact Nat.dvd_refl _
  else
    simp only [h1, h4, ↓reduceIte]
    exact Nat.dvd_mul_left spec.absVal 4

def signedPrimeInt (p : Nat) : Int :=
  if p % 4 = 1 then (p : Int) else -(p : Int)

def signedPrimeProd : List Nat → Int
  | [] => 1
  | p :: ps => signedPrimeInt p * signedPrimeProd ps

def oddGaussProd {R : Type} (S : Scalars R) (n : Nat) (w : R) : List Nat → R
  | [] => S.one
  | p :: ps => S.mul (gaussSum S p (pow S w (n / p))) (oddGaussProd S n w ps)

theorem signedPrimeInt_mod4 {p : Nat} (hp : isOddPrime p = true) :
    signedPrimeInt p % 4 = 1 := by
  rcases isOddPrime_ge_three hp with ⟨_, hodd, _⟩
  unfold signedPrimeInt
  if h1 : p % 4 = 1 then
    simp only [h1, ↓reduceIte]
    omega
  else
    have h3 : p % 4 = 3 := by omega
    simp only [h1, ↓reduceIte]
    omega

theorem signedPrimeProd_mod4 :
    ∀ {ps : List Nat}, (∀ p, p ∈ ps → isOddPrime p = true) → signedPrimeProd ps % 4 = 1
  | [], _ => rfl
  | p :: ps, hall => by
    unfold signedPrimeProd
    rw [Int.mul_emod,
        signedPrimeInt_mod4 (hall p (List.mem_cons.mpr (Or.inl rfl))),
        signedPrimeProd_mod4 (fun q hq => hall q (List.mem_cons.mpr (Or.inr hq)))]
    rfl

theorem signedPrimeProd_natAbs :
    ∀ (ps : List Nat), (signedPrimeProd ps).natAbs = natProd ps
  | [] => rfl
  | p :: ps => by
    unfold signedPrimeProd natProd signedPrimeInt
    rw [Int.natAbs_mul, signedPrimeProd_natAbs ps]
    if h1 : p % 4 = 1 then
      simp [h1, Int.natAbs_natCast]
    else
      simp [h1, Int.natAbs_neg, Int.natAbs_natCast]

theorem oddGaussProd_sq {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {n : Nat} {w : R} (hord : ExactOrder S n w) :
    ∀ {ps : List Nat},
      (∀ p, p ∈ ps → isOddPrime p = true) →
      (∀ p, p ∈ ps → p ∣ n) →
      S.mul (oddGaussProd S n w ps) (oddGaussProd S n w ps) = intMul S (signedPrimeProd ps)
  | [], _, _ => by
    simp only [oddGaussProd, signedPrimeProd, S.mul_one, intMul_one]
  | p :: ps, hall, hdvd => by
    have : Std.Associative S.mul := ⟨S.mul_assoc⟩
    have : Std.Commutative S.mul := ⟨S.mul_comm⟩
    have hp := hall p (List.mem_cons.mpr (Or.inl rfl))
    rcases isOddPrime_ge_three hp with ⟨hge3, _, hprime⟩
    have hpn := hdvd p (List.mem_cons.mpr (Or.inl rfl))
    have hsub := exactOrder_subroot S hord (by omega) hpn
    have hgp_sq := prime_gauss_sum_sq S hz hsub
      (euclid_int_of_isPrime hprime) (not_dvd_two_of_isOddPrime hp)
    have hgp_int :
        S.mul (gaussSum S p (pow S w (n / p))) (gaussSum S p (pow S w (n / p))) =
          intMul S (signedPrimeInt p) := by
      rw [hgp_sq, ← natMul_eq_sumTo S p]
      unfold signedPrimeInt
      if h1 : p % 4 = 1 then
        simp only [h1, ↓reduceIte, intMul_nat]
      else
        simp only [h1, ↓reduceIte, intMul_neg, intMul_nat]
    have hrest := oddGaussProd_sq S hz hord
      (fun q hq => hall q (List.mem_cons.mpr (Or.inr hq)))
      (fun q hq => hdvd q (List.mem_cons.mpr (Or.inr hq)))
    unfold oddGaussProd signedPrimeProd
    have hrearr :
        S.mul
          (S.mul (gaussSum S p (pow S w (n / p))) (oddGaussProd S n w ps))
          (S.mul (gaussSum S p (pow S w (n / p))) (oddGaussProd S n w ps)) =
        S.mul
          (S.mul (gaussSum S p (pow S w (n / p))) (gaussSum S p (pow S w (n / p))))
          (S.mul (oddGaussProd S n w ps) (oddGaussProd S n w ps)) := by
      ac_rfl
    rw [hrearr, hgp_int, hrest, intMul_mul]

/-- Explicit cyclotomic element whose square equals `intMul S spec.val` when `quadConductor spec.val ∣ n`. -/
def constructCyclotomicSqrt {R : Type} (S : Scalars R) (n : Nat) (w : R)
    (spec : SignedSquarefreeSpec) : R :=
  let beta := oddGaussProd S n w spec.oddPrimes
  let Pstar := signedPrimeProd spec.oddPrimes
  if spec.val % 4 = 1 then
    beta
  else
    let base :=
      if spec.has2 then
        let z8 := pow S w (n / 8)
        S.mul (S.add z8 (pow S z8 7)) beta
      else
        beta
    let baseVal : Int := (if spec.has2 then (2 : Int) else 1) * Pstar
    if spec.val = baseVal then
      base
    else
      S.mul (pow S w (n / 4)) base

theorem int_eq_or_neg_of_natAbs_eq {x y : Int} (h : x.natAbs = y.natAbs) :
    x = y ∨ x = -y := by
  have hx : x = (x.natAbs : Int) ∨ x = -(x.natAbs : Int) := by omega
  have hy : y = (y.natAbs : Int) ∨ y = -(y.natAbs : Int) := by omega
  omega

/-- General constructive cyclotomic quadratic-radical theorem (`OWE-3850`):
whenever `quadConductor spec.val ∣ n`, `(constructCyclotomicSqrt S n w spec)² = spec.val · 1_S`. -/
theorem cyclotomic_sqrt_of_conductor_dvd {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {n : Nat} {w : R} (hord : ExactOrder S n w)
    (spec : SignedSquarefreeSpec) (hdvd : quadConductor spec.val ∣ n) :
    S.mul (constructCyclotomicSqrt S n w spec) (constructCyclotomicSqrt S n w spec) =
      intMul S spec.val := by
  have : Std.Associative S.mul := ⟨S.mul_assoc⟩
  have : Std.Commutative S.mul := ⟨S.mul_comm⟩
  have habs_dvd : spec.absVal ∣ n := Nat.dvd_trans (spec_absVal_dvd_conductor spec) hdvd
  have hodd_dvd : ∀ p, p ∈ spec.oddPrimes → p ∣ n := by
    intro p hp
    have hp_prod : p ∣ natProd spec.oddPrimes := dvd_natProd_of_mem hp
    have hprod_abs : natProd spec.oddPrimes ∣ spec.absVal := by
      unfold SignedSquarefreeSpec.absVal
      exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans hp_prod (Nat.dvd_trans hprod_abs habs_dvd)
  have hbeta_sq := oddGaussProd_sq S hz hord spec.hallOddPrime hodd_dvd
  have hP_mod4 := signedPrimeProd_mod4 spec.hallOddPrime
  have hP_abs := signedPrimeProd_natAbs spec.oddPrimes
  unfold constructCyclotomicSqrt
  dsimp only
  if hmod1 : spec.val % 4 = 1 then
    simp only [hmod1, ↓reduceIte]
    have hno2 : spec.has2 = false := by
      cases h2b : spec.has2
      · rfl
      · exfalso
        have habs_even : spec.absVal = 2 * natProd spec.oddPrimes := by
          unfold SignedSquarefreeSpec.absVal
          simp [h2b]
        unfold SignedSquarefreeSpec.val at hmod1
        rw [habs_even] at hmod1
        cases hb_neg : spec.neg
        · rw [hb_neg] at hmod1
          simp only [Bool.false_eq_true, ↓reduceIte] at hmod1
          omega
        · rw [hb_neg] at hmod1
          simp only [↓reduceIte] at hmod1
          omega
    have habs_eq : (spec.val).natAbs = (signedPrimeProd spec.oddPrimes).natAbs := by
      rw [spec_val_natAbs, hP_abs]
      unfold SignedSquarefreeSpec.absVal
      simp [hno2]
    rcases int_eq_or_neg_of_natAbs_eq habs_eq with hsame | hopp
    · rw [hbeta_sq, hsame]
    · exfalso
      rw [hopp] at hmod1
      omega
  else
    simp only [hmod1, ↓reduceIte]
    have hne1 : spec.val ≠ 1 := by intro h1; rw [h1] at hmod1; exact hmod1 rfl
    have hcond_eq : quadConductor spec.val = 4 * spec.absVal := by
      unfold quadConductor
      simp only [hne1, hmod1, ↓reduceIte, spec_val_natAbs]
    have h4_dvd_n : 4 ∣ n := by
      rw [hcond_eq] at hdvd
      exact Nat.dvd_trans (Nat.dvd_mul_right 4 spec.absVal) hdvd
    have hz4_sq : S.mul (pow S w (n / 4)) (pow S w (n / 4)) = intMul S (-1) :=
      fourth_root_sq_eq_neg_one S hz (exactOrder_subroot S hord (by omega) h4_dvd_n)
    let Pstar := signedPrimeProd spec.oddPrimes
    let beta := oddGaussProd S n w spec.oddPrimes
    let base :=
      if spec.has2 then
        let z8 := pow S w (n / 8)
        S.mul (S.add z8 (pow S z8 7)) beta
      else
        beta
    let baseVal : Int := (if spec.has2 then (2 : Int) else 1) * Pstar
    have hbase_sq : S.mul base base = intMul S baseVal := by
      cases h2b : spec.has2
      · simp only [base, baseVal, h2b, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
        exact hbeta_sq
      · simp only [base, baseVal, h2b, ↓reduceIte]
        have h8_dvd_n : 8 ∣ n := by
          rw [hcond_eq] at hdvd
          unfold SignedSquarefreeSpec.absVal at hdvd
          simp only [h2b, ↓reduceIte] at hdvd
          have h8 : 8 * natProd spec.oddPrimes = 4 * (2 * natProd spec.oddPrimes) := by omega
          rw [← h8] at hdvd
          exact Nat.dvd_trans (Nat.dvd_mul_right 8 _) hdvd
        have hs2 := eighth_root_sqrt_two S hz (exactOrder_subroot S hord (by omega) h8_dvd_n)
        have hrearr :
            S.mul
              (S.mul (S.add (pow S w (n / 8)) (pow S (pow S w (n / 8)) 7)) beta)
              (S.mul (S.add (pow S w (n / 8)) (pow S (pow S w (n / 8)) 7)) beta) =
            S.mul
              (S.mul (S.add (pow S w (n / 8)) (pow S (pow S w (n / 8)) 7))
                     (S.add (pow S w (n / 8)) (pow S (pow S w (n / 8)) 7)))
              (S.mul beta beta) := by
          ac_rfl
        rw [hrearr, hs2, hbeta_sq, intMul_mul]
    have hbase_abs : (spec.val).natAbs = baseVal.natAbs := by
      rw [spec_val_natAbs]
      simp only [baseVal, Int.natAbs_mul, Pstar, hP_abs]
      unfold SignedSquarefreeSpec.absVal
      cases spec.has2 <;> rfl
    change S.mul (if spec.val = baseVal then base else S.mul (pow S w (n / 4)) base)
                 (if spec.val = baseVal then base else S.mul (pow S w (n / 4)) base) =
      intMul S spec.val
    if hsame : spec.val = baseVal then
      rw [if_pos hsame, hsame]
      exact hbase_sq
    else
      rw [if_neg hsame]
      rcases int_eq_or_neg_of_natAbs_eq hbase_abs with heq | hneg
      · exact False.elim (hsame heq)
      · have hrearr :
            S.mul (S.mul (pow S w (n / 4)) base) (S.mul (pow S w (n / 4)) base) =
              S.mul (S.mul (pow S w (n / 4)) (pow S w (n / 4))) (S.mul base base) := by
          ac_rfl
        rw [hrearr, hz4_sq, hbase_sq, intMul_mul]
        have hm1 : (-1 : Int) * baseVal = spec.val := by omega
        rw [hm1]

/-- Existential corollary of `cyclotomic_sqrt_of_conductor_dvd`. -/
theorem cyclotomic_sqrt_exists_of_conductor_dvd {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {n : Nat} {w : R} (hord : ExactOrder S n w)
    (spec : SignedSquarefreeSpec) (hdvd : quadConductor spec.val ∣ n) :
    ∃ α : R, S.mul α α = intMul S spec.val :=
  ⟨constructCyclotomicSqrt S n w spec, cyclotomic_sqrt_of_conductor_dvd S hz hord spec hdvd⟩

/-- Computable scaled square-root witness for `d = spec.val * s²`. -/
def constructCyclotomicSqrtScaled {R : Type} (S : Scalars R) (n : Nat) (w : R)
    (spec : SignedSquarefreeSpec) (s : Int) : R :=
  if s = 0 then S.zero else S.mul (intMul S s) (constructCyclotomicSqrt S n w spec)

/-- Square-factor scaling corollary (`d = spec.val * s²`). -/
theorem cyclotomic_sqrt_scaled {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {n : Nat} {w : R} (hord : ExactOrder S n w)
    (spec : SignedSquarefreeSpec) (s : Int)
    (hdvd : s = 0 ∨ quadConductor spec.val ∣ n) :
    ∃ α : R, S.mul α α = intMul S (spec.val * (s * s)) := by
  have : Std.Associative S.mul := ⟨S.mul_assoc⟩
  have : Std.Commutative S.mul := ⟨S.mul_comm⟩
  refine ⟨constructCyclotomicSqrtScaled S n w spec s, ?_⟩
  unfold constructCyclotomicSqrtScaled
  if hs0 : s = 0 then
    subst hs0
    simp only [↓reduceIte, MassKeeping.mul_zero, Int.mul_zero, intMul_zero]
  else
    simp only [hs0, ↓reduceIte]
    rcases hdvd with hbad | hcond
    · exact False.elim (hs0 hbad)
    · have hrearr :
          S.mul (S.mul (intMul S s) (constructCyclotomicSqrt S n w spec))
                (S.mul (intMul S s) (constructCyclotomicSqrt S n w spec)) =
          S.mul (constructCyclotomicSqrt S n w spec)
                (S.mul (constructCyclotomicSqrt S n w spec)
                       (S.mul (intMul S s) (intMul S s))) := by
        ac_rfl
      have hrearr2 :
          S.mul (constructCyclotomicSqrt S n w spec)
                (S.mul (constructCyclotomicSqrt S n w spec)
                       (S.mul (intMul S s) (intMul S s))) =
          S.mul (S.mul (constructCyclotomicSqrt S n w spec) (constructCyclotomicSqrt S n w spec))
                (S.mul (intMul S s) (intMul S s)) :=
        (S.mul_assoc _ _ _).symm
      rw [hrearr, hrearr2, cyclotomic_sqrt_of_conductor_dvd S hz hord spec hcond,
          intMul_mul, intMul_mul]

/-! ## Section 5: Concrete fixtures (`d = -3, 5, 2, -2, -1`) -/

def specNeg3 : SignedSquarefreeSpec where
  neg := true
  has2 := false
  oddPrimes := [3]
  hallOddPrime := by decide
  hnodup := by decide

def spec5 : SignedSquarefreeSpec where
  neg := false
  has2 := false
  oddPrimes := [5]
  hallOddPrime := by decide
  hnodup := by decide

def spec2 : SignedSquarefreeSpec where
  neg := false
  has2 := true
  oddPrimes := []
  hallOddPrime := by decide
  hnodup := by decide

def specNeg2 : SignedSquarefreeSpec where
  neg := true
  has2 := true
  oddPrimes := []
  hallOddPrime := by decide
  hnodup := by decide

def specNeg1 : SignedSquarefreeSpec where
  neg := true
  has2 := false
  oddPrimes := []
  hallOddPrime := by decide
  hnodup := by decide

theorem fixture_sqrt_neg3_n3 :
    specNeg3.val = -3 ∧ quadConductor specNeg3.val = 3 ∧
    FiniteFieldGaussNormFixture.eisensteinStar.toScalars.mul
      (constructCyclotomicSqrt FiniteFieldGaussNormFixture.eisensteinStar.toScalars
        3 (FiniteFieldGaussNormFixture.omegaPow 1) specNeg3)
      (constructCyclotomicSqrt FiniteFieldGaussNormFixture.eisensteinStar.toScalars
        3 (FiniteFieldGaussNormFixture.omegaPow 1) specNeg3) =
    intMul FiniteFieldGaussNormFixture.eisensteinStar.toScalars (-3) := by
  have hord : ExactOrder FiniteFieldGaussNormFixture.eisensteinStar.toScalars
      3 (FiniteFieldGaussNormFixture.omegaPow 1) := {
    pos := by omega
    period := by decide
    exact := fun j hj1 hj2 => by
      have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl <;> decide
  }
  refine ⟨rfl, rfl, ?_⟩
  exact cyclotomic_sqrt_of_conductor_dvd
    FiniteFieldGaussNormFixture.eisensteinStar.toScalars
    FiniteFieldGaussNormFixture.eisenstein_nzd hord specNeg3 (Nat.dvd_refl 3)

theorem fixture_sqrt_5_n5 :
    spec5.val = 5 ∧ quadConductor spec5.val = 5 ∧
    S11.mul (constructCyclotomicSqrt S11 5 (3 : Fin 11) spec5)
            (constructCyclotomicSqrt S11 5 (3 : Fin 11) spec5) =
      intMul S11 5 := by
  have hnzd : NoZeroDivisors S11 := fun a b h => by revert a b h; decide
  have hord : ExactOrder S11 5 (3 : Fin 11) := {
    pos := by omega
    period := by decide
    exact := fun j hj1 hj2 => by
      have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
  }
  refine ⟨rfl, rfl, ?_⟩
  exact cyclotomic_sqrt_of_conductor_dvd S11 hnzd hord spec5 (Nat.dvd_refl 5)

def S17 : Scalars (Fin 17) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := fun a => -a
  add_assoc := by decide +kernel
  add_comm := by decide +kernel
  add_zero := by decide
  add_neg := by decide
  mul_assoc := by decide +kernel
  mul_comm := by decide +kernel
  mul_one := by decide
  mul_add := by decide +kernel

theorem s17_nzd : NoZeroDivisors S17 := fun a b h => by
  revert a b h
  decide +kernel

theorem s17_exact8 : ExactOrder S17 8 (2 : Fin 17) where
  pos := by omega
  period := by decide
  exact := fun j hj1 hj2 => by
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem fixture_sqrt_2_neg2_neg1_n8 :
    S17.mul (constructCyclotomicSqrt S17 8 (2 : Fin 17) spec2)
            (constructCyclotomicSqrt S17 8 (2 : Fin 17) spec2) = intMul S17 2 ∧
    S17.mul (constructCyclotomicSqrt S17 8 (2 : Fin 17) specNeg2)
            (constructCyclotomicSqrt S17 8 (2 : Fin 17) specNeg2) = intMul S17 (-2) ∧
    S17.mul (constructCyclotomicSqrt S17 8 (2 : Fin 17) specNeg1)
            (constructCyclotomicSqrt S17 8 (2 : Fin 17) specNeg1) = intMul S17 (-1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact cyclotomic_sqrt_of_conductor_dvd S17 s17_nzd s17_exact8 spec2 (Nat.dvd_refl 8)
  · exact cyclotomic_sqrt_of_conductor_dvd S17 s17_nzd s17_exact8 specNeg2 (Nat.dvd_refl 8)
  · exact cyclotomic_sqrt_of_conductor_dvd S17 s17_nzd s17_exact8 specNeg1 ⟨2, rfl⟩

/-! ## Section 6: Necessity countermodel `√3 ∉ ℚ(ζ₆) = ℚ(ω)` (`d = 3`, `n = 6`) -/

/-- `ζ₆ = 1 + ω = ⟨1, 1⟩` has exact order `6` in `ℤ[ω]`, so `ℚ(ζ₆) = ℚ(ω)`. -/
theorem zeta6_exactOrder_eisenstein :
    ExactOrder FiniteFieldGaussNormFixture.eisensteinStar.toScalars 6 ⟨1, 1⟩ where
  pos := by omega
  period := by decide
  exact := fun j hj1 hj2 => by
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem conductor_three_not_dvd_six :
    (3 : Nat) ∣ 6 ∧ quadConductor 3 = 12 ∧ ¬ (quadConductor 3 ∣ 6) := by
  decide

theorem nat_sq_ne_three_mul_sq_aux :
    ∀ (fuel a b : Nat), b ≤ fuel → 0 < b → a * a ≠ 3 * (b * b)
  | 0, _, b, hle, hb => by omega
  | fuel + 1, a, b, hle, hb => by
    intro heq
    have ha3 : a % 3 = 0 := by
      have hm : (a * a) % 3 = (3 * (b * b)) % 3 := congrArg (· % 3) heq
      rw [Nat.mul_mod] at hm
      have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact h0
      · rw [h1] at hm; omega
      · rw [h2] at hm; omega
    let a' := a / 3
    have ha_eq : a = 3 * a' := by omega
    have heq9 : 9 * (a' * a') = 3 * (b * b) := by
      have h9 : (3 * a') * (3 * a') = 9 * (a' * a') := by
        calc
          (3 * a') * (3 * a') = 3 * (a' * (3 * a')) := Nat.mul_assoc 3 a' (3 * a')
          _ = 3 * (3 * (a' * a')) := by rw [Nat.mul_left_comm a' 3 a']
          _ = 9 * (a' * a') := (Nat.mul_assoc 3 3 (a' * a')).symm
      rw [← h9, ← ha_eq]
      exact heq
    have heq2 : b * b = 3 * (a' * a') := by omega
    have ha'_pos : 0 < a' := by
      if h0 : a' = 0 then
        rw [h0] at heq2
        have hb0 : b * b = 0 := heq2
        have hbpos : 0 < b * b := Nat.mul_pos hb hb
        omega
      else
        omega
    have ha'_lt_b : a' < b := by
      if hge : b ≤ a' then
        have hsq_le : b * b ≤ a' * a' := Nat.mul_le_mul hge hge
        have hsq_pos : 0 < a' * a' := Nat.mul_pos ha'_pos ha'_pos
        omega
      else
        omega
    exact nat_sq_ne_three_mul_sq_aux fuel b a' (by omega) ha'_pos heq2

theorem int_natAbs_sq_eq (x : Int) : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := by
  if hx : 0 ≤ x then
    have hcast : ((x.natAbs : Nat) : Int) = x := Int.natAbs_of_nonneg hx
    rw [Int.natCast_mul, hcast]
  else
    have hnx : 0 ≤ -x := by omega
    have hcast : (((-x).natAbs : Nat) : Int) = -x := Int.natAbs_of_nonneg hnx
    rw [← Int.natAbs_neg x, Int.natCast_mul, hcast, Int.neg_mul_neg]

theorem int_sq_ne_three_mul_sq {a c : Int} (hc : c ≠ 0) :
    a * a ≠ 3 * (c * c) := by
  intro heq
  have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hnat : a.natAbs * a.natAbs = 3 * (c.natAbs * c.natAbs) := by
    have hint :
        ((a.natAbs * a.natAbs : Nat) : Int) =
          ((3 * (c.natAbs * c.natAbs) : Nat) : Int) :=
      calc
        ((a.natAbs * a.natAbs : Nat) : Int) = a * a := int_natAbs_sq_eq a
        _ = 3 * (c * c) := heq
        _ = 3 * ((c.natAbs * c.natAbs : Nat) : Int) := by rw [int_natAbs_sq_eq c]
        _ = ((3 * (c.natAbs * c.natAbs) : Nat) : Int) := (Int.natCast_mul 3 _).symm
    omega
  exact nat_sq_ne_three_mul_sq_aux c.natAbs a.natAbs c.natAbs (Nat.le_refl _) hc_pos hnat

/-- Necessity countermodel (`√3 ∉ ℚ(ζ₆) = ℚ(ω)`): for every `z ∈ ℤ[ω]` and `c ≠ 0`,
`z² ≠ 3 c²`, obstructing the naive hypothesis `|d| ∣ n` at `d = 3, n = 6`. -/
theorem sqrt3_not_in_q_omega (z : FiniteFieldGaussNormFixture.Eisenstein)
    (c : Int) (hc : c ≠ 0) :
    FiniteFieldGaussNormFixture.eMul z z ≠ ⟨3 * (c * c), 0⟩ := by
  cases z with | mk a b =>
  intro heq
  simp only [FiniteFieldGaussNormFixture.eMul,
    FiniteFieldGaussNormFixture.Eisenstein.mk.injEq] at heq
  rcases heq with ⟨hre, him⟩
  have hfac : b * (2 * a - b) = 0 := by
    rw [Int.mul_sub]
    have hba : b * (2 * a) = a * b + b * a := by
      calc
        b * (2 * a) = 2 * (b * a) := by rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc]
        _ = b * a + b * a := Int.two_mul (b * a)
        _ = a * b + b * a := by rw [Int.mul_comm b a]
    omega
  rcases Int.mul_eq_zero.mp hfac with hb0 | hb2a
  · subst hb0
    simp only [Int.zero_mul, Int.sub_zero] at hre
    exact int_sq_ne_three_mul_sq hc hre
  · have hb_eq : b = 2 * a := by omega
    rw [hb_eq] at hre
    have h4a : (2 * a) * (2 * a) = 4 * (a * a) := by
      calc
        (2 * a) * (2 * a) = 2 * (a * (2 * a)) := Int.mul_assoc 2 a (2 * a)
        _ = 2 * (2 * (a * a)) := by rw [Int.mul_left_comm a 2 a]
        _ = 4 * (a * a) := (Int.mul_assoc 2 2 (a * a)).symm
    rw [h4a] at hre
    have ha_nn := FiniteFieldGaussNormFixture.sq_nonneg_int a
    have hc_nn := FiniteFieldGaussNormFixture.sq_nonneg_int c
    have hc2_zero : c * c = 0 := by omega
    exact hc (FiniteFieldGaussNormFixture.sq_eq_zero_int c hc2_zero)

/-- Rational-fraction coordinate form of `√3 ∉ ℚ(ω)`:
no fractions `an / ad` and `bn / bd` (`ad ≠ 0`, `bd ≠ 0`) satisfy `(an/ad + (bn/bd) ω)² = 3`. -/
theorem sqrt3_not_in_q_omega_rat (an ad bn bd : Int) (had : ad ≠ 0) (hbd : bd ≠ 0) :
    ¬ ((an * bd) * (an * bd) - (bn * ad) * (bn * ad) = 3 * ((ad * bd) * (ad * bd)) ∧
       2 * (an * bd) * (bn * ad) - (bn * ad) * (bn * ad) = 0) := by
  rintro ⟨hre, him⟩
  have hc : ad * bd ≠ 0 := Int.mul_ne_zero had hbd
  apply sqrt3_not_in_q_omega ⟨an * bd, bn * ad⟩ (ad * bd) hc
  simp only [FiniteFieldGaussNormFixture.eMul,
    FiniteFieldGaussNormFixture.Eisenstein.mk.injEq]
  refine ⟨hre, ?_⟩
  have htwo : 2 * (an * bd) * (bn * ad) =
      (an * bd) * (bn * ad) + (bn * ad) * (an * bd) := by
    rw [Int.two_mul, Int.add_mul, Int.mul_comm (bn * ad) (an * bd)]
  omega

/-! ## Section 7: Bounded least missing quadratic prime (`first_missing_quadratic_prime(120) = 7`) -/

def searchMissingPrime (n start : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if isPrimeNat start && !decide (quadConductor (start : Int) ∣ n) then
      some start
    else
      searchMissingPrime n (start + 1) fuel

/-- Bounded search for the least prime `p` with `ℚ(√p) ⊄ ℚ(ζ_n)` (`¬ quadConductor p ∣ n`),
matching `engine_number_theory::cyclotomic_field::first_missing_quadratic_prime`. -/
def firstMissingQuadraticPrime (n budget : Nat) : Option Nat :=
  if n = 0 then none else searchMissingPrime n 2 budget

theorem searchMissingPrime_spec {n : Nat} :
    ∀ {fuel start p : Nat},
      searchMissingPrime n start fuel = some p →
      start ≤ p ∧ isPrimeNat p = true ∧ ¬ (quadConductor (p : Int) ∣ n) ∧
      ∀ q, start ≤ q → q < p → isPrimeNat q = true → quadConductor (q : Int) ∣ n
  | 0, _, _, h => by cases h
  | fuel + 1, start, p, h => by
    unfold searchMissingPrime at h
    if hhit : (isPrimeNat start && !decide (quadConductor (start : Int) ∣ n)) = true then
      rw [hhit] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      rcases Bool.and_eq_true_iff.mp hhit with ⟨hpr, hnd⟩
      have hndvd : ¬ (quadConductor (start : Int) ∣ n) := by
        intro hd
        have : decide (quadConductor (start : Int) ∣ n) = true := decide_eq_true hd
        rw [this] at hnd
        cases hnd
      exact ⟨Nat.le_refl _, hpr, hndvd, fun q hle hlt _ => by omega⟩
    else
      have hfalse : (isPrimeNat start && !decide (quadConductor (start : Int) ∣ n)) = false :=
        Bool.eq_false_iff.mpr hhit
      rw [hfalse] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases searchMissingPrime_spec h with ⟨hle, hpr, hndvd, hprev⟩
      refine ⟨by omega, hpr, hndvd, ?_⟩
      intro q hq_le hq_lt hq_pr
      if hqs : q = start then
        subst hqs
        rw [hq_pr, Bool.true_and] at hfalse
        cases hd : decide (quadConductor (q : Int) ∣ n)
        · rw [hd] at hfalse; cases hfalse
        · exact of_decide_eq_true hd
      else
        exact hprev q (by omega) hq_lt hq_pr

/-- Soundness and minimality specification for `firstMissingQuadraticPrime`. -/
theorem firstMissingQuadraticPrime_spec {n budget p : Nat}
    (h : firstMissingQuadraticPrime n budget = some p) :
    0 < n ∧ isPrimeNat p = true ∧ ¬ (quadConductor (p : Int) ∣ n) ∧
    ∀ q, q < p → isPrimeNat q = true → quadConductor (q : Int) ∣ n := by
  unfold firstMissingQuadraticPrime at h
  if hn0 : n = 0 then
    rw [hn0] at h
    cases h
  else
    simp only [hn0, ↓reduceIte] at h
    rcases searchMissingPrime_spec h with ⟨_, hpr, hndvd, hprev⟩
    refine ⟨by omega, hpr, hndvd, ?_⟩
    intro q hq_lt hq_pr
    exact hprev q (isPrimeNat_ge_two hq_pr) hq_lt hq_pr

/-- Headline census witness from `OWE-3850`: `first_missing_quadratic_prime(120) = 7`. -/
theorem first_missing_quadratic_prime_120_eq_7 :
    firstMissingQuadraticPrime 120 100 = some 7 := by
  decide

theorem first_missing_quadratic_prime_controls :
    firstMissingQuadraticPrime 240 100 = some 7 ∧
    firstMissingQuadraticPrime 480 100 = some 7 ∧
    firstMissingQuadraticPrime 840 100 = some 11 ∧
    firstMissingQuadraticPrime 0 100 = none := by
  decide

end PhaseKernels.CyclotomicQuadraticSqrt

#print axioms PhaseKernels.CyclotomicQuadraticSqrt.intMul_mul
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.euclid_nat_of_isPrime
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.euclid_int_of_isPrime
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.exactOrder_subroot
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.fourth_root_sq_eq_neg_one
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.eighth_root_sqrt_two
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.eighth_root_sqrt_two_sub
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.eighth_root_sqrt_neg_two
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.eighth_root_sqrt_neg_two_sub
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.cyclotomic_sqrt_of_conductor_dvd
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.cyclotomic_sqrt_exists_of_conductor_dvd
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.cyclotomic_sqrt_scaled
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.fixture_sqrt_neg3_n3
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.fixture_sqrt_5_n5
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.fixture_sqrt_2_neg2_neg1_n8
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.zeta6_exactOrder_eisenstein
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.int_sq_ne_three_mul_sq
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.sqrt3_not_in_q_omega
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.sqrt3_not_in_q_omega_rat
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.firstMissingQuadraticPrime_spec
#print axioms PhaseKernels.CyclotomicQuadraticSqrt.first_missing_quadratic_prime_120_eq_7
