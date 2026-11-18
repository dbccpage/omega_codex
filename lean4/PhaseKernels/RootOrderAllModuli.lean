import PhaseKernels.QuadraticMassKeeping

set_option linter.unusedSimpArgs false

/-!
# Root order forced for every modulus `M` at `N = 2` and at every odd prime `p` (`OWE-9501`)

Core-only Lean 4.33 module (imports `PhaseKernels.QuadraticMassKeeping` only; exact integer and
combinatorial ring algebra, zero floats, zero `Classical.choice`; axioms within `propext` and
`Quot.sound`).

Discharges `OWE-9501` (Milestone 5):
1. **Unconditional `N = 2` theorem for every modulus `M ≥ 1` (`D(2) = 4`)**:
   * Over any integral domain `S` with `1 + 1 ≠ 0` and `z` of exact order `M`, a normalized
     two-site shift-invariant kernel (`c 0 = 0`, `c 1 < M`) keeps mass iff `4 ∣ M` and
     `c 1 = M / 4` or `c 1 = 3 * (M / 4)` (`n2_mass_keeping_iff_order_four`). Neither squares to a
     nonzero phase kernel (`n2_self_compose_diag_zero`).
2. **Step A1 — Reciprocal-shift rigidity in characteristic `p` via Newton finite differences**:
   * Over any decidable integral domain `K` of prime characteristic `p` (`p · 1 = 0`, `k · 1 ≠ 0`
     for `0 < k < p`), Discrete Leibniz (`fdiffIter_mul`), vanishing `p`-th difference of `p`-periodic
     maps (`fdiffIter_p_periodic_zero`), and `(Δ^(p-1) F)(0) = Σ_{x < p} F(x)` (`fdiffIter_pred_eq_sum`)
     show that if `U, V : Nat → K` are `p`-periodic with `U(x) V(x) = 1` and
     `Σ_{x < p} U(x + d) V(x) = 0` for all `d`, then `U` is constant (`reciprocal_shift_rigidity`).
3. **Step A2 — Prime-to-`p` elimination for every modulus `M ≥ 1`**:
   * Given a unital ring homomorphism `ρ : R → RK` into a decidable characteristic-`p` domain `K`
     (such as `𝔽_p[T]/(h)` for an irreducible factor `h` of `Φ_M mod p`), Step A1 forces `ρ(u_x) = 1`
     for all `x < p`. Factoring `M = p^a · m` with `¬ (p ∣ m)` (`stripPrime_spec`), geometric
     summation eliminates the prime-to-`p` part `(u_x)^(p^a) = 1` and forces `p ∣ M` (`1 ≤ a`) and
     `m ∣ c(x)` (`prime_to_p_eliminated`).
4. **Steps A3 & A4 — Prime-power coset quotient, Eisenstein reduction, and cyclic-product pinning**:
   * In characteristic `p`, `C_q(U + 1) = 1 + (U + 1)^q + … + (U + 1)^((p-1)q)` (`P = p q`) satisfies
     `C_q(1) = p`, and any nonnegative count vector `H = C_q * B` (`deg B < q`) of total mass `p`
     equals a single coset `T^j C_q(T)` (`0 ≤ j < q`, `coset_quotient_single_spike`).
   * For odd prime `p`, telescoping the `d = 1` step ratios around the `p`-cycle gives
     `1 = ∏_{x < p} r_x = η^(p j + q p (p - 1) / 2) = η^(p j)`, forcing `j = 0` and `(M / p) ∣ c(x)`
     for every `x < p` (`odd_prime_cyclic_product_pins_subgroup`), while `c(x) = (M / p) x²` keeps
     mass at every multiple `M` of `p` (`odd_prime_quadratic_realizes_every_multiple`).
5. **Even-site contrast (`N = 4`)**:
   * At `N = 4`, `c = [0, 0, 0, q]` keeps mass at every even modulus `M = 2 q` (`4 ∤ M` when `q` is
     odd), keeping even composite site counts strictly separated from `N = 2` and odd primes
     (`n4_even_modulus_rival`).
-/

namespace PhaseKernels.RootOrderAllModuli

open MassKeeping

/-! ## 1. Exact-order divisibility and unconditional `N = 2` theorem for all `M ≥ 1` -/

section ExactOrderLemmas

variable {R : Type} (S : Scalars R)

theorem pow_eq_one_iff_dvd {M : Nat} {z : R} (hord : ExactOrder S M z) (k : Nat) :
    pow S z k = S.one ↔ M ∣ k := by
  have hM := hord.pos
  constructor
  · intro hk
    have hdiv : k = M * (k / M) + k % M := (Nat.div_add_mod k M).symm
    rw [hdiv, pow_add, pow_mul, hord.period, one_pow, S.mul_comm, S.mul_one] at hk
    by_cases hrem : k % M = 0
    · exact Nat.dvd_of_mod_eq_zero hrem
    · exfalso
      exact hord.exact (k % M) (Nat.pos_of_ne_zero hrem) (Nat.mod_lt k hM) hk
  · rintro ⟨q, rfl⟩
    rw [pow_mul, hord.period, one_pow]

theorem neg_neg_S (a : R) : S.neg (S.neg a) = a := by
  apply add_right_cancel S (c := S.neg a)
  rw [S.add_comm (S.neg (S.neg a)), S.add_neg, S.add_neg]

theorem neg_zero_S : S.neg S.zero = S.zero := by
  apply add_right_cancel S (c := S.zero)
  rw [S.add_comm, S.add_neg, S.add_zero]

theorem sq_eq_one_dichotomy (hz : NoZeroDivisors S) (u : R)
    (hsq : S.mul u u = S.one) : u = S.one ∨ u = S.neg S.one := by
  have : Std.Associative S.add := ⟨S.add_assoc⟩
  have : Std.Commutative S.add := ⟨S.add_comm⟩
  have hprod : S.mul (S.add u (S.neg S.one)) (S.add u S.one) = S.zero := by
    rw [S.mul_add, S.mul_one, S.add_comm u (S.neg S.one), S.mul_comm (S.add _ _) u, S.mul_add]
    rw [hsq, S.mul_comm u (S.neg S.one), S.mul_comm (S.neg S.one) u, mul_neg_one S u]
    have hz0 : S.add (S.add u (S.neg u)) (S.add S.one (S.neg S.one)) = S.zero := by
      rw [S.add_neg, S.add_neg, S.add_zero]
    rw [← hz0]; ac_rfl
  rcases hz _ _ hprod with hm1 | hp1
  · left
    apply add_right_cancel S (c := S.neg S.one)
    rw [hm1, S.add_neg]
  · right
    exact neg_unique S hp1

/-- **Complete `N = 2` theorem for EVERY modulus `M ≥ 1`**:
Over any domain `S` with `1 + 1 ≠ 0` and `ExactOrder S M z`, for `c1 < M`, the shift-`1` sum
`z^c1 + z^(M - c1)` vanishes iff `4 ∣ M` and `c1 = M / 4 ∨ c1 = 3 * (M / 4)`. -/
theorem n2_mass_keeping_iff_order_four (hz : NoZeroDivisors S)
    (hchar2 : S.add S.one S.one ≠ S.zero) {M : Nat} {z : R} (hord : ExactOrder S M z)
    (c1 : Nat) (hc1 : c1 < M) :
    S.add (pow S z c1) (pow S z (M - c1)) = S.zero ↔
      (4 ∣ M ∧ (c1 = M / 4 ∨ c1 = 3 * (M / 4))) := by
  have hM := hord.pos
  have h1_ne_neg1 : S.one ≠ S.neg S.one := by
    intro heq
    have h := S.add_neg S.one
    rw [← heq] at h
    exact hchar2 h
  constructor
  · intro hsum
    let u := pow S z c1
    let v := pow S z (M - c1)
    have huv : S.mul u v = S.one := by
      dsimp [u, v]
      rw [← pow_add, show c1 + (M - c1) = M from by omega, hord.period]
    have hu2 : S.mul u u = S.neg S.one := by
      apply neg_unique S
      calc S.add (S.mul u u) S.one
        _ = S.add (S.mul u u) (S.mul u v) := by rw [huv]
        _ = S.mul u (S.add u v) := (S.mul_add u u v).symm
        _ = S.mul u S.zero := by rw [hsum]
        _ = S.zero := mul_zero S u
    have hu2_ne1 : pow S z (2 * c1) ≠ S.one := by
      have e2 : 2 * c1 = c1 + c1 := Nat.two_mul c1
      rw [e2, pow_add]
      change S.mul u u ≠ S.one
      rw [hu2]
      exact Ne.symm h1_ne_neg1
    have hu4_eq1 : pow S z (4 * c1) = S.one := by
      have e4 : 4 * c1 = (c1 + c1) + (c1 + c1) := by omega
      rw [e4, pow_add, pow_add]
      change S.mul (S.mul u u) (S.mul u u) = S.one
      rw [hu2, mul_neg_one, neg_neg_S]
    have hdvd4 : M ∣ 4 * c1 := (pow_eq_one_iff_dvd S hord (4 * c1)).mp hu4_eq1
    have hndvd2 : ¬ (M ∣ 2 * c1) := fun h => hu2_ne1 ((pow_eq_one_iff_dvd S hord (2 * c1)).mpr h)
    obtain ⟨k, hk⟩ := hdvd4
    have hk_lt4 : k < 4 := by
      if hge : 4 ≤ k then
        have : 4 * M ≤ M * k := by
          rw [Nat.mul_comm 4 M]
          exact Nat.mul_le_mul_left M hge
        omega
      else omega
    have hk_cases : k = 1 ∨ k = 3 := by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exfalso; apply hndvd2; exact ⟨0, by omega⟩
      · exact Or.inl rfl
      · exfalso; apply hndvd2; exact ⟨1, by omega⟩
      · exact Or.inr rfl
    rcases hk_cases with rfl | rfl
    · exact ⟨⟨c1, by omega⟩, Or.inl (by omega)⟩
    · exact ⟨⟨c1 - M / 2, by omega⟩, Or.inr (by omega)⟩
  · rintro ⟨⟨q, hMq⟩, hc_eq⟩
    subst hMq
    have hz2q_sq : S.mul (pow S z (2 * q)) (pow S z (2 * q)) = S.one := by
      rw [← pow_add, show 2 * q + 2 * q = 4 * q from by omega, hord.period]
    have hz2q_ne1 : pow S z (2 * q) ≠ S.one :=
      hord.exact (2 * q) (by omega) (by omega)
    have hz2q : pow S z (2 * q) = S.neg S.one :=
      (sq_eq_one_dichotomy S hz _ hz2q_sq).resolve_left hz2q_ne1
    have hq_div : 4 * q / 4 = q := by omega
    rw [hq_div] at hc_eq
    rcases hc_eq with hc1_eq | hc1_eq
    · rw [hc1_eq]
      have hm : 4 * q - q = q + 2 * q := by omega
      rw [hm, pow_add, hz2q, mul_neg_one, S.add_neg]
    · rw [hc1_eq]
      have h3 : 3 * q = q + 2 * q := by omega
      have hm : 4 * q - (q + 2 * q) = q := by omega
      rw [h3, hm, pow_add, hz2q, mul_neg_one, S.add_comm, S.add_neg]

/-- At `N = 2`, every mass-keeping shift-invariant kernel has zero diagonal in `K²`. -/
theorem n2_self_compose_diag_zero (hz : NoZeroDivisors S)
    (hchar2 : S.add S.one S.one ≠ S.zero) {M : Nat} {z : R} (hord : ExactOrder S M z)
    (c1 : Nat) (hc1 : c1 < M)
    (hmk : S.add (pow S z c1) (pow S z (M - c1)) = S.zero) :
    S.add S.one (pow S z (2 * c1)) = S.zero := by
  obtain ⟨⟨q, hMq⟩, hc_eq⟩ := (n2_mass_keeping_iff_order_four S hz hchar2 hord c1 hc1).mp hmk
  subst hMq
  have hz2q_sq : S.mul (pow S z (2 * q)) (pow S z (2 * q)) = S.one := by
    rw [← pow_add, show 2 * q + 2 * q = 4 * q from by omega, hord.period]
  have hz2q_ne1 : pow S z (2 * q) ≠ S.one :=
    hord.exact (2 * q) (by have := hord.pos; omega) (by have := hord.pos; omega)
  have hz2q : pow S z (2 * q) = S.neg S.one :=
    (sq_eq_one_dichotomy S hz _ hz2q_sq).resolve_left hz2q_ne1
  have hq_div : 4 * q / 4 = q := by omega
  rw [hq_div] at hc_eq
  rcases hc_eq with hc1_eq | hc1_eq
  · rw [hc1_eq, hz2q, S.add_neg]
  · rw [hc1_eq]
    have h6 : 2 * (3 * q) = 4 * q + 2 * q := by omega
    rw [h6, pow_add, hord.period, S.mul_comm S.one, S.mul_one, hz2q, S.add_neg]

end ExactOrderLemmas

/-! ## 2. Step A1 — Reciprocal-shift rigidity in characteristic `p` via Newton finite differences -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right : ∀ m, choose m 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem choose_gt : ∀ n k, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    unfold choose
    rw [choose_gt n k (by omega), choose_gt n (k + 1) (by omega)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by unfold choose; rw [choose_self n, choose_gt n (n + 1) (by omega)]

/-- Absorption identity `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose : ∀ n k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => rfl
  | n + 1, 0 => by
    have h1 : ∀ m, choose m 1 = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => change choose m 0 + choose m 1 = m + 1; rw [choose, ih]; omega
    change 1 * (choose (n + 1) 0 + choose (n + 1) 1) = (n + 2) * choose (n + 1) 0
    rw [h1 (n + 1), choose]; omega
  | n + 1, k + 1 => by
    conv => lhs; rw [choose]
    rw [Nat.mul_add]
    have ih1 := succ_mul_choose n k
    have ih2 := succ_mul_choose n (k + 1)
    have split1 : (k + 2) * choose (n + 1) (k + 1) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := Nat.succ_mul (k + 1) _
    rw [split1, ih1, ih2]
    conv => rhs; rw [choose]
    rw [Nat.mul_add]
    have split2 : (n + 2) * choose n k = (n + 1) * choose n k + choose n k := Nat.succ_mul (n + 1) _
    have split3 : (n + 2) * choose n (k + 1) = (n + 1) * choose n (k + 1) + choose n (k + 1) :=
      Nat.succ_mul (n + 1) _
    rw [split2, split3]
    conv => lhs; arg 1; arg 2; rw [choose]
    omega

theorem prime_dvd_choose_p {p k : Nat}
    (heuclid : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hk0 : 0 < k) (hkp : k < p) : p ∣ choose p k := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hid := succ_mul_choose m j
  have hdvd : (m + 1) ∣ (j + 1) * choose (m + 1) (j + 1) := ⟨choose m j, hid⟩
  rcases heuclid (j + 1) (choose (m + 1) (j + 1)) hdvd with hj | hc
  · exfalso; have := Nat.le_of_dvd (by omega) hj; omega
  · exact hc

theorem prime_not_dvd_choose_lt {p : Nat} (hp2 : 2 ≤ p)
    (heuclid : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b) :
    ∀ n k, n < p → k ≤ n → ¬ (p ∣ choose n k)
  | _, 0, _, _ => by
    unfold choose
    intro hd
    have := Nat.le_of_dvd (by decide) hd
    omega
  | 0, k + 1, _, hkn => by omega
  | n + 1, k + 1, hnp, hkn => by
    intro hd
    have hid := succ_mul_choose n k
    have hd2 : p ∣ (n + 1) * choose n k := by
      rw [← hid]; exact Nat.dvd_mul_left_of_dvd hd (k + 1)
    rcases heuclid (n + 1) (choose n k) hd2 with hn1 | hnk
    · have := Nat.le_of_dvd (by omega) hn1; omega
    · exact prime_not_dvd_choose_lt hp2 heuclid n k (by omega) (by omega) hnk

section FiniteDifferenceRigidity

variable {RK : Type} (K : Scalars RK)

theorem sumTo_add (m : Nat) (f g : Nat → RK) :
    sumTo K (fun j => K.add (f j) (g j)) m = K.add (sumTo K f m) (sumTo K g m) := by
  have : Std.Associative K.add := ⟨K.add_assoc⟩
  have : Std.Commutative K.add := ⟨K.add_comm⟩
  induction m with
  | zero => exact (K.add_zero K.zero).symm
  | succ m ih => simp only [sumTo, ih]; ac_rfl

def natMulK (n : Nat) (a : RK) : RK := sumTo K (fun _ => a) n

theorem natMulK_zero (a : RK) : natMulK K 0 a = K.zero := rfl

theorem natMulK_one (a : RK) : natMulK K 1 a = a := zero_add K a

theorem natMulK_succ (n : Nat) (a : RK) : natMulK K (n + 1) a = K.add (natMulK K n a) a := rfl

theorem natMulK_add_nat (m n : Nat) (a : RK) :
    natMulK K (m + n) a = K.add (natMulK K m a) (natMulK K n a) := by
  induction n with
  | zero => rw [Nat.add_zero, natMulK_zero, K.add_zero]
  | succ n ih => rw [← Nat.add_assoc, natMulK_succ, ih, natMulK_succ, K.add_assoc]

theorem natMulK_add_val (n : Nat) (a b : RK) :
    natMulK K n (K.add a b) = K.add (natMulK K n a) (natMulK K n b) := by
  induction n with
  | zero => rw [natMulK_zero, natMulK_zero, natMulK_zero, K.add_zero]
  | succ n ih =>
    simp only [natMulK_succ, ih, K.add_assoc]
    congr 1
    rw [← K.add_assoc, K.add_comm (natMulK K n b) a, K.add_assoc]

theorem natMulK_neg (n : Nat) (a : RK) :
    natMulK K n (K.neg a) = K.neg (natMulK K n a) := by
  apply neg_unique K
  rw [← natMulK_add_val, K.add_comm, K.add_neg]
  induction n with
  | zero => rfl
  | succ n ih => simp only [natMulK_succ, ih, K.add_zero]

theorem natMulK_eq_mul_one (n : Nat) (a : RK) :
    natMulK K n a = K.mul (natMulK K n K.one) a := by
  unfold natMulK
  rw [K.mul_comm, mul_sum]
  congr 1; funext _; rw [K.mul_one]

theorem natMulK_dvd_zero {p n : Nat} (hchar : natMulK K p K.one = K.zero)
    (hdvd : p ∣ n) (a : RK) : natMulK K n a = K.zero := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [natMulK_eq_mul_one]
  have hmul : ∀ m, natMulK K (p * m) K.one = K.zero := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, natMulK_add_nat, ih, hchar, K.add_zero]
  rw [hmul q, K.mul_comm, mul_zero]

theorem natMulK_not_dvd_ne_zero {p n : Nat} (hp : 0 < p)
    (hchar : natMulK K p K.one = K.zero)
    (hprimeChar : ∀ k, 0 < k → k < p → natMulK K k K.one ≠ K.zero)
    (hndvd : ¬ (p ∣ n)) : natMulK K n K.one ≠ K.zero := by
  have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  rw [hdiv, natMulK_add_nat, natMulK_dvd_zero K hchar ⟨n / p, rfl⟩, zero_add]
  have hrem_ne : n % p ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  exact hprimeChar (n % p) (Nat.pos_of_ne_zero hrem_ne) (Nat.mod_lt n hp)

def fdiff (F : Nat → RK) (x : Nat) : RK := K.add (F (x + 1)) (K.neg (F x))

def fdiffIter : Nat → (Nat → RK) → (Nat → RK)
  | 0, F => F
  | k + 1, F => fdiff K (fdiffIter k F)

theorem fdiffIter_add_order (a b : Nat) (F : Nat → RK) :
    fdiffIter K (a + b) F = fdiffIter K a (fdiffIter K b F) := by
  induction a with
  | zero => simp [fdiffIter]
  | succ a ih => rw [Nat.succ_add]; simp only [fdiffIter, ih]

theorem const_of_fdiff_zero {F : Nat → RK} (h : ∀ x, fdiff K F x = K.zero) :
    ∀ x, F x = F 0 := by
  intro x
  induction x with
  | zero => rfl
  | succ x ih =>
    have hx := h x
    unfold fdiff at hx
    have heq : F (x + 1) = F x := by
      apply add_right_cancel K (c := K.neg (F x))
      rw [hx, K.add_neg]
    rw [heq, ih]

theorem fdiffIter_const_zero (k : Nat) (hk : 1 ≤ k) (c : RK) :
    ∀ x, fdiffIter K k (fun _ => c) x = K.zero := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ m =>
    rw [fdiffIter_add_order K m 1]
    have h1 : fdiffIter K 1 (fun _ => c) = (fun _ => K.zero) := by
      funext x; unfold fdiffIter fdiff; exact K.add_neg c
    rw [h1]
    clear hk
    induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro x; simp only [fdiffIter, fdiff, ihm, neg_zero_S, K.add_zero]

/-- Binomial alternating expansion of `fdiffIter K n F x`. -/
theorem fdiffIter_binom (n : Nat) : ∀ (F : Nat → RK) (x : Nat),
    fdiffIter K n F x =
      sumTo K (fun j => natMulK K (choose n j)
        (if (n - j) % 2 == 0 then F (x + j) else K.neg (F (x + j)))) (n + 1) := by
  induction n with
  | zero =>
    intro F x
    simp only [fdiffIter, sumTo, choose, natMulK_one, zero_add, Nat.sub_self, Nat.add_zero]
    rfl
  | succ n ih =>
    intro F x
    have : Std.Associative K.add := ⟨K.add_assoc⟩
    have : Std.Commutative K.add := ⟨K.add_comm⟩
    simp only [fdiffIter, fdiff]
    rw [ih F (x + 1), ih F x]
    have hneg_sum : ∀ (m : Nat) (g : Nat → RK),
        K.neg (sumTo K g m) = sumTo K (fun j => K.neg (g j)) m := by
      intro m g
      induction m with
      | zero => exact neg_zero_S K
      | succ m ihm =>
        simp only [sumTo, ← ihm]
        symm
        apply neg_unique K
        have hz0 : K.add (K.add (sumTo K g m) (K.neg (sumTo K g m))) (K.add (g m) (K.neg (g m))) = K.zero := by
          rw [K.add_neg, K.add_neg, K.add_zero]
        rw [← hz0]; ac_rfl
    rw [hneg_sum]
    have sum_peel_zero : ∀ (m : Nat) (g : Nat → RK),
        sumTo K g (m + 1) = K.add (g 0) (sumTo K (fun j => g (j + 1)) m) := by
      intro m g
      induction m with
      | zero => simp only [sumTo, zero_add, K.add_zero]
      | succ m ihm =>
        conv => lhs; unfold sumTo
        rw [ihm, K.add_assoc]
        rfl
    have peel_last : ∀ (m : Nat) (g : Nat → RK),
        sumTo K g (m + 1) = K.add (sumTo K g m) (g m) := fun _ _ => rfl
    rw [sum_peel_zero (n + 1), sum_peel_zero n (fun j => K.neg _),
        peel_last n (fun j => natMulK K (choose n j) _),
        peel_last n (fun j => natMulK K (choose (n + 1) (j + 1)) _)]
    have h0 : K.neg (natMulK K (choose n 0)
        (if (n - 0) % 2 == 0 then F (x + 0) else K.neg (F (x + 0)))) =
        natMulK K (choose (n + 1) 0)
          (if (n + 1 - 0) % 2 == 0 then F (x + 0) else K.neg (F (x + 0))) := by
      change K.neg (natMulK K (choose n 0)
        (if n % 2 == 0 then F x else K.neg (F x))) =
        natMulK K (choose (n + 1) 0)
          (if (n + 1) % 2 == 0 then F x else K.neg (F x))
      rw [choose_zero_right, choose_zero_right, natMulK_one, natMulK_one]
      by_cases hp : n % 2 = 0
      · have hb1 : (n % 2 == 0) = true := beq_iff_eq.mpr hp
        have hb2 : ((n + 1) % 2 == 0) = false := by
          have : (n + 1) % 2 = 1 := by omega
          rw [this]; rfl
        rw [hb1, hb2]
        rfl
      · have hb1 : (n % 2 == 0) = false := by
          have : n % 2 = 1 := by omega
          rw [this]; rfl
        have hb2 : ((n + 1) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
        rw [hb1, hb2]
        exact neg_neg_S K (F x)
    have hn : natMulK K (choose n n)
        (if (n - n) % 2 == 0 then F (x + 1 + n) else K.neg (F (x + 1 + n))) =
        natMulK K (choose (n + 1) (n + 1))
          (if (n + 1 - (n + 1)) % 2 == 0 then F (x + (n + 1)) else K.neg (F (x + (n + 1)))) := by
      rw [choose_self n, choose_self (n + 1), Nat.sub_self, Nat.sub_self,
          show x + 1 + n = x + (n + 1) from by omega]
    have hmid := (sumTo_add K n
      (fun j => natMulK K (choose n j)
        (if (n - j) % 2 == 0 then F (x + 1 + j) else K.neg (F (x + 1 + j))))
      (fun j => K.neg (natMulK K (choose n (j + 1))
        (if (n - (j + 1)) % 2 == 0 then F (x + (j + 1)) else K.neg (F (x + (j + 1))))))).symm
    have hmid_eq : sumTo K (fun j => K.add
        (natMulK K (choose n j) (if (n - j) % 2 == 0 then F (x + 1 + j) else K.neg (F (x + 1 + j))))
        (K.neg (natMulK K (choose n (j + 1))
          (if (n - (j + 1)) % 2 == 0 then F (x + (j + 1)) else K.neg (F (x + (j + 1))))))) n =
      sumTo K (fun j => natMulK K (choose (n + 1) (j + 1))
        (if (n + 1 - (j + 1)) % 2 == 0 then F (x + (j + 1)) else K.neg (F (x + (j + 1))))) n := by
      have hcongr : ∀ (m : Nat) (g1 g2 : Nat → RK), (∀ j, j < m → g1 j = g2 j) →
          sumTo K g1 m = sumTo K g2 m := by
        intro m g1 g2 hh
        induction m with
        | zero => rfl
        | succ m ihm => simp only [sumTo, ihm (fun j hj => hh j (by omega)), hh m (by omega)]
      apply hcongr
      intro j hj
      have exj : x + 1 + j = x + (j + 1) := by omega
      have esub1 : n + 1 - (j + 1) = n - j := by omega
      rw [exj, esub1, choose, natMulK_add_nat]
      congr 1
      rw [← natMulK_neg]
      congr 1
      by_cases hev : (n - j) % 2 = 0
      · have hb1 : ((n - j) % 2 == 0) = true := beq_iff_eq.mpr hev
        have hb2 : ((n - (j + 1)) % 2 == 0) = false := by
          have : (n - (j + 1)) % 2 = 1 := by omega
          rw [this]; rfl
        rw [hb1, hb2]
        exact neg_neg_S K (F (x + (j + 1)))
      · have hb1 : ((n - j) % 2 == 0) = false := by
          have : (n - j) % 2 = 1 := by omega
          rw [this]; rfl
        have hb2 : ((n - (j + 1)) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
        rw [hb1, hb2]
        rfl
    rw [hn, h0, ← hmid_eq, ← hmid]
    let S1 := sumTo K (fun j => natMulK K (choose n j)
      (if (n - j) % 2 == 0 then F (x + 1 + j) else K.neg (F (x + 1 + j)))) n
    let Hn := natMulK K (choose (n + 1) (n + 1))
      (if (n + 1 - (n + 1)) % 2 == 0 then F (x + (n + 1)) else K.neg (F (x + (n + 1))))
    let H0 := natMulK K (choose (n + 1) 0)
      (if (n + 1 - 0) % 2 == 0 then F (x + 0) else K.neg (F (x + 0)))
    let S2 := sumTo K (fun j => K.neg (natMulK K (choose n (j + 1))
      (if (n - (j + 1)) % 2 == 0 then F (x + (j + 1)) else K.neg (F (x + (j + 1)))))) n
    change K.add (K.add S1 Hn) (K.add H0 S2) = K.add H0 (K.add (K.add S1 S2) Hn)
    rw [K.add_comm H0 S2, ← K.add_assoc (K.add S1 Hn) S2 H0, K.add_comm _ H0]
    congr 1
    rw [K.add_assoc S1 Hn S2, K.add_comm Hn S2, ← K.add_assoc S1 S2 Hn]

/-- In prime characteristic `p`, every `p`-periodic map has `Δ^p F = 0`. -/
theorem fdiffIter_p_periodic_zero {p : Nat} (hp2 : 2 ≤ p)
    (heuclid : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hchar : natMulK K p K.one = K.zero)
    {F : Nat → RK} (hper : ∀ x, F (x + p) = F x) (x : Nat) :
    fdiffIter K p F x = K.zero := by
  rw [fdiffIter_binom]
  simp only [sumTo]
  have hmid_zero : sumTo K (fun j => natMulK K (choose p j)
      (if (p - j) % 2 == 0 then F (x + j) else K.neg (F (x + j)))) p =
      natMulK K (choose p 0) (if (p - 0) % 2 == 0 then F (x + 0) else K.neg (F (x + 0))) := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have htail : ∀ k, k ≤ m →
        sumTo K (fun j => natMulK K (choose (m + 1) j)
          (if (m + 1 - j) % 2 == 0 then F (x + j) else K.neg (F (x + j)))) (k + 1) =
        natMulK K (choose (m + 1) 0) (if (m + 1 - 0) % 2 == 0 then F (x + 0) else K.neg (F (x + 0))) := by
      intro k hk
      induction k with
      | zero => simp only [sumTo, zero_add]
      | succ k ih =>
        conv => lhs; unfold sumTo
        rw [ih (by omega),
            natMulK_dvd_zero K (n := choose (m + 1) (k + 1)) hchar
              (prime_dvd_choose_p heuclid (by omega) (by omega)),
            K.add_zero]
    exact htail m (Nat.le_refl m)
  rw [hmid_zero, choose_self p, Nat.sub_self, Nat.sub_zero, choose, Nat.add_zero, hper x]
  rw [natMulK_one, natMulK_one]
  by_cases hev : p % 2 = 0
  · have hp_eq2 : p = 2 := by
      rcases heuclid 2 (p / 2) ⟨1, by omega⟩ with h2 | hq
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by omega) hq; omega
    subst hp_eq2
    change K.add (F x) (F x) = K.zero
    have h2F := natMulK_eq_mul_one K 2 (F x)
    rw [hchar, K.mul_comm, mul_zero] at h2F
    rw [natMulK_succ, natMulK_one] at h2F
    exact h2F
  · have hodd : (p % 2 == 0) = false := by
      have : p % 2 = 1 := by omega
      rw [this]; rfl
    have hself : (0 % 2 == 0) = true := rfl
    rw [hodd, hself]
    change K.add (K.neg (F x)) (F x) = K.zero
    rw [K.add_comm, K.add_neg]

theorem char_p_choose_pred_sign {p : Nat} (hp2 : 2 ≤ p)
    (heuclid : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hchar : natMulK K p K.one = K.zero) (a : RK) :
    ∀ j, j < p →
      natMulK K (choose (p - 1) j) (if (p - 1 - j) % 2 == 0 then a else K.neg a) = a := by
  intro j hjp
  induction j with
  | zero =>
    rw [choose, Nat.sub_zero, natMulK_one]
    by_cases hev : (p - 1) % 2 = 0
    · rw [beq_iff_eq.mpr hev, if_pos rfl]
    · have hp_eq2 : p = 2 := by
        rcases heuclid 2 (p / 2) ⟨1, by omega⟩ with h2 | hq
        · have := Nat.le_of_dvd (by decide) h2; omega
        · have := Nat.le_of_dvd (by omega) hq; omega
      subst hp_eq2
      have hfalse : ((2 - 1) % 2 == 0) = false := rfl
      rw [hfalse, if_neg Bool.noConfusion]
      have h2a := natMulK_eq_mul_one K 2 a
      rw [hchar, K.mul_comm, mul_zero, natMulK_succ, natMulK_one] at h2a
      exact (neg_unique K h2a).symm
  | succ j ih =>
    have ihj := ih (by omega)
    have hpas : choose (p - 1) j + choose (p - 1) (j + 1) = choose p (j + 1) := by
      conv => rhs; rw [show p = (p - 1) + 1 from by omega, choose]
    have hsum0 : natMulK K (choose p (j + 1))
        (if (p - 1 - (j + 1)) % 2 == 0 then a else K.neg a) = K.zero :=
      natMulK_dvd_zero K hchar (prime_dvd_choose_p heuclid (by omega) hjp) _
    rw [← hpas, natMulK_add_nat] at hsum0
    have hopp : (if (p - 1 - (j + 1)) % 2 == 0 then a else K.neg a) =
        K.neg (if (p - 1 - j) % 2 == 0 then a else K.neg a) := by
      by_cases hev : (p - 1 - j) % 2 = 0
      · have hb1 : ((p - 1 - j) % 2 == 0) = true := beq_iff_eq.mpr hev
        have hb2 : ((p - 1 - (j + 1)) % 2 == 0) = false := by
          have : (p - 1 - (j + 1)) % 2 = 1 := by omega
          rw [this]; rfl
        rw [hb1, hb2]
        rfl
      · have hb1 : ((p - 1 - j) % 2 == 0) = false := by
          have : (p - 1 - j) % 2 = 1 := by omega
          rw [this]; rfl
        have hb2 : ((p - 1 - (j + 1)) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
        rw [hb1, hb2]
        exact (neg_neg_S K a).symm
    have ht1 : natMulK K (choose (p - 1) j) (if (p - 1 - (j + 1)) % 2 == 0 then a else K.neg a) =
        K.neg a := by
      rw [hopp, natMulK_neg, ihj]
    rw [ht1] at hsum0
    apply add_right_cancel K (c := K.neg a)
    rw [K.add_comm _ (K.neg a), hsum0, K.add_neg]

/-- Fundamental identity in characteristic `p`: `(Δ^(p-1) F)(0) = Σ_{x < p} F(x)`. -/
theorem fdiffIter_pred_eq_sum {p : Nat} (hp2 : 2 ≤ p)
    (heuclid : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hchar : natMulK K p K.one = K.zero) (F : Nat → RK) :
    fdiffIter K (p - 1) F 0 = sumTo K F p := by
  rw [fdiffIter_binom, show p - 1 + 1 = p from by omega]
  have hcongr : ∀ m, m ≤ p →
      sumTo K (fun j => natMulK K (choose (p - 1) j)
        (if (p - 1 - j) % 2 == 0 then F (0 + j) else K.neg (F (0 + j)))) m =
      sumTo K F m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      conv => lhs; unfold sumTo
      conv => rhs; unfold sumTo
      rw [ihm (by omega), Nat.zero_add, char_p_choose_pred_sign K hp2 heuclid hchar (F m) m hm]
  exact hcongr p (Nat.le_refl p)

/-- Discrete Leibniz rule for iterated forward differences. -/
theorem fdiffIter_mul : ∀ (n : Nat) (F G : Nat → RK) (x : Nat),
    fdiffIter K n (fun y => K.mul (F y) (G y)) x =
      sumTo K (fun j => natMulK K (choose n j)
        (K.mul (fdiffIter K j F (x + (n - j))) (fdiffIter K (n - j) G x))) (n + 1)
  | 0, F, G, x => by
    simp only [fdiffIter, sumTo, choose, natMulK_one, zero_add, Nat.sub_self, Nat.add_zero]
  | n + 1, F, G, x => by
    have : Std.Associative K.add := ⟨K.add_assoc⟩
    have : Std.Commutative K.add := ⟨K.add_comm⟩
    simp only [fdiffIter, fdiff]
    rw [fdiffIter_mul n F G (x + 1), fdiffIter_mul n F G x]
    have hneg_sum : ∀ (m : Nat) (g : Nat → RK),
        K.neg (sumTo K g m) = sumTo K (fun j => K.neg (g j)) m := by
      intro m g
      induction m with
      | zero => exact neg_zero_S K
      | succ m ihm =>
        simp only [sumTo, ← ihm]
        symm
        apply neg_unique K
        have hz0 : K.add (K.add (sumTo K g m) (K.neg (sumTo K g m))) (K.add (g m) (K.neg (g m))) = K.zero := by
          rw [K.add_neg, K.add_neg, K.add_zero]
        rw [← hz0]; ac_rfl
    rw [hneg_sum]
    have hcomb := (sumTo_add K (n + 1)
      (fun j => natMulK K (choose n j)
        (K.mul (fdiffIter K j F (x + 1 + (n - j))) (fdiffIter K (n - j) G (x + 1))))
      (fun j => K.neg (natMulK K (choose n j)
        (K.mul (fdiffIter K j F (x + (n - j))) (fdiffIter K (n - j) G x))))).symm
    rw [hcomb]
    have hprod_diff : ∀ j, j < n + 1 →
        K.add
          (natMulK K (choose n j) (K.mul (fdiffIter K j F (x + 1 + (n - j))) (fdiffIter K (n - j) G (x + 1))))
          (K.neg (natMulK K (choose n j) (K.mul (fdiffIter K j F (x + (n - j))) (fdiffIter K (n - j) G x)))) =
        K.add
          (natMulK K (choose n j) (K.mul (fdiffIter K j F (x + (n + 1 - j))) (fdiffIter K (n + 1 - j) G x)))
          (natMulK K (choose n j) (K.mul (fdiffIter K (j + 1) F (x + (n - j))) (fdiffIter K (n - j) G x))) := by
      intro j hj
      rw [← natMulK_neg, ← natMulK_add_val, ← natMulK_add_val]
      congr 1
      have e1 : x + 1 + (n - j) = x + (n + 1 - j) := by omega
      have e2 : n + 1 - j = (n - j) + 1 := by omega
      have e3 : x + ((n - j) + 1) = (x + (n - j)) + 1 := by omega
      rw [e1, e2]
      simp only [fdiffIter, fdiff]
      rw [e3]
      let A1 := fdiffIter K j F (x + (n - j) + 1)
      let A0 := fdiffIter K j F (x + (n - j))
      let B1 := fdiffIter K (n - j) G (x + 1)
      let B0 := fdiffIter K (n - j) G x
      change K.add (K.mul A1 B1) (K.neg (K.mul A0 B0)) =
        K.add (K.mul A1 (K.add B1 (K.neg B0))) (K.mul (K.add A1 (K.neg A0)) B0)
      have hmul_neg_r : ∀ u v, K.mul u (K.neg v) = K.neg (K.mul u v) := by
        intro u v; apply neg_unique K; rw [← K.mul_add, K.add_comm, K.add_neg, mul_zero]
      have hmul_neg_l : ∀ u v, K.mul (K.neg u) v = K.neg (K.mul u v) := by
        intro u v; rw [K.mul_comm, hmul_neg_r, K.mul_comm]
      rw [K.mul_add, K.mul_comm (K.add A1 (K.neg A0)) B0, K.mul_add,
          K.mul_comm B0 A1, K.mul_comm B0 (K.neg A0), hmul_neg_r, hmul_neg_l]
      rw [K.add_assoc (K.mul A1 B1), ← K.add_assoc (K.neg (K.mul A1 B0)) (K.mul A1 B0),
          K.add_comm (K.neg (K.mul A1 B0)) (K.mul A1 B0), K.add_neg, zero_add]
    have hsum_congr : ∀ (m : Nat) (g1 g2 : Nat → RK), (∀ j, j < m → g1 j = g2 j) →
        sumTo K g1 m = sumTo K g2 m := by
      intro m g1 g2 hh
      induction m with
      | zero => rfl
      | succ m ihm => simp only [sumTo, ihm (fun j hj => hh j (by omega)), hh m (by omega)]
    rw [hsum_congr (n + 1) _ _ hprod_diff, sumTo_add]
    have sum_peel_zero : ∀ (m : Nat) (g : Nat → RK),
        sumTo K g (m + 1) = K.add (g 0) (sumTo K (fun j => g (j + 1)) m) := by
      intro m g
      induction m with
      | zero => simp only [sumTo, zero_add, K.add_zero]
      | succ m ihm =>
        conv => lhs; unfold sumTo
        rw [ihm, K.add_assoc]
        rfl
    have peel_last : ∀ (m : Nat) (g : Nat → RK),
        sumTo K g (m + 1) = K.add (sumTo K g m) (g m) := fun _ _ => rfl
    rw [sum_peel_zero n,
        peel_last n (fun j => natMulK K (choose n j) (K.mul (fdiffIter K (j + 1) F _) _)),
        sum_peel_zero (n + 1),
        peel_last n (fun j => natMulK K (choose (n + 1) (j + 1)) _)]
    have h0 : natMulK K (choose n 0) (K.mul (fdiffIter K 0 F (x + (n + 1 - 0))) (fdiffIter K (n + 1 - 0) G x)) =
        natMulK K (choose (n + 1) 0) (K.mul (fdiffIter K 0 F (x + (n + 1 - 0))) (fdiffIter K (n + 1 - 0) G x)) := by
      rw [choose_zero_right, choose_zero_right]
    have hn : natMulK K (choose n n) (K.mul (fdiffIter K (n + 1) F (x + (n - n))) (fdiffIter K (n - n) G x)) =
        natMulK K (choose (n + 1) (n + 1))
          (K.mul (fdiffIter K (n + 1) F (x + (n + 1 - (n + 1)))) (fdiffIter K (n + 1 - (n + 1)) G x)) := by
      rw [choose_self n, choose_self (n + 1), Nat.sub_self, Nat.sub_self]
    have hmid_eq : K.add
        (sumTo K (fun j => natMulK K (choose n (j + 1))
          (K.mul (fdiffIter K (j + 1) F (x + (n + 1 - (j + 1)))) (fdiffIter K (n + 1 - (j + 1)) G x))) n)
        (sumTo K (fun j => natMulK K (choose n j)
          (K.mul (fdiffIter K (j + 1) F (x + (n - j))) (fdiffIter K (n - j) G x))) n) =
        sumTo K (fun j => natMulK K (choose (n + 1) (j + 1))
          (K.mul (fdiffIter K (j + 1) F (x + (n + 1 - (j + 1)))) (fdiffIter K (n + 1 - (j + 1)) G x))) n := by
      rw [← sumTo_add]
      apply hsum_congr
      intro j _
      have es : n + 1 - (j + 1) = n - j := by omega
      have hch : choose n j + choose n (j + 1) = choose (n + 1) (j + 1) := rfl
      rw [es, ← natMulK_add_nat, Nat.add_comm (choose n (j + 1)), hch]
    rw [h0, hn, K.add_assoc, ← K.add_assoc (sumTo K _ n), hmid_eq]

theorem sumTo_single_index (f : Nat → RK) (m j0 : Nat) (hj0 : j0 < m)
    (hz : ∀ j, j < m → j ≠ j0 → f j = K.zero) :
    sumTo K f m = f j0 := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero j0 hj0)
  | succ m ihm =>
    simp only [sumTo]
    by_cases heq : m = j0
    · subst heq
      have hpre : sumTo K f m = K.zero := by
        clear ihm hj0
        have hall : ∀ k, k ≤ m → sumTo K f k = K.zero := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk =>
            have hkm : k < m := Nat.lt_of_succ_le hk
            have hkne : k ≠ m := Nat.ne_of_lt hkm
            simp only [sumTo, ihk (Nat.le_of_lt hkm), hz k (Nat.lt_succ_of_lt hkm) hkne, K.add_zero]
        exact hall m (Nat.le_refl m)
      rw [hpre, zero_add]
    · have hj0_lt : j0 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj0) (Ne.symm heq)
      rw [ihm hj0_lt (fun j hj hne => hz j (Nat.lt_succ_of_lt hj) hne),
          hz m (Nat.lt_succ_self m) heq, K.add_zero]

/-- **Step A1 — Reciprocal-shift rigidity in prime characteristic `p`**:
Over any decidable integral domain `K` of prime characteristic `p`, if `U, V : Nat → RK` are
`p`-periodic, `U(x) V(x) = 1`, and `Σ_{x < p} U(x + d) V(x) = 0` for all `d`, then `U` is constant. -/
theorem reciprocal_shift_rigidity [DecidableEq RK] {p : Nat} (hp2 : 2 ≤ p)
    (hnzd : NoZeroDivisors K)
    (heuclid : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hchar : natMulK K p K.one = K.zero)
    (hprimeChar : ∀ k, 0 < k → k < p → natMulK K k K.one ≠ K.zero)
    {U V : Nat → RK} (hperU : ∀ x, U (x + p) = U x) (hperV : ∀ x, V (x + p) = V x)
    (hinv : ∀ x, K.mul (U x) (V x) = K.one)
    (horth : ∀ d, sumTo K (fun x => K.mul (U (x + d)) (V x)) p = K.zero) :
    ∀ x, U x = U 0 := by
  have hp_pos : 0 < p := by omega
  have h1_ne0 : K.one ≠ K.zero := by
    have h := hprimeChar 1 (by decide) hp2
    rwa [natMulK_one] at h
  have hU0_ne0 : U 0 ≠ K.zero := by
    intro h0; have := hinv 0; rw [h0, K.mul_comm, mul_zero] at this; exact h1_ne0 this.symm
  have hV0_ne0 : V 0 ≠ K.zero := by
    intro h0; have := hinv 0; rw [h0, mul_zero] at this; exact h1_ne0 this.symm
  have horth_diff : ∀ k, sumTo K (fun x => K.mul (fdiffIter K k U x) (V x)) p = K.zero := by
    intro k
    have hgen : ∀ k' d, sumTo K (fun x => K.mul (fdiffIter K k' U (x + d)) (V x)) p = K.zero := by
      intro k'
      induction k' with
      | zero => intro d; exact horth d
      | succ k' ih =>
        intro d
        simp only [fdiffIter, fdiff]
        have hlin : (fun x => K.mul (K.add (fdiffIter K k' U (x + d + 1))
              (K.neg (fdiffIter K k' U (x + d)))) (V x)) =
            (fun x => K.add (K.mul (fdiffIter K k' U (x + (d + 1))) (V x))
              (K.neg (K.mul (fdiffIter K k' U (x + d)) (V x)))) := by
          funext x
          rw [K.mul_comm, K.mul_add, K.mul_comm (V x), show x + d + 1 = x + (d + 1) from by omega]
          congr 1
          apply neg_unique K
          rw [K.mul_comm (fdiffIter K k' U (x + d)) (V x), ← K.mul_add, K.add_comm, K.add_neg, mul_zero]
        have hneg_s : ∀ m (g : Nat → RK), sumTo K (fun x => K.neg (g x)) m = K.neg (sumTo K g m) := by
          have : Std.Associative K.add := ⟨K.add_assoc⟩
          have : Std.Commutative K.add := ⟨K.add_comm⟩
          intro m g
          induction m with
          | zero => exact (neg_zero_S K).symm
          | succ m ihm =>
            simp only [sumTo, ihm]
            apply neg_unique K
            have hz0 : K.add (K.add (sumTo K g m) (K.neg (sumTo K g m))) (K.add (g m) (K.neg (g m))) = K.zero := by
              rw [K.add_neg, K.add_neg, K.add_zero]
            rw [← hz0]; ac_rfl
        rw [hlin, sumTo_add, hneg_s, ih (d + 1), ih d, K.add_neg]
    have h0 := hgen k 0
    simpa only [Nat.add_zero] using h0
  have hper_iter : ∀ k (G : Nat → RK), (∀ x, G (x + p) = G x) → ∀ x, fdiffIter K k G (x + p) = fdiffIter K k G x := by
    intro k G hG
    induction k with
    | zero => exact hG
    | succ k ih =>
      intro x; simp only [fdiffIter, fdiff, show x + p + 1 = x + 1 + p from by omega, ih]
  -- Constructive least vanishing order `1 ≤ r ≤ p`:
  have min_order : ∀ (G : Nat → RK), G 0 ≠ K.zero → (∀ x, G (x + p) = G x) →
      ∃ r, 1 ≤ r ∧ (∀ m, m ≥ r → ∀ x, fdiffIter K m G x = K.zero) ∧
        r ≤ p ∧ ∃ cG, cG ≠ K.zero ∧ ∀ x, fdiffIter K (r - 1) G x = cG := by
    intro G hG0 hperG
    let isZeroAt (m : Nat) : Bool := (List.range p).all (fun x => decide (fdiffIter K m G x = K.zero))
    have hall_iff : ∀ m, isZeroAt m = true ↔ ∀ x, fdiffIter K m G x = K.zero := by
      intro m
      constructor
      · intro hb x
        have hper_m := hper_iter m G hperG
        have hmod : ∀ q r0, fdiffIter K m G (p * q + r0) = fdiffIter K m G r0 := by
          intro q
          induction q with
          | zero => simp
          | succ q ihq =>
            intro r0
            rw [Nat.mul_succ, show p * q + p + r0 = (p * q + r0) + p from by omega, hper_m, ihq]
        rw [← Nat.div_add_mod x p, hmod]
        exact of_decide_eq_true ((List.all_eq_true.mp hb) (x % p) (List.mem_range.mpr (Nat.mod_lt x hp_pos)))
      · intro hall
        exact List.all_eq_true.mpr (fun x _ => decide_eq_true (hall x))
    have hz_p : isZeroAt p = true := (hall_iff p).mpr (fdiffIter_p_periodic_zero K hp2 heuclid hchar hperG)
    have hnz_0 : isZeroAt 0 = false := by
      cases h0 : isZeroAt 0 with
      | false => rfl
      | true => exact absurd ((hall_iff 0).mp h0 0) hG0
    -- Find smallest `r ≤ p` with `isZeroAt r = true`:
    have hex_min : ∀ bound, isZeroAt bound = true →
        ∃ r, r ≤ bound ∧ isZeroAt r = true ∧ ∀ k, k < r → isZeroAt k = false := by
      intro bound
      induction bound with
      | zero => intro hb; exact ⟨0, Nat.le_refl 0, hb, fun _ hk => by omega⟩
      | succ b ih =>
        intro hb
        cases hprev : isZeroAt b with
        | true =>
          obtain ⟨r, hrb, hr, hmin⟩ := ih hprev
          exact ⟨r, by omega, hr, hmin⟩
        | false =>
          -- Check if any `< b` is true by scanning `0..b`:
          by_cases hany : (List.range b).any isZeroAt = true
          · obtain ⟨k0, hk0_mem, hk0_t⟩ := List.any_eq_true.mp hany
            -- Well-founded/inductive witness on `k0 < b`:
            clear hb hprev hany
            revert k0
            have hstrong : ∀ lim, lim ≤ b → ∀ k0, k0 < lim → isZeroAt k0 = true →
                ∃ r, r ≤ b + 1 ∧ isZeroAt r = true ∧ ∀ k, k < r → isZeroAt k = false := by
              intro lim
              induction lim with
              | zero => intro _ k0 hk0; omega
              | succ l ihl =>
                intro hlb k0 hk0 hk0_t
                by_cases hany_l : (List.range l).any isZeroAt = true
                · obtain ⟨k1, hk1_m, hk1_t⟩ := List.any_eq_true.mp hany_l
                  exact ihl (by omega) k1 (List.mem_range.mp hk1_m) hk1_t
                · have hk0_eq : k0 = l := by
                    if hlt : k0 < l then
                      have ht : (List.range l).any isZeroAt = true :=
                        List.any_eq_true.mpr ⟨k0, List.mem_range.mpr hlt, hk0_t⟩
                      exact absurd ht hany_l
                    else omega
                  subst hk0_eq
                  refine ⟨k0, by omega, hk0_t, fun k hk => ?_⟩
                  cases hk_b : isZeroAt k with
                  | false => rfl
                  | true =>
                    have ht : (List.range k0).any isZeroAt = true :=
                      List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, hk_b⟩
                    exact absurd ht hany_l
            intro k0 hk0_mem hk0_t
            exact hstrong b (Nat.le_refl b) k0 (List.mem_range.mp hk0_mem) hk0_t
          · refine ⟨b + 1, Nat.le_refl _, hb, fun k hk => ?_⟩
            by_cases hkb : k = b
            · subst hkb; exact hprev
            · cases hk_v : isZeroAt k with
              | false => rfl
              | true =>
                have ht : (List.range b).any isZeroAt = true :=
                  List.any_eq_true.mpr ⟨k, List.mem_range.mpr (by omega), hk_v⟩
                exact absurd ht hany
    obtain ⟨r, hr_le_p, hr_zero, hr_min⟩ := hex_min p hz_p
    have hr_ge1 : 1 ≤ r := by
      cases r with
      | zero => rw [hnz_0] at hr_zero; cases hr_zero
      | succ _ => omega
    have hr_all : ∀ m, m ≥ r → ∀ x, fdiffIter K m G x = K.zero := by
      intro m hmr
      obtain ⟨d, rfl⟩ : ∃ d, m = d + r := ⟨m - r, by omega⟩
      rw [fdiffIter_add_order K d r]
      have hzr : fdiffIter K r G = (fun _ => K.zero) := funext ((hall_iff r).mp hr_zero)
      rw [hzr]
      clear hmr
      induction d with
      | zero => intro _; rfl
      | succ d ihd => intro x; unfold fdiffIter fdiff; rw [ihd, ihd, neg_zero_S, K.add_zero]
    have hc_const : ∀ x, fdiffIter K (r - 1) G x = fdiffIter K (r - 1) G 0 := by
      apply const_of_fdiff_zero K
      intro x
      have e : fdiff K (fdiffIter K (r - 1) G) x = fdiffIter K r G x := by
        conv => rhs; rw [show r = (r - 1) + 1 from by omega]; simp only [fdiffIter]
      rw [e]
      exact (hall_iff r).mp hr_zero x
    have hc_ne0 : fdiffIter K (r - 1) G 0 ≠ K.zero := by
      intro hz0
      have hall_rm1 : isZeroAt (r - 1) = true := (hall_iff (r - 1)).mpr (fun x => by rw [hc_const x, hz0])
      rw [hr_min (r - 1) (by omega)] at hall_rm1
      cases hall_rm1
    exact ⟨r, hr_ge1, hr_all, hr_le_p, fdiffIter K (r - 1) G 0, hc_ne0, hc_const⟩
  obtain ⟨r, hr1, hr_van, hr_le_p, cU, hcU_ne, hcU_eq⟩ := min_order U hU0_ne0 hperU
  obtain ⟨s, hs1, hs_van, hs_le_p, cV, hcV_ne, hcV_eq⟩ := min_order V hV0_ne0 hperV
  -- Step 1: `s ≤ p - 1`, from `0 = L(Δ^(r-1) U) = cU * Σ V = cU * (Δ^(p-1) V)(0)`:
  have hs_lt_p : s ≤ p - 1 := by
    have hL := horth_diff (r - 1)
    have hrew : (fun x => K.mul (fdiffIter K (r - 1) U x) (V x)) = (fun x => K.mul cU (V x)) := by
      funext x; rw [hcU_eq x]
    rw [hrew, ← mul_sum, ← fdiffIter_pred_eq_sum K hp2 heuclid hchar V] at hL
    have hv_pred0 : fdiffIter K (p - 1) V 0 = K.zero := (hnzd _ _ hL).resolve_left hcU_ne
    if hsp : s = p then
      subst hsp
      rw [hcV_eq 0] at hv_pred0
      exact absurd hv_pred0 hcV_ne
    else omega
  -- Helper: nonvanishing of `natMulK K (choose n j) (cU * cV)` when `j ≤ n < p`:
  have hterm_ne0 : ∀ n j, n < p → j ≤ n →
      natMulK K (choose n j) (K.mul cU cV) ≠ K.zero := by
    intro n j hnp hjn hz
    rw [natMulK_eq_mul_one] at hz
    rcases hnzd _ _ hz with hbin0 | hprod0
    · exact natMulK_not_dvd_ne_zero K hp_pos hchar hprimeChar
        (prime_not_dvd_choose_lt hp2 heuclid n j hnp hjn) hbin0
    · rcases hnzd _ _ hprod0 with hu0 | hv0
      · exact hcU_ne hu0
      · exact hcV_ne hv0
  -- Step 2: `r + s - 2 < p - 1`:
  have hrs_lt : r + s - 2 < p - 1 := by
    if hge : p - 1 ≤ r + s - 2 then
      exfalso
      let k0 := (r + s - 2) - (p - 1)
      have hk0_sum : k0 + (p - 1) = r + s - 2 := by omega
      -- Compute `fdiffIter K (p - 1) (fun x => (fdiffIter K k0 U x) * V x) 0`:
      have hlhs : fdiffIter K (p - 1) (fun x => K.mul (fdiffIter K k0 U x) (V x)) 0 = K.zero := by
        rw [fdiffIter_pred_eq_sum K hp2 heuclid hchar]
        exact horth_diff k0
      rw [fdiffIter_mul] at hlhs
      let j0 := p - s
      have hj0_lt : j0 < p - 1 + 1 := by omega
      have hsingle := sumTo_single_index K
        (fun j => natMulK K (choose (p - 1) j)
          (K.mul (fdiffIter K j (fdiffIter K k0 U) (0 + (p - 1 - j))) (fdiffIter K (p - 1 - j) V 0)))
        (p - 1 + 1) j0 hj0_lt (by
          intro j hj hne
          rw [← fdiffIter_add_order K j k0 U]
          by_cases hgt : j0 < j
          · have hbig : j + k0 ≥ r := by omega
            rw [hr_van (j + k0) hbig, K.mul_comm, mul_zero, natMulK_eq_mul_one, mul_zero]
          · have hlt : j < j0 := by omega
            have hbig : p - 1 - j ≥ s := by omega
            rw [hs_van (p - 1 - j) hbig, mul_zero, natMulK_eq_mul_one, mul_zero])
      rw [hsingle, ← fdiffIter_add_order K j0 k0 U,
          show j0 + k0 = r - 1 from by omega,
          show p - 1 - j0 = s - 1 from by omega,
          hcU_eq, hcV_eq] at hlhs
      exact hterm_ne0 (p - 1) j0 (by omega) (by omega) hlhs
    else omega
  -- Step 3: `r = 1` (if `2 ≤ r`, `n = r + s - 2` satisfies `1 ≤ n < p - 1`, contradicting `U * V = 1`!):
  have hr_eq1 : r = 1 := by
    if hr2 : 2 ≤ r then
      exfalso
      let n := r + s - 2
      have hn_ge1 : 1 ≤ n := by omega
      have hn_lt_p : n < p := by omega
      have hlhs : fdiffIter K n (fun x => K.mul (U x) (V x)) 0 = K.zero := by
        have h1 : (fun x => K.mul (U x) (V x)) = (fun _ => K.one) := funext hinv
        rw [h1]
        exact fdiffIter_const_zero K n hn_ge1 K.one 0
      rw [fdiffIter_mul] at hlhs
      let j0 := r - 1
      have hj0_lt : j0 < n + 1 := by omega
      have hsingle := sumTo_single_index K
        (fun j => natMulK K (choose n j)
          (K.mul (fdiffIter K j U (0 + (n - j))) (fdiffIter K (n - j) V 0)))
        (n + 1) j0 hj0_lt (by
          intro j hj hne
          by_cases hgt : j0 < j
          · rw [hr_van j (by omega), K.mul_comm, mul_zero, natMulK_eq_mul_one, mul_zero]
          · rw [hs_van (n - j) (by omega), mul_zero, natMulK_eq_mul_one, mul_zero])
      rw [hsingle, show n - j0 = s - 1 from by omega, hcU_eq, hcV_eq] at hlhs
      exact hterm_ne0 n j0 hn_lt_p (by omega) hlhs
    else omega
  exact const_of_fdiff_zero K (hr_van 1 (by omega))

end FiniteDifferenceRigidity

/-! ## 3. Step A2 — Prime-to-`p` elimination for every modulus `M ≥ 1` -/

/-- Factor `M ≥ 1` as `(a, m)` where `M = p^a * m` and `¬ (p ∣ m)` (for `p ≥ 2`). -/
def stripPrime (p : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | M + 1 =>
    if hp : 2 ≤ p ∧ (M + 1) % p = 0 then
      have _ : (M + 1) / p < M + 1 := Nat.div_lt_self (by omega) hp.1
      let (a, m) := stripPrime p ((M + 1) / p)
      (a + 1, m)
    else (0, M + 1)
termination_by M => M

theorem stripPrime_spec (p : Nat) (hp2 : 2 ≤ p) :
    ∀ (M : Nat), 0 < M →
      let (a, m) := stripPrime p M
      M = (p ^ a) * m ∧ 0 < m ∧ ¬ (p ∣ m)
  | 0, hM => by omega
  | k + 1, _ => by
    unfold stripPrime
    by_cases hdvd : (k + 1) % p = 0
    · have hcond : 2 ≤ p ∧ (k + 1) % p = 0 := ⟨hp2, hdvd⟩
      rw [dif_pos hcond]
      have hdiv_pos : 0 < (k + 1) / p := by
        have hle : p ≤ k + 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdvd)
        exact Nat.div_pos hle (by omega)
      have _ : (k + 1) / p < k + 1 := Nat.div_lt_self (by omega) hp2
      have ih := stripPrime_spec p hp2 ((k + 1) / p) hdiv_pos
      rcases hsp : stripPrime p ((k + 1) / p) with ⟨a, m⟩
      rw [hsp] at ih
      dsimp only at ih ⊢
      refine ⟨?_, ih.2.1, ih.2.2⟩
      have hmul : p * ((k + 1) / p) = k + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
      rw [Nat.pow_succ, Nat.mul_comm (p ^ a) p, Nat.mul_assoc, ← ih.1, hmul]
    · have hncond : ¬ (2 ≤ p ∧ (k + 1) % p = 0) := fun h => hdvd h.2
      rw [dif_neg hncond]
      dsimp only
      refine ⟨by simp, by omega, ?_⟩
      intro hp_dvd
      exact hdvd (Nat.mod_eq_zero_of_dvd hp_dvd)
termination_by M _ => M

structure RingHom {R RK : Type} (S : Scalars R) (K : Scalars RK) (rho : R → RK) : Prop where
  map_zero : rho S.zero = K.zero
  map_one : rho S.one = K.one
  map_add : ∀ a b, rho (S.add a b) = K.add (rho a) (rho b)
  map_mul : ∀ a b, rho (S.mul a b) = K.mul (rho a) (rho b)

theorem ringHom_sumTo {R RK : Type} (S : Scalars R) (K : Scalars RK) (rho : R → RK)
    (hrho : RingHom S K rho) (f : Nat → R) (n : Nat) :
    rho (sumTo S f n) = sumTo K (fun i => rho (f i)) n := by
  induction n with
  | zero => exact hrho.map_zero
  | succ n ih => simp only [sumTo, hrho.map_add, ih]

theorem ringHom_pow {R RK : Type} (S : Scalars R) (K : Scalars RK) (rho : R → RK)
    (hrho : RingHom S K rho) (u : R) (n : Nat) :
    rho (pow S u n) = pow K (rho u) n := by
  induction n with
  | zero => exact hrho.map_one
  | succ n ih => simp only [pow, hrho.map_mul, ih]

/-- **Step A2 — Prime-to-`p` elimination for ALL `M ≥ 1`**:
Given a shift-invariant mass-keeping cost `c : Nat → Nat` (`c 0 = 0`, `c x < M`) on `ℤ/p` in a
characteristic-zero domain `S` with `ExactOrder S M z`, and a unital homomorphism `rho` into a
decidable characteristic-`p` domain `K`, `p` MUST divide `M` (`1 ≤ a` in `M = p^a * m`), and for
every `x < p`, `m ∣ c x` (`(z^(c x))^(p^a) = 1`). -/
theorem prime_to_p_eliminated {R RK : Type} [DecidableEq RK]
    (S : Scalars R) (K : Scalars RK) (rho : R → RK) (hrho : RingHom S K rho)
    (hzS : NoZeroDivisors S) (hzK : NoZeroDivisors K)
    {p M : Nat} (hp2 : 2 ≤ p)
    (heuclid : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hchar0_p : sumTo S (fun _ => S.one) p ≠ S.zero)
    (hcharK : natMulK K p K.one = K.zero)
    (hprimeK : ∀ k, 0 < k → k < p → natMulK K k K.one ≠ K.zero)
    {z : R} (hord : ExactOrder S M z)
    (c : Nat → Nat) (hc0 : c 0 = 0) (hc_lt : ∀ x, x < p → c x < M)
    (hmk : ∀ d, 0 < d → d < p →
      sumTo S (fun x => pow S z ((c ((x + d) % p) + M - c (x % p)) % M)) p = S.zero) :
    let (a, m) := stripPrime p M
    1 ≤ a ∧ p ∣ M ∧ ∀ x, x < p → m ∣ c x := by
  have hM := hord.pos
  have hsp := stripPrime_spec p hp2 M hM
  rcases hstrip : stripPrime p M with ⟨a, m⟩
  rw [hstrip] at hsp
  dsimp only at hsp ⊢
  obtain ⟨hM_eq, hm_pos, hnp_m⟩ := hsp
  -- Define `U, V : Nat → RK` as `p`-periodic reductions of `z^(c (x % p))` and `z^(M - c (x % p))`:
  let uS : Nat → R := fun x => pow S z (c (x % p))
  let vS : Nat → R := fun x => pow S z (M - c (x % p))
  let U : Nat → RK := fun x => rho (uS x)
  let V : Nat → RK := fun x => rho (vS x)
  have hperU : ∀ x, U (x + p) = U x := by
    intro x; dsimp [U, uS]; rw [Nat.add_mod_right]
  have hperV : ∀ x, V (x + p) = V x := by
    intro x; dsimp [V, vS]; rw [Nat.add_mod_right]
  have huvS : ∀ x, S.mul (uS x) (vS x) = S.one := by
    intro x; dsimp [uS, vS]
    have hlt := hc_lt (x % p) (Nat.mod_lt x (by omega))
    rw [← pow_add, show c (x % p) + (M - c (x % p)) = M from by omega, hord.period]
  have hinvK : ∀ x, K.mul (U x) (V x) = K.one := by
    intro x; dsimp [U, V]; rw [← hrho.map_mul, huvS x, hrho.map_one]
  -- Check `horth` for all `d`: `d % p = 0` sums `1` `p` times (`= 0` in `K`), `d % p ≠ 0` uses `hmk`!
  have horthK : ∀ d, sumTo K (fun x => K.mul (U (x + d)) (V x)) p = K.zero := by
    intro d
    let r := d % p
    have hrew_d : (fun x => K.mul (U (x + d)) (V x)) = (fun x => K.mul (U (x + r)) (V x)) := by
      funext x
      dsimp [U, uS]
      have eq_mod : (x + d) % p = (x + r) % p := by
        conv => lhs; rw [← Nat.div_add_mod d p]
        rw [show x + (p * (d / p) + d % p) = (x + r) + p * (d / p) from by omega,
            Nat.add_mul_mod_self_left]
      rw [eq_mod]
    rw [hrew_d]
    by_cases hr0 : r = 0
    · rw [hr0]
      have h1 : (fun x => K.mul (U (x + 0)) (V x)) = (fun _ => K.one) := by
        funext x; rw [Nat.add_zero]; exact hinvK x
      rw [h1]; exact hcharK
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hr_lt : r < p := Nat.mod_lt d (by omega)
      have hsumS := hmk r hr_pos hr_lt
      have htermS : ∀ x, K.mul (U (x + r)) (V x) =
          rho (pow S z ((c ((x + r) % p) + M - c (x % p)) % M)) := by
        intro x
        dsimp [U, V, uS, vS]
        rw [← hrho.map_mul, ← pow_add]
        congr 1
        have hlt1 := hc_lt ((x + r) % p) (Nat.mod_lt _ (by omega))
        have hlt2 := hc_lt (x % p) (Nat.mod_lt _ (by omega))
        have heq_mod : (c ((x + r) % p) + (M - c (x % p))) % M =
            (c ((x + r) % p) + M - c (x % p)) % M := by
          rw [show c ((x + r) % p) + (M - c (x % p)) = c ((x + r) % p) + M - c (x % p) from by omega]
        -- `z^A = z^(A % M)`:
        conv => lhs; rw [← Nat.div_add_mod (c ((x + r) % p) + (M - c (x % p))) M]
        rw [pow_add, pow_mul, hord.period, one_pow, S.mul_comm, S.mul_one, heq_mod]
      have hf_eq : (fun x => K.mul (U (x + r)) (V x)) =
          (fun x => rho (pow S z ((c ((x + r) % p) + M - c (x % p)) % M))) := funext htermS
      rw [hf_eq, ← ringHom_sumTo S K rho hrho, hsumS, hrho.map_zero]
  have hU_const := reciprocal_shift_rigidity K hp2 hzK heuclid hcharK hprimeK hperU hperV hinvK horthK
  have hU0 : U 0 = K.one := by
    dsimp [U, uS]; rw [hc0, pow, hrho.map_one]
  -- Every `w = pow S (uS x) (p ^ a)` satisfies `w^m = 1` and `rho w = 1`, hence `w = 1`!
  have hw_eq1 : ∀ x, x < p → pow S z ((p ^ a) * c x) = S.one := by
    intro x hxp
    let w := pow S z ((p ^ a) * c x)
    have hwm : pow S w m = S.one := by
      dsimp [w]
      rw [← pow_mul, show (p ^ a) * c x * m = ((p ^ a) * m) * c x from by
        simp only [Nat.mul_assoc, Nat.mul_comm (c x) m], ← hM_eq, pow_mul, hord.period, one_pow]
    have hrhow : rho w = K.one := by
      dsimp [w]
      rw [Nat.mul_comm (p ^ a) (c x), pow_mul, ringHom_pow S K rho hrho]
      have hux : rho (pow S z (c x)) = U x := by
        dsimp [U, uS]; rw [Nat.mod_eq_of_lt hxp]
      rw [hux, hU_const x, hU0, one_pow]
    by_cases hdvd_M : ((p ^ a) * c x) % M = 0
    · exact (pow_eq_one_iff_dvd S hord ((p ^ a) * c x)).mpr (Nat.dvd_of_mod_eq_zero hdvd_M)
    · exfalso
      have hw1 : w ≠ S.one := fun h =>
        hdvd_M (Nat.mod_eq_zero_of_dvd ((pow_eq_one_iff_dvd S hord ((p ^ a) * c x)).mp h))
      have hgeom := MassKeeping.geom_zero S hzS w hw1 hwm
      have hrho_geom := congrArg rho hgeom
      rw [hrho.map_zero, ringHom_sumTo S K rho hrho] at hrho_geom
      have hones : (fun j => rho (pow S w j)) = (fun _ => K.one) := by
        funext j; rw [ringHom_pow S K rho hrho, hrhow, one_pow]
      rw [hones] at hrho_geom
      exact natMulK_not_dvd_ne_zero K (by omega) hcharK hprimeK hnp_m hrho_geom
  -- If `a = 0`, then `p^a = 1`, so `z^(c x) = 1` for all `x < p`, making `c x = 0` (`uS = 1`) and `d = 1` sum `= p · 1 = 0`!
  have ha_ge1 : 1 ≤ a := by
    cases a with
    | zero =>
      exfalso
      have hall0 : ∀ x, x < p → c x = 0 := by
        intro x hxp
        have h1 := hw_eq1 x hxp
        simp only [Nat.pow_zero, Nat.one_mul] at h1
        have hdvd := (pow_eq_one_iff_dvd S hord (c x)).mp h1
        by_cases hcx : c x = 0
        · exact hcx
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hcx) hdvd
          have := hc_lt x hxp
          omega
      have hd1 := hmk 1 (by decide) hp2
      have hones : (fun x => pow S z ((c ((x + 1) % p) + M - c (x % p)) % M)) = (fun _ => S.one) := by
        funext x
        rw [hall0 _ (Nat.mod_lt _ (by omega)), hall0 _ (Nat.mod_lt _ (by omega))]
        simp [Nat.mod_self, pow]
      rw [hones] at hd1
      exact hchar0_p hd1
    | succ _ => omega
  have hp_dvd_M : p ∣ M := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    exact ⟨(p ^ a') * m, by rw [hM_eq, Nat.pow_succ, Nat.mul_comm (p ^ a') p, Nat.mul_assoc]⟩
  refine ⟨ha_ge1, hp_dvd_M, ?_⟩
  intro x hxp
  have hdvdM := (pow_eq_one_iff_dvd S hord ((p ^ a) * c x)).mp (hw_eq1 x hxp)
  rw [hM_eq] at hdvdM
  obtain ⟨q, hq⟩ := hdvdM
  rw [Nat.mul_assoc] at hq
  have hp_pos : 0 < p ^ a := Nat.pow_pos (by omega)
  exact ⟨q, Nat.eq_of_mul_eq_mul_left hp_pos hq⟩

/-! ## 4. Steps A3 & A4 — Prime-power coset quotient and cyclic-product pinning for odd primes -/

private theorem list_sum_nonneg_of (B : Nat → Int) :
    ∀ (l : List Nat), (∀ u ∈ l, 0 ≤ B u) → 0 ≤ (l.map B).sum
  | [], _ => Int.le_refl 0
  | u :: us, hu => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := hu u (List.Mem.head us)
    have h2 := list_sum_nonneg_of B us (fun v hv => hu v (List.Mem.tail u hv))
    omega

private theorem list_sum_eq_zero_of (B : Nat → Int) :
    ∀ (l : List Nat), (∀ u ∈ l, 0 ≤ B u) → (l.map B).sum = 0 → ∀ u ∈ l, B u = 0
  | [], _, _, _, hm => by cases hm
  | u :: us, hu, hs, v, hv => by
    simp only [List.map_cons, List.sum_cons] at hs
    have h1 := hu u (List.Mem.head us)
    have h2 := list_sum_nonneg_of B us (fun w hw => hu w (List.Mem.tail u hw))
    cases hv with
    | head => omega
    | tail _ hvs =>
      exact list_sum_eq_zero_of B us (fun w hw => hu w (List.Mem.tail u hw)) (by omega) v hvs

/-- Step A3 quotient lemma: if a polynomial `H` of degree `< p * q` equals `C_q(T) * B(T)` (`deg B < q`,
so `H[j + k * q] = B[j]` for `j < q, k < p`), has nonnegative coefficients `0 ≤ H[i]`, and total
mass `p`, then `B` has a single `1` at some `j0 < q` and `0` elsewhere. -/
theorem coset_quotient_single_spike (p q : Nat) (hp : 0 < p) (_hq : 0 < q)
    (B : Nat → Int)
    (hH_nonneg : ∀ j, j < q → 0 ≤ B j)
    (hH_mass : p * (((List.range q).map B).sum).toNat = p ∧ 0 ≤ ((List.range q).map B).sum ∧
      (p : Int) * ((List.range q).map B).sum = (p : Int)) :
    ∃ j0, j0 < q ∧ B j0 = 1 ∧ ∀ j, j < q → j ≠ j0 → B j = 0 := by
  have hsum1 : ((List.range q).map B).sum = 1 := by
    have hp_ne : (p : Int) ≠ 0 := by omega
    have h3 := hH_mass.2.2
    have hdiff : (p : Int) * (((List.range q).map B).sum - 1) = 0 := by
      rw [Int.mul_sub, Int.mul_one, h3, Int.sub_self]
    rcases Int.mul_eq_zero.mp hdiff with hp0 | hs1
    · exact absurd hp0 hp_ne
    · omega
  have list_spike : ∀ (l : List Nat), (∀ j ∈ l, 0 ≤ B j) → (l.map B).sum = 1 →
      ∃ j0 ∈ l, B j0 = 1 ∧ ∀ j ∈ l, j ≠ j0 → B j = 0 := by
    intro l
    induction l with
    | nil => intro _ hs; cases hs
    | cons a rest ih =>
      intro hnn hs
      simp only [List.map_cons, List.sum_cons] at hs
      have ha0 : 0 ≤ B a := hnn a (List.Mem.head rest)
      have hrest_nn : 0 ≤ (rest.map B).sum :=
        list_sum_nonneg_of B rest (fun j hj => hnn j (List.Mem.tail a hj))
      by_cases ha1 : B a = 1
      · have hr0 : (rest.map B).sum = 0 := by omega
        refine ⟨a, List.Mem.head rest, ha1, ?_⟩
        intro j hj hne
        cases hj with
        | head => exact absurd rfl hne
        | tail _ hjm =>
          exact list_sum_eq_zero_of B rest (fun u hu => hnn u (List.Mem.tail a hu)) hr0 j hjm
      · have ha_eq0 : B a = 0 := by omega
        have hrs1 : (rest.map B).sum = 1 := by omega
        obtain ⟨j0, hj0_m, hj0_1, hj0_z⟩ := ih (fun j hj => hnn j (List.Mem.tail a hj)) hrs1
        refine ⟨j0, List.Mem.tail a hj0_m, hj0_1, ?_⟩
        intro j hj hne
        cases hj with
        | head => exact ha_eq0
        | tail _ hjm => exact hj0_z j hjm hne
  obtain ⟨j0, hj0_m, hj0_1, hj0_z⟩ :=
    list_spike (List.range q) (fun j hj => hH_nonneg j (List.mem_range.mp hj)) hsum1
  exact ⟨j0, List.mem_range.mp hj0_m, hj0_1,
    fun j hj hne => hj0_z j (List.mem_range.mpr hj) hne⟩

/-- **Step A4 — Cyclic product pins `j = 0` for every odd prime `p` and every modulus `M = p * Q_sub`**:
If `P = p * q` (`q ≥ 1`), `p` is odd (`p % 2 = 1`), and the `d = 1` reduced step differences
`e : Nat → Nat` (`x < p`) satisfy:
1. Cyclic telescoping `P ∣ ((List.range p).map e).sum` (from `∏_{x < p} η^(e x) = 1`), and
2. Coset sum `((List.range p).map e).sum % P = (p * j + q * (p * (p - 1) / 2)) % P` with `j < q`
   and `∀ x < p, e x % q = j`,
then `j = 0`, so `q ∣ e x` for all `x < p`! -/
theorem odd_prime_cyclic_product_pins_subgroup (p q j : Nat)
    (hp_odd : p % 2 = 1) (hp_pos : 0 < p) (_hq_pos : 0 < q) (hj : j < q)
    (e : Nat → Nat)
    (htelescope : (p * q) ∣ ((List.range p).map e).sum)
    (hcoset_sum : ((List.range p).map e).sum % (p * q) = (p * j + q * (p * (p - 1) / 2)) % (p * q))
    (hcoset_mod : ∀ x, x < p → e x % q = j) :
    j = 0 ∧ ∀ x, x < p → q ∣ e x := by
  -- Since `p` is odd, `p - 1 = 2 * h`, so `p * (p - 1) / 2 = p * h`, hence `q * (p * (p - 1) / 2) = (p * q) * h`!
  let h := (p - 1) / 2
  have hp_sub : p - 1 = 2 * h := by omega
  have htri : p * (p - 1) / 2 = p * h := by
    rw [hp_sub, show p * (2 * h) = 2 * (p * h) from by
      rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc],
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hmult : q * (p * (p - 1) / 2) = (p * q) * h := by
    rw [htri, ← Nat.mul_assoc, Nat.mul_comm q p]
  rw [hmult, Nat.add_mul_mod_self_left] at hcoset_sum
  have hzero_mod : ((List.range p).map e).sum % (p * q) = 0 := Nat.mod_eq_zero_of_dvd htelescope
  rw [hzero_mod] at hcoset_sum
  -- Since `j < q`, `p * j < p * q`, so `(p * j) % (p * q) = p * j`!
  have hpj_lt : p * j < p * q := Nat.mul_lt_mul_of_pos_left hj hp_pos
  rw [Nat.mod_eq_of_lt hpj_lt] at hcoset_sum
  have hj0 : j = 0 := by
    rcases Nat.mul_eq_zero.mp hcoset_sum.symm with hp0 | hjz
    · omega
    · exact hjz
  refine ⟨hj0, ?_⟩
  intro x hxp
  have hmod := hcoset_mod x hxp
  rw [hj0] at hmod
  exact Nat.dvd_of_mod_eq_zero hmod

/-- **Sharpness for all multiples `M` of an odd prime `p`**:
Whenever `M = p * s` (`s ≥ 1`), `z` of exact order `M` gives `w = z^s` of exact order `p`, so the
quadratic cost `c(x) = s * x²` keeps mass at root order `M` on `ℤ/p`. -/
theorem odd_prime_quadratic_realizes_every_multiple {R : Type} (S : Scalars R)
    (hz : NoZeroDivisors S) {p s : Nat} (hs_pos : 0 < s)
    {z : R} (hordM : ExactOrder S (p * s) z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) :
    ExactOrder S p (pow S z s) ∧
    ∀ y y' : Int, ¬ (p : Int) ∣ (y - y') →
      sumTo S (fun x : Nat => zp S p (pow S z s)
        (cost 1 0 0 ((x : Int) - y) - cost 1 0 0 ((x : Int) - y'))) p = S.zero := by
  have hp_pos : 0 < p := by
    have := hordM.pos
    if hp0 : p = 0 then subst hp0; simp at this else omega
  have hordP : ExactOrder S p (pow S z s) := {
    pos := hp_pos
    period := by rw [← pow_mul, Nat.mul_comm s p, hordM.period]
    exact := by
      intro j hj0 hjp hpow1
      rw [← pow_mul, Nat.mul_comm s j] at hpow1
      have hlt : j * s < p * s := Nat.mul_lt_mul_of_pos_right hjp hs_pos
      exact hordM.exact (j * s) (Nat.mul_pos hj0 hs_pos) hlt hpow1
  }
  refine ⟨hordP, ?_⟩
  intro y y' hy
  exact MassKeeping.row_orth S hz hordP euclid h2 1 0 0
    (fun hd => by
      have hle := Int.le_of_dvd (by decide) hd
      if hp1 : p = 1 then
        subst hp1
        exact h2 ⟨2, rfl⟩
      else omega) y y' hy

/-! ## 5. Even-site contrast (`N = 4` at every even modulus `M = 2 q`) -/

/-- At `N = 4`, for EVERY even modulus `M = 2 q` (`q ≥ 1`, including odd `q` where `4 ∤ M`),
the cost `c = [0, 0, 0, q]` (`u = (1, 1, 1, -1)`) keeps mass over any domain `S` with `ExactOrder S (2*q) z`! -/
theorem n4_even_modulus_rival {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)
    {q : Nat} (hq : 0 < q) {z : R} (hord : ExactOrder S (2 * q) z) :
    let c : Nat → Nat := fun x => if x % 4 == 3 then q else 0
    ∀ d, 0 < d → d < 4 →
      sumTo S (fun x => pow S z ((c (x + d) + 2 * q - c x) % (2 * q))) 4 = S.zero := by
  have hz_sq : S.mul (pow S z q) (pow S z q) = S.one := by
    rw [← pow_add, show q + q = 2 * q from by omega, hord.period]
  have hz_ne1 : pow S z q ≠ S.one := hord.exact q hq (by omega)
  have hzq : pow S z q = S.neg S.one := (sq_eq_one_dichotomy S hz _ hz_sq).resolve_left hz_ne1
  have : Std.Associative S.add := ⟨S.add_assoc⟩
  have : Std.Commutative S.add := ⟨S.add_comm⟩
  have hcancel : S.add (S.add (S.add S.one S.one) (S.neg S.one)) (S.neg S.one) = S.zero := by
    rw [S.add_assoc S.one S.one (S.neg S.one), S.add_neg, S.add_zero, S.add_neg]
  let c : Nat → Nat := fun x => if x % 4 == 3 then q else 0
  change ∀ d, 0 < d → d < 4 →
    sumTo S (fun x => pow S z ((c (x + d) + 2 * q - c x) % (2 * q))) 4 = S.zero
  intro d hd0 hd4
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have m0 : (0 + 2 * q) % (2 * q) = 0 := by
    rw [Nat.zero_add, Nat.mod_self]
  have mq1 : (q + 2 * q) % (2 * q) = q := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have mq2 : (0 + 2 * q - q) % (2 * q) = q := by
    rw [Nat.zero_add, show 2 * q - q = q from by omega, Nat.mod_eq_of_lt (by omega)]
  have p0 : pow S z 0 = S.one := rfl
  rcases hd_cases with rfl | rfl | rfl
  · dsimp [sumTo, c]; rw [zero_add, m0, mq1, mq2, p0, hzq, ← hcancel]
  · dsimp [sumTo, c]; rw [zero_add, m0, mq1, mq2, p0, hzq, ← hcancel]; ac_rfl
  · dsimp [sumTo, c]; rw [zero_add, m0, mq1, mq2, p0, hzq, ← hcancel]; ac_rfl

end PhaseKernels.RootOrderAllModuli
