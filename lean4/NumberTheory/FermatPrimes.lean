/-!
# Fermat Numbers, Goldbach Coprimality, and Euler-Lucas Factor Congruence (HYP-N2-M0 / HYP-N2-M1)

Formalizes in Lean 4 core (`Init` only; zero Mathlib, zero `Classical.choice`, no proof placeholder):
1. `fermatNum n = 2 ^ (2 ^ n) + 1` and `fermatProd k = ∏_{i < k} F_i`.
2. Goldbach's recurrence identity (`fermatProd k + 2 = fermatNum k`) and pairwise
   coprimality (`m < n → Nat.gcd (fermatNum m) (fermatNum n) = 1`).
3. Self-contained elementary prime/binomial machinery:
   `isPrime`, `euclid_prime_dvd_mul`, `binom`, `(a + 1)^n` Pascal expansion,
   and Fermat's Little Theorem (`pow_prime_mod_eq` and `fermat_little_one`).
4. 2-adic power order divisibility (`order_pow_two_dvd`) without Bezout or integers.
5. Euler's congruence (`isPrime p → p ∣ fermatNum n → 2 ^ (n + 1) ∣ p - 1`).
6. Euler-Lucas congruence (`2 ≤ n → isPrime p → p ∣ fermatNum n → 2 ^ (n + 2) ∣ p - 1`,
   equivalently `p % 2 ^ (n + 2) = 1`) via explicit square root `a * (a^2 - 1)` of `2` mod `p`.
7. Concrete kernel evaluations (`F_0..F_4` prime, `641` prime, `641 ∣ F_5`, `641 % 128 = 1`).

AuthorityEffect: None.
-/

namespace OmegaCodex.NumberTheory.FermatPrimes

/-! ## 1. Fermat Numbers and Goldbach Coprimality (HYP-N2-M0) -/

def fermatNum (n : Nat) : Nat := 2 ^ (2 ^ n) + 1

def fermatProd : Nat → Nat
  | 0 => 1
  | k + 1 => fermatProd k * fermatNum k

theorem fermatNum_pos (n : Nat) : 0 < fermatNum n := Nat.succ_pos _

theorem fermatProd_add_one (k : Nat) : fermatProd k + 1 = 2 ^ (2 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    rw [fermatProd, hp, Nat.pow_add, fermatNum, ← ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

theorem fermatProd_add_two (k : Nat) : fermatProd k + 2 = fermatNum k := by
  have h := fermatProd_add_one k
  simp only [fermatNum]
  omega

theorem fermatNum_ge_three (n : Nat) : 3 ≤ fermatNum n := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) h1
  simp only [fermatNum]
  omega

theorem fermatNum_mod_two (n : Nat) : fermatNum n % 2 = 1 := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hs : 2 ^ n = (2 ^ n - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  have hpow : 2 ^ (2 ^ n) = 2 ^ (2 ^ n - 1) * 2 := by
    calc
      2 ^ (2 ^ n) = 2 ^ ((2 ^ n - 1) + 1) := by rw [← hs]
      _ = 2 ^ (2 ^ n - 1) * 2 := Nat.pow_succ _ _
  simp only [fermatNum, hpow]
  omega

theorem not_two_dvd_fermatNum (n : Nat) : ¬ (2 ∣ fermatNum n) := by
  intro hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [fermatNum_mod_two] at hm
  cases hm

theorem fermatNum_dvd_fermatProd {m n : Nat} (h : m < n) : fermatNum m ∣ fermatProd n := by
  induction n with
  | zero => cases h
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Nat.dvd_trans (ih hlt) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_mul_left _ _

theorem fermat_coprime {m n : Nat} (h : m < n) : Nat.gcd (fermatNum m) (fermatNum n) = 1 := by
  have hdm : Nat.gcd (fermatNum m) (fermatNum n) ∣ fermatNum m := Nat.gcd_dvd_left _ _
  have hdn : Nat.gcd (fermatNum m) (fermatNum n) ∣ fermatNum n := Nat.gcd_dvd_right _ _
  have hdprod : Nat.gcd (fermatNum m) (fermatNum n) ∣ fermatProd n :=
    Nat.dvd_trans hdm (fermatNum_dvd_fermatProd h)
  have hdn2 : Nat.gcd (fermatNum m) (fermatNum n) ∣ fermatProd n + 2 := by
    rw [fermatProd_add_two n]
    exact hdn
  have hd2 : Nat.gcd (fermatNum m) (fermatNum n) ∣ 2 := (Nat.dvd_add_right hdprod).mp hdn2
  have hle : Nat.gcd (fermatNum m) (fermatNum n) ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hpos : 0 < Nat.gcd (fermatNum m) (fermatNum n) :=
    Nat.gcd_pos_of_pos_left _ (fermatNum_pos m)
  match hd : Nat.gcd (fermatNum m) (fermatNum n) with
  | 0 => omega
  | 1 => rfl
  | 2 =>
    rw [hd] at hdm
    exact False.elim (not_two_dvd_fermatNum m hdm)
  | _ + 3 => omega

theorem dvd_mul_left_of_dvd {a b c : Nat} (h : a ∣ b) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_right b c)

theorem dvd_mul_right_of_dvd {a b c : Nat} (h : a ∣ c) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_left c b)

/-! ## 2. Core-Only Primes, Euclid's Lemma, and Fermat's Little Theorem -/

def isPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d < p + 1 → d ∣ p → d = 1 ∨ d = p

instance instDecidableIsPrime (p : Nat) : Decidable (isPrime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Nat, d < p + 1 → d ∣ p → d = 1 ∨ d = p))

theorem isPrime_ge_two {p : Nat} (hp : isPrime p) : 2 ≤ p := hp.1

theorem isPrime_dvd {p d : Nat} (hp : isPrime p) (hd : d ∣ p) : d = 1 ∨ d = p :=
  hp.2 d (Nat.lt_succ_of_le (Nat.le_of_dvd (by have := hp.1; omega) hd)) hd

theorem euclid_prime_dvd_mul {p a b : Nat} (hp : isPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · have hgp : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rcases isPrime_dvd hp hgp with h1 | hpq
    · have hcop : Nat.Coprime p a := h1
      exact Or.inr (hcop.dvd_of_dvd_mul_left h)
    · rw [hpq] at hga
      exact False.elim (ha hga)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem binom_eq_zero_of_lt : ∀ n k, n < k → binom n k = 0
  | _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [binom]
    rw [binom_eq_zero_of_lt n k (by omega), binom_eq_zero_of_lt n (k + 1) (by omega)]

theorem binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binom, binom_self n, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

theorem binom_mul_fact : ∀ n k, k ≤ n → binom n k * fact k * fact (n - k) = fact n
  | 0, 0, _ => rfl
  | 0, k + 1, hk => False.elim (by omega)
  | n + 1, 0, _ => by simp [binom, fact]
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      simp [binom_self, fact]
    · have hklt : k < n := by omega
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have ih1 := binom_mul_fact n k (by omega)
      have ih2 := binom_mul_fact n (k + 1) (by omega)
      have hfn : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        calc
          fact (n - k) = fact ((n - (k + 1)) + 1) := by rw [← hsub]
          _ = ((n - (k + 1)) + 1) * fact (n - (k + 1)) := rfl
          _ = (n - k) * fact (n - (k + 1)) := by rw [← hsub]
      have hstep :
          binom (n + 1) (k + 1) * fact (k + 1) * fact ((n + 1) - (k + 1)) =
            (k + 1) * (binom n k * fact k * fact (n - k)) +
            (n - k) * (binom n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
        have hs1 : (n + 1) - (k + 1) = n - k := by omega
        rw [hs1, binom, Nat.add_mul, Nat.add_mul]
        congr 1
        · calc
            binom n k * fact (k + 1) * fact (n - k)
              = binom n k * ((k + 1) * fact k) * fact (n - k) := rfl
            _ = (k + 1) * (binom n k * fact k * fact (n - k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
        · calc
            binom n (k + 1) * fact (k + 1) * fact (n - k)
              = binom n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) := by
                rw [hfn]
            _ = (n - k) * (binom n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hstep, ih1, ih2, ← Nat.add_mul]
      have hsum : (k + 1) + (n - k) = n + 1 := by omega
      rw [hsum]
      rfl

theorem prime_not_dvd_fact {p : Nat} (hp : isPrime p) : ∀ n, n < p → ¬ (p ∣ fact n)
  | 0, _, hd => by
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hd
    have := hp.1
    omega
  | n + 1, hn, hd => by
    simp only [fact] at hd
    rcases euclid_prime_dvd_mul hp hd with h1 | h2
    · have hle : p ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) h1
      omega
    · exact prime_not_dvd_fact hp n (by omega) h2

theorem prime_dvd_binom {p k : Nat} (hp : isPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  have hp2 := hp.1
  have hfp : p ∣ fact p := by
    have hs : p = (p - 1) + 1 := by omega
    have hf : fact p = p * fact (p - 1) := by
      calc
        fact p = fact ((p - 1) + 1) := by rw [← hs]
        _ = ((p - 1) + 1) * fact (p - 1) := rfl
        _ = p * fact (p - 1) := by rw [← hs]
    rw [hf]
    exact Nat.dvd_mul_right p _
  have hbm := binom_mul_fact p k (Nat.le_of_lt hkp)
  rw [← hbm, Nat.mul_assoc] at hfp
  rcases euclid_prime_dvd_mul hp hfp with hbin | hrem
  · exact hbin
  · rcases euclid_prime_dvd_mul hp hrem with hfk | hfnk
    · exact False.elim (prime_not_dvd_fact hp k hkp hfk)
    · exact False.elim (prime_not_dvd_fact hp (p - k) (by omega) hfnk)

def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

theorem natSum_add (f g : Nat → Nat) :
    ∀ n, natSum (fun i => f i + g i) n = natSum f n + natSum g n
  | 0 => rfl
  | n + 1 => by
    simp only [natSum, natSum_add f g n]
    omega

theorem natSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ n, c * natSum f n = natSum (fun i => c * f i) n
  | 0 => by simp [natSum]
  | n + 1 => by
    simp only [natSum, Nat.mul_add, natSum_mul_left c f n]

theorem natSum_dvd {p : Nat} (f : Nat → Nat) :
    ∀ n, (∀ i, i < n → p ∣ f i) → p ∣ natSum f n
  | 0, _ => Nat.dvd_zero p
  | n + 1, h => by
    simp only [natSum]
    exact Nat.dvd_add (natSum_dvd f n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

theorem natSum_shift (f : Nat → Nat) :
    ∀ n, natSum f (n + 1) = f 0 + natSum (fun i => f (i + 1)) n
  | 0 => by simp [natSum]
  | n + 1 => by
    have ih := natSum_shift f n
    calc
      natSum f (n + 1 + 1) = natSum f (n + 1) + f (n + 1) := rfl
      _ = (f 0 + natSum (fun i => f (i + 1)) n) + f (n + 1) := by rw [ih]
      _ = f 0 + (natSum (fun i => f (i + 1)) n + f (n + 1)) := by omega
      _ = f 0 + natSum (fun i => f (i + 1)) (n + 1) := rfl

theorem add_one_pow (a : Nat) :
    ∀ n, (a + 1) ^ n = natSum (fun k => binom n k * a ^ k) (n + 1)
  | 0 => by simp [natSum, binom]
  | n + 1 => by
    have ih := add_one_pow a n
    have hsplit : (a + 1) ^ (n + 1) = a * (a + 1) ^ n + (a + 1) ^ n := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((a + 1) ^ n) a]
    have hsh :
        natSum (fun k => binom (n + 1) k * a ^ k) (n + 2) =
          1 + natSum (fun i => binom (n + 1) (i + 1) * a ^ (i + 1)) (n + 1) := by
      rw [natSum_shift]
      simp [binom]
    rw [hsplit, ih, hsh]
    have hpas :
        natSum (fun i => binom (n + 1) (i + 1) * a ^ (i + 1)) (n + 1) =
          natSum (fun i => binom n i * a ^ (i + 1)) (n + 1) +
          natSum (fun i => binom n (i + 1) * a ^ (i + 1)) (n + 1) := by
      rw [← natSum_add]
      congr 1
      funext i
      simp only [binom, Nat.add_mul]
    rw [hpas]
    have ha :
        natSum (fun i => binom n i * a ^ (i + 1)) (n + 1) =
          a * natSum (fun k => binom n k * a ^ k) (n + 1) := by
      rw [natSum_mul_left]
      congr 1
      funext i
      rw [Nat.pow_succ]
      ac_rfl
    have htail :
        natSum (fun i => binom n (i + 1) * a ^ (i + 1)) (n + 1) =
          natSum (fun i => binom n (i + 1) * a ^ (i + 1)) n := by
      simp only [natSum, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n),
        Nat.zero_mul, Nat.add_zero]
    have hshift :
        1 + natSum (fun i => binom n (i + 1) * a ^ (i + 1)) n =
          natSum (fun k => binom n k * a ^ k) (n + 1) := by
      rw [natSum_shift]
      simp [binom]
    rw [ha, htail]
    omega

theorem pow_prime_succ_mod {p : Nat} (hp : isPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  have hp2 := hp.1
  have hps : p = (p - 1) + 1 := by omega
  have hexp := add_one_pow a p
  have htop :
      natSum (fun k => binom p k * a ^ k) (p + 1) =
        natSum (fun k => binom p k * a ^ k) p + a ^ p := by
    simp only [natSum, binom_self, Nat.one_mul]
  have hmid :
      natSum (fun k => binom p k * a ^ k) p =
        1 + natSum (fun i => binom p (i + 1) * a ^ (i + 1)) (p - 1) := by
    have hsp :
        natSum (fun k => binom p k * a ^ k) p =
          natSum (fun k => binom p k * a ^ k) ((p - 1) + 1) := by
      rw [← hps]
    rw [hsp, natSum_shift]
    simp [binom]
  have hdvd : p ∣ natSum (fun i => binom p (i + 1) * a ^ (i + 1)) (p - 1) := by
    apply natSum_dvd
    intro i hi
    have h1 : 0 < i + 1 := Nat.succ_pos i
    have h2 : i + 1 < p := by omega
    exact dvd_mul_left_of_dvd (prime_dvd_binom hp h1 h2)
  rcases hdvd with ⟨q, hq⟩
  rw [hexp, htop, hmid, hq]
  have heq : 1 + p * q + a ^ p = (a ^ p + 1) + p * q := by omega
  rw [heq, Nat.add_mul_mod_self_left]

theorem pow_prime_mod_eq {p : Nat} (hp : isPrime p) :
    ∀ a : Nat, a ^ p % p = a % p
  | 0 => by
    have hp0 : 0 < p := by have := hp.1; omega
    have hs : p = (p - 1) + 1 := by have := hp.1; omega
    rw [hs, Nat.pow_succ, Nat.mul_zero, Nat.zero_mod]
  | a + 1 => by
    have ih := pow_prime_mod_eq hp a
    rw [pow_prime_succ_mod hp a, Nat.add_mod, ih, ← Nat.add_mod]

theorem mod_add_cancel_dvd {x y p : Nat} (hp : 0 < p) (h : (x + y) % p = y % p) :
    p ∣ x := by
  have hx : x % p < p := Nat.mod_lt x hp
  have hy : y % p < p := Nat.mod_lt y hp
  rw [Nat.add_mod] at h
  have hzero : x % p = 0 := by
    by_cases hsum : x % p + y % p < p
    · rw [Nat.mod_eq_of_lt hsum] at h
      omega
    · have hge : p ≤ x % p + y % p := by omega
      have hlt2 : x % p + y % p - p < p := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at h
      omega
  exact Nat.dvd_of_mod_eq_zero hzero

theorem fermat_little_one {p a : Nat} (hp : isPrime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hp2 := hp.1
  have ha_pos : 1 ≤ a := by
    by_cases ha0 : a = 0
    · subst ha0
      exact False.elim (hnd (Nat.dvd_zero p))
    · omega
  have hpow_pos : 1 ≤ a ^ (p - 1) := Nat.one_le_pow (p - 1) a ha_pos
  let w := a ^ (p - 1) - 1
  have hdecomp : a ^ (p - 1) = w + 1 := (Nat.sub_add_cancel hpow_pos).symm
  have hap : a ^ p = a * w + a := by
    have hs : p = (p - 1) + 1 := by omega
    calc
      a ^ p = a ^ ((p - 1) + 1) := by rw [← hs]
      _ = a ^ (p - 1) * a := Nat.pow_succ a (p - 1)
      _ = (w + 1) * a := by rw [hdecomp]
      _ = a * w + a := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm w a]
  have hflt := pow_prime_mod_eq hp a
  rw [hap] at hflt
  have hdvd_mul : p ∣ a * w := mod_add_cancel_dvd (by omega) hflt
  rcases euclid_prime_dvd_mul hp hdvd_mul with hda | hdw
  · exact False.elim (hnd hda)
  · rcases hdw with ⟨q, hq⟩
    rw [hdecomp, hq, Nat.add_comm (p * q) 1, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

/-! ## 3. 2-Adic Order Divisibility and Euler / Euler-Lucas Congruences (HYP-N2-M1) -/

theorem exists_pow_two_mul_odd (M : Nat) (hM : 0 < M) :
    ∃ j k : Nat, M = 2 ^ j * (2 * k + 1) := by
  if hodd : M % 2 = 1 then
    exact ⟨0, M / 2, by omega⟩
  else
    have hhalf_pos : 0 < M / 2 := by omega
    have hlt : M / 2 < M := Nat.div_lt_self hM (by decide)
    have ⟨j, k, hj⟩ := exists_pow_two_mul_odd (M / 2) hhalf_pos
    refine ⟨j + 1, k, ?_⟩
    calc
      M = 2 * (M / 2) := by omega
      _ = 2 * (2 ^ j * (2 * k + 1)) := by rw [hj]
      _ = 2 ^ (j + 1) * (2 * k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
termination_by M

theorem pow_mod_eq_one {a t m : Nat} (hm : 2 ≤ m) (h : a % m = 1) :
    (a ^ t) % m = 1 := by
  induction t with
  | zero =>
    simp only [Nat.pow_zero]
    exact Nat.mod_eq_of_lt (by omega)
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, h]
    simp only [Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)

theorem pow_odd_of_sq_mod_eq_one {b m : Nat} (hm : 2 ≤ m) (hsq : (b * b) % m = 1) :
    ∀ k : Nat, b ^ (2 * k + 1) % m = b % m
  | 0 => by simp
  | k + 1 => by
    have ih := pow_odd_of_sq_mod_eq_one hm hsq k
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hexp, Nat.pow_add, Nat.pow_two]
    rw [Nat.mul_mod, ih, hsq, Nat.mul_one, Nat.mod_mod]

theorem order_pow_two_dvd {a m r M : Nat} (hm : 2 ≤ m) (hM : 0 < M)
    (hr : 0 < r)
    (htop : a ^ (2 ^ r) % m = 1)
    (hhalf : a ^ (2 ^ (r - 1)) % m ≠ 1)
    (hpow : a ^ M % m = 1) :
    2 ^ r ∣ M := by
  rcases exists_pow_two_mul_odd M hM with ⟨j, k, hMk⟩
  by_cases hj : r ≤ j
  · rw [hMk]
    exact dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hj)
  · have hlt : j ≤ r - 1 := by omega
    let s := r - 1 - j
    have hjs : j + s = r - 1 := by omega
    have hexp_mul : M * 2 ^ s = 2 ^ (r - 1) * (2 * k + 1) := by
      calc
        M * 2 ^ s = (2 ^ j * (2 * k + 1)) * 2 ^ s := by rw [hMk]
        _ = (2 ^ j * 2 ^ s) * (2 * k + 1) := by ac_rfl
        _ = 2 ^ (j + s) * (2 * k + 1) := by rw [← Nat.pow_add]
        _ = 2 ^ (r - 1) * (2 * k + 1) := by rw [hjs]
    have hlhs : a ^ (M * 2 ^ s) % m = 1 := by
      rw [Nat.pow_mul]
      exact pow_mod_eq_one hm hpow
    have hsq : (a ^ (2 ^ (r - 1)) * a ^ (2 ^ (r - 1))) % m = 1 := by
      have hrs : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
        have hs : r = (r - 1) + 1 := by omega
        calc
          2 ^ r = 2 ^ ((r - 1) + 1) := by rw [← hs]
          _ = 2 ^ (r - 1) * 2 := Nat.pow_succ _ _
          _ = 2 ^ (r - 1) + 2 ^ (r - 1) := Nat.mul_two _
      rw [← Nat.pow_add, ← hrs]
      exact htop
    have hrhs : a ^ (2 ^ (r - 1) * (2 * k + 1)) % m = a ^ (2 ^ (r - 1)) % m := by
      rw [Nat.pow_mul]
      exact pow_odd_of_sq_mod_eq_one hm hsq k
    rw [hexp_mul, hrhs] at hlhs
    exact False.elim (hhalf hlhs)

theorem fermat_prime_ge_three {n p : Nat} (hp : isPrime p) (hd : p ∣ fermatNum n) :
    3 ≤ p := by
  have hp2 := hp.1
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    exact False.elim (not_two_dvd_fermatNum n hd)
  · omega

theorem mod_pred_of_dvd_succ {x p : Nat} (hp : 3 ≤ p) (hd : p ∣ x + 1) :
    x % p = p - 1 := by
  rcases hd with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    by_cases hq0 : q = 0
    · subst hq0; omega
    · omega
  have hps : q = (q - 1) + 1 := by omega
  have hq_eq : p * q = p * (q - 1) + p := by
    calc
      p * q = p * ((q - 1) + 1) := by rw [← hps]
      _ = p * (q - 1) + p * 1 := Nat.mul_add p (q - 1) 1
      _ = p * (q - 1) + p := by rw [Nat.mul_one]
  have hx : x = p * (q - 1) + (p - 1) := by omega
  rw [hx, Nat.add_comm (p * (q - 1)) (p - 1), Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem sq_pred_mod {x p : Nat} (hp : 3 ≤ p) (h : x % p = p - 1) :
    (x * x) % p = 1 := by
  rw [Nat.mul_mod, h]
  let k := p - 2
  have hk : p = k + 2 := by omega
  have hk1 : p - 1 = k + 1 := by omega
  have hid : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
    rw [hk1]
    change (k + 1) * (k + 1) = p * k + 1
    rw [hk]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [hid, Nat.add_comm (p * (p - 2)) 1, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem pow_mod_congr {x z p : Nat} (t : Nat) (h : x % p = z % p) :
    (x ^ t) % p = (z ^ t) % p := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (z ^ t) z p, ih, h]

theorem fermat_factor_euler {n p : Nat} (hp : isPrime p) (hd : p ∣ fermatNum n) :
    2 ^ (n + 1) ∣ p - 1 := by
  have hp3 : 3 ≤ p := fermat_prime_ge_three hp hd
  have h2_nd : ¬ (p ∣ 2) := by
    intro h2
    have := Nat.le_of_dvd (by decide) h2
    omega
  have hflt : 2 ^ (p - 1) % p = 1 := fermat_little_one hp h2_nd
  have hhalf : 2 ^ (2 ^ n) % p = p - 1 := mod_pred_of_dvd_succ hp3 hd
  have hhalf_ne : 2 ^ (2 ^ ((n + 1) - 1)) % p ≠ 1 := by
    simp only [Nat.add_sub_cancel, hhalf]
    omega
  have htop : 2 ^ (2 ^ (n + 1)) % p = 1 := by
    have hp2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hp2, Nat.pow_add]
    exact sq_pred_mod hp3 hhalf
  exact order_pow_two_dvd (by omega) (by omega) (Nat.succ_pos n) htop hhalf_ne hflt

theorem fermat_factor_lucas {n p : Nat} (hn : 2 ≤ n) (hp : isPrime p) (hd : p ∣ fermatNum n) :
    2 ^ (n + 2) ∣ p - 1 := by
  have hp3 : 3 ≤ p := fermat_prime_ge_three hp hd
  let m := n - 2
  let q := 2 ^ m
  let a := 2 ^ q
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have ha2 : 2 ≤ a := by
    have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq1
    omega
  have haa4 : 4 ≤ a * a := by
    have : 2 * 2 ≤ a * a := Nat.mul_le_mul ha2 ha2
    omega
  let z := a * a - 2
  have hz : a * a = z + 2 := by omega
  let y := a * (z + 1)
  have h4exp : 2 ^ n = q * 4 := by
    have hnm : n = m + 2 := by omega
    rw [hnm, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  have ha4 : 2 ^ (2 ^ n) = a ^ 4 := by
    rw [h4exp, Nat.pow_mul]
  have hf : fermatNum n = (z + 2) * (z + 2) + 1 := by
    rw [fermatNum, ha4]
    have h4eq : a ^ 4 = (a * a) * (a * a) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    rw [h4eq, hz]
  have hy_sq : y * y = z * fermatNum n + 2 := by
    rw [hf]
    have hya : y * y = (a * a) * ((z + 1) * (z + 1)) := by dsimp [y]; ac_rfl
    rw [hya, hz]
    calc
      (z + 2) * ((z + 1) * (z + 1))
        = (z + 2) * (z * z + 2 * z + 1) := by
          congr 1; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      _ = z * (z * z + 4 * z + 5) + 2 := by
          simp only [Nat.add_mul, Nat.mul_add]
          have hc1 : z * (2 * z) = 2 * (z * z) := by ac_rfl
          have hc2 : 2 * (2 * z) = 4 * z := by omega
          have hc3 : z * (4 * z) = 4 * (z * z) := by ac_rfl
          omega
      _ = z * ((z + 2) * (z + 2) + 1) + 2 := by
          congr 1; congr 1
          simp only [Nat.add_mul, Nat.mul_add]
          have hc4 : z * 2 = 2 * z := Nat.mul_comm z 2
          omega
  have hy_sq_mod : (y * y) % p = 2 % p := by
    rcases hd with ⟨t, ht⟩
    rw [hy_sq, ht]
    have heq : z * (p * t) + 2 = 2 + p * (z * t) := by ac_rfl
    rw [heq, Nat.add_mul_mod_self_left]
  have hy_nd : ¬ (p ∣ y) := by
    intro hpy
    have hpy2 : p ∣ y * y := dvd_mul_left_of_dvd hpy
    rw [hy_sq] at hpy2
    have hpzf : p ∣ z * fermatNum n := dvd_mul_right_of_dvd hd
    have hp2 : p ∣ 2 := (Nat.dvd_add_right hpzf).mp hpy2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  have hy_flt : y ^ (p - 1) % p = 1 := fermat_little_one hp hy_nd
  have hy_half_eq : y ^ (2 ^ (n + 1)) % p = 2 ^ (2 ^ n) % p := by
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hy2 : y ^ (2 * 2 ^ n) = (y * y) ^ (2 ^ n) := by
      rw [Nat.pow_mul, Nat.pow_two]
    rw [hpow2, hy2]
    exact pow_mod_congr (2 ^ n) hy_sq_mod
  have h2half : 2 ^ (2 ^ n) % p = p - 1 := mod_pred_of_dvd_succ hp3 hd
  have hy_half : y ^ (2 ^ (n + 1)) % p = p - 1 := by rw [hy_half_eq, h2half]
  have hy_half_ne : y ^ (2 ^ ((n + 2) - 1)) % p ≠ 1 := by
    have hs : (n + 2) - 1 = n + 1 := rfl
    rw [hs, hy_half]
    omega
  have hy_top : y ^ (2 ^ (n + 2)) % p = 1 := by
    have hp2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hp2, Nat.pow_add]
    exact sq_pred_mod hp3 hy_half
  exact order_pow_two_dvd (by omega) (by omega) (Nat.succ_pos (n + 1)) hy_top hy_half_ne hy_flt

theorem fermat_factor_lucas_mod {n p : Nat} (hn : 2 ≤ n) (hp : isPrime p)
    (hd : p ∣ fermatNum n) : p % 2 ^ (n + 2) = 1 := by
  have hp3 := fermat_prime_ge_three hp hd
  rcases fermat_factor_lucas hn hp hd with ⟨q, hq⟩
  have hpeq : p = 1 + 2 ^ (n + 2) * q := by omega
  have hmod_gt : 1 < 2 ^ (n + 2) := by
    have h4 : 4 ≤ n + 2 := by omega
    have h16 : 2 ^ 4 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) h4
    omega
  rw [hpeq, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hmod_gt

/-! ## 4. Balanced trial division: O(B) trials, O(log B) recursion depth -/

def noDivFuel : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, len => len == 0
  | _ + 1, _, _, 0 => true
  | _ + 1, p, lo, 1 => p % lo != 0
  | fuel + 1, p, lo, len =>
    let half := len / 2
    noDivFuel fuel p lo half && noDivFuel fuel p (lo + half) (len - half)

theorem noDivFuel_sound (p : Nat) :
    ∀ fuel len lo, noDivFuel fuel p lo len = true → ∀ d, lo ≤ d → d < lo + len → ¬ (d ∣ p)
  | 0, len, lo, h, d, h1, h2 => by
    simp only [noDivFuel, beq_iff_eq] at h
    omega
  | _ + 1, 0, lo, _, d, h1, h2 => by omega
  | _ + 1, 1, lo, h, d, h1, h2 => by
    have hdeq : d = lo := by omega
    subst hdeq
    simp only [noDivFuel, bne_iff_ne, ne_eq] at h
    intro hd
    exact h (Nat.mod_eq_zero_of_dvd hd)
  | fuel + 1, n + 2, lo, h, d, h1, h2 => by
    have hand :
        noDivFuel fuel p lo ((n + 2) / 2) = true ∧
          noDivFuel fuel p (lo + (n + 2) / 2) ((n + 2) - (n + 2) / 2) = true := by
      simpa only [noDivFuel, Bool.and_eq_true] using h
    by_cases hd_lt : d < lo + (n + 2) / 2
    · exact noDivFuel_sound p fuel ((n + 2) / 2) lo hand.1 d h1 hd_lt
    · exact noDivFuel_sound p fuel ((n + 2) - (n + 2) / 2) (lo + (n + 2) / 2) hand.2 d
        (by omega) (by omega)

theorem isPrime_of_bounded {p B fuel : Nat} (hp : 2 ≤ p) (hB : p < B * B)
    (hdiv : noDivFuel fuel p 2 (B - 2) = true) : isPrime p := by
  refine ⟨hp, fun d _ hdp => ?_⟩
  rcases hdp with ⟨k, hpk⟩
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · subst h0; simp at hpk; omega
    · omega
  have hk_pos : 0 < k := by
    by_cases h0 : k = 0
    · subst h0; simp at hpk; omega
    · omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hk1 : k = 1
    · rw [hk1, Nat.mul_one] at hpk
      exact Or.inr hpk.symm
    · have hd2 : 2 ≤ d := by omega
      have hk2 : 2 ≤ k := by omega
      by_cases hdB : d < B
      · exfalso
        exact noDivFuel_sound p fuel (B - 2) 2 hdiv d hd2 (by omega) ⟨k, hpk⟩
      · have hkB : k < B := by
          by_cases hklt : k < B
          · exact hklt
          · have h1 : B ≤ d := by omega
            have h2 : B ≤ k := by omega
            have hmul : B * B ≤ d * k := Nat.mul_le_mul h1 h2
            omega
        exfalso
        exact noDivFuel_sound p fuel (B - 2) 2 hdiv k hk2 (by omega) ⟨d, by rw [hpk, Nat.mul_comm]⟩

theorem fermat_0_prime : isPrime (fermatNum 0) :=
  isPrime_of_bounded (B := 2) (fuel := 1) (by decide) (by decide) (by decide)

theorem fermat_1_prime : isPrime (fermatNum 1) :=
  isPrime_of_bounded (B := 3) (fuel := 2) (by decide) (by decide) (by decide)

theorem fermat_2_prime : isPrime (fermatNum 2) :=
  isPrime_of_bounded (B := 5) (fuel := 3) (by decide) (by decide) (by decide)

theorem fermat_3_prime : isPrime (fermatNum 3) :=
  isPrime_of_bounded (B := 17) (fuel := 5) (by decide) (by decide) (by decide)

theorem fermat_4_prime : isPrime (fermatNum 4) :=
  isPrime_of_bounded (B := 257) (fuel := 9) (by decide) (by decide) (by decide)

theorem fermat_coprime_3_5 : Nat.gcd (fermatNum 3) (fermatNum 5) = 1 :=
  fermat_coprime (by decide)

theorem prime_641 : isPrime 641 :=
  isPrime_of_bounded (B := 26) (fuel := 6) (by decide) (by decide) (by decide)

theorem dvd_641_fermat5 : 641 ∣ fermatNum 5 := by decide

theorem lucas_641_mod_128 : 641 % 2 ^ (5 + 2) = 1 :=
  fermat_factor_lucas_mod (by decide) prime_641 dvd_641_fermat5

/-! ## Part 4: Pépin's Primality Criterion (Constructive Euler-Gauss Bijection) -/

/-- Bounded upward search for the least divisor `≥ d` of `m`. -/
def firstDiv (m d : Nat) : Nat → Nat
  | 0 => m
  | fuel + 1 =>
      if d ≥ m then m
      else if d ∣ m then d
      else firstDiv m (d + 1) fuel

theorem firstDiv_dvd (m d fuel : Nat) : firstDiv m d fuel ∣ m := by
  induction fuel generalizing d with
  | zero => exact Nat.dvd_refl m
  | succ f ih =>
      unfold firstDiv
      split
      · exact Nat.dvd_refl m
      · split
        · assumption
        · exact ih (d + 1)

theorem firstDiv_ge_two {m d fuel : Nat} (hm : 2 ≤ m) (hd : 2 ≤ d) :
    2 ≤ firstDiv m d fuel := by
  induction fuel generalizing d with
  | zero => exact hm
  | succ f ih =>
      unfold firstDiv
      split
      · exact hm
      · split
        · exact hd
        · exact ih (by omega)

theorem firstDiv_no_lt_dvd {m d fuel : Nat} (hd : 2 ≤ d) (hfuel : m - d ≤ fuel)
    (hmin : ∀ k, 2 ≤ k → k < d → ¬ (k ∣ m)) :
    ∀ k, 2 ≤ k → k < firstDiv m d fuel → ¬ (k ∣ m) := by
  induction fuel generalizing d with
  | zero =>
      intro k hk2 hlt
      exact hmin k hk2 (by unfold firstDiv at hlt; omega)
  | succ f ih =>
      unfold firstDiv
      split
      · intro k hk2 hlt
        exact hmin k hk2 (by omega)
      · split
        · intro k hk2 hlt
          exact hmin k hk2 hlt
        · refine ih (by omega) (by omega) ?_
          intro k hk2 hlt hdvd
          cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with
          | inl hlt' => exact hmin k hk2 hlt' hdvd
          | inr heq => subst heq; contradiction

/-- Constructive existence of a prime factor for every `m ≥ 2`. -/
theorem exists_prime_dvd {m : Nat} (hm : 2 ≤ m) :
    ∃ p, isPrime p ∧ p ∣ m := by
  refine ⟨firstDiv m 2 m, ⟨firstDiv_ge_two hm (by decide), ?_⟩, firstDiv_dvd m 2 m⟩
  intro e he_lt he_dvd
  have hem : e ∣ m := Nat.dvd_trans he_dvd (firstDiv_dvd m 2 m)
  cases e with
  | zero =>
      have hm0 : m = 0 := Nat.eq_zero_of_zero_dvd hem
      omega
  | succ e' =>
      cases e' with
      | zero => exact Or.inl rfl
      | succ e'' =>
          have he2 : 2 ≤ e'' + 2 := by omega
          have heq_or_lt := Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp he_lt)
          cases heq_or_lt with
          | inl hlt =>
              exfalso
              exact firstDiv_no_lt_dvd (m := m) (d := 2) (fuel := m)
                (by decide) (by omega) (fun k hk2 hlt2 => by omega)
                (e'' + 2) he2 hlt hem
          | inr heq => exact Or.inr heq

theorem fermatNum_half_exp {n : Nat} (_hn : 1 ≤ n) :
    (fermatNum n - 1) / 2 = 2 ^ (2 ^ n - 1) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hexp : 2 ^ n = (2 ^ n - 1) + 1 := (Nat.sub_add_cancel h1).symm
  have hpow : 2 ^ (2 ^ n) = 2 ^ (2 ^ n - 1) * 2 :=
    (congrArg (2 ^ ·) hexp).trans (Nat.pow_succ 2 (2 ^ n - 1))
  unfold fermatNum
  omega

/-- Pépin sufficiency: if `3 ^ ((F_n - 1) / 2) ≡ F_n - 1 (mod F_n)` for `n ≥ 1`, then `F_n` is prime. -/
theorem pepin_sufficient {n : Nat} (hn : 1 ≤ n)
    (hpepin : 3 ^ ((fermatNum n - 1) / 2) % fermatNum n = fermatNum n - 1) :
    isPrime (fermatNum n) := by
  have hF3 : 3 ≤ fermatNum n := fermatNum_ge_three n
  have hF2 : 2 ≤ fermatNum n := Nat.le_trans (by decide : 2 ≤ 3) hF3
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd hF2
  have hp3 : 3 ≤ p := fermat_prime_ge_three hp hpd
  have hhalf_exp : (fermatNum n - 1) / 2 = 2 ^ (2 ^ n - 1) := fermatNum_half_exp hn
  rw [hhalf_exp] at hpepin
  have hmod_succ : (3 ^ (2 ^ (2 ^ n - 1)) + 1) % fermatNum n = 0 := by
    rw [Nat.add_mod, hpepin, Nat.mod_eq_of_lt (by omega : 1 < fermatNum n)]
    have hsum : fermatNum n - 1 + 1 = fermatNum n := by omega
    rw [hsum, Nat.mod_self]
  have hF_dvd : fermatNum n ∣ 3 ^ (2 ^ (2 ^ n - 1)) + 1 := Nat.dvd_of_mod_eq_zero hmod_succ
  have hp_dvd_succ : p ∣ 3 ^ (2 ^ (2 ^ n - 1)) + 1 := Nat.dvd_trans hpd hF_dvd
  have hmod_half : 3 ^ (2 ^ (2 ^ n - 1)) % p = p - 1 :=
    mod_pred_of_dvd_succ hp3 hp_dvd_succ
  have hhalf_ne : 3 ^ (2 ^ (2 ^ n - 1)) % p ≠ 1 := by omega
  have hsq : (3 ^ (2 ^ (2 ^ n - 1)) * 3 ^ (2 ^ (2 ^ n - 1))) % p = 1 :=
    sq_pred_mod hp3 hmod_half
  have htop : 3 ^ (2 ^ (2 ^ n)) % p = 1 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hexp : 2 ^ n = (2 ^ n - 1) + 1 := (Nat.sub_add_cancel h1).symm
    have hsucc : 2 ^ (2 ^ n) = 2 ^ (2 ^ n - 1) * 2 :=
      (congrArg (2 ^ ·) hexp).trans (Nat.pow_succ 2 (2 ^ n - 1))
    have hpow2 : 2 ^ (2 ^ n) = 2 ^ (2 ^ n - 1) + 2 ^ (2 ^ n - 1) := by omega
    rw [hpow2, Nat.pow_add]
    exact hsq
  have hnd3 : ¬ (p ∣ 3) := by
    intro h3
    have hpos_exp : 1 ≤ 2 ^ (2 ^ n - 1) := Nat.one_le_pow _ 2 (by decide)
    have hpow_dvd : 3 ∣ 3 ^ (2 ^ (2 ^ n - 1)) := by
      have hsub : 2 ^ (2 ^ n - 1) = (2 ^ (2 ^ n - 1) - 1) + 1 := (Nat.sub_add_cancel hpos_exp).symm
      rw [hsub, Nat.pow_succ]
      exact Nat.dvd_mul_left 3 _
    have hp_dvd_pow : p ∣ 3 ^ (2 ^ (2 ^ n - 1)) := Nat.dvd_trans h3 hpow_dvd
    have hz : 3 ^ (2 ^ (2 ^ n - 1)) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd_pow
    omega
  have hferm : 3 ^ (p - 1) % p = 1 := fermat_little_one hp hnd3
  have hdvd : 2 ^ (2 ^ n) ∣ p - 1 := by
    refine order_pow_two_dvd (a := 3) (m := p) (r := 2 ^ n) (M := p - 1)
      (isPrime_ge_two hp) (by omega) (Nat.one_le_pow n 2 (by decide))
      htop hhalf_ne hferm
  have hle_sub : 2 ^ (2 ^ n) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  have hF_le_p : fermatNum n ≤ p := by
    unfold fermatNum
    omega
  have hp_le_F : p ≤ fermatNum n := Nat.le_of_dvd (fermatNum_pos n) hpd
  have heq : p = fermatNum n := Nat.le_antisymm hp_le_F hF_le_p
  rw [← heq]
  exact hp

private theorem pow_two_two_pow_mod_12 : ∀ k : Nat, 2 ^ (2 ^ (k + 1)) % 12 = 4
  | 0 => rfl
  | k + 1 => by
      have ih := pow_two_two_pow_mod_12 k
      have hsplit : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        omega
      rw [hsplit, Nat.pow_add, Nat.mul_mod, ih]

theorem fermatNum_mod_12 {n : Nat} (hn : 1 ≤ n) : fermatNum n % 12 = 5 := by
  have hn' : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  rw [hn']
  unfold fermatNum
  rw [Nat.add_mod, pow_two_two_pow_mod_12 (n - 1)]

private def gaussMap3 (k x : Nat) : Nat :=
  if x ≤ 2 * k then 3 * x
  else if x ≤ 4 * k + 1 then (12 * k + 5) - 3 * x
  else 3 * x - (12 * k + 5)

private def gaussInv3 (k y : Nat) : Nat :=
  if y % 3 = 0 then y / 3
  else if y % 3 = 2 then ((12 * k + 5) - y) / 3
  else ((12 * k + 5) + y) / 3

private theorem gaussMap3_bounds {k x : Nat} (hx1 : 1 ≤ x) (hx2 : x ≤ 6 * k + 2) :
    1 ≤ gaussMap3 k x ∧ gaussMap3 k x ≤ 6 * k + 2 := by
  unfold gaussMap3
  cases Decidable.em (x ≤ 2 * k) with
  | inl h1 =>
      rw [if_pos h1]
      exact ⟨by omega, by omega⟩
  | inr h1 =>
      rw [if_neg h1]
      cases Decidable.em (x ≤ 4 * k + 1) with
      | inl h2 =>
          rw [if_pos h2]
          exact ⟨by omega, by omega⟩
      | inr h2 =>
          rw [if_neg h2]
          exact ⟨by omega, by omega⟩

private theorem gaussInv3_bounds {k y : Nat} (hy1 : 1 ≤ y) (hy2 : y ≤ 6 * k + 2) :
    1 ≤ gaussInv3 k y ∧ gaussInv3 k y ≤ 6 * k + 2 := by
  unfold gaussInv3
  cases Decidable.em (y % 3 = 0) with
  | inl h0 =>
      rw [if_pos h0]
      exact ⟨by omega, by omega⟩
  | inr h0 =>
      rw [if_neg h0]
      cases Decidable.em (y % 3 = 2) with
      | inl h2 =>
          rw [if_pos h2]
          exact ⟨by omega, by omega⟩
      | inr h2 =>
          rw [if_neg h2]
          exact ⟨by omega, by omega⟩

private theorem gaussInv3_gaussMap3 {k x : Nat} (hx1 : 1 ≤ x) (_hx2 : x ≤ 6 * k + 2) :
    gaussInv3 k (gaussMap3 k x) = x := by
  unfold gaussMap3 gaussInv3
  cases Decidable.em (x ≤ 2 * k) with
  | inl h1 => simp [h1]
  | inr h1 =>
    cases Decidable.em (x ≤ 4 * k + 1) with
    | inl h2 =>
      have hm3 : (12 * k + 5 - 3 * x) % 3 = 2 := by omega
      simp [h1, h2, hm3]
      omega
    | inr h2 =>
      have hm0 : (3 * x - (12 * k + 5)) % 3 ≠ 0 := by omega
      have hm2 : (3 * x - (12 * k + 5)) % 3 ≠ 2 := by omega
      simp [h1, h2, hm0, hm2]
      omega

private theorem gaussMap3_gaussInv3 {k y : Nat} (hy1 : 1 ≤ y) (hy2 : y ≤ 6 * k + 2) :
    gaussMap3 k (gaussInv3 k y) = y := by
  unfold gaussInv3 gaussMap3
  cases Decidable.em (y % 3 = 0) with
  | inl h0 =>
    have hb : y / 3 ≤ 2 * k := by omega
    simp [h0, hb]
    omega
  | inr h0 =>
    cases Decidable.em (y % 3 = 2) with
    | inl h2 =>
      have hb1 : ¬ (((12 * k + 5) - y) / 3 ≤ 2 * k) := by omega
      have hb2 : ((12 * k + 5) - y) / 3 ≤ 4 * k + 1 := by omega
      simp [h2, hb1, hb2]
      omega
    | inr h2 =>
      have hb1 : ¬ (((12 * k + 5) + y) / 3 ≤ 2 * k) := by omega
      have hb2 : ¬ (((12 * k + 5) + y) / 3 ≤ 4 * k + 1) := by omega
      simp [h0, h2, hb1, hb2]
      omega

private def range1 : Nat → List Nat
  | 0 => []
  | n + 1 => range1 n ++ [n + 1]

private def count1 (z : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if z = y then count1 z ys + 1 else count1 z ys

private def erase1 (z : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if z = y then ys else y :: erase1 z ys

private def nodup1 : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ nodup1 xs

private def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

private theorem mem_range1 (n x : Nat) : x ∈ range1 n ↔ 1 ≤ x ∧ x ≤ n := by
  induction n with
  | zero =>
      constructor
      · intro h
        simp [range1] at h
      · intro h
        omega
  | succ n ih =>
      simp only [range1, List.mem_append, List.mem_singleton, ih]
      constructor
      · intro h
        cases h with
        | inl h' => exact ⟨h'.1, by omega⟩
        | inr heq => subst heq; exact ⟨by omega, Nat.le_refl _⟩
      · intro ⟨h1, h2⟩
        cases Nat.lt_or_eq_of_le h2 with
        | inl hlt => exact Or.inl ⟨h1, Nat.lt_succ_iff.mp hlt⟩
        | inr heq => exact Or.inr heq

private theorem count1_append (z : Nat) (xs ys : List Nat) :
    count1 z (xs ++ ys) = count1 z xs + count1 z ys := by
  induction xs with
  | nil => simp [count1]
  | cons x xs ih =>
      simp [count1, ih]
      split <;> omega

private theorem count1_range1 (n z : Nat) :
    count1 z (range1 n) = if 1 ≤ z ∧ z ≤ n then 1 else 0 := by
  induction n with
  | zero =>
      simp [range1, count1]
      omega
  | succ n ih =>
      rw [range1, count1_append, ih]
      simp only [count1]
      cases Decidable.em (z = n + 1) with
      | inl hzn =>
        subst hzn
        cases Decidable.em (1 ≤ n + 1) with
        | inl _ =>
          have hnot : ¬ (n + 1 ≤ n) := by omega
          simp [hnot]
        | inr h1 => omega
      | inr hzn =>
        cases Decidable.em (1 ≤ z) with
        | inl h1 =>
          cases Decidable.em (z ≤ n) with
          | inl hle =>
            have hle1 : z ≤ n + 1 := by omega
            simp [hzn, h1, hle, hle1]
          | inr hle =>
            have hle1 : ¬ (z ≤ n + 1) := by omega
            simp [hzn, h1, hle, hle1]
        | inr h1 => simp [hzn, h1]

private theorem nodup1_append {xs ys : List Nat} (hxs : nodup1 xs) (hys : nodup1 ys)
    (hdisj : ∀ z, z ∈ xs → z ∉ ys) : nodup1 (xs ++ ys) := by
  induction xs with
  | nil => exact hys
  | cons x xs ih =>
      simp [nodup1] at hxs ⊢
      exact ⟨⟨hxs.1, fun h => hdisj x List.mem_cons_self h⟩,
        ih hxs.2 (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩

private theorem nodup1_range1 (n : Nat) : nodup1 (range1 n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
      refine nodup1_append ih ⟨by simp, trivial⟩ ?_
      intro z hz hmem
      simp at hmem
      rw [mem_range1] at hz
      omega

private theorem nodup1_map {xs : List Nat} {f : Nat → Nat} (hnd : nodup1 xs)
    (hinj : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) :
    nodup1 (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      simp [nodup1] at hnd ⊢
      refine ⟨?_, ih hnd.2 (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))⟩
      intro y hy hyfx
      have heq := hinj y x (List.mem_cons_of_mem x hy) List.mem_cons_self hyfx
      subst heq
      exact hnd.1 hy

private theorem count1_eq_zero_of_not_mem {z : Nat} {xs : List Nat} (h : z ∉ xs) :
    count1 z xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [count1]
      split
      · next heq => subst heq; exact absurd List.mem_cons_self h
      · exact ih (fun hm => h (List.mem_cons_of_mem x hm))

private theorem count1_eq_one_of_nodup1_mem {z : Nat} {xs : List Nat}
    (hnd : nodup1 xs) (hmem : z ∈ xs) : count1 z xs = 1 := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      simp [nodup1] at hnd
      simp [count1]
      cases hmem with
      | head =>
          rw [if_pos rfl, count1_eq_zero_of_not_mem hnd.1]
      | tail _ hm =>
          split
          · next heq => subst heq; exact absurd hm hnd.1
          · exact ih hnd.2 hm

private theorem mem_of_count1_pos {z : Nat} {xs : List Nat} (h : 0 < count1 z xs) :
    z ∈ xs := by
  induction xs with
  | nil => simp [count1] at h
  | cons x xs ih =>
      simp [count1] at h
      split at h
      · next heq => subst heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih h)

private theorem listProd_erase1 {z : Nat} {xs : List Nat} (hmem : z ∈ xs) :
    listProd xs = z * listProd (erase1 z xs) := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      simp [erase1, listProd]
      cases hmem with
      | head => rw [if_pos rfl]
      | tail _ hm =>
          split
          · next heq => subst heq; rfl
          · simp [listProd, ih hm]
            rw [← Nat.mul_assoc, Nat.mul_comm x z, Nat.mul_assoc]

private theorem count1_erase1 (w z : Nat) (xs : List Nat) :
    count1 w (erase1 z xs) = if w = z then count1 w xs - 1 else count1 w xs := by
  induction xs with
  | nil => simp [erase1, count1]
  | cons x xs ih =>
      simp only [erase1]
      cases Decidable.em (z = x) with
      | inl hzx =>
        rw [if_pos hzx]
        subst hzx
        simp only [count1]
        cases Decidable.em (w = z) with
        | inl hwz => subst hwz; simp
        | inr hwz => simp [hwz]
      | inr hzx =>
        rw [if_neg hzx]
        simp only [count1, ih]
        cases Decidable.em (w = x) with
        | inl hwx =>
          cases Decidable.em (w = z) with
          | inl hwz => subst hwx; exact absurd hwz.symm hzx
          | inr hwz => simp [hwx, Ne.symm hzx]
        | inr hwx =>
          cases Decidable.em (w = z) with
          | inl hwz => simp [hwz, hzx]
          | inr hwz => simp [hwx, hwz]

private theorem listProd_eq_of_count1_eq :
    ∀ (xs ys : List Nat), (∀ z, count1 z xs = count1 z ys) → listProd xs = listProd ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
      have hy := h y
      simp only [count1] at hy
      exact absurd hy (Nat.ne_of_lt (Nat.succ_pos _))
  | x :: xs, ys, h => by
      have hxpos : 0 < count1 x ys := by
        rw [← h x]
        simp [count1]
      have hxmem : x ∈ ys := mem_of_count1_pos hxpos
      have ih := listProd_eq_of_count1_eq xs (erase1 x ys) (fun z => by
        rw [count1_erase1, ← h z]
        simp only [count1]
        cases Decidable.em (z = x) with
        | inl hzx => simp [hzx]
        | inr hzx => simp [hzx])
      simp only [listProd, ih]
      exact (listProd_erase1 hxmem).symm

private theorem listProd_map_gaussMap3 (k : Nat) :
    listProd ((range1 (6 * k + 2)).map (gaussMap3 k)) = listProd (range1 (6 * k + 2)) := by
  let L := range1 (6 * k + 2)
  have hnd : nodup1 (L.map (gaussMap3 k)) := by
    refine nodup1_map (nodup1_range1 (6 * k + 2)) ?_
    intro a b ha hb hfab
    rw [mem_range1] at ha hb
    have ha' := gaussInv3_gaussMap3 ha.1 ha.2
    have hb' := gaussInv3_gaussMap3 hb.1 hb.2
    rw [hfab] at ha'
    exact ha'.symm.trans hb'
  refine listProd_eq_of_count1_eq _ _ (fun z => ?_)
  rw [count1_range1]
  cases Decidable.em (1 ≤ z ∧ z ≤ 6 * k + 2) with
  | inl hz =>
    rw [if_pos hz]
    have hg := gaussInv3_bounds hz.1 hz.2
    have hgin : gaussInv3 k z ∈ L := (mem_range1 (6 * k + 2) (gaussInv3 k z)).mpr hg
    have hzmem : z ∈ L.map (gaussMap3 k) := by
      rw [List.mem_map]
      exact ⟨gaussInv3 k z, hgin, gaussMap3_gaussInv3 hz.1 hz.2⟩
    exact count1_eq_one_of_nodup1_mem hnd hzmem
  | inr hz =>
    rw [if_neg hz]
    refine count1_eq_zero_of_not_mem ?_
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, hfx⟩ := hmem
    rw [mem_range1] at hx
    have hb := gaussMap3_bounds hx.1 hx.2
    rw [hfx] at hb
    exact hz hb

private theorem mod_eq_of_add_mod_zero {x y z p : Nat}
    (hx : (x + z) % p = 0) (hy : (y + z) % p = 0) :
    x % p = y % p := by
  cases Decidable.em (p = 0) with
  | inl hp0 => subst hp0; omega
  | inr hp0 =>
    have hxp : 0 < p := Nat.pos_of_ne_zero hp0
    have hx' : (x % p + z % p) % p = 0 := by rw [← Nat.add_mod]; exact hx
    have hy' : (y % p + z % p) % p = 0 := by rw [← Nat.add_mod]; exact hy
    have h1 : x % p < p := Nat.mod_lt x hxp
    have h2 : y % p < p := Nat.mod_lt y hxp
    have h3 : z % p < p := Nat.mod_lt z hxp
    cases Decidable.em (z % p = 0) with
    | inl hz0 =>
      rw [hz0, Nat.add_zero, Nat.mod_eq_of_lt h1] at hx'
      rw [hz0, Nat.add_zero, Nat.mod_eq_of_lt h2] at hy'
      omega
    | inr hz0 =>
      have hx_sum : x % p + z % p = p := by
        have hd := Nat.dvd_of_mod_eq_zero hx'
        obtain ⟨q, hq⟩ := hd
        cases q with
        | zero => omega
        | succ q' =>
            have : p * (q' + 1) = p * q' + p := Nat.mul_succ p q'
            have hq1 : q' = 0 := by
              cases Decidable.em (q' = 0) with
              | inl hq0 => exact hq0
              | inr hq0 =>
                have : p ≤ p * q' := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hq0)
                omega
            subst hq1; omega
      have hy_sum : y % p + z % p = p := by
        have hd := Nat.dvd_of_mod_eq_zero hy'
        obtain ⟨q, hq⟩ := hd
        cases q with
        | zero => omega
        | succ q' =>
            have : p * (q' + 1) = p * q' + p := Nat.mul_succ p q'
            have hq1 : q' = 0 := by
              cases Decidable.em (q' = 0) with
              | inl hq0 => exact hq0
              | inr hq0 =>
                have : p ≤ p * q' := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hq0)
                omega
            subst hq1; omega
      omega

private def flipCount (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
      if 2 * k + 1 ≤ x ∧ x ≤ 4 * k + 1 then flipCount k xs + 1 else flipCount k xs

private theorem flipCount_append (k : Nat) (xs ys : List Nat) :
    flipCount k (xs ++ ys) = flipCount k xs + flipCount k ys := by
  induction xs with
  | nil => simp [flipCount]
  | cons x xs ih =>
      simp only [List.cons_append, flipCount, ih]
      split <;> omega

private theorem flipCount_range1_low (k : Nat) :
    ∀ m, m ≤ 2 * k → flipCount k (range1 m) = 0
  | 0, _ => rfl
  | m + 1, hm => by
      rw [range1, flipCount_append, flipCount_range1_low k m (by omega)]
      simp only [flipCount]
      rw [if_neg (by omega)]

private theorem flipCount_range1_mid (k n : Nat) (h1 : 2 * k ≤ n) (h2 : n ≤ 4 * k + 1) :
    flipCount k (range1 n) = n - 2 * k := by
  induction n with
  | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
  | succ n ih =>
      rw [range1, flipCount_append]
      cases Decidable.em (2 * k ≤ n) with
      | inl hn =>
        rw [ih hn (by omega)]
        simp only [flipCount]
        rw [if_pos ⟨by omega, h2⟩]
        omega
      | inr hn =>
        have heq : n + 1 = 2 * k := by omega
        rw [flipCount_range1_low k n (by omega)]
        simp only [flipCount, Nat.zero_add]
        rw [if_neg (fun h' => by omega)]
        omega

private theorem flipCount_range1_high (k m : Nat) (hm : 4 * k + 1 ≤ m) :
    flipCount k (range1 m) = 2 * k + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
      cases Decidable.em (4 * k + 1 ≤ m) with
      | inl hm' =>
        rw [range1, flipCount_append, ih hm']
        simp only [flipCount]
        rw [if_neg (fun h' => by omega)]
      | inr hm' =>
        have heq : m + 1 = 4 * k + 1 := by omega
        rw [heq, flipCount_range1_mid k (4 * k + 1) (by omega) (Nat.le_refl _)]
        omega

private theorem flipCount_range1_top (k : Nat) :
    flipCount k (range1 (6 * k + 2)) = 2 * k + 1 :=
  flipCount_range1_high k (6 * k + 2) (by omega)

private theorem prod_gaussMap3_mod (k : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 6 * k + 2) →
      if flipCount k xs % 2 = 0 then
        listProd (xs.map (gaussMap3 k)) % (12 * k + 5) =
          (3 ^ xs.length * listProd xs) % (12 * k + 5)
      else
        (listProd (xs.map (gaussMap3 k)) + 3 ^ xs.length * listProd xs) % (12 * k + 5) = 0
  | [], _ => by
      simp [flipCount, listProd]
  | x :: xs, hxs => by
      have hx := hxs x List.mem_cons_self
      have hx_lo : 1 ≤ x := hx.1
      have hx_hi : x ≤ 6 * k + 2 := hx.2
      have ih := prod_gaussMap3_mod k xs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
      let p := 12 * k + 5
      let u := gaussMap3 k x
      let v := 3 * x
      let A := listProd (xs.map (gaussMap3 k))
      let B := 3 ^ xs.length * listProd xs
      have hlen : 3 ^ (x :: xs).length * listProd (x :: xs) = v * B := by
        simp only [List.length_cons, Nat.pow_succ, listProd, v, B]
        calc
          3 ^ xs.length * 3 * (x * listProd xs)
              = (3 ^ xs.length * 3 * x) * listProd xs := (Nat.mul_assoc _ _ _).symm
          _ = (3 * x * 3 ^ xs.length) * listProd xs := by
                rw [Nat.mul_assoc (3 ^ xs.length) 3 x, Nat.mul_comm (3 ^ xs.length) (3 * x)]
          _ = 3 * x * (3 ^ xs.length * listProd xs) := Nat.mul_assoc _ _ _
      have hhead : listProd ((x :: xs).map (gaussMap3 k)) = u * A := rfl
      cases Decidable.em (2 * k + 1 ≤ x ∧ x ≤ 4 * k + 1) with
      | inl hflip =>
        have hflip1 : 2 * k + 1 ≤ x := hflip.1
        have hflip2 : x ≤ 4 * k + 1 := hflip.2
        have huv_eq : u + v = p := by
          dsimp [u, v, p]
          unfold gaussMap3
          rw [if_neg (fun h' => by omega), if_pos hflip2]
          omega
        have hfc : flipCount k (x :: xs) = flipCount k xs + 1 := by
          simp only [flipCount, if_pos hflip]
        rw [hfc]
        cases Decidable.em (flipCount k xs % 2 = 0) with
        | inl hp0 =>
          rw [if_pos hp0] at ih
          rw [if_neg (by omega)]
          rw [hhead, hlen]
          have h1 : (u * A + v * B) % p = ((u * A) % p + (v * B) % p) % p := Nat.add_mod _ _ _
          have h2 : (v * B) % p = (v * A) % p := by
            rw [Nat.mul_mod v B p, ← ih, ← Nat.mul_mod v A p]
          rw [h1, h2, ← Nat.add_mod, ← Nat.add_mul, huv_eq, Nat.mul_mod, Nat.mod_self,
              Nat.zero_mul, Nat.zero_mod]
        | inr hp0 =>
          rw [if_neg hp0] at ih
          rw [if_pos (by omega)]
          rw [hhead, hlen]
          have hvAB : (v * B + v * A) % p = 0 := by
            rw [Nat.add_comm, ← Nat.mul_add, Nat.mul_mod, ih, Nat.mul_zero, Nat.zero_mod]
          have huvA : (u * A + v * A) % p = 0 := by
            rw [← Nat.add_mul, huv_eq, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
          exact mod_eq_of_add_mod_zero huvA hvAB
      | inr hflip =>
        have huv_mod : u % p = v % p := by
          dsimp [u, v, p]
          unfold gaussMap3
          cases Decidable.em (x ≤ 2 * k) with
          | inl hx1 => rw [if_pos hx1]
          | inr hx1 =>
            have hx41 : ¬ (x ≤ 4 * k + 1) := fun hle => hflip ⟨by omega, hle⟩
            rw [if_neg hx1, if_neg hx41]
            have hx_gt : 4 * k + 2 ≤ x := by omega
            have hsub : 3 * x = (3 * x - (12 * k + 5)) + (12 * k + 5) := by omega
            have hr := Nat.add_mod_right (3 * x - (12 * k + 5)) (12 * k + 5)
            rw [← hsub] at hr
            exact hr.symm
        have hfc : flipCount k (x :: xs) = flipCount k xs := by
          simp only [flipCount, if_neg hflip]
        rw [hfc]
        cases Decidable.em (flipCount k xs % 2 = 0) with
        | inl hp0 =>
          rw [if_pos hp0] at ih ⊢
          rw [hhead, hlen, Nat.mul_mod u A p, Nat.mul_mod v B p, huv_mod, ih]
        | inr hp0 =>
          rw [if_neg hp0] at ih ⊢
          rw [hhead, hlen]
          have h1 : (u * A + v * B) % p = ((u % p * (A % p)) % p + (v % p * (B % p)) % p) % p := by
            rw [Nat.add_mod, Nat.mul_mod u A p, Nat.mul_mod v B p]
          have h2 : (v % p * (B % p)) % p = (u % p * (B % p)) % p := by rw [huv_mod]
          rw [h1, h2, ← Nat.mul_mod u A p, ← Nat.mul_mod u B p, ← Nat.add_mod,
              ← Nat.mul_add, Nat.mul_mod, ih, Nat.mul_zero, Nat.zero_mod]

private theorem not_dvd_listProd_range1 {p : Nat} (hp : isPrime p) :
    ∀ m, m < p → ¬ (p ∣ listProd (range1 m))
  | 0, _ => by
      simp [range1, listProd]
      have hp2 := isPrime_ge_two hp
      omega
  | m + 1, hm => by
      have ih := not_dvd_listProd_range1 hp m (by omega)
      have hprod : listProd (range1 (m + 1)) = (m + 1) * listProd (range1 m) := by
        have hfold : ∀ xs : List Nat, ∀ x, listProd (xs ++ [x]) = x * listProd xs := by
          intro xs x
          induction xs with
          | nil => simp [listProd]
          | cons y ys ihy =>
              simp [listProd, ihy]
              rw [Nat.mul_left_comm y x (listProd ys)]
        rw [range1, hfold]
      intro hd
      rw [hprod] at hd
      cases euclid_prime_dvd_mul hp hd with
      | inl hm1 =>
          have hle : p ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hm1
          omega
      | inr htail => exact ih htail

private theorem range1_length : ∀ n : Nat, (range1 n).length = n
  | 0 => rfl
  | n + 1 => by
      simp [range1, List.length_append, range1_length n]

/-- Pépin necessity: every prime Fermat number `F_n` (`n ≥ 1`) satisfies `3 ^ ((F_n - 1) / 2) ≡ F_n - 1 (mod F_n)`. -/
theorem pepin_necessary {n : Nat} (hn : 1 ≤ n) (hp : isPrime (fermatNum n)) :
    3 ^ ((fermatNum n - 1) / 2) % fermatNum n = fermatNum n - 1 := by
  have hmod12 : fermatNum n % 12 = 5 := fermatNum_mod_12 hn
  let k := fermatNum n / 12
  have hF_eq : fermatNum n = 12 * k + 5 := by
    have hdiv := Nat.div_add_mod (fermatNum n) 12
    omega
  have hhalf_eq : (fermatNum n - 1) / 2 = 6 * k + 2 := by omega
  rw [hhalf_eq, hF_eq]
  let L := range1 (6 * k + 2)
  have hmod_prod := prod_gaussMap3_mod k L (fun x hx => (mem_range1 (6 * k + 2) x).mp hx)
  have hodd : flipCount k L % 2 = 1 := by
    dsimp [L]
    rw [flipCount_range1_top]
    omega
  rw [if_neg (by omega : flipCount k L % 2 ≠ 0), listProd_map_gaussMap3, range1_length] at hmod_prod
  have hfactor : listProd L + 3 ^ (6 * k + 2) * listProd L =
      listProd L * (3 ^ (6 * k + 2) + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (3 ^ (6 * k + 2)) (listProd L), Nat.add_comm]
  rw [hfactor] at hmod_prod
  have hdvd_prod : (12 * k + 5) ∣ listProd L * (3 ^ (6 * k + 2) + 1) :=
    Nat.dvd_of_mod_eq_zero hmod_prod
  have hp_k : isPrime (12 * k + 5) := by rw [← hF_eq]; exact hp
  have hnd : ¬ ((12 * k + 5) ∣ listProd L) :=
    not_dvd_listProd_range1 hp_k (6 * k + 2) (by omega)
  have hdvd_pow : (12 * k + 5) ∣ 3 ^ (6 * k + 2) + 1 :=
    (euclid_prime_dvd_mul hp_k hdvd_prod).resolve_left hnd
  exact mod_pred_of_dvd_succ (by omega) hdvd_pow

/-- Pépin's primality test (`n ≥ 1`): `F_n` is prime iff `3 ^ ((F_n - 1) / 2) ≡ F_n - 1 (mod F_n)`. -/
theorem pepin_iff {n : Nat} (hn : 1 ≤ n) :
    isPrime (fermatNum n) ↔ 3 ^ ((fermatNum n - 1) / 2) % fermatNum n = fermatNum n - 1 :=
  ⟨pepin_necessary hn, pepin_sufficient hn⟩

theorem pepin_fermat_1 :
    3 ^ ((fermatNum 1 - 1) / 2) % fermatNum 1 = fermatNum 1 - 1 :=
  pepin_necessary (by decide) fermat_1_prime

end OmegaCodex.NumberTheory.FermatPrimes

#print axioms OmegaCodex.NumberTheory.FermatPrimes.fermatProd_add_two
#print axioms OmegaCodex.NumberTheory.FermatPrimes.fermat_coprime
#print axioms OmegaCodex.NumberTheory.FermatPrimes.euclid_prime_dvd_mul
#print axioms OmegaCodex.NumberTheory.FermatPrimes.pow_prime_mod_eq
#print axioms OmegaCodex.NumberTheory.FermatPrimes.fermat_little_one
#print axioms OmegaCodex.NumberTheory.FermatPrimes.order_pow_two_dvd
#print axioms OmegaCodex.NumberTheory.FermatPrimes.fermat_factor_euler
#print axioms OmegaCodex.NumberTheory.FermatPrimes.fermat_factor_lucas
#print axioms OmegaCodex.NumberTheory.FermatPrimes.fermat_factor_lucas_mod
#print axioms OmegaCodex.NumberTheory.FermatPrimes.lucas_641_mod_128
#print axioms OmegaCodex.NumberTheory.FermatPrimes.exists_prime_dvd
#print axioms OmegaCodex.NumberTheory.FermatPrimes.pepin_sufficient
#print axioms OmegaCodex.NumberTheory.FermatPrimes.pepin_necessary
#print axioms OmegaCodex.NumberTheory.FermatPrimes.pepin_iff
#print axioms OmegaCodex.NumberTheory.FermatPrimes.pepin_fermat_1
