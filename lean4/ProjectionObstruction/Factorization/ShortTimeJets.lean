/-!
  # Factorization.ShortTimeJets
  All-order natural-number arithmetic for short-time Taylor jet constants
  and explicit conditional remainder-envelope lower bounds.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.Factorization

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def rising (k : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (k + n) * rising k n

def jetFactor (n : Nat) : Nat := 2 ^ (n + 1) * factorial (n + 1)
def normalizedFactor (n : Nat) : Nat := 2 ^ (n + 1) * (n + 1)
def remainderFactor (j : Nat) : Nat := 2 ^ (j + 2) * (j + 2)

theorem one_site_rising (n : Nat) : rising 1 n = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rising, factorial, ih, Nat.add_comm]

theorem two_site_rising (n : Nat) : rising 2 n = factorial (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [rising, factorial, ih, Nat.add_comm, Nat.add_left_comm]

theorem one_site_factor (n : Nat) :
    2 ^ n * rising 1 n = 2 ^ n * factorial n := by
  rw [one_site_rising]

theorem two_site_factor (n : Nat) :
    2 ^ n * rising 2 n = 2 ^ n * factorial (n + 1) := by
  rw [two_site_rising]

theorem sum_of_two_equal_bounds (n : Nat) :
    2 * (2 ^ n * factorial (n + 1)) = jetFactor n := by
  simp [jetFactor, Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]

theorem factorial_normalization (n : Nat) :
    jetFactor n = normalizedFactor n * factorial n := by
  simp [jetFactor, normalizedFactor, factorial, Nat.mul_assoc]

theorem integral_remainder_normalization (j : Nat) :
    jetFactor (j + 1) = remainderFactor j * factorial (j + 1) := by
  simp [jetFactor, remainderFactor, factorial, Nat.mul_assoc, Nat.add_assoc]

theorem first_remainder : remainderFactor 1 = 24 := by decide
theorem second_remainder : remainderFactor 2 = 64 := by decide
theorem third_remainder : remainderFactor 3 = 160 := by decide

/-- Theorem (`TFQ-0609` conditional algebraic bound):
    Under the explicit first-order jet expansion hypothesis `D_e = nu_e * t + R_2` and
    second-order Taylor remainder envelope `-(Int.ofNat (remainderFactor 1)) * g^2 * t^2 <= R_2`,
    the two-site defect satisfies `D_e >= nu_e * t - 24 * g^2 * t^2`. -/
theorem short_time_two_site_defect_lower_bound
    (D_e nu_e g t R_2 : Int)
    (h_jet : D_e = nu_e * t + R_2)
    (h_rem : -((Int.ofNat (remainderFactor 1)) * g ^ 2 * t ^ 2) <= R_2) :
    D_e >= nu_e * t - 24 * g ^ 2 * t ^ 2 := by
  have h24 : (Int.ofNat (remainderFactor 1) : Int) = 24 := by decide
  rw [h24] at h_rem
  omega

/-- Theorem: Whenever `24 * g^2 * t^2 < nu_e * t` in the remainder envelope above,
    the two-site defect `D_e` is strictly positive (`D_e > 0`). -/
theorem short_time_two_site_defect_positive_window
    (D_e nu_e g t R_2 : Int)
    (h_jet : D_e = nu_e * t + R_2)
    (h_rem : -((Int.ofNat (remainderFactor 1)) * g ^ 2 * t ^ 2) <= R_2)
    (h_window : 24 * g ^ 2 * t ^ 2 < nu_e * t) :
    0 < D_e := by
  have h_lb := short_time_two_site_defect_lower_bound D_e nu_e g t R_2 h_jet h_rem
  omega

/-- Theorem (`TFQ-0613` Steiner onset jet-factor identity):
    For any connected Steiner tree of size `L`, the normalized jet coefficient satisfies
    `jetFactor L = 2 ^ (L + 1) * (L + 1) * factorial L`. -/
theorem connected_cumulant_steiner_onset_factor (L : Nat) :
    jetFactor L = 2 ^ (L + 1) * (L + 1) * factorial L := by
  exact factorial_normalization L

end ProjectionObstruction.Factorization
