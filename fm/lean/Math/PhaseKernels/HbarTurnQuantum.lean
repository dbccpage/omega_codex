/-
  HbarTurnQuantum.lean  (standalone, imports only Init)

  Setting. A lattice Z/N (N >= 1). A turn is split into M cost units, so a phase is
  z^c with z of exact order M and c a residue mod M. The shift-invariant quadratic
  kernel has step cost A*d^2 (mod M), phase z^(A d^2).

  WD N M A   : the phase z^(A d^2) is a function of d mod N
               (z^(A((d+N)^2-d^2)) = 1 for all d  <->  M | 2AN and M | A N^2).
  Orth N M A : for 0 < u < N, z^(2Au) /= 1, i.e. not (M | 2Au).
               In the characteristic-zero cyclotomic reading, with WD and N,M > 0,
               Orth corresponds to K K^dagger = N I: nontrivial character sums
               vanish, while N ones is nonzero. Exact order in an arbitrary
               positive-characteristic field does not suffice for the converse.

  Scope of the Lean part. Here M is only a modulus and z does not appear. The tie
  between the arithmetic tests WD, Orth and a chosen cyclotomic root z of exact
  order M, and so between Orth and mass keeping K K^dagger = N I, requires the
  stated carrier and character-sum terms (DER-176 freq_sum_nonmultiple).
  It is not proved here; the Rust census checks it exactly in Z[zeta_M] for
  N <= 8, M <= 24. The theorems below are about WD and Orth as stated.

  Results.
  * forced_denominator: WD and Orth force the reduced turn-denominator
    M / gcd(A, M) to be D N := N (N odd) or 2N (N even).
  * D N divides M, so D N is the least number of cost units per turn.
  * D N with A = 1 works (WD and Orth hold).
  * relabelling: (M, A) -> (k M, k A) keeps WD, Orth and every phase readout
    (the reduced fraction (A d^2 mod M)/M). So M itself is a unit choice.
  * coefficient_phase_not_forced: at N=M=5, both A=1 and A=2 satisfy WD and Orth,
    with denominator 5 but different phases at displacement 1. No unique numerator
    or physical value of hbar is forced.
-/

namespace HbarTurnQuantum

def D (N : Nat) : Nat := if N % 2 = 1 then N else 2 * N

def WD (N M A : Nat) : Prop := M ∣ 2 * A * N ∧ M ∣ A * N * N

def Orth (N M A : Nat) : Prop := ∀ u, 0 < u → u < N → ¬ M ∣ 2 * A * u

/-- The reduced turn-fraction of the quadratic coefficient: its denominator. -/
def redDen (M A : Nat) : Nat := M / Nat.gcd A M

/-- Core arithmetic: with m the reduced denominator, m | 2N, m | N^2, and m divides
    no 2u with 0 < u < N; then m = D N. -/
theorem core_force (N m : Nat) (hN : 0 < N) (hm : 0 < m)
    (h1 : m ∣ 2 * N) (h2 : m ∣ N * N)
    (h3 : ∀ u, 0 < u → u < N → ¬ m ∣ 2 * u) : m = D N := by
  obtain ⟨c, hc⟩ := h1
  cases Nat.mod_two_eq_zero_or_one m with
  | inr hodd =>
    -- m odd: c is even, so m | N
    have hcpar : c % 2 = 0 := by
      have e : (m * c) % 2 = 0 := by rw [← hc]; omega
      rw [Nat.mul_mod, hodd] at e
      cases Nat.mod_two_eq_zero_or_one c with
      | inl h => exact h
      | inr h => rw [h] at e; simp at e
    obtain ⟨c', hc'⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
    have hNm : N = m * c' := by
      subst hc'
      have : 2 * N = 2 * (m * c') := by rw [hc]; ac_rfl
      omega
    have hle : m ≤ N := Nat.le_of_dvd hN ⟨c', hNm⟩
    have hmN : m = N := by
      cases Nat.lt_or_ge m N with
      | inl hlt => exact absurd (Nat.dvd_mul_left m 2) (h3 m hm hlt)
      | inr hge => omega
    have hNodd : N % 2 = 1 := by rw [← hmN]; exact hodd
    simp [D, hNodd, hmN]
  | inl heven =>
    obtain ⟨m', hm'⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
    have hNm : N = m' * c := by
      have : 2 * N = 2 * (m' * c) := by rw [hc, hm']; ac_rfl
      omega
    have hm'pos : 0 < m' := by omega
    have hle : m' ≤ N := Nat.le_of_dvd hN ⟨c, hNm⟩
    have hmN : m' = N := by
      cases Nat.lt_or_ge m' N with
      | inl hlt => exact absurd (⟨1, by omega⟩ : m ∣ 2 * m') (h3 m' hm'pos hlt)
      | inr hge => omega
    -- 2N | N*N gives N even
    obtain ⟨t, ht⟩ := h2
    have hNt : N = 2 * t := by
      have e : N * N = N * (2 * t) := by rw [ht, hm', hmN]; ac_rfl
      exact Nat.eq_of_mul_eq_mul_left hN e
    have hNev : N % 2 = 0 := by omega
    have : ¬ (N % 2 = 1) := by omega
    simp [D, this, hm', hmN]

theorem forced_denominator (N M A : Nat) (hN : 0 < N) (hM : 0 < M)
    (hwd : WD N M A) (ho : Orth N M A) : redDen M A = D N := by
  have hg : 0 < Nat.gcd A M := Nat.gcd_pos_of_pos_right A hM
  have hA : Nat.gcd A M * (A / Nat.gcd A M) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A M)
  have hMg : Nat.gcd A M * (M / Nat.gcd A M) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right A M)
  have hcop : Nat.Coprime (M / Nat.gcd A M) (A / Nat.gcd A M) :=
    (Nat.coprime_div_gcd_div_gcd hg).symm
  unfold redDen
  generalize Nat.gcd A M = g at hg hA hMg hcop ⊢
  generalize M / g = m at hA hMg hcop ⊢
  generalize A / g = a at hA hMg hcop
  have hmpos : 0 < m := by
    cases m with
    | zero => rw [Nat.mul_zero] at hMg; omega
    | succ _ => omega
  apply core_force N m hN hmpos
  · have h := hwd.1
    rw [← hMg, ← hA] at h
    have e : 2 * (g * a) * N = g * (a * (2 * N)) := by ac_rfl
    rw [e] at h
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg h)
  · have h := hwd.2
    rw [← hMg, ← hA] at h
    have e : g * a * N * N = g * (a * (N * N)) := by ac_rfl
    rw [e] at h
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg h)
  · intro u hu hlt hdiv
    apply ho u hu hlt
    rw [← hMg, ← hA]
    have e : 2 * (g * a) * u = g * (a * (2 * u)) := by ac_rfl
    rw [e]
    exact Nat.mul_dvd_mul_left g (Nat.dvd_trans hdiv (Nat.dvd_mul_left _ a))

/-- D N divides M: so D N cost units per turn is the least, and every allowed M is a
    multiple of it. -/
theorem least_units (N M A : Nat) (hN : 0 < N) (hM : 0 < M)
    (hwd : WD N M A) (ho : Orth N M A) : D N ∣ M ∧ D N ≤ M := by
  have h := forced_denominator N M A hN hM hwd ho
  unfold redDen at h
  have hd : M / Nat.gcd A M ∣ M := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right A M)
  rw [h] at hd
  exact ⟨hd, Nat.le_of_dvd hM hd⟩

/-- The least value is reached: M = D N, A = 1. -/
theorem attained (N : Nat) (_hN : 0 < N) : WD N (D N) 1 ∧ Orth N (D N) 1 := by
  cases Nat.mod_two_eq_zero_or_one N with
  | inr hodd =>
    simp only [D, hodd, if_true]
    refine ⟨⟨⟨2, by omega⟩, ⟨N, by rw [Nat.one_mul]⟩⟩, ?_⟩
    intro u hu hlt ⟨c, hc⟩
    match c with
    | 0 => omega
    | 1 => omega
    | c + 2 => rw [Nat.mul_add] at hc; omega
  | inl hev =>
    have hne : ¬ (N % 2 = 1) := by omega
    simp only [D, hne, if_false]
    obtain ⟨t, ht⟩ : ∃ t, N = 2 * t := ⟨N / 2, by omega⟩
    refine ⟨⟨⟨1, by omega⟩, ⟨t, ?_⟩⟩, ?_⟩
    · rw [ht]; simp only [Nat.one_mul]; ac_rfl
    · intro u hu hlt ⟨c, hc⟩
      match c with
      | 0 => omega
      | c + 1 => rw [Nat.mul_add] at hc; omega

/-- Relabelling the cost unit: k times finer units, k times larger costs. -/
theorem relabel_WD (N M A k : Nat) (hk : 0 < k) : WD N (k * M) (k * A) ↔ WD N M A := by
  unfold WD
  have e1 : 2 * (k * A) * N = k * (2 * A * N) := by ac_rfl
  have e2 : k * A * N * N = k * (A * N * N) := by ac_rfl
  rw [e1, e2, Nat.mul_dvd_mul_iff_left hk, Nat.mul_dvd_mul_iff_left hk]

theorem relabel_Orth (N M A k : Nat) (hk : 0 < k) : Orth N (k * M) (k * A) ↔ Orth N M A := by
  unfold Orth
  have e : ∀ u, 2 * (k * A) * u = k * (2 * A * u) := fun u => by ac_rfl
  simp only [e, Nat.mul_dvd_mul_iff_left hk]

/-- Phase readout of step d: the reduced turn-fraction (A d^2 mod M) / M as a pair. -/
def readout (M A d : Nat) : Nat × Nat :=
  let r := A * d * d % M
  (r / Nat.gcd r M, M / Nat.gcd r M)

theorem relabel_readout (M A k d : Nat) (hk : 0 < k) :
    readout (k * M) (k * A) d = readout M A d := by
  unfold readout
  have e : k * A * d * d = k * (A * d * d) := by ac_rfl
  simp only [e, Nat.mul_mod_mul_left, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hk]

/-- The decisive negative, packaged: for every k >= 1, (D N, 1) and (k D N, k) pass
    the same tests and give the same readouts at every step. -/
theorem units_not_forced (N k : Nat) (hN : 0 < N) (hk : 0 < k) :
    WD N (k * D N) k ∧ Orth N (k * D N) k ∧
    ∀ d, readout (k * D N) k d = readout (D N) 1 d := by
  have ⟨w, o⟩ := attained N hN
  have e : k = k * 1 := (Nat.mul_one k).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [e, Nat.mul_assoc, Nat.one_mul, ← e]
    have := (relabel_WD N (D N) 1 k hk).2 w; rwa [Nat.mul_one] at this
  · have := (relabel_Orth N (D N) 1 k hk).2 o; rwa [Nat.mul_one] at this
  · intro d
    have := relabel_readout (D N) 1 k d hk; rwa [Nat.mul_one] at this

-- Spot checks.
example : D 3 = 3 ∧ D 4 = 8 ∧ D 2 = 4 ∧ D 1 = 1 := by decide
-- N = 4 with 4 units per turn fails (the DER-345 obstruction): no A passes both.
example : ∀ A, A < 4 → ¬ (WD 4 4 A ∧ Orth 4 4 A) := by
  intro A hA ⟨_, o⟩
  apply o 2 (by omega) (by omega)
  exact ⟨A, by omega⟩

#print axioms core_force
#print axioms forced_denominator
#print axioms least_units
#print axioms attained
#print axioms relabel_WD
#print axioms relabel_Orth
#print axioms relabel_readout
#print axioms units_not_forced

/-! The forced denominator does not fix the numerator of the phase of a unit displacement.
These are two different kernels on the same carrier and with the same cost-unit convention. -/
theorem coefficient_phase_not_forced :
    WD 5 5 1 ∧ Orth 5 5 1 ∧ WD 5 5 2 ∧ Orth 5 5 2 ∧
    redDen 5 1 = 5 ∧ redDen 5 2 = 5 ∧
    readout 5 1 1 = (1, 5) ∧ readout 5 2 1 = (2, 5) ∧
    readout 5 1 1 ≠ readout 5 2 1 := by
  refine ⟨by unfold WD; decide, ?_, by unfold WD; decide, ?_, by decide, by decide,
    by decide, by decide, by decide⟩
  all_goals
    intro u hu hlt
    have h : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide

#print axioms coefficient_phase_not_forced

end HbarTurnQuantum
