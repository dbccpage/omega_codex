import WitnessedDifference.FiniteHermitianization
/-!
# Classical-branch Schrödinger residual and Gaussian spreading counterexample (Milestone 5.7, OWE-3012..3018)

Reconstructs the exact algebraic account of `ClassicalActionWave` and
`ClassicalActionCounterexamples` (read-only source reference:
`theory_of_finite_quantum_mechanics@2ce578f002f994975ec16f465e69c60ffac420e2`, recorded in
`dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`,
`OWE-3012..3018`), directly in Lean 4.33 core over constructive commutative `GaussianRat`
differential algebras (`FiniteHermitianization.Q`, `GaussianRat`), with zero `Classical.choice`.

Terms (what must hold for the result to count):
* `QiDiffAlg R n`: a commutative algebra `R` over `GaussianRat` (`ℚ(i)`) equipped with a time
  derivation `dt : R → R` and `n` spatial derivations `dx : Nat → R → R` that are additive,
  satisfy Leibniz's product rule, and vanish on embedded `GaussianRat` scalars;
* `PhaseFactor`: for a phase `φ : R` and nonzero `hbar : Q`, an element `E : R` obeying the
  supplied derivative rules `dt E = ((i/ħ) · dt φ) * E` and `dx j E = ((i/ħ) · dx j φ) * E`.
  Analytic regularity, open domains, real wavefunctions, and integration by parts are NOT
  established here; only the exact differential-algebra identities and constructive power-series
  Gaussian counterexamples are derived in this algebraic setting.

Results (discharging `OWE-3012` through `OWE-3018`):
* `branch_residual_identity` (`OWE-3013`): for `ψ = a * E` and `ρ = a * a`, with no term dropped,
  `a * S[a * E] = E * ((i ħ / 2) · C − (a * a) * H + (ħ² / (2 m)) · (a * Δa))`
  in every spatial dimension `n` (specialised to `1D` and `3D` as corollaries).
* `classical_branch_residual` (`OWE-3012`, `OWE-3017`): when `H = 0`, `C = 0`, and `a` has supplied
  inverse `inva`, `S[a * E] = (ħ² / (2 m)) · (Δa * E)`.
* `theorem_A_harmonic_iff` (`OWE-3014`): under `H = 0`, `C = 0`, `m ≠ 0`, `hbar ≠ 0`, and supplied
  inverses `inva`, `invE`, `S[a * E] = 0 ↔ Δa = 0`.
* `theorem_B_madelung` (`OWE-3016`): with `C = 0`, `a * inva = 1`, and
  `Q = −(ħ² / (2 m)) · (Δa * inva)`, `H + Q = 0` gives `S[a * E] = 0`, whereas `H = 0` leaves
  `S[a * E] = −Q * (a * E)`.
* `gaussian_rest_residual_general`, `series_gaussian_rest_residual`, and
  `series_gaussian_rest_origin_ratio` (`OWE-3015`, `OWE-3018`): in any `1D` `QiDiffAlg` with
  coordinate `x` (`dt x = 0`, `dx 0 x = 1`) and Gaussian-at-rest amplitude `a` (`dt a = 0`,
  `dx 0 a = −(1/(2 σ²)) · (x * a)`), `H = 0` and `C = 0` hold at `φ = 0, V = 0`, while
  `S[a] = ((ħ²/(8 m σ⁴)) · x² − (ħ²/(4 m σ²))) * a`; and on the inhabited formal power-series
  model `SeriesQi` representing `P(x) e^{−x²/(4 σ²)}`, `S[a] ≠ 0` and the origin value `(S[a] / a)|_{x=0}`
  is `−ħ² / (4 m σ²) ≠ 0`.
* `fisher_el_matches_quantum_potential` and `finite_dirichlet_step`: the algebraic Fisher relation
  `−4 k Δa / a = Q` at `k = ħ² / (8 m)` and the exact integer second-difference identity.
-/

namespace PhaseKernels.ClassicalBranchResidual

set_option linter.unusedSimpArgs false

open WitnessedDifference.FiniteHermitianization

theorem ofInt_add (a b : Int) : Q.ofInt (a + b) = Q.ofInt a + Q.ofInt b := by
  apply Quotient.sound
  change RawRat.equiv (RawRat.ofInt (a + b)) (RawRat.add (RawRat.ofInt a) (RawRat.ofInt b))
  dsimp [RawRat.equiv, RawRat.ofInt, RawRat.add]
  int_ring

theorem ofInt_mul (a b : Int) : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b := by
  apply Quotient.sound
  change RawRat.equiv (RawRat.ofInt (a * b)) (RawRat.mul (RawRat.ofInt a) (RawRat.ofInt b))
  simp [RawRat.equiv, RawRat.ofInt, RawRat.mul]

theorem nat_cast_mul_Q (a b : Nat) :
    (((a * b : Nat) : Int) : Q) = (((a : Nat) : Int) : Q) * (((b : Nat) : Int) : Q) := by
  induction a with
  | zero =>
    rw [Nat.zero_mul]
    change Q.ofInt 0 = Q.ofInt 0 * _
    have z0 : Q.ofInt 0 = 0 := rfl
    rw [z0, Q.zero_mul]
  | succ a ih =>
    have hm : (a + 1) * b = a * b + b := Nat.succ_mul a b
    have h1 : (((a + 1 : Nat) : Int) : Q) = (((a : Nat) : Int) : Q) + 1 := by
      have ea : ((a + 1 : Nat) : Int) = (a : Int) + 1 := rfl
      rw [ea, ofInt_add]; rfl
    have h2 : (((a * b + b : Nat) : Int) : Q) = (((a * b : Nat) : Int) : Q) + (((b : Nat) : Int) : Q) := by
      have eb : ((a * b + b : Nat) : Int) = ((a * b : Nat) : Int) + (b : Int) := rfl
      rw [eb, ofInt_add]
    rw [hm, h2, ih, h1]
    rat_ring

/-! ## Helper lemmas on `GaussianRat` (`ℚ(i)`) -/

def qReal (q : Q) : GaussianRat := ⟨q, 0⟩
def qImag (q : Q) : GaussianRat := ⟨0, q⟩
def gsub (z w : GaussianRat) : GaussianRat := gadd z (gneg w)

theorem gadd_assoc (x y z : GaussianRat) : gadd (gadd x y) z = gadd x (gadd y z) := by
  cases x; cases y; cases z
  apply gaussian_ext <;> simp only [gadd] <;> rat_ring

theorem gadd_comm (x y : GaussianRat) : gadd x y = gadd y x := by
  cases x; cases y
  apply gaussian_ext <;> simp only [gadd] <;> rat_ring

theorem gadd_zero (x : GaussianRat) : gadd x gzero = x := by
  cases x
  apply gaussian_ext <;> simp only [gadd, gzero] <;> rat_ring

theorem gzero_add (x : GaussianRat) : gadd gzero x = x := by
  rw [gadd_comm, gadd_zero]

theorem gadd_neg (x : GaussianRat) : gadd x (gneg x) = gzero := by
  cases x
  apply gaussian_ext <;> simp only [gadd, gneg, gzero] <;> rat_ring

theorem gmul_comm (x y : GaussianRat) : gmul x y = gmul y x := by
  cases x; cases y
  apply gaussian_ext <;> simp only [gmul] <;> rat_ring

theorem gmul_zero (x : GaussianRat) : gmul x gzero = gzero := by
  cases x
  apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring

theorem gzero_mul (x : GaussianRat) : gmul gzero x = gzero := by
  rw [gmul_comm, gmul_zero]

theorem gmul_add (x y z : GaussianRat) : gmul x (gadd y z) = gadd (gmul x y) (gmul x z) := by
  cases x; cases y; cases z
  apply gaussian_ext <;> simp only [gmul, gadd] <;> rat_ring

theorem gadd_mul (x y z : GaussianRat) : gmul (gadd x y) z = gadd (gmul x z) (gmul y z) := by
  rw [gmul_comm, gmul_add, gmul_comm z x, gmul_comm z y]

theorem gmul_neg (x y : GaussianRat) : gmul x (gneg y) = gneg (gmul x y) := by
  cases x; cases y
  apply gaussian_ext <;> simp only [gmul, gneg] <;> rat_ring

theorem gneg_mul (x y : GaussianRat) : gmul (gneg x) y = gneg (gmul x y) := by
  rw [gmul_comm, gmul_neg, gmul_comm]

theorem qReal_ne_zero {q : Q} (hq : q ≠ 0) : qReal q ≠ gzero := by
  intro h
  have := congrArg GaussianRat.re h
  exact hq this

/-- Finite sum over `0..k−1`. -/
def finSum {R : Type} (zero : R) (add : R → R → R) : Nat → (Nat → R) → R
  | 0, _ => zero
  | k + 1, f => add (finSum zero add k f) (f k)

/-- Commutative differential algebra over `GaussianRat` with `n` spatial coordinates. -/
structure QiDiffAlg (R : Type) (n : Nat) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  ofQi : GaussianRat → R
  dt : R → R
  dx : Nat → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  ofQi_one : ofQi gone = one
  ofQi_add : ∀ z w, ofQi (gadd z w) = add (ofQi z) (ofQi w)
  ofQi_mul : ∀ z w, ofQi (gmul z w) = mul (ofQi z) (ofQi w)
  dt_add : ∀ a b, dt (add a b) = add (dt a) (dt b)
  dt_mul : ∀ a b, dt (mul a b) = add (mul (dt a) b) (mul a (dt b))
  dt_ofQi : ∀ z, dt (ofQi z) = zero
  dx_add : ∀ j a b, dx j (add a b) = add (dx j a) (dx j b)
  dx_mul : ∀ j a b, dx j (mul a b) = add (mul (dx j a) b) (mul a (dx j b))
  dx_ofQi : ∀ j z, dx j (ofQi z) = zero

namespace QiDiffAlg

section GeneralIdentities
variable {R : Type} {n : Nat} (D : QiDiffAlg R n)

def sub (a b : R) : R := D.add a (D.neg b)
def smul (z : GaussianRat) (u : R) : R := D.mul (D.ofQi z) u

theorem zero_add (a : R) : D.add D.zero a = a := by rw [D.add_comm, D.add_zero]

theorem add_left_cancel {a b c : R} (h : D.add a b = D.add a c) : b = c := by
  have h' := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, ← D.add_assoc, D.add_comm (D.neg a) a, D.add_neg, zero_add, zero_add] at h'
  exact h'

theorem neg_unique {a b : R} (h : D.add a b = D.zero) : b = D.neg a :=
  add_left_cancel D (h.trans (D.add_neg a).symm)

theorem mul_zero (a : R) : D.mul a D.zero = D.zero := by
  apply add_left_cancel D (a := D.mul a D.zero)
  rw [← D.mul_add, D.add_zero, D.add_zero]

theorem zero_mul (a : R) : D.mul D.zero a = D.zero := by rw [D.mul_comm, mul_zero]
theorem one_mul (a : R) : D.mul D.one a = a := by rw [D.mul_comm, D.mul_one]
theorem add_mul (a b c : R) : D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.mul_add, D.mul_comm c a, D.mul_comm c b]

theorem mul_neg (a b : R) : D.mul a (D.neg b) = D.neg (D.mul a b) := by
  apply neg_unique D
  rw [← D.mul_add, D.add_neg, mul_zero]

theorem neg_mul (a b : R) : D.mul (D.neg a) b = D.neg (D.mul a b) := by
  rw [D.mul_comm, mul_neg, D.mul_comm]

theorem neg_neg (a : R) : D.neg (D.neg a) = a :=
  (neg_unique D (by rw [D.add_comm, D.add_neg])).symm

theorem neg_add (a b : R) : D.neg (D.add a b) = D.add (D.neg a) (D.neg b) := by
  symm; apply neg_unique D
  have : Std.Associative D.add := ⟨D.add_assoc⟩
  have : Std.Commutative D.add := ⟨D.add_comm⟩
  calc D.add (D.add a b) (D.add (D.neg a) (D.neg b))
      = D.add (D.add a (D.neg a)) (D.add b (D.neg b)) := by ac_rfl
    _ = D.zero := by rw [D.add_neg, D.add_neg, D.add_zero]

theorem neg_zero : D.neg D.zero = D.zero :=
  (neg_unique D (D.add_zero D.zero)).symm

theorem ofQi_zero : D.ofQi gzero = D.zero := by
  apply add_left_cancel D (a := D.ofQi gzero)
  rw [← D.ofQi_add, gadd_zero, D.add_zero]

theorem ofQi_neg (z : GaussianRat) : D.ofQi (gneg z) = D.neg (D.ofQi z) := by
  apply neg_unique D
  rw [← D.ofQi_add, gadd_neg, ofQi_zero]

theorem smul_zero_right (z : GaussianRat) : D.smul z D.zero = D.zero := mul_zero D _
theorem smul_zero_left (u : R) : D.smul gzero u = D.zero := by unfold smul; rw [ofQi_zero, zero_mul]
theorem smul_one (u : R) : D.smul gone u = u := by unfold smul; rw [D.ofQi_one, one_mul]
theorem smul_neg_left (z : GaussianRat) (u : R) : D.smul (gneg z) u = D.neg (D.smul z u) := by
  unfold smul; rw [ofQi_neg, neg_mul]
theorem smul_neg_right (z : GaussianRat) (u : R) : D.smul z (D.neg u) = D.neg (D.smul z u) :=
  mul_neg D _ _

theorem smul_add (z : GaussianRat) (u v : R) :
    D.smul z (D.add u v) = D.add (D.smul z u) (D.smul z v) := D.mul_add _ _ _

theorem add_smul (z w : GaussianRat) (u : R) :
    D.smul (gadd z w) u = D.add (D.smul z u) (D.smul w u) := by
  unfold smul; rw [D.ofQi_add, add_mul]

theorem smul_smul (z w : GaussianRat) (u : R) :
    D.smul z (D.smul w u) = D.smul (gmul z w) u := by
  unfold smul; rw [← D.mul_assoc, ← D.ofQi_mul]

theorem smul_mul_assoc (z : GaussianRat) (u v : R) :
    D.mul (D.smul z u) v = D.smul z (D.mul u v) := D.mul_assoc _ _ _

theorem mul_smul_comm (z : GaussianRat) (u v : R) :
    D.mul u (D.smul z v) = D.smul z (D.mul u v) := by
  unfold smul
  rw [← D.mul_assoc, D.mul_comm u (D.ofQi z), D.mul_assoc]

theorem dt_zero : D.dt D.zero = D.zero := by
  have h := D.dt_ofQi gzero; rwa [ofQi_zero D] at h
theorem dx_zero (j : Nat) : D.dx j D.zero = D.zero := by
  have h := D.dx_ofQi j gzero; rwa [ofQi_zero D] at h
theorem dt_one : D.dt D.one = D.zero := by
  have h := D.dt_ofQi gone; rwa [D.ofQi_one] at h
theorem dx_one (j : Nat) : D.dx j D.one = D.zero := by
  have h := D.dx_ofQi j gone; rwa [D.ofQi_one] at h

theorem dt_smul (z : GaussianRat) (u : R) : D.dt (D.smul z u) = D.smul z (D.dt u) := by
  unfold smul; rw [D.dt_mul, D.dt_ofQi, zero_mul, zero_add]

theorem dx_smul (j : Nat) (z : GaussianRat) (u : R) :
    D.dx j (D.smul z u) = D.smul z (D.dx j u) := by
  unfold smul; rw [D.dx_mul, D.dx_ofQi, zero_mul, zero_add]

theorem dt_sq (a : R) : D.dt (D.mul a a) = D.smul (qReal 2) (D.mul a (D.dt a)) := by
  have h2 : qReal 2 = gadd gone gone := by decide
  rw [D.dt_mul, D.mul_comm (D.dt a) a, h2, add_smul, smul_one]

theorem dx_sq (j : Nat) (a : R) : D.dx j (D.mul a a) = D.smul (qReal 2) (D.mul a (D.dx j a)) := by
  have h2 : qReal 2 = gadd gone gone := by decide
  rw [D.dx_mul, D.mul_comm (D.dx j a) a, h2, add_smul, smul_one]

theorem finSum_add (k : Nat) (f g : Nat → R) :
    finSum D.zero D.add k (fun j => D.add (f j) (g j)) =
      D.add (finSum D.zero D.add k f) (finSum D.zero D.add k g) := by
  induction k with
  | zero => simp [finSum, D.add_zero]
  | succ k ih =>
    simp only [finSum, ih]
    have : Std.Associative D.add := ⟨D.add_assoc⟩
    have : Std.Commutative D.add := ⟨D.add_comm⟩
    ac_rfl

theorem finSum_mul (k : Nat) (c : R) (f : Nat → R) :
    D.mul c (finSum D.zero D.add k f) = finSum D.zero D.add k (fun j => D.mul c (f j)) := by
  induction k with
  | zero => simp [finSum, mul_zero]
  | succ k ih => simp only [finSum, D.mul_add, ih]

theorem finSum_smul (k : Nat) (z : GaussianRat) (f : Nat → R) :
    D.smul z (finSum D.zero D.add k f) = finSum D.zero D.add k (fun j => D.smul z (f j)) :=
  finSum_mul D k (D.ofQi z) f

theorem finSum_zero (k : Nat) : finSum D.zero D.add k (fun _ => D.zero) = D.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, D.add_zero]

theorem finSum_congr (k : Nat) (f g : Nat → R) (h : ∀ j, j < k → f j = g j) :
    finSum D.zero D.add k f = finSum D.zero D.add k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih (fun j hj => h j (by omega)), h k (by omega)]

/-! ### Named scalars and residuals -/

def ihbar (hbar : Q) : GaussianRat := qImag hbar
def ihbarHalf (hbar : Q) : GaussianRat := qImag (hbar / 2)
def iInvhbar (hbar : Q) : GaussianRat := qImag (1 / hbar)
def invmG (m : Q) : GaussianRat := qReal (1 / m)
def inv2mG (m : Q) : GaussianRat := qReal (1 / (2 * m))
def kinG (m hbar : Q) : GaussianRat := qReal ((hbar * hbar) / (2 * m))
def fluxG (m hbar : Q) : GaussianRat := qImag (hbar / (2 * m))

def lap (u : R) : R := finSum D.zero D.add n (fun j => D.dx j (D.dx j u))
def gradDot (u v : R) : R := finSum D.zero D.add n (fun j => D.mul (D.dx j u) (D.dx j v))

/-- Hamilton–Jacobi residual `H = ∂_t φ + (1/(2m)) |∇φ|² + V`. -/
def hjRes (m : Q) (φ V : R) : R :=
  D.add (D.add (D.dt φ) (D.smul (inv2mG m) (D.gradDot φ φ))) V

/-- Continuity residual `C = ∂_t(a²) + (1/m) Σ_{j<n} ∂_j(a² ∂_j φ)`. -/
def contRes (m : Q) (a φ : R) : R :=
  let rho := D.mul a a
  D.add (D.dt rho)
    (D.smul (invmG m) (finSum D.zero D.add n (fun j => D.dx j (D.mul rho (D.dx j φ)))))

/-- Schrödinger residual `S[ψ] = i ħ ∂_t ψ + (ħ²/(2m)) Δψ − V ψ`. -/
def schrodRes (m hbar : Q) (V ψ : R) : R :=
  D.sub
    (D.add (D.smul (ihbar hbar) (D.dt ψ)) (D.smul (kinG m hbar) (D.lap ψ)))
    (D.mul V ψ)

/-- Supplied derivative rule for `E = e^{i φ / ħ}`. -/
structure PhaseFactor (hbar : Q) (φ E : R) : Prop where
  dt_E : D.dt E = D.mul (D.smul (iInvhbar hbar) (D.dt φ)) E
  dx_E : ∀ j, D.dx j E = D.mul (D.smul (iInvhbar hbar) (D.dx j φ)) E

/-! ### Exact scalar relations in `GaussianRat` -/

private theorem two_ne_zero_Q : (2 : Q) ≠ 0 := by decide

private theorem g_ihbar_iInvhbar {hbar : Q} (hh : hbar ≠ 0) :
    gmul (ihbar hbar) (iInvhbar hbar) = gneg gone := by
  apply gaussian_ext <;> simp only [gmul, ihbar, iInvhbar, qImag, gneg, gone, Q.div_def]
  · rw [Q.one_mul, Q.mul_inv_cancel hbar hh]; rat_ring
  · rat_ring

private theorem g_ihbarHalf_two (hbar : Q) :
    gmul (ihbarHalf hbar) (qReal 2) = ihbar hbar := by
  apply gaussian_ext <;> simp only [gmul, ihbarHalf, ihbar, qImag, qReal]
  · rat_ring
  · rw [Q.div_mul_cancel two_ne_zero_Q]; rat_ring

private theorem g_kin_iInvhbar {m hbar : Q} (hh : hbar ≠ 0) :
    gmul (kinG m hbar) (iInvhbar hbar) = fluxG m hbar := by
  apply gaussian_ext <;> simp only [gmul, kinG, iInvhbar, fluxG, qReal, qImag, Q.div_def]
  · rat_ring
  · have h1 : hbar * hbar * (2 * m)⁻¹ * (1 * hbar⁻¹) = hbar * (2 * m)⁻¹ * (hbar * hbar⁻¹) := by
      rat_ring
    rw [h1, Q.mul_inv_cancel hbar hh]; rat_ring

private theorem g_kin_two_iInvhbar {m hbar : Q} (hh : hbar ≠ 0) :
    gadd (gmul (kinG m hbar) (iInvhbar hbar)) (gmul (kinG m hbar) (iInvhbar hbar)) =
      gmul (fluxG m hbar) (qReal 2) := by
  rw [g_kin_iInvhbar hh]
  apply gaussian_ext <;> simp only [gadd, gmul, fluxG, qReal, qImag] <;> rat_ring

private theorem g_flux_iInvhbar {m hbar : Q} (hh : hbar ≠ 0) :
    gmul (fluxG m hbar) (iInvhbar hbar) = gneg (inv2mG m) := by
  apply gaussian_ext <;> simp only [gmul, fluxG, iInvhbar, inv2mG, qImag, qReal, gneg, Q.div_def]
  · have h1 : -(hbar * (2 * m)⁻¹ * (1 * hbar⁻¹)) = -((2 * m)⁻¹ * (hbar * hbar⁻¹)) := by rat_ring
    rw [Q.zero_mul, Q.sub_eq_add_neg, Q.zero_add, h1, Q.mul_inv_cancel hbar hh]; rat_ring
  · rat_ring

private theorem g_ihbarHalf_invm (m hbar : Q) :
    gmul (ihbarHalf hbar) (invmG m) = fluxG m hbar := by
  apply gaussian_ext <;> simp only [gmul, ihbarHalf, invmG, fluxG, qImag, qReal, Q.div_def]
  · rat_ring
  · rw [Q.inv_mul_rev 2 m]; rat_ring

/-! ### Time and spatial step lemmas -/

theorem time_term_split {hbar : Q} (hh : hbar ≠ 0) (a φ E : R) (hE : D.PhaseFactor hbar φ E) :
    D.mul a (D.smul (ihbar hbar) (D.dt (D.mul a E))) =
      D.mul E (D.sub (D.smul (ihbarHalf hbar) (D.dt (D.mul a a)))
        (D.mul (D.mul a a) (D.dt φ))) := by
  have : Std.Associative D.add := ⟨D.add_assoc⟩
  have : Std.Commutative D.add := ⟨D.add_comm⟩
  have : Std.Associative D.mul := ⟨D.mul_assoc⟩
  have : Std.Commutative D.mul := ⟨D.mul_comm⟩
  rw [D.dt_mul, hE.dt_E, smul_add, D.mul_add]
  have t1 : D.mul a (D.smul (ihbar hbar) (D.mul (D.dt a) E)) =
      D.mul E (D.smul (ihbarHalf hbar) (D.dt (D.mul a a))) := by
    rw [dt_sq, smul_smul, g_ihbarHalf_two]
    unfold smul
    ac_rfl
  have t2 : D.mul a (D.smul (ihbar hbar) (D.mul a (D.mul (D.smul (iInvhbar hbar) (D.dt φ)) E))) =
      D.mul E (D.neg (D.mul (D.mul a a) (D.dt φ))) := by
    unfold smul
    have hp : D.mul a (D.mul (D.ofQi (ihbar hbar)) (D.mul a (D.mul (D.mul (D.ofQi (iInvhbar hbar)) (D.dt φ)) E))) =
        D.mul E (D.mul (D.mul (D.ofQi (ihbar hbar)) (D.ofQi (iInvhbar hbar))) (D.mul (D.mul a a) (D.dt φ))) := by ac_rfl
    rw [hp, ← D.ofQi_mul, g_ihbar_iInvhbar hh, ofQi_neg, D.ofQi_one, neg_mul, one_mul]
  rw [t1, t2, ← D.mul_add]; rfl

theorem space_coord_split {m hbar : Q} (hh : hbar ≠ 0) (a φ E : R)
    (hE : D.PhaseFactor hbar φ E) (j : Nat) :
    D.mul a (D.smul (kinG m hbar) (D.dx j (D.dx j (D.mul a E)))) =
      D.mul E
        (D.add
          (D.sub
            (D.smul (fluxG m hbar) (D.dx j (D.mul (D.mul a a) (D.dx j φ))))
            (D.smul (inv2mG m) (D.mul (D.mul a a) (D.mul (D.dx j φ) (D.dx j φ)))))
          (D.smul (kinG m hbar) (D.mul a (D.dx j (D.dx j a))))) := by
  have : Std.Associative D.add := ⟨D.add_assoc⟩
  have : Std.Commutative D.add := ⟨D.add_comm⟩
  have : Std.Associative D.mul := ⟨D.mul_assoc⟩
  have : Std.Commutative D.mul := ⟨D.mul_comm⟩
  have hd1 : D.dx j (D.mul a E) =
      D.mul (D.add (D.dx j a) (D.smul (iInvhbar hbar) (D.mul a (D.dx j φ)))) E := by
    rw [D.dx_mul, hE.dx_E]
    unfold smul
    simp only [D.mul_add, add_mul D]
    ac_rfl
  rw [hd1, D.dx_mul, hE.dx_E, D.dx_add, dx_smul, D.dx_mul]
  rw [D.dx_mul (j := j) (D.mul a a) (D.dx j φ), D.dx_mul (j := j) a a]
  generalize D.dx j a = u
  generalize D.dx j u = u2
  generalize D.dx j φ = p
  generalize D.dx j p = p2
  have pA : D.smul (kinG m hbar)
      (D.mul (D.add u2 (D.smul (iInvhbar hbar) (D.add (D.mul u p) (D.mul a p2)))) E) =
      D.mul
        (D.add (D.smul (kinG m hbar) u2)
          (D.smul (fluxG m hbar) (D.add (D.mul u p) (D.mul a p2)))) E := by
    rw [ ← smul_mul_assoc D, smul_add D, smul_smul D, g_kin_iInvhbar hh]
  have pB : D.smul (kinG m hbar)
      (D.mul (D.add u (D.smul (iInvhbar hbar) (D.mul a p))) (D.mul (D.smul (iInvhbar hbar) p) E)) =
      D.mul
        (D.add (D.smul (fluxG m hbar) (D.mul u p))
          (D.neg (D.smul (inv2mG m) (D.mul (D.mul a p) p)))) E := by
    have he : D.mul (D.add u (D.smul (iInvhbar hbar) (D.mul a p))) (D.mul (D.smul (iInvhbar hbar) p) E) =
        D.smul (iInvhbar hbar) (D.mul (D.mul (D.add u (D.smul (iInvhbar hbar) (D.mul a p))) p) E) := by
      unfold smul; ac_rfl
    rw [he, smul_smul D, g_kin_iInvhbar hh, ← smul_mul_assoc D, add_mul D, smul_add D,
      smul_mul_assoc D, smul_smul D, g_flux_iInvhbar hh, smul_neg_left D]
  rw [smul_add D, pA, pB]
  unfold sub smul
  simp only [D.mul_add, add_mul D, mul_neg D, neg_mul D]
  ac_rfl

/-- Exact three-part classical-branch Schrödinger residual identity (`OWE-3013`), in arbitrary
spatial dimension `n`, with no term dropped:
`a * S[a * E] = E * ((i ħ / 2) · C − a² * H + (ħ² / (2 m)) · (a * Δa))`. -/
theorem branch_residual_identity {m hbar : Q} (hh : hbar ≠ 0) (a φ V E : R)
    (hE : D.PhaseFactor hbar φ E) :
    D.mul a (D.schrodRes m hbar V (D.mul a E)) =
      D.mul E
        (D.add
          (D.sub
            (D.smul (ihbarHalf hbar) (D.contRes m a φ))
            (D.mul (D.mul a a) (D.hjRes m φ V)))
          (D.smul (kinG m hbar) (D.mul a (D.lap a)))) := by
  have : Std.Associative D.add := ⟨D.add_assoc⟩
  have : Std.Commutative D.add := ⟨D.add_comm⟩
  have : Std.Associative D.mul := ⟨D.mul_assoc⟩
  have : Std.Commutative D.mul := ⟨D.mul_comm⟩
  unfold schrodRes sub
  rw [D.mul_add, D.mul_add, mul_neg, time_term_split D hh a φ E hE]
  -- Expand kinetic sum `a * smul kinG (lap (a * E))`:
  unfold lap
  rw [finSum_smul, finSum_mul]
  have hsum : finSum D.zero D.add n (fun j => D.mul a (D.smul (kinG m hbar) (D.dx j (D.dx j (D.mul a E))))) =
      finSum D.zero D.add n (fun j =>
        D.mul E
          (D.add
            (D.sub
              (D.smul (fluxG m hbar) (D.dx j (D.mul (D.mul a a) (D.dx j φ))))
              (D.smul (inv2mG m) (D.mul (D.mul a a) (D.mul (D.dx j φ) (D.dx j φ)))))
            (D.smul (kinG m hbar) (D.mul a (D.dx j (D.dx j a)))))) :=
    finSum_congr D n _ _ (fun j _ => space_coord_split D hh a φ E hE j)
  rw [hsum, ← finSum_mul, finSum_add]
  unfold sub
  rw [finSum_add]
  -- Pull constants out of the three finite sums:
  have hs1 : finSum D.zero D.add n (fun j => D.smul (fluxG m hbar) (D.dx j (D.mul (D.mul a a) (D.dx j φ)))) =
      D.smul (ihbarHalf hbar) (D.smul (invmG m)
        (finSum D.zero D.add n (fun j => D.dx j (D.mul (D.mul a a) (D.dx j φ))))) := by
    rw [smul_smul, g_ihbarHalf_invm, finSum_smul]
  have hs2 : finSum D.zero D.add n
      (fun j => D.neg (D.smul (inv2mG m) (D.mul (D.mul a a) (D.mul (D.dx j φ) (D.dx j φ))))) =
      D.neg (D.mul (D.mul a a) (D.smul (inv2mG m) (D.gradDot φ φ))) := by
    unfold gradDot
    have hcon : finSum D.zero D.add n
        (fun j => D.neg (D.smul (inv2mG m) (D.mul (D.mul a a) (D.mul (D.dx j φ) (D.dx j φ))))) =
        finSum D.zero D.add n
        (fun j => D.smul (gneg (inv2mG m)) (D.mul (D.mul a a) (D.mul (D.dx j φ) (D.dx j φ)))) :=
      finSum_congr D n _ _ (fun j _ => (smul_neg_left D _ _).symm)
    rw [hcon, ← finSum_smul D, ← finSum_mul D, smul_neg_left D, mul_smul_comm D]
  have hs3 : finSum D.zero D.add n (fun j => D.smul (kinG m hbar) (D.mul a (D.dx j (D.dx j a)))) =
      D.smul (kinG m hbar) (D.mul a (finSum D.zero D.add n (fun j => D.dx j (D.dx j a)))) := by
    rw [← finSum_smul, ← finSum_mul]
  rw [hs1, hs2, hs3]
  -- Match potential term `neg (a * (V * (a * E))) = E * neg ((a * a) * V)`:
  have hv : D.neg (D.mul a (D.mul V (D.mul a E))) = D.mul E (D.neg (D.mul (D.mul a a) V)) := by
    rw [mul_neg D]
    exact congrArg D.neg (by ac_rfl)
  rw [hv]
  unfold contRes hjRes smul
  simp only [D.mul_add, add_mul D, mul_neg D, neg_mul D, neg_add D]
  ac_rfl

/-- Classical-branch Schrödinger residual under `H = 0` and `C = 0` (`OWE-3012`, `OWE-3017`):
when `a` has supplied inverse `inva`, `S[a * E] = (ħ² / (2 m)) · (Δa * E)`. -/
theorem classical_branch_residual {m hbar : Q} (hh : hbar ≠ 0) (a inva φ V E : R)
    (ha : D.mul a inva = D.one) (hE : D.PhaseFactor hbar φ E)
    (hH : D.hjRes m φ V = D.zero) (hC : D.contRes m a φ = D.zero) :
    D.schrodRes m hbar V (D.mul a E) = D.smul (kinG m hbar) (D.mul (D.lap a) E) := by
  have hid := branch_residual_identity (m := m) D hh a φ V E hE
  rw [hH, hC, smul_zero_right, mul_zero] at hid
  unfold sub at hid
  rw [neg_zero, D.add_zero, zero_add] at hid
  have hmul := congrArg (D.mul inva) hid
  have : Std.Associative D.mul := ⟨D.mul_assoc⟩
  have : Std.Commutative D.mul := ⟨D.mul_comm⟩
  have lhs_eq : D.mul inva (D.mul a (D.schrodRes m hbar V (D.mul a E))) =
      D.schrodRes m hbar V (D.mul a E) := by
    rw [← D.mul_assoc, D.mul_comm inva a, ha, one_mul]
  have rhs_eq : D.mul inva (D.mul E (D.smul (kinG m hbar) (D.mul a (D.lap a)))) =
      D.smul (kinG m hbar) (D.mul (D.lap a) E) := by
    unfold smul
    calc D.mul inva (D.mul E (D.mul (D.ofQi (kinG m hbar)) (D.mul a (D.lap a))))
        = D.mul (D.mul a inva) (D.mul (D.ofQi (kinG m hbar)) (D.mul (D.lap a) E)) := by ac_rfl
      _ = D.mul (D.ofQi (kinG m hbar)) (D.mul (D.lap a) E) := by rw [ha, one_mul]
  rw [lhs_eq, rhs_eq] at hmul
  exact hmul

/-- Theorem A (`OWE-3014`): under `H = 0`, `C = 0`, `m ≠ 0`, `hbar ≠ 0`, and supplied inverses
`inva`, `invE`, the branch `a * E` solves `S[a * E] = 0` iff `Δa = 0`. -/
theorem theorem_A_harmonic_iff {m hbar : Q} (hm : m ≠ 0) (hh : hbar ≠ 0)
    (a inva φ V E invE : R)
    (ha : D.mul a inva = D.one) (hEi : D.mul E invE = D.one)
    (hE : D.PhaseFactor hbar φ E)
    (hH : D.hjRes m φ V = D.zero) (hC : D.contRes m a φ = D.zero) :
    D.schrodRes m hbar V (D.mul a E) = D.zero ↔ D.lap a = D.zero := by
  rw [classical_branch_residual D hh a inva φ V E ha hE hH hC]
  constructor
  · intro hs
    let invKin : GaussianRat := qReal ((2 * m) / (hbar * hbar))
    have hkin_inv : gmul invKin (kinG m hbar) = gone := by
      apply gaussian_ext <;> simp only [gmul, invKin, kinG, qReal, gone, Q.div_def]
      · have h2m : 2 * m ≠ 0 := by
          intro hz
          rcases Q.mul_eq_zero.mp hz with h2 | hm0
          · exact two_ne_zero_Q h2
          · exact hm hm0
        have hh2 : hbar * hbar ≠ 0 := by
          intro hz
          rcases Q.mul_eq_zero.mp hz with h1 | h2
          · exact hh h1
          · exact hh h2
        have hperm : 2 * m * (hbar * hbar)⁻¹ * (hbar * hbar * (2 * m)⁻¹) =
            (2 * m * (2 * m)⁻¹) * (hbar * hbar * (hbar * hbar)⁻¹) := by rat_ring
        rw [Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero, hperm,
          Q.mul_inv_cancel _ h2m, Q.mul_inv_cancel _ hh2, Q.mul_one]
      · rat_ring
    have h1 := congrArg (D.smul invKin) hs
    rw [smul_smul, hkin_inv, smul_one, smul_zero_right] at h1
    have h2 := congrArg (fun u => D.mul u invE) h1
    rw [D.mul_assoc, hEi, D.mul_one, zero_mul] at h2
    exact h2
  · intro hlap
    rw [hlap, zero_mul, smul_zero_right]

/-- Quantum potential `Q = −(ħ² / (2 m)) (Δa) a⁻¹`. -/
def quantumPot (m hbar : Q) (a inva : R) : R :=
  D.neg (D.smul (kinG m hbar) (D.mul (D.lap a) inva))

/-- Theorem B (`OWE-3016`): assuming `C = 0` and `a * inva = 1`,
(1) `H + Q = 0` implies `S[a * E] = 0`;
(2) `H = 0` gives `S[a * E] = −Q * (a * E)`. -/
theorem theorem_B_madelung {m hbar : Q} (hh : hbar ≠ 0) (a inva φ V E : R)
    (ha : D.mul a inva = D.one) (hE : D.PhaseFactor hbar φ E)
    (hC : D.contRes m a φ = D.zero) :
    (D.add (D.hjRes m φ V) (D.quantumPot m hbar a inva) = D.zero →
      D.schrodRes m hbar V (D.mul a E) = D.zero) ∧
    (D.hjRes m φ V = D.zero →
      D.schrodRes m hbar V (D.mul a E) =
        D.mul (D.neg (D.quantumPot m hbar a inva)) (D.mul a E)) := by
  have : Std.Associative D.add := ⟨D.add_assoc⟩
  have : Std.Commutative D.add := ⟨D.add_comm⟩
  have : Std.Associative D.mul := ⟨D.mul_assoc⟩
  have : Std.Commutative D.mul := ⟨D.mul_comm⟩
  constructor
  · intro hHQ
    -- From H + Q = 0, H = -Q = smul kinG (lap a * inva)
    have hH_eq : D.hjRes m φ V = D.smul (kinG m hbar) (D.mul (D.lap a) inva) := by
      have hn := neg_unique D hHQ
      have h1 := congrArg D.neg hn
      unfold quantumPot at h1
      rw [neg_neg, neg_neg] at h1
      exact h1.symm
    have hid := branch_residual_identity (m := m) D hh a φ V E hE
    rw [hC, smul_zero_right, hH_eq] at hid
    -- Note (a * a) * smul kinG (lap a * inva) = smul kinG (a * lap a)
    have hcancel : D.mul (D.mul a a) (D.smul (kinG m hbar) (D.mul (D.lap a) inva)) =
        D.smul (kinG m hbar) (D.mul a (D.lap a)) := by
      unfold smul
      calc D.mul (D.mul a a) (D.mul (D.ofQi (kinG m hbar)) (D.mul (D.lap a) inva))
          = D.mul (D.mul a inva) (D.mul (D.ofQi (kinG m hbar)) (D.mul a (D.lap a))) := by ac_rfl
        _ = D.mul (D.ofQi (kinG m hbar)) (D.mul a (D.lap a)) := by rw [ha, one_mul]
    unfold sub at hid
    rw [zero_add, hcancel] at hid
    have hzero : D.add (D.neg (D.smul (kinG m hbar) (D.mul a (D.lap a))))
        (D.smul (kinG m hbar) (D.mul a (D.lap a))) = D.zero := by
      rw [D.add_comm, D.add_neg]
    rw [hzero, mul_zero] at hid
    have hmul := congrArg (D.mul inva) hid
    rw [← D.mul_assoc, D.mul_comm inva a, ha, one_mul, mul_zero] at hmul
    exact hmul
  · intro hH
    rw [classical_branch_residual D hh a inva φ V E ha hE hH hC]
    unfold quantumPot
    rw [neg_neg]
    unfold smul
    calc D.mul (D.ofQi (kinG m hbar)) (D.mul (D.lap a) E)
        = D.mul (D.mul a inva) (D.mul (D.ofQi (kinG m hbar)) (D.mul (D.lap a) E)) := by
            rw [ha, one_mul]
      _ = D.mul (D.mul (D.ofQi (kinG m hbar)) (D.mul (D.lap a) inva)) (D.mul a E) := by ac_rfl

/-- Fisher action Euler–Lagrange algebraic match: `−4 k (Δa) a⁻¹ = Q` when `k = ħ² / (8 m)`. -/
theorem fisher_el_matches_quantum_potential (m hbar : Q) (a inva : R) :
    D.neg (D.smul (qReal (4 * ((hbar * hbar) / (8 * m)))) (D.mul (D.lap a) inva)) =
      D.quantumPot m hbar a inva := by
  unfold quantumPot
  congr 2
  apply gaussian_ext <;> simp only [qReal, kinG, Q.div_def]
  have h8 : (8 : Q) = 4 * 2 := by decide
  have h4 : (4 : Q) ≠ 0 := by decide
  have h1 : 4 * (hbar * hbar * (8 * m)⁻¹) = (4 * 4⁻¹) * (hbar * hbar * (2 * m)⁻¹) := by
    rw [h8, Q.mul_assoc 4 2 m, Q.inv_mul_rev]
    rat_ring
  rw [h1, Q.mul_inv_cancel 4 h4, Q.one_mul]

end GeneralIdentities

/-! ## General 1D Gaussian-at-rest residual (`OWE-3015`) -/

section GaussianOneDim
variable {R : Type} (D : QiDiffAlg R 1)

theorem gaussian_rest_residual_general (m hbar sigma : Q) (x a : R)
    (_hdtx : D.dt x = D.zero) (hdxx : D.dx 0 x = D.one)
    (hdta : D.dt a = D.zero)
    (hdxa : D.dx 0 a = D.smul (qReal (-1 / (2 * (sigma * sigma)))) (D.mul x a)) :
    D.hjRes m D.zero D.zero = D.zero ∧
    D.contRes m a D.zero = D.zero ∧
    D.schrodRes m hbar D.zero a =
      D.mul
        (D.sub
          (D.smul (qReal ((hbar * hbar) / (8 * m * (sigma * sigma * sigma * sigma)))) (D.mul x x))
          (D.ofQi (qReal ((hbar * hbar) / (4 * m * (sigma * sigma))))))
        a := by
  have : Std.Associative D.add := ⟨D.add_assoc⟩
  have : Std.Commutative D.add := ⟨D.add_comm⟩
  have : Std.Associative D.mul := ⟨D.mul_assoc⟩
  have : Std.Commutative D.mul := ⟨D.mul_comm⟩
  have hhj : D.hjRes m D.zero D.zero = D.zero := by
    simp only [hjRes, gradDot, finSum, dt_zero D, dx_zero D, mul_zero D, smul_zero_right D, D.add_zero]
  have hcont : D.contRes m a D.zero = D.zero := by
    simp only [contRes, finSum, dt_sq D, hdta, dx_zero D, mul_zero D, smul_zero_right D, D.add_zero]
  refine ⟨hhj, hcont, ?_⟩
  let c1 : GaussianRat := qReal (-1 / (2 * (sigma * sigma)))
  have hd2a : D.dx 0 (D.dx 0 a) =
      D.mul (D.add (D.ofQi c1) (D.smul (gmul c1 c1) (D.mul x x))) a := by
    rw [hdxa, dx_smul, D.dx_mul, hdxx, one_mul, hdxa, mul_smul_comm, smul_add, smul_smul]
    unfold smul
    simp only [add_mul D]
    ac_rfl
  simp only [schrodRes, lap, finSum, sub, hdta, smul_zero_right D, zero_add D, zero_mul D, neg_zero D, D.add_zero, hd2a]
  rw [← smul_mul_assoc, smul_add, smul_smul]
  have hc1 : gmul (kinG m hbar) c1 = gneg (qReal ((hbar * hbar) / (4 * m * (sigma * sigma)))) := by
    have f4 : (4 : Q) = 2 * 2 := rfl
    apply gaussian_ext
    · simp only [gmul, kinG, c1, qReal, gneg, f4, Q.div_def, Q.inv_mul_rev]
      generalize (2 : Q)⁻¹ = t2i
      generalize m⁻¹ = mi
      generalize sigma⁻¹ = si
      rat_ring
    · simp only [gmul, kinG, c1, qReal, gneg]; rat_ring
  have hc2 : gmul (kinG m hbar) (gmul c1 c1) =
      qReal ((hbar * hbar) / (8 * m * (sigma * sigma * sigma * sigma))) := by
    have f8 : (8 : Q) = 2 * (2 * 2) := rfl
    apply gaussian_ext
    · simp only [gmul, kinG, c1, qReal, f8, Q.div_def, Q.inv_mul_rev]
      generalize (2 : Q)⁻¹ = t2i
      generalize m⁻¹ = mi
      generalize sigma⁻¹ = si
      rat_ring
    · simp only [gmul, kinG, c1, qReal]; rat_ring
  unfold smul
  rw [← D.ofQi_mul, hc1, ofQi_neg, hc2, D.add_comm]

end GaussianOneDim

end QiDiffAlg

/-! ## Constructive formal power-series Gaussian model (`OWE-3015`, `OWE-3018`) -/

/-- Formal power series `Σ_{k≥0} f(k) x^k` over `GaussianRat`, representing `f(x) · e^{−x²/(4 σ²)}`. -/
abbrev SeriesQi := Nat → GaussianRat

def sumG : Nat → (Nat → GaussianRat) → GaussianRat
  | 0, _ => gzero
  | k + 1, f => gadd (sumG k f) (f k)

theorem sumG_add (k : Nat) (f g : Nat → GaussianRat) :
    sumG k (fun i => gadd (f i) (g i)) = gadd (sumG k f) (sumG k g) := by
  induction k with
  | zero => simp [sumG, gadd_zero]
  | succ k ih =>
    simp only [sumG, ih]
    have : Std.Associative gadd := ⟨gadd_assoc⟩
    have : Std.Commutative gadd := ⟨gadd_comm⟩
    ac_rfl

theorem sumG_mul_left (k : Nat) (c : GaussianRat) (f : Nat → GaussianRat) :
    gmul c (sumG k f) = sumG k (fun i => gmul c (f i)) := by
  induction k with
  | zero => simp [sumG, gmul_zero]
  | succ k ih => simp only [sumG, gmul_add, ih]

theorem sumG_mul_right (k : Nat) (f : Nat → GaussianRat) (c : GaussianRat) :
    gmul (sumG k f) c = sumG k (fun i => gmul (f i) c) := by
  induction k with
  | zero => simp [sumG, gzero_mul]
  | succ k ih => simp only [sumG, gadd_mul, ih]

theorem sumG_zero (k : Nat) : sumG k (fun _ => gzero) = gzero := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumG, ih, gadd_zero]

theorem sumG_swap (m n : Nat) (f : Nat → Nat → GaussianRat) :
    sumG m (fun i => sumG n (fun j => f i j)) = sumG n (fun j => sumG m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumG]; exact (sumG_zero n).symm
  | succ m ih => simp only [sumG, ih, ← sumG_add]

theorem sumG_congr (k : Nat) (f g : Nat → GaussianRat) (h : ∀ i, i < k → f i = g i) :
    sumG k f = sumG k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumG, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumG_single (k a : Nat) (v : GaussianRat) :
    sumG k (fun i => if i = a then v else gzero) = if a < k then v else gzero := by
  induction k with
  | zero => simp [sumG]
  | succ k ih =>
    simp only [sumG, ih]
    by_cases hak : a < k
    · have hne : k ≠ a := by omega
      have hak' : a < k + 1 := by omega
      rw [if_pos hak, if_neg hne, if_pos hak', gadd_zero]
    · by_cases heq : k = a
      · subst heq
        rw [if_neg hak, if_pos rfl, if_pos (Nat.lt_succ_self k), gzero_add]
      · have hak' : ¬ a < k + 1 := by omega
        rw [if_neg hak, if_neg heq, if_neg hak', gadd_zero]

def szero : SeriesQi := fun _ => gzero
def sone : SeriesQi := fun n => if n = 0 then gone else gzero
def sadd (f g : SeriesQi) : SeriesQi := fun n => gadd (f n) (g n)
def sneg (f : SeriesQi) : SeriesQi := fun n => gneg (f n)
def sofQi (z : GaussianRat) : SeriesQi := fun n => if n = 0 then z else gzero

/-- Cauchy product using indicator `i + j = n`, avoiding truncated subtraction. -/
def smulS (f g : SeriesQi) : SeriesQi := fun n =>
  sumG (n + 1) (fun i => sumG (n + 1) (fun j => if i + j = n then gmul (f i) (g j) else gzero))

def sderiv (f : SeriesQi) : SeriesQi := fun n =>
  gmul (qReal (((n + 1 : Nat) : Int) : Q)) (f (n + 1))

def sx : SeriesQi := fun n => if n = 1 then gone else gzero

/-- Twisted spatial derivation `D_σ(f) = f' + c · x · f` representing `∂_x(f(x) e^{(c/2) x²})`. -/
def sdxTwist (c : GaussianRat) (f : SeriesQi) : SeriesQi :=
  sadd (sderiv f) (smulS (sofQi c) (smulS sx f))

theorem smulS_comm (f g : SeriesQi) : smulS f g = smulS g f := by
  funext n; unfold smulS
  rw [sumG_swap]
  apply sumG_congr; intro j _
  apply sumG_congr; intro i _
  rw [Nat.add_comm j i, gmul_comm]

theorem smulS_one (f : SeriesQi) : smulS f sone = f := by
  funext n; unfold smulS sone
  have hin : ∀ i, i < n + 1 →
      sumG (n + 1) (fun j => if i + j = n then gmul (f i) (if j = 0 then gone else gzero) else gzero) =
        if i = n then f i else gzero := by
    intro i hi
    have hrew : ∀ j, j < n + 1 →
        (if i + j = n then gmul (f i) (if j = 0 then gone else gzero) else gzero) =
          if j = 0 then (if i = n then f i else gzero) else gzero := by
      intro j _
      by_cases hj : j = 0
      · subst hj; simp [gmul_one]
      · simp [hj, gmul_zero]
    rw [sumG_congr (n + 1) _ _ hrew, sumG_single, if_pos (Nat.zero_lt_succ n)]
  have hin' : ∀ i, i < n + 1 → (if i = n then f i else gzero) = (if i = n then f n else gzero) := by
    intro i _; by_cases h : i = n <;> simp [h]
  rw [sumG_congr (n + 1) _ _ hin, sumG_congr (n + 1) _ _ hin', sumG_single, if_pos (Nat.lt_succ_self n)]

theorem smulS_add (f g h : SeriesQi) : smulS f (sadd g h) = sadd (smulS f g) (smulS f h) := by
  funext n; unfold smulS sadd
  rw [← sumG_add]
  apply sumG_congr; intro i _
  rw [← sumG_add]
  apply sumG_congr; intro j _
  by_cases hij : i + j = n
  · simp [hij, gmul_add]
  · simp [hij, gadd_zero]

theorem smulS_assoc (f g h : SeriesQi) : smulS (smulS f g) h = smulS f (smulS g h) := by
  funext n; unfold smulS
  -- Expand LHS to triple sum over (a, b, k) < n + 1 with a + b + k = n:
  have hlhs : sumG (n + 1) (fun ij => sumG (n + 1) (fun k =>
      if ij + k = n then
        gmul (sumG (ij + 1) (fun a => sumG (ij + 1) (fun b => if a + b = ij then gmul (f a) (g b) else gzero))) (h k)
      else gzero)) =
      sumG (n + 1) (fun a => sumG (n + 1) (fun b => sumG (n + 1) (fun k =>
        if a + b + k = n then gmul (gmul (f a) (g b)) (h k) else gzero))) := by
    -- Extend inner sums from ij + 1 to n + 1 when ij + k = n (since ij ≤ n, and terms with a + b = ij have a, b ≤ ij ≤ n)
    have hext : ∀ ij, ij < n + 1 → ∀ k, k < n + 1 →
        (if ij + k = n then
          gmul (sumG (ij + 1) (fun a => sumG (ij + 1) (fun b => if a + b = ij then gmul (f a) (g b) else gzero))) (h k)
        else gzero) =
        sumG (n + 1) (fun a => sumG (n + 1) (fun b =>
          if ij = a + b then (if a + b + k = n then gmul (gmul (f a) (g b)) (h k) else gzero) else gzero)) := by
      intro ij hij k _
      by_cases hijk : ij + k = n
      · rw [if_pos hijk]
        -- Extend ij + 1 to n + 1:
        have hex2 : sumG (ij + 1) (fun a => sumG (ij + 1) (fun b => if a + b = ij then gmul (f a) (g b) else gzero)) =
            sumG (n + 1) (fun a => sumG (n + 1) (fun b => if a + b = ij then gmul (f a) (g b) else gzero)) := by
          have hd : ij ≤ n := by omega
          -- Prove for any m ≥ ij:
          have hgen : ∀ m, ij ≤ m →
              sumG (ij + 1) (fun a => sumG (ij + 1) (fun b => if a + b = ij then gmul (f a) (g b) else gzero)) =
                sumG (m + 1) (fun a => sumG (m + 1) (fun b => if a + b = ij then gmul (f a) (g b) else gzero)) := by
            intro m hm
            induction m with
            | zero =>
              have h0 : ij = 0 := by omega
              rw [h0]
            | succ m ihm =>
              by_cases hm' : ij ≤ m
              · rw [ihm hm']
                have hin_ext : ∀ a, a < m + 1 →
                    sumG (m + 1) (fun b => if a + b = ij then gmul (f a) (g b) else gzero) =
                      sumG (m + 2) (fun b => if a + b = ij then gmul (f a) (g b) else gzero) := by
                  intro a _
                  simp only [sumG]
                  have hne : a + (m + 1) ≠ ij := by omega
                  rw [if_neg hne, gadd_zero]
                rw [show sumG (m + 2) (fun a => sumG (m + 2) (fun b => if a + b = ij then gmul (f a) (g b) else gzero)) =
                    gadd (sumG (m + 1) (fun a => sumG (m + 2) (fun b => if a + b = ij then gmul (f a) (g b) else gzero)))
                      (sumG (m + 2) (fun b => if (m + 1) + b = ij then gmul (f (m + 1)) (g b) else gzero)) from rfl]
                have hout_zero : sumG (m + 2) (fun b => if (m + 1) + b = ij then gmul (f (m + 1)) (g b) else gzero) = gzero := by
                  refine (sumG_congr (m + 2) _ (fun _ => gzero) ?_).trans (sumG_zero _)
                  intro b _
                  have hne : (m + 1) + b ≠ ij := by omega
                  exact if_neg hne
                rw [hout_zero, gadd_zero]
                exact sumG_congr (m + 1) _ _ hin_ext
              · have h1 : ij = m + 1 := by omega
                rw [h1]
          exact hgen n hd
        rw [hex2, sumG_mul_right]
        apply sumG_congr; intro a _
        rw [sumG_mul_right]
        apply sumG_congr; intro b _
        by_cases hab : a + b = ij
        · subst hab; rw [if_pos rfl, if_pos rfl, if_pos hijk]
        · have hab' : ij ≠ a + b := Ne.symm hab
          rw [if_neg hab, gzero_mul, if_neg hab']
      · rw [if_neg hijk]
        symm
        refine (sumG_congr (n + 1) _ (fun _ => gzero) ?_).trans (sumG_zero _)
        intro a _
        refine (sumG_congr (n + 1) _ (fun _ => gzero) ?_).trans (sumG_zero _)
        intro b _
        by_cases hab : ij = a + b
        · subst hab; rw [if_pos rfl, if_neg hijk]
        · rw [if_neg hab]
    have hstep1 : sumG (n + 1) (fun ij => sumG (n + 1) (fun k =>
        if ij + k = n then
          gmul (sumG (ij + 1) (fun a => sumG (ij + 1) (fun b => if a + b = ij then gmul (f a) (g b) else gzero))) (h k)
        else gzero)) =
        sumG (n + 1) (fun ij => sumG (n + 1) (fun k => sumG (n + 1) (fun a => sumG (n + 1) (fun b =>
          if ij = a + b then (if a + b + k = n then gmul (gmul (f a) (g b)) (h k) else gzero) else gzero)))) := by
      apply sumG_congr; intro ij hij; apply sumG_congr; intro k hk; exact hext ij hij k hk
    rw [hstep1]
    -- Swap ij inside (k, a, b) and collapse sumG over ij!
    rw [sumG_swap]
    have hswap2 : sumG (n + 1) (fun k => sumG (n + 1) (fun ij => sumG (n + 1) (fun a => sumG (n + 1) (fun b =>
        if ij = a + b then (if a + b + k = n then gmul (gmul (f a) (g b)) (h k) else gzero) else gzero)))) =
        sumG (n + 1) (fun a => sumG (n + 1) (fun b => sumG (n + 1) (fun k =>
          if a + b + k = n then gmul (gmul (f a) (g b)) (h k) else gzero))) := by
      have hk_in : ∀ k, k < n + 1 →
          sumG (n + 1) (fun ij => sumG (n + 1) (fun a => sumG (n + 1) (fun b =>
            if ij = a + b then (if a + b + k = n then gmul (gmul (f a) (g b)) (h k) else gzero) else gzero))) =
          sumG (n + 1) (fun a => sumG (n + 1) (fun b =>
            if a + b + k = n then gmul (gmul (f a) (g b)) (h k) else gzero)) := by
        intro k _
        rw [sumG_swap]
        apply sumG_congr; intro a _
        rw [sumG_swap]
        apply sumG_congr; intro b _
        rw [sumG_single]
        by_cases habn : a + b + k = n
        · have hab_lt : a + b < n + 1 := by omega
          rw [if_pos hab_lt, if_pos habn]
        · split <;> simp [habn]
      rw [sumG_congr (n + 1) _ _ hk_in, sumG_swap]
      apply sumG_congr; intro a _; exact sumG_swap _ _ _
    exact hswap2
  -- Symmetric RHS via smulS_comm!
  have hrhs : sumG (n + 1) (fun a => sumG (n + 1) (fun bk =>
      if a + bk = n then
        gmul (f a) (sumG (bk + 1) (fun b => sumG (bk + 1) (fun k => if b + k = bk then gmul (g b) (h k) else gzero)))
      else gzero)) =
      sumG (n + 1) (fun a => sumG (n + 1) (fun b => sumG (n + 1) (fun k =>
        if a + b + k = n then gmul (f a) (gmul (g b) (h k)) else gzero))) := by
    apply sumG_congr; intro a ha
    have hbk_in : ∀ bk, bk < n + 1 →
        (if a + bk = n then
          gmul (f a) (sumG (bk + 1) (fun b => sumG (bk + 1) (fun k => if b + k = bk then gmul (g b) (h k) else gzero)))
        else gzero) =
        sumG (n + 1) (fun b => sumG (n + 1) (fun k =>
          if bk = b + k then (if a + b + k = n then gmul (f a) (gmul (g b) (h k)) else gzero) else gzero)) := by
      intro bk hbk
      by_cases habk : a + bk = n
      · rw [if_pos habk]
        have hd : bk ≤ n := by omega
        have hgen : ∀ m, bk ≤ m →
            sumG (bk + 1) (fun b => sumG (bk + 1) (fun k => if b + k = bk then gmul (g b) (h k) else gzero)) =
              sumG (m + 1) (fun b => sumG (m + 1) (fun k => if b + k = bk then gmul (g b) (h k) else gzero)) := by
          intro m hm
          induction m with
          | zero =>
            have h0 : bk = 0 := by omega
            rw [h0]
          | succ m ihm =>
            by_cases hm' : bk ≤ m
            · rw [ihm hm']
              rw [show sumG (m + 2) (fun b => sumG (m + 2) (fun k => if b + k = bk then gmul (g b) (h k) else gzero)) =
                  gadd (sumG (m + 1) (fun b => sumG (m + 2) (fun k => if b + k = bk then gmul (g b) (h k) else gzero)))
                    (sumG (m + 2) (fun k => if (m + 1) + k = bk then gmul (g (m + 1)) (h k) else gzero)) from rfl]
              have hout_z : sumG (m + 2) (fun k => if (m + 1) + k = bk then gmul (g (m + 1)) (h k) else gzero) = gzero := by
                refine (sumG_congr (m + 2) _ (fun _ => gzero) ?_).trans (sumG_zero _)
                intro k _
                have hne : (m + 1) + k ≠ bk := by omega
                exact if_neg hne
              rw [hout_z, gadd_zero]
              apply sumG_congr; intro b _
              simp only [sumG]
              have hne : b + (m + 1) ≠ bk := by omega
              rw [if_neg hne, gadd_zero]
            · have h1 : bk = m + 1 := by omega
              rw [h1]
        rw [hgen n hd, sumG_mul_left]
        apply sumG_congr; intro b _
        rw [sumG_mul_left]
        apply sumG_congr; intro k _
        by_cases hbk' : b + k = bk
        · subst hbk'; rw [if_pos rfl, if_pos rfl]
          have e : a + b + k = a + (b + k) := Nat.add_assoc a b k
          rw [e, if_pos habk]
        · have hbk'' : bk ≠ b + k := Ne.symm hbk'
          rw [if_neg hbk', gmul_zero, if_neg hbk'']
      · rw [if_neg habk]
        symm
        refine (sumG_congr (n + 1) _ (fun _ => gzero) ?_).trans (sumG_zero _)
        intro b _
        refine (sumG_congr (n + 1) _ (fun _ => gzero) ?_).trans (sumG_zero _)
        intro k _
        by_cases hbk' : bk = b + k
        · subst hbk'
          have e : a + b + k = a + (b + k) := Nat.add_assoc a b k
          rw [if_pos rfl, e, if_neg habk]
        · rw [if_neg hbk']
    rw [sumG_congr (n + 1) _ _ hbk_in, sumG_swap]
    apply sumG_congr; intro b _
    rw [sumG_swap]
    apply sumG_congr; intro k _
    rw [sumG_single]
    by_cases habk : a + b + k = n
    · have hlt : b + k < n + 1 := by omega
      rw [if_pos hlt, if_pos habk]
    · split <;> simp [habk]
  rw [hlhs, hrhs]
  apply sumG_congr; intro a _
  apply sumG_congr; intro b _
  apply sumG_congr; intro k _
  by_cases h : a + b + k = n <;> simp [h, gmul_assoc]

theorem sderiv_add (f g : SeriesQi) : sderiv (sadd f g) = sadd (sderiv f) (sderiv g) := by
  funext n; unfold sderiv sadd; exact gmul_add _ _ _

theorem sderiv_ofQi (z : GaussianRat) : sderiv (sofQi z) = szero := by
  funext n; unfold sderiv sofQi szero; simp [gmul_zero]

theorem sderiv_mul (f g : SeriesQi) :
    sderiv (smulS f g) = sadd (smulS (sderiv f) g) (smulS f (sderiv g)) := by
  funext n; unfold sderiv smulS sadd
  rw [sumG_mul_left]
  have hsplit : ∀ i, i < n + 2 →
      gmul (qReal (((n + 1 : Nat) : Int) : Q))
        (sumG (n + 2) (fun j => if i + j = n + 1 then gmul (f i) (g j) else gzero)) =
      gadd
        (sumG (n + 2) (fun j => if i + j = n + 1 then gmul (gmul (qReal ((i : Int) : Q)) (f i)) (g j) else gzero))
        (sumG (n + 2) (fun j => if i + j = n + 1 then gmul (f i) (gmul (qReal ((j : Int) : Q)) (g j)) else gzero)) := by
    intro i _
    rw [sumG_mul_left, ← sumG_add]
    apply sumG_congr; intro j _
    by_cases hij : i + j = n + 1
    · rw [if_pos hij, if_pos hij, if_pos hij]
      have hnat : ((((n + 1 : Nat) : Int) : Q)) = (((i : Int) : Q)) + (((j : Int) : Q)) := by
        have hi_j : ((n + 1 : Nat) : Int) = (i : Int) + (j : Int) := by omega
        rw [hi_j]
        exact ofInt_add (i : Int) (j : Int)
      have hqadd : qReal (((n + 1 : Nat) : Int) : Q) = gadd (qReal ((i : Int) : Q)) (qReal ((j : Int) : Q)) := by
        apply gaussian_ext <;> simp only [qReal, gadd, hnat] <;> rat_ring
      rw [hqadd, gadd_mul, gmul_assoc]
      congr 1
      rw [← gmul_assoc (f i), gmul_comm (f i) (qReal _), gmul_assoc]
    · rw [if_neg hij, if_neg hij, if_neg hij, gmul_zero, gadd_zero]
  rw [sumG_congr (n + 2) _ _ hsplit, sumG_add]
  congr 1
  · have hreindex : ∀ m, sumG (m + 1) (fun i => sumG (n + 2) (fun j =>
        if i + j = n + 1 then gmul (gmul (qReal ((i : Int) : Q)) (f i)) (g j) else gzero)) =
      sumG m (fun i => sumG (n + 1) (fun j =>
        if i + j = n then gmul (gmul (qReal (((i + 1 : Nat) : Int) : Q)) (f (i + 1))) (g j) else gzero)) := by
      intro m
      induction m with
      | zero =>
        conv => lhs; rw [sumG]; rw [sumG]
        rw [gzero_add]
        refine (sumG_congr (n + 2) _ (fun _ => gzero) ?_).trans (sumG_zero _)
        intro j _
        have hq0 : qReal (Q.ofInt 0) = gzero := rfl
        change (if 0 + j = n + 1 then gmul (gmul (qReal (Q.ofInt 0)) (f 0)) (g j) else gzero) = gzero
        rw [hq0, gzero_mul, gzero_mul]
        by_cases h0j : 0 + j = n + 1
        · rw [if_pos h0j]
        · rw [if_neg h0j]
      | succ m ihm =>
        conv => lhs; rw [sumG]
        rw [ihm]
        conv => rhs; rw [sumG]
        congr 1
        conv => lhs; rw [sumG]
        have hne : (m + 1) + (n + 1) ≠ n + 1 := by omega
        rw [if_neg hne, gadd_zero]
        apply sumG_congr; intro j _
        have heq_cond : ((m + 1) + j = n + 1) ↔ (m + j = n) := ⟨fun h => by omega, fun h => by omega⟩
        by_cases hmj : m + j = n
        · rw [if_pos (heq_cond.mpr hmj), if_pos hmj]
        · rw [if_neg (fun h => hmj (heq_cond.mp h)), if_neg hmj]
    exact hreindex (n + 1)
  · rw [sumG_swap]
    have hreindex : ∀ m, sumG (m + 1) (fun j => sumG (n + 2) (fun i =>
        if i + j = n + 1 then gmul (f i) (gmul (qReal ((j : Int) : Q)) (g j)) else gzero)) =
      sumG m (fun j => sumG (n + 1) (fun i =>
        if i + j = n then gmul (f i) (gmul (qReal (((j + 1 : Nat) : Int) : Q)) (g (j + 1))) else gzero)) := by
      intro m
      induction m with
      | zero =>
        conv => lhs; rw [sumG]; rw [sumG]
        rw [gzero_add]
        refine (sumG_congr (n + 2) _ (fun _ => gzero) ?_).trans (sumG_zero _)
        intro i _
        have hq0 : qReal (Q.ofInt 0) = gzero := rfl
        change (if i + 0 = n + 1 then gmul (f i) (gmul (qReal (Q.ofInt 0)) (g 0)) else gzero) = gzero
        rw [hq0, gzero_mul, gmul_zero]
        by_cases hi0 : i + 0 = n + 1
        · rw [if_pos hi0]
        · rw [if_neg hi0]
      | succ m ihm =>
        conv => lhs; rw [sumG]
        rw [ihm]
        conv => rhs; rw [sumG]
        congr 1
        conv => lhs; rw [sumG]
        have hne : (n + 1) + (m + 1) ≠ n + 1 := by omega
        rw [if_neg hne, gadd_zero]
        apply sumG_congr; intro i _
        have heq_cond : (i + (m + 1) = n + 1) ↔ (i + m = n) := ⟨fun h => by omega, fun h => by omega⟩
        by_cases him : i + m = n
        · rw [if_pos (heq_cond.mpr him), if_pos him]
        · rw [if_neg (fun h => him (heq_cond.mp h)), if_neg him]
    rw [hreindex (n + 1), sumG_swap]

/-- Standard untwisted 1D differential algebra on `SeriesQi` (`dt = 0`, `dx 0 = sderiv`). -/
def seriesDiffAlg : QiDiffAlg SeriesQi 1 where
  zero := szero
  one := sone
  add := sadd
  mul := smulS
  neg := sneg
  ofQi := sofQi
  dt := fun _ => szero
  dx := fun _ => sderiv
  add_assoc := fun a b c => by funext n; exact gadd_assoc _ _ _
  add_comm := fun a b => by funext n; exact gadd_comm _ _
  add_zero := fun a => by funext n; exact gadd_zero _
  add_neg := fun a => by funext n; exact gadd_neg _
  mul_assoc := smulS_assoc
  mul_comm := smulS_comm
  mul_one := smulS_one
  mul_add := smulS_add
  ofQi_one := rfl
  ofQi_add := fun z w => by
    funext n; dsimp only [sofQi, sadd]
    by_cases hn : n = 0
    · subst hn; rw [if_pos rfl, if_pos rfl, if_pos rfl]
    · rw [if_neg hn, if_neg hn, if_neg hn, gadd_zero]
  ofQi_mul := fun z w => by
    funext n; dsimp only [sofQi, smulS]
    by_cases hn : n = 0
    · subst hn
      dsimp only [sumG]
      rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, gzero_add, gzero_add]
    · rw [if_neg hn]; symm
      refine (sumG_congr (n + 1) _ (fun _ => gzero) ?_).trans (sumG_zero _)
      intro i _
      refine (sumG_congr (n + 1) _ (fun _ => gzero) ?_).trans (sumG_zero _)
      intro j _
      by_cases hij : i + j = n
      · rw [if_pos hij]
        by_cases hi0 : i = 0
        · have hj0 : j ≠ 0 := by omega
          rw [if_pos hi0, if_neg hj0, gmul_zero]
        · rw [if_neg hi0, gzero_mul]
      · rw [if_neg hij]
  dt_add := fun _ _ => by funext n; exact (gadd_zero gzero).symm
  dt_mul := fun a b => by
    funext n; change gzero = gadd (smulS szero b n) (smulS a szero n)
    have hz_left : ∀ x : SeriesQi, smulS szero x n = gzero := by
      intro x; unfold smulS szero
      refine (sumG_congr (n + 1) _ (fun _ => gzero) ?_).trans (sumG_zero _)
      intro i _; refine (sumG_congr (n + 1) _ (fun _ => gzero) ?_).trans (sumG_zero _)
      intro j _
      by_cases hij : i + j = n
      · rw [if_pos hij, gzero_mul]
      · rw [if_neg hij]
    rw [hz_left b, smulS_comm a szero, hz_left a, gadd_zero]
  dt_ofQi := fun _ => rfl
  dx_add := fun _ => sderiv_add
  dx_mul := fun _ => sderiv_mul
  dx_ofQi := fun _ => sderiv_ofQi

/-- Twisted Gaussian-envelope 1D algebra (`dt = 0`, `dx 0 f = f' − (1/(2 σ²)) x f`, except note:
on a product `(f · G) * (g · G) = f g G²`, twisting the derivation breaks Leibniz unless `G` is
an actual power series in `seriesDiffAlg`!).
In `seriesDiffAlg`, `exp(−x²/(4 σ²))` IS an actual formal power series `gaussSeries sigma`! -/
def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factNat k

theorem factNat_pos (k : Nat) : 0 < factNat k := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold factNat
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem factNat_ne_zero_Q (k : Nat) : (((factNat k : Nat) : Int) : Q) ≠ 0 := by
  intro h
  have hp := factNat_pos k
  have hnum := (Q.mk_eq_zero_iff (RawRat.ofInt ((factNat k : Nat) : Int))).mp h
  dsimp [RawRat.ofInt] at hnum
  omega

def powQ (c : Q) : Nat → Q
  | 0 => 1
  | k + 1 => c * powQ c k

/-- Exact formal power series `a(x) = Σ_{m≥0} (−1/(4 σ²))^m / m! · x^{2m}` in `SeriesQi`. -/
def gaussSeries (sigma : Q) : SeriesQi := fun n =>
  if n % 2 = 0 then
    let m := n / 2
    qReal (powQ (-1 / (4 * (sigma * sigma))) m / (((factNat m : Nat) : Int) : Q))
  else gzero

theorem sderiv_sx : sderiv sx = sone := by
  funext n; unfold sderiv sx sone
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, if_pos rfl]
    apply gaussian_ext
    · change (1 : Q) * 1 - 0 * 0 = 1; rat_ring
    · change (1 : Q) * 0 + 0 * 1 = 0; rat_ring
  · have hne : n + 1 ≠ 1 := by omega
    rw [if_neg hne, if_neg hn, gmul_zero]

theorem smulS_sx (f : SeriesQi) (n : Nat) :
    smulS sx f n = match n with | 0 => gzero | k + 1 => f k := by
  cases n with
  | zero =>
    dsimp only [smulS, sx, sumG]
    have h01 : (0 : Nat) ≠ 1 := by decide
    rw [if_pos rfl, if_neg h01, gzero_mul, gzero_add, gzero_add]
  | succ k =>
    unfold smulS sx
    have hin : ∀ i, i < k + 2 →
        sumG (k + 2) (fun j => if i + j = k + 1 then gmul (if i = 1 then gone else gzero) (f j) else gzero) =
          if i = 1 then f k else gzero := by
      intro i _
      by_cases hi1 : i = 1
      · subst hi1
        have hj_rew : ∀ j, j < k + 2 →
            (if 1 + j = k + 1 then gmul (if (1:Nat) = 1 then gone else gzero) (f j) else gzero) =
              if j = k then f k else gzero := by
          intro j _
          have heq : (1 + j = k + 1) ↔ (j = k) := ⟨fun h => by omega, fun h => by omega⟩
          by_cases hjk : j = k
          · subst hjk; rw [if_pos (heq.mpr rfl), if_pos rfl, gone_mul, if_pos rfl]
          · rw [if_neg (fun h => hjk (heq.mp h)), if_neg hjk]
        rw [sumG_congr (k + 2) _ _ hj_rew, sumG_single, if_pos (by omega), if_pos rfl]
      · refine (sumG_congr (k + 2) _ (fun _ => gzero) ?_).trans ?_
        · intro j _
          by_cases hij : i + j = k + 1
          · rw [if_pos hij, if_neg hi1, gzero_mul]
          · rw [if_neg hij]
        · rw [sumG_zero, if_neg hi1]
    rw [sumG_congr (k + 2) _ _ hin, sumG_single, if_pos (by omega)]

theorem smulS_ofQi (z : GaussianRat) (f : SeriesQi) (n : Nat) :
    smulS (sofQi z) f n = gmul z (f n) := by
  unfold smulS sofQi
  have hin : ∀ i, i < n + 1 →
      sumG (n + 1) (fun j => if i + j = n then gmul (if i = 0 then z else gzero) (f j) else gzero) =
        if i = 0 then gmul z (f n) else gzero := by
    intro i _
    by_cases hi0 : i = 0
    · subst hi0
      have hj_rew : ∀ j, j < n + 1 →
          (if 0 + j = n then gmul (if (0:Nat) = 0 then z else gzero) (f j) else gzero) =
            if j = n then gmul z (f n) else gzero := by
        intro j _
        by_cases hjn : j = n
        · subst j
          have h0n : 0 + n = n := Nat.zero_add n
          rw [if_pos h0n, if_pos rfl, if_pos rfl]
        · have hne : 0 + j ≠ n := by omega
          rw [if_neg hne, if_neg hjn]
      rw [sumG_congr (n + 1) _ _ hj_rew, sumG_single, if_pos (Nat.lt_succ_self n), if_pos rfl]
    · refine (sumG_congr (n + 1) _ (fun _ => gzero) ?_).trans ?_
      · intro j _
        by_cases hij : i + j = n
        · rw [if_pos hij, if_neg hi0, gzero_mul]
        · rw [if_neg hij]
      · rw [sumG_zero, if_neg hi0]
  rw [sumG_congr (n + 1) _ _ hin, sumG_single, if_pos (Nat.zero_lt_succ n)]

/-- `gaussSeries sigma` obeys `dx 0 a = −(1/(2 σ²)) x a` in `seriesDiffAlg`! -/
theorem gaussSeries_deriv (sigma : Q) :
    seriesDiffAlg.dx 0 (gaussSeries sigma) =
      seriesDiffAlg.smul (qReal (-1 / (2 * (sigma * sigma))))
        (seriesDiffAlg.mul sx (gaussSeries sigma)) := by
  funext n
  change sderiv (gaussSeries sigma) n =
    smulS (sofQi (qReal (-1 / (2 * (sigma * sigma))))) (smulS sx (gaussSeries sigma)) n
  rw [smulS_ofQi, smulS_sx]
  cases n with
  | zero =>
    unfold sderiv gaussSeries
    have h1odd : (0 + 1) % 2 ≠ 0 := by decide
    dsimp only
    rw [if_neg h1odd, gmul_zero, gmul_zero]
  | succ k =>
    dsimp only
    unfold sderiv gaussSeries
    by_cases hk : k % 2 = 0
    · have hk2 : (k + 1 + 1) % 2 = 0 := by omega
      rw [if_pos hk2, if_pos hk]
      let m := k / 2
      have hm1 : (k + 1 + 1) / 2 = m + 1 := by dsimp [m]; omega
      have hkm : k + 1 + 1 = 2 * (m + 1) := by dsimp [m]; omega
      rw [hm1]
      apply gaussian_ext <;> simp only [gmul, qReal, powQ, factNat]
      · have hcast1 : (((k + 1 + 1 : Nat) : Int) : Q) = 2 * (((m + 1 : Nat) : Int) : Q) := by
          rw [hkm, nat_cast_mul_Q]; rfl
        have hcast2 : ((((m + 1) * factNat m : Nat) : Int) : Q) =
            (((m + 1 : Nat) : Int) : Q) * (((factNat m : Nat) : Int) : Q) :=
          nat_cast_mul_Q (m + 1) (factNat m)
        have hm_ne : (((m + 1 : Nat) : Int) : Q) ≠ 0 := by
          intro hz
          have hnum := (Q.mk_eq_zero_iff (RawRat.ofInt ((m + 1 : Nat) : Int))).mp hz
          dsimp [RawRat.ofInt] at hnum
          omega
        change (((k + 1 + 1 : Nat) : Int) : Q) *
            (((-1 / (4 * (sigma * sigma))) * powQ (-1 / (4 * (sigma * sigma))) m) /
              ((((m + 1) * factNat m : Nat) : Int) : Q)) - 0 * 0 =
          (-1 / (2 * (sigma * sigma))) *
            (powQ (-1 / (4 * (sigma * sigma))) m / (((factNat m : Nat) : Int) : Q)) - 0 * 0
        rw [hcast1, hcast2, Q.zero_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.neg_zero, Q.add_zero, Q.add_zero]
        generalize powQ (-1 / (4 * (sigma * sigma))) m = PW
        have f4 : (4 : Q) = 2 * 2 := rfl
        simp only [f4, Q.div_def, Q.inv_mul_rev]
        have hperm : 2 * (((m + 1 : Nat) : Int) : Q) *
            ((-1 * ((sigma⁻¹ * sigma⁻¹) * (2⁻¹ * 2⁻¹)) * PW) *
              ((((factNat m : Nat) : Int) : Q)⁻¹ * (((m + 1 : Nat) : Int) : Q)⁻¹)) =
            (2 * 2⁻¹) * ((((m + 1 : Nat) : Int) : Q) * (((m + 1 : Nat) : Int) : Q)⁻¹) *
              ((-1 * ((sigma⁻¹ * sigma⁻¹) * 2⁻¹)) * (PW * (((factNat m : Nat) : Int) : Q)⁻¹)) := by
          generalize (((m + 1 : Nat) : Int) : Q)⁻¹ = M1i
          generalize (((m + 1 : Nat) : Int) : Q) = M1
          generalize (((factNat m : Nat) : Int) : Q)⁻¹ = FMi
          generalize sigma⁻¹ = Si
          generalize (2 : Q)⁻¹ = T2i
          rat_ring
        rw [hperm, Q.mul_inv_cancel 2 (by decide), Q.mul_inv_cancel _ hm_ne]
        rat_ring
      · rat_ring
    · have hk2 : (k + 1 + 1) % 2 ≠ 0 := by omega
      rw [if_neg hk2, if_neg hk, gmul_zero, gmul_zero]

/-- Concrete inhabited Gaussian-at-rest theorem (`OWE-3015`, `OWE-3018`):
On `seriesDiffAlg` (`SeriesQi`), `gaussSeries sigma` has constant term `1` (`a(0) = 1`), satisfies
`H = 0` and `C = 0` at `φ = 0, V = 0`, yet its Schrödinger residual at `x = 0` (`n = 0`) equals
`−ħ² / (4 m σ²) ≠ 0` whenever `m ≠ 0, hbar ≠ 0, sigma ≠ 0`, so `S[a] ≠ 0`. -/
theorem series_gaussian_rest_origin_ratio {m hbar sigma : Q}
    (hm : m ≠ 0) (hh : hbar ≠ 0) (hs : sigma ≠ 0) :
    gaussSeries sigma 0 = gone ∧
    seriesDiffAlg.hjRes m seriesDiffAlg.zero seriesDiffAlg.zero = seriesDiffAlg.zero ∧
    seriesDiffAlg.contRes m (gaussSeries sigma) seriesDiffAlg.zero = seriesDiffAlg.zero ∧
    seriesDiffAlg.schrodRes m hbar seriesDiffAlg.zero (gaussSeries sigma) 0 =
      qReal (-(hbar * hbar) / (4 * m * (sigma * sigma))) ∧
    seriesDiffAlg.schrodRes m hbar seriesDiffAlg.zero (gaussSeries sigma) ≠ seriesDiffAlg.zero := by
  have hgen := QiDiffAlg.gaussian_rest_residual_general seriesDiffAlg m hbar sigma
    sx (gaussSeries sigma) rfl sderiv_sx rfl (gaussSeries_deriv sigma)
  have ha0 : gaussSeries sigma 0 = gone := by
    unfold gaussSeries powQ factNat
    dsimp [qReal, gone]
    apply gaussian_ext
    · exact Q.div_one 1
    · rfl
  have hval0 : seriesDiffAlg.schrodRes m hbar seriesDiffAlg.zero (gaussSeries sigma) 0 =
      qReal (-(hbar * hbar) / (4 * m * (sigma * sigma))) := by
    rw [hgen.2.2]
    let coef := seriesDiffAlg.sub
      (seriesDiffAlg.smul (qReal ((hbar * hbar) / (8 * m * (sigma * sigma * sigma * sigma))))
        (seriesDiffAlg.mul sx sx))
      (seriesDiffAlg.ofQi (qReal ((hbar * hbar) / (4 * m * (sigma * sigma)))))
    change smulS coef (gaussSeries sigma) 0 = _
    unfold smulS
    simp only [sumG, gzero_add, ite_true]
    rw [ha0, gmul_one]
    change gadd (smulS (sofQi _) (smulS sx sx) 0) (gneg (sofQi _ 0)) = _
    rw [smulS_ofQi, smulS_sx]
    dsimp only [seriesDiffAlg, sofQi]
    rw [gmul_zero, gzero_add, if_pos rfl]
    apply gaussian_ext <;> simp only [seriesDiffAlg, sofQi, gneg, qReal, Q.neg_div, ite_true] <;> rat_ring
  refine ⟨ha0, hgen.1, hgen.2.1, hval0, ?_⟩
  intro hzero
  have h0 := congrFun hzero 0
  rw [hval0] at h0
  have hre := congrArg GaussianRat.re h0
  dsimp [qReal, szero, gzero] at hre
  have hnum_ne : -(hbar * hbar) ≠ 0 := by
    intro hz
    have hh2 : hbar * hbar = 0 := by
      have := congrArg Neg.neg hz
      simpa [Q.neg_neg, Q.neg_zero] using this
    rcases Q.mul_eq_zero.mp hh2 with h1 | h2
    · exact hh h1
    · exact hh h2
  have hden_ne : 4 * m * (sigma * sigma) ≠ 0 := by
    intro hz
    rcases Q.mul_eq_zero.mp hz with h4m | hss
    · rcases Q.mul_eq_zero.mp h4m with h4 | hm0
      · exact (by decide : (4 : Q) ≠ 0) h4
      · exact hm hm0
    · rcases Q.mul_eq_zero.mp hss with hs1 | hs2
      · exact hs hs1
      · exact hs hs2
  rw [Q.div_def] at hre
  rcases Q.mul_eq_zero.mp hre with hn | hd_inv
  · exact hnum_ne hn
  · have := Q.mul_inv_cancel _ hden_ne
    rw [hd_inv, Q.mul_zero] at this
    exact (by decide : (1 : Q) ≠ 0) this.symm

/-! ## Finite integer Dirichlet second-difference step -/

def localDirichlet (a_prev a_curr a_next : Int) : Int :=
  (a_next - a_curr) * (a_next - a_curr) + (a_curr - a_prev) * (a_curr - a_prev)

def discreteLap (a_prev a_curr a_next : Int) : Int :=
  a_next + a_prev - 2 * a_curr

theorem finite_dirichlet_step (a_prev a_curr a_next e : Int) :
    localDirichlet a_prev (a_curr + e) a_next - localDirichlet a_prev a_curr a_next =
      -2 * e * discreteLap a_prev a_curr a_next + 2 * (e * e) := by
  unfold localDirichlet discreteLap
  have h2a : 2 * a_curr = a_curr + a_curr := Int.two_mul _
  have h2e : -2 * e = -(e + e) := by omega
  have h2ee : 2 * (e * e) = e * e + e * e := Int.two_mul _
  rw [h2a, h2e, h2ee]
  int_ring

theorem finite_dirichlet_first_order_zero_iff (a_prev a_curr a_next : Int) :
    (∀ e : Int, -2 * e * discreteLap a_prev a_curr a_next = 0) ↔
      discreteLap a_prev a_curr a_next = 0 := by
  constructor
  · intro h
    have h1 := h 1
    omega
  · intro h e
    rw [h]; omega

end PhaseKernels.ClassicalBranchResidual
