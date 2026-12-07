import WitnessedDifference.FiniteHermitianization

/-!
# A one-component nearest-neighbour walk cannot mix

DER-12602 (Milestone 6, sub-derivation 4). Declared architecture: amplitudes in the
Gaussian rationals `ℚ(i)` (`GaussianRat`), sites `ℤ` read modulo `p` through `p`-periodic
data, and the translation-invariant update

  `(U f)(x) = a f(x - 1) + b f(x) + c f(x + 1)`,

with adjoint `(U† g)(y) = ā g(y + 1) + b̄ g(y) + c̄ g(y - 1)`.

* Finite propagation, any coefficients: `Uⁿ f` at `x` reads `f` only at `x + j`, `|j| ≤ n`
  (`light_cone`); `U` keeps `p`-periodic data periodic (`walk_periodic`, `iter_periodic`), so
  on `ℤ/p` the cone wraps round.
* No mixing: if `U†U` fixes the point mass at `0` on `ℤ/p` with `p ≥ 5`, then `c̄ a = 0` and
  `b̄ a + c̄ b = 0` (`unitary_coefficients`), hence at most one of `a, b, c` is nonzero
  (`at_most_one_term`, `no_mixing`): `U` is a phase times a shift or the stay map, with
  `|coefficient|² = 1`.
* Such a walk moves every amplitude at one fixed speed: with `b = c = 0`,
  `Uⁿ f (x) = aⁿ f (x - n)` (`pure_shift_iter`).

So nontrivial mixing on this carrier needs more components or a different declared
architecture. Nothing here links the cone `|j| ≤ n` to the Lorentzian interval of OWE-10600.
-/

namespace WitnessedDifference.ScalarWalkNoMixing

open WitnessedDifference.FiniteHermitianization

abbrev G := GaussianRat

def walk (a b c : G) (f : Int → G) (x : Int) : G :=
  gadd (gadd (gmul a (f (x - 1))) (gmul b (f x))) (gmul c (f (x + 1)))

def adjWalk (a b c : G) (g : Int → G) (y : Int) : G :=
  gadd (gadd (gmul (gconj a) (g (y + 1))) (gmul (gconj b) (g y))) (gmul (gconj c) (g (y - 1)))

/-- `n` steps of the walk. -/
def iter (a b c : G) : Nat → (Int → G) → (Int → G)
  | 0, f => f
  | n + 1, f => walk a b c (iter a b c n f)

/-! ## Finite propagation -/

theorem light_cone (a b c : G) (n : Nat) :
    ∀ (f g : Int → G) (x : Int),
      (∀ j : Int, -(n : Int) ≤ j → j ≤ n → f (x + j) = g (x + j)) →
      iter a b c n f x = iter a b c n g x := by
  induction n with
  | zero =>
    intro f g x h
    have := h 0 (by omega) (by omega)
    simpa [iter] using this
  | succ n ih =>
    intro f g x h
    have shift : ∀ d : Int, -1 ≤ d → d ≤ 1 → iter a b c n f (x + d) = iter a b c n g (x + d) := by
      intro d hd1 hd2
      apply ih
      intro j hj1 hj2
      have e : x + d + j = x + (d + j) := by omega
      rw [e]
      exact h (d + j) (by omega) (by omega)
    have h1 := shift (-1) (by omega) (by omega)
    have h0 := shift 0 (by omega) (by omega)
    have h2 := shift 1 (by omega) (by omega)
    have e1 : x + -1 = x - 1 := by omega
    have e0 : x + 0 = x := by omega
    rw [e1] at h1
    rw [e0] at h0
    simp only [iter, walk]
    rw [h1, h0, h2]

theorem walk_periodic (a b c : G) (p : Int) (f : Int → G) (hf : ∀ x, f (x + p) = f x) :
    ∀ x, walk a b c f (x + p) = walk a b c f x := by
  intro x
  simp only [walk]
  have e1 : x + p - 1 = (x - 1) + p := by omega
  have e2 : x + p + 1 = (x + 1) + p := by omega
  rw [e1, e2, hf, hf, hf]

theorem iter_periodic (a b c : G) (p : Int) (n : Nat) (f : Int → G)
    (hf : ∀ x, f (x + p) = f x) : ∀ x, iter a b c n f (x + p) = iter a b c n f x := by
  induction n with
  | zero => exact hf
  | succ n ih => exact walk_periodic a b c p _ ih

/-! ## No mixing on `ℤ/p`, `p ≥ 5` -/

/-- The point mass at the residue `0`, as `p`-periodic data. -/
def delta (p : Int) (y : Int) : G := if y % p = 0 then gone else gzero

theorem delta_periodic (p y : Int) : delta p (y + p) = delta p y := by
  simp only [delta, Int.add_emod_right]

theorem emod_ne_zero_of_pos {p k : Int} (hk : 0 < k) (hkp : k < p) : k % p ≠ 0 := by
  rw [Int.emod_eq_of_lt (by omega) hkp]
  omega

theorem emod_ne_zero_of_neg {p k : Int} (hk : 0 < k) (hkp : k < p) : (-k) % p ≠ 0 := by
  intro h
  have hd : p ∣ -k := Int.dvd_of_emod_eq_zero h
  have hd' : p ∣ k := (Int.dvd_neg).mp hd
  exact emod_ne_zero_of_pos hk hkp (Int.emod_eq_zero_of_dvd hd')

theorem delta_zero (p : Int) : delta p 0 = gone := by
  simp [delta]

theorem delta_pos {p k : Int} (hk : 0 < k) (hkp : k < p) : delta p k = gzero := by
  simp only [delta, if_neg (emod_ne_zero_of_pos hk hkp)]

theorem delta_neg {p k : Int} (hk : 0 < k) (hkp : k < p) : delta p (-k) = gzero := by
  simp only [delta, if_neg (emod_ne_zero_of_neg hk hkp)]

theorem gmul_gzero (z : G) : gmul z gzero = gzero := by
  apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring

theorem gmul_gone (z : G) : gmul z gone = z := gmul_one z

theorem gadd_gzero (z : G) : gadd z gzero = z := by
  apply gaussian_ext <;> simp only [gadd, gzero] <;> rat_ring

theorem gzero_gadd (z : G) : gadd gzero z = z := by
  apply gaussian_ext <;> simp only [gadd, gzero] <;> rat_ring

/-- The walk applied to the point mass, near the origin. -/
theorem walk_delta {a b c : G} {p : Int} (hp : 5 ≤ p) :
    walk a b c (delta p) 3 = gzero ∧ walk a b c (delta p) 2 = gzero ∧
    walk a b c (delta p) 1 = a ∧ walk a b c (delta p) 0 = b ∧
    walk a b c (delta p) (-1) = c ∧ walk a b c (delta p) (-2) = gzero := by
  have d1 : delta p 1 = gzero := delta_pos (by omega) (by omega)
  have d2 : delta p 2 = gzero := delta_pos (by omega) (by omega)
  have d3 : delta p 3 = gzero := delta_pos (by omega) (by omega)
  have d4 : delta p 4 = gzero := delta_pos (by omega) (by omega)
  have m1 : delta p (-1) = gzero := delta_neg (k := 1) (by omega) (by omega)
  have m2 : delta p (-2) = gzero := delta_neg (k := 2) (by omega) (by omega)
  have m3 : delta p (-3) = gzero := delta_neg (k := 3) (by omega) (by omega)
  have d0 := delta_zero p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [walk, show (3 : Int) - 1 = 2 by decide, show (3 : Int) + 1 = 4 by decide,
      show (2 : Int) - 1 = 1 by decide, show (2 : Int) + 1 = 3 by decide,
      show (1 : Int) - 1 = 0 by decide, show (1 : Int) + 1 = 2 by decide,
      show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide,
      show (-1 : Int) - 1 = -2 by decide, show (-1 : Int) + 1 = 0 by decide,
      show (-2 : Int) - 1 = -3 by decide, show (-2 : Int) + 1 = -1 by decide,
      d0, d1, d2, d3, d4, m1, m2, m3, gmul_gzero, gmul_gone, gadd_gzero, gzero_gadd]

/-- Unitarity on the point mass reads off two coefficient identities. -/
theorem unitary_coefficients {a b c : G} {p : Int} (hp : 5 ≤ p)
    (hU : ∀ y, adjWalk a b c (walk a b c (delta p)) y = delta p y) :
    gmul (gconj c) a = gzero ∧ gadd (gmul (gconj b) a) (gmul (gconj c) b) = gzero := by
  obtain ⟨w3, w2, w1, w0, wm1, _⟩ := walk_delta (a := a) (b := b) (c := c) hp
  have h2 := hU 2
  have h1 := hU 1
  rw [delta_pos (by omega) (by omega)] at h2 h1
  simp only [adjWalk, show (2 : Int) + 1 = 3 by decide, show (2 : Int) - 1 = 1 by decide,
    show (1 : Int) + 1 = 2 by decide, show (1 : Int) - 1 = 0 by decide,
    w3, w2, w1, w0, gmul_gzero, gzero_gadd] at h2 h1
  exact ⟨h2, h1⟩

theorem gnorm_conj (z : G) : gnorm (gconj z) = gnorm z := by
  simp only [gnorm, gconj]
  rat_ring

theorem gmul_eq_zero {z w : G} (h : gmul z w = gzero) : z = gzero ∨ w = gzero := by
  have hn : gnorm z * gnorm w = 0 := by
    rw [← gnorm_mul, h]
    rfl
  rcases Q.mul_eq_zero.mp hn with hz | hw
  · exact Or.inl ((gnorm_eq_zero_iff z).mp hz)
  · exact Or.inr ((gnorm_eq_zero_iff w).mp hw)

theorem gconj_eq_zero {z : G} (h : gconj z = gzero) : z = gzero := by
  have : gnorm z = 0 := by rw [← gnorm_conj, h]; rfl
  exact (gnorm_eq_zero_iff z).mp this

/-- The coefficient identities leave at most one nonzero coefficient. -/
theorem at_most_one_term {a b c : G}
    (h2 : gmul (gconj c) a = gzero) (h1 : gadd (gmul (gconj b) a) (gmul (gconj c) b) = gzero) :
    (b = gzero ∧ c = gzero) ∨ (a = gzero ∧ c = gzero) ∨ (a = gzero ∧ b = gzero) := by
  rcases gmul_eq_zero h2 with hc | ha
  · have hc' := gconj_eq_zero hc
    subst hc'
    have h1' : gmul (gconj b) a = gzero := by
      have e : gmul (gconj gzero) b = gzero := by
        apply gaussian_ext <;> simp only [gmul, gconj, gzero] <;> rat_ring
      rw [e, gadd_gzero] at h1
      exact h1
    rcases gmul_eq_zero h1' with hb | ha
    · exact Or.inl ⟨gconj_eq_zero hb, rfl⟩
    · exact Or.inr (Or.inl ⟨ha, rfl⟩)
  · subst ha
    have h1' : gmul (gconj c) b = gzero := by
      rw [gmul_gzero, gzero_gadd] at h1
      exact h1
    rcases gmul_eq_zero h1' with hc | hb
    · exact Or.inr (Or.inl ⟨rfl, gconj_eq_zero hc⟩)
    · exact Or.inr (Or.inr ⟨rfl, hb⟩)

/-- No mixing: a one-component translation-invariant nearest-neighbour walk on `ℤ/p`,
`p ≥ 5`, that is unitary on the point mass is a single shift, stay or shift back. -/
theorem no_mixing {a b c : G} {p : Int} (hp : 5 ≤ p)
    (hU : ∀ y, adjWalk a b c (walk a b c (delta p)) y = delta p y) :
    (b = gzero ∧ c = gzero) ∨ (a = gzero ∧ c = gzero) ∨ (a = gzero ∧ b = gzero) := by
  obtain ⟨h2, h1⟩ := unitary_coefficients hp hU
  exact at_most_one_term h2 h1

/-- The surviving coefficient has `|coefficient|² = 1`. -/
theorem surviving_norm {a b c : G} {p : Int} (hp : 5 ≤ p)
    (hU : ∀ y, adjWalk a b c (walk a b c (delta p)) y = delta p y) :
    (gnorm a + gnorm b) + gnorm c = 1 := by
  obtain ⟨w3, w2, w1, w0, wm1, wm2⟩ := walk_delta (a := a) (b := b) (c := c) hp
  have h0 := hU 0
  rw [delta_zero] at h0
  simp only [adjWalk, show (0 : Int) + 1 = 1 by decide, show (0 : Int) - 1 = -1 by decide,
    w1, w0, wm1] at h0
  have hre := congrArg GaussianRat.re h0
  simp only [gadd, gmul, gconj, gone] at hre
  simp only [gnorm]
  rw [← hre]
  rat_ring

/-! ## One speed -/

def gpow (a : G) : Nat → G
  | 0 => gone
  | n + 1 => gmul a (gpow a n)

theorem pure_shift_iter (a : G) (n : Nat) :
    ∀ (f : Int → G) (x : Int), iter a gzero gzero n f x = gmul (gpow a n) (f (x - n)) := by
  induction n with
  | zero =>
    intro f x
    simp only [iter, gpow, show x - ((0 : Nat) : Int) = x by omega]
    apply gaussian_ext <;> simp only [gmul, gone] <;> rat_ring
  | succ n ih =>
    intro f x
    simp only [iter, walk, ih]
    have e : x - 1 - (n : Int) = x - ((n + 1 : Nat) : Int) := by omega
    rw [e]
    apply gaussian_ext <;> simp only [gadd, gmul, gzero, gpow] <;> rat_ring

#print axioms light_cone
#print axioms iter_periodic
#print axioms unitary_coefficients
#print axioms at_most_one_term
#print axioms no_mixing
#print axioms surviving_norm
#print axioms pure_shift_iter

end WitnessedDifference.ScalarWalkNoMixing
