import WitnessedDifference.ScalarWalkNoMixing

/-! OWE-10601. Conditional experiments for identifying a scalar walk.
The allowed actions, preparations, and observations are explicit inputs. -/

namespace WitnessedDifference.ScalarWalkIdentification

open WitnessedDifference.FiniteHermitianization WitnessedDifference.ScalarWalkNoMixing

/-- Apply the listed interventions or time steps from left to right. -/
def run {A S : Type} (act : A → S → S) : List A → S → S
  | [], s => s
  | a :: rest, s => run act rest (act a s)

/-- An embedding that commutes with every allowed action commutes with every experiment. -/
theorem run_embed {A S T : Type} (act : A → S → S) (act' : A → T → T) (j : S → T)
    (commutes : ∀ a s, act' a (j s) = j (act a s)) (w : List A) (s : S) :
    run act' w (j s) = j (run act w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [run, commutes, ih]

def prepare {I : Type} (f : I → G) (i : I) : G × G := (f i, gzero)

def doubleAction {A I : Type} (act : A → (I → G) → I → G) (a : A)
    (v : I → G × G) (i : I) : G × G :=
  (act a (fun x => (v x).1) i, act a (fun x => (v x).2) i)

/-- The scalar and doubled models have identical site masses after every allowed word.
    This allows all scalar preparations, zero-preserving actions lifted diagonally and
    inspections of summed site mass after any prefix. -/
theorem spectator_mass {A I : Type} (act : A → (I → G) → I → G)
    (fixedZero : ∀ a i, act a (fun _ => gzero) i = gzero)
    (w : List A) (f : I → G) (i : I) :
    let v := run (doubleAction act) w (prepare f) i
    gnorm v.1 + gnorm v.2 = gnorm (run act w f i) := by
  have commutes : ∀ a s, doubleAction act a (prepare s) = prepare (act a s) := by
    intro a s
    funext x
    simp [doubleAction, prepare, fixedZero]
  rw [run_embed act (doubleAction act) prepare commutes]
  change gnorm _ + gnorm gzero = _
  rw [(gnorm_eq_zero_iff gzero).2 rfl, Q.add_zero]
  rfl

/-- No observer of the complete response table can return the raw ranks 1 and 2
    correctly for these two experiments. A minimal-realization target is a different claim. -/
theorem rank_not_identifiable {A I : Type} (act : A → (I → G) → I → G)
    (fixedZero : ∀ a i, act a (fun _ => gzero) i = gzero) :
    ¬ ∃ rank : ((I → G) → List A → I → Q) → Nat,
      rank (fun f w i => gnorm (run act w f i)) = 1 ∧
      rank (fun f w i => let v := run (doubleAction act) w (prepare f) i
                         gnorm v.1 + gnorm v.2) = 2 := by
  rintro ⟨rank, h₁, h₂⟩
  have same : (fun f w i => let v := run (doubleAction act) w (prepare f) i
                            gnorm v.1 + gnorm v.2) =
              (fun f w i => gnorm (run act w f i)) := by
    funext f w i
    exact spectator_mass act fixedZero w f i
  rw [same, h₁] at h₂
  contradiction

/-- A preparation with an occupied second component falls outside this comparison. -/
theorem hidden_preparation_unreachable {I : Type} (i : I) (f : I → G) :
    prepare f i ≠ (gzero, gone) := by
  intro h
  have hz : gzero = gone := congrArg Prod.snd h
  have : (0 : Q) = 1 := congrArg GaussianRat.re hz
  exact (by decide +kernel : (0 : Q) ≠ 1) this

/-- The sum over indices 0,...,n−1 in that order. -/
private def prefixSum {R : Type} (zero : R) (add : R → R → R) (f : Nat → R) : Nat → R
  | 0 => zero
  | n + 1 => add (prefixSum zero add f n) (f n)

private theorem prefix_single {R : Type} (z : R) (add : R → R → R)
    (left : ∀ x, add z x = x) (right : ∀ x, add x z = x)
    (f : Nat → R) (vanish : ∀ i, 0 < i → f i = z) (n : Nat) :
    prefixSum z add f (n+1) = f 0 := by
  induction n with
  | zero => exact left _
  | succ n ih => rw [prefixSum, ih, vanish (n+1) (Nat.zero_lt_succ _), right]

/-- Coordinates of a translated finite tap family supported on [0,d]. -/
def tap {R : Type} (z : R) (coeff : Nat → R) (d i : Nat) : R :=
  if i ≤ d then coeff i else z

/-- Inner product of the tap column and its cyclic translate at lag k. The sum
    ranges over one entire period. -/
def shiftGram {R : Type} (z : R) (add mul : R → R → R) (star : R → R)
    (coeff : Nat → R) (d p k : Nat) : R :=
  prefixSum z add (fun i => mul (star (tap z coeff d i)) (tap z coeff d ((i+k)%p))) p

/-- At the extreme lag d the full periodic inner product reduces to one product.
    No division, positivity, symmetry of addition or ambient-field choice is used. -/
theorem extreme_entry {R : Type} (z : R) (add mul : R → R → R) (star : R → R)
    (left : ∀ x, add z x = x) (right : ∀ x, add x z = x)
    (leftZero : ∀ x, mul z x = z) (rightZero : ∀ x, mul x z = z)
    (starZero : star z = z) (coeff : Nat → R) (d p : Nat) (gap : 2*d < p) :
    shiftGram z add mul star coeff d p d = mul (star (coeff 0)) (coeff d) := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ gap)
  | succ n =>
    unfold shiftGram
    rw [prefix_single z add left right]
    · simp [tap, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left d (by decide)) gap)]
    · intro i hi
      if inner : i ≤ d then
        have wrap := Nat.lt_of_le_of_lt (Nat.add_le_add_right inner d) ((Nat.two_mul d) ▸ gap)
        rw [Nat.mod_eq_of_lt wrap]
        simp [tap, Nat.not_le_of_lt (Nat.lt_add_of_pos_left hi : d < i+d), rightZero]
      else
        simp [tap, inner, starZero, leftZero]

/-- Unitary cyclic shifts have orthogonal distinct columns. Two nonzero extreme
    taps therefore force d = 0 whenever the support span has no cyclic alias. -/
theorem support_span_zero {R : Type} (z : R) (add mul : R → R → R) (star : R → R)
    (left : ∀ x, add z x = x) (right : ∀ x, add x z = x)
    (leftZero : ∀ x, mul z x = z) (rightZero : ∀ x, mul x z = z)
    (starZero : star z = z) (reflectsZero : ∀ x, star x = z → x = z)
    (noZeroDiv : ∀ x y, mul x y = z → x = z ∨ y = z)
    (coeff : Nat → R) (d p : Nat) (gap : 2*d < p)
    (first : coeff 0 ≠ z) (last : coeff d ≠ z)
    (orthogonal : ∀ k, 0 < k → k < p → shiftGram z add mul star coeff d p k = z) :
    d = 0 := by
  if hd : d = 0 then exact hd
  else
    have h := orthogonal d (Nat.pos_of_ne_zero hd)
      (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left d (by decide)) gap)
    rw [extreme_entry z add mul star left right leftZero rightZero starZero coeff d p gap] at h
    rcases noZeroDiv _ _ h with a | b
    · exact False.elim (first (reflectsZero _ a))
    · exact False.elim (last b)

/-- Application to the repository's Gaussian rationals. A translated support
    from a radius-r stencil has span d≤2r, so p>4r suffices. -/
theorem gaussian_radius_span_zero (coeff : Nat → G) (d r p : Nat)
    (radius : d ≤ 2*r) (separated : 4*r < p) (first : coeff 0 ≠ gzero)
    (last : coeff d ≠ gzero)
    (orthogonal : ∀ k, 0 < k → k < p → shiftGram gzero gadd gmul gconj coeff d p k = gzero) :
    d = 0 := by
  have gap : 2*d < p := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 radius)
    (by simpa only [← Nat.mul_assoc] using separated)
  apply support_span_zero gzero gadd gmul gconj gzero_gadd gadd_gzero _ gmul_gzero _ _ _
    coeff d p gap first last orthogonal
  · intro z; apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
  · apply gaussian_ext <;> simp [gconj, gzero, Q.neg_zero]
  · intro x h; exact gconj_eq_zero h
  · intro x y h; exact gmul_eq_zero h

/-- Matrix entry of the translated finite convolution, in row i and column j.
    The displacement is (i−j) modulo p for 0≤i,j<p. -/
def cyclicEntry (coeff : Nat → G) (d p i j : Nat) : G :=
  tap gzero coeff d ((i+(p-j))%p)

/-- Entry (j,k) of U†U obtained by evaluating the convolution on the jth and kth
    basis impulses and summing over all output sites. -/
def adjointProduct (coeff : Nat → G) (d p j k : Nat) : G :=
  prefixSum gzero gadd (fun i => gmul (gconj (cyclicEntry coeff d p i j))
    (cyclicEntry coeff d p i k)) p

private theorem prefix_congr {R : Type} (z : R) (add : R → R → R)
    (f g : Nat → R) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    prefixSum z add f n = prefixSum z add g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum, prefixSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- The normal operator of the actual p-site circulant supplies the Gram entries
    in the Gaussian support theorem. Column p−k shifts the kernel by +k. -/
theorem unitary_circulant_span_zero (coeff : Nat → G) (d r p : Nat)
    (radius : d ≤ 2*r) (separated : 4*r < p) (first : coeff 0 ≠ gzero)
    (last : coeff d ≠ gzero)
    (isometry : ∀ j k, j < p → k < p →
      adjointProduct coeff d p j k = if j = k then gone else gzero) : d = 0 := by
  apply gaussian_radius_span_zero coeff d r p radius separated first last
  intro k pos bound
  have hp := Nat.zero_lt_of_lt bound
  have other := Nat.sub_pos_of_lt bound
  have off := isometry 0 (p-k) hp (Nat.sub_lt hp pos)
  rw [if_neg (Nat.ne_of_lt other)] at off
  calc
    shiftGram gzero gadd gmul gconj coeff d p k = adjointProduct coeff d p 0 (p-k) := by
      apply prefix_congr
      intro i hi
      simp [cyclicEntry, Nat.add_mod_right, Nat.mod_eq_of_lt hi, Nat.sub_sub_self (Nat.le_of_lt bound)]
    _ = gzero := off

def quad (a b c x y : Q) : Q := a*x*x + 2*b*x*y + c*y*y

/-- The quarter turn forces isotropy inside the supplied class of rational
    quadratic forms. Neither conservation nor quarter-turn invariance specifies a scale. -/
theorem quadratic_quarter_turn (a b c : Q)
    (turn : ∀ x y, quad a b c (-y) x = quad a b c x y) :
    a = c ∧ b = 0 := by
  have e := turn 1 0
  have diag : c = a := by simpa [quad, Q.neg_zero, Q.mul_zero, Q.mul_one,
    Q.add_zero, Q.zero_add] using e
  have hz : ((2:Q)+2)*b = 0 := calc
    _ = quad a b c 1 1 - quad a b c (-1) 1 := by unfold quad; rat_ring
    _ = 0 := by rw [turn 1 1]; rat_ring
  rcases Q.mul_eq_zero.mp hz with h | h
  · exact False.elim ((by decide +kernel : (2:Q)+2 ≠ 0) h)
  · exact ⟨diag.symm, h⟩

theorem calibrated_quadratic (a b c : Q)
    (turn : ∀ x y, quad a b c (-y) x = quad a b c x y)
    (unit : quad a b c 1 0 = 1) (x y : Q) :
    quad a b c x y = x*x + y*y := by
  obtain ⟨diag, cross⟩ := quadratic_quarter_turn a b c turn
  have ha : a = 1 := by
    simpa [quad, Q.mul_zero, Q.mul_one, Q.add_zero] using unit
  rw [← diag, ha, cross]
  unfold quad
  rat_ring

/-- Changing the ambient coefficients leaves experiments on the prepared image
    unchanged whenever operations and the readout commute with the inclusion. -/
theorem observed_extension {A S T O : Type} (act : A → S → S) (act' : A → T → T)
    (j : S → T) (read : S → O) (read' : T → O) (w : List A) (s : S)
    (actions : ∀ a x, act' a (j x) = j (act a x)) (observes : ∀ x, read' (j x) = read x) :
    read' (run act' w (j s)) = read (run act w s) := by
  rw [run_embed act act' j actions, observes]

/-- Inclusion of the rational readout carrier into the scalar owner's Gaussian rationals. -/
def realEmbed (x : Q) : G := ⟨x, 0⟩

def rationalWalk (t : Q × Q × Q) (f : Int → Q) (x : Int) : Q :=
  t.1 * f (x-1) + t.2.1 * f x + t.2.2 * f (x+1)

def extendedWalk (t : Q × Q × Q) : (Int → G) → Int → G :=
  walk (realEmbed t.1) (realEmbed t.2.1) (realEmbed t.2.2)

/-- Every rational three-tap intervention preserves the real image, for every
    initial rational preparation. This specializes to periodic preparations. -/
theorem rational_walk_mass (w : List (Q × Q × Q)) (f : Int → Q) (i : Int) :
    gnorm (run extendedWalk w (fun x => realEmbed (f x)) i) =
      run rationalWalk w f i * run rationalWalk w f i := by
  apply observed_extension rationalWalk extendedWalk (fun s x => realEmbed (s x))
    (fun s => s i * s i) (fun s => gnorm (s i)) w f
  · intro t s
    funext x
    simp [extendedWalk, rationalWalk, walk, realEmbed, gmul, gadd, Q.sub_eq_add_neg,
      Q.mul_zero, Q.zero_mul, Q.add_zero, Q.neg_zero]
  · intro s
    simp [realEmbed, gnorm, Q.mul_zero, Q.add_zero]

theorem imaginary_unit_outside_real_image (q : Q) : realEmbed q ≠ gi := by
  intro h
  have : (0 : Q) = 1 := congrArg GaussianRat.im h
  exact (by decide +kernel : (0 : Q) ≠ 1) this

/-- Pointwise pullback of every function of site mass. Summing over sites
    additionally requires a finite permutation or a suitable summation theorem. -/
theorem phase_site_statistic {I O : Type} (phase : G) (unit : gnorm phase = 1)
    (shift : I → I) (f : I → G) (stat : Q → O) (i : I) :
    stat (gnorm (gmul phase (f (shift i)))) = stat (gnorm (f (shift i))) := by
  rw [gnorm_mul, unit, Q.one_mul]

theorem fourth_power_calibration :
    gnorm gone * gnorm gone = gnorm gone ∧
    gnorm (realEmbed 2) * gnorm (realEmbed 2) ≠ gnorm (realEmbed 2) := by
  decide +kernel

/-- Doubling every path length preserves these metric laws and order comparisons.
    An edge of length one changes to length two and therefore distinguishes
    readings only when a length calibration is observable. -/
theorem double_distance {I : Type} (d : I → I → Nat)
    (zero : ∀ x y, d x y = 0 ↔ x = y) (symm : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) :
    (∀ x y, 2 * d x y = 0 ↔ x = y) ∧
    (∀ x y, 2 * d x y = 2 * d y x) ∧
    (∀ x y z, 2 * d x z ≤ 2 * d x y + 2 * d y z) ∧
    (∀ x y u v, 2 * d x y ≤ 2 * d u v ↔ d x y ≤ d u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y; rw [← zero x y, Nat.mul_eq_zero]; simp
  · intro x y; rw [symm x y]
  · intro x y z; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 2 (tri x y z)
  · intro x y u v; exact ⟨fun h => Nat.le_of_mul_le_mul_left h (by decide), Nat.mul_le_mul_left 2⟩

#print axioms run_embed
#print axioms spectator_mass
#print axioms rank_not_identifiable
#print axioms hidden_preparation_unreachable
#print axioms extreme_entry
#print axioms support_span_zero
#print axioms gaussian_radius_span_zero
#print axioms unitary_circulant_span_zero
#print axioms quadratic_quarter_turn
#print axioms calibrated_quadratic
#print axioms phase_site_statistic
#print axioms fourth_power_calibration
#print axioms observed_extension
#print axioms rational_walk_mass
#print axioms imaginary_unit_outside_real_image
#print axioms double_distance

end WitnessedDifference.ScalarWalkIdentification
