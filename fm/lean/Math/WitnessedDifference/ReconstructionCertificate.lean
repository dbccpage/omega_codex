import WitnessedDifference.FiniteHermitianization

/-!
DER-9163: soundness of a finite rational reconstruction certificate.
The input is a finite receipt table, companion coefficients, and a checked
left-inverse witness for its leading metric. All acceptance tests are finite
entry equalities. No rank algorithm, certificate producer, positivity test,
physical operation, or continuation of unobserved receipts is assumed proved.
Nat-indexed arrays below are used only inside their explicitly bounded domains;
the Rust boundary additionally checks every dynamic array shape.
-/
namespace WitnessedDifference.ReconstructionCertificate
open FiniteHermitianization
abbrev Scalar := FiniteHermitianization.Q
abbrev Vec := Nat → Scalar
abbrev Mat := Nat → Nat → Scalar

def sum : Nat → Vec → Scalar
  | 0, _ => 0
  | n+1, f => sum n f + f n

theorem sum_congr (n : Nat) (f g : Vec) (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih, Q.add_zero]

theorem sum_add (n : Nat) (f g : Vec) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => exact (Q.add_zero 0).symm
  | succ n ih => simp only [sum, ih]; rat_ring

theorem sum_mul (n : Nat) (f : Vec) (a : Scalar) :
    sum n (fun i => f i * a) = sum n f * a := by
  induction n with
  | zero => exact (Q.zero_mul a).symm
  | succ n ih => simp only [sum, ih, Q.add_mul]

theorem mul_sum (n : Nat) (a : Scalar) (f : Vec) :
    sum n (fun i => a * f i) = a * sum n f := by
  simpa only [Q.mul_comm] using sum_mul n f a

theorem sum_swap (n k : Nat) (f : Mat) :
    sum n (fun i => sum k (f i)) = sum k (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => exact (sum_zero k).symm
  | succ n ih => simp only [sum, ih, sum_add]

theorem sum_delta (n i : Nat) (f : Vec) (hi : i < n) :
    sum n (fun j => if j = i then f j else 0) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = i
    · subst i
      have hz : sum n (fun j => if j = n then f j else 0) = 0 := by
        calc
          _ = sum n (fun _ => 0) := by
            apply sum_congr; intro j hj
            simp only [if_neg (show j ≠ n by omega)]
          _ = 0 := sum_zero n
      simp only [sum, hz, ↓reduceIte, Q.zero_add]
    · simp only [sum, if_neg he, Q.add_zero]
      exact ih (by omega)

def basis (i : Nat) : Vec := fun j => if j = i then 1 else 0
def ident : Mat := fun i j => if i = j then 1 else 0
def transpose (a : Mat) : Mat := fun i j => a j i
def dot (r : Nat) (x y : Vec) : Scalar := sum r (fun i => x i * y i)
def mv (r : Nat) (a : Mat) (x : Vec) : Vec := fun i => dot r (a i) x
def mm (r : Nat) (a b : Mat) : Mat := fun i j => sum r (fun k => a i k * b k j)
def form (r : Nat) (h : Mat) (x y : Vec) : Scalar := dot r x (mv r h y)

theorem dot_congr (r : Nat) (x y z : Vec) (h : ∀ i, i < r → y i = z i) :
    dot r x y = dot r x z :=
  sum_congr r _ _ (fun i hi => congrArg (fun t => x i * t) (h i hi))

theorem dot_basis (r i : Nat) (x : Vec) (hi : i < r) : dot r (basis i) x = x i := by
  unfold dot basis
  calc
    _ = sum r (fun j => if j = i then x j else 0) := by
      apply sum_congr; intro j _; split <;> simp_all only [Q.one_mul, Q.zero_mul]
    _ = x i := sum_delta r i x hi

theorem mv_ident (r : Nat) (x : Vec) (i : Nat) (hi : i < r) :
    mv r ident x i = x i := by
  change sum r (fun j => (if i = j then 1 else 0) * x j) = x i
  simpa only [dot, basis, eq_comm] using dot_basis r i x hi

theorem mv_add (r : Nat) (a : Mat) (x y : Vec) (i : Nat) :
    mv r a (fun j => x j + y j) i = mv r a x i + mv r a y i := by
  simp only [mv, dot, Q.mul_add, sum_add]

theorem mv_smul (r : Nat) (a : Mat) (s : Scalar) (x : Vec) (i : Nat) :
    mv r a (fun j => s * x j) i = s * mv r a x i := by
  simp only [mv, dot, Q.mul_left_comm, mul_sum]

theorem mv_mm (r : Nat) (a b : Mat) (x : Vec) (i : Nat) :
    mv r (mm r a b) x i = mv r a (mv r b x) i := by
  simp only [mv, dot, mm, ← sum_mul, ← mul_sum, Q.mul_assoc]
  exact sum_swap r r (fun j k => a i k * (b k j * x j))

theorem dot_transpose (r : Nat) (a : Mat) (x y : Vec) :
    dot r (mv r a x) y = dot r x (mv r (transpose a) y) := by
  simp only [dot, mv, transpose, ← sum_mul, ← mul_sum]
  rw [sum_swap]
  apply sum_congr; intro i _
  apply sum_congr; intro j _
  rat_ring

theorem form_symm (r : Nat) (h : Mat)
    (hs : ∀ i j, i < r → j < r → h i j = h j i) (x y : Vec) :
    form r h x y = form r h y x := by
  simp only [form, dot, mv, ← mul_sum]
  rw [sum_swap]
  apply sum_congr; intro i hi
  apply sum_congr; intro j hj
  rw [hs j i hj hi]
  rat_ring

theorem form_isometry (r : Nat) (h t : Mat)
    (he : ∀ i j, i < r → j < r → mm r (transpose t) (mm r h t) i j = h i j)
    (x y : Vec) : form r h (mv r t x) (mv r t y) = form r h x y := by
  unfold form
  rw [dot_transpose]
  apply dot_congr
  intro i hi
  rw [← mv_mm]
  have hm : mv r (mm r (transpose t) (mm r h t)) y i =
      mv r (mm r (transpose t) h) (mv r t y) i := by
    rw [mv_mm, mv_mm]
    apply dot_congr
    intro j _
    exact mv_mm r h t y j
  rw [← hm]
  apply sum_congr
  intro j hj
  rw [he i j hi hj]

theorem form_nondegenerate (r : Nat) (h k : Mat)
    (hs : ∀ i j, i < r → j < r → h i j = h j i)
    (hk : ∀ i j, i < r → j < r → mm r k h i j = ident i j)
    (x : Vec) (hx : ∀ y, form r h x y = 0) : ∀ i, i < r → x i = 0 := by
  have hz : ∀ j, j < r → mv r h x j = 0 := by
    intro j hj
    have hh := hx (basis j)
    rw [form_symm r h hs, form, dot_basis r j _ hj] at hh
    exact hh
  intro i hi
  calc
    x i = mv r ident x i := (mv_ident r x i hi).symm
    _ = mv r (mm r k h) x i := by
      apply sum_congr; intro j hj; rw [hk i j hi hj]
    _ = mv r k (mv r h x) i := mv_mm r k h x i
    _ = 0 := by
      calc
        _ = sum r (fun _ => 0) := by
          apply sum_congr; intro j hj; rw [hz j hj, Q.mul_zero]
        _ = 0 := sum_zero r

def companion (r : Nat) (p : Vec) : Mat := fun i j =>
  if j+1 = r then p i else if i = j+1 then 1 else 0
def orbit (r : Nat) (t : Mat) : Nat → Vec
  | 0 => basis 0
  | n+1 => mv r t (orbit r t n)

/-- Every conjunct is a finite entry test. Inverse entries are auxiliary
certificate data, independently verified; nonsingularity is not an axiom. -/
def Accepted (m r : Nat) (g k : Mat) (p : Vec) : Prop :=
  0 < r ∧ r ≤ m ∧
  (∀ i j : Fin (m+1), g i j = g j i) ∧
  (∀ i j : Fin r, mm r k g i j = ident i j) ∧
  (∀ i j : Fin r, mm r (transpose (companion r p)) (mm r g (companion r p)) i j = g i j) ∧
  (∀ i j : Fin r, orbit r (companion r p) i j = basis i j) ∧
  (∀ i j : Fin (m+1), form r g (orbit r (companion r p) i)
      (orbit r (companion r p) j) = g i j)

instance (m r : Nat) (g k : Mat) (p : Vec) : Decidable (Accepted m r g k p) := by
  unfold Accepted; infer_instance

def check (m r : Nat) (g k : Mat) (p : Vec) : Bool := decide (Accepted m r g k p)

theorem check_iff (m r : Nat) (g k : Mat) (p : Vec) :
    check m r g k p = true ↔ Accepted m r g k p := by simp only [check, decide_eq_true_eq]

structure Realization (m r : Nat) (g : Mat) (p : Vec) : Prop where
  symmetric : ∀ x y, form r g x y = form r g y x
  nondegenerate : ∀ x, (∀ y, form r g x y = 0) → ∀ i, i < r → x i = 0
  additive : ∀ x y i, mv r (companion r p) (fun j => x j + y j) i =
    mv r (companion r p) x i + mv r (companion r p) y i
  homogeneous : ∀ s x i, mv r (companion r p) (fun j => s * x j) i =
    s * mv r (companion r p) x i
  isometric : ∀ x y, form r g (mv r (companion r p) x) (mv r (companion r p) y) = form r g x y
  reproduces : ∀ i j : Fin (m+1), form r g (orbit r (companion r p) i)
    (orbit r (companion r p) j) = g i j
  spans : ∀ (x : Vec) j, j < r → sum r (fun i => x i * orbit r (companion r p) i j) = x j

theorem certificate_sound (m r : Nat) (g k : Mat) (p : Vec)
    (hc : check m r g k p = true) : Realization m r g p := by
  obtain ⟨_, hr, hs, hk, ht, hb, hg⟩ := (check_iff m r g k p).mp hc
  have symm : ∀ i j, i < r → j < r → g i j = g j i := by
    intro i j hi hj
    exact hs ⟨i, by omega⟩ ⟨j, by omega⟩
  refine ⟨form_symm r g symm, form_nondegenerate r g k symm ?_,
    mv_add r (companion r p), mv_smul r (companion r p),
    form_isometry r g (companion r p) ?_, hg, ?_⟩
  · intro i j hi hj; exact hk ⟨i, hi⟩ ⟨j, hj⟩
  · intro i j hi hj; exact ht ⟨i, hi⟩ ⟨j, hj⟩
  · intro x j hj
    calc
      _ = sum r (fun i => if i = j then x i else 0) := by
        apply sum_congr; intro i hi
        rw [hb ⟨i, hi⟩ ⟨j, hj⟩]
        unfold basis
        by_cases he : i = j
        · subst i; simp only [↓reduceIte, Q.mul_one]
        · simp only [if_neg he, if_neg (Ne.symm he), Q.mul_zero]
      _ = x j := sum_delta r j x hj

theorem accepted_shift_invariant (m r : Nat) (g k : Mat) (p : Vec)
    (hc : check m r g k p = true) (i j : Nat) (hi : i < m) (hj : j < m) :
    g (i+1) (j+1) = g i j := by
  have model := certificate_sound m r g k p hc
  calc
    _ = form r g (orbit r (companion r p) (i+1)) (orbit r (companion r p) (j+1)) :=
      (model.reproduces ⟨i+1, by omega⟩ ⟨j+1, by omega⟩).symm
    _ = form r g (orbit r (companion r p) i) (orbit r (companion r p) j) := model.isometric _ _
    _ = g i j := model.reproduces ⟨i, by omega⟩ ⟨j, by omega⟩

theorem form_add_left (r : Nat) (h : Mat) (x y z : Vec) :
    form r h (fun i => x i + y i) z = form r h x z + form r h y z := by
  simp only [form, dot, Q.add_mul, sum_add]

theorem form_smul_left (r : Nat) (h : Mat) (s : Scalar) (x y : Vec) :
    form r h (fun i => s * x i) y = s * form r h x y := by
  simp only [form, dot, Q.mul_assoc, mul_sum]

theorem form_add_right (r : Nat) (h : Mat) (x y z : Vec) :
    form r h x (fun i => y i + z i) = form r h x y + form r h x z := by
  simp only [form, mv_add, dot, Q.mul_add, sum_add]

theorem form_smul_right (r : Nat) (h : Mat) (s : Scalar) (x y : Vec) :
    form r h x (fun i => s * y i) = s * form r h x y := by
  simp only [form, mv_smul, dot, Q.mul_left_comm, mul_sum]

theorem nonsymmetric_rejected (m r : Nat) (g k : Mat) (p : Vec)
    (i j : Fin (m+1)) (hne : g i j ≠ g j i) : check m r g k p = false := by
  cases he : check m r g k p with
  | false => rfl
  | true => exact False.elim (hne (((check_iff m r g k p).mp he).2.2.1 i j))

def nonsymmetricReceipt : Mat := fun i j =>
  if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else -1

theorem nonsymmetric_negative_control (k : Mat) (p : Vec) :
    check 2 2 nonsymmetricReceipt k p = false := by
  apply nonsymmetric_rejected 2 2 nonsymmetricReceipt k p ⟨0, by decide⟩ ⟨1, by decide⟩
  decide

def lagA : Mat := fun i j =>
  if i = j then 2 else if i+1 = j ∨ j+1 = i then 1 else -1
def inverseA : Mat := fun i j => if i = j then 2/3 else -1/3
def coefficientsA : Vec := fun i => if i = 0 then -1 else 1

theorem positive_example_accepted : check 2 2 lagA inverseA coefficientsA = true := by decide

def nullReceipt : Mat := fun i j => if i+1 = j ∨ j+1 = i then 1 else 0
def swapCoefficients : Vec := fun i => if i = 0 then 1 else 0
def nullInverse : Mat := fun i j => if i = j then 0 else 1

theorem indefinite_example_accepted : check 2 2 nullReceipt nullInverse swapCoefficients = true := by decide

theorem example_next_values :
    form 2 lagA (basis 0) (orbit 2 (companion 2 coefficientsA) 3) = -2 ∧
    form 2 nullReceipt (basis 0) (orbit 2 (companion 2 swapCoefficients) 3) = 1 := by decide

end WitnessedDifference.ReconstructionCertificate
