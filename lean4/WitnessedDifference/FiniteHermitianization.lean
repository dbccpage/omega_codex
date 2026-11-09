import WitnessedDifference.DaggerObserverPairing

/-!
# Finite Hermitianization from a supplied complex structure

This file constructs the Gaussian-integer scalar action and the Hermitian form

`h(x,y) = g(x,y) + i g(Jx,y)`

from a symmetric bilinear form for which `J` is skew-adjoint. It proves
conjugate symmetry, sesquilinearity, positivity on the diagonal, and equality
of the real and Hermitian radicals. A concrete plane proves the hypotheses are
inhabited. Reversing the orientation of `J` retains the same positive real form
but changes the Hermitian form, so positivity does not select the complex
orientation. Lean core only, zero Classical.choice.
-/

namespace WitnessedDifference.FiniteHermitianization

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

universe u

/-! ## Exact Gaussian-lattice scalars -/

/-- A self-contained presentation of `ℤ[i]` (and cleared-denominator `ℚ(i)`). -/
structure GaussianRat where
  re : Int
  im : Int
  deriving DecidableEq

theorem gaussian_ext {z w : GaussianRat} (hre : z.re = w.re)
    (him : z.im = w.im) : z = w := by
  cases z
  cases w
  simp only [GaussianRat.mk.injEq] at hre him ⊢
  exact ⟨hre, him⟩

def gzero : GaussianRat := ⟨0, 0⟩
def gone : GaussianRat := ⟨1, 0⟩
def gi : GaussianRat := ⟨0, 1⟩
def gadd (z w : GaussianRat) : GaussianRat := ⟨z.re + w.re, z.im + w.im⟩
def gneg (z : GaussianRat) : GaussianRat := ⟨-z.re, -z.im⟩
def gmul (z w : GaussianRat) : GaussianRat :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def gconj (z : GaussianRat) : GaussianRat := ⟨z.re, -z.im⟩
def gnorm (z : GaussianRat) : Int := z.re * z.re + z.im * z.im

theorem gmul_assoc (x y z : GaussianRat) :
    gmul (gmul x y) z = gmul x (gmul y z) := by
  cases x
  cases y
  cases z
  apply gaussian_ext <;> simp only [gmul] <;> int_ring

theorem gone_mul (z : GaussianRat) : gmul gone z = z := by
  cases z
  apply gaussian_ext <;> simp only [gmul, gone] <;> int_ring

theorem gmul_one (z : GaussianRat) : gmul z gone = z := by
  cases z
  apply gaussian_ext <;> simp only [gmul, gone] <;> int_ring

theorem gi_square : gmul gi gi = gneg gone := by
  decide

theorem gconj_involutive (z : GaussianRat) : gconj (gconj z) = z := by
  cases z
  simp [gconj]

theorem gconj_mul (z w : GaussianRat) :
    gconj (gmul z w) = gmul (gconj z) (gconj w) := by
  cases z
  cases w
  apply gaussian_ext <;> simp only [gconj, gmul] <;> int_ring

theorem rat_square_nonnegative (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hn : 0 ≤ -x := by omega
    have hp := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by int_ring
    rw [← heq]
    exact hp

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  if hx : x = 0 then
    exact hx
  else if hpos : 0 < x then
    have hp : 1 * 1 ≤ x * x := Int.mul_le_mul hpos hpos (by decide) (by omega)
    omega
  else
    have hneg : 1 ≤ -x := by omega
    have hp : 1 * 1 ≤ (-x) * (-x) := Int.mul_le_mul hneg hneg (by decide) (by omega)
    have heq : (-x) * (-x) = x * x := by int_ring
    omega

theorem rat_two_squares_zero (x y : Int) (h : x * x + y * y = 0) :
    x = 0 ∧ y = 0 := by
  have hx := rat_square_nonnegative x
  have hy := rat_square_nonnegative y
  have hx0 : x * x = 0 := by omega
  have hy0 : y * y = 0 := by omega
  exact ⟨int_sq_eq_zero hx0, int_sq_eq_zero hy0⟩

theorem gnorm_nonnegative (z : GaussianRat) : 0 ≤ gnorm z := by
  dsimp [gnorm]
  have h1 := rat_square_nonnegative z.re
  have h2 := rat_square_nonnegative z.im
  omega

theorem gnorm_eq_zero_iff (z : GaussianRat) : gnorm z = 0 ↔ z = gzero := by
  constructor
  · intro h
    rcases rat_two_squares_zero z.re z.im h with ⟨hre, him⟩
    cases z
    simp only [gzero, GaussianRat.mk.injEq]
    exact ⟨hre, him⟩
  · intro h
    rw [h]
    rfl

theorem gnorm_mul (z w : GaussianRat) :
    gnorm (gmul z w) = gnorm z * gnorm w := by
  rcases z with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  simp only [gnorm, gmul]
  int_ring

/-! ## A supplied complex structure -/

abbrev QVec (ι : Type u) := ι → Int

def vzero {ι : Type u} : QVec ι := fun _ => 0
def vadd {ι : Type u} (x y : QVec ι) : QVec ι := fun i => x i + y i
def vneg {ι : Type u} (x : QVec ι) : QVec ι := fun i => -x i
def vsmul {ι : Type u} (r : Int) (x : QVec ι) : QVec ι := fun i => r * x i

/-- The extra datum needed to pass from a real/integer carrier to a complex one. -/
structure ComplexStructure (ι : Type u) where
  J : QVec ι → QVec ι
  map_add : ∀ x y, J (vadd x y) = vadd (J x) (J y)
  map_smul : ∀ r x, J (vsmul r x) = vsmul r (J x)
  square : ∀ x, J (J x) = vneg x

/-- Scalar multiplication by `a+ib` is `aI+bJ`. -/
def complexSmul {ι : Type u} (C : ComplexStructure ι)
    (z : GaussianRat) (x : QVec ι) : QVec ι :=
  vadd (vsmul z.re x) (vsmul z.im (C.J x))

theorem complexSmul_one {ι : Type u} (C : ComplexStructure ι) (x : QVec ι) :
    complexSmul C gone x = x := by
  funext i
  simp only [complexSmul, gone, vadd, vsmul]
  omega

theorem complexSmul_i {ι : Type u} (C : ComplexStructure ι) (x : QVec ι) :
    complexSmul C gi x = C.J x := by
  funext i
  simp only [complexSmul, gi, vadd, vsmul]
  omega

theorem complexSmul_add_scalar {ι : Type u} (C : ComplexStructure ι)
    (z w : GaussianRat) (x : QVec ι) :
    complexSmul C (gadd z w) x =
      vadd (complexSmul C z x) (complexSmul C w x) := by
  funext i
  simp only [complexSmul, gadd, vadd, vsmul]
  int_ring

theorem complexSmul_add_vector {ι : Type u} (C : ComplexStructure ι)
    (z : GaussianRat) (x y : QVec ι) :
    complexSmul C z (vadd x y) =
      vadd (complexSmul C z x) (complexSmul C z y) := by
  rw [complexSmul, C.map_add]
  funext i
  simp only [complexSmul, vadd, vsmul]
  int_ring

theorem complexSmul_mul {ι : Type u} (C : ComplexStructure ι)
    (z w : GaussianRat) (x : QVec ι) :
    complexSmul C (gmul z w) x =
      complexSmul C z (complexSmul C w x) := by
  simp only [complexSmul]
  rw [C.map_add, C.map_smul, C.map_smul, C.square]
  funext i
  simp only [gmul, complexSmul, vadd, vsmul, vneg]
  int_ring

/-! ## Compatible real forms and Hermitianization -/

/-- A positive-semidefinite symmetric form compatible with `J`. -/
structure CompatibleForm {ι : Type u} (C : ComplexStructure ι) where
  form : QVec ι → QVec ι → Int
  add_left : ∀ x y z, form (vadd x y) z = form x z + form y z
  smul_left : ∀ r x y, form (vsmul r x) y = r * form x y
  symmetric : ∀ x y, form x y = form y x
  J_skew : ∀ x y, form (C.J x) y = -form x (C.J y)
  nonnegative : ∀ x, 0 ≤ form x x

theorem form_add_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y z : QVec ι) :
    F.form x (vadd y z) = F.form x y + F.form x z := by
  calc
    F.form x (vadd y z) = F.form (vadd y z) x := F.symmetric _ _
    _ = F.form y x + F.form z x := F.add_left _ _ _
    _ = F.form x y + F.form x z := by rw [F.symmetric y x, F.symmetric z x]

theorem form_smul_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (r : Int) (x y : QVec ι) :
    F.form x (vsmul r y) = r * F.form x y := by
  calc
    F.form x (vsmul r y) = F.form (vsmul r y) x := F.symmetric _ _
    _ = r * F.form y x := F.smul_left _ _ _
    _ = r * F.form x y := by rw [F.symmetric y x]

theorem form_neg_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    F.form (vneg x) y = -F.form x y := by
  have hv : vneg x = vsmul (-1) x := by
    funext i
    simp only [vneg, vsmul]
    omega
  rw [hv, F.smul_left]
  omega

theorem form_neg_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    F.form x (vneg y) = -F.form x y := by
  have hv : vneg y = vsmul (-1) y := by
    funext i
    simp only [vneg, vsmul]
    omega
  rw [hv, form_smul_right]
  omega

/-- Skew-adjointness plus `J²=-I` makes `J` an isometry. -/
theorem form_J_isometry {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    F.form (C.J x) (C.J y) = F.form x y := by
  rw [F.J_skew, C.square, form_neg_right]
  exact Int.neg_neg _

/-- The Hermitian form with real part `g` and imaginary part `g(J-, -)`. -/
def hermitian {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) : GaussianRat :=
  ⟨F.form x y, F.form (C.J x) y⟩

theorem hermitian_conjugate_symmetry {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    hermitian F y x = gconj (hermitian F x y) := by
  apply gaussian_ext
  · exact F.symmetric y x
  · simp only [hermitian, gconj]
    have hs := F.J_skew x y
    have hxy := F.symmetric (C.J y) x
    omega

theorem hermitian_add_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y z : QVec ι) :
    hermitian F (vadd x y) z = gadd (hermitian F x z) (hermitian F y z) := by
  apply gaussian_ext
  · exact F.add_left x y z
  · simp only [hermitian, gadd]
    rw [C.map_add, F.add_left]

theorem hermitian_add_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y z : QVec ι) :
    hermitian F x (vadd y z) = gadd (hermitian F x y) (hermitian F x z) := by
  apply gaussian_ext
  · exact form_add_right F x y z
  · exact form_add_right F (C.J x) y z

/-- The first slot is conjugate linear. -/
theorem hermitian_smul_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (z : GaussianRat) (x y : QVec ι) :
    hermitian F (complexSmul C z x) y =
      gmul (gconj z) (hermitian F x y) := by
  apply gaussian_ext
  · simp only [hermitian, complexSmul, gmul, gconj]
    rw [F.add_left, F.smul_left, F.smul_left]
    int_ring
  · simp only [hermitian, complexSmul, gmul, gconj]
    rw [C.map_add, C.map_smul, C.map_smul, C.square,
      F.add_left, F.smul_left, F.smul_left, form_neg_left]
    int_ring

/-- The second slot is linear. -/
theorem hermitian_smul_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (z : GaussianRat) (x y : QVec ι) :
    hermitian F x (complexSmul C z y) =
      gmul z (hermitian F x y) := by
  apply gaussian_ext
  · simp only [hermitian, complexSmul, gmul]
    have hskew := F.J_skew x y
    have hright : F.form x (C.J y) = -F.form (C.J x) y := by omega
    rw [form_add_right, form_smul_right, form_smul_right, hright]
    int_ring
  · simp only [hermitian, complexSmul, gmul]
    rw [form_add_right, form_smul_right, form_smul_right, form_J_isometry]

theorem hermitian_self_im_zero {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : (hermitian F x x).im = 0 := by
  simp only [hermitian]
  have hs := F.J_skew x x
  have hsym := F.symmetric (C.J x) x
  omega

theorem hermitian_self {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) :
    hermitian F x x = ⟨F.form x x, 0⟩ := by
  apply gaussian_ext
  · rfl
  · exact hermitian_self_im_zero F x

theorem hermitian_self_nonnegative {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) :
    0 ≤ (hermitian F x x).re := F.nonnegative x

theorem hermitian_self_zero_iff_form_self_zero {ι : Type u}
    {C : ComplexStructure ι} (F : CompatibleForm C) (x : QVec ι) :
    hermitian F x x = gzero ↔ F.form x x = 0 := by
  rw [hermitian_self]
  constructor
  · intro h
    exact congrArg GaussianRat.re h
  · intro h
    simp [gzero, h]

def FormRadical {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : Prop :=
  ∀ y, F.form x y = 0

def HermitianRadical {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : Prop :=
  ∀ y, hermitian F x y = gzero

/-- Hermitianization changes scalars but does not change the radical. -/
theorem hermitian_radical_iff_form_radical {ι : Type u}
    {C : ComplexStructure ι} (F : CompatibleForm C) (x : QVec ι) :
    HermitianRadical F x ↔ FormRadical F x := by
  constructor
  · intro h y
    exact congrArg GaussianRat.re (h y)
  · intro h y
    apply gaussian_ext
    · exact h y
    · simp only [hermitian, gzero]
      rw [F.J_skew, h (C.J y), Int.neg_zero]

/-! ## A constructive finite model and the orientation counterexample -/

abbrev Plane := QVec Bool

def planeJ (x : Plane) (i : Bool) : Int :=
  match i with
  | false => -x true
  | true => x false

def oppositePlaneJ (x : Plane) (i : Bool) : Int :=
  match i with
  | false => x true
  | true => -x false

def planeComplex : ComplexStructure Bool where
  J := planeJ
  map_add := by
    intro x y
    funext i
    cases i <;> (dsimp [planeJ, vadd]; try omega)
  map_smul := by
    intro r x
    funext i
    cases i <;> (dsimp [planeJ, vsmul]; try int_ring)
  square := by
    intro x
    funext i
    cases i <;> rfl

def oppositePlaneComplex : ComplexStructure Bool where
  J := oppositePlaneJ
  map_add := by
    intro x y
    funext i
    cases i <;> (dsimp [oppositePlaneJ, vadd]; try omega)
  map_smul := by
    intro r x
    funext i
    cases i <;> (dsimp [oppositePlaneJ, vsmul]; try int_ring)
  square := by
    intro x
    funext i
    cases i <;> rfl

def planeForm (x y : Plane) : Int :=
  x false * y false + x true * y true

def planeCompatible : CompatibleForm planeComplex where
  form := planeForm
  add_left := by
    intro x y z
    simp only [planeForm, vadd]
    int_ring
  smul_left := by
    intro r x y
    simp only [planeForm, vsmul]
    int_ring
  symmetric := by
    intro x y
    simp only [planeForm]
    int_ring
  J_skew := by
    intro x y
    dsimp [planeForm, planeComplex, planeJ]
    int_ring
  nonnegative := by
    intro x
    dsimp [planeForm]
    have h1 := rat_square_nonnegative (x false)
    have h2 := rat_square_nonnegative (x true)
    omega

def oppositePlaneCompatible : CompatibleForm oppositePlaneComplex where
  form := planeForm
  add_left := planeCompatible.add_left
  smul_left := planeCompatible.smul_left
  symmetric := planeCompatible.symmetric
  J_skew := by
    intro x y
    dsimp [planeForm, oppositePlaneComplex, oppositePlaneJ]
    int_ring
  nonnegative := planeCompatible.nonnegative

theorem plane_form_zero_iff_vector_zero (x : Plane) :
    planeForm x x = 0 ↔ x = vzero := by
  constructor
  · intro h
    rcases rat_two_squares_zero (x false) (x true) h with ⟨hfalse, htrue⟩
    funext i
    cases i <;> simp [vzero, hfalse, htrue]
  · intro h
    rw [h]
    rfl

def planeToGaussian (x : Plane) : GaussianRat := ⟨x false, x true⟩

theorem plane_complex_action_is_multiplication (z : GaussianRat) (x : Plane) :
    planeToGaussian (complexSmul planeComplex z x) =
      gmul z (planeToGaussian x) := by
  apply gaussian_ext <;>
    (dsimp [planeToGaussian, complexSmul, planeComplex, planeJ, gmul, vadd, vsmul]; try int_ring)

theorem plane_hermitian_is_standard (x y : Plane) :
    hermitian planeCompatible x y =
      gmul (gconj (planeToGaussian x)) (planeToGaussian y) := by
  apply gaussian_ext <;>
    (dsimp [hermitian, planeCompatible, planeForm, gmul, gconj, planeToGaussian, planeComplex, planeJ]; try int_ring)

def realBasis : Plane
  | false => 1
  | true => 0

def imaginaryBasis : Plane
  | false => 0
  | true => 1

/-- The same positive real form admits opposite complex orientations, and the
resulting Hermitian pairings differ. Positivity does not choose `J`. -/
theorem positive_form_does_not_select_complex_orientation :
    planeForm realBasis realBasis = 1 ∧
      planeForm imaginaryBasis imaginaryBasis = 1 ∧
      hermitian planeCompatible realBasis imaginaryBasis = gi ∧
      hermitian oppositePlaneCompatible realBasis imaginaryBasis = gneg gi ∧
      hermitian planeCompatible realBasis imaginaryBasis ≠
        hermitian oppositePlaneCompatible realBasis imaginaryBasis := by
  decide

end WitnessedDifference.FiniteHermitianization
