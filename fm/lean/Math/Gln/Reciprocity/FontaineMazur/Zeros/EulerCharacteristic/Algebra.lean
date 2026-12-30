import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.Convolution

noncomputable section

open MeasureTheory

namespace FontaineMazurTheory.Zeros

open Cover

variable (K : Type) [Group K] [SheetGroup K]

def testFunctions : Submodule ℝ (Pt K → ℝ) where
  carrier := {D | IsTest D}
  add_mem' := IsTest.add
  zero_mem' := IsTest.zero
  smul_mem' a _ h := IsTest.smul h a

def TestAlgebra : Type := testFunctions K

namespace TestAlgebra

instance instAddCommGroup : AddCommGroup (TestAlgebra K) := inferInstanceAs (AddCommGroup (testFunctions K))

instance : Module ℝ (TestAlgebra K) := inferInstanceAs (Module ℝ (testFunctions K))

variable {K} (a b : TestAlgebra K) (x : Pt K) {D : Pt K → ℝ}

def fn : Pt K → ℝ := Subtype.val a

theorem isTest : IsTest a.fn := Subtype.prop a

def mk (D : Pt K → ℝ) (h : IsTest D) : TestAlgebra K := ⟨D, h⟩

theorem fn_injective : Function.Injective (fn (K := K)) := Subtype.val_injective

instance instMul : Mul (TestAlgebra K) := ⟨fun a b => mk _ (isTest_conv a.isTest b.isTest)⟩

instance : Star (TestAlgebra K) := ⟨fun a => mk _ a.isTest.reflect⟩

@[simp] theorem fn_mk (h : IsTest D) : (mk D h).fn = D := rfl
@[simp] theorem fn_zero : (0 : TestAlgebra K).fn = 0 := rfl
@[simp] theorem fn_add : (a + b).fn = a.fn + b.fn := rfl
@[simp] theorem fn_sub : (a - b).fn = a.fn - b.fn := rfl
@[simp] theorem fn_smul (c : ℝ) : (c • a).fn = c • a.fn := rfl
@[simp] theorem fn_mul : (a * b).fn = conv a.fn b.fn := rfl
@[simp] theorem fn_star : (star a).fn = reflect a.fn := rfl

@[fun_prop] theorem continuous_fn : Continuous a.fn := a.isTest.continuous

theorem integrable_conv : Integrable fun z => a.fn z * b.fn (z⁻¹ * x) := integrable_test_mul a.isTest (by fun_prop)

instance : NonUnitalRing (TestAlgebra K) where
  left_distrib a b c := fn_injective (funext fun y => by simp [conv, mul_add, integral_add, integrable_conv])
  right_distrib a b c := fn_injective (funext fun y => by simp [conv, add_mul, integral_add, integrable_conv])
  zero_mul a := fn_injective (funext fun y => by simp [conv])
  mul_zero a := fn_injective (funext fun y => by simp [conv])
  mul_assoc a b c := fn_injective (conv_assoc a.isTest b.isTest c.continuous_fn)

instance : IsScalarTower ℝ (TestAlgebra K) (TestAlgebra K) :=
  ⟨fun c a b => fn_injective (funext fun y => by simp [conv, mul_assoc, integral_const_mul])⟩

instance : SMulCommClass ℝ (TestAlgebra K) (TestAlgebra K) :=
  ⟨fun c a b => fn_injective (funext fun y => by simp [conv, mul_left_comm _ c, integral_const_mul])⟩

instance : StarRing (TestAlgebra K) where
  star_involutive _ := fn_injective (reflect_reflect _)
  star_mul _ _ := fn_injective (reflect_conv ..)
  star_add _ _ := fn_injective (reflect_add ..)

instance : StarModule ℝ (TestAlgebra K) := ⟨fun _ _ => fn_injective (reflect_smul ..)⟩

open Classical in
def of (D : Pt K → ℝ) : TestAlgebra K := if h : IsTest D then mk D h else 0

theorem fn_of (h : IsTest D) : (of D).fn = D := by simp [of, h]

@[simp] theorem of_fn : of a.fn = a := fn_injective (fn_of a.isTest)

def moveLeft : TestAlgebra K →+ TestAlgebra K := .mk' (fun a => mk _ (a.isTest.left x)) fun _ _ => fn_injective (left_add ..)

def moveRight : TestAlgebra K →+ TestAlgebra K := .mk' (fun a => mk _ (a.isTest.right x)) fun _ _ => fn_injective (right_add ..)

@[simp] theorem fn_moveLeft : (moveLeft x a).fn = left x a.fn := rfl
@[simp] theorem fn_moveRight : (moveRight x a).fn = right x a.fn := rfl

theorem moveLeft_mul (a b : TestAlgebra K) : moveLeft x (a * b) = moveLeft x a * b := fn_injective (left_conv ..)

theorem moveRight_mul (a b : TestAlgebra K) : moveRight x (a * b) = a * moveRight x b := fn_injective (right_conv ..)

theorem star_moveLeft : star (moveLeft x a) = moveRight x (star a) := fn_injective (reflect_left ..)

variable (Q : Form K)

def halfTrace : TestAlgebra K →ₗ[ℝ] ℝ where
  toFun a := Q.trace a.fn / 2
  map_add' a b := by simp [trace_eq_zeroPart, zeroPart_add Q a.isTest b.isTest, add_div]
  map_smul' c a := by simp [trace_eq_zeroPart, zeroPart_smul Q a.isTest, mul_div_assoc]

theorem halfTrace_eq : halfTrace Q a = zeroPart Q a.fn 1 / 2 := congrArg (· / 2) (trace_eq_zeroPart ..)

theorem halfTrace_comm (a b : TestAlgebra K) : halfTrace Q (a * b) = halfTrace Q (b * a) :=
  congrArg (· / 2) (trace_conv_comm Q a.isTest b.isTest)

@[simp] theorem halfTrace_star : halfTrace Q (star a) = halfTrace Q a := congrArg (· / 2) (trace_reflect Q a.isTest)

theorem halfTrace_moveRight : halfTrace Q (moveRight x a) = zeroPart Q a.fn x / 2 := by
  simp [halfTrace_eq, zeroPart_right Q a.isTest]

theorem halfTrace_moveLeft : halfTrace Q (moveLeft x a) = halfTrace Q (moveRight x (star a)) := by
  rw [← star_moveLeft, halfTrace_star]

theorem halfTrace_moveLeft_moveRight : halfTrace Q (moveLeft x (moveRight x a)) = x.freq * halfTrace Q a := by
  simp [halfTrace_eq, zeroPart_right Q a.isTest, zeroPart_left Q (a.isTest.right x), mul_div_assoc]

@[fun_prop] theorem continuous_halfTrace_moveRight : Continuous fun x => halfTrace Q (moveRight x a) := by
  simpa only [halfTrace_moveRight] using (continuous_zeroPart Q a.isTest).div_const 2

theorem pairing_fn : Q a.fn x = x.freq * deg a.fn + wt a.fn - 2 * halfTrace Q (moveRight x a) := by
  rw [halfTrace_moveRight, zeroPart]; ring

theorem halfTrace_mul_star : halfTrace Q (a * star b) = halfTrace Q (b * star a) := by
  rw [← halfTrace_star, star_mul, star_star]

theorem integral_halfTrace_moveRight : ∫ x, b.fn x * halfTrace Q (moveRight x a) = halfTrace Q (a * star b) := by
  rw [halfTrace_mul_star, halfTrace_eq (b * _), fn_mul, zeroPart_conv Q b.isTest (star a).isTest, ← integral_div]
  congr 1 with x
  simp [halfTrace_moveRight, zeroPart_reflect Q a.isTest, x.frequency_pos₂.ne', mul_div_assoc]

theorem powerSum_fn (m : ℕ) : Q.powerSum a.fn (m + 1) = halfTrace Q ((a * star a * ·)^[m] (a * star a)) :=
  congrArg (Q.trace · / 2) (Function.Semiconj.iterate_right (f := fn) (fn_mul (a * star a)) m (a * star a)).symm

end TestAlgebra

end FontaineMazurTheory.Zeros
