import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.TraceDeterminant
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open MeasureTheory
variable {Z : Flow}

def Test (Z : Flow) : Type := flowTestFunctions Z

namespace Test
instance instAddCommGroup : AddCommGroup (Test Z) := inferInstanceAs (AddCommGroup (flowTestFunctions Z))
instance : Module ℝ (Test Z) := inferInstanceAs (Module ℝ (flowTestFunctions Z))
instance : FunLike (Test Z) Z ℝ := ⟨Subtype.val, Subtype.val_injective⟩
instance : PartialOrder (Test Z) := .lift _ DFunLike.coe_injective

def mk (A : Z → ℝ) (h : A ∈ flowTestFunctions Z) : Test Z := ⟨A, h⟩

variable (A B : Test Z)
theorem mem : ⇑A ∈ flowTestFunctions Z := A.2
@[fun_prop] theorem continuous : Continuous A := flowTestFunctions.continuous A.mem
theorem bdd : IsBdd A := flowTestFunctions.isBdd A.mem

instance instMul : Mul (Test Z) := ⟨fun A B => mk _ (flowTestFunctions.conv A.mem B.mem)⟩
instance : Star (Test Z) := ⟨fun A => mk _ (flowTestFunctions.transpose A.mem)⟩

@[simp] theorem coe_mk (A : Z → ℝ) (h) : ⇑(mk A h) = A := rfl
@[simp] theorem coe_zero : ⇑(0 : Test Z) = 0 := rfl
@[simp] theorem coe_add : ⇑(A + B) = ⇑A + ⇑B := rfl
@[simp] theorem coe_smul (t : ℝ) : ⇑(t • A) = t • ⇑A := rfl
@[simp] theorem coe_mul : ⇑(A * B) = conv A B := rfl
@[simp] theorem coe_star : ⇑(star A) = transpose A := rfl

instance : NonUnitalRing (Test Z) where
  left_distrib A B C := DFunLike.ext' (conv_add A.bdd B.bdd C.bdd)
  right_distrib A B C := DFunLike.ext' (add_conv A.bdd B.bdd C.bdd)
  zero_mul A := DFunLike.ext' (by simp)
  mul_zero A := DFunLike.ext' (by simp)
  mul_assoc A B C := DFunLike.ext' (conv_assoc A.bdd B.bdd C.bdd)

instance : IsScalarTower ℝ (Test Z) (Test Z) := ⟨fun _ _ _ => DFunLike.ext' (by simp)⟩
instance : SMulCommClass ℝ (Test Z) (Test Z) := ⟨fun _ _ _ => DFunLike.ext' (by simp)⟩
instance : StarModule ℝ (Test Z) := ⟨fun _ _ => DFunLike.ext' (by simp)⟩
instance : IsOrderedAddMonoid (Test Z) where add_le_add_left _ _ h C z := add_le_add (h z) (le_refl (C z))

instance : StarRing (Test Z) where
  star_involutive A := DFunLike.ext' (by simp)
  star_mul _ _ := DFunLike.ext' (transpose_conv ..)
  star_add _ _ := DFunLike.ext' (transpose_add ..)

variable {A}
protected theorem smul_nonneg {t : ℝ} (p : 0 ≤ t) (h : 0 ≤ A) : 0 ≤ t • A := fun z => mul_nonneg p (h z)
protected theorem star_nonneg (h : 0 ≤ A) : 0 ≤ star A := transpose_nonneg h
end Test

def μ : Test Z →ₗ[ℝ] ℝ := ⟨⟨fun A => mass A, fun A B => mass_add A.bdd B.bdd⟩, by simp⟩
def ν : Test Z →ₗ[ℝ] ℝ := ⟨⟨fun A => comass A, fun A B => comass_add A.bdd B.bdd⟩, by simp⟩

def sh (z : Z) : Test Z →ₗ[ℝ] Test Z := ⟨⟨fun A => .mk _ (flowTestFunctions.shift A.mem z), fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (A B : Test Z) (z : Z)
@[simp] theorem mass_coe : mass A = μ A := rfl
@[simp] theorem comass_coe : comass A = ν A := rfl
@[simp] theorem coe_sh : ⇑(sh z A) = shift z A := rfl
@[simp] theorem μ_star : μ (star A) = ν A := mass_transpose A
@[simp] theorem ν_star : ν (star A) = μ A := comass_transpose A
@[simp] theorem μ_sh : μ (sh z A) = μ A := mass_shift A z
@[simp] theorem ν_sh : ν (sh z A) = Z.exp z * ν A := comass_shift A z
theorem μ_nonneg {A : Test Z} (h : 0 ≤ A) : 0 ≤ μ A := mass_nonneg h
theorem ν_nonneg {A : Test Z} (h : 0 ≤ A) : 0 ≤ ν A := comass_nonneg h
theorem mul_sh : A * sh z B = sh z (A * B) := DFunLike.ext' (conv_shift ..)

theorem sh_mul_star : sh z A * star (sh z B) = Z.exp z • (A * star B) :=
  DFunLike.ext' (by simp [transpose_shift, shift_conv, leftShift₂_leftShift₂])

def HasMean (φ : Test Z) (g : Z → ℝ) (a : ℝ) : Prop := Continuous g ∧ ∫ z, g z * φ z = a

namespace HasMean
variable {φ : Test Z} {g g' : Z → ℝ} {a a' : ℝ}

theorem const (φ : Test Z) (c : ℝ) : HasMean φ (fun _ => c) (c * μ φ) := ⟨continuous_const, integral_const_mul ..⟩
theorem exp (φ : Test Z) : HasMean φ Z.exp (ν φ) := ⟨by fun_prop, rfl⟩

theorem add (h : HasMean φ g a) (k : HasMean φ g' a') : HasMean φ (fun z => g z + g' z) (a + a') := ⟨h.1.add k.1, by
  simp only [add_mul]; rw [integral_add (φ.bdd.continuous_mul h.1).integrable (φ.bdd.continuous_mul k.1).integrable, h.2, k.2]⟩

theorem mul (h : HasMean φ g a) (c : ℝ) : HasMean φ (fun z => c * g z) (c * a) :=
  ⟨h.1.const_mul c, by simp only [mul_assoc, integral_const_mul, h.2]⟩

theorem congr (h : HasMean φ g a) (e : ∀ z, g' z = g z) (e' : a' = a) : HasMean φ g' a' := by rwa [funext e, e']

theorem sum {ι : Type} {s : Finset ι} {g : ι → Z → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, HasMean φ (g i) (a i)) :
    HasMean φ (fun z => ∑ i ∈ s, g i z) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const φ 0
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end HasMean

structure Tr (Z : Flow) where
  τ : (Z → ℝ) → ℝ
  rules : IsTrace τ
  margins : HasMargins τ

abbrev U (Z : Flow) := Unitization ℝ (Test Z)

namespace Tr
variable (T : Tr Z)

def lin : Test Z →ₗ[ℝ] ℝ := ⟨⟨fun A => T.τ A, fun A B => T.rules.add A.mem B.mem⟩, fun t A => T.rules.smul t A.mem⟩
def E (A : Test Z) : ℝ := T.lin (star A * A)

theorem comm : T.lin (A * B) = T.lin (B * A) := T.rules.comm A.mem B.mem
@[simp] theorem lin_star : T.lin (star A) = T.lin A := T.rules.transpose A.mem
theorem E_nonneg : 0 ≤ T.E A := T.rules.nonneg A.mem

theorem abs_lin_le : |T.lin (A * star B)| ≤ T.E A + T.E B := by
  have a := T.E_nonneg (A + B); have b := T.E_nonneg (A - B); have c := T.lin_star (star A * B)
  have := T.E_nonneg A; have := T.E_nonneg B
  simp only [E, star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub, map_add, map_sub, star_mul, star_star] at *
  rw [T.comm, abs_le]; constructor <;> linarith

def tr : Trace (U Z) where
  t := ⟨⟨fun x => x.fst + T.lin x.snd, fun _ _ => by simp; ring⟩, fun _ _ => by simp; ring⟩
  one := by simp
  comm x y := by simp [T.comm x.snd]; ring

theorem t_apply (x : U Z) : T.tr.t x = x.fst + T.lin x.snd := rfl
theorem t_star (x : U Z) : T.tr.t (star x) = T.tr.t x := by simp [t_apply]

theorem exists_abs_le (w : U Z) : ∃ C ≥ 0, ∀ A B : Test Z, |T.tr.t (A * star (B : U Z) * w)| ≤ C * (T.E A + T.E B) := by
  obtain ⟨C, h⟩ := T.rules.bounded w.snd.mem
  refine ⟨|w.fst| + (|C| + 1), by positivity, fun A B => ?_⟩
  have h : T.E (w.snd * A) ≤ C * T.E A := h A A.mem
  rw [show T.tr.t (A * star (B : U Z) * w) = w.fst * T.lin (A * star B) + T.lin (w.snd * A * star B) by
    simp [t_apply, T.comm _ w.snd, ← mul_assoc], add_mul]
  refine (abs_add_le ..).trans (add_le_add (by rw [abs_mul]; gcongr; exact T.abs_lin_le ..) ((T.abs_lin_le ..).trans ?_))
  nlinarith [T.E_nonneg A, T.E_nonneg B, le_abs_self C, abs_nonneg C]

def Mean (φ : Test Z) (g : Z → U Z) (x : U Z) : Prop := ∀ w, HasMean φ (fun z => T.tr.t (g z * w)) (T.tr.t (x * w))

theorem mean_sh (φ A : Test Z) : T.Mean φ (fun z => (sh z A : Test Z)) (A * φ) := fun w => by
  have h (A : Test Z) : HasMean φ (fun z => T.lin (sh z A)) (T.lin (A * φ)) := ⟨T.rules.continuous A.mem, T.rules.integral A.mem φ.mem⟩
  refine (((h A).mul w.fst).add (h (w.snd * A))).congr (fun z => ?_) ?_ <;> simp [t_apply, T.comm _ w.snd, mul_sh, ← mul_assoc]

theorem mean_merged (φ A A' B B' : Test Z) : T.Mean φ (fun z => (A + sh z A' : Test Z) * star ((B + sh z B' : Test Z) : U Z))
    (μ φ • (A * star (B : U Z)) + ν φ • (A' * star (B' : U Z)) + A' * (φ * star (B : U Z)) + A * star (φ : U Z) * star (B' : U Z)) := by
  intro w
  have e (x : U Z) : T.tr.t (x * (star (A : U Z) * star w)) = T.tr.t (A * star x * w) := by
    rw [← T.t_star, T.tr.comm _ w]; simp [mul_assoc]
  refine ((((HasMean.const φ (T.tr.t (A * star (B : U Z) * w))).add ((HasMean.exp φ).mul (T.tr.t (A' * star (B' : U Z) * w)))).add
    (T.mean_sh φ A' (star (B : U Z) * w))).add (T.mean_sh φ B' (star (A : U Z) * star w))).congr (fun z => ?_) ?_
  · have := congrArg (fun x : Test Z => (x : U Z)) (sh_mul_star A' B' z)
    simp only [Unitization.inr_mul, Unitization.inr_star, Unitization.inr_smul] at this
    simp only [e, Unitization.inr_add, star_add, add_mul, mul_add, this, map_add, smul_mul_assoc, map_smul, smul_eq_mul]
    simp only [mul_assoc]; ring
  · rw [e]; simp only [star_mul, add_mul, map_add, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]; ring

end Tr
end GaussianFoundations.Zeros.ThetaDivisorTraces
