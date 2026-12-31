import Gln.GaussianModel.RationalPoints.TestFunctions.Defs

noncomputable section
namespace GaussianFoundations.Zeros.Spectrum
open Filter Topology MeasureTheory Points
open Complex (I)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
variable {Z : Flow} (S : Spectrum Z)

theorem _root_.GaussianFoundations.Zeros.URep.twist_apply (σ : URep Z) (t z) : σ.twist t z = Complex.exp (t * Z.pos z * I) • σ.hom z := rfl

theorem _root_.GaussianFoundations.Zeros.URep.star_twist (σ : URep Z) (t z) : star (σ.twist t z) = σ.twist t z⁻¹ := by
  simp [URep.twist_apply, σ.unitary, ← Complex.exp_conj]

theorem unit_apply (z π) : S.unit z π = π.rep.twist π.t z := rfl

@[simp] theorem star_unit (z) : star (S.unit z) = S.unit z⁻¹ := funext fun π => π.rep.star_twist _ _

def combinations : Submodule ℝ S.Mat := .span ℝ (Set.range S.unit)

variable {S}

theorem unit_mem (z) : S.unit z ∈ S.combinations := Submodule.subset_span ⟨z, rfl⟩

theorem mul_mem_combinations {x y} (h : x ∈ S.combinations) (k : y ∈ S.combinations) : x * y ∈ S.combinations := by
  have := Submodule.mul_mem_mul h k
  rw [combinations, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨z, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  exact ⟨z * w, map_mul ..⟩

theorem star_mem_combinations {x} (h : x ∈ S.combinations) : star x ∈ S.combinations := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨z, rfl⟩ := h; simpa using unit_mem z⁻¹
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | smul c _ _ a => simpa using Submodule.smul_mem _ c a

def IsReal (x : S.Mat) : Prop := ∀ F : Finset S.Zero, ∃ y ∈ S.combinations, ∀ π ∈ F, y π = x π

variable (S) in
def reals : StarSubalgebra ℝ S.Mat where
  carrier := {x | IsReal x}
  add_mem' h k F := let ⟨x, a, b⟩ := h F; let ⟨y, c, d⟩ := k F; ⟨x + y, add_mem a c, fun π m => by simp [b π m, d π m]⟩
  mul_mem' h k F := let ⟨x, a, b⟩ := h F; let ⟨y, c, d⟩ := k F; ⟨x * y, mul_mem_combinations a c, fun π m => by simp [b π m, d π m]⟩
  algebraMap_mem' c F := ⟨c • S.unit 1, Submodule.smul_mem _ c (unit_mem 1), by simp [Algebra.algebraMap_eq_smul_one]⟩
  star_mem' h F := let ⟨x, a, b⟩ := h F; ⟨star x, star_mem_combinations a, fun π m => by simp [b π m]⟩

theorem unit_mem_reals (z) : S.unit z ∈ S.reals := fun _ => ⟨_, unit_mem z, fun _ _ => rfl⟩

variable (S) in
def finiteClasses : NonUnitalStarSubalgebra ℝ S.Mat where
  carrier := {x | {π | x π ≠ 0}.Finite ∧ x ∈ S.reals}
  zero_mem' := ⟨by simp, zero_mem _⟩
  add_mem' h k := ⟨(h.1.union k.1).subset fun π n => by by_contra m; simp_all, add_mem h.2 k.2⟩
  mul_mem' h k := ⟨h.1.subset fun _ => left_ne_zero_of_mul, mul_mem h.2 k.2⟩
  smul_mem' c _ h := ⟨h.1.subset fun _ n e => n (by simp [e]), SMulMemClass.smul_mem c h.2⟩
  star_mem' h := ⟨by simpa using h.1, star_mem h.2⟩

variable (S) in
def N : Type := S.finiteClasses

theorem tr_eq_sum {x : S.Mat} {F : Finset S.Zero} (h : ∀ π ∉ F, x π = 0) : S.tr x = ∑ π ∈ F, π.m / 2 * (x π).trace.re :=
  tsum_eq_sum fun π n => by simp [h π n]

theorem tr_comm (x y : S.Mat) : S.tr (x * y) = S.tr (y * x) := tsum_congr fun π => by simp [Matrix.trace_mul_comm (x π)]

@[simp] theorem tr_star (x : S.Mat) : S.tr (star x) = S.tr x := tsum_congr fun π => by simp [Matrix.star_eq_conjTranspose]

@[simp] theorem tr_zero : S.tr 0 = 0 := by simp [tr]

@[simp] theorem tr_smul (c : ℝ) (x : S.Mat) : S.tr (c • x) = c * S.tr x := by
  rw [tr, tr, ← tsum_mul_left]; exact tsum_congr fun π => by simp; ring

theorem tr_star_mul (x : S.Mat) : S.tr (star x * x) = ∑' π, π.m / 2 * ‖x π‖ ^ 2 :=
  tsum_congr fun π => by rw [Pi.mul_apply, Pi.star_apply, Matrix.star_eq_conjTranspose, trace_star_mul, Complex.ofReal_re]

namespace N

instance : NonUnitalRing S.N := inferInstanceAs (NonUnitalRing S.finiteClasses)
instance : Module ℝ S.N := inferInstanceAs (Module ℝ S.finiteClasses)
instance : StarRing S.N := inferInstanceAs (StarRing S.finiteClasses)

def val (x : S.N) : S.Mat := x.1

variable (x y w : S.N) (c : ℝ) (z u : Z)

@[ext] theorem ext {x y : S.N} (h : x.val = y.val) : x = y := Subtype.ext h
theorem finite : {π | x.val π ≠ 0}.Finite := x.2.1
theorem real : x.val ∈ S.reals := x.2.2
@[simp] theorem val_zero : (0 : S.N).val = 0 := rfl
@[simp] theorem val_add : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_sub : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_neg : (-x).val = -x.val := rfl
@[simp] theorem val_mul : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_smul : (c • x).val = c • x.val := rfl
@[simp] theorem val_star : (star x).val = star x.val := rfl

instance : StarModule ℝ S.N := ⟨fun _ _ => ext (by simp)⟩
instance : IsScalarTower ℝ S.N S.N := ⟨fun _ _ _ => ext (by simp)⟩
instance : SMulCommClass ℝ S.N S.N := ⟨fun _ _ _ => ext (by simp)⟩

def support : Finset S.Zero := x.finite.toFinset

theorem val_eq_zero {x : S.N} {π} (h : π ∉ x.support) : x.val π = 0 := by simpa [support] using h

def τ : S.N →ₗ[ℝ] ℝ where
  toFun x := S.tr x.val
  map_add' x y := by
    have s (x : S.N) : Summable fun π : S.Zero => π.m / 2 * (x.val π).trace.re :=
      summable_of_ne_finset_zero (s := x.support) fun π n => by simp [val_eq_zero n]
    simp [tr, mul_add, (s x).tsum_add (s y)]
  map_smul' := by simp

theorem τ_apply : τ x = S.tr x.val := rfl
theorem τ_comm : τ (x * y) = τ (y * x) := tr_comm _ _
@[simp] theorem τ_star : τ (star x) = τ x := tr_star _

@[instance_reducible] def core : InnerProductSpace.Core ℝ S.N where
  inner x y := τ (star x * y)
  conj_inner_symm x y := by rw [← τ_star]; simp [-τ_star]
  re_inner_nonneg x := (tsum_nonneg fun π => by have := π.m_pos; positivity).trans (tr_star_mul x.val).ge
  add_left := by simp [add_mul]
  smul_left := by simp [smul_mul_assoc]
  definite x h := ext <| funext fun π => by
    have s : Summable fun π : S.Zero => π.m / 2 * ‖x.val π‖ ^ 2 := summable_of_ne_finset_zero (s := x.support) fun π n => by simp [val_eq_zero n]
    have := (s.le_tsum π fun π _ => by have := π.m_pos; positivity).trans ((tr_star_mul x.val).symm.trans h).le
    simpa using nonpos_of_mul_nonpos_right this (half_pos π.m_pos)

instance : NormedAddCommGroup S.N := core.toNormedAddCommGroup
instance : InnerProductSpace ℝ S.N := .ofCore core.toCore

theorem inner_eq : ⟪x, y⟫ = τ (star x * y) := rfl
theorem norm_sq : ‖x‖ ^ 2 = τ (star x * x) := (real_inner_self_eq_norm_sq x).symm
@[simp] theorem inner_star : ⟪star x, star y⟫ = ⟪x, y⟫ := by rw [real_inner_comm y, inner_eq, inner_eq, star_star, τ_comm]
theorem inner_mul_left : ⟪x * y, w⟫ = ⟪y, star x * w⟫ := by simp only [inner_eq, star_mul, mul_assoc]
theorem inner_mul_right : ⟪x * y, w⟫ = ⟪x, w * star y⟫ := by rw [inner_eq, inner_eq, star_mul, mul_assoc, τ_comm, mul_assoc]

instance : NormedStarGroup S.N := ⟨fun x => by simp only [norm_eq_sqrt_real_inner, inner_star, le_rfl]⟩

theorem hasSum_norm_sq : HasSum (fun π : S.Zero => π.m / 2 * ‖x.val π‖ ^ 2) (‖x‖ ^ 2) :=
  (summable_of_ne_finset_zero (s := x.support) fun π n => by simp [val_eq_zero n]).hasSum_iff.2 ((norm_sq x).trans (tr_star_mul x.val)).symm

theorem norm_val_sq_le (π) : ‖x.val π‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
  have := le_hasSum x.hasSum_norm_sq π fun π _ => by have := π.m_pos; positivity
  nlinarith [π.one_le_m, sq_nonneg ‖x.val π‖]

protected theorem norm_mul_le : ‖x * y‖ ≤ √2 * ‖x‖ * ‖y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  refine hasSum_le (fun π => ?_) (x * y).hasSum_norm_sq (y.hasSum_norm_sq.mul_left _)
  have := π.m_pos
  rw [val_mul, Pi.mul_apply, mul_left_comm]
  grw [norm_mul_le, mul_pow, x.norm_val_sq_le]

def mulL : S.N →L[ℝ] S.N →L[ℝ] S.N := (LinearMap.mul ℝ S.N).mkContinuous₂ √2 N.norm_mul_le

@[simp] theorem mulL_apply : mulL x y = x * y := rfl

instance : ContinuousMul S.N := ⟨mulL.continuous₂⟩

def mulUnit : S.N := ⟨x.val * S.unit z, x.finite.subset fun _ => left_ne_zero_of_mul, mul_mem x.real (unit_mem_reals z)⟩

@[simp] theorem val_mulUnit : (mulUnit x z).val = x.val * S.unit z := rfl

def rot : S.N ≃ₗᵢ[ℝ] S.N := LinearEquiv.isometryOfInner
  { toFun := (mulUnit · z), invFun := (mulUnit · z⁻¹)
    map_add' _ _ := ext (by simp [add_mul])
    map_smul' _ _ := ext (by simp)
    left_inv _ := ext (by simp [mul_assoc, ← map_mul])
    right_inv _ := ext (by simp [mul_assoc, ← map_mul]) } fun x y => by
      change S.tr (star (x.val * S.unit z) * (y.val * S.unit z)) = S.tr (star x.val * y.val)
      rw [star_mul, mul_assoc, tr_comm]; simp [mul_assoc, ← map_mul]

@[simp] theorem val_rot : (rot z x).val = x.val * S.unit z := rfl
@[simp] theorem rot_one : rot 1 x = x := ext (by simp)
theorem rot_rot : rot u (rot z x) = rot (z * u) x := ext (by simp [mul_assoc])
theorem mul_rot : x * rot z y = rot z (x * y) := ext (by simp [mul_assoc])
theorem rot_mul_star : rot z x * star y = x * star (rot z⁻¹ y) := ext (by simp [mul_assoc])
@[simp] theorem rot_mul_star_rot : rot z x * star (rot z y) = x * star y := by simp [rot_mul_star, rot_rot]

theorem commute_unit_real (t : ℝ) (a : S.Mat) : Commute (S.unit (Z.real t)) a :=
  funext fun π => by simp [unit_apply, URep.twist_apply, URep.real]

theorem rot_real_mul (t : ℝ) : rot (Z.real t) x * y = rot (Z.real t) (x * y) := ext (by simp [mul_assoc, (commute_unit_real t y.val).eq])
theorem star_rot_real (t : ℝ) : star (rot (Z.real t) x) = rot (Z.real (-t)) (star x) :=
  ext (by simp [← Z.real_neg, (commute_unit_real (-t) (star x.val)).eq])

def shift : S.N →L[ℝ] S.N := √(Z.exp z) • ((rot z : S.N ≃ₗᵢ[ℝ] S.N) : S.N →L[ℝ] S.N)

theorem shift_apply : shift z x = √(Z.exp z) • rot z x := rfl
@[simp] theorem shift_one : shift 1 x = x := by simp [shift_apply]
theorem shift_shift : shift u (shift z x) = shift (z * u) x := by
  simp [shift_apply, rot_rot, smul_smul, Real.sqrt_mul (Z.exp_pos z).le]
theorem mul_shift : x * shift z y = shift z (x * y) := by simp [shift_apply, mul_smul_comm, mul_rot]
@[simp] theorem inner_shift : ⟪shift z x, shift z y⟫ = Z.exp z * ⟪x, y⟫ := by
  simp [shift_apply, inner_smul_left, inner_smul_right, ← mul_assoc, (Z.exp_pos z).le]
@[simp] theorem norm_shift : ‖shift z x‖ = √(Z.exp z) * ‖x‖ := by simp [shift_apply, norm_smul]

def eval : ℝ := τ (shift z (star x))

def ideal : Submodule ℝ S.N := LinearMap.range (LinearMap.mulLeft ℝ x)

structure Minimal (π : S.Zero) (e : S.N) : Prop where
  star_eq : star e = e
  mul_self : e * e = e
  ne_zero : e.val π ≠ 0
  support (ρ : S.Zero) : ρ ≠ π → ρ ≠ π.bar → e.val ρ = 0
  minimal (x : S.N) : star x = x → ∃ c : ℝ, e * x * e = c • e

structure Central (u : S.N) : Prop where
  star_eq : star u = u
  mul_self : u * u = u
  comm (x : S.N) : u * x = x * u

end N

open Classical in
variable (S) in
def classOf (f : Z → ℝ) : S.N := if h : S.cls f ∈ S.finiteClasses then ⟨_, h⟩ else 0

end GaussianFoundations.Zeros.Spectrum
