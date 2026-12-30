import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Defs
namespace SteinbergRankThree.Isogeny.Sheaf
open Filter Matrix
open scoped UpperHalfPlane
variable {ν ν' α P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {τ : Bool → ℍ} (f : Bool) (s t : ν → ℤ) (y z : ℂ) (k : ℤ) (x : Point ν)

theorem ray_apply (f' i) : ray f s y f' i = if f' = f then s i * y else 0 := by by_cases e : f' = f <;> simp [ray, e]

@[simp] theorem ray_same : ray f s y f = fun i => s i * y := by simp [ray]

@[simp] theorem ray_of_ne {f f' : Bool} (n : f' ≠ f) : ray f s y f' = 0 := by simp [ray, n]

@[simp] theorem ray_zero : ray f s 0 = 0 := by ext; simp [ray_apply]

@[simp] theorem ray_zero_left : ray f (0 : ν → ℤ) y = 0 := by ext; simp [ray_apply]

theorem ray_eq_smul : ray f s y = y • ray f s 1 := by ext; simp [ray_apply, mul_comm]

theorem ray_add : ray f s (y + z) = ray f s y + ray f s z := by ext; simp [ray_apply, ite_add_ite, mul_add]

theorem ray_neg : ray f s (-y) = -ray f s y := eq_neg_of_add_eq_zero_left (by simp [← ray_add])

theorem ray_sub : ray f s (y - z) = ray f s y - ray f s z := by simp [sub_eq_add_neg, ray_add, ray_neg]

theorem ray_add_left : ray f (s + t) y = ray f s y + ray f t y := by ext; simp [ray_apply, ite_add_ite, add_mul]

theorem ray_neg_left : ray f (-s) y = -ray f s y := eq_neg_of_add_eq_zero_left (by simp [← ray_add_left])

theorem ray_sub_left : ray f (s - t) y = ray f s y - ray f t y := by simp [sub_eq_add_neg, ray_add_left, ray_neg_left]

theorem ray_smul_left : ray f (k • s) y = ray f s (k * y) := by ext; simp [ray_apply, mul_assoc, mul_left_comm]

namespace Twist
variable (T T' : Twist τ ν)

@[ext] theorem ext {T T' : Twist τ ν} (m : T.M = T'.M) (c : T.c = T'.c) : T = T' := Subtype.ext (Prod.ext m c)

theorem isSymm : (T.M f).IsSymm := T.2 f

@[simp] theorem M_mk (M c h) : (mk M c h : Twist τ ν).M = M := rfl
@[simp] theorem M_zero : (0 : Twist τ ν).M = 0 := rfl
@[simp] theorem M_add : (T + T').M = T.M + T'.M := rfl
@[simp] theorem M_neg : (-T).M = -T.M := rfl
@[simp] theorem M_sub : (T - T').M = T.M - T'.M := rfl
@[simp] theorem M_zsmul : (k • T).M = k • T.M := rfl
@[simp] theorem M_nsmul (k : ℕ) : (k • T).M = k • T.M := rfl
@[simp] theorem M_sum (p : Finset α) (T : α → Twist τ ν) : (∑ a ∈ p, T a).M = ∑ a ∈ p, (T a).M := map_sum (AddMonoidHom.mk' M M_add) ..

@[simp] theorem c_mk (M c h) : (mk M c h : Twist τ ν).c = c := rfl
@[simp] theorem c_zero : (0 : Twist τ ν).c = 0 := rfl
@[simp] theorem c_add : (T + T').c = T.c + T'.c := rfl
@[simp] theorem c_neg : (-T).c = -T.c := rfl
@[simp] theorem c_sub : (T - T').c = T.c - T'.c := rfl
@[simp] theorem c_zsmul : (k • T).c = k • T.c := rfl
@[simp] theorem c_nsmul (k : ℕ) : (k • T).c = k • T.c := rfl
@[simp] theorem c_sum (p : Finset α) (T : α → Twist τ ν) : (∑ a ∈ p, T a).c = ∑ a ∈ p, (T a).c := map_sum (AddMonoidHom.mk' c c_add) ..

@[simp] theorem cls_add : (T + T').cls = T.cls + T'.cls := by ext; simp [cls]
@[simp] theorem cls_zero : (0 : Twist τ ν).cls = 0 := map_zero (AddMonoidHom.mk' cls cls_add)
@[simp] theorem cls_neg : (-T).cls = -T.cls := map_neg (AddMonoidHom.mk' cls cls_add) _
@[simp] theorem cls_sub : (T - T').cls = T.cls - T'.cls := map_sub (AddMonoidHom.mk' cls cls_add) ..
@[simp] theorem cls_zsmul : (k • T).cls = k • T.cls := map_zsmul (AddMonoidHom.mk' cls cls_add) ..
@[simp] theorem cls_nsmul (k : ℕ) : (k • T).cls = k • T.cls := map_nsmul (AddMonoidHom.mk' cls cls_add) ..
@[simp] theorem cls_sum (p : Finset α) (T : α → Twist τ ν) : (∑ a ∈ p, T a).cls = ∑ a ∈ p, (T a).cls := map_sum (AddMonoidHom.mk' cls cls_add) ..

def linear (τ : Bool → ℍ) (f : Bool) (v : ν → ℤ) (a : ℂ) : Twist τ ν :=
  .mk (Pi.single f (vecMulVec v v)) (ray f v a) fun f' => by by_cases e : f' = f <;> simp [e, Matrix.IsSymm]

variable [Fintype ν]

@[simp] theorem deg_add : (T + T').deg f s = T.deg f s + T'.deg f s := by simp [deg, add_mulVec]

@[simp] theorem par_add : (T + T').par f s x = T.par f s x + T'.par f s x := by
  simp [par, lineTwist, add_mul, mul_add, Finset.sum_add_distrib]; ring

def degHom : Twist τ ν →+ ℤ := .mk' (deg · f s) fun _ _ => deg_add ..

noncomputable def parHom : Twist τ ν →+ ℂ := .mk' (par · f s x) fun _ _ => par_add ..

@[simp] theorem deg_zero : (0 : Twist τ ν).deg f s = 0 := map_zero (degHom f s)
@[simp] theorem deg_neg : (-T).deg f s = -T.deg f s := map_neg (degHom f s) _
@[simp] theorem deg_sub : (T - T').deg f s = T.deg f s - T'.deg f s := map_sub (degHom f s) ..
@[simp] theorem deg_zsmul : (k • T).deg f s = k * T.deg f s := map_zsmul (degHom f s) ..
@[simp] theorem deg_nsmul (k : ℕ) : (k • T).deg f s = k * T.deg f s := map_nsmul (degHom f s) ..
@[simp] theorem deg_sum (p : Finset α) (T : α → Twist τ ν) : (∑ a ∈ p, T a).deg f s = ∑ a ∈ p, (T a).deg f s := map_sum (degHom f s) ..

@[simp] theorem par_zero : (0 : Twist τ ν).par f s x = 0 := map_zero (parHom f s x)
@[simp] theorem par_neg : (-T).par f s x = -T.par f s x := map_neg (parHom f s x) _
@[simp] theorem par_sub : (T - T').par f s x = T.par f s x - T'.par f s x := map_sub (parHom f s x) ..
@[simp] theorem par_zsmul : (k • T).par f s x = k * T.par f s x := (map_zsmul (parHom f s x) ..).trans (zsmul_eq_mul ..)
@[simp] theorem par_nsmul (k : ℕ) : (k • T).par f s x = k * T.par f s x := (map_nsmul (parHom f s x) ..).trans (nsmul_eq_mul ..)
@[simp] theorem par_sum (p : Finset α) (T : α → Twist τ ν) : (∑ a ∈ p, T a).par f s x = ∑ a ∈ p, (T a).par f s x := map_sum (parHom f s x) ..

@[simp] theorem deg_zero_right : T.deg f 0 = 0 := by simp [deg]

@[simp] theorem par_zero_right : T.par f 0 x = 0 := by simp [par, lineTwist]

theorem deg_smul_right : T.deg f (k • s) = k ^ 2 * T.deg f s := by
  simp only [deg, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

theorem pair_comm : t ⬝ᵥ T.M f *ᵥ s = s ⬝ᵥ T.M f *ᵥ t := by rw [dotProduct_mulVec, ← mulVec_transpose, T.isSymm f, dotProduct_comm]

theorem deg_add_right : T.deg f (s + t) = T.deg f s + 2 * (s ⬝ᵥ T.M f *ᵥ t) + T.deg f t := by
  simp [deg, mulVec_add, T.pair_comm f s t]; ring

theorem deg_sub_right : T.deg f (s - t) = T.deg f s - 2 * (s ⬝ᵥ T.M f *ᵥ t) + T.deg f t := by
  simp [deg, mulVec_sub, T.pair_comm f s t]; ring

theorem par_smul_right : T.par f (k • s) x = k * T.par f s x := by simp [par, lineTwist, Finset.mul_sum, mul_assoc]

theorem par_add_right : T.par f (s + t) x = T.par f s x + T.par f t x := by simp [par, lineTwist, add_mul, Finset.sum_add_distrib]

theorem par_sub_right : T.par f (s - t) x = T.par f s x - T.par f t x := by simp [par, lineTwist, sub_mul]

theorem par_add_ray : T.par f s (x + ray f t y) = T.par f s x + (s ⬝ᵥ T.M f *ᵥ t : ℤ) * y := by
  simp [par, lineTwist, dotProduct, mulVec, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]; ring

theorem par_shift : T.par f s (x + ray f s y) = T.par f s x + T.deg f s * y := par_add_ray ..

theorem par_add_ray_of_ne {f f' : Bool} (n : f ≠ f') : T.par f s (x + ray f' t y) = T.par f s x := by simp [par, n]

@[fun_prop] theorem differentiable_par {x : P → Point ν} (h : Differentiable ℂ x) : Differentiable ℂ fun p => T.par f s (x p) := by
  unfold par lineTwist; fun_prop

theorem deg_linear (f' v a) : (linear τ f' v a).deg f s = if f = f' then (v ⬝ᵥ s) ^ 2 else 0 := by
  by_cases e : f = f' <;> simp [linear, deg, e, vecMulVec_mulVec, dotProduct_comm s v, sq, -zsmul_eq_mul]

theorem par_linear (f' v a) : (linear τ f' v a).par f s x = if f = f' then (v ⬝ᵥ s : ℤ) * (∑ i, v i * x f i + a) else 0 := by
  by_cases e : f = f' <;> simp [linear, par, lineTwist, e, vecMulVec_apply, dotProduct, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Twist

variable [Fintype ν] [Fintype ν']

@[fun_prop] theorem differentiable_ray {y : P → ℂ} (h : Differentiable ℂ y) : Differentiable ℂ fun p => ray f s (y p) := by
  simp only [ray_eq_smul f s (y _)]; fun_prop

theorem generic_ray {p : Point ν → Prop} (h : ∀ᶠ x in generic (Point ν), p x) :
    ∀ᶠ x in generic (Point ν), ∀ f s, ∀ᶠ y in generic ℂ, p (x + ray f s y) := by
  simp only [eventually_countable_forall]
  exact fun f s => generic_along (by fun_prop) h

namespace Affine
variable (φ : Affine ν ν')

theorem apply (f i) : φ x f i = ∑ j, φ.R f i j * x f j + φ.b f i := rfl

@[fun_prop] theorem differentiable : Differentiable ℂ φ := by unfold toFun; fun_prop

theorem add_ray : φ (x + ray f s y) = φ x + ray f (φ.R f *ᵥ s) y := by
  ext f' i
  by_cases e : f' = f <;> simp [apply, e, mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, add_right_comm]

end Affine

namespace Twist

theorem M_comp (T : Twist τ ν') (φ : Affine ν ν') : (T.comp φ).M f = (φ.R f)ᵀ * T.M f * φ.R f := rfl

@[simp] theorem deg_comp (T : Twist τ ν') (φ : Affine ν ν') : (T.comp φ).deg f s = T.deg f (φ.R f *ᵥ s) := by
  rw [deg, M_comp, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, deg]

@[simp] theorem par_comp (T : Twist τ ν') (φ : Affine ν ν') : (T.comp φ).par f s x = T.par f (φ.R f *ᵥ s) (φ x) := by
  have e {ν : Type} [Fintype ν] (M : Matrix ν ν ℤ) (c x s) :
    lineTwist M c x s = (Int.castRingHom ℂ ∘ s) ⬝ᵥ (M.map (Int.castRingHom ℂ) *ᵥ x + c) := rfl
  have a : (T.comp φ).c f = ((φ.R f).map (Int.castRingHom ℂ))ᵀ *ᵥ ((T.M f).map (Int.castRingHom ℂ) *ᵥ φ.b f + T.c f) := rfl
  have b : φ x f = (φ.R f).map (Int.castRingHom ℂ) *ᵥ x f + φ.b f := rfl
  have c : Int.castRingHom ℂ ∘ (φ.R f *ᵥ s) = _ := funext (RingHom.map_mulVec _ _ _)
  rw [par, par, e, e, a, b, c, ← vecMul_transpose _ (_ ∘ s), ← dotProduct_mulVec]
  simp only [M_comp, Matrix.map_mul, transpose_map, ← mulVec_mulVec, mulVec_add, add_assoc]

theorem add_comp (T T' : Twist τ ν') (φ : Affine ν ν') : (T + T').comp φ = T.comp φ + T'.comp φ := by
  ext1 <;> funext f
  · simp [M_comp, Matrix.mul_add, Matrix.add_mul]
  · exact funext fun _ => par_add ..

theorem sub_comp (T T' : Twist τ ν') (φ : Affine ν ν') : (T - T').comp φ = T.comp φ - T'.comp φ := eq_sub_of_add_eq (by simp [← add_comp])

namespace Has
variable {T T' : Twist τ ν} {g g' : Point ν → ℂ}

theorem cast (h : T.Has g) (e : T = T') : T'.Has g := e ▸ h

theorem line (h : T.Has g) (f s x) : (fun y => g (x + ray f s y)) ∈ Sec (τ f) (T.deg f s) (T.par f s x) := ⟨h.1.comp (by fun_prop), h.2 f s x⟩

theorem zero : T.Has fun _ => 0 := ⟨differentiable_const _, fun _ _ _ => .zero⟩

theorem const (r : ℂ) : (0 : Twist τ ν).Has fun _ => r := ⟨differentiable_const _, fun _ _ _ => by simpa using .const r⟩

theorem add (h : T.Has g) (k : T.Has g') : T.Has fun x => g x + g' x := ⟨h.1.add k.1, fun f s x => (h.2 f s x).add (k.2 f s x)⟩

theorem sub (h : T.Has g) (k : T.Has g') : T.Has fun x => g x - g' x := ⟨h.1.sub k.1, fun f s x => (h.2 f s x).sub (k.2 f s x)⟩

theorem neg (h : T.Has g) : T.Has fun x => -g x := ⟨h.1.neg, fun f s x => (h.2 f s x).neg⟩

theorem mul (h : T.Has g) (k : T'.Has g') : (T + T').Has fun x => g x * g' x :=
  ⟨h.1.mul k.1, fun f s x => by simpa using (h.2 f s x).mul (k.2 f s x)⟩

theorem const_mul (h : T.Has g) (r : ℂ) : T.Has fun x => r * g x := by simpa using (const r).mul h

theorem sum (p : Finset α) {g : α → Point ν → ℂ} (h : ∀ a ∈ p, T.Has (g a)) : T.Has fun x => ∑ a ∈ p, g a x :=
  ⟨.fun_sum fun a m => (h a m).1, fun f s x => .sum p fun a m => (h a m).2 f s x⟩

theorem prod (p : Finset α) {T : α → Twist τ ν} {g : α → Point ν → ℂ} (h : ∀ a ∈ p, (T a).Has (g a)) :
    (∑ a ∈ p, T a).Has fun x => ∏ a ∈ p, g a x :=
  ⟨by simpa [Finset.prod_fn] using! prod_mem (S := entire (Point ν)) fun a m => (h a m).1,
    fun f s x => by simpa using Automorphic.prod p fun a m => (h a m).2 f s x⟩

theorem comp (h : T.Has g) (φ : Affine ν' ν) : (T.comp φ).Has fun x => g (φ x) :=
  ⟨h.1.comp φ.differentiable, fun f s x => by simpa [φ.add_ray] using h.2 f _ (φ x)⟩

theorem sigma (τ : Bool → ℍ) (f : Bool) (v : ν → ℤ) (a : ℂ) : (linear τ f v a).Has fun x => Isogeny.sigma (τ f) (∑ i, v i * x f i + a) := by
  refine ⟨by fun_prop, fun f' s x => ?_⟩
  rcases eq_or_ne f' f with rfl | n
  · simp only [deg_linear, par_linear, ite_true]
    convert (sigma_affine_mem (τ f') (v ⬝ᵥ s) (∑ i, v i * x f' i + a)).2 using 3
    simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]; ring
  · simpa [deg_linear, par_linear, n, n.symm] using .const _

end Has
end Twist

theorem IsMap.entire {ι κ : Type} {V : ι → Twist τ ν} {V' : κ → Twist τ ν} {A} (h : IsMap V V' A) : Entire A := fun k i => (h k i).1
