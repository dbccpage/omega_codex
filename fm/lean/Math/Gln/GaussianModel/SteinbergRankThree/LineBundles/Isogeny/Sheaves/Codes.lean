import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Classes
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.RiemannRoch
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter Matrix
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ν' ι α : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [Fintype α] {τ : Bool → ℍ}

namespace Code

abbrev Form (ν : Type) := (ν → ℤ) × ℂ

variable (f : Bool) (s : ν → ℤ) (l c : Form ν) (T T' : Twist τ ν) (e : Bool) (t : ν → ℤ) (x : Point ν)

def eval : ℂ := ∑ i, l.1 i * x f i + l.2

def rate : ℤ := if e = f then l.1 ⬝ᵥ t else 0

@[fun_prop] theorem differentiable_eval : Differentiable ℂ (eval f l) := by unfold eval; fun_prop

theorem eval_add : eval f (l + c) x = eval f l x + eval f c x := by simp [eval, add_mul, Finset.sum_add_distrib]; ring

theorem eval_const (a : ℂ) : eval f (0, a) x = a := by simp [eval]

theorem rate_add : rate f (l + c) e t = rate f l e t + rate f c e t := by unfold rate; split <;> simp

theorem rate_const (a : ℂ) : rate f (0, a) e t = 0 := by simp [rate]

theorem eval_ray (y : ℂ) : eval f l (x + ray e t y) = rate f l e t * y + eval f l x := by
  obtain rfl | n := eq_or_ne e f
  · simp [eval, rate, ray, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]; ring
  · simp [eval, rate, ray, n]

variable (τ) in
def square : Twist τ ν := .mk (Pi.single f (vecMulVec l.1 l.1)) (ray f l.1 l.2) fun e => by
  obtain rfl | n := eq_or_ne e f <;> simp [Matrix.IsSymm, *]

theorem deg_square : (square τ f l).deg e t = rate f l e t ^ 2 := by
  obtain rfl | n := eq_or_ne e f
  · simp [square, Twist.deg, Twist.M, Twist.mk, rate, vecMulVec_mulVec, sq, dotProduct_comm t, -zsmul_eq_mul]
  · simp [square, Twist.deg, Twist.M, Twist.mk, rate, n]

theorem par_square : (square τ f l).par e t x = rate f l e t * eval f l x := by
  obtain rfl | n := eq_or_ne e f
  · simp only [square, Twist.par, Twist.M, Twist.c, Twist.mk, rate, lineTwist, ray, Pi.single_eq_same, ite_true, dotProduct, eval,
      vecMulVec_apply, Int.cast_mul, Int.cast_sum, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [square, Twist.par, Twist.M, Twist.c, Twist.mk, rate, lineTwist, ray, n]

private theorem deg_add : (T + T').deg e t = T.deg e t + T'.deg e t := by
  change t ⬝ᵥ (T.M e + T'.M e) *ᵥ t = _; simp [add_mulVec, Twist.deg]

private theorem par_add : (T + T').par e t x = T.par e t x + T'.par e t x := by
  change lineTwist (T.M e + T'.M e) (T.c e + T'.c e) _ _ = _
  simp [Twist.par, lineTwist, add_mul, mul_add, Finset.sum_add_distrib]; ring

private theorem deg_sub : (T - T').deg e t = T.deg e t - T'.deg e t := by rw [eq_sub_iff_add_eq, ← deg_add, sub_add_cancel]

private theorem par_sub : (T - T').par e t x = T.par e t x - T'.par e t x := by rw [eq_sub_iff_add_eq, ← par_add, sub_add_cancel]

private theorem deg_smul (n : ℤ) : (n • T).deg e t = n * T.deg e t :=
  map_zsmul (AddMonoidHom.mk' (fun T : Twist τ ν => T.deg e t) fun _ _ => deg_add ..) n T

private theorem par_smul (n : ℤ) : (n • T).par e t x = n * T.par e t x :=
  (map_zsmul (AddMonoidHom.mk' (fun T : Twist τ ν => T.par e t x) fun _ _ => par_add ..) n T).trans (zsmul_eq_mul ..)

theorem deg_comp (T : Twist τ ν') (φ : Affine ν ν') : (T.comp φ).deg e t = T.deg e (φ.R e *ᵥ t) := by
  change t ⬝ᵥ ((φ.R e)ᵀ * T.M e * φ.R e) *ᵥ t = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl

private theorem par_eq : T.par e t x = (fun i => (t i : ℂ)) ⬝ᵥ ((T.M e).map (↑) *ᵥ x e + T.c e) := rfl

theorem par_comp (T : Twist τ ν') (φ : Affine ν ν') : (T.comp φ).par e t x = T.par e (φ.R e *ᵥ t) (φ x) := by
  let R : Matrix ν' ν ℂ := (φ.R e).map (↑)
  have a : ((T.comp φ).M e).map ((↑) : ℤ → ℂ) = Rᵀ * (T.M e).map ((↑) : ℤ → ℂ) * R := by
    ext; simp [Twist.comp, Twist.M, Twist.mk, mul_apply, R]
  have b : (T.comp φ).c e = Rᵀ *ᵥ ((T.M e).map (↑) *ᵥ φ.b e + T.c e) := rfl
  have c : (fun i => ((φ.R e *ᵥ t) i : ℂ)) = R *ᵥ fun i => (t i : ℂ) := by ext; simp [mulVec, dotProduct, R]
  have d : φ x e = R *ᵥ x e + φ.b e := rfl
  rw [par_eq, par_eq, a, b, c, d, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add, dotProduct_mulVec, vecMul_transpose, mulVec_add, add_assoc]

open Classical in
def slide : Affine ν ν := ⟨1 + Pi.single f (vecMulVec s l.1), ray f s l.2⟩

@[simp] theorem slide_apply : slide f s l x = x + ray f s (eval f l x) := by
  classical
  ext e i
  obtain rfl | n := eq_or_ne e f
  · simp [slide, Affine.toFun, ray, eval, add_mul, mul_add, Finset.sum_add_distrib, one_apply, vecMulVec_apply, Finset.mul_sum, mul_assoc, add_assoc]
  · simp [slide, Affine.toFun, ray, one_apply, n]

theorem slide_mulVec : (slide f s l).R e *ᵥ t = t + rate f l e t • s := by
  obtain rfl | n := eq_or_ne e f
  · ext; simp [slide, rate, add_mulVec, vecMulVec_mulVec, mul_comm]
  · simp [slide, rate, n]

def parForm : Form ν := (s ᵥ* T.M f, ∑ i, s i * T.c f i)

theorem eval_parForm : eval f (parForm f s T) x = T.par f s x := by
  simp only [eval, parForm, Twist.par, lineTwist, vecMul, dotProduct, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem swap : t ⬝ᵥ T.M f *ᵥ s = s ⬝ᵥ T.M f *ᵥ t := by
  rw [dotProduct_mulVec, ← mulVec_transpose, show (T.M f)ᵀ = T.M f from T.2 f, dotProduct_comm]

theorem deg_slide : (T.comp (slide f s l)).deg e t = T.deg e t + 2 * rate f l e t * rate f (parForm f s T) e t + T.deg f s * rate f l e t ^ 2 := by
  rw [deg_comp, slide_mulVec]
  obtain rfl | n := eq_or_ne e f
  · generalize rate e l e t = m
    simp only [Twist.deg, rate, parForm, ite_true, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      ← dotProduct_mulVec, swap e s T t, smul_eq_mul]; ring
  · simp [rate, n]

theorem par_slide : (T.comp (slide f s l)).par e t x =
    T.par e t x + rate f (parForm f s T) e t * eval f l x + rate f l e t * (T.par f s x + T.deg f s * eval f l x) := by
  have a (m : ℤ) x : T.par e (t + m • s) x = T.par e t x + m * T.par e s x := by
    simp [Twist.par, lineTwist, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [par_comp, slide_mulVec, slide_apply, a]
  simp only [← eval_parForm, eval_ray]
  obtain rfl | n := eq_or_ne e f
  · simp only [rate, parForm, ite_true, Twist.deg, ← dotProduct_mulVec, swap e s T t]; ring
  · simp [rate, n, n.symm]

def twist (n : ℤ) (c l : Form ν) (T : Twist τ ν) : Twist τ ν :=
  T.comp (slide f s l) + ((n - 1) • square τ f l + square τ f (l + c) - square τ f c)

theorem has_one {n : ℤ} : (T - twist f s n c (0, 0) T).Has fun _ => 1 := ⟨by fun_prop, fun e t x => by
  simp only [twist, deg_sub, deg_add, deg_smul, deg_square, deg_slide, par_sub, par_add, par_smul, par_square, par_slide, rate_add, rate_const,
    eval_add, eval_const]
  simp [Automorphic]⟩

theorem exists_spanning {n : ℤ} (p : 0 < T.deg f s + n) : ∃ (d : ℕ) (W : Fin d → Twist τ ν) (L : Point ν → Fin d → ℂ → ℂ),
    (∀ x k, L x k ∈ Sec (τ f) (T.deg f s + n) (T.par f s x + eval f c x)) ∧
    (∀ᶠ x in generic (Point ν), ∀ g ∈ Sec (τ f) (T.deg f s + n) (T.par f s x + eval f c x), ∃ r : Fin d → ℂ, ∀ y, g y = ∑ k, L x k y * r k) ∧
    ∀ l k, (twist f s n c l T - W k).Has fun x => L x k (eval f l x) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le p.le
  have : NeZero d := ⟨by omega⟩
  let : DecidableEq (Fin d) := fun _ _ => Classical.propDecidable _
  let b := parForm f s T + c
  have hb x : T.par f s x + eval f c x = eval f b x := by rw [eval_add, eval_parForm]
  obtain ⟨z, ap, hz, -⟩ := exists_apart_sum (τ f) (Fin d) (eval f b 0) Set.countable_empty
  have hc (k : Fin d) : (({k}ᶜ : Finset (Fin d)).card : ℤ) = T.deg f s + n - 1 := by
    simp only [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega
  have hs (k : Fin d) : ∑ j ∈ {k}ᶜ, z j = ∑ j, z j - z k := by rw [← Finset.sum_compl_add_sum {k}]; simp
  simp only [hb]
  refine ⟨d, fun k => T + square τ f (0, 0) - square τ f (b + (0, ∑ j, z j - z k)),
    fun x k y => Isogeny.sigma (τ f) (y + eval f (b + (0, ∑ j, z j - z k)) x) * ∏ j ∈ {k}ᶜ, Isogeny.sigma (τ f) (y - z j), fun x k => ?_, ?_,
    fun l k => ⟨by fun_prop, fun e t x => ?_⟩⟩
  · refine Sec.cast (Sec.mul (sigma_add_mem ..) (prod_sigma_mem ..)) (by rw [hc]; ring) ?_
    rw [eval_add f b, eval_const, hs]; ring
  · filter_upwards [generic_ne_zero (f := fun x => Isogeny.sigma (τ f) (∑ j, z j + eval f b x)) (by fun_prop)
      fun h => sigma_ne_zero hz (congrFun h 0)] with x hx g hg
    refine ⟨fun k => g (z k) / (Isogeny.sigma (τ f) (∑ j, z j + eval f b x) * ∏ j ∈ {k}ᶜ, Isogeny.sigma (τ f) (z k - z j)), fun y => ?_⟩
    rw [Sec.eq_sum_lagrange hg ap (by simp [hd]) (mt sigma_eq_zero.2 hx) y]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lagrange, eval_add f b, eval_const, show y - z k + (∑ j, z j + eval f b x) = y + (eval f b x + (∑ j, z j - z k)) by ring]; ring
  · have := (sigma_affine_mem (τ f) (rate f (l + b) e t) (eval f (l + b) x + (∑ j, z j - z k))).2.mul
      (.prod {k}ᶜ fun j _ => (sigma_affine_mem (τ f) (rate f l e t) (eval f l x - z j)).2)
    obtain rfl | ne := eq_or_ne e f
    · convert this using 1
      · simp only [twist, deg_sub, deg_add, deg_smul, deg_square, deg_slide, rate_add, rate_const, Finset.sum_const, nsmul_eq_mul, hc, b]; ring
      · have hc : (({k}ᶜ : Finset (Fin d)).card : ℂ) = T.deg e s + n - 1 := by exact_mod_cast hc k
        simp only [twist, par_sub, par_add, par_smul, par_square, par_slide, rate_add, rate_const, eval_add, eval_const, eval_parForm, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, hs, b]; push_cast; ring
      · ext y
        simp only [eval_ray, add_sub_assoc]
        simp only [rate_add, rate_const, eval_add, eval_const]; congr 2; push_cast; ring
    · simp only [twist, deg_sub, deg_add, deg_smul, deg_square, deg_slide, par_sub, par_add, par_smul, par_square, par_slide, eval_ray, rate, ne, ite_false]
      simp [Automorphic]

end Code

open Code in
theorem exists_code [Complete K] (V : ι → Twist τ ν) (f s) {n : ℤ} (p : ∀ i, 0 < (V i).deg f s + n) (c : Code.Form ν) (y : α → Code.Form ν) :
    ∃ U : Subsheaf K ν (α × ι), Algebraic (fun q : α × ι => Code.twist f s n c (y q.1) (V q.2)) U ∧
      ∀ᶠ x in generic (Point ν), U.at x = values (sections V (⊤ : Subsheaf K ν ι) f s x n (eval f c x)) fun j => eval f (y j) x := by
  classical
  choose d W L mem span has using fun i => exists_spanning f s c (V i) (p i)
  let A x : Matrix (α × ι) (Σ i, Fin (d i)) ℂ := fun q k => if q.2 = k.1 then L k.1 x k.2 (eval f (y q.1) x) else 0
  have a : IsMap (fun k : Σ i, Fin (d i) => W k.1 k.2) (fun q : α × ι => Code.twist f s n c (y q.1) (V q.2)) A := by
    rintro ⟨j, i⟩ ⟨i', k⟩
    obtain rfl | ne := eq_or_ne i i'
    · simpa [A] using has i (y j) k
    · simp [A, ne, Twist.Has, Automorphic]
  refine ⟨image A ⊤, algebraic_top.image a, ?_⟩
  filter_upwards [at_image (⊤ : Subsheaf K ν _) fun q k => (a q k).1, at_top (K := K) (ι := Σ i, Fin (d i)), sections_top (K := K) V,
    eventually_all.2 span] with x h₁ h₂ h₃ h₄
  ext w
  rw [h₁, h₂, isSpace_sections.mem_values, h₃]
  constructor
  · rw [mem_mapC]; rintro ⟨v, -, rfl⟩
    refine ⟨∑ k : Σ i, Fin (d i), fun y i => (if i = k.1 then L k.1 x k.2 y else 0) • v k, sum_mem fun k _ => Submodule.subset_span
      ⟨fun i y => if i = k.1 then L k.1 x k.2 y else 0, v k, fun i => ?_, rfl⟩, by ext q; rw [matAct_apply]; simp [A]⟩
    obtain rfl | ne := eq_or_ne i k.1
    · simpa using mem _ x k.2
    · simp only [ne, ite_false]; exact zero_mem _
  · rintro ⟨φ, h, rfl⟩
    induction h using Submodule.span_induction with
    | mem φ h =>
      obtain ⟨g, v, hg, rfl⟩ := h
      choose r hr using fun i => h₄ i _ (hg i)
      refine (mem_mapC _).2 ⟨fun k => r k.1 k.2 • v, mem_top, ?_⟩
      ext q; rw [matAct_apply]; simp [A, Fintype.sum_sigma, hr, Finset.sum_smul, mul_smul]
    | zero => exact zero_mem _
    | add _ _ _ _ h k => exact add_mem h k
    | smul r _ _ h => exact SMulMemClass.smul_mem r h
