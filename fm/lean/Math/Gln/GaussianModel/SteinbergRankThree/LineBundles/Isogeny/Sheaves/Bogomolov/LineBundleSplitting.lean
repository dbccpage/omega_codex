import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Codes
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.IntegerLineCone
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Twists
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Bogomolov
open GaussianFoundations Lin.Sub Filter Matrix
open Code (eval rate slide square)
open scoped UpperHalfPlane
variable {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {f : Bool} {t : ν → ℤ} {Z M : Cls ν} {D : ℕ}

abbrev real (v : ν → ℤ) : ν → ℝ := fun i => v i

theorem real_add (v w : ν → ℤ) : real (v + w) = real v + real w := funext fun _ => Int.cast_add ..

theorem real_neg (v : ν → ℤ) : real (-v) = -real v := funext fun _ => Int.cast_neg _

open Classical in
def times (D : ℕ) : Affine ν ν := ⟨fun _ => diagonal fun _ => D, 0⟩

theorem times_apply (x : Point ν) : (times D).toFun x = (D : ℂ) • x := by
  classical
  ext; simp [times, Affine.toFun, diagonal_apply]

theorem times_onto (h : D ≠ 0) : (times (ν := ν) D).toFun.Surjective := fun x => ⟨(D : ℂ)⁻¹ • x, by simp [times_apply, h]⟩

theorem slide_onto {l : Code.Form ν} (h : l.1 ⬝ᵥ t + 1 ≠ 0) : (slide f t l).toFun.Surjective := fun x => by
  have h : ((l.1 ⬝ᵥ t : ℤ) + 1 : ℂ) ≠ 0 := mod_cast h
  refine ⟨x + ray f t (-eval f l x / ((l.1 ⬝ᵥ t : ℤ) + 1)), ?_⟩
  rw [Code.slide_apply, Code.eval_ray, add_assoc, ← ray_add, add_eq_left, ← ray_zero f t]
  congr 1; simp only [rate, ite_true]; field_simp; ring

def back (φ : Affine ν ν) (M : Cls ν) : Cls ν := fun f => ((φ.R f).map ((↑) : ℤ → ℝ))ᵀ * M f * (φ.R f).map ((↑) : ℤ → ℝ)

theorem cls_comp (T : Twist τ ν) (φ : Affine ν ν) : (T.comp φ).cls = back φ T.cls := by
  ext; simp [back, Twist.cls, Twist.M_comp, mul_apply]

theorem back_times : back (times D) M = (D : ℝ) ^ 2 • M := by
  classical
  ext; simp [back, times]; ring

theorem swap {A : Matrix ν ν ℝ} (h : A.IsSymm) (a b : ν → ℝ) : a ⬝ᵥ A *ᵥ b = b ⬝ᵥ A *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

theorem symm (z : Z.Nonneg) (f) : (Z f).IsSymm := (z f).1

theorem deg_line (M : Cls ν) (f) (v : ν → ℝ) : M.deg (.line f v) = v ⬝ᵥ M f *ᵥ v := by
  simp only [deg_line_eq, dotProduct, mulVec, Finset.mul_sum]; congr! 2; ring

theorem against_square (l : Code.Form ν) : against Z (square τ f l).cls = real l.1 ⬝ᵥ Z f *ᵥ real l.1 := by
  rw [← deg_line, deg_swap, against_apply]; congr 1; ext e i j
  obtain rfl | n := eq_or_ne e f <;> simp [square, Twist.cls, Cls.line, vecMulVec_apply, *]

theorem against_slide (z : Z.Nonneg) (m : (M f).IsSymm) (l : Code.Form ν) : against Z (back (slide f t l) M) =
    against Z M + 2 * (real l.1 ⬝ᵥ Z f *ᵥ M f *ᵥ real t) + M.deg (.line f (real t)) * (real l.1 ⬝ᵥ Z f *ᵥ real l.1) := by
  classical
  have a : ((slide f t l).R f).map ((↑) : ℤ → ℝ) = 1 + vecMulVec (real t) (real l.1) := by
    ext; simp [slide, one_apply, vecMulVec_apply]
  have b : (slide f t l).R (!f) = 1 := by simp [slide]
  have c (g : Bool → ℝ) : ∑ e, g e = g f + g (!f) := by cases f <;> simp [add_comm]
  simp only [deg_line, against_apply]
  simp only [Cls.deg, c, back, a, b]
  generalize real t = s, real l.1 = v
  have e : s ᵥ* M f = M f *ᵥ s := by rw [← mulVec_transpose, m.eq]
  have e' (u) : u ᵥ* Z f = Z f *ᵥ u := by rw [← mulVec_transpose, (symm z f).eq]
  simp [Matrix.add_mul, Matrix.mul_add, vecMulVec_mul, mul_vecMulVec, e, e', swap (symm z f) (M f *ᵥ s) v, add_mulVec, vecMulVec_mulVec,
    dotProduct_comm (M f *ᵥ s) s]
  ring

variable (V : ι → Twist τ ν) (f t) (n : ℤ) (w : ν → ℤ) (D)

structure Frame where
  κ : Type
  [fintype : Fintype κ]
  W : κ → Twist τ ν
  E : Point ν → ℂ → Matrix ι κ ℂ
  ne_zero : D ≠ 0
  odd (v : ν → ℤ) : v ⬝ᵥ t + 1 ≠ 0
  pos (i) : 0 < (V i).deg f t + n
  mem (x i k) : (E x · i k) ∈ Sec (τ f) ((V i).deg f t + n) ((V i).par f t ((times D).toFun x) + eval f (w, 0) ((times D).toFun x))
  onto (x) {g : ι → ℂ → ℂ} : (∀ i, g i ∈ Sec (τ f) ((V i).deg f t + n) ((V i).par f t ((times D).toFun x) + eval f (w, 0) ((times D).toFun x))) →
    ∃ r : κ → ℂ, ∀ y i, ∑ k, E x y i k * r k = g i y
  injective (x r) : (∀ y, E x y *ᵥ r = 0) → r = 0
  isMap (l) : IsMap W (fun i => (Code.twist f t n (w, 0) l (V i)).comp (times D)) fun x => E x (eval f l ((times D).toFun x))
  deg (Z : Cls ν) : ∑ k, against Z (W k).cls = D ^ 2 * ∑ i, (((V i).deg f t + n) * against Z (V i).cls -
    ((V i).cls f *ᵥ real t + real w) ⬝ᵥ Z f *ᵥ ((V i).cls f *ᵥ real t + real w))

attribute [instance] Frame.fintype

variable {V f t n D}

theorem eval_times (l : Code.Form ν) (x) : eval f l ((times D).toFun x) = D * eval f (l.1, 0) x + l.2 := by
  simp [eval, times_apply, Finset.mul_sum, mul_left_comm]

theorem rate_times (l : Code.Form ν) (e s) : rate f l e ((times D).R e *ᵥ s) = D * rate f l e s := by
  simp [rate, times, dotProduct, Finset.mul_sum, mul_left_comm]

private theorem exists_basis (T : Twist τ ν) {d : ℕ} (hd : T.deg f t + n = d) (p : 0 < d) (h : d ∣ D) : ∃ W : Twist τ ν,
    (∀ l k, ((Code.twist f t n (w, 0) l T).comp (times D) - W).Has fun x =>
      secBasis (τ f) d (T.par f t ((times D).toFun x) + eval f (w, 0) ((times D).toFun x)) k (eval f l ((times D).toFun x))) ∧
    ∀ Z, d * against Z W.cls = D ^ 2 * (d * against Z T.cls - (T.cls f *ᵥ real t + real w) ⬝ᵥ Z f *ᵥ (T.cls f *ᵥ real t + real w)) := by
  obtain ⟨m, rfl⟩ := h
  obtain rfl := eq_sub_of_add_eq' hd
  have nz : (d : ℂ) ≠ 0 := mod_cast p.ne'
  let b := Code.parForm f t T + (w, 0)
  let q : Code.Form ν := ((m : ℤ) • b.1, b.2 / d)
  have hq (x) : eval f (w, 0) ((times (d * m)).toFun x) = d * eval f q x - T.par f t ((times (d * m)).toFun x) := by
    rw [eq_sub_iff_add_eq', ← Code.eval_parForm, ← Code.eval_add, eval_times]
    simp only [eval, q, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, b]; push_cast; field_simp; ring
  have hr (e s) : rate f (w, 0) e ((times (d * m)).R e *ᵥ s) = d * rate f q e s - rate f (Code.parForm f t T) e ((times (d * m)).R e *ᵥ s) := by
    rw [eq_sub_iff_add_eq', ← Code.rate_add, rate_times]
    simp only [rate, q, smul_dotProduct, smul_eq_mul, b]; split <;> push_cast <;> ring
  refine ⟨T.comp (times (d * m)) - d • square τ f q, fun l k => ⟨by unfold secBasis; fun_prop, fun e s x => ?_⟩, fun Z => ?_⟩
  · rw [Twist.deg_sub, Twist.par_sub, Twist.deg_comp, Twist.par_comp]
    simp only [Code.twist, Twist.deg_add, Twist.par_add, Code.deg_slide, Code.par_slide]
    simp only [Twist.deg_sub, Twist.deg_add, Twist.deg_zsmul, Twist.deg_nsmul, Code.deg_square, Twist.deg_comp, Twist.par_sub, Twist.par_add, Twist.par_zsmul,
      Twist.par_nsmul, Code.par_square, Twist.par_comp, Code.rate_add, Code.eval_add, hq, hr, secBasis, add_sub_cancel, mul_div_cancel_left₀ _ nz]
    simp only [Affine.add_ray, Code.eval_ray]
    obtain rfl | ne := eq_or_ne e f
    · convert ((secBasis_mem (τ e) d 0 k).2.shift (eval e l ((times (d * m)).toFun x) + eval e q x)).scale
        (rate e l e ((times (d * m)).R e *ᵥ s) + rate e q e s) using 1
      · ring
      · push_cast; ring
      · ext y; unfold secBasis; congr 1; push_cast; ring
    · simp [rate, ne, Automorphic]
  · have : real q.1 = (m : ℝ) • (T.cls f *ᵥ real t + real w) := by
      ext i; simp [real, q, b, Code.parForm, ← mulVec_transpose, (T.isSymm f).eq, mulVec, dotProduct, Twist.cls, mul_add]
    simp only [Twist.cls_sub, Twist.cls_nsmul, map_sub, map_nsmul, cls_comp, back_times, map_smul, against_square, this, mulVec_smul, dotProduct_smul,
      smul_dotProduct]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring

theorem exists_frame (even : ∀ j, Even (t j)) (p : ∀ i, 0 < (V i).deg f t + n) : ∀ᶠ k : ℕ in atTop, Nonempty (Frame f t k.factorial V n w) := by
  classical
  choose d hd using fun i => Int.eq_ofNat_of_zero_le (p i).le
  have pos i : 0 < d i := by have := p i; have := hd i; omega
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop (d i)] with k hk
  choose W has deg using fun i => exists_basis w (V i) (hd i) (pos i) (Nat.dvd_factorial (pos i) (hk i))
  let c i x := (V i).par f t ((times k.factorial).toFun x) + eval f (w, 0) ((times k.factorial).toFun x)
  refine ⟨Σ i, Fin (d i), fun q => W q.1, fun x y i q => if i = q.1 then secBasis (τ f) (d q.1) (c q.1 x) q.2 y else 0, k.factorial_ne_zero,
    fun v => ?_, p, fun x i q => ?_, fun x g h => ?_, fun x r h => ?_, fun l i q => ?_, fun Z => ?_⟩
  · obtain ⟨r, h⟩ : Even (v ⬝ᵥ t) := Finset.even_sum _ fun j _ => (even j).mul_left _
    omega
  · obtain rfl | ne := eq_or_ne i q.1
    · simpa [hd] using secBasis_mem (τ f) (d q.1) (c q.1 x) q.2
    · simp only [ne, ite_false]; exact zero_mem _
  · simp only [hd, ← span_secBasis _ (pos _), Submodule.mem_span_range_iff_exists_fun] at h
    choose r h using h
    exact ⟨fun q => r q.1 q.2, fun y i => by simp [Fintype.sum_sigma, ← h, mul_comm, c]⟩
  · ext ⟨i, j⟩
    refine Fintype.linearIndependent_iff.1 (secBasis_independent (τ f) (d i) (c i x)) (r ⟨i, ·⟩) (funext fun y => ?_) j
    simpa [mulVec, dotProduct, Fintype.sum_sigma, mul_comm] using congrFun (h y) i
  · obtain rfl | ne := eq_or_ne i q.1
    · simpa using has q.1 l q.2
    · simpa [ne] using Twist.Has.zero
  · simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, deg, Finset.mul_sum, ← Int.cast_add, hd, Int.cast_natCast]
