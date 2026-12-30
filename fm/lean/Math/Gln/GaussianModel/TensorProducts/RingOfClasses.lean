import Gln.GaussianModel.TensorProducts.Classes
import Mathlib.Algebra.Polynomial.AlgebraMap

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset

variable {P P' : Type} [Divisors P] [Divisors P'] {ι : Type*} {u v W : P → ℝ}

theorem cl_congr (h : ∀ p, u p = v p) : cl u = cl v := congrArg cl (funext h)
@[simp] theorem cl_zero : cl (fun _ : P => (0 : ℝ)) = 0 := map_zero cl
theorem cl_add (u v : P → ℝ) : cl (fun p => u p + v p) = cl u + cl v := map_add cl u v
theorem cl_sub (u v : P → ℝ) : cl (fun p => u p - v p) = cl u - cl v := map_sub cl u v
theorem cl_neg (u : P → ℝ) : cl (fun p => -u p) = -cl u := map_neg cl u
theorem cl_mul (c : ℝ) (u : P → ℝ) : cl (fun p => c * u p) = (c : ℂ) • cl u := map_smul cl c u
theorem cl_sum (s : Finset ι) (u : ι → P → ℝ) : cl (fun p => ∑ i ∈ s, u i p) = ∑ i ∈ s, cl (u i) := by rw [← map_sum, sum_fn]

theorem cl_parts (u : P → ℝ) : cl u = cl (fun p => max (u p) 0) - cl fun p => max (-u p) 0 := by
  rw [← cl_sub]; exact cl_congr fun p => (max_zero_sub_max_neg_zero_eq_self _).symm

theorem prod_cl_eq_zero {s : Finset ι} {u : ι → P → ℝ} (d : ∀ i ∈ s, IsDivisor (u i)) (h : ∀ p, ∃ i ∈ s, u i p = 0) : ∏ i ∈ s, cl (u i) = 0 := by
  have e (v : P → ℝ) : cl v = ∑ b : Bool, (bif b then 1 else -1) * cl fun p => max ((bif b then 1 else -1) * v p) 0 := by
    simpa [sub_eq_add_neg] using cl_parts v
  rw [← prod_coe_sort, ← s.equivFin.symm.prod_comp, Fintype.prod_congr _ _ fun _ => e _, Fintype.prod_sum]
  refine sum_eq_zero fun b _ => ?_
  rw [prod_mul_distrib, cl_apart (fun i => ((d _ (coe_mem _)).const_mul _).max .zero) (fun _ _ => le_max_right ..), mul_zero]
  exact fun p => let ⟨i, m, z⟩ := h p; ⟨s.equivFin ⟨i, m⟩, by simp [z]⟩

theorem cl_mul_prod_eq_zero {s : Finset ι} {u : ι → P → ℝ} (w : IsDivisor W) (d : ∀ i ∈ s, IsDivisor (u i)) (h : ∀ p, W p ≠ 0 → ∃ i ∈ s, u i p = 0) :
    cl W * ∏ i ∈ s, cl (u i) = 0 := by
  simpa using prod_cl_eq_zero (s := insertNone s) (u := (Option.elim · W u)) (by simpa [Option.forall] using ⟨w, d⟩)
    fun p => by simpa [Option.exists, or_iff_not_imp_left] using h p

theorem cl_mul_cl (a : IsDivisor u) (b : IsDivisor v) (h : ∀ p, u p = 0 ∨ v p = 0) : cl u * cl v = 0 := by
  simpa using cl_mul_prod_eq_zero (s := {()}) a (fun _ _ => b) fun p n => ⟨(), by simp, (h p).resolve_left n⟩

theorem cl_mul_congr (w : IsDivisor W) (a : IsDivisor u) (b : IsDivisor v) (h : ∀ p, W p ≠ 0 → u p = v p) : cl W * cl u = cl W * cl v := by
  rw [← sub_eq_zero, ← mul_sub, ← cl_sub]
  exact cl_mul_cl w (a.sub b) fun p => or_iff_not_imp_left.2 fun n => sub_eq_zero.2 (h p n)

theorem cl_mul_eq_min (a : IsDivisor u) (b : IsDivisor v) :
    cl u * cl v = cl (fun p => min (u p) (v p)) * (cl u + cl v - cl fun p => min (u p) (v p)) := by
  have := cl_mul_cl (a.sub (a.min b)) (b.sub (a.min b)) (by grind)
  rw [cl_sub, cl_sub] at this
  linear_combination this

namespace Cls

omit [Divisors P] in
theorem real_smul (c : ℝ) (x : MvPolynomial (P → ℝ) ℂ) : c • x = .C (c : ℂ) * x := (algebraMap_smul ℂ c x).symm.trans (MvPolynomial.smul_eq_C_mul ..)

@[elab_as_elim] theorem induction {R : Cls P → Prop} (const : ∀ c, R (algebraMap ℂ _ c)) (add : ∀ x y, R x → R y → R (x + y))
    (mul : ∀ x u, R x → R (x * cl u)) (x : Cls P) : R x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  induction x using MvPolynomial.induction_on with
  | C c => exact mk.commutes (A := MvPolynomial (P → ℝ) ℂ) c ▸ const c
  | add x y a b => rw [map_add]; exact add _ _ a b
  | mul_X x u a => rw [map_mul]; exact mul _ u a

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem algHom_ext {f g : Cls P →ₐ[ℂ] A} (h : ∀ u, f (cl u) = g (cl u)) : f = g := by
  ext x
  induction x using induction <;> simp [*]

section
variable (f : (P → ℝ) →+ A) (smul : ∀ (c : ℝ) u, f (c • u) = (c : ℂ) • f u) (unit : ∀ u ∈ units P, f u = 0)
  (apart : ∀ {k : ℕ} {u : Fin k → P → ℝ}, (∀ i, IsDivisor (u i)) → (∀ i, 0 ≤ u i) → (∀ p, ∃ i, u i p = 0) → ∏ i, f (u i) = 0)

def lift : Cls P →ₐ[ℂ] A := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval f) <| Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (R := ℂ) f)).2 <| by
  rintro _ (_ | _ | m | ⟨a, b, c⟩)
  · simp
  · rw [real_smul]; simp [smul, Algebra.smul_def (R := ℂ) (A := A), -Complex.coe_smul]
  · simpa using unit _ m
  · simpa using apart a b c

@[simp] theorem lift_cl (u) : lift f smul unit @apart (cl u) = f u := MvPolynomial.aeval_X (R := ℂ) f u

end

variable (P) in
def _root_.GaussianTensorProducts.divisors : Submodule ℝ (P → ℝ) := ⟨⟨⟨{u | IsDivisor u}, .add⟩, .zero⟩, fun c _ h => .const_mul h c⟩

theorem exists_lift (f : (P → ℝ) → A) (add : ∀ u v, IsDivisor u → IsDivisor v → f (u + v) = f u + f v)
    (smul : ∀ (c : ℝ) u, IsDivisor u → f (c • u) = (c : ℂ) • f u) (unit : ∀ u ∈ units P, f u = 0)
    (apart : ∀ {k : ℕ} {u : Fin k → P → ℝ}, (∀ i, IsDivisor (u i)) → (∀ i, 0 ≤ u i) → (∀ p, ∃ i, u i p = 0) → ∏ i, f (u i) = 0) :
    ∃ F : Cls P →ₐ[ℂ] A, ∀ u, IsDivisor u → F (cl u) = f u := by
  obtain ⟨π, h⟩ := (divisors P).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have e {u} (d : IsDivisor u) : (π u).1 = u := congrArg Subtype.val (LinearMap.congr_fun h ⟨u, d⟩)
  refine ⟨lift (.mk' (fun u => f (π u)) fun u v => by simpa using add _ _ (π u).2 (π v).2) (fun c u => by simpa using smul c _ (π u).2)
    (fun u m => by simpa [e (.of_unit m)] using unit u m) fun a b c => by simpa [e (a _)] using apart a b c, fun u d => by simp [e d]⟩

end Cls

def Cls.conj : Cls P →+* Cls P := Ideal.Quotient.lift _ (Cls.mk.toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))) <|
  Ideal.span_le (I := RingHom.ker (Cls.mk.toRingHom.comp (MvPolynomial.map (starRingEnd ℂ)))).2 fun x h => by
    refine Eq.trans (congrArg Cls.mk ?_) (Relation.mk_eq h)
    cases h <;> simp [Cls.real_smul]

theorem Cls.conj_cl (u : P → ℝ) : Cls.conj (cl u) = cl u := congrArg Cls.mk (MvPolynomial.map_X _ u)

theorem Cls.conj_algebraMap (c : ℂ) : Cls.conj (algebraMap ℂ (Cls P) c) = algebraMap ℂ _ (star c) :=
  congrArg Cls.mk (MvPolynomial.map_C (σ := P → ℝ) (starRingEnd ℂ) c)

instance : StarRing (Cls P) where
  star := Cls.conj
  star_involutive x := by induction x using Cls.induction <;> simp_all [Cls.conj_cl, Cls.conj_algebraMap]
  star_mul x y := (map_mul _ x y).trans (mul_comm ..)
  star_add := map_add _

instance : StarModule ℂ (Cls P) := ⟨fun c x => by
  rw [Algebra.smul_def, Algebra.smul_def, star_mul']; exact congrArg (· * _) (Cls.conj_algebraMap c)⟩

@[simp] theorem star_cl (u : P → ℝ) : star (cl u) = cl u := Cls.conj_cl u

structure IsMap (f : P' → P) : Prop where
  convex {u : P → ℝ} : IsConvex u → IsConvex fun p => u (f p)
  unit {u : P → ℝ} : u ∈ units P → (fun p => u (f p)) ∈ units P'

namespace IsMap
variable {f : P' → P} (h : IsMap f)
include h

theorem dominates (d : Dominates W u) : Dominates (fun p => W (f p)) fun p => u (f p) := ⟨h.convex d.1, h.convex d.2⟩

theorem divisor : IsDivisor u → IsDivisor fun p => u (f p) | ⟨_, d⟩ => ⟨_, h.dominates d⟩

def pull : Cls P →ₐ[ℂ] Cls P' := Cls.lift (.mk' (fun u => cl fun p => u (f p)) fun _ _ => cl_add ..) (fun _ _ => cl_mul ..) (fun _ m => cl_unit (h.unit m))
  fun a b c => cl_apart (fun i => h.divisor (a i)) (fun i _ => b i _) fun _ => c _

@[simp] theorem pull_cl (u : P → ℝ) : h.pull (cl u) = cl fun p => u (f p) := Cls.lift_cl ..

theorem pull_star (x : Cls P) : h.pull (star x) = star (h.pull x) := by
  induction x using Cls.induction <;> simp [← algebraMap_star_comm, *]

end IsMap

variable (P) in
def grade (k : ℕ) : Submodule ℂ (Cls P) := .span ℂ (cl '' {u | IsDivisor u}) ^ k

theorem cl_mem_grade (h : IsDivisor u) : cl u ∈ grade P 1 := by rw [grade, pow_one]; exact Submodule.subset_span ⟨u, h, rfl⟩

theorem one_mem_grade : 1 ∈ grade P 0 := Submodule.one_le.1 le_rfl

theorem mul_mem_grade {j k x y} (a : x ∈ grade P j) (b : y ∈ grade P k) : x * y ∈ grade P (j + k) := by
  rw [grade, pow_add]; exact Submodule.mul_mem_mul a b

theorem prod_mem_grade {s : Finset ι} {u : ι → P → ℝ} (h : ∀ i ∈ s, IsDivisor (u i)) : ∏ i ∈ s, cl (u i) ∈ grade P #s := by
  induction s using cons_induction with
  | empty => exact one_mem_grade
  | cons i s n ih => rw [forall_mem_cons] at h; rw [prod_cons, card_cons, mul_comm]; exact mul_mem_grade (ih h.2) (cl_mem_grade h.1)

def Cls.spread : Cls P →ₐ[ℂ] Polynomial (Cls P) := Cls.lift (.mk' (fun u => .C (cl u) * .X) fun _ _ => by simp [add_mul])
  (fun c u => by rw [AddMonoidHom.mk'_apply, map_smul, ← Complex.coe_smul, ← Polynomial.smul_C, smul_mul_assoc]) (fun _ m => by simp [cl_unit m])
  fun a b c => by simp only [AddMonoidHom.mk'_apply, prod_mul_distrib, ← map_prod, cl_apart a b c, map_zero, zero_mul]

@[simp] theorem Cls.spread_cl (u : P → ℝ) : Cls.spread (cl u) = .C (cl u) * .X := Cls.lift_cl ..

theorem Cls.spread_of_mem {k x} (h : x ∈ grade P k) : Cls.spread x = .C x * .X ^ k := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap c => simp
  | add _ _ _ _ _ a b => simp [a, b, add_mul]
  | mem_mul m h k x _ e =>
    suffices Cls.spread m = .C m * .X by rw [map_mul, map_mul, e, this, pow_succ]; ring
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨u, -, rfl⟩ := h; simp
    | zero => simp
    | add _ _ _ _ a b => simp [a, b, add_mul]
    | smul c _ _ a => rw [map_smul, a, ← Polynomial.smul_C, smul_mul_assoc]

def Cls.part (k : ℕ) : Cls P →ₗ[ℂ] Cls P := (Polynomial.lcoeff (Cls P) k).restrictScalars ℂ ∘ₗ Cls.spread.toLinearMap

theorem Cls.part_of_mem {k x} (h : x ∈ grade P k) (j) : Cls.part j x = if j = k then x else 0 := by simp [Cls.part, Cls.spread_of_mem h]

end GaussianTensorProducts
