import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.OddTheta
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix
open scoped UpperHalfPlane
variable {τ : ℍ} {ι κ α : Type*} [Fintype ι] [Fintype κ] {M N : Matrix ι ι ℤ} {c c' : ι → ℂ} {f g : (ι → ℂ) → ℂ}

def lineTwist (M : Matrix ι ι ℤ) (c x : ι → ℂ) (s : ι → ℤ) : ℂ := ∑ i, s i * (∑ j, M i j * x j + c i)

def ThetaFunctionSpace (τ : ℍ) (M : Matrix ι ι ℤ) (c : ι → ℂ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ ∀ x s, Automorphic τ (s ⬝ᵥ M *ᵥ s) (lineTwist M c x s) fun y => f (x + fun i => s i * y)}
  zero_mem' := ⟨differentiable_const _, fun _ _ => .zero⟩
  add_mem' a b := ⟨a.1.add b.1, fun x s => (a.2 x s).add (b.2 x s)⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun x s => (a.2 x s).const_smul r⟩

theorem lineTwist_shift (x : ι → ℂ) (s t : ι → ℤ) (y : ℂ) :
    lineTwist M c (x + fun i => t i * y) s = lineTwist M c x s + (s ⬝ᵥ M *ᵥ t : ℤ) * y := by
  simp only [lineTwist, dotProduct, mulVec, Pi.add_apply]; push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]; ring

theorem lineTwist_add (x : ι → ℂ) (s t : ι → ℤ) : lineTwist M c x (s + t) = lineTwist M c x s + lineTwist M c x t := by
  simp [lineTwist, add_mul, Finset.sum_add_distrib]

theorem lineTwist_eq (x : ι → ℂ) (s : ι → ℤ) : lineTwist M c x s = (fun i => (s i : ℂ)) ⬝ᵥ (M.map (Int.castRingHom ℂ) *ᵥ x + c) := rfl

namespace ThetaFunctionSpace

theorem cast (h : f ∈ ThetaFunctionSpace τ M c) (hM : M = N) (hc : c = c') : f ∈ ThetaFunctionSpace τ N c' := hM ▸ hc ▸ h

theorem line (h : f ∈ ThetaFunctionSpace τ M c) (x : ι → ℂ) (s : ι → ℤ) : (fun y : ℂ => f (x + fun i => s i * y)) ∈ Sec τ (s ⬝ᵥ M *ᵥ s) (lineTwist M c x s) :=
  ⟨h.1.comp (by fun_prop), h.2 x s⟩

theorem mem_iff [DecidableEq ι] (hM : M.IsSymm) : f ∈ ThetaFunctionSpace τ M c ↔
    Differentiable ℂ f ∧ ∀ (x : ι → ℂ) i p, f (x + Pi.single i (period τ p)) = multiplier τ (M i i) (∑ j, M i j * x j + c i) p 0 * f x := by
  let P (p) (s : ι → ℤ) := ∀ x : ι → ℂ, f (x + fun i => s i * period τ p) = multiplier τ (s ⬝ᵥ M *ᵥ s) (lineTwist M c x s) p 0 * f x
  have ax (p i) : P p (Pi.single i 1) ↔ ∀ x : ι → ℂ, f (x + Pi.single i (period τ p)) = multiplier τ (M i i) (∑ j, M i j * x j + c i) p 0 * f x := by
    simp only [P]; congr! 3
    · ext j; by_cases e : j = i <;> simp [e]
    · congr 1
      · simp
      · simp [lineTwist, Pi.single_apply]
  refine and_congr_right' ⟨fun h x i p => (ax p i).1 (fun x => by simpa only [zero_add, mul_zero, ← Pi.zero_def, add_zero, smul_eq_mul] using h x _ p 0) x,
    fun h x s p y => ?_⟩
  have co (x s t) : multiplier τ ((s + t) ⬝ᵥ M *ᵥ (s + t)) (lineTwist M c x (s + t)) p 0 =
      multiplier τ (t ⬝ᵥ M *ᵥ t) (lineTwist M c (x + fun i => s i * period τ p) t) p 0 * multiplier τ (s ⬝ᵥ M *ᵥ s) (lineTwist M c x s) p 0 := by
    have e : s ⬝ᵥ M *ᵥ t = t ⬝ᵥ M *ᵥ s := by rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
    simp only [multiplier_eq_exp, ← Complex.exp_add, lineTwist_shift, lineTwist_add, mulVec_add, add_dotProduct, dotProduct_add, e]
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨t ⬝ᵥ M *ᵥ s * (p.1 + p.2 + p.1 * p.2), by push_cast; ring⟩
  let G : AddSubgroup (ι → ℤ) :=
  { carrier := {s | P p s}
    zero_mem' := by simp [P, lineTwist, ← Pi.zero_def]
    add_mem' a b x := by rw [co, mul_assoc, ← a, ← b]; congr 1; ext; simp; ring
    neg_mem' {s} a x := by
      have e := a (x + fun i => (-s) i * period τ p)
      have m := co x (-s) s
      rw [show (x + fun i => (-s) i * period τ p) + (fun i => s i * period τ p) = x by ext; simp] at e
      rw [e, ← mul_assoc, mul_comm (multiplier ..), ← m]; simp [lineTwist] }
  have k : s ∈ G := pi_eq_sum_univ' s ▸ sum_mem fun i _ => G.zsmul_mem ((ax p i).2 (h · i p)) _
  convert k (x + fun i => s i * y) using 1
  · exact congrArg f (by ext; simp; ring)
  · rw [lineTwist_shift, ← multiplier_shift, zero_add]; rfl

theorem const (r : ℂ) : (fun _ => r) ∈ ThetaFunctionSpace τ (0 : Matrix ι ι ℤ) 0 :=
  ⟨differentiable_const r, fun _ _ => by simpa [lineTwist] using .const r⟩

theorem mul (h : f ∈ ThetaFunctionSpace τ M c) (k : g ∈ ThetaFunctionSpace τ N c') : (fun x => f x * g x) ∈ ThetaFunctionSpace τ (M + N) (c + c') :=
  ⟨h.1.mul k.1, fun x s => ((h.2 x s).mul (k.2 x s)).cast (by simp [add_mulVec])
    (by simp [lineTwist, add_mul, mul_add, Finset.sum_add_distrib]; ring)⟩

theorem prod (s : Finset α) {M : α → Matrix ι ι ℤ} {c : α → ι → ℂ} {f : α → (ι → ℂ) → ℂ} (h : ∀ a ∈ s, f a ∈ ThetaFunctionSpace τ (M a) (c a)) :
    (fun x => ∏ a ∈ s, f a x) ∈ ThetaFunctionSpace τ (∑ a ∈ s, M a) (∑ a ∈ s, c a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const 1
  | insert a s n i => simpa [n] using mul (h a (by simp)) (i fun j m => h j (by simp [m]))

theorem shift (h : f ∈ ThetaFunctionSpace τ M c) (a : ι → ℂ) : (fun x => f (x + a)) ∈ ThetaFunctionSpace τ M fun i => ∑ j, M i j * a j + c i := by
  refine ⟨h.1.comp (by fun_prop), fun x s => ?_⟩
  simpa only [add_right_comm x a] using (h.2 (x + a) s).cast rfl (by simp [lineTwist, mul_add, Finset.sum_add_distrib, add_assoc])

theorem comp (h : f ∈ ThetaFunctionSpace τ M c) (P : Matrix ι κ ℤ) :
    (fun x : κ → ℂ => f fun i => ∑ k, P i k * x k) ∈ ThetaFunctionSpace τ (Pᵀ * M * P) fun k => ∑ i, P i k * c i := by
  refine ⟨h.1.comp (by fun_prop), fun x s => ?_⟩
  convert h.2 (P.map (Int.castRingHom ℂ) *ᵥ x) (P *ᵥ s) using 1
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  · have e : (fun i => ((P *ᵥ s) i : ℂ)) = P.map (Int.castRingHom ℂ) *ᵥ fun k => (s k : ℂ) := funext ((Int.castRingHom ℂ).map_mulVec P s)
    rw [lineTwist_eq, lineTwist_eq, e, ← vecMul_transpose (P.map _), ← dotProduct_mulVec, mulVec_add, Matrix.map_mul, Matrix.map_mul,
      ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  · ext y; refine congrArg f (funext fun i => ?_); simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

end ThetaFunctionSpace

theorem Sec.linear {d : ℤ} {b : ℂ} {f : ℂ → ℂ} (h : f ∈ Sec τ d b) (v : ι → ℤ) :
    (fun x : ι → ℂ => f (∑ i, v i * x i)) ∈ ThetaFunctionSpace τ (d • vecMulVec v v) fun i => v i * b := by
  refine ⟨h.1.comp (by fun_prop), fun x s => ?_⟩
  convert (h.2.shift (∑ i, v i * x i)).scale (∑ i, v i * s i) using 1
  · simp only [dotProduct, mulVec, sq, Finset.sum_mul, Finset.mul_sum]
    congr! 2; simp [vecMulVec]; ring
  · simp only [lineTwist, Int.cast_sum, Finset.sum_mul _ _ (b + _)]
    congr! 1; simp [vecMulVec, mul_assoc, ← Finset.mul_sum]; ring
  · ext y; simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, add_comm]

theorem sigma_linear_mem (τ : ℍ) (v : ι → ℤ) (a : ℂ) : (fun x : ι → ℂ => sigma τ (∑ i, v i * x i + a)) ∈ ThetaFunctionSpace τ (vecMulVec v v) fun i => v i * a := by
  simpa using Sec.linear (sigma_add_mem τ a) v
