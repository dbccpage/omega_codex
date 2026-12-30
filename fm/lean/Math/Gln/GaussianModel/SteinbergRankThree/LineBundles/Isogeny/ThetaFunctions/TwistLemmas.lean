import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
noncomputable section
namespace SteinbergRankThree.Isogeny
open scoped UpperHalfPlane Real ComplexConjugate
variable {τ : ℍ} {d d' : ℤ} {c c' a : ℂ} {α V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem period_apply (p : ℤ × ℤ) : period τ p = p.1 + p.2 * (τ : ℂ) := rfl

@[simp] theorem period_mem (p : ℤ × ℤ) : period τ p ∈ periods τ := ⟨p, rfl⟩

theorem mem_periods : a ∈ periods τ ↔ ∃ m n : ℤ, m + n * (τ : ℂ) = a := Prod.exists

theorem int_mul_mem_periods (n : ℤ) (h : a ∈ periods τ) : n * a ∈ periods τ := by simpa using zsmul_mem h n

theorem period_injective (τ : ℍ) : Function.Injective (period τ) := by
  refine (injective_iff_map_eq_zero _).2 fun p h => ?_
  have b : p.2 = 0 := by simpa [period_apply, τ.im_ne_zero] using congrArg Complex.im h
  exact Prod.ext (by simpa [period_apply, b] using h) b

theorem countable_periods (τ : ℍ) : (periods τ : Set ℂ).Countable := Set.countable_range _

theorem Apart.comp {β : Type*} {y : α → ℂ} (h : Apart τ y) {e : β → α} (he : e.Injective) : Apart τ (y ∘ e) := fun _ _ n => h (he.ne n)

theorem Apart.add_const {y : α → ℂ} (h : Apart τ y) (a : ℂ) : Apart τ fun i => y i + a := fun _ _ n => by simpa using h n

theorem Apart.injective {y : α → ℂ} (h : Apart τ y) : y.Injective := fun _ _ e => by_contra fun n => h n (by simp [e])

theorem scaled_conj (τ : ℍ) : π / τ.im * conj (τ : ℂ) = π / τ.im * (τ : ℂ) - 2 * π * Complex.I := by
  have h := Complex.sub_conj τ
  have n : (τ.im : ℂ) ≠ 0 := mod_cast τ.im_ne_zero
  rw [τ.coe_im] at h; push_cast at h; field_simp; linear_combination -h

theorem period_pairing (p q : ℤ × ℤ) : π / τ.im * conj (period τ p) * period τ q =
    π / τ.im * conj (period τ q) * period τ p + (p.1 * q.2 - p.2 * q.1) * (2 * π * Complex.I) := by
  simp only [period_apply, map_add, map_mul, map_intCast]
  linear_combination (p.2 * q.1 - p.1 * q.2 : ℂ) * scaled_conj τ

theorem multiplier_eq_exp (p y) : multiplier τ d c p y =
    Complex.exp (d * (p.1 + p.2 + p.1 * p.2) * (π * Complex.I) + π / τ.im * conj (period τ p) * (d * (y + period τ p / 2) + c)) := by
  rw [multiplier, Complex.exp_add, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]; push_cast; rfl

@[simp] theorem multiplier_ne_zero (p y) : multiplier τ d c p y ≠ 0 := by simp [multiplier_eq_exp]

@[simp] theorem multiplier_zero (p y) : multiplier τ 0 0 p y = 1 := by simp [multiplier]

@[simp] theorem multiplier_at_zero (y) : multiplier τ d c 0 y = 1 := by simp [multiplier]

theorem multiplier_add (p y) : multiplier τ (d + d') (c + c') p y = multiplier τ d c p y * multiplier τ d' c' p y := by
  simp only [multiplier_eq_exp, ← Complex.exp_add]; congr 1; push_cast; ring

theorem multiplier_neg (p y) : multiplier τ (-d) (-c) p y = (multiplier τ d c p y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← multiplier_add])

theorem multiplier_shift (p y a) : multiplier τ d c p (y + a) = multiplier τ d (c + d * a) p y := by
  simp only [multiplier_eq_exp]; congr 1; ring

theorem multiplier_scale (n : ℤ) (p y) : multiplier τ d c (n • p) (n * y) = multiplier τ (n ^ 2 * d) (n * c) p y := by
  obtain ⟨k, e⟩ := Int.even_mul_pred_self n
  have e : (n * (n - 1) : ℂ) = k + k := mod_cast e
  simp only [multiplier_eq_exp, map_zsmul, Prod.smul_fst, Prod.smul_snd]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k * d * (p.1 + p.2), ?_⟩
  simp only [zsmul_eq_mul]; push_cast
  linear_combination -d * (p.1 + p.2) * π * Complex.I * e

theorem multiplier_cocycle (p q y) : multiplier τ d c (p + q) y = multiplier τ d c q (y + period τ p) * multiplier τ d c p y := by
  simp only [multiplier_eq_exp, ← Complex.exp_add, map_add, Prod.fst_add, Prod.snd_add]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨d * p.1 * q.2, ?_⟩
  push_cast; linear_combination (d / 2 : ℂ) * period_pairing (τ := τ) p q

@[fun_prop] theorem differentiable_multiplier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c y : E → ℂ} (p)
    (hc : Differentiable ℂ c) (hy : Differentiable ℂ y) : Differentiable ℂ fun x => multiplier τ d (c x) p (y x) := by
  unfold multiplier; fun_prop

namespace Automorphic
variable {φ ψ : ℂ → V} {f g : ℂ → ℂ}

theorem cast (h : Automorphic τ d c φ) (hd : d = d') (hc : c = c') : Automorphic τ d' c' φ := hd ▸ hc ▸ h

theorem zero : Automorphic τ d c (0 : ℂ → V) := by simp [Automorphic]

theorem const (v : V) : Automorphic τ 0 0 fun _ => v := by simp [Automorphic]

theorem add (h : Automorphic τ d c φ) (k : Automorphic τ d c ψ) : Automorphic τ d c fun y => φ y + ψ y := fun p y => by
  simp [h p y, k p y]

theorem map (h : Automorphic τ d c φ) (l : V →ₗ[ℂ] W) : Automorphic τ d c fun y => l (φ y) := fun p y => by simp [h p y]

theorem const_smul (h : Automorphic τ d c φ) (r : ℂ) : Automorphic τ d c fun y => r • φ y := h.map (r • .id)

theorem neg (h : Automorphic τ d c φ) : Automorphic τ d c fun y => -φ y := h.map (-.id)

theorem sub (h : Automorphic τ d c φ) (k : Automorphic τ d c ψ) : Automorphic τ d c fun y => φ y - ψ y := fun p y => by
  simp [h p y, k p y, smul_sub]

theorem sum (s : Finset α) {φ : α → ℂ → V} (h : ∀ i ∈ s, Automorphic τ d c (φ i)) : Automorphic τ d c fun y => ∑ i ∈ s, φ i y :=
  fun p y => (Finset.sum_congr rfl fun i m => h i m p y).trans Finset.smul_sum.symm

theorem smul (h : Automorphic τ d c f) (k : Automorphic τ d' c' φ) : Automorphic τ (d + d') (c + c') fun y => f y • φ y :=
  fun p y => by simp only [h p y, k p y, multiplier_add, smul_eq_mul]; module

theorem mul (h : Automorphic τ d c f) (k : Automorphic τ d' c' g) : Automorphic τ (d + d') (c + c') fun y => f y * g y := h.smul k

theorem inv (h : Automorphic τ d c f) : Automorphic τ (-d) (-c) fun y => (f y)⁻¹ := fun p y => by
  simp [h p y, multiplier_neg, mul_comm]

theorem div (h : Automorphic τ d c f) (k : Automorphic τ d' c' g) : Automorphic τ (d - d') (c - c') fun y => f y / g y := h.mul k.inv

theorem prod (s : Finset α) {d : α → ℤ} {c : α → ℂ} {f : α → ℂ → ℂ} (h : ∀ i ∈ s, Automorphic τ (d i) (c i) (f i)) :
    Automorphic τ (∑ i ∈ s, d i) (∑ i ∈ s, c i) fun y => ∏ i ∈ s, f i y := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (1 : ℂ)
  | insert a s n i => simpa [n] using (h a (by simp)).mul (i fun j m => h j (by simp [m]))

theorem shift (h : Automorphic τ d c φ) (a : ℂ) : Automorphic τ d (c + d * a) fun y => φ (y + a) := fun p y => by
  simp only [add_right_comm y _ a, h p, multiplier_shift]

theorem scale (h : Automorphic τ d c φ) (n : ℤ) : Automorphic τ (n ^ 2 * d) (n * c) fun y => φ (n * y) := fun p y => by
  simp only [← multiplier_scale]; rw [← h, map_zsmul, zsmul_eq_mul, mul_add]

theorem reflect (h : Automorphic τ d c φ) : Automorphic τ d (-c) fun y => φ (-y) := by simpa using h.scale (-1)

theorem turn (h : Automorphic τ d c φ) (hτ : (τ : ℂ) = .I) : Automorphic τ d (-.I * c) fun y => φ (.I * y) := fun p y => by
  have e : period τ (-p.2, p.1) = .I * period τ p := by simp [period_apply, hτ, Complex.ext_iff]
  simp only [mul_add, ← e, h _ _]; congr 1
  simp only [multiplier_eq_exp, e, map_mul, Complex.conj_I]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-d * (p.2 + p.1 * p.2), ?_⟩
  push_cast; linear_combination -(π / τ.im * conj (period τ p) * d * (y + period τ p / 2)) * Complex.I_sq

theorem eq_zero_of_sub_mem (h : Automorphic τ d c φ) {y : ℂ} (ha : φ a = 0) (hy : y - a ∈ periods τ) : φ y = 0 := by
  obtain ⟨p, e⟩ := hy
  simpa [e, ha] using h p a

theorem of_generators (h : ∀ y, φ (y + 1) = multiplier τ d c (1, 0) y • φ y) (k : ∀ y, φ (y + τ) = multiplier τ d c (0, 1) y • φ y) :
    Automorphic τ d c φ := by
  let G : AddSubgroup (ℤ × ℤ) :=
  { carrier := {p | ∀ y, φ (y + period τ p) = multiplier τ d c p y • φ y}
    zero_mem' := by simp
    add_mem' a b y := by rw [map_add, ← add_assoc, b, a, multiplier_cocycle, mul_smul]
    neg_mem' {p} a y := by
      have e := a (y + period τ (-p))
      have m := multiplier_cocycle (τ := τ) (d := d) (c := c) (-p) p y
      simp only [map_neg, neg_add_cancel_right, neg_add_cancel, multiplier_at_zero] at e m ⊢
      rw [e, smul_smul, mul_comm, ← m, one_smul] }
  have a : (1, 0) ∈ G := fun y => by simpa [period_apply] using h y
  have b : (0, 1) ∈ G := fun y => by simpa [period_apply] using k y
  exact fun p => show p ∈ G by simpa using G.add_mem (G.zsmul_mem a p.1) (G.zsmul_mem b p.2)

end Automorphic

theorem mem_sec {f : ℂ → ℂ} : f ∈ Sec τ d c ↔ Differentiable ℂ f ∧ Automorphic τ d c f := .rfl

namespace Sec
variable {f g : ℂ → ℂ}

theorem cast (h : f ∈ Sec τ d c) (hd : d = d') (hc : c = c') : f ∈ Sec τ d' c' := hd ▸ hc ▸ h

theorem const (r : ℂ) : (fun _ => r) ∈ Sec τ 0 0 := ⟨differentiable_const r, .const r⟩

theorem mul (h : f ∈ Sec τ d c) (k : g ∈ Sec τ d' c') : (fun y => f y * g y) ∈ Sec τ (d + d') (c + c') := ⟨h.1.mul k.1, h.2.mul k.2⟩

theorem prod (s : Finset α) {d : α → ℤ} {c : α → ℂ} {f : α → ℂ → ℂ} (h : ∀ i ∈ s, f i ∈ Sec τ (d i) (c i)) :
    (fun y => ∏ i ∈ s, f i y) ∈ Sec τ (∑ i ∈ s, d i) (∑ i ∈ s, c i) :=
  ⟨.fun_finsetProd fun i m => (h i m).1, .prod s fun i m => (h i m).2⟩

theorem pow (h : f ∈ Sec τ d c) (n : ℕ) : (fun y => f y ^ n) ∈ Sec τ (n * d) (n * c) := by
  simpa using prod (.range n) fun _ _ => h

theorem shift (h : f ∈ Sec τ d c) (a : ℂ) : (fun y => f (y + a)) ∈ Sec τ d (c + d * a) := ⟨h.1.comp (by fun_prop), h.2.shift a⟩

theorem scale (h : f ∈ Sec τ d c) (n : ℤ) : (fun y => f (n * y)) ∈ Sec τ (n ^ 2 * d) (n * c) := ⟨h.1.comp (by fun_prop), h.2.scale n⟩

theorem reflect (h : f ∈ Sec τ d c) : (fun y => f (-y)) ∈ Sec τ d (-c) := ⟨h.1.comp (by fun_prop), h.2.reflect⟩

theorem turn (h : f ∈ Sec τ d c) (hτ : (τ : ℂ) = .I) : (fun y => f (.I * y)) ∈ Sec τ d (-.I * c) := ⟨h.1.comp (by fun_prop), h.2.turn hτ⟩

end Sec

def expUnit (τ : ℍ) (a y : ℂ) : ℂ := Complex.exp (π / τ.im * conj a * y)

@[simp] theorem expUnit_ne_zero (a y) : expUnit τ a y ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem expUnit_zero (y) : expUnit τ 0 y = 1 := by simp [expUnit]

@[simp] theorem expUnit_at_zero (a) : expUnit τ a 0 = 1 := by simp [expUnit]

theorem expUnit_add (a b y) : expUnit τ (a + b) y = expUnit τ a y * expUnit τ b y := by simp [expUnit, mul_add, add_mul, Complex.exp_add]

theorem expUnit_neg (a y) : expUnit τ (-a) y = (expUnit τ a y)⁻¹ := by simp [expUnit, Complex.exp_neg]

theorem expUnit_at_add (a y z) : expUnit τ a (y + z) = expUnit τ a y * expUnit τ a z := by simp [expUnit, mul_add, Complex.exp_add]

@[fun_prop] theorem differentiable_expUnit (a) : Differentiable ℂ (expUnit τ a) := by unfold expUnit; fun_prop

theorem expUnit_mem (h : a ∈ periods τ) : expUnit τ a ∈ Sec τ 0 a := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨by fun_prop, fun p y => ?_⟩
  simp only [multiplier_eq_exp, expUnit, smul_eq_mul, ← Complex.exp_add]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨q.1 * p.2 - q.2 * p.1, ?_⟩
  push_cast; linear_combination period_pairing (τ := τ) q p
