import Gln.GaussianModel.QuaternionForms.ValuedField.Main
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Defs

noncomputable section
namespace QuaternionForms.DiscKernel
open GaussianFoundations.Laurent Set Function Valued.Depth

variable {F A : Type} [VField F] [Ring A] {x y : 𝒪 F →+* A} {N : ℝ → A → Prop} {a a' : F} {d b t u : 𝒪 F} {ε : ℝ}

structure Sizes (x y : 𝒪 F →+* A) (N : ℝ → A → Prop) : Prop where
  mono {ε ε' : ℝ} {z : A} : N ε z → ε ≤ ε' → N ε' z
  add {ε ε' : ℝ} {z z' : A} : N ε z → N ε' z' → N (ε + ε') (z + z')
  mul {ε : ℝ} {z : A} : N ε z → ∀ a b, N ε (x a * z * y b)
  cancel {ε : ℝ} {e f d b t u : 𝒪 F} : IsUnit (e : F) → IsUnit (f : F) → N ε (x e * (x b * y t - x d * y u) * y f) → N ε (x b * y t - x d * y u)
  left (a : 𝒪 F) : N (2 * ‖(a : F)‖) (x a)
  right (a : 𝒪 F) : N (2 * ‖(a : F)‖) (y a)

variable (x y N) in
def Agree (ε : ℝ) (a : F) : Prop := ∀ d b t u : 𝒪 F, d * a = b → a * t = u → N ε (x b * y t - x d * y u)

namespace Sizes

variable (h : Sizes x y N)
include h

theorem agree (p : IsUnit (d : F)) (q : IsUnit (t : F)) (l : d * a = b) (r : a * t = u) (k : N ε (x b * y t - x d * y u)) : Agree x y N ε a := by
  intro d' b' t' u' l' r'
  obtain ⟨e, m, he, i⟩ := fraction_left ((d' : F) * Ring.inverse (d : F))
  obtain ⟨f, n, hf, j⟩ := fraction_right (Ring.inverse (t : F) * t')
  have i : (m : F) * d = e * d' := by simp [← i, mul_assoc, Ring.inverse_mul_cancel _ p]
  have j : (t : F) * n = t' * f := by simp [← j, ← mul_assoc, Ring.mul_inverse_cancel _ q]
  have i' : m * b = e * b' := by ext; simp [← l, ← l', ← mul_assoc, i]
  have j' : u * n = u' * f := by ext; simp [← r, ← r', mul_assoc, j]
  have z (m n d b t u) : x m * (x b * y t - x d * y u) * y n = x (m * b) * y (t * n) - x (m * d) * y (u * n) := by simp [mul_sub, sub_mul, mul_assoc]
  refine h.cancel he hf ?_
  rw [z, ← i', ← j', ← 𝒪.ext (c := m * d) (d := e * d') i, ← 𝒪.ext (c := t * n) (d := t' * f) j, ← z]
  exact h.mul k m n

theorem agree_iff : Agree x y N ε b ↔ N ε (x b - y b) :=
  ⟨fun k => by simpa using k 1 b 1 b, fun k => h.agree (d := 1) (t := 1) (b := b) (u := b) (by simp) (by simp) (by simp) (by simp) (by simpa)⟩

theorem agree_rank (a : F) : Agree x y N (4 * ‖a‖) a := fun d b t u l r => by
  have := h.add (h.mul (h.left b) 1 t) (h.mul (h.right u) (-d) 1)
  refine h.mono (by simpa [sub_eq_add_neg] using this) ?_
  grw [← l, ← r, rank_mul_le_right (d : F), rank_mul_le_left a]; linarith

theorem agree_add {ε'} (k : Agree x y N ε a) (k' : Agree x y N ε' a') : Agree x y N (ε + ε') (a + a') := by
  obtain ⟨d, b, p, l⟩ := fraction_left a
  obtain ⟨d', b', p', l'⟩ := fraction_left (d * a')
  obtain ⟨t, u, q, r⟩ := fraction_right a
  obtain ⟨t', u', q', r'⟩ := fraction_right (a' * t)
  have l : (d' * d : 𝒪 F) * a = (d' * b : 𝒪 F) := by simp [mul_assoc, l]
  have l' : (d' * d : 𝒪 F) * a' = b' := by simp [mul_assoc, l']
  have r : a * (t * t' : 𝒪 F) = (u * t' : 𝒪 F) := by simp [← mul_assoc, r]
  have r' : a' * (t * t' : 𝒪 F) = u' := by simp [← mul_assoc, r']
  refine h.agree (d := d' * d) (t := t * t') (b := d' * b + b') (u := u * t' + u') (p'.mul p) (q.mul q') (by rw [mul_add, l, l']; rfl)
    (by rw [add_mul, r, r']; rfl) ?_
  simpa only [map_add, add_mul, mul_add, sub_add_sub_comm] using h.add (k _ _ _ _ l r) (k' _ _ _ _ l' r')

theorem agree_mul {ε'} (k : Agree x y N ε a) (k' : Agree x y N ε' a') : Agree x y N (ε + ε') (a * a') := by
  obtain ⟨d, b, p, l⟩ := fraction_left a
  obtain ⟨d', b', p', l'⟩ := fraction_left (b * a')
  obtain ⟨t, u, q, r⟩ := fraction_right a'
  obtain ⟨t', u', q', r'⟩ := fraction_right (a * u)
  refine h.agree (d := d' * d) (t := t * t') (b := b') (u := u') (p'.mul p) (q.mul q') (by simp [← l', ← l, mul_assoc]) (by simp [← r', ← r, mul_assoc]) ?_
  simpa only [sub_add_sub_cancel'] using h.add (k (d' * d) (d' * b) (u * t') u' (by simp [mul_assoc, l]) (by simp [← mul_assoc, r']))
    (k' (d' * b) b' (t * t') (u * t') (by simp [mul_assoc, l']) (by simp [← mul_assoc, r]))

theorem exists_constSubfield_mem_iff_nearly_agree (k : ∀ c, x (𝒪.ofConst F c) = y (𝒪.ofConst F c)) :
    ∃ L : ConstSubfield F, ∀ a : 𝒪 F, (a : F) ∈ L ↔ ∀ g : 𝔖, ∀ ε > 0, N ε (x (g • a) - y (g • a)) := by
  let s := {a : F | ∀ g : 𝔖, ∀ ε > 0, Agree x y N ε (g • a)}
  have c {a} (m : a ∈ consts F) : a ∈ s := fun g ε p =>
    (h.agree_iff (b := 𝒪.ofConst F (g • .mk a m))).2 (by rw [k]; simpa using h.mono (h.left 0) (ε' := ε) (by simpa using le_of_lt p))
  have m {a b} (k : a ∈ s) (l : b ∈ s) : a * b ∈ s := fun g ε p => by simpa using h.agree_mul (k g _ (half_pos p)) (l g _ (half_pos p))
  refine ⟨{
    carrier := s
    mul_mem' := m
    one_mem' := c (one_mem _)
    zero_mem' := c (zero_mem _)
    add_mem' k l g ε p := by simpa using h.agree_add (k g _ (half_pos p)) (l g _ (half_pos p))
    neg_mem' k := by simpa using m (c (neg_mem (one_mem _))) k
    const_le _ := c
    smul_mem' g _ k g' := by simpa [mul_smul] using k (g' * g)
    isClosed' := isClosed_of_closure_subset fun a k g ε p => ?_
    inverse_mem' {a} k g ε p := ?_ }, fun a => forall₃_congr fun g _ _ => h.agree_iff (b := g • a)⟩
  · obtain ⟨b, l, d⟩ := Metric.mem_closure_iff.1 k (ε / 4) (by positivity)
    simpa [← smul_add] using h.agree_add (l g (ε - 4 * ‖a - b‖) (by rw [← dist_eq_norm]; linarith)) (h.agree_rank (g • (a - b)))
  · by_cases w : IsUnit a
    swap; · rw [Ring.inverse_non_unit _ w]; exact c (zero_mem _) g ε p
    intro d b t u l r
    simpa using h.mul (k g ε p b d u t (by rw [← l, mul_assoc, ← smul_mul', Ring.inverse_mul_cancel _ w]; simp)
      (by rw [← r, ← mul_assoc, ← smul_mul', Ring.mul_inverse_cancel _ w]; simp)) (-1) 1

end Sizes
end QuaternionForms.DiscKernel
