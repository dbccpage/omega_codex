import Gln.GaussianModel.Ramanujan.FormalSchemes.Defs

namespace RamanujanBound.Formal.Trace
open Function
variable {A B : Type*} {d p : ℕ}

theorem update_induction {P : (Fin d → A) → Prop} (s : Set A) (base : ∀ f, (∀ i, f i ∈ s) → P f)
    (step : ∀ f i, (∀ a ∈ s, P (update f i a)) → ∀ a, P (update f i a)) (f : Fin d → A) : P f := by
  suffices ∀ (t : Finset (Fin d)) f, (∀ i ∉ t, f i ∈ s) → P f from this .univ f (by simp)
  intro t
  induction t using Finset.induction with
  | empty => exact fun f h => base f (by simpa using h)
  | insert i t _ ih =>
    intro f h
    rw [← update_eq_self i f]
    refine step f i (fun a m => ih _ fun j n => ?_) _
    rcases eq_or_ne j i with rfl | e
    · simpa
    · simpa [e] using h j (by simp [e, n])

variable [CommRing A] [CommRing B] {φ : A →+* B}

def mono (y : Fin d → A) (α : Fin d → Fin p) : A := ∏ i, y i ^ (α i : ℕ)

theorem map_mono {F : Type*} [FunLike F A B] [RingHomClass F A B] (φ : F) (y : Fin d → A) (α : Fin d → Fin p) :
    φ (mono y α) = mono (fun i => φ (y i)) α := by simp [mono]

structure IsDer (φ : A →+* B) (δ : A → B) : Prop where
  add (f g : A) : δ (f + g) = δ f + δ g
  mul (f g : A) : δ (f * g) = φ f * δ g + φ g * δ f

namespace IsDer
variable {δ : A → B} (h : IsDer φ δ)
include h

theorem one : δ 1 = 0 := by simpa using h.mul 1 1

theorem sum {ι : Type*} (s : Finset ι) (f : ι → A) : δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := map_sum (AddMonoidHom.mk' δ h.add) f s

theorem intCast (n : ℤ) : δ n = 0 := by simpa [h.one] using map_zsmul (AddMonoidHom.mk' δ h.add) n 1

theorem pow (f : A) (n : ℕ) : δ (f ^ n) = n * φ f ^ (n - 1) * δ f := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ, h.mul, ih]; rcases n with _ | n <;> simp; ring

theorem prod {ι : Type*} {s : Finset ι} {f : ι → A} (z : ∀ i ∈ s, δ (f i) = 0) (n : ι → ℕ) : δ (∏ i ∈ s, f i ^ n i) = 0 :=
  Finset.prod_induction _ (δ · = 0) (fun a b x y => by simp [h.mul, x, y]) h.one fun i m => by simp [h.pow, z i m]

theorem const_mul (c : B) : IsDer φ fun f => c * δ f := ⟨fun f g => by rw [h.add, mul_add], fun f g => by rw [h.mul]; ring⟩

open MvPolynomial in
theorem exists_add (hp : p.Prime) (f g : A) :
    ∃ w, φ (f + g) ^ (p - 1) * δ (f + g) = φ f ^ (p - 1) * δ f + φ g ^ (p - 1) * δ g + δ w := by
  obtain ⟨W, e⟩ : ∃ W : MvPolynomial (Fin 2) ℤ, (X 0 + X 1) ^ p = X 0 ^ p + X 1 ^ p + (p : MvPolynomial (Fin 2) ℤ) * W :=
    let ⟨r, e⟩ := exists_add_pow_prime_eq hp (X 0 : MvPolynomial (Fin 2) ℤ) (X 1); ⟨X 0 * X 1 * r, by rw [e]; ring⟩
  have D (i) : pderiv i W = (X 0 + X 1) ^ (p - 1) - X i ^ (p - 1) := by
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) ?_
    have := congrArg (pderiv i) e
    fin_cases i <;> simp at this ⊢ <;> first | linear_combination -this | (left; refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) ?_; linear_combination -this)
  have chain (W : MvPolynomial (Fin 2) ℤ) :
      δ (aeval ![f, g] W) = φ (aeval ![f, g] (pderiv 0 W)) * δ f + φ (aeval ![f, g] (pderiv 1 W)) * δ g := by
    induction W using MvPolynomial.induction_on with
    | C a => simp [h.intCast]
    | add a b x y => simp [h.add, x, y]; ring
    | mul_X a i x => fin_cases i <;> simp [h.mul, x] <;> ring
  exact ⟨aeval ![f, g] W, by simp [chain, D, h.add]; ring⟩

end IsDer

structure IsJac (φ : A →+* B) (M : (Fin d → A) → B) : Prop where
  der (y : Fin d → A) (i : Fin d) : IsDer φ fun f => M (update y i f)
  alt (y : Fin d → A) (i j : Fin d) : y i = y j → i ≠ j → M y = 0

namespace IsJac
variable {M N : (Fin d → A) → B} {y : Fin d → A}

def toAlternating (h : IsJac φ M) : A [⋀^Fin d]→ₗ[ℕ] B where
  __ := MultilinearMap.mk' (R := ℕ) (M₁ := fun _ => A) M (fun y i => (h.der y i).add) fun y i => map_nsmul (AddMonoidHom.mk' (fun f => M (update y i f)) (h.der y i).add)
  map_eq_zero_of_eq' := h.alt

theorem eq_zero (h : IsJac φ M) (hp : (p : B) = 0) (b : IsPBasis p y) (z : M y = 0) (f : Fin d → A) : M f = 0 := by
  refine update_induction (P := (M · = 0)) (.range y) (fun f m => ?_) (fun f i m a => ?_) f
  · choose σ e using m
    obtain rfl : y ∘ σ = f := funext e
    change h.toAlternating _ = 0 at z ⊢
    by_cases i : Injective σ
    · exact (h.toAlternating.map_perm y (.ofBijective σ i.bijective_of_finite)).trans (by rw [z, smul_zero])
    · exact h.toAlternating.map_eq_zero_of_not_injective _ fun j => i j.of_comp
  · obtain ⟨g, rfl⟩ := b.2 a
    have D := h.der f i
    refine (D.sum _ _).trans (Finset.sum_eq_zero fun α _ => ?_)
    rw [D.mul, D.pow, D.prod fun j _ => m _ ⟨j, rfl⟩]
    simp [hp]

theorem dvd (h : IsJac φ M) (hp : (p : B) = 0) (b : IsPBasis p y) (f : Fin d → A) : M y ∣ M f := by
  let π := Ideal.Quotient.mk (.span {M y})
  refine (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (eq_zero (φ := π.comp φ) (M := fun f => π (M f))
    ⟨fun z i => ⟨fun f g => ?_, fun f g => ?_⟩, fun z i j e l => ?_⟩ (by simpa using congrArg π hp) b (by simp [π]) f)
  exacts [by simp [(h.der z i).add], by simp [(h.der z i).mul], by simp [h.alt z i j e l]]

theorem mul_eq [CharP B p] (m : IsJac φ M) (n : IsJac φ N) (b : IsPBasis p y) (f : Fin d → A) : M f * N y = N f * M y := by
  refine sub_eq_zero.1 (eq_zero (φ := φ) (M := fun f => M f * N y - N f * M y) ⟨fun z i => ⟨fun f g => ?_, fun f g => ?_⟩, fun z i j e l => ?_⟩ (by simp) b (by ring) f)
  · rw [(m.der z i).add, (n.der z i).add]; ring
  · rw [(m.der z i).mul, (n.der z i).mul]; ring
  · simp [m.alt z i j e l, n.alt z i j e l]

end IsJac
end RamanujanBound.Formal.Trace
