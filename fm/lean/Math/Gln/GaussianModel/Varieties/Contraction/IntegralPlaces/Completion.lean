import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Tactic.NoncommRing

namespace GaussianVarieties.Integral
variable (k : Type) {S : Type} [CommRing k] [Ring S] [Algebra k S] (π : S)

class IsCentral : Prop where
  comm (x) : Commute π x
  cancel : IsLeftRegular π

variable [h : IsCentral π]

omit h in
variable {π} in
theorem dvd_mul_sub (c : ∀ x, Commute π x) {n : ℕ} {a b x y : S} (p : π ^ n ∣ a - x) (q : π ^ n ∣ b - y) : π ^ n ∣ a * b - x * y := by
  obtain ⟨⟨u, p⟩, v, q⟩ := And.intro p q
  exact ⟨u * b + x * v, by rw [mul_add, ← mul_assoc, ← p, ((c x).pow_left n).left_comm, ← q]; noncomm_ring⟩

def cauchy : Subalgebra k (ℕ → S) where
  carrier := {x | ∀ n, ∀ j ≥ n, π ^ n ∣ x j - x n}
  mul_mem' a b n j l := dvd_mul_sub h.comm (a n j l) (b n j l)
  add_mem' a b n j l := (add_sub_add_comm (α := S) ..).symm ▸ (a n j l).add (b n j l)
  algebraMap_mem' := by simp

def close : RingCon (cauchy k π) where
  r x y := ∀ n, π ^ n ∣ x.1 n - y.1 n
  iseqv := ⟨by simp, fun a n => dvd_sub_comm.1 (a n), fun a b n => by simpa using (a n).add (b n)⟩
  mul' a b n := dvd_mul_sub h.comm (a n) (b n)
  add' a b n := (add_sub_add_comm (α := S) ..).symm ▸ (a n).add (b n)

def Hat : Type := (close k π).Quotient deriving Ring, Algebra k

namespace Hat
variable {k π} {a b : Hat k π}

def mk : cauchy k π →ₐ[k] Hat k π := (close k π).mkₐ k
def of : S →ₐ[k] Hat k π := mk.comp ((Pi.constAlgHom ..).codRestrict _ fun _ _ => by simp)

theorem mk_eq {x y : cauchy k π} : mk x = mk y ↔ ∀ n, π ^ n ∣ x.1 n - y.1 n := (close k π).eq
theorem mk_surjective : Function.Surjective (mk (k := k) (π := π)) := Quotient.mk_surjective

theorem comm (a : Hat k π) : Commute (of π) a := by
  obtain ⟨x, rfl⟩ := mk_surjective a
  exact congrArg mk (Subtype.ext (funext fun n => h.comm (x.1 n)))

theorem dvd_mk (x : cauchy k π) (n) : of π ^ n ∣ mk x - of (x.1 n) := by
  choose y e using fun j => x.2 n (n + j) (by simp)
  refine ⟨mk ⟨y, fun i j l => (x.2 (n + i) (n + j) (by omega)).imp fun z c => h.cancel.pow n (by simpa [mul_sub, ← e, pow_add, mul_assoc] using c)⟩, ?_⟩
  rw [← map_pow, of, AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul, ← map_sub, mk_eq]
  exact fun j => show _ ∣ x.1 j - x.1 n - π ^ n * y j by simpa [← e] using dvd_sub_comm.1 (x.2 j (n + j) (by simp))

theorem exists_dvd (a : Hat k π) (n) : ∃ x, of π ^ n ∣ a - of x := let ⟨x, e⟩ := mk_surjective a; ⟨_, e ▸ dvd_mk x n⟩

theorem ext (d : ∀ n : ℕ, of π ^ n ∣ a - b) : a = b := by
  obtain ⟨x, e⟩ := mk_surjective (a - b)
  refine sub_eq_zero.1 (e ▸ (mk_eq (y := 0)).2 fun n => ?_)
  obtain ⟨y, d⟩ := mk_surjective.exists.1 (d n)
  rw [← e, ← map_pow, of, AlgHom.comp_apply, ← map_mul, mk_eq] at d
  simpa using (dvd_sub_left (dvd_mul_right ..)).1 (d n)

def map (f : S →ₐ[k] S) (e : f π = π) : Hat k π →ₐ[k] Hat k π :=
  have d {n : ℕ} {x y} (d : π ^ n ∣ x - y) : π ^ n ∣ f x - f y := by simpa [e] using map_dvd f d
  (close k π).liftₐ (mk.comp (((f.compLeft ℕ).comp (cauchy k π).val).codRestrict _ fun x n j l => d (x.2 n j l))) fun _ _ c => mk_eq.2 fun n => d (c n)

@[simp] theorem map_of (f : S →ₐ[k] S) (e : f π = π) (x) : map f e (of x) = of (f x) := rfl

theorem exists_lift {N : Type} [Ring N] (φ : S →+* N) {n : ℕ} (z : φ (π ^ n) = 0) : ∃ ψ : Hat k π →+* N, ∀ x, ψ (of x) = φ x :=
  ⟨(close k π).lift ((φ.comp (Pi.evalRingHom (fun _ => S) n)).comp (cauchy k π).val.toRingHom) fun x y c => show φ (x.1 n) = φ (y.1 n) by
    simpa only [z, zero_dvd_iff, map_sub, sub_eq_zero] using map_dvd φ (c n), fun _ => rfl⟩

theorem hom_ext {f g : Hat k π →ₐ[k] Hat k π} (p : f (of π) = of π) (q : g (of π) = of π) (e : ∀ x, a * f (of x) = g (of x) * a) (b) : a * f b = g b * a := ext fun n => by
  obtain ⟨x, y, d⟩ := exists_dvd b n
  exact ⟨a * f y - g y * a, by simp [eq_add_of_sub_eq d, p, q, mul_add, add_mul, e, mul_sub, mul_assoc, ((comm a).pow_left n).left_comm]⟩

end Hat
end GaussianVarieties.Integral
