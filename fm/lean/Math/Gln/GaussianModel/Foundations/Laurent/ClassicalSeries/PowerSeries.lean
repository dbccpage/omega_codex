import Mathlib

noncomputable section
namespace GaussianFoundations.Laurent.Power
open PowerSeries Finset
open Polynomial (aeval eval)
variable {k : Type*} [Field k] {f g : k⟦X⟧} {n : ℕ}

theorem eq_of_dvd (h : ∀ n, X ^ n ∣ f - g) : f = g :=
  sub_eq_zero.1 (PowerSeries.ext fun n => X_pow_dvd_iff.1 (h (n + 1)) n n.lt_succ_self)

theorem dvd_sub_trunc (n) (f : k⟦X⟧) : X ^ n ∣ f - (trunc n f : k⟦X⟧) := X_pow_dvd_iff.2 (by simp +contextual [coeff_trunc])

@[simp] theorem aeval_X (P : Polynomial k) : aeval (X : k⟦X⟧) P = P := Polynomial.eval₂_C_X_eq_coe

theorem exists_limit (x : ℕ → k⟦X⟧) (h : ∀ n, X ^ n ∣ x (n + 1) - x n) : ∃ f, ∀ n, X ^ n ∣ f - x n := by
  refine ⟨mk fun n => coeff n (x (n + 1)), fun n => X_pow_dvd_iff.2 fun m l => ?_⟩
  induction n, l using Nat.le_induction with
  | base => simp
  | succ n l i => have := X_pow_dvd_iff.1 (h n) m l; simp_all [sub_eq_zero]

theorem hensel (P : Polynomial k⟦X⟧) (a : k⟦X⟧) (e : X ∣ f) (h : f * eval a P.derivative ^ 2 ∣ eval a P) : ∃ z, eval (a + f * z) P = 0 := by
  obtain ⟨c, h⟩ := h
  set d := eval a P.derivative
  obtain ⟨R, r⟩ : ∃ R : Polynomial k⟦X⟧, ∀ y, eval (a + y) P = eval a P + d * y + y ^ 2 * eval y R := ⟨(P.taylor a).divX.divX, fun y => by
    have u := congrArg (eval y) (P.taylor a).divX_mul_X_add
    have v := congrArg (eval y) (P.taylor a).divX.divX_mul_X_add
    simp only [Polynomial.eval_add, Polynomial.eval_mul_X, Polynomial.eval_C, Polynomial.coeff_divX, zero_add, Polynomial.taylor_eval,
      Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one] at u v
    rw [add_comm a, ← u, ← v]; ring⟩
  let Q : Polynomial k⟦X⟧ := .X ^ 2 * R.comp (.C f * (.C d * .X))
  let Φ z := -c - f * eval z Q
  have s {n y z} (h : X ^ n ∣ y - z) : X ^ (n + 1) ∣ Φ y - Φ z := by
    simpa [Φ, pow_succ', mul_sub] using (mul_dvd_mul e (h.trans (Polynomial.sub_dvd_eval_sub y z Q))).neg_right
  obtain ⟨z, l⟩ := exists_limit (Nat.rec 0 fun _ => Φ) fun n => by induction n; exacts [by simp, s ‹_›]
  have : Φ z = z := eq_of_dvd fun n => (pow_dvd_pow _ n.le_succ).trans (by simpa using (s (l n)).sub (l (n + 1)))
  simp [Φ, Q] at this
  exact ⟨d * z, by rw [r, h]; linear_combination -f * d ^ 2 * this⟩

theorem exists_pow_eq {c : k} (z : (n : k) ≠ 0) (u : c ≠ 0) (h : c ^ n = constantCoeff f) : ∃ g, g ^ n = f := by
  obtain ⟨g, e⟩ := hensel (.X ^ n - .C f) (C c) dvd_rfl <| (IsUnit.mul_right_dvd (by
    simp [isUnit_iff_constantCoeff, Polynomial.derivative_X_pow, z, u])).2 (by simp [X_dvd_iff, h])
  exact ⟨_, by simpa [sub_eq_zero] using e⟩

variable (φ : k⟦X⟧ →ₐ[k] k⟦X⟧)

@[simp] theorem hom_C (c : k) : φ (C c) = C c := φ.commutes c

theorem X_dvd_hom : X ∣ φ X := X_dvd_iff.2 <| by_contra fun h => by
  have : IsUnit (X - C (constantCoeff (φ X))) := by simpa [isUnit_iff_constantCoeff]
  simpa [isUnit_iff_constantCoeff] using this.map φ

theorem hom_approx (n f) : X ^ n ∣ φ f - aeval (φ X) (trunc n f) :=
  (pow_dvd_pow_of_dvd (X_dvd_hom φ) n).trans (by simpa [Polynomial.aeval_algHom_apply] using map_dvd φ (dvd_sub_trunc n f))

theorem coeff_hom (n f) : coeff n (φ f) = ∑ i ∈ range (n + 1), coeff i f * coeff n (φ X ^ i) := by
  have := X_pow_dvd_iff.1 (hom_approx φ (n + 1) f) n n.lt_succ_self
  simpa [sub_eq_zero, Polynomial.aeval_def, eval₂_trunc_eq_sum_range] using this

theorem hom_ext {φ ψ : k⟦X⟧ →ₐ[k] k⟦X⟧} (h : φ X = ψ X) : φ = ψ := by ext f n; rw [coeff_hom, coeff_hom ψ, h]

theorem exists_sum (h : φ X ∣ X ^ n) (f : k⟦X⟧) : ∃ x : ℕ → k⟦X⟧, f = ∑ i ∈ range n, φ (x i) * X ^ i := by
  choose D e using fun f => h.trans (dvd_sub_trunc n f)
  let x f i : k⟦X⟧ := mk fun j => coeff i (D^[j] f)
  have r f i : x f i = C (coeff i f) + X * x (D f) i := by ext (_ | j) <;> simp [x]
  refine ⟨x f, eq_of_dvd fun m => ?_⟩
  induction m generalizing f with
  | zero => simp
  | succ m i =>
    convert mul_dvd_mul (X_dvd_hom φ) (i (D f)) using 1
    · ring
    · rw [mul_sub, ← e, ← Polynomial.eval₂_C_X_eq_coe, eval₂_trunc_eq_sum_range]
      simp [r f, add_mul, sum_add_distrib, mul_sum, mul_assoc, sub_sub]

theorem exists_expansion {V : Type*} [CommRing V] [IsDomain V] [Algebra k V] {π : V} (z : π ≠ 0) (u : ¬IsUnit π)
    (h : ∀ x, ∃ c, π ∣ x - algebraMap k V c) : ∃ φ : V →ₐ[k] k⟦X⟧, φ π = X ∧ ∀ x, ¬π ∣ x → IsUnit (φ x) := by
  have A n (x : V) : ∃ P : Polynomial k, π ^ n ∣ x - aeval π P := by
    induction n with
    | zero => simp
    | succ n i =>
      obtain ⟨P, y, e⟩ := i; obtain ⟨c, w, f⟩ := h y
      exact ⟨P + .X ^ n * .C c, w, by simp; linear_combination e + π ^ n * f⟩
  have B n (P : Polynomial k) (d : π ^ n ∣ aeval π P) : X ^ n ∣ (P : k⟦X⟧) := by
    induction n generalizing P with
    | zero => simp
    | succ n i =>
      have c : P.coeff 0 = 0 := by_contra fun c => u <| isUnit_of_dvd_unit (by
        have := (dvd_pow_self π n.succ_ne_zero).trans d
        rwa [← P.X_mul_divX_add, map_add, dvd_add_right (by simp), Polynomial.aeval_C] at this) ((Ne.isUnit c).map (algebraMap k V))
      obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 c
      simpa [pow_succ'] using mul_dvd_mul_left X (i Q (by simpa [pow_succ', mul_dvd_mul_iff_left z] using d))
  have E {n x} {P Q : Polynomial k} (p : π ^ n ∣ x - aeval π P) (q : π ^ n ∣ x - aeval π Q) : X ^ n ∣ (P - Q : k⟦X⟧) := by
    simpa using B n (P - Q) (by simpa using q.sub p)
  choose P a using A
  have L (x : V) : ∃ f : k⟦X⟧, ∀ n (Q : Polynomial k), π ^ n ∣ x - aeval π Q → X ^ n ∣ f - (Q : k⟦X⟧) :=
    (exists_limit (fun n => P n x) fun n => E ((pow_dvd_pow _ n.le_succ).trans (a _ x)) (a n x)).imp fun f l n Q q => by
      simpa using (l n).add (E (a n x) q)
  choose φ l using L
  have b n x := l x n _ (a n x)
  have U {x f} (Q : ℕ → Polynomial k) (p : ∀ n, π ^ n ∣ x - aeval π (Q n)) (q : ∀ n, X ^ n ∣ f - (Q n : k⟦X⟧)) : φ x = f :=
    eq_of_dvd fun n => by simpa using (l x n _ (p n)).sub (q n)
  have K c : φ (algebraMap k V c) = C c := U (fun _ => .C c) (by simp) (by simp)
  let ψ : V →ₐ[k] k⟦X⟧ := ⟨.mk' ⟨⟨φ, by simpa using K 1⟩, fun x y =>
    U (fun n => P n x * P n y) (fun n => by simpa using dvd_mul_sub_mul (a n x) (a n y)) fun n => by simpa using dvd_mul_sub_mul (b n x) (b n y)⟩
    fun x y => U (fun n => P n x + P n y) (fun n => by simpa [sub_add_sub_comm] using (a n x).add (a n y))
      fun n => by simpa [sub_add_sub_comm] using (b n x).add (b n y), K⟩
  have e : ψ π = X := U (fun _ => .X) (by simp) (by simp)
  refine ⟨ψ, e, fun x n => ?_⟩
  obtain ⟨c, d⟩ := h x
  have : constantCoeff (ψ x) = c := by simpa [e, X_dvd_iff, sub_eq_zero] using map_dvd ψ d
  rw [isUnit_iff_constantCoeff, this, isUnit_iff_ne_zero]
  rintro rfl; simp [n] at d

end GaussianFoundations.Laurent.Power
