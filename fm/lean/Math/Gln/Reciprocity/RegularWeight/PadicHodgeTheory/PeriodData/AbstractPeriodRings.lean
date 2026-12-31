import Mathlib.Algebra.BigOperators.Ring.Finset
import Gln.ForMathlib.Compatibility.ShortNames
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Field.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Basic
import Mathlib
section

open scoped Classical

namespace PhiModuleTheory.X.AbstractPeriodRings
variable {F B D : Type} [Field F] [CommRing B] [CommRing D]

structure Ax (j : F →+* B) (ι : B →+* D) (φ : B →+* B) (t : B) (w : F) (ξ : D) (e : ℕ) : Prop where
  e_pos : 0 < e
  w_ne : w ≠ 0
  fix : ∀ a, φ (j a) = j a
  tMemNonZeroDivisors : t ∈ nonZeroDivisors B
  t_φ : φ t = j w ^ e * t
  t_ι : Associated (ι t) ξ
  xi_mem_nonZeroDivisors : ξ ∈ nonZeroDivisors D
  ξ_nu : ¬ IsUnit ξ
  red : IsReduced D
  inj : Function.Injective ι
  fs4 : ∀ x, (∀ m, ξ ∣ ι (φ^[m + 1] x)) → t ∣ φ x
  fs2 : ∀ (k : ℕ) x, φ x = j w ^ (e * k) * x → ξ ^ k ∣ ι x → ∃ a, x = j a * t ^ k
  lift : ∀ (k : ℕ) y, ∃ x, φ x = j w ^ (e * k) * x ∧ ξ ^ k ∣ ι x - y

variable {j : F →+* B} {ι : B →+* D} {φ : B →+* B} {t : B} {w : F} {ξ : D} {e : ℕ}

theorem unit_j {a : F} (h : a ≠ 0) : IsUnit (j a) := (IsUnit.mk0 a h).map j

theorem j_inv {a : F} (h : a ≠ 0) : j a * j a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h, map_one]

theorem can {S : Type} [CommRing S] {a x y : S} (ha : a ∈ nonZeroDivisors S) (h : a * x = a * y) : x = y :=
  sub_eq_zero.1 ((mul_left_mem_nonZeroDivisors_eq_zero_iff ha).1 (by rw [mul_sub, h, sub_self]))

theorem right_mem_nonZeroDivisors_of_mul {S : Type} [CommRing S] {a b : S} (h : a * b ∈ nonZeroDivisors S) : b ∈ nonZeroDivisors S :=
  mem_nonZeroDivisors_iff_right.2 fun x hx =>
    (mul_right_mem_nonZeroDivisors_eq_zero_iff h).1 (by rw [mul_comm a b, ← mul_assoc, hx, zero_mul])

theorem iter_eig (R : Ax j ι φ t w ξ e) {c : F} {x : B} (h : φ x = j c * x) (m : ℕ) :
    φ^[m] x = j c ^ m * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_pow, R.fix, h]; ring

theorem t_dvd_of_eigenvector_of_xi_dvd (R : Ax j ι φ t w ξ e) {c : F} (hc : c ≠ 0) {x : B} (h : φ x = j c * x) (hd : ξ ∣ ι x) :
    t ∣ x := by
  have := R.fs4 x fun m => by
    rw [iter_eig R h, map_mul]
    exact hd.mul_left _
  rw [h] at this
  exact (unit_j hc).dvd_mul_left.1 this

theorem t_pow_dvd_of_eigenvector_of_xi_pow_dvd (R : Ax j ι φ t w ξ e) (N : ℕ) : ∀ {c : F} (_ : c ≠ 0) {x : B} (_ : φ x = j c * x)
    (_ : ξ ^ N ∣ ι x), t ^ N ∣ x := by
  induction N with
  | zero => intro _ _ _ _ _; simp
  | succ N ih =>
    intro c hc x h hd
    obtain ⟨y, rfl⟩ := t_dvd_of_eigenvector_of_xi_dvd R hc h ((dvd_pow_self ξ (Nat.succ_ne_zero N)).trans hd)
    have hw : w ^ e ≠ 0 := pow_ne_zero _ R.w_ne
    have e1 : φ y = j (c * (w ^ e)⁻¹) * y := by
      refine can R.tMemNonZeroDivisors ((unit_j (j := j) hw).mul_left_cancel ?_)
      rw [map_mul, R.t_φ] at h
      have h4 := j_inv (j := j) hw
      rw [map_mul]
      rw [map_pow] at h4 ⊢
      linear_combination h - j c * t * y * h4
    have e2 : ξ ^ N ∣ ι y := by
      obtain ⟨u, hu⟩ := R.t_ι
      have h5 : ξ ^ (N + 1) ∣ ξ * ((u⁻¹ : Dˣ) * ι y) := by
        have : ι (t * y) = ξ * ((u⁻¹ : Dˣ) * ι y) * (1 : D) + 0 := by
          rw [map_mul, ← hu, mul_one, add_zero]
          simp [mul_comm, mul_left_comm]
        simpa [this] using hd
      rw [pow_succ'] at h5
      obtain ⟨r, hr⟩ := h5
      have h6 : (u⁻¹ : Dˣ) * ι y = ξ ^ N * r := can R.xi_mem_nonZeroDivisors (by rw [hr]; ring)
      exact (Units.isUnit _).dvd_mul_left.1 ⟨r, h6⟩
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (mul_ne_zero hc (inv_ne_zero hw)) e1 e2)

theorem neg_zero (R : Ax j ι φ t w ξ e) {d : ℕ} (hd : 0 < d) {z : B} (h : j w ^ d * φ z = z) : z = 0 := by
  have hφ : φ (z ^ e * t ^ d) = z ^ e * t ^ d := by
    rw [map_mul, map_pow, map_pow, R.t_φ, mul_pow]
    conv_rhs => rw [← h]
    rw [mul_pow]
    ring
  obtain ⟨a, ha⟩ := R.fs2 0 (z ^ e * t ^ d) (by rw [mul_zero, pow_zero, one_mul]; exact hφ) (by simp)
  rw [pow_zero, mul_one] at ha
  have ha0 : a = 0 := by
    by_contra h0
    refine R.ξ_nu (isUnit_of_dvd_unit ?_ ((unit_j (j := j) h0).map ι))
    rw [← ha, map_mul, map_pow ι t]
    exact R.t_ι.symm.dvd.trans ((dvd_pow_self _ hd.ne').mul_left _)
  rw [ha0, map_zero] at ha
  have h1 : z ^ e = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem R.tMemNonZeroDivisors d)).1 ha
  have h2 : ι z ^ e = 0 := by rw [← map_pow, h1, map_zero]
  have := R.red
  exact R.inj (by rw [map_zero]; exact pow_eq_zero_iff R.e_pos.ne' |>.1 h2)

section pair
variable {τ τ' : B} {K K' N : ℕ} {v : F}

theorem associated_map_mul_map_pow (R : Ax j ι φ t w ξ e) (hv : v ≠ 0) (hp : τ * τ' = j v * t ^ N) :
    Associated (ι τ * ι τ') (ξ ^ N) := by
  rw [← map_mul, hp, map_mul, map_pow]
  exact ((R.t_ι.pow_pow (n := N))).symm.trans (associated_unit_mul_right _ _ ((unit_j hv).map ι)) |>.symm

theorem mem_nonZeroDivisors_of_mul_eq_mul_pow (R : Ax j ι φ t w ξ e) (hv : v ≠ 0) (hp : τ * τ' = j v * t ^ N) : τ' ∈ nonZeroDivisors B := by
  refine right_mem_nonZeroDivisors_of_mul (a := τ) ?_
  rw [hp]
  exact mul_mem (IsUnit.mem_nonZeroDivisors (unit_j hv)) (pow_mem R.tMemNonZeroDivisors N)

theorem map_mem_nonZeroDivisors_of_mul_eq_mul_pow (R : Ax j ι φ t w ξ e) (hv : v ≠ 0) (hp : τ * τ' = j v * t ^ N) :
    ι τ' ∈ nonZeroDivisors D := by
  obtain ⟨u, hu⟩ := associated_map_mul_map_pow R hv hp
  refine right_mem_nonZeroDivisors_of_mul (a := ι τ * (u : D)) ?_
  rw [show ι τ * (u : D) * ι τ' = ι τ * ι τ' * u by ring, hu]
  exact pow_mem R.xi_mem_nonZeroDivisors N

theorem exists_eq_mul_tau_of_eigenvector_of_dvd (R : Ax j ι φ t w ξ e) (h2 : φ τ' = j w ^ K' * τ') (hv : v ≠ 0)
    (hp : τ * τ' = j v * t ^ N) (hK : K + K' = e * N) (x : B) (hx : φ x = j w ^ K * x) (hd : ι τ ∣ ι x) :
    ∃ a, x = j a * τ := by
  have hA := associated_map_mul_map_pow R hv hp
  have e1 : φ (x * τ') = j w ^ (e * N) * (x * τ') := by
    rw [map_mul, hx, h2, ← hK, pow_add]; ring
  have e2 : ξ ^ N ∣ ι (x * τ') := by
    rw [map_mul]
    exact hA.symm.dvd.trans (mul_dvd_mul_right hd _)
  obtain ⟨a, ha⟩ := R.fs2 N _ e1 e2
  refine ⟨a * v⁻¹, can (pow_mem R.tMemNonZeroDivisors N) ?_⟩
  have hi := j_inv (j := j) hv
  rw [map_mul]
  linear_combination (τ * j v⁻¹) * ha - (j v⁻¹ * x) * hp - (x * t ^ N) * hi

theorem exists_eigenvector_tau_dvd_sub (R : Ax j ι φ t w ξ e) (h1 : φ τ = j w ^ K * τ) (h2 : φ τ' = j w ^ K' * τ') (hv : v ≠ 0)
    (hp : τ * τ' = j v * t ^ N) (hK : K + K' = e * N) (b : D) :
    ∃ x, φ x = j w ^ K * x ∧ ι τ ∣ ι x - b := by
  have hA := associated_map_mul_map_pow R hv hp
  have hn := mem_nonZeroDivisors_of_mul_eq_mul_pow R hv hp
  have hnD := map_mem_nonZeroDivisors_of_mul_eq_mul_pow R hv hp
  obtain ⟨x, x1, x2⟩ := R.lift N (ι τ' * b)
  have d1 : ι τ' ∣ ξ ^ N := (Dvd.intro_left _ rfl).trans hA.dvd
  have d2 : ι τ' ∣ ι x := by
    have := dvd_add (d1.trans x2) (Dvd.intro _ rfl : ι τ' ∣ ι τ' * b)
    simpa using this
  obtain ⟨r, hr⟩ := d2
  have hw : w ^ (e * N + K) ≠ 0 := pow_ne_zero _ R.w_ne
  have e1 : φ (x * τ) = j (w ^ (e * N + K)) * (x * τ) := by
    rw [map_mul, x1, h1, map_pow, pow_add]; ring
  have e2 : ξ ^ N ∣ ι (x * τ) := by
    rw [map_mul, hr]
    exact hA.symm.dvd.trans ⟨r, by ring⟩
  obtain ⟨s, hs⟩ := t_pow_dvd_of_eigenvector_of_xi_pow_dvd R N hw e1 e2
  have hi := j_inv (j := j) hv
  have e3 : x * j v = τ' * s := can (pow_mem R.tMemNonZeroDivisors N) (by linear_combination τ' * hs - x * hp)
  have e4 : x = τ' * (j v⁻¹ * s) := by linear_combination (-x) * hi + j v⁻¹ * e3
  have hwK : IsUnit (j w ^ K') := (unit_j R.w_ne).pow K'
  refine ⟨j v⁻¹ * s, ?_, ?_⟩
  · refine can hn (hwK.mul_left_cancel ?_)
    have e5 := congrArg φ e4
    rw [x1, map_mul, h2, ← hK, pow_add] at e5
    rw [map_mul, R.fix] at e5
    rw [map_mul, R.fix]
    linear_combination (-1 : B) * e5 + j w ^ K * j w ^ K' * e4
  · obtain ⟨d, hd⟩ := x2
    obtain ⟨u, hu⟩ := hA
    refine ⟨(u : D) * d, can hnD ?_⟩
    rw [map_mul, mul_sub]
    have e6 : ι x = ι τ' * (ι (j v⁻¹) * ι s) := by rw [e4]; simp
    linear_combination hd - e6 + d * (-1 : D) * hu
end pair

section prod
variable {S : Type} [Fintype S] {ts : S → B}

theorem eig_prod (hs : ∀ σ, φ (ts σ) = j w * ts σ) (ks : S → ℕ) :
    φ (∏ σ, ts σ ^ ks σ) = j w ^ (∑ σ, ks σ) * ∏ σ, ts σ ^ ks σ := by
  rw [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun σ _ => by rw [map_pow, hs, mul_pow]

theorem ex_T (R : Ax j ι φ t w ξ e) (hs : ∀ σ, φ (ts σ) = j w * ts σ) (hc : Fintype.card S = e)
    (hT : Associated (ι (∏ σ, ts σ)) ξ) : ∃ v, v ≠ 0 ∧ ∏ σ, ts σ = j v * t := by
  have h1 := eig_prod hs fun _ => 1
  simp only [pow_one, Finset.sum_const, Finset.card_univ, hc, smul_eq_mul, mul_one] at h1
  obtain ⟨a, ha⟩ := R.fs2 1 (∏ σ, ts σ) (by rw [mul_one]; exact h1) (by rw [pow_one]; exact hT.symm.dvd)
  refine ⟨a, fun h0 => R.ξ_nu ?_, by rw [ha, pow_one]⟩
  rw [ha, h0, map_zero, zero_mul, map_zero] at hT
  have hx : ξ = 0 := (associated_zero_iff_eq_zero _).1 hT.symm
  have h01 : (1 : D) = 0 := by
    have := (mul_left_mem_nonZeroDivisors_eq_zero_iff R.xi_mem_nonZeroDivisors (x := 1)).1 (by rw [hx, zero_mul])
    exact this
  have : Subsingleton D := subsingleton_of_zero_eq_one h01.symm
  exact isUnit_of_subsingleton ξ

theorem fs_abs (R : Ax j ι φ t w ξ e) (hs : ∀ σ, φ (ts σ) = j w * ts σ) (hc : Fintype.card S = e)
    (hT : Associated (ι (∏ σ, ts σ)) ξ) (ks : S → ℕ) :
    (∀ b : D, ∃ x, φ x = j w ^ (∑ σ, ks σ) * x ∧ ι (∏ σ, ts σ ^ ks σ) ∣ ι x - b) ∧
    ∀ x, φ x = j w ^ (∑ σ, ks σ) * x → ι (∏ σ, ts σ ^ ks σ) ∣ ι x → ∃ a, x = j a * ∏ σ, ts σ ^ ks σ := by
  obtain ⟨v, hv, e1⟩ := ex_T R hs hc hT
  set N := ∑ σ, ks σ
  have hle : ∀ σ, ks σ ≤ N := fun σ => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ)
  have hp : (∏ σ, ts σ ^ ks σ) * ∏ σ, ts σ ^ (N - ks σ) = j (v ^ N) * t ^ N := by
    rw [← Finset.prod_mul_distrib, map_pow, ← mul_pow, ← e1, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun σ _ => by rw [← pow_add, Nat.add_sub_cancel' (hle σ)]
  have hK : N + ∑ σ, (N - ks σ) = e * N := by
    have : ∑ σ, (ks σ + (N - ks σ)) = e * N := by
      rw [Finset.sum_congr rfl fun σ _ => Nat.add_sub_cancel' (hle σ)]
      simp [hc]
    rw [← this, Finset.sum_add_distrib]
  exact ⟨exists_eigenvector_tau_dvd_sub R (eig_prod hs ks) (eig_prod hs _) (pow_ne_zero _ hv) hp hK,
    exists_eq_mul_tau_of_eigenvector_of_dvd R (eig_prod hs _) (pow_ne_zero _ hv) hp hK⟩
end prod
end PhiModuleTheory.X.AbstractPeriodRings
end
section

open scoped Classical Matrix

namespace PhiModuleTheory.X.FrobeniusLatticeDivision
open PhiModuleTheory.X.AbstractPeriodRings
variable {F B D : Type} [Field F] [CommRing B] [CommRing D]

theorem comm_of {n : ℕ} {s : B} (hs : s ∈ nonZeroDivisors B) {P Q : Matrix (Fin n) (Fin n) B}
    (h : P * Q = s • (1 : Matrix (Fin n) (Fin n) B)) : Q * P = s • (1 : Matrix (Fin n) (Fin n) B) := by
  have hd : P.det ∈ nonZeroDivisors B := by
    have e := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, mul_comm] at e
    exact right_mem_nonZeroDivisors_of_mul (a := Q.det) (by rw [e]; exact pow_mem hs _)
  have e1 : P * (Q * P) = P * (s • (1 : Matrix (Fin n) (Fin n) B)) := by
    rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have e2 := congrArg (fun M => P.adjugate * M) e1
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul] at e2
  simp only [Matrix.smul_mul, Matrix.one_mul] at e2
  ext a b
  have e3 := congrFun (congrFun e2 a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at e3
  exact can hd (by simpa using e3)

variable {j : F →+* B} {ι : B →+* D} {φ : B →+* B} {t : B} {w : F} {ξ : D} {e n N : ℕ}
  {k : Fin n → ℕ} {P Q X : Matrix (Fin n) (Fin n) B} {M : Matrix (Fin n) (Fin n) D}

theorem pow_mul_frobenius_entry_eq (R : Ax j ι φ t w ξ e) (hPQ : P * Q = t ^ N • (1 : Matrix (Fin n) (Fin n) B))
    (hφ : P.map φ = P * Matrix.diagonal fun i => j w ^ k i) (i l : Fin n) :
    j w ^ k i * φ (Q i l) = j w ^ (e * N) * Q i l := by
  have hs : t ^ N ∈ nonZeroDivisors B := pow_mem R.tMemNonZeroDivisors N
  have h1 : P * ((Matrix.diagonal fun i => j w ^ k i) * Q.map φ) =
      (j w ^ (e * N) * t ^ N) • (1 : Matrix (Fin n) (Fin n) B) := by
    rw [← Matrix.mul_assoc, ← hφ, ← Matrix.map_mul (f := φ), hPQ]
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      apply_ite φ, map_pow, R.t_φ, map_zero, mul_pow, pow_mul]
  have h2 := congrArg (fun Z => Q * Z) h1
  simp only [← Matrix.mul_assoc, comm_of hs hPQ, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
  have h3 := congrFun (congrFun h2 i) l
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.map_apply] at h3
  exact can hs (by rw [h3]; ring)

theorem pow_mul_frobenius_mul_entry_eq (R : Ax j ι φ t w ξ e) (hPQ : P * Q = t ^ N • (1 : Matrix (Fin n) (Fin n) B))
    (hφ : P.map φ = P * Matrix.diagonal fun i => j w ^ k i)
    (hX : X.map φ = X * Matrix.diagonal fun i => j w ^ k i) (a b : Fin n) :
    j w ^ k a * φ ((Q * X) a b) = j w ^ (k b + e * N) * (Q * X) a b := by
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 := congrFun (congrFun hX l) b
  simp only [Matrix.map_apply, Matrix.mul_diagonal] at h1
  rw [h1, pow_add]
  linear_combination (X l b * j w ^ k b) * pow_mul_frobenius_entry_eq R hPQ hφ a l

theorem div_lat (R : Ax j ι φ t w ξ e) (hPQ : P * Q = t ^ N • (1 : Matrix (Fin n) (Fin n) B))
    (hφ : P.map φ = P * Matrix.diagonal fun i => j w ^ k i)
    (hX : X.map φ = X * Matrix.diagonal fun i => j w ^ k i)
    (hM : (Q * X).map ι = ι t ^ N • M) :
    ∃ C : Matrix (Fin n) (Fin n) B, X = P * C ∧ C.map ι = M ∧ ∀ a b,
      (k a ≤ k b → φ (C a b) = j w ^ (k b - k a) * C a b) ∧ (k b < k a → C a b = 0) := by
  have hs : t ^ N ∈ nonZeroDivisors B := pow_mem R.tMemNonZeroDivisors N
  obtain ⟨u, hu⟩ := R.t_ι
  have hit : ι t ^ N ∈ nonZeroDivisors D := by
    refine pow_mem (right_mem_nonZeroDivisors_of_mul (a := (u : D)) ?_) N
    rw [mul_comm, hu]; exact R.xi_mem_nonZeroDivisors
  have hw : ∀ m : ℕ, w ^ m ≠ 0 := fun m => pow_ne_zero m R.w_ne
  have hwu : ∀ m : ℕ, IsUnit (j w ^ m) := fun m => (unit_j R.w_ne).pow m
  have hY := pow_mul_frobenius_mul_entry_eq R hPQ hφ hX
  have hMe : ∀ a b, ι ((Q * X) a b) = ι t ^ N * M a b := fun a b => by
    simpa using congrFun (congrFun hM a) b
  have hd : ∀ a b, t ^ N ∣ (Q * X) a b := fun a b => by
    have hc : φ ((Q * X) a b) = j (w ^ (k b + e * N) * (w ^ k a)⁻¹) * (Q * X) a b := by
      refine (hwu (k a)).mul_left_cancel ?_
      have hi := j_inv (j := j) (hw (k a))
      rw [hY, map_mul]
      rw [map_pow] at hi ⊢
      linear_combination (-(j w ^ (k b + e * N)) * (Q * X) a b) * hi
    refine t_pow_dvd_of_eigenvector_of_xi_pow_dvd R N (mul_ne_zero (hw _) (inv_ne_zero (hw _))) hc ?_
    rw [hMe]
    exact (R.t_ι.symm.pow_pow (n := N)).dvd.mul_right _
  choose C hC using hd
  refine ⟨Matrix.of C, ?_, ?_, fun a b => ?_⟩
  · have h1 : P * (Q * X) = t ^ N • (P * Matrix.of C) := by
      rw [← Matrix.mul_smul]
      congr 1
      ext a b
      simp [hC]
    rw [← Matrix.mul_assoc, hPQ, Matrix.smul_mul, Matrix.one_mul] at h1
    ext a b
    have h2 := congrFun (congrFun h1 a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at h2
    exact can hs h2
  · ext a b
    refine can hit ?_
    have := hMe a b
    rw [hC, map_mul, map_pow] at this
    simpa using this
  · have h1 : j w ^ k a * φ (C a b) = j w ^ k b * C a b := by
      have h2 := hY a b
      rw [hC a b, map_mul, map_pow, R.t_φ, mul_pow, ← pow_mul] at h2
      refine can hs ((hwu (e * N)).mul_left_cancel ?_)
      rw [pow_add] at h2
      linear_combination h2
    have h1' : j w ^ k a * φ (Matrix.of C a b) = j w ^ k b * Matrix.of C a b := h1
    refine ⟨fun h => (hwu (k a)).mul_left_cancel ?_, fun h => ?_⟩
    · rw [h1', ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
    · refine neg_zero R (Nat.sub_pos_of_lt h) ((hwu (k b)).mul_left_cancel ?_)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le, h1']
end PhiModuleTheory.X.FrobeniusLatticeDivision
end
section

open scoped Matrix
open Matrix

namespace PhiModuleTheory.T
namespace TriangularSelection
noncomputable section

section
variable {T T' : Type} [CommRing T] [CommRing T'] {a b : ℕ} {c : Type} [Fintype c]
def tri (X : Matrix (Fin a) (Fin a) T) (Y : Matrix (Fin a) (Fin b) T) (Z : Matrix (Fin b) (Fin b) T) :
    Matrix (Fin (a + b)) (Fin (a + b)) T := reindex finSumFinEquiv finSumFinEquiv (fromBlocks X Y 0 Z)
def up (Z : Matrix (Fin (a + b)) c T) : Matrix (Fin a) c T := fun i j => Z (finSumFinEquiv (Sum.inl i)) j
def lo (Z : Matrix (Fin (a + b)) c T) : Matrix (Fin b) c T := fun i j => Z (finSumFinEquiv (Sum.inr i)) j
def lf (Z : Matrix c (Fin (a + b)) T) : Matrix c (Fin a) T := fun i j => Z i (finSumFinEquiv (Sum.inl j))
def rt (Z : Matrix c (Fin (a + b)) T) : Matrix c (Fin b) T := fun i j => Z i (finSumFinEquiv (Sum.inr j))

theorem lo_tri (X Y) (Z : Matrix (Fin b) (Fin b) T) (N : Matrix (Fin (a + b)) c T) :
    lo (tri (a := a) X Y Z * N) = Z * lo N := by
  ext i j
  simp only [lo, tri, Matrix.mul_apply, reindex_apply, submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type]
theorem lf_mul_tri (X : Matrix (Fin a) (Fin a) T) (Y) (Z : Matrix (Fin b) (Fin b) T)
    (N : Matrix c (Fin (a + b)) T) : lf (N * tri X Y Z) = lf N * X := by
  ext i j
  simp only [lf, tri, Matrix.mul_apply, reindex_apply, submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type]
theorem tri_map (f : T →+* T') (X : Matrix (Fin a) (Fin a) T) (Y) (Z : Matrix (Fin b) (Fin b) T) :
    (tri X Y Z).map f = tri (X.map f) (Y.map f) (Z.map f) := by
  ext i j
  simp only [tri, reindex_apply, Matrix.map_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
theorem upperRows_mul_leftCols_eq_one {A : Matrix (Fin (a + b)) c T} {B : Matrix c (Fin (a + b)) T} (h : A * B = 1) :
    up A * lf B = 1 := by
  ext i j
  have := congrFun (congrFun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
  simpa [one_apply, Matrix.mul_apply, up, lf] using this
theorem lowerRows_mul_rightCols_eq_one {A : Matrix (Fin (a + b)) c T} {B : Matrix c (Fin (a + b)) T} (h : A * B = 1) :
    lo A * rt B = 1 := by
  ext i j
  have := congrFun (congrFun h (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
  simpa [one_apply, Matrix.mul_apply, lo, rt] using this
theorem lowerRows_mul_leftCols_eq_zero {A : Matrix (Fin (a + b)) c T} {B : Matrix c (Fin (a + b)) T} (h : A * B = 1) :
    lo A * lf B = 0 := by
  ext i j
  have ne : finSumFinEquiv (m := a) (n := b) (Sum.inr i) ≠ finSumFinEquiv (Sum.inl j) := fun e => by
    simpa using finSumFinEquiv.injective e
  have := congrFun (congrFun h (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inl j))
  rw [Matrix.one_apply_ne ne, Matrix.mul_apply] at this
  simpa [Matrix.mul_apply, lo, lf] using this

theorem inv_eq {m : Type} [Fintype m] [DecidableEq m] (σ : T →+* T) {R A B : Matrix m m T} {d : Matrix m m T}
    (h : R * A.map σ * d = A) (hAB : A * B = 1) : B.map σ = d * B * R := by
  have h1 : A.map σ * B.map σ = 1 := by
    rw [← Matrix.map_mul, hAB]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have h2 : (B * R * A.map σ) * d = 1 := by
    rw [Matrix.mul_assoc B, Matrix.mul_assoc B, h, mul_eq_one_comm.1 hAB]
  have h3 : (d * B * R) * A.map σ = 1 := by
    have := mul_eq_one_comm.1 h2
    simpa only [Matrix.mul_assoc] using this
  calc B.map σ = (d * B * R) * A.map σ * B.map σ := by rw [h3, Matrix.one_mul]
    _ = d * B * R := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

theorem pat (σ : T →+* T) {R₁ : Matrix (Fin a) (Fin a) T} {Y} {R₂ : Matrix (Fin b) (Fin b) T}
    {A B : Matrix (Fin (a + b)) (Fin (a + b)) T} {A₁ : Matrix (Fin a) (Fin a) T}
    {A₂ B₂ : Matrix (Fin b) (Fin b) T} {d d₁ d₂} (hAB : A * B = 1) (hA₂ : A₂ * B₂ = 1)
    (h : tri R₁ Y R₂ * A.map σ * diagonal d = A) (h₁ : R₁ * A₁.map σ * diagonal d₁ = A₁)
    (h₂ : R₂ * A₂.map σ * diagonal d₂ = A₂) :
    (B₂ * lo A).map σ * diagonal d = diagonal d₂ * (B₂ * lo A) ∧
      (lf B * A₁).map σ * diagonal d₁ = diagonal d * (lf B * A₁) := by
  have l : R₂ * (lo A).map σ * diagonal d = lo A := by
    conv_rhs => rw [← h, Matrix.mul_assoc]
    rw [lo_tri, Matrix.mul_assoc]; rfl
  have e₂ := inv_eq σ h₂ hA₂
  have e := inv_eq σ h hAB
  have e' : (lf B).map σ = diagonal d * lf B * R₁ := by
    have : (lf B).map σ = lf (B.map σ) := rfl
    rw [this, e, lf_mul_tri]; rfl
  constructor
  · rw [Matrix.map_mul, e₂]
    conv_rhs => rw [← l]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.map_mul, e']
    conv_rhs => rw [← h₁]
    simp only [Matrix.mul_assoc]
end

theorem multiset_map_sum_elim_eq_add {a b : ℕ} (w₁ : Fin a → ℤ) (w₂ : Fin b → ℤ) :
    (Finset.univ : Finset (Fin (a + b))).val.map (Sum.elim w₁ w₂ ∘ finSumFinEquiv.symm) =
      Finset.univ.val.map w₁ + Finset.univ.val.map w₂ := by
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, ← Finset.univ_disjSum_univ]
  change Multiset.map _ (Multiset.disjSum _ _) = _
  rw [Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

theorem multiset_weights_eq_add_of_support {K : Type} [Field K] {a b : ℕ} {w : Fin (a + b) → ℤ} {w₁ : Fin a → ℤ} {w₂ : Fin b → ℤ}
    {D : Matrix (Fin b) (Fin (a + b)) K} {E : Matrix (Fin (a + b)) (Fin a) K}
    {T₁ : Matrix (Fin a) (Fin (a + b)) K} {D' : Matrix (Fin (a + b)) (Fin b) K}
    (h1 : T₁ * E = 1) (h2 : D * D' = 1) (h3 : D * E = 0)
    (pD : ∀ k l, D k l ≠ 0 → w l = w₂ k) (pE : ∀ l k, E l k ≠ 0 → w l = w₁ k) :
    Finset.univ.val.map w = Finset.univ.val.map w₁ + Finset.univ.val.map w₂ := by
  classical
  let D'' : Matrix (Fin (a + b)) (Fin b) K := fun l k => if w l = w₂ k then D' l k else 0
  have h4 : D * D'' = 1 := by
    ext k k'
    by_cases e : w₂ k = w₂ k'
    · rw [← h2, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases z : D k l = 0
      · simp [z]
      · simp [D'', ← e, pD k l z]
    · rw [Matrix.mul_apply, Matrix.one_apply_ne fun h => e (congrArg _ h)]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases z : D k l = 0
      · simp [z]
      · simp [D'', pD k l z, e]
  let S : Matrix (Fin (a + b)) (Fin a ⊕ Fin b) K := fromCols E D''
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  have h6 : fromRows T₁ D * S = fromBlocks 1 (T₁ * D'') 0 1 := by
    simp only [S]
    rw [fromRows_mul_fromCols, h1, h4, h3]
  have h7 : IsUnit (S.submatrix id e.symm).det := by
    have k : (fromRows T₁ D).submatrix e.symm id * S.submatrix id e.symm =
        (fromBlocks 1 (T₁ * D'') 0 1).submatrix e.symm e.symm := by
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, h6]
    have k2 := congrArg Matrix.det k
    rw [det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, det_one, mul_one, mul_comm] at k2
    exact IsUnit.of_mul_eq_one _ k2
  rw [Matrix.det_apply] at h7
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h7.ne_zero
  have hπ' : ∀ i, S (π i) (e.symm i) ≠ 0 := fun i => by
    have : ∏ i, (S.submatrix id e.symm) (π i) i ≠ 0 := fun z => hπ (by rw [z, smul_zero])
    exact Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ _)
  have key : ∀ l c, S l c ≠ 0 → w l = Sum.elim w₁ w₂ c := by
    rintro l (k | k) hz
    · exact pE _ _ hz
    · by_contra hne
      exact hz (if_neg hne)
  have h8 : w ∘ π = Sum.elim w₁ w₂ ∘ e.symm := funext fun i => key _ _ (hπ' i)
  rw [← multiset_map_sum_elim_eq_add, ← h8, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem sel {K : Type} [Field K] {a : ℕ} {ι : Type} [Fintype ι] {X : Matrix ι (Fin a) K}
    {Z : Matrix (Fin a) ι K} (h : Z * X = 1) : ∃ f : Fin a → ι, IsUnit (X.submatrix f id) := by
  classical
  have top : Submodule.span K (Set.range X.row) = ⊤ := by
    refine top_unique fun v _ => ?_
    have : v = ∑ l, (v ᵥ* Z) l • X.row l := by
      have k : (v ᵥ* Z) ᵥ* X = v := by rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_one]
      conv_lhs => rw [← k]
      ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨s, hs, hsp, li⟩ := exists_linearIndependent K (Set.range X.row)
  rw [top] at hsp
  let B := Module.Basis.mk li (by rw [Subtype.range_coe, hsp])
  have : Fintype s := (Set.Finite.subset (Set.finite_range _) hs).fintype
  have card : Fintype.card s = a := by
    rw [← Module.finrank_eq_card_basis B]; simp
  let q : Fin a ≃ s := (Fintype.equivFinOfCardEq card).symm
  choose f hf using fun i => hs (q i).2
  refine ⟨f, Matrix.linearIndependent_rows_iff_isUnit.1 ?_⟩
  have : (X.submatrix f id).row = Subtype.val ∘ q := by
    funext i; exact hf i
  rw [this]
  exact li.comp _ q.injective

theorem sel' {K : Type} [CommRing K] (hK : IsField K) {a : ℕ} {ι : Type} [Fintype ι] {X : Matrix ι (Fin a) K}
    {Z : Matrix (Fin a) ι K} (h : Z * X = 1) : ∃ f : Fin a → ι, IsUnit (X.submatrix f id) := by
  letI := hK.toField
  exact sel h

end
end TriangularSelection
end PhiModuleTheory.T
end
section

open Filter

namespace PhiModuleTheory.T.BoundedSequenceResidue

variable (F : Type) [NormedField F]

def Bd : Subring (ℕ → F) where
  carrier := {f | ∃ C : ℝ, ∀ j, ‖f j‖ ≤ C}
  mul_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C * D, fun j => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hC j) (hD j) (norm_nonneg _) ((norm_nonneg _).trans (hC j))
  one_mem' := ⟨1, fun j => by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun j => (norm_add_le _ _).trans (add_le_add (hC j) (hD j))⟩
  zero_mem' := ⟨0, fun j => by simp⟩
  neg_mem' := by
    rintro f ⟨C, hC⟩
    exact ⟨C, fun j => by simpa using hC j⟩

variable {F}

theorem Bd.bound (f : Bd F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖f.1 j‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.2
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

variable (F)

def ev (j : ℕ) : Bd F →+* F := (Pi.evalRingHom _ j).comp (Bd F).subtype

def cst : F →+* Bd F where
  toFun a := ⟨fun _ => a, ‖a‖, fun _ => le_rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {F}

theorem ev_apply (j : ℕ) (f : Bd F) : ev F j f = f.1 j := rfl
theorem ev_cst (j : ℕ) (a : F) : ev F j (cst F a) = a := rfl

theorem Bd.ext' {f g : Bd F} (h : ∀ j, ev F j f = ev F j g) : f = g :=
  Subtype.ext (funext h)

theorem isUnit_of_lower (f : Bd F) {ε : ℝ} (hε : 0 < ε) (h : ∀ j, ε ≤ ‖f.1 j‖) : IsUnit f := by
  have hne : ∀ j, f.1 j ≠ 0 := fun j h0 => by
    have := h j
    rw [h0, norm_zero] at this
    linarith
  refine IsUnit.of_mul_eq_one (⟨fun j => (f.1 j)⁻¹, ε⁻¹, fun j => ?_⟩ : Bd F) ?_
  · rw [norm_inv]
    exact inv_anti₀ hε (h j)
  · exact Bd.ext' fun j => by simp [ev_apply, hne j]

variable (F)
variable (U : Ultrafilter ℕ)

def UltrafilterNullIdeal₆ : Ideal (Bd F) where
  carrier := {f | ∀ ε : ℝ, 0 < ε → ∀ᶠ j in (U : Filter ℕ), ‖f.1 j‖ < ε}
  add_mem' := by
    intro f g hf hg ε hε
    filter_upwards [hf (ε / 2) (by positivity), hg (ε / 2) (by positivity)] with j h1 h2
    calc ‖(f + g).1 j‖ ≤ ‖f.1 j‖ + ‖g.1 j‖ := norm_add_le _ _
      _ < ε := by linarith
  zero_mem' := fun ε hε => Eventually.of_forall fun j => by simpa using hε
  smul_mem' := by
    intro c f hf ε hε
    obtain ⟨C, hC0, hC⟩ := Bd.bound c
    filter_upwards [hf (ε / (C + 1)) (by positivity)] with j h1
    have h2 : ‖(c • f).1 j‖ = ‖c.1 j‖ * ‖f.1 j‖ := norm_mul _ _
    rw [h2]
    calc ‖c.1 j‖ * ‖f.1 j‖ ≤ C * ‖f.1 j‖ := by gcongr; exact hC j
      _ ≤ (C + 1) * ‖f.1 j‖ := by gcongr; linarith
      _ < (C + 1) * (ε / (C + 1)) := by gcongr
      _ = ε := by field_simp

variable {F U}

theorem mem_ultrafilterNull_iff {f : Bd F} : f ∈ UltrafilterNullIdeal₆ F U ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in (U : Filter ℕ), ‖f.1 j‖ < ε :=
  Iff.rfl

theorem lower_of_notMem {f : Bd F} (h : f ∉ UltrafilterNullIdeal₆ F U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in (U : Filter ℕ), ε ≤ ‖f.1 j‖ := by
  rw [mem_ultrafilterNull_iff] at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, h⟩

theorem mem_of_eventually_zero {f : Bd F} (h : ∀ᶠ j in (U : Filter ℕ), f.1 j = 0) : f ∈ UltrafilterNullIdeal₆ F U :=
  fun ε hε => by
    filter_upwards [h] with j hj
    simpa [hj] using hε

instance ultrafilterNullIdeal_isMaximal : (UltrafilterNullIdeal₆ F U).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J x hJ hx hxJ => ?_⟩
  · obtain ⟨j, hj⟩ := (h1 1 one_pos).exists
    have : ‖(1 : Bd F).1 j‖ = 1 := norm_one
    linarith
  · classical
    obtain ⟨ε, hε, h⟩ := lower_of_notMem hx
    let y : Bd F := ⟨fun j => if ε ≤ ‖x.1 j‖ then (x.1 j)⁻¹ else 0, ε⁻¹, fun j => by
      dsimp only
      split_ifs with hj
      · rw [norm_inv]; exact inv_anti₀ hε hj
      · simpa using hε.le⟩
    have h1 : (1 - x * y) ∈ UltrafilterNullIdeal₆ F U := by
      refine mem_of_eventually_zero ?_
      filter_upwards [h] with j hj
      have hne : x.1 j ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hj
        linarith
      change 1 - x.1 j * y.1 j = 0
      simp [y, hj, hne]
    have := J.add_mem (hJ h1) (J.mul_mem_right y hxJ)
    simpa using this

variable (F U)

def BoundedQuotientResidueField : Type := Bd F ⧸ UltrafilterNullIdeal₆ F U

noncomputable instance : Field (BoundedQuotientResidueField F U) := Ideal.Quotient.field (UltrafilterNullIdeal₆ F U)

noncomputable def res : Bd F →+* BoundedQuotientResidueField F U := Ideal.Quotient.mk _

variable {F U}

theorem res_surj : Function.Surjective (res F U) := Ideal.Quotient.mk_surjective

theorem res_eq_zero {f : Bd F} : res F U f = 0 ↔ f ∈ UltrafilterNullIdeal₆ F U := Ideal.Quotient.eq_zero_iff_mem

theorem charZero_boundedQuotientResidueField [CharZero F] : CharZero (BoundedQuotientResidueField F U) :=
  charZero_of_injective_ringHom ((res F U).comp (cst F)).injective

end PhiModuleTheory.T.BoundedSequenceResidue
end
section

open Filter Matrix
open PhiModuleTheory.T.BoundedSequenceResidue

namespace PhiModuleTheory.T.MatrixProductBound

variable {F : Type} [NormedField F] {U : Ultrafilter ℕ} {n : ℕ}

abbrev eM (j : ℕ) : Matrix (Fin n) (Fin n) (Bd F) →+* Matrix (Fin n) (Fin n) F :=
  (ev F j).mapMatrix

noncomputable abbrev rM : Matrix (Fin n) (Fin n) (Bd F) →+* Matrix (Fin n) (Fin n) (BoundedQuotientResidueField F U) :=
  (res F U).mapMatrix

theorem exists_invertible_bounded_lift (X : Matrix (Fin n) (Fin n) (BoundedQuotientResidueField F U)) (hX : IsUnit X.det) :
    ∃ X1 X2 : Matrix (Fin n) (Fin n) (Bd F), rM X1 = X ∧ X1 * X2 = 1 ∧ X2 * X1 = 1 := by
  classical
  have hl : ∀ a b, ∃ f, res F U f = X a b := fun a b => res_surj _
  choose X0 hX0 using hl
  have h0 : rM (Matrix.of X0) = X := by
    ext a b
    simp [hX0]
  have hδ : (Matrix.of X0).det ∉ UltrafilterNullIdeal₆ F U := by
    intro hm
    have h1 : res F U (Matrix.of X0).det = X.det := by
      rw [RingHom.map_det]; exact congrArg _ h0
    rw [res_eq_zero.2 hm] at h1
    exact hX.ne_zero h1.symm
  obtain ⟨ε, hε, hT⟩ := lower_of_notMem hδ
  set δ := (Matrix.of X0).det with hδd
  let e : Bd F := ⟨fun j => if ε ≤ ‖δ.1 j‖ then 1 else 0, 1, fun j => by
    dsimp only
    split_ifs <;> simp⟩
  have he0 : (1 - e) ∈ UltrafilterNullIdeal₆ F U := by
    refine mem_of_eventually_zero ?_
    filter_upwards [hT] with j hj
    change 1 - (if ε ≤ ‖δ.1 j‖ then (1 : F) else 0) = 0
    simp [hj]
  have he1 : res F U e = 1 := by
    have := res_eq_zero.2 he0
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this.symm
  let X1 : Matrix (Fin n) (Fin n) (Bd F) := e • Matrix.of X0 + (1 - e) • 1
  have hX1 : rM X1 = X := by
    rw [← h0]
    ext a b
    simp [X1, he1]
  have hev : ∀ j, eM j X1 = if ε ≤ ‖δ.1 j‖ then eM j (Matrix.of X0) else 1 := by
    intro j
    ext a b
    by_cases hj : ε ≤ ‖δ.1 j‖
    · simp only [hj, if_true]
      change (e.1 j) * (X0 a b).1 j + (1 - e.1 j) * ((1 : Matrix (Fin n) (Fin n) (Bd F)) a b).1 j = _
      have : e.1 j = 1 := if_pos hj
      rw [this]
      simp [ev_apply]
    · simp only [hj, if_false]
      change (e.1 j) * (X0 a b).1 j + (1 - e.1 j) * ((1 : Matrix (Fin n) (Fin n) (Bd F)) a b).1 j = _
      have : e.1 j = 0 := if_neg hj
      rw [this]
      by_cases hab : a = b
      · subst hab
        simp [ev_apply]
      · simp [hab]
  have hdet : IsUnit X1.det := by
    refine isUnit_of_lower _ (ε := min ε 1) (lt_min hε one_pos) fun j => ?_
    have h2 : X1.det.1 j = (eM j X1).det := RingHom.map_det (ev F j) X1
    rw [h2, hev]
    by_cases hj : ε ≤ ‖δ.1 j‖
    · simp only [hj, if_true]
      have h3 : (eM j (Matrix.of X0)).det = δ.1 j := (RingHom.map_det (ev F j) _).symm
      rw [h3]
      exact (min_le_left _ _).trans hj
    · simp only [hj, if_false, det_one, norm_one]
      exact min_le_right _ _
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det X1).2 hdet
  refine ⟨X1, (u⁻¹ : (Matrix (Fin n) (Fin n) (Bd F))ˣ).1, hX1, ?_, ?_⟩
  · rw [← hu]; exact u.mul_inv
  · rw [← hu]; exact u.inv_mul

theorem mat_bound (M : Matrix (Fin n) (Fin n) (Bd F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j a b, ‖eM j M a b‖ ≤ C := by
  have hl : ∀ a b, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖(M a b).1 j‖ ≤ C := fun a b => Bd.bound _
  choose C hC0 hC using hl
  refine ⟨∑ a, ∑ b, C a b, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC0 a b,
    fun j a b => ?_⟩
  calc ‖eM j M a b‖ ≤ C a b := hC a b j
    _ ≤ ∑ b, C a b := Finset.single_le_sum (f := fun b => C a b) (fun b _ => hC0 a b) (Finset.mem_univ b)
    _ ≤ ∑ a, ∑ b, C a b := Finset.single_le_sum (f := fun a => ∑ b, C a b)
        (fun a _ => Finset.sum_nonneg fun b _ => hC0 a b) (Finset.mem_univ a)

theorem mul_bound {A B : Matrix (Fin n) (Fin n) F} {C D : ℝ} (hC0 : 0 ≤ C)
    (hA : ∀ a b, ‖A a b‖ ≤ C) (hB : ∀ a b, ‖B a b‖ ≤ D) (a b : Fin n) :
    ‖(A * B) a b‖ ≤ n * (C * D) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖A a i * B i b‖ ≤ C * D := fun i _ => by
    rw [norm_mul]
    exact mul_le_mul (hA a i) (hB i b) (norm_nonneg _) hC0
  simpa using Finset.sum_le_card_nsmul _ _ _ h

end PhiModuleTheory.T.MatrixProductBound
end
section

open Filter Matrix
open PhiModuleTheory.T.BoundedSequenceResidue PhiModuleTheory.T.MatrixProductBound

namespace PhiModuleTheory.T.MatrixLiftEstimate

variable {F : Type} [NormedField F] {U : Ultrafilter ℕ} {n : ℕ}

def lft (t : ℕ → Matrix (Fin n) (Fin n) F) (ht : ∀ j a b, ‖t j a b‖ ≤ 1) :
    Matrix (Fin n) (Fin n) (Bd F) := fun a b => ⟨fun j => t j a b, 1, fun j => ht j a b⟩

theorem eM_lft_eq_self (t : ℕ → Matrix (Fin n) (Fin n) F) (ht : ∀ j a b, ‖t j a b‖ ≤ 1) (j : ℕ) :
    eM j (lft t ht) = t j := by
  ext a b
  rfl

theorem tri {R : Type} [Ring R] {a b c d b' d' : R} (h1 : b * b' = 1) (h2 : d * d' = 1)
    (h3 : a * c = 1) : a * d * b * (b' * d' * c) = 1 := by
  calc a * d * b * (b' * d' * c) = a * d * (b * b') * d' * c := by simp only [mul_assoc]
    _ = 1 := by rw [h1, mul_one, mul_assoc a d d', h2, mul_one, h3]

theorem mul_conj_mul_cancel_of_mul_eq_one {R : Type} [Ring R] {a b r : R} (h : a * b = 1) : a * (b * r * a) * b = r := by
  calc a * (b * r * a) * b = (a * b) * r * (a * b) := by simp only [mul_assoc]
    _ = r := by rw [h, one_mul, mul_one]

theorem est {Gm : Type} (g0 : Gm) (ϖ : F) (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1)
    (sq : ℕ → Gm → Matrix (Fin n) (Fin n) F) (rq : Gm → Matrix (Fin n) (Fin n) F)
    (hs : ∀ j g a b, ‖sq j g a b‖ ≤ 1) (hr : ∀ g a b, ‖rq g a b‖ ≤ 1)
    (X X' Y Y' : Matrix (Fin n) (Fin n) (Bd F)) (hX : X * X' = 1) (hX' : X' * X = 1)
    (hY : Y * Y' = 1) (hY' : Y' * Y = 1) (w : Fin n → ℕ)
    (hyp : ∀ (g : ℕ → Gm) (a b : Fin n),
      (w b < w a → (X * lft (fun j => sq j (g j)) (fun j => hs j (g j)) * X') a b ∈ UltrafilterNullIdeal₆ F U) ∧
      (w a = w b → (X * lft (fun j => sq j (g j)) (fun j => hs j (g j)) * X') a b -
        (Y * lft (fun j => rq (g j)) (fun j => hr (g j)) * Y') a b ∈ UltrafilterNullIdeal₆ F U) ∧
      (w a ≠ w b → (Y * lft (fun j => rq (g j)) (fun j => hr (g j)) * Y') a b ∈ UltrafilterNullIdeal₆ F U))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in (U : Filter ℕ), ∃ Z Z' : Matrix (Fin n) (Fin n) F, Z * Z' = 1 ∧ Z' * Z = 1 ∧
      ∀ g a b, ‖(Z * sq j g * Z' - rq g) a b‖ ≤ η := by
  classical
  obtain ⟨Cx, hCx0, hCx⟩ := mat_bound X
  obtain ⟨Cx', hCx0', hCx'⟩ := mat_bound X'
  obtain ⟨Cy, hCy0, hCy⟩ := mat_bound Y
  obtain ⟨Cy', hCy0', hCy'⟩ := mat_bound Y'
  set CT : ℝ := (n : ℝ) * ((n : ℝ) * (Cx * 1) * Cx') with hCT
  have hCT0 : 0 ≤ CT := by positivity
  set Q : ℝ := (n : ℝ) * ((n : ℝ) * Cy' * Cy) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set τ : ℝ := η / (Q + 1) with hτ
  have hτ0 : 0 < τ := by positivity
  have hQτ : Q * τ < η := by
    rw [hτ, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < τ / 2 / (CT + 1) by positivity) h1
  have hN2 : ‖ϖ‖ ^ N * CT < τ / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hN
    have : 0 ≤ ‖ϖ‖ ^ N := by positivity
    nlinarith
  let d : Fin n → F := fun a => ϖ⁻¹ ^ (N * w a)
  let d' : Fin n → F := fun a => ϖ ^ (N * w a)
  have hdd : ∀ a, d a * d' a = 1 := fun a => by
    simp only [d, d', inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ h0)
  have hD : diagonal d * diagonal d' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext hdd)
  have hD' : diagonal d' * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun a => by rw [mul_comm]; exact hdd a)
  have hm : ∀ {A B : Matrix (Fin n) (Fin n) (Bd F)} (j : ℕ), A * B = 1 → eM j A * eM j B = 1 := by
    intro A B j h
    rw [← map_mul, h, map_one]
  let Z : ℕ → Matrix (Fin n) (Fin n) F := fun j => eM j Y' * diagonal d * eM j X
  let Z' : ℕ → Matrix (Fin n) (Fin n) F := fun j => eM j X' * diagonal d' * eM j Y
  have hZ : ∀ j, Z j * Z' j = 1 := fun j => tri (hm j hX) hD (hm j hY')
  have hZ' : ∀ j, Z' j * Z j = 1 := fun j => tri (hm j hY) hD' (hm j hX')
  by_contra hcon
  have hbad := Ultrafilter.eventually_not.2 hcon
  have hch : ∀ j, ∃ g, ¬(∀ g a b, ‖(Z j * sq j g * Z' j - rq g) a b‖ ≤ η) →
      ¬∀ a b, ‖(Z j * sq j g * Z' j - rq g) a b‖ ≤ η := by
    intro j
    by_cases h : ∀ g a b, ‖(Z j * sq j g * Z' j - rq g) a b‖ ≤ η
    · exact ⟨g0, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨g, a, b, hh⟩ := h
      exact ⟨g, fun _ hh' => absurd (hh' a b) (not_le.2 hh)⟩
  choose g hg using hch
  set sB := lft (fun j => sq j (g j)) (fun j => hs j (g j)) with hsB
  set rB := lft (fun j => rq (g j)) (fun j => hr (g j)) with hrB
  set T := X * sB * X' with hT
  set Uu := Y * rB * Y' with hUu
  have hTj : ∀ j, eM j T = eM j X * sq j (g j) * eM j X' := fun j => by
    rw [hT, map_mul, map_mul, hsB, eM_lft_eq_self]
  have hUj : ∀ j, eM j Uu = eM j Y * rq (g j) * eM j Y' := fun j => by
    rw [hUu, map_mul, map_mul, hrB, eM_lft_eq_self]
  have hTb : ∀ j a b, ‖eM j T a b‖ ≤ CT := fun j a b => by
    rw [hTj]
    exact mul_bound (by positivity) (mul_bound hCx0 (hCx j) (hs j (g j))) (hCx' j) a b
  have hb : ∀ c1 c2 t u : F, ‖c1 * t * c2 - u‖ ≤ ‖c1 * c2‖ * ‖t‖ + ‖u‖ := fun c1 c2 t u => by
    calc ‖c1 * t * c2 - u‖ ≤ ‖c1 * t * c2‖ + ‖u‖ := norm_sub_le _ _
      _ = _ := by rw [show c1 * t * c2 = (c1 * c2) * t by ring, norm_mul]
  have hEn : ∀ j a b, (diagonal d * eM j T * diagonal d' - eM j Uu) a b =
      d a * eM j T a b * d' b - eM j Uu a b := fun j a b => by
    rw [Matrix.sub_apply, mul_diagonal, diagonal_mul]
  have hE : ∀ a b, ∀ᶠ j in (U : Filter ℕ),
      ‖(diagonal d * eM j T * diagonal d' - eM j Uu) a b‖ ≤ τ := by
    intro a b
    obtain ⟨h_lt, h_eq, h_ne⟩ := hyp g a b
    rcases lt_trichotomy (w a) (w b) with hab | hab | hab
    · filter_upwards [h_ne hab.ne (τ / 2) (by positivity)] with j hj
      have hc : ‖d a * d' b‖ ≤ ‖ϖ‖ ^ N := by
        obtain ⟨m, hm'⟩ : ∃ m, w b = w a + (m + 1) := ⟨w b - w a - 1, by omega⟩
        have e1 : d a * d' b = ϖ ^ (N * (m + 1)) := by
          have e2 : d' b = d' a * ϖ ^ (N * (m + 1)) := by
            simp only [d']
            rw [hm', Nat.mul_add, pow_add]
          rw [e2, ← mul_assoc, hdd, one_mul]
        rw [e1, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg _) h1.le (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
      rw [hEn]
      have h3 := hb (d a) (d' b) (eM j T a b) (eM j Uu a b)
      have h4 : ‖d a * d' b‖ * ‖eM j T a b‖ ≤ ‖ϖ‖ ^ N * CT :=
        mul_le_mul hc (hTb j a b) (norm_nonneg _) (by positivity)
      have h5 : ‖eM j Uu a b‖ < τ / 2 := hj
      linarith
    · filter_upwards [h_eq hab τ hτ0] with j hj
      have e1 : d a * d' b = 1 := by
        have : d' b = d' a := by simp only [d']; rw [hab]
        rw [this, hdd]
      rw [hEn, show d a * eM j T a b * d' b = (d a * d' b) * eM j T a b by ring, e1, one_mul]
      exact hj.le
    · set K := ‖d a * d' b‖ with hK
      have hK0 : 0 ≤ K := norm_nonneg _
      filter_upwards [h_lt hab (τ / 2 / (K + 1)) (by positivity),
        h_ne hab.ne' (τ / 2) (by positivity)] with j hj hj'
      rw [hEn]
      have h3 := hb (d a) (d' b) (eM j T a b) (eM j Uu a b)
      have h4 : ‖eM j T a b‖ < τ / 2 / (K + 1) := hj
      have h5 : ‖eM j Uu a b‖ < τ / 2 := hj'
      rw [lt_div_iff₀ (by positivity)] at h4
      have h6 : 0 ≤ ‖eM j T a b‖ := norm_nonneg _
      nlinarith
  have hEa : ∀ᶠ j in (U : Filter ℕ), ∀ a b,
      ‖(diagonal d * eM j T * diagonal d' - eM j Uu) a b‖ ≤ τ :=
    eventually_all.2 fun a => eventually_all.2 fun b => hE a b
  obtain ⟨j, hj1, hj2⟩ := (hbad.and hEa).exists
  refine hg j (fun h => hj1 ⟨Z j, Z' j, hZ j, hZ' j, h⟩) fun a b => ?_
  have hid : Z j * sq j (g j) * Z' j - rq (g j) =
      eM j Y' * (diagonal d * eM j T * diagonal d' - eM j Uu) * eM j Y := by
    rw [mul_sub, sub_mul, hUj, mul_conj_mul_cancel_of_mul_eq_one (hm j hY'), hTj]
    simp only [Z, Z', Matrix.mul_assoc]
  rw [hid]
  have h3 := mul_bound (by positivity) (mul_bound hCy0' (hCy' j) hj2) (hCy j) a b
  have h4 : (n : ℝ) * ((n : ℝ) * (Cy' * τ) * Cy) = Q * τ := by rw [hQ]; ring
  rw [h4] at h3
  exact h3.trans hQτ.le

end PhiModuleTheory.T.MatrixLiftEstimate
end
section

open Module

namespace PhiModuleTheory.T.TraceVanishingSemisimple

section nil
variable {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem trace_nil (f : End F V) (h : ∀ m : ℕ, 0 < m → LinearMap.trace F V (f ^ m) = 0) :
    IsNilpotent f := by
  obtain ⟨n, hc, hn⟩ := (f.eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_gt_atTop 0)).exists
  set g0 : End F V := f ^ n with hg0
  set R := LinearMap.range g0 with hR
  have hinv : ∀ x ∈ R, g0 x ∈ R := fun x _ => LinearMap.mem_range_self _ _
  let g : End F R := g0.restrict hinv
  have hpow : ∀ m : ℕ, ∀ x : R, ((g ^ m) x : V) = (g0 ^ m) x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      simp only [g, LinearMap.coe_restrict_apply]
      rw [ih]
  have htr : ∀ m : ℕ, 0 < m → LinearMap.trace F R (g ^ m) = 0 := by
    intro m hm
    have h1 : ∀ x, (g0 ^ m) x ∈ R := by
      intro x
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ', Module.End.mul_apply]
      exact LinearMap.mem_range_self _ _
    have h2 : g ^ m = (g0 ^ m).restrict (fun x _ => h1 x) := by
      ext x
      rw [hpow]; rfl
    rw [h2, LinearMap.trace_restrict_eq_of_forall_mem R (g0 ^ m) h1, hg0, ← pow_mul]
    exact h _ (Nat.mul_pos hn hm)
  have hinj : ∀ x : R, g x = 0 → x = 0 := by
    intro x hx
    have hx' : g0 (x : V) = 0 := congrArg Subtype.val hx
    have : (x : V) ∈ (⊥ : Submodule F V) := by
      rw [← hc.inf_eq_bot]
      exact ⟨hx', x.2⟩
    exact Subtype.ext (by simpa using this)
  have hdim : finrank F R = 0 := by
    by_contra hne
    have hch := LinearMap.aeval_self_charpoly g
    rw [Polynomial.aeval_eq_sum_range] at hch
    have h3 := congrArg (LinearMap.trace F R) hch
    ((first | rewrite [map_sum] at h3 | erw [map_sum] at h3 | simp only [map_sum] at h3 | skip); (first | rewrite [Finset.sum_range_succ'] at h3 | erw [Finset.sum_range_succ'] at h3 | simp only [Finset.sum_range_succ'] at h3 | skip); simp only [map_zero] at h3; (try with_reducible rfl))
    have h4 : ∀ i ∈ Finset.range g.charpoly.natDegree,
        LinearMap.trace F R (g.charpoly.coeff (i + 1) • g ^ (i + 1)) = 0 := by
      intro i _
      rw [map_smul, htr _ (Nat.succ_pos i), smul_zero]
    rw [Finset.sum_eq_zero h4, zero_add, pow_zero, map_smul, Module.End.one_eq_id,
      LinearMap.trace_id, smul_eq_mul] at h3
    have h5 : g.charpoly.coeff 0 = 0 := by
      rcases mul_eq_zero.1 (by first | exact (h3) | apply (h3) | (unfold MvPolynomial.coeff at *; exact (h3))) with h5 | h5
      · exact h5
      · exact absurd (by exact_mod_cast h5) hne
    have h6 : g.charpoly.IsRoot 0 := by
      rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, h5]
    have h7 := (Module.End.hasEigenvalue_iff_isRoot_charpoly g 0).2 h6
    obtain ⟨x, hx⟩ := h7.exists_hasEigenvector
    exact hx.2 (hinj x (by simpa using hx.apply_eq_smul))
  have hbot : R = ⊥ := Submodule.finrank_eq_zero.1 hdim
  refine ⟨n, ?_⟩
  ext x
  have : g0 x ∈ R := LinearMap.mem_range_self _ _
  rw [hbot] at this
  simpa using this

end nil

section mods
variable {F A : Type} [Field F] [Ring A] [Algebra F A]

noncomputable abbrev act (V : Type) [AddCommGroup V] [Module F V] [Module A V]
    [IsScalarTower F A V] (a : A) : End F V := Algebra.lsmul F F V a

variable {V W : Type} [AddCommGroup V] [Module F V] [Module A V] [IsScalarTower F A V]
  [AddCommGroup W] [Module F W] [Module A W] [IsScalarTower F A W]

theorem kill_simple [CharZero F] [FiniteDimensional F V] (x : A)
    (hx : ∀ y : A, LinearMap.trace F V (act (F := F) V (y * x)) = 0) (L : Submodule A V)
    [IsSimpleModule A L] (v : V) (hv : v ∈ L) : x • v = 0 := by
  by_contra hne
  have hxv : x • v ∈ L := L.smul_mem x hv
  have hne' : (⟨x • v, hxv⟩ : L) ≠ 0 := fun h => hne (congrArg Subtype.val h)
  obtain ⟨y, hy⟩ := IsSimpleModule.toSpanSingleton_surjective A hne' ⟨v, hv⟩
  have hy' : (y * x) • v = v := by
    have := congrArg Subtype.val hy
    simpa [mul_smul] using this
  have hv0 : v ≠ 0 := fun h => hne (by simp [h])
  have hnil : IsNilpotent (act (F := F) V (y * x)) := by
    refine trace_nil _ fun m hm => ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [← map_pow, pow_succ, ← mul_assoc]
    exact hx _
  obtain ⟨N, hN⟩ := hnil
  have hfix : ∀ m : ℕ, ((act (F := F) V (y * x)) ^ m) v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Module.End.mul_apply]
      have : (act (F := F) V (y * x)) v = v := hy'
      rw [this, ih]
  exact hv0 (by rw [← hfix N, hN]; rfl)

theorem kill_semi [CharZero F] [FiniteDimensional F V] [IsSemisimpleModule A V] (x : A)
    (hx : ∀ y : A, LinearMap.trace F V (act (F := F) V (y * x)) = 0) (v : V) : x • v = 0 := by
  have hv : v ∈ sSup {m : Submodule A V | IsSimpleModule A m} := by
    rw [IsSemisimpleModule.sSup_simples_eq_top]; trivial
  rw [sSup_eq_iSup'] at hv
  refine Submodule.iSup_induction _ (motive := fun v => x • v = 0) hv ?_ (by simp) ?_
  · rintro ⟨L, hL⟩ u hu
    have : IsSimpleModule A L := hL
    exact kill_simple x hx L u hu
  · intro a b ha hb
    rw [smul_add, ha, hb, add_zero]

theorem exists_surj [FiniteDimensional F W] [IsSemisimpleModule A W] {L : Type} [AddCommGroup L]
    [Module A L] [IsSimpleModule A L]
    (h : ∀ x : A, (∀ w : W, x • w = 0) → ∀ v : L, x • v = 0) :
    ∃ ρ : W →ₗ[A] L, Function.Surjective ρ := by
  let b := finBasis F W
  let θ : A →ₗ[A] (Fin (finrank F W) → W) :=
    LinearMap.pi fun i => LinearMap.toSpanSingleton A W (b i)
  have := IsSimpleModule.nontrivial A L
  obtain ⟨v, hv⟩ := exists_ne (0 : L)
  let ψ : A →ₗ[A] L := LinearMap.toSpanSingleton A L v
  have hk : LinearMap.ker θ ≤ LinearMap.ker ψ := by
    intro a ha
    have ha' : ∀ i, a • b i = 0 := fun i => by
      have := congrFun (LinearMap.mem_ker.1 ha) i
      simpa [θ] using this
    have hw : ∀ w : W, a • w = 0 := by
      intro w
      rw [← b.sum_repr w, Finset.smul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_comm, ha', smul_zero]
    simpa [ψ] using h a hw v
  obtain ⟨Φ, hΦ⟩ := IsSemisimpleModule.extension_property (R := A)
    ((LinearMap.ker θ).liftQ θ le_rfl)
    (by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot' _ _ rfl])
    ((LinearMap.ker θ).liftQ ψ hk)
  have hΦ1 : Φ (θ 1) = v := by
    have := LinearMap.congr_fun hΦ (Submodule.Quotient.mk 1)
    simpa [ψ] using this
  have : ∃ i, Φ ∘ₗ LinearMap.single A _ i ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Φ = 0 := LinearMap.pi_ext' hall
    rw [this] at hΦ1
    exact hv hΦ1.symm
  obtain ⟨i, hi⟩ := this
  exact ⟨_, (LinearMap.surjective_or_eq_zero _).resolve_right hi⟩

end mods

end PhiModuleTheory.T.TraceVanishingSemisimple
end
section

open Module
open PhiModuleTheory.T.TraceVanishingSemisimple (act)

namespace PhiModuleTheory.T.TraceAdditivityExact

variable {F A : Type} [Field F] [Ring A] [Algebra F A]
variable {V : Type} [AddCommGroup V] [Module F V] [Module A V] [IsScalarTower F A V]

theorem fd_sub [FiniteDimensional F V] (L : Submodule A V) : FiniteDimensional F L :=
  FiniteDimensional.of_injective (L.subtype.restrictScalars F) Subtype.val_injective

theorem fd_quo [FiniteDimensional F V] (L : Submodule A V) : FiniteDimensional F (V ⧸ L) :=
  Module.Finite.of_surjective (L.mkQ.restrictScalars F) (Submodule.mkQ_surjective L)

theorem exB {ι κ : Type} (L : Submodule A V) (bL : Basis ι F L) (bQ : Basis κ F (V ⧸ L)) :
    ∃ b : Basis (ι ⊕ κ) F V, (∀ i, b (Sum.inl i) = (bL i : V)) ∧
      ∀ j, L.mkQ (b (Sum.inr j)) = bQ j := by
  let e1 : L ≃ₗ[F] L.restrictScalars F :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e2 := Submodule.Quotient.restrictScalarsEquiv F L
  refine ⟨Basis.sumQuot (bL.map e1) (bQ.map e2.symm), fun i => by simp [e1], fun j => ?_⟩
  have h2 := congrArg e2 (Basis.sumQuot_inr (bL.map e1) (bQ.map e2.symm) j)
  rw [Basis.map_apply, LinearEquiv.apply_symm_apply] at h2
  exact h2

section coord
variable {ι κ : Type} [Fintype ι] [Fintype κ] {L : Submodule A V} {bL : Basis ι F L}
  {bQ : Basis κ F (V ⧸ L)} {b : Basis (ι ⊕ κ) F V}

theorem exp_sub (hb : ∀ i, b (Sum.inl i) = (bL i : V)) (x : L) :
    (x : V) = ∑ l, bL.repr x l • b (Sum.inl l) := by
  calc (x : V) = ((∑ l, bL.repr x l • bL l : L) : V) := by rw [bL.sum_repr]
    _ = _ := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hb]; rfl

theorem cL (hb : ∀ i, b (Sum.inl i) = (bL i : V)) (x : L) (l : ι) :
    b.repr x (Sum.inl l) = bL.repr x l := by
  classical
  rw [exp_sub hb x]
  simp [map_sum, Finsupp.single_apply]

theorem cR (hb : ∀ i, b (Sum.inl i) = (bL i : V)) (x : L) (l : κ) :
    b.repr x (Sum.inr l) = 0 := by
  classical
  rw [exp_sub hb x]
  simp [map_sum]

theorem cQ (hb : ∀ i, b (Sum.inl i) = (bL i : V)) (hq : ∀ j, L.mkQ (b (Sum.inr j)) = bQ j)
    (x : V) (j : κ) : b.repr x (Sum.inr j) = bQ.repr (L.mkQ x) j := by
  have h : L.mkQ x = ∑ l, b.repr x (Sum.inr l) • bQ l := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Fintype.sum_sum_type, map_add, map_sum, map_sum]
    have h0 : ∀ i, L.mkQ (b.repr x (Sum.inl i) • b (Sum.inl i)) = 0 := fun i => by
      rw [LinearMap.map_smul_of_tower, hb]
      simp
    simp only [h0, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.map_smul_of_tower, hq]
  rw [h, Basis.repr_sum_self]

theorem eL (hb : ∀ i, b (Sum.inl i) = (bL i : V)) (a : A) (i l : ι) :
    b.repr (a • b (Sum.inl i)) (Sum.inl l) = bL.repr (a • bL i) l := by
  rw [hb, ← cL hb (a • bL i) l]; rfl

theorem eL0 (hb : ∀ i, b (Sum.inl i) = (bL i : V)) (a : A) (i : ι) (l : κ) :
    b.repr (a • b (Sum.inl i)) (Sum.inr l) = 0 := by
  rw [hb, ← cR hb (a • bL i) l]; rfl

theorem eQ (hb : ∀ i, b (Sum.inl i) = (bL i : V)) (hq : ∀ j, L.mkQ (b (Sum.inr j)) = bQ j)
    (a : A) (j l : κ) : b.repr (a • b (Sum.inr j)) (Sum.inr l) = bQ.repr (a • bQ j) l := by
  rw [cQ hb hq, map_smul, hq]

end coord

theorem tr_add [FiniteDimensional F V] (L : Submodule A V) (a : A) :
    have := fd_sub (F := F) L
    have := fd_quo (F := F) L
    LinearMap.trace F V (act V a) =
      LinearMap.trace F L (act L a) + LinearMap.trace F (V ⧸ L) (act (V ⧸ L) a) := by
  have := fd_sub (F := F) L
  have := fd_quo (F := F) L
  let bL := finBasis F L
  let bQ := finBasis F (V ⧸ L)
  obtain ⟨b, hb, hq⟩ := exB L bL bQ
  rw [LinearMap.trace_eq_matrix_trace F b, LinearMap.trace_eq_matrix_trace F bL,
    LinearMap.trace_eq_matrix_trace F bQ]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · exact eL hb a i i
  · exact eQ hb hq a j j

theorem tr_iso {V' : Type} [AddCommGroup V'] [Module F V'] [Module A V'] [IsScalarTower F A V']
    [FiniteDimensional F V] [FiniteDimensional F V'] (e : V ≃ₗ[A] V') (a : A) :
    LinearMap.trace F V (act V a) = LinearMap.trace F V' (act V' a) := by
  rw [← LinearMap.trace_conj' (act V a) (e.restrictScalars F)]
  congr 1
  ext x
  simp [LinearEquiv.conj_apply]

end PhiModuleTheory.T.TraceAdditivityExact
end
section

open Module
open PhiModuleTheory.T.TraceVanishingSemisimple PhiModuleTheory.T.TraceAdditivityExact

namespace PhiModuleTheory.T.JordanHolderComposition

variable {F A : Type} [Field F] [CharZero F] [Ring A] [Algebra F A]

def Cmp {ι V W : Type} [AddCommGroup V] [Module F V] [Module A V] [AddCommGroup W] [Module F W]
    [Module A W] (b : Basis ι F V) (c : Basis ι F W) (w : ι → ℕ) : Prop :=
  ∀ (a : A) (t u : ι), (w t < w u → b.repr (a • b t) u = 0) ∧
    (w t = w u → b.repr (a • b t) u = c.repr (a • c t) u) ∧
    (w t ≠ w u → c.repr (a • c t) u = 0)

theorem jh (d : ℕ) : ∀ (V W : Type) [AddCommGroup V] [Module F V] [Module A V]
    [IsScalarTower F A V] [FiniteDimensional F V] [AddCommGroup W] [Module F W] [Module A W]
    [IsScalarTower F A W] [FiniteDimensional F W] [IsSemisimpleModule A W], finrank F V = d →
    (∀ a : A, LinearMap.trace F V (act V a) = LinearMap.trace F W (act W a)) →
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι F V) (c : Basis ι F W) (w : ι → ℕ),
      Cmp (A := A) b c w := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V W _ _ _ _ _ _ _ _ _ _ _ hd htr
  by_cases hV : Subsingleton V
  · have h1 := htr 1
    have e1 : act (F := F) V (1 : A) = LinearMap.id := map_one _
    have e2 : act (F := F) W (1 : A) = LinearMap.id := map_one _
    rw [e1, e2, LinearMap.trace_id, LinearMap.trace_id, finrank_zero_of_subsingleton] at h1
    have h2 : finrank F W = 0 := by exact_mod_cast h1.symm
    have hW : Subsingleton W := Module.finrank_zero_iff.1 h2
    exact ⟨Empty, inferInstance, Basis.empty V, Basis.empty W, fun _ => 0, fun a i => i.elim⟩
  · rw [not_subsingleton_iff_nontrivial] at hV
    have hart : IsArtinian A V := isArtinian_of_tower F inferInstance
    obtain ⟨L, hL⟩ := IsAtomic.exists_atom (Submodule A V)
    have hLs : IsSimpleModule A L := isSimpleModule_iff_isAtom.2 hL
    have := fd_sub (F := F) L
    have := fd_quo (F := F) L
    have hkill : ∀ x : A, (∀ w : W, x • w = 0) → ∀ v : L, x • v = 0 := by
      intro x hx v
      refine Subtype.ext (kill_simple (F := F) x (fun y => ?_) L v v.2)
      rw [htr]
      have : act (F := F) W (y * x) = 0 := by
        ext u
        simp [hx]
      rw [this, map_zero]
    obtain ⟨ρ, hρ⟩ := exists_surj (F := F) (W := W) hkill
    let W2 := LinearMap.ker ρ
    obtain ⟨W1, hc⟩ := exists_isCompl W2
    have := fd_sub (F := F) W1
    have := fd_sub (F := F) W2
    have := fd_quo (F := F) W2
    let e0 : (W ⧸ W2) ≃ₗ[A] L := ρ.quotKerEquivOfSurjective hρ
    let e : W1 ≃ₗ[A] L := (Submodule.quotientEquivOfIsCompl W2 W1 hc).symm ≪≫ₗ e0
    have htr2 : ∀ a : A, LinearMap.trace F (V ⧸ L) (act (V ⧸ L) a) =
        LinearMap.trace F W2 (act W2 a) := by
      intro a
      have h1 : LinearMap.trace F V (act V a) = LinearMap.trace F L (act L a) +
        LinearMap.trace F (V ⧸ L) (act (V ⧸ L) a) := tr_add (F := F) L a
      have h2 : LinearMap.trace F W (act W a) = LinearMap.trace F W2 (act W2 a) +
        LinearMap.trace F (W ⧸ W2) (act (W ⧸ W2) a) := tr_add (F := F) W2 a
      have h3 := tr_iso (F := F) e0 a
      rw [htr a, h2, h3, add_comm] at h1
      exact (add_left_cancel h1).symm
    let bL := finBasis F L
    have hlt : finrank F (V ⧸ L) < d := by
      obtain ⟨b, -, -⟩ := exB L bL (finBasis F (V ⧸ L))
      have h1 := finrank_eq_card_basis b
      have h2 : 0 < finrank F L := by
        have := IsSimpleModule.nontrivial A L
        exact Module.finrank_pos
      simp only [Fintype.card_sum, Fintype.card_fin] at h1
      omega
    obtain ⟨κ, _, bQ, c', w', hcmp⟩ := ih _ hlt (V ⧸ L) W2 rfl htr2
    obtain ⟨b, hb, hq⟩ := exB L bL bQ
    let b1 : Basis _ F W1 := bL.map (e.symm.restrictScalars F)
    let Ec := Submodule.prodEquivOfIsCompl W1 W2 hc.symm
    let c := (b1.prod c').map (Ec.restrictScalars F)
    have hb1 : ∀ (a : A) i l, b1.repr (a • b1 i) l = bL.repr (a • bL i) l := by
      intro a i l
      simp [b1, Basis.map_repr]
    have hcl : ∀ (a : A) i, Ec.symm (a • c (Sum.inl i)) = (a • b1 i, 0) := by
      intro a i
      have : c (Sum.inl i) = Ec (b1 i, 0) := by simp [c]
      rw [this, ← map_smul, LinearEquiv.symm_apply_apply]
      simp
    have hcr : ∀ (a : A) j, Ec.symm (a • c (Sum.inr j)) = (0, a • c' j) := by
      intro a j
      have : c (Sum.inr j) = Ec (0, c' j) := by simp [c]
      rw [this, ← map_smul, LinearEquiv.symm_apply_apply]
      simp
    have hrep : ∀ x, c.repr x = (b1.prod c').repr (Ec.symm x) := fun x => by
      simp [c, Basis.map_repr]
    refine ⟨_, inferInstance, b, c, Sum.elim (fun _ => 0) (fun j => w' j + 1), fun a t u => ?_⟩
    rcases t with i | j <;> rcases u with l | m
    · refine ⟨fun h => absurd h (by simp), fun _ => ?_, fun h => absurd rfl h⟩
      rw [eL hb, hrep, hcl, Basis.prod_repr_inl, hb1]
    · refine ⟨fun _ => eL0 hb a i m, fun h => absurd h (by simp), fun _ => ?_⟩
      rw [hrep, hcl, Basis.prod_repr_inr]
      simp
    · refine ⟨fun h => absurd h (by simp), fun h => absurd h (by simp), fun _ => ?_⟩
      rw [hrep, hcr, Basis.prod_repr_inl]
      simp
    · have hh := hcmp a j m
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [eQ hb hq]
        exact hh.1 (by simpa using h)
      · rw [eQ hb hq, hrep, hcr, Basis.prod_repr_inr]
        exact hh.2.1 (by simpa using h)
      · rw [hrep, hcr, Basis.prod_repr_inr]
        exact hh.2.2 (by simpa using h)

end PhiModuleTheory.T.JordanHolderComposition
end
section

open Module Matrix
open PhiModuleTheory.T.TraceVanishingSemisimple PhiModuleTheory.T.JordanHolderComposition

namespace PhiModuleTheory.T.SemisimpleOfTraceForm

variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}

def ColumnModule (_ : A →ₐ[k] Matrix (Fin n) (Fin n) k) : Type := Fin n → k

variable (φ : A →ₐ[k] Matrix (Fin n) (Fin n) k)

instance : AddCommGroup (ColumnModule φ) := inferInstanceAs (AddCommGroup (Fin n → k))
instance : Module k (ColumnModule φ) := inferInstanceAs (Module k (Fin n → k))
noncomputable instance : Module A (ColumnModule φ) :=
  Module.compHom (Fin n → k) (((Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).toAlgHom.comp φ).toRingHom)
instance : FiniteDimensional k (ColumnModule φ) := inferInstanceAs (FiniteDimensional k (Fin n → k))

variable {φ}

theorem smul_def (a : A) (v : ColumnModule φ) : a • v = ((φ a) *ᵥ (show Fin n → k from v) : Fin n → k) := rfl

instance : IsScalarTower k A (ColumnModule φ) := ⟨fun c a v => by
  rw [smul_def, map_smul, Matrix.smul_mulVec]
  rfl⟩

variable (φ)

noncomputable def columnModuleStdBasis : Basis (Fin n) k (ColumnModule φ) := Pi.basisFun k (Fin n)

theorem act_eq (a : A) : LinearMap.toMatrix (columnModuleStdBasis φ) (columnModuleStdBasis φ) (act (ColumnModule φ) a) = φ a := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change ((φ a) *ᵥ (Pi.basisFun k (Fin n) j)) i = _
  simp

theorem tr_eq (a : A) : LinearMap.trace k (ColumnModule φ) (act (ColumnModule φ) a) = (φ a).trace := by
  rw [LinearMap.trace_eq_matrix_trace k (columnModuleStdBasis φ), act_eq]

theorem alg [CharZero k] (φs φr : A →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hss : IsSemisimpleModule A (ColumnModule φr)) (htr : ∀ a, (φs a).trace = (φr a).trace) :
    ∃ (X X' Y Y' : Matrix (Fin n) (Fin n) k) (w : Fin n → ℕ), X * X' = 1 ∧ X' * X = 1 ∧
      Y * Y' = 1 ∧ Y' * Y = 1 ∧ ∀ (a : A) (i j : Fin n),
        (w j < w i → (X * φs a * X') i j = 0) ∧
        (w i = w j → (X * φs a * X') i j = (Y * φr a * Y') i j) ∧
        (w i ≠ w j → (Y * φr a * Y') i j = 0) := by
  obtain ⟨ι, _, b, c, w, hc⟩ := jh (A := A) (F := k) _ (ColumnModule φs) (ColumnModule φr) rfl
    (fun a => by rw [tr_eq, tr_eq, htr])
  have hcard : Fintype.card ι = n := by
    have := finrank_eq_card_basis b
    rw [finrank_eq_card_basis (columnModuleStdBasis φs), Fintype.card_fin] at this
    exact this.symm
  let e := Fintype.equivFinOfCardEq hcard
  let b' := b.reindex e
  let c' := c.reindex e
  have hent : ∀ (ψ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (d : Basis (Fin n) k (ColumnModule ψ)) (a : A) (i j),
      (d.toMatrix (columnModuleStdBasis ψ) * ψ a * (columnModuleStdBasis ψ).toMatrix d) i j = d.repr (a • d j) i := by
    intro ψ d a i j
    rw [← act_eq ψ a, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix,
      LinearMap.toMatrix_apply]
    rfl
  refine ⟨b'.toMatrix (columnModuleStdBasis φs), (columnModuleStdBasis φs).toMatrix b', c'.toMatrix (columnModuleStdBasis φr),
    (columnModuleStdBasis φr).toMatrix c', w ∘ e.symm, Basis.toMatrix_mul_toMatrix_flip _ _,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _,
    Basis.toMatrix_mul_toMatrix_flip _ _, fun a i j => ?_⟩
  rw [hent, hent]
  have h := hc a (e.symm j) (e.symm i)
  have hb : ∀ i j, b'.repr (a • b' j) i = b.repr (a • b (e.symm j)) (e.symm i) := fun i j => by
    simp [b', Basis.repr_reindex_apply]
  have hc' : ∀ i j, c'.repr (a • c' j) i = c.repr (a • c (e.symm j)) (e.symm i) := fun i j => by
    simp [c', Basis.repr_reindex_apply]
  rw [hb, hc']
  exact ⟨h.1, fun h' => h.2.1 h'.symm, fun h' => h.2.2 (Ne.symm h')⟩

variable {φ}

theorem isSemisimpleModule_of_traceForm_nondegenerate
    (hnd : ∀ x ∈ φ.range, (∀ y ∈ φ.range, (x * y).trace = 0) → x = 0) :
    IsSemisimpleModule A (ColumnModule φ) := by
  let B := φ.range
  have hfd : FiniteDimensional k B := inferInstance
  have hart : IsArtinianRing B := IsArtinianRing.of_finite k B
  have hJ : Ring.jacobson B = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx0 : x.1 = 0 := by
      refine hnd x.1 x.2 fun y hy => ?_
      have hz : x * ⟨y, hy⟩ ∈ Ring.jacobson B := Ideal.mul_mem_right _ _ hx
      obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := B)
      have hp : (x * ⟨y, hy⟩) ^ m ∈ (Ring.jacobson B) ^ m := Ideal.pow_mem_pow hz m
      rw [hm] at hp
      have hp0 : (x * ⟨y, hy⟩) ^ m = 0 := hp
      have hnil : IsNilpotent (x.1 * y) := ⟨m, by
        have := congrArg Subtype.val hp0
        simpa using this⟩
      exact (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    exact Subtype.ext hx0
  have hB : IsSemisimpleRing B := IsArtinianRing.isSemisimpleRing_iff_jacobson.2 hJ
  have hB' : IsSemisimpleModule B (ColumnModule B.val) := inferInstance
  let σ : A →+* B := φ.rangeRestrict.toRingHom
  have : RingHomSurjective σ := ⟨φ.rangeRestrict_surjective⟩
  let l : ColumnModule φ →ₛₗ[σ] ColumnModule B.val :=
    { toFun := fun v => v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearMap.isSemisimpleModule_iff_of_bijective l Function.bijective_id).2 hB'

end PhiModuleTheory.T.SemisimpleOfTraceForm
end
