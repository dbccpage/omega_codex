import Gln.Reciprocity.FontaineMazur.Heights.Pade.Pairs

open Finset Polynomial
noncomputable section
namespace FontaineMazurTheory.Heights

namespace PadeSections

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n K K' D D' : ℕ}

variable (R) in
def flagSpan (n : ℕ) (x y : A) (K i : ℕ) : Submodule R A :=
  .span R {z | ∃ a b, a + b = K ∧ n * b ≤ i ∧ z = x ^ a * y ^ b}

theorem mul_mem_flagSpan {x y z z' : A} {i i' : ℕ} (h : z ∈ flagSpan R n x y K i)
    (h' : z' ∈ flagSpan R n x y K' i') : z * z' ∈ flagSpan R n x y (K + K') (i + i') := by
  have := Submodule.mul_mem_mul h h'
  rw [flagSpan, flagSpan, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, b, rfl, le, rfl⟩, _, ⟨a', b', rfl, le', rfl⟩, rfl⟩
  exact ⟨a + a', b + b', by ring, by linarith, by ring⟩

variable (R A) in
structure Frame where
  s : Fin 4 → R
  p : A
  q : A
  x : Fin 4 → A
  y : Fin 4 → A
  line : ∀ v, ∃ a : R, p + s v • q = a • x v
  plane : ∀ v, ∃ a b : R, q = a • x v + b • y v

namespace Frame

variable (Φ : Frame R A) {v : Fin 4} {f g : A[X]}

def sections (n : ℕ) (v : Fin 4) (K : ℕ) : Submodule R A[X] where
  carrier := {f | ∀ i, (taylor (algebraMap R A (Φ.s v)) f).coeff i ∈ flagSpan R n (Φ.x v) (Φ.y v) K i}
  zero_mem' i := by simp
  add_mem' h h' i := by simpa using add_mem (h i) (h' i)
  smul_mem' r f h i := by simpa using Submodule.smul_mem _ r (h i)

def ofPair (U V : R[X]) : A[X] := U.map (algebraMap R A) * C Φ.p + V.map (algebraMap R A) * C Φ.q

def values (n K D : ℕ) : Submodule R A where
  carrier := {z | ∃ f, (∀ v, f ∈ Φ.sections n v K) ∧ f.natDegree ≤ D ∧ f.coeff 0 = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, h, d, rfl⟩ ⟨g, h', d', rfl⟩
    exact ⟨f + g, fun v => add_mem (h v) (h' v), natDegree_add_le_of_degree_le d d', by simp⟩
  smul_mem' := by
    rintro r _ ⟨f, h, d, rfl⟩
    exact ⟨r • f, fun v => Submodule.smul_mem _ r (h v), (natDegree_smul_le ..).trans d, by simp⟩

variable {Φ}

theorem mul_mem_sections {K'' : ℕ} (h : f ∈ Φ.sections n v K) (h' : g ∈ Φ.sections n v K')
    (eq : K + K' = K'') : f * g ∈ Φ.sections n v K'' := fun i => by
  rw [taylor_mul, coeff_mul, ← eq]
  exact sum_mem fun a ha => mem_antidiagonal.1 ha ▸ mul_mem_flagSpan (h _) (h' _)

theorem map_mem_sections (b : R[X]) : b.map (algebraMap R A) ∈ Φ.sections n v 0 := fun i => by
  rw [← map_taylor, coeff_map, Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, by simp⟩)

theorem pow_mem_sections (h : f ∈ Φ.sections n v K) (k : ℕ) : f ^ k ∈ Φ.sections n v (k * K) := by
  induction k with
  | zero => simpa using map_mem_sections (Φ := Φ) (n := n) (v := v) 1
  | succ k ih => exact pow_succ f k ▸ mul_mem_sections ih h (by ring)

theorem ofPair_mem_sections {U V : R[X]} (h : (X - C (Φ.s v)) ^ n ∣ V - C (Φ.s v) * U) :
    Φ.ofPair U V ∈ Φ.sections n v 1 := fun i => by
  have eq : (taylor (algebraMap R A (Φ.s v)) (Φ.ofPair U V)).coeff i =
      (taylor (Φ.s v) U).coeff i • (Φ.p + Φ.s v • Φ.q) +
        (taylor (Φ.s v) (V - C (Φ.s v) * U)).coeff i • Φ.q := by
    simp only [ofPair, map_add, map_sub, taylor_mul, taylor_C, ← map_taylor, coeff_add, coeff_sub,
      coeff_mul_C, coeff_C_mul, coeff_map, Algebra.smul_def, map_mul]
    ring
  obtain ⟨a, ha⟩ := Φ.line v
  obtain ⟨a', b, hb⟩ := Φ.plane v
  have hx : Φ.x v ∈ flagSpan R n (Φ.x v) (Φ.y v) 1 i := Submodule.subset_span ⟨1, 0, by simp⟩
  rw [eq, ha, hb]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hx)) ?_
  obtain lt | le := lt_or_ge i n
  · rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff] at h
    rw [taylor_apply, h i lt, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ hx)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 1, by simpa⟩)))

theorem natDegree_ofPair_le {U V : R[X]} (hU : U.natDegree ≤ D) (hV : V.natDegree ≤ D) :
    (Φ.ofPair U V).natDegree ≤ D :=
  natDegree_add_le_of_degree_le ((natDegree_mul_C_le ..).trans (natDegree_map_le.trans hU))
    ((natDegree_mul_C_le ..).trans (natDegree_map_le.trans hV))

theorem coeff_ofPair (U V : R[X]) : (Φ.ofPair U V).coeff 0 = U.coeff 0 • Φ.p + V.coeff 0 • Φ.q := by
  simp [ofPair, Algebra.smul_def]

theorem mul_pow_mem_values {z w : A} (h : z ∈ Φ.values n K D) (h' : w ∈ Φ.values n 1 D') (k : ℕ) :
    z * w ^ k ∈ Φ.values n (K + k) (D + k * D') := by
  obtain ⟨f, hf, d, rfl⟩ := h
  obtain ⟨g, hg, d', rfl⟩ := h'
  exact ⟨f * g ^ k, fun v => mul_mem_sections (hf v) (pow_mem_sections (hg v) k) (by ring),
    natDegree_mul_le_of_le d (natDegree_pow_le_of_le _ d'), by simp [coeff_zero_eq_eval_zero]⟩

end Frame

def quot (b g f : A) (k m : ℕ) : A :=
  ∑ i ∈ range (m + 1), (k + m).choose i • ((f - b * g) ^ i * g ^ (k + m - i) * b ^ (m - i))

theorem pow_mul_quot {b g f e π : A} {k m : ℕ} (near : π ∣ f - b * g) (kill : k ≠ 0 → e * π ^ (m + 1) = 0) :
    b ^ k * (e * quot b g f k m) = e * f ^ (k + m) := by
  conv_rhs => rw [← sub_add_cancel f (b * g), add_pow]
  rw [quot, mul_sum, mul_sum, mul_sum]
  refine sum_subset_zero_on_sdiff (range_mono (by omega)) (fun i hi => ?_) fun i hi => ?_
  · simp only [Finset.mem_sdiff, mem_range] at hi
    obtain ⟨z, hz⟩ := pow_dvd_pow_of_dvd_of_le near (by omega : m + 1 ≤ i)
    simp only [hz, ← mul_assoc, kill (by omega), zero_mul]
  · rw [show k + m - i = k + (m - i) by have := mem_range.1 hi; omega, nsmul_eq_mul]
    ring

theorem exists_lift {B : Type*} [CommRing B] {π : A →+* B} (onto : Function.Surjective π) (f : B[X]) :
    ∃ g : A[X], g.map π = f ∧ g.natDegree = f.natDegree :=
  (exists_degree_eq_of_mem_lifts (mem_lifts_of_surjective onto f)).imp fun _ h =>
    ⟨h.1, natDegree_eq_of_degree_eq h.2⟩

section Padic

open PadicInt Frame

variable {P t u : ℕ} [hP : Fact P.Prime] [Algebra ℤ_[P] A]

theorem toZMod_eq_zero {a : ℤ_[P]} : toZMod a = 0 ↔ ¬IsUnit a := by
  rw [← RingHom.mem_ker, ker_toZMod]; rfl

theorem dvd_of_map_eq_zero {f : ℤ_[P][X]} (h : f.map toZMod = 0) :
    (P : A[X]) ∣ f.map (algebraMap ℤ_[P] A) := by
  have : C (P : ℤ_[P]) ∣ f := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
    rw [← Ideal.mem_span_singleton, ← maximalIdeal_eq_span_p, ← ker_toZMod, RingHom.mem_ker,
      ← coeff_map, h, coeff_zero]
  simpa using Polynomial.map_dvd (algebraMap ℤ_[P] A) this

theorem isUnit_factorial (lt : K < P) : IsUnit (K.factorial : ℤ_[P]) :=
  isUnit_natCast (by rw [hP.out.dvd_factorial]; omega)

theorem coeff_mem_of_forall {M : Submodule ℤ_[P] A} {z : ℕ → A} (lt : K < P)
    (h : ∀ t : ℤ_[P], ∑ i ∈ range (K + 1), t ^ i • z i ∈ M) {l : ℕ} (le : l ≤ K) : z l ∈ M := by
  let V := Matrix.vandermonde fun i : Fin (K + 1) => (i.1 : ℤ_[P])
  have unit : IsUnit V.det := by
    rw [Matrix.det_vandermonde]
    refine IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun j hj => ?_
    have := Fin.lt_def.1 (mem_Ioi.1 hj)
    rw [← Nat.cast_sub this.le]
    exact isUnit_natCast (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have mem (k) : ∑ i, (V⁻¹ * V) k i • z i ∈ M := by
    simp only [Matrix.mul_apply, sum_smul, mul_smul]
    rw [sum_comm]
    refine sum_mem fun t _ => ?_
    rw [← smul_sum]
    exact M.smul_mem _ (by simpa only [sum_range, V, Matrix.vandermonde_apply] using h t.1)
  simpa [Matrix.nonsing_inv_mul _ unit, Matrix.one_apply] using mem ⟨l, by omega⟩

variable (Φ : Frame ℤ_[P] A) (ht : P = 4 * t + 1) (root : ∀ v, Φ.s v ^ 4 = 1)
  (inj : (fun v => toZMod (Φ.s v)).Injective) (small : 4 * (u + P) + 1 < P ^ 2)
include ht root inj small

theorem pow_mem_values {α β e : ℤ_[P]} (hα : IsUnit α) (hβ : (P : ℤ_[P]) ∣ β) {k m : ℕ}
    (kill : k ≠ 0 → e • (P : A) ^ (m + 1) = 0) : e • (α • Φ.p + β • Φ.q) ^ (k + m) ∈
      Φ.values (2 * u + 1) (k + m) (k * (4 * u + 4 - 4 * drop P t u) + m * (4 * u + 4)) := by
  obtain ⟨U, V, pair, rfl, rfl⟩ := exists_pair_of_dvd ht root (u := u) (by omega) α β fun _ _ => hβ
  have ne : (U.map toZMod).coeff 0 ≠ 0 := by rwa [coeff_map, Ne, toZMod_eq_zero, not_not]
  obtain ⟨b, U₁, V₁, d, G, ⟨order, dU, dV⟩, hG, sum, db, hU, hV⟩ :=
    exists_factor_mod ht root inj (by omega) (pair.map toZMod) fun h => ne (by rw [h, coeff_zero])
  have lift := exists_lift (ZMod.ringHom_surjective (toZMod (p := P)))
  obtain ⟨b, rfl, eb⟩ := lift b
  obtain ⟨U₁, rfl, eU⟩ := lift U₁
  obtain ⟨V₁, rfl, eV⟩ := lift V₁
  have unit : IsUnit (b.coeff 0) := by
    by_contra h
    exact ne (by simp [hU, toZMod_eq_zero.2 h])
  set B := b.map (algebraMap ℤ_[P] A) with hB
  have key (V₂) (h : V₂.map toZMod = V₁.map toZMod) :
      B ^ k * (e • quot B (Φ.ofPair U₁ V₂) (Φ.ofPair U V) k m) = e • Φ.ofPair U V ^ (k + m) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    refine pow_mul_quot (π := (P : A[X])) ?_ fun h => by simpa [Algebra.smul_def] using congrArg C (kill h)
    refine (((dvd_of_map_eq_zero (f := U - b * U₁) (by simp [hU])).mul_right (C Φ.p)).add
      ((dvd_of_map_eq_zero (f := V - b * V₂) (by simp [hV, h])).mul_right (C Φ.q))).trans (dvd_of_eq ?_)
    simp only [ofPair, hB, Polynomial.map_sub, Polynomial.map_mul]
    ring
  have value := congrArg constantCoeff (key V₁ rfl)
  rw [constantCoeff_apply (e • _), coeff_smul, ← constantCoeff_apply, map_mul, map_pow, map_pow,
    constantCoeff_apply, constantCoeff_apply, constantCoeff_apply, coeff_ofPair, coeff_map, ← map_pow,
    ← Algebra.smul_def] at value
  rw [← value]
  refine Submodule.smul_mem _ _ ⟨_, fun v => ?_, (natDegree_smul_le ..).trans ?_, rfl⟩
  · obtain ⟨W, hW⟩ := order v
    obtain ⟨W, rfl, -⟩ := lift W
    have same := (key V₁ rfl).trans (key (C (Φ.s v) * U₁ + (X - C (Φ.s v)) ^ (2 * u + 1) * W)
      (by simp [← hW])).symm
    have regular : B ∈ nonZeroDivisors A[X] := mem_nonzeroDivisors_of_coeff_mem 0
      (by rw [coeff_map]; exact (unit.map _).mem_nonZeroDivisors)
    rw [(mul_cancel_left_mem_nonZeroDivisors (pow_mem regular k)).1 same]
    have hg : Φ.ofPair U₁ (C (Φ.s v) * U₁ + (X - C (Φ.s v)) ^ (2 * u + 1) * W) ∈
        Φ.sections (2 * u + 1) v 1 := ofPair_mem_sections (by simp)
    refine Submodule.smul_mem _ _ (sum_mem fun i hi => nsmul_mem ?_ _)
    exact mul_mem_sections (mul_mem_sections (pow_mem_sections (sub_mem (ofPair_mem_sections (pair.dvd v))
      (mul_mem_sections (map_mem_sections b) hg rfl)) _) (pow_mem_sections hg _) rfl)
      (pow_mem_sections (map_mem_sections b) _) (by have := mem_range.1 hi; omega)
  · have dB : B.natDegree ≤ G := natDegree_map_le.trans (eb ▸ db)
    have dg : (Φ.ofPair U₁ V₁).natDegree ≤ d := natDegree_ofPair_le (eU ▸ dU) (eV ▸ dV)
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_smul_le ..).trans ?_
    refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_pow_le_of_le _
      (natDegree_sub_le_of_le (natDegree_ofPair_le pair.left pair.right) (natDegree_mul_le_of_le dB dg)))
      (natDegree_pow_le_of_le _ dg)) (natDegree_pow_le_of_le _ dB)).trans ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
    rw [← sum, max_self, show k + (i + j) - i = k + j by omega, Nat.add_sub_cancel_left]
    linarith [Nat.mul_le_mul_left k (by omega : d ≤ G + d - 4 * drop P t u)]

variable (α β : ℤ_[P]) {l j c : ℕ} (hK : K < P) (hl : l ≤ K) (hj : j < c)
include hK hl hj

theorem monomial_mem_values (kill : (P : A) ^ c = 0) : ∃ D,
    D + 4 * drop P t u * (K - (l + j)) ≤ K * (4 * u + 8) + 4 * drop P t u * (l + j + 1 - c) ∧
    (P : ℤ_[P]) ^ (c - 1 - j) • (Φ.p ^ (K - l) * (α • Φ.p + β • Φ.q) ^ l) ∈ Φ.values (2 * u + 1) K D := by
  obtain ⟨U, V, pair, hU, hV⟩ := exists_pair_value ht root small α β
  have high : α • Φ.p + β • Φ.q ∈ Φ.values (2 * u + 1) 1 _ := ⟨Φ.ofPair U V,
    fun v => ofPair_mem_sections (pair.dvd v), natDegree_ofPair_le pair.left pair.right,
    by rw [coeff_ofPair, hU, hV]⟩
  generalize hl' : l + j + 1 - c = l'
  generalize hk : K - (l + j) = k
  obtain ⟨i, rfl⟩ : ∃ i, l = i + l' := ⟨l - l', by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, K = k + m + l' := ⟨K - k - l', by omega⟩
  obtain ⟨e, he⟩ : ∃ e, c - 1 - j = e + i := ⟨c - 1 - j - i, by omega⟩
  have low := coeff_mem_of_forall (P := P) (K := k + m) (l := i)
    (M := Φ.values (2 * u + 1) (k + m) (k * (4 * u + 4 - 4 * drop P t u) + m * (4 * u + 4)))
    (z := fun i => ((k + m).choose i : ℤ_[P]) • (P : ℤ_[P]) ^ (e + i) •
      (Φ.p ^ (k + m - i) * (α • Φ.p + β • Φ.q) ^ i)) (by omega) (fun τ => by
      have := pow_mem_values Φ ht root inj small (α := 1 + P * τ * α) (β := P * (τ * β)) (e := P ^ e)
        (k := k) (m := m) (by rw [← not_not (a := IsUnit _), ← toZMod_eq_zero]; simp) (dvd_mul_right ..)
        fun h => by rwa [Algebra.smul_def, map_pow, map_natCast, ← pow_add, show e + (m + 1) = c by omega]
      rw [show (1 + P * τ * α) • Φ.p + (P * (τ * β)) • Φ.q = (P * τ) • (α • Φ.p + β • Φ.q) + Φ.p by module,
        add_pow, smul_sum] at this
      convert this using 2
      generalize α • Φ.p + β • Φ.q = w
      simp only [Algebra.smul_def, map_pow, map_mul, map_natCast]
      ring) (by omega)
  have unit : IsUnit ((k + m).choose i : ℤ_[P]) := isUnit_of_dvd_unit (Nat.cast_dvd_cast
    ⟨_, by rw [← Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ k + m), mul_assoc]⟩)
    (isUnit_factorial (K := k + m) (by omega))
  have mem := mul_pow_mem_values ((Submodule.smul_mem_iff_of_isUnit _ unit).1 low) high l'
  rw [smul_mul_assoc, mul_assoc, ← pow_add] at mem
  rw [he, Nat.add_sub_add_right]
  refine ⟨_, ?_, mem⟩
  have : 4 * drop P t u ≤ 4 * u + 4 := by have := Nat.mod_le u P; unfold drop; omega
  zify [this]
  linarith [Int.natCast_nonneg k, Int.natCast_nonneg m]

theorem exists_section : ∃ f : A[X],
    f.natDegree + 4 * drop P t u * (K - (l + j)) ≤ K * (4 * u + 8) + 4 * drop P t u * (l + j + 1 - c) ∧
    f.coeff 0 = (P : ℤ_[P]) ^ (c - 1 - j) • (Φ.p ^ (K - l) * (α • Φ.p + β • Φ.q) ^ l) ∧
    ∀ v i, ∃ z ∈ flagSpan ℤ_[P] (2 * u + 1) (Φ.x v) (Φ.y v) K i, ∃ w,
      (taylor (algebraMap ℤ_[P] A (Φ.s v)) f).coeff i = z + (P : ℤ_[P]) ^ c • w := by
  let π := Ideal.Quotient.mkₐ ℤ_[P] (Ideal.span {(P : A) ^ c})
  have ker {z} : π z = 0 ↔ (P : A) ^ c ∣ z := Ideal.Quotient.eq_zero_iff_dvd ..
  have onto : Function.Surjective π.toRingHom := Ideal.Quotient.mk_surjective
  clear_value π
  let Ψ : Frame ℤ_[P] _ := ⟨Φ.s, π Φ.p, π Φ.q, fun v => π (Φ.x v), fun v => π (Φ.y v),
    fun v => (Φ.line v).imp fun a h => by simpa using congrArg π h,
    fun v => (Φ.plane v).imp fun a => .imp fun b h => by simpa using congrArg π h⟩
  obtain ⟨D, hD, f, mem, deg, value⟩ := monomial_mem_values Ψ ht root inj small α β hK hl hj
    (by simpa using ker.2 dvd_rfl)
  obtain ⟨g, hg, same⟩ := exists_lift onto f
  set z := (P : ℤ_[P]) ^ (c - 1 - j) • (Φ.p ^ (K - l) * (α • Φ.p + β • Φ.q) ^ l)
  have eq : (g + C (z - g.coeff 0)).map π.toRingHom = f := by
    rw [Polynomial.map_add, map_C, map_sub, ← coeff_map, hg, value]
    simp [z, Ψ]
  refine ⟨g + C (z - g.coeff 0), by rw [natDegree_add_C]; omega, by simp, fun v i => ?_⟩
  have le : flagSpan ℤ_[P] (2 * u + 1) (Ψ.x v) (Ψ.y v) K i ≤
      (flagSpan ℤ_[P] (2 * u + 1) (Φ.x v) (Φ.y v) K i).map π.toLinearMap := Submodule.span_le.2 <| by
    rintro _ ⟨a, b, h, h', rfl⟩
    exact ⟨_, Submodule.subset_span ⟨a, b, h, h', rfl⟩, by simp [Ψ]⟩
  obtain ⟨y, hy, image⟩ := le (mem v i)
  rw [← eq, show algebraMap ℤ_[P] _ (Ψ.s v) = π.toRingHom (algebraMap ℤ_[P] A (Φ.s v)) from
    (π.commutes _).symm, ← map_taylor, coeff_map] at image
  obtain ⟨w, hw⟩ := ker.1 ((map_sub π _ y).trans (sub_eq_zero.2 image.symm))
  exact ⟨y, hy, w, by rw [Algebra.smul_def _ w, map_pow, map_natCast, ← hw, add_sub_cancel]⟩

end Padic

end PadeSections

end FontaineMazurTheory.Heights
