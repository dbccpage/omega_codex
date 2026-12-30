import Mathlib
section

open scoped Matrix

namespace SemistableCompatibility
namespace IdempotentSumCyclicRecursion
section cs
variable {B : Type} [CommRing B] {F : ℕ} [NeZero F] {m : ℕ}

def cs (e : ZMod F → B) (x : ZMod F → Matrix (Fin m) (Fin m) B) : Matrix (Fin m) (Fin m) B :=
  ∑ ψ, e ψ • x ψ

variable {e : ZMod F → B}

theorem cs_mul (he : CompleteOrthogonalIdempotents e) (x y : ZMod F → Matrix (Fin m) (Fin m) B) :
    cs e x * cs e y = cs e (fun ψ => x ψ * y ψ) := by
  classical
  unfold cs
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.mul_sum]
  simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_eq_single ψ]
  · rw [(he.idem ψ).eq]
  · intro χ _ h
    rw [mul_comm, he.ortho h, zero_smul]
  · simp

theorem cs_one (he : CompleteOrthogonalIdempotents e) : cs e (fun _ => (1 : Matrix (Fin m) (Fin m) B)) = 1 := by
  unfold cs
  rw [← Finset.sum_smul, he.complete, one_smul]

theorem cs_add (x y : ZMod F → Matrix (Fin m) (Fin m) B) : cs e x + cs e y = cs e (fun ψ => x ψ + y ψ) := by
  simp [cs, smul_add, Finset.sum_add_distrib]

theorem cs_sub (x y : ZMod F → Matrix (Fin m) (Fin m) B) : cs e x - cs e y = cs e (fun ψ => x ψ - y ψ) := by
  simp [cs, smul_sub, Finset.sum_sub_distrib]

theorem cs_smul (c : B) (x : ZMod F → Matrix (Fin m) (Fin m) B) : c • cs e x = cs e (fun ψ => c • x ψ) := by
  simp [cs, Finset.smul_sum, smul_comm c]

theorem cs_const (he : CompleteOrthogonalIdempotents e) (M : Matrix (Fin m) (Fin m) B) : cs e (fun _ => M) = M := by
  unfold cs
  rw [← Finset.sum_smul, he.complete, one_smul]

theorem cs_map {B' : Type} [CommRing B'] (f : B →+* B') (x : ZMod F → Matrix (Fin m) (Fin m) B) :
    (cs e x).map f = cs (fun ψ => f (e ψ)) (fun ψ => (x ψ).map f) := by
  ext i j
  simp [cs, Matrix.sum_apply, map_sum]

theorem cs_shift (f : B →+* B) (hf : ∀ ψ, f (e ψ) = e (ψ + 1)) (x : ZMod F → Matrix (Fin m) (Fin m) B)
    (hx : ∀ ψ, (x ψ).map f = x ψ) : (cs e x).map f = cs e (fun ψ => x (ψ - 1)) := by
  rw [cs_map]
  simp only [hf, hx]
  unfold cs
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun ψ => by simp

theorem mul_cs (he : CompleteOrthogonalIdempotents e) (χ : ZMod F) (x : ZMod F → Matrix (Fin m) (Fin m) B) :
    e χ • cs e x = e χ • x χ := by
  classical
  unfold cs
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  rw [Finset.sum_eq_single χ]
  · rw [(he.idem χ).eq]
  · intro ψ _ h
    rw [he.ortho (Ne.symm h), zero_smul]
  · simp

theorem cs_inv (he : CompleteOrthogonalIdempotents e) (x y : ZMod F → Matrix (Fin m) (Fin m) B)
    (h : ∀ ψ, x ψ * y ψ = 1) : cs e x * cs e y = 1 := by
  rw [cs_mul he]; simp only [h]; exact cs_one he
end cs

section cyc
variable {M : Type} [Ring M] {F : ℕ}

def cyclicRecursion (a b : ZMod F → M) (X0 : M) : ℕ → M
  | 0 => X0
  | t + 1 => a ((t + 1 : ℕ) : ZMod F) * cyclicRecursion a b X0 t * b ((t + 1 : ℕ) : ZMod F)

def pa (a : ZMod F → M) : ℕ → M
  | 0 => 1
  | t + 1 => a ((t + 1 : ℕ) : ZMod F) * pa a t

def pb (b : ZMod F → M) : ℕ → M
  | 0 => 1
  | t + 1 => pb b t * b ((t + 1 : ℕ) : ZMod F)

theorem itr_eq_pa_mul_pb (a b : ZMod F → M) (X0 : M) (t : ℕ) : cyclicRecursion a b X0 t = pa a t * X0 * pb b t := by
  induction t with
  | zero => simp [cyclicRecursion, pa, pb]
  | succ t ih => simp only [cyclicRecursion, pa, pb, ih, mul_assoc]

theorem pa_mul_pb (a b : ZMod F → M) (h : ∀ ψ, a ψ * b ψ = 1) (t : ℕ) : pa a t * pb b t = 1 := by
  induction t with
  | zero => simp [pa, pb]
  | succ t ih =>
    simp only [pa, pb]
    rw [mul_assoc, ← mul_assoc (pa a t), ih, one_mul, h]

theorem pb_mul_pa (a b : ZMod F → M) (h : ∀ ψ, b ψ * a ψ = 1) (t : ℕ) : pb b t * pa a t = 1 := by
  induction t with
  | zero => simp [pa, pb]
  | succ t ih =>
    simp only [pa, pb]
    rw [mul_assoc, ← mul_assoc (b _), h, one_mul, ih]

theorem pa_eq_prod_ofFn (a : ZMod F → M) (t : ℕ) :
    pa a t = (List.ofFn fun s : Fin t => a ((t - s.val : ℕ) : ZMod F)).prod := by
  induction t with
  | zero => simp [pa]
  | succ t ih =>
    rw [List.ofFn_succ, List.prod_cons, pa, ih]
    congr 2
    refine congrArg List.ofFn (funext fun s => ?_)
    simp [Fin.val_succ]

theorem pa_period_eq_prod_ofFn [NeZero F] (a : ZMod F → M) :
    pa a F = (List.ofFn fun s : Fin F => a (-(s.val : ZMod F))).prod := by
  rw [pa_eq_prod_ofFn]
  congr 2
  funext s
  congr 1
  rw [Nat.cast_sub s.2.le, ZMod.natCast_self, zero_sub]

theorem cyclicProduct_smul {R : Type} [CommRing R] {m : ℕ} (a : ZMod F → Matrix (Fin m) (Fin m) R) (c : R) (t : ℕ) :
    pa (fun ψ => c • a ψ) t = c ^ t • pa a t := by
  induction t with
  | zero => simp [pa]
  | succ t ih => rw [pa, pa, ih, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_succ]

variable [NeZero F]

def cyc (a b : ZMod F → M) (X0 : M) (ψ : ZMod F) : M := cyclicRecursion a b X0 ψ.val

theorem cyc_zero (a b : ZMod F → M) (X0 : M) : cyc a b X0 0 = X0 := by simp [cyc, cyclicRecursion]

theorem cyc_rel (a b : ZMod F → M) (X0 : M) (h : cyclicRecursion a b X0 F = X0) (ψ : ZMod F) :
    cyc a b X0 ψ = a ψ * cyc a b X0 (ψ - 1) * b ψ := by
  have hF : 0 < F := Nat.pos_of_ne_zero (NeZero.ne F)
  unfold cyc
  rcases Nat.eq_zero_or_pos ψ.val with h0 | h0
  · have hψ : ψ = 0 := (ZMod.val_eq_zero ψ).1 h0
    subst hψ
    have e0 : ((0 : ZMod F) - 1) = ((F - 1 : ℕ) : ZMod F) := by
      rw [Nat.cast_sub hF, ZMod.natCast_self]; simp
    have e1 : ((0 : ZMod F) - 1).val = F - 1 := by
      rw [e0, ZMod.val_natCast_of_lt (by omega)]
    rw [ZMod.val_zero, e1]
    have h2 : cyclicRecursion a b X0 (F - 1 + 1) = a ((F - 1 + 1 : ℕ) : ZMod F) * cyclicRecursion a b X0 (F - 1) *
      b ((F - 1 + 1 : ℕ) : ZMod F) := rfl
    rw [Nat.sub_add_cancel hF, ZMod.natCast_self, h] at h2
    exact h2
  · obtain ⟨k, hk⟩ : ∃ k, ψ.val = k + 1 := ⟨ψ.val - 1, by omega⟩
    have e1 : (ψ - 1).val = k := by
      have : ψ - 1 = (k : ZMod F) := by
        rw [sub_eq_iff_eq_add, ← ZMod.natCast_zmod_val ψ, hk]; push_cast; ring
      rw [this, ZMod.val_natCast_of_lt (by have := ZMod.val_lt ψ; omega)]
    rw [hk, e1, cyclicRecursion]
    have : ((k + 1 : ℕ) : ZMod F) = ψ := by rw [← hk, ZMod.natCast_zmod_val]
    rw [this]

theorem itr_eq_of_recursion (a b : ZMod F → M) (X : ZMod F → M) (h : ∀ ψ, X ψ = a ψ * X (ψ - 1) * b ψ) (t : ℕ) :
    cyclicRecursion a b (X 0) t = X t := by
  induction t with
  | zero => simp [cyclicRecursion]
  | succ t ih =>
    rw [cyclicRecursion, ih, h ((t + 1 : ℕ) : ZMod F)]
    congr 3
    push_cast; ring
end cyc
end IdempotentSumCyclicRecursion
end SemistableCompatibility
end
section

open scoped Matrix
open SemistableCompatibility.IdempotentSumCyclicRecursion

namespace SemistableCompatibility
namespace CyclicConjugationIterate
section rec
variable {R : Type} [CommRing R] {m F : ℕ}

def conjIterate (a a' : ZMod F → GL (Fin m) R) (V0 : GL (Fin m) R) : ℕ → GL (Fin m) R
  | 0 => V0
  | t + 1 => a ((t + 1 : ℕ) : ZMod F) * conjIterate a a' V0 t * (a' ((t + 1 : ℕ) : ZMod F))⁻¹

theorem conjIterate_val (a a' : ZMod F → GL (Fin m) R) (V0 : GL (Fin m) R) (t : ℕ) :
    (conjIterate a a' V0 t).val = cyclicRecursion (fun ψ => (a ψ).val) (fun ψ => ((a' ψ)⁻¹ : GL (Fin m) R).val) V0.val t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [conjIterate, cyclicRecursion, Units.val_mul, ih]

theorem map_itr {S : Type} [CommRing S] (f : R →+* S) (a b : ZMod F → Matrix (Fin m) (Fin m) R)
    (X0 : Matrix (Fin m) (Fin m) R) (t : ℕ) :
    (cyclicRecursion a b X0 t).map f = cyclicRecursion (fun ψ => (a ψ).map f) (fun ψ => (b ψ).map f) (X0.map f) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [cyclicRecursion, Matrix.map_mul, ih]

theorem itr_eq_conjIterate_conj (a a' : ZMod F → GL (Fin m) R) (c : R) (V0 : GL (Fin m) R) (Y0 : Matrix (Fin m) (Fin m) R)
    (t : ℕ) :
    cyclicRecursion (fun ψ => c • (a ψ).val) (fun ψ => ((a ψ)⁻¹ : GL (Fin m) R).val) (V0.val * Y0 * (V0⁻¹).val) t =
      (conjIterate a a' V0 t).val * cyclicRecursion (fun ψ => c • (a' ψ).val) (fun ψ => ((a' ψ)⁻¹ : GL (Fin m) R).val) Y0 t *
        ((conjIterate a a' V0 t)⁻¹).val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cyclicRecursion, cyclicRecursion, conjIterate, ih]
    simp only [mul_inv_rev, inv_inv, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul,
      mul_assoc, Units.inv_mul_cancel_left]

theorem pa_mul_pb_and_pb_mul_pa_units (a : ZMod F → GL (Fin m) R) (t : ℕ) :
    pa (fun ψ => (a ψ).val) t * pb (fun ψ => ((a ψ)⁻¹ : GL (Fin m) R).val) t = 1 ∧
      pb (fun ψ => ((a ψ)⁻¹ : GL (Fin m) R).val) t * pa (fun ψ => (a ψ).val) t = 1 :=
  ⟨pa_mul_pb _ _ (fun ψ => by simp) t, pb_mul_pa _ _ (fun ψ => by simp) t⟩

variable [NeZero F]

theorem phi_rel (a : ZMod F → GL (Fin m) R) (n : ZMod F → Matrix (Fin m) (Fin m) R) (c : R)
    (h : ∀ ψ, n ψ * (a ψ).val = c • ((a ψ).val * n (ψ - 1))) :
    n 0 * pa (fun ψ => (a ψ).val) F = c ^ F • (pa (fun ψ => (a ψ).val) F * n 0) := by
  have h1 : ∀ ψ, n ψ = (c • (a ψ).val) * n (ψ - 1) * ((a ψ)⁻¹ : GL (Fin m) R).val := fun ψ => by
    rw [Matrix.smul_mul, ← h ψ, mul_assoc]; simp
  have h2 := itr_eq_of_recursion _ _ n h1 F
  rw [ZMod.natCast_self, itr_eq_pa_mul_pb, cyclicProduct_smul] at h2
  obtain ⟨_, hba⟩ := pa_mul_pb_and_pb_mul_pa_units a F
  calc n 0 * pa (fun ψ => (a ψ).val) F
      = c ^ F • pa (fun ψ => (a ψ).val) F * n 0 * (pb (fun ψ => ((a ψ)⁻¹ : GL (Fin m) R).val) F *
          pa (fun ψ => (a ψ).val) F) := by
        rw [← mul_assoc, h2]
    _ = _ := by rw [hba, mul_one, Matrix.smul_mul]

theorem cyc_mon (a : ZMod F → GL (Fin m) R) (X0 : Matrix (Fin m) (Fin m) R) (c : R)
    (h : X0 * pa (fun ψ => (a ψ).val) F = c ^ F • (pa (fun ψ => (a ψ).val) F * X0)) (ψ : ZMod F) :
    cyc (fun ψ => c • (a ψ).val) (fun ψ => ((a ψ)⁻¹ : GL (Fin m) R).val) X0 ψ * (a ψ).val =
      c • ((a ψ).val * cyc (fun ψ => c • (a ψ).val) (fun ψ => ((a ψ)⁻¹ : GL (Fin m) R).val) X0 (ψ - 1)) := by
  obtain ⟨hab, _⟩ := pa_mul_pb_and_pb_mul_pa_units a F
  have hF : cyclicRecursion (fun ψ => c • (a ψ).val) (fun ψ => ((a ψ)⁻¹ : GL (Fin m) R).val) X0 F = X0 := by
    rw [itr_eq_pa_mul_pb, cyclicProduct_smul, Matrix.smul_mul, ← h, mul_assoc, hab, mul_one]
  rw [cyc_rel _ _ _ hF ψ]
  simp [Matrix.smul_mul, Matrix.mul_smul, mul_assoc]

theorem cyc_iso (a a' : ZMod F → GL (Fin m) R) (c0 : GL (Fin m) R)
    (h : pa (fun ψ => (a ψ).val) F * c0.val = c0.val * pa (fun ψ => (a' ψ).val) F) (ψ : ZMod F) :
    (conjIterate a a' c0 ψ.val).val * (a' ψ).val = (a ψ).val * (conjIterate a a' c0 (ψ - 1).val).val := by
  obtain ⟨hab, _⟩ := pa_mul_pb_and_pb_mul_pa_units a' F
  have hF : cyclicRecursion (fun ψ => (a ψ).val) (fun ψ => ((a' ψ)⁻¹ : GL (Fin m) R).val) c0.val F = c0.val := by
    rw [itr_eq_pa_mul_pb, h, mul_assoc, hab, mul_one]
  have := cyc_rel _ _ _ hF ψ
  unfold cyc at this
  rw [conjIterate_val, conjIterate_val, this]
  simp [mul_assoc]
end rec

section blk
variable {A : Type} [CommRing A]
def alF (P : A) (g k : ℕ) (ν : ℕ → A) (ν'' : A) (i : ℕ) : A := P ^ (g - i * k) * ∏ j ∈ Finset.range i, (ν j * ν'')
def betaProduct (P : A) (g k' : ℕ) (νs : ℕ → A) (ν' : A) (i : ℕ) : A := P ^ (g - i * k') * ∏ j ∈ Finset.range i, (ν' * νs j)

variable (P : A) (m g k k' : ℕ) (ν νs : ℕ → A) (ν' ν'' : A) (h1 : ν' * ν'' = P ^ k) (h2 : ∀ j, ν j * νs j = P ^ k')
  (hg : m * (k + k') < g)
include h1 h2 hg

theorem alF_mul_betaProduct (i : ℕ) (hi : i ≤ m) : alF P g k ν ν'' i * betaProduct P g k' νs ν' i = P ^ (2 * g) := by
  unfold alF betaProduct
  have e : (∏ j ∈ Finset.range i, (ν j * ν'')) * (∏ j ∈ Finset.range i, (ν' * νs j)) = P ^ (i * (k + k')) := by
    rw [← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl (fun j _ => show ν j * ν'' * (ν' * νs j) = P ^ (k + k') by
      rw [pow_add, ← h1, ← h2 j]; ring)]
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  have hk : i * (k + k') ≤ m * (k + k') := Nat.mul_le_mul_right _ hi
  calc _ = P ^ (g - i * k) * P ^ (g - i * k') * ((∏ j ∈ Finset.range i, (ν j * ν'')) *
      (∏ j ∈ Finset.range i, (ν' * νs j))) := by ring
    _ = _ := by
      rw [e, ← pow_add, ← pow_add]
      congr 1
      have : i * (k + k') = i * k + i * k' := by ring
      omega

theorem dvd_alphaProduct (i : ℕ) (hi : i ≤ m) : P ∣ alF P g k ν ν'' i := by
  unfold alF
  have : 1 ≤ g - i * k := by
    have : i * k ≤ m * (k + k') := (Nat.mul_le_mul_right _ hi).trans (Nat.mul_le_mul_left _ (by omega))
    omega
  exact (dvd_pow_self P (by omega)).mul_right _

theorem dvd_betaProduct (i : ℕ) (hi : i ≤ m) : P ∣ betaProduct P g k' νs ν' i := by
  unfold betaProduct
  have : 1 ≤ g - i * k' := by
    have : i * k' ≤ m * (k + k') := (Nat.mul_le_mul_right _ hi).trans (Nat.mul_le_mul_left _ (by omega))
    omega
  exact (dvd_pow_self P (by omega)).mul_right _

theorem betaProduct_zero : betaProduct P g k' νs ν' 0 = P ^ g := by simp [betaProduct]

theorem alphaProduct_top (hp : ∏ j ∈ Finset.range m, ν j = ν' ^ m) : alF P g k ν ν'' m = P ^ g := by
  unfold alF
  rw [Finset.prod_mul_distrib, hp, Finset.prod_const, Finset.card_range, ← mul_pow, h1, ← pow_mul, ← pow_add]
  congr 1
  have : m * k ≤ g := by nlinarith
  rw [mul_comm k m]; omega

theorem alF_succ_mul_betaProduct (i : ℕ) (hi : i < m) :
    alF P g k ν ν'' (i + 1) * betaProduct P g k' νs ν' i = P ^ (2 * g - k) * (ν i * ν'') := by
  unfold alF betaProduct
  rw [Finset.prod_range_succ]
  have e : (∏ j ∈ Finset.range i, (ν j * ν'')) * (∏ j ∈ Finset.range i, (ν' * νs j)) = P ^ (i * (k + k')) := by
    rw [← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl (fun j _ => show ν j * ν'' * (ν' * νs j) = P ^ (k + k') by
      rw [pow_add, ← h1, ← h2 j]; ring)]
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  have hk : (i + 1) * (k + k') ≤ m * (k + k') := Nat.mul_le_mul_right _ hi
  calc _ = P ^ (g - (i + 1) * k) * P ^ (g - i * k') * ((∏ j ∈ Finset.range i, (ν j * ν'')) *
      (∏ j ∈ Finset.range i, (ν' * νs j))) * (ν i * ν'') := by ring
    _ = _ := by
      rw [e, ← pow_add, ← pow_add]
      congr 2
      have : (i + 1) * (k + k') = i * k + i * k' + k + k' := by ring
      have : (i + 1) * k = i * k + k := by ring
      have : i * (k + k') = i * k + i * k' := by ring
      omega
end blk

section diag
variable {R : Type} [CommRing R] {m : ℕ}
theorem mul_diag (N : Matrix (Fin m) (Fin m) R) (X : Fin m → R) (q : R)
    (h : ∀ i j, N i j ≠ 0 → X j = q * X i) : N * Matrix.diagonal X = q • (Matrix.diagonal X * N) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  by_cases hN : N i j = 0
  · simp [hN]
  · rw [h i j hN]; ring

theorem lev_conj (N : Matrix (Fin m) (Fin m) R) (lev : Fin m → ℕ) (μ : Rˣ)
    (h : ∀ i j, N i j ≠ 0 → lev j = lev i + 1) :
    Matrix.diagonal (fun i => ((μ⁻¹ ^ lev i : Rˣ) : R)) * N * Matrix.diagonal (fun i => ((μ ^ lev i : Rˣ) : R)) =
      (μ : R) • N := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hN : N i j = 0
  · simp [hN]
  · rw [h i j hN]
    simp only [inv_pow, pow_succ, Units.val_mul]
    have : ((μ ^ lev i)⁻¹ : Rˣ).val * (μ ^ lev i : Rˣ).val = 1 := Units.inv_mul _
    calc _ = (((μ ^ lev i)⁻¹ : Rˣ).val * (μ ^ lev i : Rˣ).val) * (μ : R) * N i j := by ring
      _ = _ := by rw [this]; ring
end diag
end CyclicConjugationIterate
end SemistableCompatibility
end
