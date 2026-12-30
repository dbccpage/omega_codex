import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.Actions
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace DeRhamLocal.PadeApproximant

open Finset.HasAntidiagonal

variable {p : ℕ} [Fact p.Prime]

theorem map_bin {A B : Type} [Ring A] [Algebra ℚ_[p] A] [Ring B] [Algebra ℚ_[p] B] (f : A →ₐ[ℚ_[p]] B) (x : A) (i : ℕ) :
    f (bin p x i) = bin p (f x) i := by
  induction i with
  | zero => simp [bin]
  | succ i ih => simp [bin, ih]

variable {A : Type} [CommRing A]

theorem prod_dvd_bin [Algebra ℚ_[p] A] (x : A) (n : ℕ) : ∏ i ∈ Finset.range n, (x - i) ∣ bin p x n := by
  induction n with
  | zero => simp [bin]
  | succ i ih =>
    rw [Finset.prod_range_succ, bin, Algebra.smul_def, mul_comm (x - i)]
    exact (mul_dvd_mul_right ih _).mul_left _

open PowerSeries

theorem coeff_top {R Q : A⟦X⟧} {n e : ℕ} (hR : ∀ k, n < k → coeff k R = 0) (hQ : ∀ k, e < k → coeff k Q = 0) :
    coeff (n + e) (R * Q) = coeff n R * coeff e Q := by
  rw [coeff_mul, Finset.sum_eq_single (n, e)]
  · rintro ⟨i, j⟩ h hne
    rw [mem_antidiagonal] at h
    dsimp only at h ⊢
    by_cases hi : n < i
    · rw [hR i hi, zero_mul]
    · have : e < j := by
        by_contra hj
        exact hne (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      rw [hQ j this, mul_zero]
  · intro h
    exact (h (by rw [mem_antidiagonal])).elim

theorem coeff_euler (R : A⟦X⟧) (k : ℕ) :
    coeff k ((1 + X) * CompatibilityTheory.PowerSeries.derivative A R) = coeff (k + 1) R * (k + 1) + coeff k R * k := by
  rw [add_mul, one_mul, map_add, coeff_derivative]
  cases k with
  | zero => simp
  | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem euler_bin [Algebra ℚ_[p] A] (x : A) :
    (1 + X) * CompatibilityTheory.PowerSeries.derivative A (mk (bin p x)) = C x * mk (bin p x) := by
  ext k
  have h : ((k : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h1 : algebraMap ℚ_[p] A ((k : ℚ_[p]) + 1)⁻¹ * ((k : A) + 1) = 1 := by
    have : ((k : A) + 1) = algebraMap ℚ_[p] A ((k : ℚ_[p]) + 1) := by simp
    rw [this, ← map_mul, inv_mul_cancel₀ h, map_one]
  rw [coeff_euler, coeff_C_mul, coeff_mk, coeff_mk, bin, Algebra.smul_def]
  linear_combination ((x - k) * bin p x k) * h1

theorem prod_eq_zero [Algebra ℚ_[p] A] (x : A) {Q : A⟦X⟧} {e : ℕ} (hQ : ∀ k, e < k → coeff k Q = 0)
    (unit : IsUnit (coeff e Q)) (n : ℕ) :
    ∀ u : A, (∀ k, n ≤ k → u * coeff k (mk (bin p x) * Q) = 0) →
      u * ∏ j ∈ Finset.range n, (x - ((j : A) - e)) = 0 := by
  induction n with
  | zero =>
    intro u h
    have hg : IsUnit (mk (bin p x) : A⟦X⟧) := by
      rw [isUnit_iff_constantCoeff]; simp [bin]
    have h0 : mk (bin p x) * (C u * Q) = 0 := by
      ext k
      rw [mul_left_comm, coeff_C_mul, h k (Nat.zero_le _), map_zero]
    have h1 := congrArg (coeff e) (hg.mul_right_eq_zero.1 h0)
    rw [coeff_C_mul, map_zero] at h1
    simpa using unit.mul_left_eq_zero.1 h1
  | succ n ih =>
    intro u h
    set R : A⟦X⟧ := C u * (mk (bin p x) * Q) with hRdef
    have hR : ∀ k, n < k → coeff k R = 0 := fun k hk => by rw [hRdef, coeff_C_mul]; exact h k hk
    have eqn : ((1 + X) * CompatibilityTheory.PowerSeries.derivative A R) * Q - R * ((1 + X) * CompatibilityTheory.PowerSeries.derivative A Q) = C x * (R * Q) := by
      have := euler_bin (p := p) x
      rw [hRdef]
      simp only [Derivation.leibniz, derivative_C, smul_eq_mul]
      linear_combination (C u * Q * Q) * this
    have h1 := congrArg (coeff (n + e)) eqn
    rw [map_sub, coeff_C_mul, coeff_top hR hQ, coeff_top _ hQ, coeff_top hR, coeff_euler, coeff_euler,
      hR (n + 1) (by omega), hQ (e + 1) (by omega)] at h1
    · have h2 : (x - ((n : A) - e)) * coeff n R = 0 := by
        apply unit.mul_left_eq_zero.1
        linear_combination -h1
      have h3 := ih (u * (x - ((n : A) - e))) (fun k hk => by
        rcases hk.eq_or_lt with rfl | hk
        · rw [hRdef, coeff_C_mul] at h2
          linear_combination h2
        · linear_combination (x - ((n : A) - e)) * h k hk)
      rw [Finset.prod_range_succ]
      linear_combination h3
    · intro k hk
      rw [coeff_euler, hQ k hk, hQ (k + 1) (by omega)]; simp
    · intro k hk
      rw [coeff_euler, hR k hk, hR (k + 1) (by omega)]; simp

theorem prod_range_eq (x : A) (n e : ℕ) :
    ∏ j ∈ Finset.range n, (x - ((j : A) - e)) =
      ∏ c ∈ (Finset.range n).image (fun j : ℕ => (j : ℤ) - e), (x - (c : A)) := by
  rw [Finset.prod_image (fun a _ b _ h => by omega)]
  simp

theorem exists_pade_binomialSeries [Algebra ℚ_[p] A] [Module.Finite ℚ_[p] A] (x : A) (hx : ∀ S : Finset ℤ, ∏ c ∈ S, (x - (c : A)) ≠ 0)
    (M : ℕ) : ∃ (W P : ℕ) (q : ℕ → ℚ_[p]), W + M ≤ P ∧ (∀ k, W < k → q k = 0) ∧
      (∀ k, W < k → k < P → ∑ t ∈ antidiagonal k, q t.2 • bin p x t.1 = 0) ∧
      ∑ t ∈ antidiagonal P, q t.2 • bin p x t.1 ≠ 0 := by
  classical
  set W := Module.finrank ℚ_[p] (Fin M → A) with hW
  let L : Polynomial.degreeLT ℚ_[p] (W + 1) →ₗ[ℚ_[p]] (Fin M → A) :=
    { toFun := fun q i => ∑ t ∈ antidiagonal (W + 1 + i), q.1.coeff t.2 • bin p x t.1
      map_add' := fun a b => by ext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by ext i; simp [Finset.smul_sum, mul_smul] }
  have fin : Module.Finite ℚ_[p] (Polynomial.degreeLT ℚ_[p] (W + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv ℚ_[p] (W + 1)).symm
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [(Polynomial.degreeLTEquiv ℚ_[p] (W + 1)).finrank_eq, Module.finrank_fin_fun]
    omega
  obtain ⟨⟨q, hq⟩, hL, hne⟩ := (Submodule.ne_bot_iff _).1 hker
  have hq0 : q ≠ 0 := fun h => hne (Subtype.ext h)
  have hex : ∃ P, W < P ∧ ∑ t ∈ antidiagonal P, q.coeff t.2 • bin p x t.1 ≠ 0 := by
    by_contra hno
    push Not at hno
    have := prod_eq_zero (p := p) x (Q := mk fun k => algebraMap ℚ_[p] A (q.coeff k)) (e := q.natDegree)
      (fun k hk => by rw [coeff_mk, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero])
      (by
        rw [coeff_mk]
        exact (IsUnit.mk0 _ (Polynomial.leadingCoeff_ne_zero.2 hq0)).map _) (W + 1) 1
      (fun k hk => by
        rw [one_mul, coeff_mul, ← hno k hk]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [coeff_mk, coeff_mk, Algebra.smul_def, mul_comm])
    rw [one_mul, prod_range_eq] at this
    exact hx _ this
  refine ⟨W, Nat.find hex, q.coeff, ?_, ?_, ?_, (Nat.find_spec hex).2⟩
  · by_contra hlt
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    have h3 := congrFun (LinearMap.mem_ker.1 hL) ⟨Nat.find hex - (W + 1), by omega⟩
    have h4 : W + 1 + (Nat.find hex - (W + 1)) = Nat.find hex := by omega
    apply h2
    rw [← h4]
    exact h3
  · intro k hk
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact (Polynomial.mem_degreeLT.1 hq).trans_le (by exact_mod_cast hk)
  · intro k hk hP
    by_contra h
    exact Nat.find_min hex hP ⟨hk, h⟩

end DeRhamLocal.PadeApproximant
