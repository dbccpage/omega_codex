import Mathlib

noncomputable section
namespace RamanujanBound.Hyper
open MvPolynomial
variable {R S σ : Type*} [CommRing R] [CommRing S]

theorem exists_coeff_dvd [IsDomain R] {F G : MvPolynomial σ R} (h : F ∣ G) (n : G ≠ 0) (c : constantCoeff F ≠ 0) :
    ∃ m, G.coeff m ≠ 0 ∧ constantCoeff F ∣ G.coeff m := by
  classical
  obtain ⟨H, rfl⟩ := h
  obtain ⟨m, hm⟩ := H.support.exists_minimal (support_nonempty.2 (right_ne_zero_of_mul n))
  suffices (F * H).coeff m = constantCoeff F * H.coeff m from ⟨m, this ▸ mul_ne_zero c (mem_support_iff.1 hm.1), _, this⟩
  refine (coeff_mul ..).trans (Finset.sum_eq_single_of_mem (0, m) (by simp) fun ⟨a, b⟩ e d => ?_)
  obtain rfl : a + b = m := by simpa using e
  contrapose! d
  simpa using hm.eq_of_le (mem_support_iff.2 (right_ne_zero_of_mul d)) le_add_self

variable [Fintype σ] (w : σ → R) {i : σ}

def linear : MvPolynomial σ R := ∑ i, C (w i) * X i

@[simp] theorem map_linear (φ : R →+* S) : map φ (linear w) = linear fun i => φ (w i) := by simp [linear]
@[simp] theorem constantCoeff_linear : constantCoeff (linear w) = 0 := by simp [linear]

variable {w}

theorem exists_shear (h : IsUnit (w i)) : ∃ e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R, e (X i) = linear w ∧ ∀ j ≠ i, e (X j) = X j := by
  classical
  obtain ⟨u, e⟩ := h.exists_right_inv
  replace e : (C (w i) * C u : MvPolynomial σ R) = 1 := by rw [← C_mul, e, C_1]
  have key (p : MvPolynomial σ R) : bind₁ (Function.update X i p) (linear w) = linear w + C (w i) * (p - X i) := by
    rw [← sub_eq_iff_eq_add', linear, map_sum, ← Finset.sum_sub_distrib, Fintype.sum_eq_single i] <;> simp +contextual [mul_sub]
  refine ⟨.ofAlgHom (bind₁ (Function.update X i (linear w))) (bind₁ (Function.update X i (X i + C u * (X i - linear w)))) ?_ ?_,
    (bind₁_X_right ..).trans (by simp), fun j n => (bind₁_X_right ..).trans (by simp [n])⟩ <;>
    refine algHom_ext fun j => ?_ <;> obtain rfl | n := eq_or_ne j i <;> simp [*] <;> grind

theorem isRegular_linear (h : IsUnit (w i)) {G : MvPolynomial σ R} (z : linear w * G = 0) : G = 0 := by
  obtain ⟨e, h, -⟩ := exists_shear h
  simpa [← h, isRegular_X.left.mul_left_eq_zero_iff] using congr(e.symm $z)

theorem prime_linear [IsDomain R] (h : IsUnit (w i)) : Prime (linear w) :=
  let ⟨e, h, _⟩ := exists_shear h
  h ▸ (MulEquiv.prime_iff e).2 X_prime

theorem linear_not_dvd {j : σ} (h : IsUnit (w i)) (n : j ≠ i) {a : R} (d : linear w ∣ C a * X j) : a = 0 := by
  obtain ⟨e, h, h'⟩ := exists_shear h
  rw [← h, ← h' j n, ← algebraMap_eq, ← e.commutes, ← map_mul, map_dvd_iff, algebraMap_eq, C_mul_X_eq_monomial, X_dvd_monomial] at d
  simpa [n] using d

omit [Fintype σ] in
attribute [local instance] algebraMvPolynomial in
theorem exists_dvd_of_away (s : R) {F G : MvPolynomial σ R}
    (h : map (algebraMap R (Localization.Away s)) F ∣ map (algebraMap R _) G) : ∃ n : ℕ, F ∣ C s ^ n * G := by
  obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, m⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff ((Submonoid.powers s).map (C (σ := σ)))
    (MvPolynomial σ (Localization.Away s)) (.span {F}) G).1 (by simpa [Ideal.map_span, Ideal.mem_span_singleton])
  exact ⟨n, by simpa [Ideal.mem_span_singleton] using m⟩

end RamanujanBound.Hyper
