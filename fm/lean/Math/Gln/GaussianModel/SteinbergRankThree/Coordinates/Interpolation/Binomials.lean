import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Newton
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.GaussSeminorm
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.NodeProducts
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.DividedDifferences

noncomputable section

namespace SteinbergRankThree.Coordinates
open Real

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {z : Fin 3 → F} {m : ℕ} {f : Pol F}
  {B d r t : ℝ} {ρ : Fin 3 → ℝ}

theorem gauss_binom_le (z : Fin 3 → F) (m k x j) (p : 0 ≤ ρ j) :
    gauss ρ (((binom z m k).taylor (dot z x)).aeval (.X j : Pol F)) ≤ binomNorm z m k x (ρ j) := by
  grw [binom, Polynomial.taylor_apply, Polynomial.prod_comp, map_prod, gauss_prod_le, binomNorm]; gcongr with i
  · exact fun _ _ => gauss_nonneg ..
  grw [← abs_of_nonneg p, ← gauss_X_add_C_le, div_eq_inv_mul, ← norm_inv, ← gauss_smul]
  simp [MvPolynomial.smul_eq_C_mul, -smul_add, add_sub_assoc]

omit [Datum] in
theorem prod_slack_le {k : Fin 3 → ℕ} (l : ∀ j, k j ≤ d) (n : ℕ) : ∏ j, (k j + 2 : ℝ) ^ n ≤ (d + 2) ^ (3 * n) :=
  le_of_le_of_eq (b := ∏ _ : Fin 3, (d + 2) ^ n) (by gcongr; exact l _) (by simp [pow_mul'])

namespace HasBoundedDistortion
variable (h : HasBoundedDistortion z B)
include h

theorem taylor_binom_le {x : Row} (c : x ∈ levelSubgroup₈ m) (p : 0 ≤ t) (k n : ℕ) :
    ‖((binom z m k).taylor (dot z x)).coeff n‖ * t ^ n ≤ (k + 2) ^ slack B * exp (k / ℓ ^ (3 * m) * potential z t) := by
  refine le_trans ?_ ((gauss_binom_le z m k x (ρ := fun _ => t) 0 p).trans (h.binomNorm_le c p k))
  have e (q : Polynomial F) : q.aeval (.X 0 : Pol F) = pure₃ ![q, 1, 1] := by simp [pure₃, Fin.prod_univ_three]
  refine le_of_eq_of_le ?_ (le_gauss _ _ (.single 0 n))
  simp [e, coeff_pure₃, Fin.prod_univ_three, abs_of_nonneg p]

theorem norm_coef₁_le (p : 0 ≤ t) (l : B * t ≤ ℓ ^ m) {q : Polynomial F} (b : ∀ x ∈ levelSubgroup₈ m, ∀ n, ‖(q.taylor (dot z x)).coeff n‖ * t ^ n ≤ r) (k : ℕ) :
    ‖coef₁ z m k q‖ * exp (k / ℓ ^ (3 * m) * potential z t) ≤ (k + 2) ^ slack B * r := by
  obtain ⟨i, a, c⟩ := norm_divDiff_le (h.dot_node_injective m) p (fun i => b _ (node_mem m i)) (Finset.nonempty_range_add_one (n := k))
  have e : coef₁ z m k q = divDiff (fun i => dot z (node m i)) (.range (k + 1)) (fun i => q.eval (dot z (node m i))) *
      ∏ t ∈ .range k, dot z (node m k - node m t) := by
    rw [coef₁_apply, divDiff, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by simp only [newton, map_sub]; ring
  simp only [← map_sub] at c
  grw [e, norm_mul, norm_prod, mul_right_comm, mul_assoc, h.le_prod_erase p l (Finset.mem_range_succ_iff.1 a), mul_left_comm, c]

theorem size_binom₃_le (p : 0 ≤ ρ) (k : Fin 3 → ℕ) :
    size z m ρ (binom₃ z m k) ≤ (∏ j, (k j + 2 : ℝ) ^ slack B) * exp (∑ j, k j / ℓ ^ (3 * m) * potential z (ρ j)) := size_le_iff_gauss.2 fun a c => by
  grw [binom₃_eq, shifted_pure₃, pure₃, gauss_prod_le, exp_sum, ← Finset.prod_mul_distrib]; gcongr with j
  · exact fun _ _ => gauss_nonneg ..
  · exact (gauss_binom_le z m _ (a j) j (p j)).trans (h.binomNorm_le (c j) (p j) _)

theorem norm_coef₃_le (p : 0 ≤ ρ) (l : ∀ j, B * ρ j ≤ ℓ ^ m) (k : Fin 3 → ℕ) (f : Pol F) :
    ‖coef₃ z m k f‖ * exp (∑ j, k j / ℓ ^ (3 * m) * potential z (ρ j)) ≤ (∏ j, (k j + 2 : ℝ) ^ slack B) * size z m ρ f := by
  rw [← div_le_iff₀' (by positivity), mul_div_assoc, exp_sum, ← Finset.prod_div_distrib]
  refine norm_le_of_each (μ := fun a : levelSubgroup₈ m × ℕ => Polynomial.lcoeff F a.2 ∘ₗ Polynomial.taylor (dot z a.1)) (w := fun j a => ρ j ^ a.2)
    (fun j _ => pow_nonneg (p j) _) (fun _ => by positivity) (fun j q r b => ?_) (fun a => ?_) (coef₃_pure₃ k)
  · rw [← mul_div_assoc, div_le_iff₀' (by positivity)]
    exact h.norm_coef₁_le (p j) (l j) (fun x c n => b (⟨x, c⟩, n)) _
  · let n := Finsupp.equivFunOnFinite.symm fun j => (a j).2
    refine ⟨MvPolynomial.lcoeff F n ∘ₗ (shifted (Coordinates.site z fun j => (a j).1)).toLinearMap, fun q => ?_,
      (size_le_iff p).1 le_rfl (fun j => (a j).1) (fun j => (a j).1.2) n⟩
    exact (congrArg (fun f : Pol F => f.coeff n) (shifted_pure₃ _ q)).trans (coeff_pure₃ ..)

theorem norm_coef₃_le_size {k : Fin 3 → ℕ} (l : ∀ j, k j ≤ d) (f : Pol F) : ‖coef₃ z m k f‖ ≤ (d + 2) ^ (3 * slack B) * size z m 0 f := by
  have := h.norm_coef₃_le (m := m) (ρ := 0) le_rfl (by simp) k f
  simpa using this.trans (mul_le_mul_of_nonneg_right (prod_slack_le l _) size_nonneg)

theorem size_le (b : f ∈ below F d) (p : 0 ≤ ρ) :
    size z m ρ f ≤ (d + 2) ^ (6 * slack B) * exp (d / ℓ ^ (3 * m) * ∑ j, potential z (ρ j)) * size z m 0 f := by
  have s := size_nonneg (z := z) (m := m) (ρ := 0) (f := f)
  conv_lhs => rw [← h.truncateBinomials_eq (m := m) b, truncateBinomials_apply]
  rw [show 6 * slack B = 3 * slack B * 2 by ring, pow_mul]
  refine size_sum_le (by positivity) fun k _ => ?_
  have l (j) : ((k j : ℕ) : ℝ) ≤ d := (Nat.lt_ceil.1 (k j).2).le
  have := (Nat.cast_nonneg _).trans (l 0)
  have e : ∑ j, (k j : ℕ) / ℓ ^ (3 * m) * potential z (ρ j) ≤ d / ℓ ^ (3 * m) * ∑ j, potential z (ρ j) := by
    rw [Finset.mul_sum]; gcongr with j; exacts [potential_nonneg .., l j]
  grw [size_smul, h.size_binom₃_le p, h.norm_coef₃_le_size l, prod_slack_le l, e]
  exact le_of_eq (by ring)

end HasBoundedDistortion

end SteinbergRankThree.Coordinates
