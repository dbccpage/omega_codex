import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.HasseDerivative
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Nodes

noncomputable section

namespace SteinbergRankThree.Coordinates
open Maass Finset

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {σ : Scale} {z : Fin 3 → F} {m : ℕ} {f : Pol F} {d w : ℝ}

def newton (z : Fin 3 → F) (m k i : ℕ) : F :=
  (∏ t ∈ range k, dot z (node m k - node m t)) / ∏ t ∈ (range (k + 1)).erase i, dot z (node m i - node m t)

def coef₁ (z : Fin 3 → F) (m k : ℕ) : Polynomial F →ₗ[F] F := ∑ i ∈ range (k + 1), newton z m k i • Polynomial.leval (dot z (node m i))

def coef₃ (z : Fin 3 → F) (m : ℕ) (k : Fin 3 → ℕ) : Pol F →ₗ[F] F :=
  ∑ i ∈ Fintype.piFinset fun j => range (k j + 1), (∏ j, newton z m (k j) (i j)) • (MvPolynomial.aeval fun j => dot z (node m (i j))).toLinearMap

def truncateBinomials (z : Fin 3 → F) (m : ℕ) (d : ℝ) : Pol F →ₗ[F] Pol F := ∑ k : Fin 3 → Fin ⌈d⌉₊, (coef₃ z m (k ·)).smulRight (binom₃ z m (k ·))

def polyInverse (z : Fin 3 → F) (m : σ → ℕ) (w : ℝ) (i : σ) : Pol F →ₗ[F] Idx m w i → F := .pi fun k => coef₃ z (m i) (k ·)

theorem binom₃_eq (k) : binom₃ z m k = pure₃ fun j => binom z m (k j) := rfl

theorem coef₁_apply (k p) : coef₁ z m k p = ∑ i ∈ range (k + 1), newton z m k i * p.eval (dot z (node m i)) := by simp [coef₁]

theorem coef₃_apply (k) :
    coef₃ z m k f = ∑ i ∈ Fintype.piFinset fun j => range (k j + 1), (∏ j, newton z m (k j) (i j)) * f.eval fun j => dot z (node m (i j)) := by simp [coef₃]

theorem coef₃_pure₃ (k p) : coef₃ z m k (pure₃ p) = ∏ j, coef₁ z m (k j) (p j) := by
  simp only [coef₃_apply, coef₁_apply, eval_pure₃, prod_univ_sum, prod_mul_distrib]

theorem truncateBinomials_apply : truncateBinomials z m d f = ∑ k : Fin 3 → Fin ⌈d⌉₊, coef₃ z m (k ·) f • binom₃ z m (k ·) := by simp [truncateBinomials]

theorem natDegree_binom_le (z : Fin 3 → F) (m k) : (binom z m k).natDegree ≤ k :=
  (Polynomial.natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ 1 fun _ _ => (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_sub_C_le _)).trans (by simp))

theorem binom₃_mem_below {k : Fin 3 → ℕ} (l : ∀ j, k j < d) : binom₃ z m k ∈ below F d :=
  pure₃_mem_below fun j => lt_of_le_of_lt (Nat.cast_le.2 (natDegree_binom_le ..)) (l j)

theorem truncateBinomials_mem_below : truncateBinomials z m d f ∈ below F d := by
  rw [truncateBinomials_apply]; exact sum_mem fun k _ => Submodule.smul_mem _ _ (binom₃_mem_below fun j => Nat.lt_ceil.1 (k j).2)

theorem poly_mem_below {m : σ → ℕ} {i} (x : Idx m w i → F) : poly z i x ∈ below F (w * unitDeg m i) :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (binom₃_mem_below fun j => Nat.lt_ceil.1 (k j).2)

theorem poly_polyInverse {m : σ → ℕ} {i} : poly z i (polyInverse z m w i f) = truncateBinomials z (m i) (w * unitDeg m i) f := by rw [truncateBinomials_apply]; rfl

section
variable {F' : Type} [NontriviallyNormedField F'] [NormedAlgebra ℚ_[ℓ] F'] (φ : F →ₐ[ℚ_[ℓ]] F')

theorem map_dot (x) : φ (dot z x) = dot (fun j => φ (z j)) x := by simp [dot_apply]

theorem map_binom (k) : (binom z m k).map (φ : F →+* F') = binom (fun j => φ (z j)) m k := by simp [binom, Polynomial.map_prod, map_dot]

theorem map_binom₃ (k) : (binom₃ z m k).map (φ : F →+* F') = binom₃ (fun j => φ (z j)) m k := by
  ext n; simp [binom₃_eq, MvPolynomial.coeff_map, coeff_pure₃, ← map_binom]

theorem map_coef₃ (k) : φ (coef₃ z m k f) = coef₃ (fun j => φ (z j)) m k (f.map (φ : F →+* F')) := by
  have (v : Fin 3 → F) : φ (f.eval v) = (f.map (φ : F →+* F')).eval fun j => φ (v j) := MvPolynomial.map_eval (φ : F →+* F') ..
  simp only [coef₃_apply, newton, map_sum, map_mul, map_prod, map_div₀, map_dot, this]

end

namespace HasBoundedDistortion
variable {B : ℝ} (h : HasBoundedDistortion z B)
include h

theorem dot_node_injective (m) : Function.Injective fun k => dot z (node m k) := h.injective.comp (node_injective m)

theorem prod_node_ne_zero (m k) : ∏ t ∈ range k, dot z (node m k - node m t) ≠ 0 :=
  prod_ne_zero_iff.2 fun t a => by rw [map_sub]; exact sub_ne_zero.2 ((h.dot_node_injective m).ne (mem_range.1 a).ne')

theorem coef₁_eq {p : Polynomial F} {k} (l : p.natDegree ≤ k) : coef₁ z m k p = (∏ t ∈ range k, dot z (node m k - node m t)) * p.coeff k := by
  have := Lagrange.coeff_eq_sum (s := range (k + 1)) (h.dot_node_injective m).injOn (P := p)
    ((Polynomial.degree_le_of_natDegree_le l).trans_lt (by rw [card_range]; exact_mod_cast k.lt_succ_self))
  rw [card_range, Nat.add_sub_cancel] at this
  rw [this, coef₁_apply, mul_sum]
  exact sum_congr rfl fun i _ => by simp only [newton, map_sub]; ring

theorem coef₁_binom (k k') : coef₁ z m k (binom z m k') = if k = k' then 1 else 0 := by
  obtain l | l := lt_or_ge k k'
  · rw [ite_eq_right l.ne, coef₁_apply]
    refine sum_eq_zero fun i a => ?_
    rw [binom, Polynomial.eval_prod, prod_eq_zero (range_mono l a) (by simp), mul_zero]
  rw [h.coef₁_eq ((natDegree_binom_le ..).trans l)]
  obtain rfl | l := l.eq_or_lt
  · have e := Polynomial.coeff_prod_of_natDegree_le (range k') _ 1 fun i _ =>
      (Polynomial.natDegree_C_mul_le (dot z (node m k' - node m i))⁻¹ _).trans (Polynomial.natDegree_X_sub_C_le (dot z (node m i)))
    rw [card_range, mul_one] at e
    rw [binom, e]
    simpa [-map_sub, Polynomial.coeff_C] using mul_inv_cancel₀ (h.prod_node_ne_zero m k')
  · simp [l.ne', Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_binom_le z m k').trans_lt l)]

theorem sum_coef₁ {p : Polynomial F} {d : ℕ} (l : p.degree < d) : ∑ k ∈ range d, coef₁ z m k p • binom z m k = p := by
  set q := ∑ k ∈ range d, coef₁ z m k p • binom z m k - p with e
  refine sub_eq_zero.1 (by_contra fun n : q ≠ 0 => ?_)
  have : q ∈ Polynomial.degreeLT F d := sub_mem (sum_mem fun k a => Submodule.smul_mem _ _ (Polynomial.mem_degreeLT.2
    ((Polynomial.degree_le_of_natDegree_le (natDegree_binom_le ..)).trans_lt (by simpa using a)))) (Polynomial.mem_degreeLT.2 l)
  have a := (Polynomial.natDegree_lt_iff_degree_lt n).2 (Polynomial.mem_degreeLT.1 this)
  have b (k) (l : k < d) : coef₁ z m k q = 0 := by simp [e, h.coef₁_binom, l]
  exact mul_ne_zero (h.prod_node_ne_zero m _) (Polynomial.leadingCoeff_ne_zero.2 n) ((h.coef₁_eq le_rfl).symm.trans (b _ a))

theorem coef₃_binom₃ (k k') : coef₃ z m k (binom₃ z m k') = if k = k' then 1 else 0 := by
  simp [binom₃_eq, coef₃_pure₃, h.coef₁_binom, prod_ite_zero, funext_iff]

theorem truncateBinomials_eq (b : f ∈ below F d) : truncateBinomials z m d f = f := by
  refine sub_eq_zero.1 (map_mem_of_below (N := ⊥) (truncateBinomials z m d - .id) b fun n l => sub_eq_zero.2 ?_)
  have e (j) := h.sum_coef₁ (m := m) (p := .X ^ n j) (d := ⌈d⌉₊) (by simpa using Nat.lt_ceil.2 (l j))
  conv_rhs => rw [LinearMap.id_apply, ← funext e]
  simp only [truncateBinomials_apply, coef₃_pure₃]
  simp only [pure₃, sum_range, map_sum, map_smul, Fintype.prod_sum, prod_smul, binom₃]

theorem coef₃_eq_zero (b : f ∈ below F d) {k : Fin 3 → ℕ} {j} (l : d ≤ k j) : coef₃ z m k f = 0 := by
  rw [← h.truncateBinomials_eq (m := m) b, truncateBinomials_apply, map_sum]
  refine sum_eq_zero fun n _ => ?_
  rw [map_smul, h.coef₃_binom₃, ite_eq_right, smul_zero]
  rintro rfl; exact l.not_gt (Nat.lt_ceil.1 (n j).2)

theorem polyInverse_poly {m : σ → ℕ} {i} (x : Idx m w i → F) : polyInverse z m w i (poly z i x) = x := by
  ext k
  have (n : Idx m w i) : ((fun j => (k j : ℕ)) = fun j => (n j : ℕ)) ↔ k = n := by simp [funext_iff, Fin.ext_iff]
  simp [polyInverse, poly, Fintype.linearCombination_apply, h.coef₃_binom₃, this]

theorem poly_polyInverse {m : σ → ℕ} {i} (b : f ∈ below F (w * unitDeg m i)) : poly z i (polyInverse z m w i f) = f := Coordinates.poly_polyInverse.trans (h.truncateBinomials_eq b)

end HasBoundedDistortion

end SteinbergRankThree.Coordinates
