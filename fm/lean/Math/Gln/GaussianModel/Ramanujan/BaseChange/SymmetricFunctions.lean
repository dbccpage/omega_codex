import Gln.GaussianModel.Ramanujan.BaseChange.HeckePolynomials

noncomputable section
namespace RamanujanBound.Change
open MvPolynomial hiding esymm
variable {n d j : ℕ} {h h' : Hecke n} {α : Fin n → ℂ}

theorem degree_induction {Q : ℕ → Hecke n → Prop} (const : ∀ r, Q 0 (C r)) (zero : ∀ d, Q d 0) (var : ∀ j : Fin n, Q (j + 1) (X j))
    (add : ∀ d h h', Q d h → Q d h' → Q d (h + h')) (mul : ∀ d e h h', Q d h → Q e h' → Q (d + e) (h * h')) (e : HasDegree d h) : Q d h := by
  induction e using IsWeightedHomogeneous.induction_on with
  | zero => exact zero d
  | add _ _ _ _ p q => exact add _ _ _ p q
  | monomial s r e =>
    subst e
    induction s using Finsupp.induction with
    | zero => simpa using const r
    | single_add j k s _ _ ih =>
      rw [map_add, monomial_single_add, Finsupp.weight_single]
      exact mul _ _ _ _ (k.rec (by simpa using const 1) fun k ih => by rw [succ_nsmul]; exact mul _ _ _ _ ih (var j)) ih

theorem degree_map {τ : Type} {w : τ → ℕ} (f : Hecke n →+* MvPolynomial τ ℂ) {c : ℕ} (const : ∀ r, ∃ s, f (C r) = C s)
    (var : ∀ j, IsWeightedHomogeneous w (f (X j)) (c * (j + 1))) : HasDegree d h → IsWeightedHomogeneous w (f h) (c * d) :=
  degree_induction (Q := fun d h => IsWeightedHomogeneous w (f h) (c * d))
    (fun r => let ⟨_, e⟩ := const r; e ▸ isWeightedHomogeneous_C ..) (fun _ => by simp [isWeightedHomogeneous_zero]) var
    (fun _ _ _ p q => by simpa using p.add q) fun _ _ _ _ p q => by simpa [mul_add] using p.mul q

theorem degree_square : HasDegree d h → HasDegree (2 * d) (square h) :=
  degree_map square.toRingHom (fun r => ⟨r, by simp⟩) fun j => by
    change HasDegree _ (square _)
    rw [square, aeval_X]
    refine .sum _ _ _ fun i m => .C_mul ?_ _
    convert degree_gen.mul degree_gen using 1
    simp at m; omega

theorem value_X (j : Fin n) : value α (X j) = esym α (j + 1) := aeval_X ..

theorem esym_scale (z : ℂ) : esym (z • α) j = z ^ j * esym α j := by
  rw [esym, esym, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s m => by simp [Finset.prod_mul_distrib, (Finset.mem_powersetCard.1 m).2]

theorem esym_last : esym α n = ∏ i, α i := by simpa [heckeValue] using heckeValue_top (q := 1) (α := α)

theorem value_smul (e : HasDegree d h) (z : ℂ) : value (z • α) h = z ^ d * value α h :=
  degree_induction (Q := fun d h => value (z • α) h = z ^ d * value α h) (by simp) (by simp) (by simp [value_X, esym_scale])
    (fun _ _ _ p q => by simp [p, q, mul_add]) (fun _ _ _ _ p q => by simp only [map_mul, p, q]; ring) e

open Polynomial in
theorem coeff_euler (α : Fin n → ℂ) (j) : (∏ i, (1 + .X * .C (α i)) : ℂ[X]).coeff j = esym α j := by
  have : (∏ i, (1 + .X * .C (α i)) : ℂ[X]) = ∑ j ∈ .range (n + 1), Polynomial.monomial j (esym α j) := Polynomial.funext fun x => by
    simp only [Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      eval_one, Polynomial.eval_monomial, ← sum_esym, mul_comm (esym α _)]
  simp only [this, finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', ite_eq_left_iff]
  intro l
  rw [esym, Finset.powersetCard_eq_empty.2 (by simpa using l), Finset.sum_empty]

theorem value_square : value α (square h) = value (fun i => α i ^ 2) h := by
  refine congr($(algHom_ext (f := (value α).comp square) (g := value fun i => α i ^ 2) fun j => ?_) h)
  have : (∏ i, (1 + .X * .C (((-1 : ℂ) • α) i)) : Polynomial ℂ) * ∏ i, (1 + .X * .C (α i)) =
      Polynomial.expand ℂ 2 (∏ i, (1 + .X * .C (((-1 : ℂ) • fun i => α i ^ 2) i))) := by
    rw [← Finset.prod_mul_distrib, map_prod]
    exact Finset.prod_congr rfl fun i _ => by simp; ring
  have := congr((-1) ^ (j.1 + 1) * ($this).coeff (2 * (j.1 + 1)))
  simp only [Polynomial.coeff_expand_mul' two_pos, Polynomial.coeff_mul, coeff_euler, esym_scale,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at this
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at this
  rw [value_X, ← this, AlgHom.comp_apply, square, aeval_X, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

theorem Small.square (s : Small d h) : Small (2 * d) (square h) := 
  ⟨degree_square s.1, fun α u => by rw [value_square]; exact s.2 _ (by simp [u])⟩

theorem value_eq_eval : value α h = eval α (aeval (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ (j + 1)) h) := by
  induction h using MvPolynomial.induction_on <;> simp_all [value_X, esym, MvPolynomial.esymm]

theorem eq_of_value (e : ∀ α, value α h = value α h') : h = h' :=
  (esymmAlgHom_fin_bijective ℂ n).1 <| Subtype.ext <| MvPolynomial.funext fun α => by simp only [esymmAlgHom_apply, ← value_eq_eval, e]

theorem exists_value {P : MvPolynomial (Fin n) ℂ} (s : P.IsSymmetric) (e : P.IsHomogeneous d) :
    ∃ h : Hecke n, HasDegree d h ∧ ∀ α, value α h = eval α P := by
  let A : Hecke n →ₐ[ℂ] _ := aeval fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ (j + 1)
  have deg {d h} : HasDegree d h → (A h).IsHomogeneous (1 * d) := degree_map A.toRingHom (fun r => ⟨r, by simp⟩) fun j => by
    change IsHomogeneous (aeval _ _) _
    rw [aeval_X]
    refine .sum _ _ _ fun s m => ?_
    simpa [(Finset.mem_powersetCard.1 m).2] using IsHomogeneous.prod s X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i
  have key (h : Hecke n) : A (weightedHomogeneousComponent (fun j : Fin n => j.1 + 1) d h) = homogeneousComponent d (A h) := by
    induction h using induction_on' with
    | add _ _ p q => simp only [map_add, p, q]
    | monomial s r =>
      have m := isWeightedHomogeneous_monomial (fun j : Fin n => j.1 + 1) s r rfl
      rw [weightedHomogeneousComponent_of_mem m, homogeneousComponent_of_mem (deg m), one_mul, apply_ite A, map_zero]
  obtain ⟨h, f⟩ := (esymmAlgHom_fin_bijective ℂ n).2 ⟨P, s⟩
  refine ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous d h, fun α => ?_⟩
  rw [value_eq_eval, key, show A h = P from (esymmAlgHom_apply h).symm.trans congr($f.1), homogeneousComponent_of_mem e, if_pos rfl]

theorem tempered_of_small (u : ‖∏ i, α i‖ = 1) (s : ∀ m h, Small (n * m) h → ‖value α h‖ ≤ 1) (i) : ‖α i‖ = 1 := by
  have bound (k j) : ‖esym (α ^ (n * k)) j‖ ≤ 2 ^ n := by
    obtain ⟨h, d, e⟩ := exists_value (P := expand (n * k) (MvPolynomial.esymm (Fin n) ℂ j)) (d := n * (k * j))
      (fun σ => by rw [rename_expand, esymm_isSymmetric]) (by
        rw [MvPolynomial.esymm, map_sum]
        refine .sum _ _ _ fun s m => ?_
        simpa [(Finset.mem_powersetCard.1 m).2, mul_comm j, mul_assoc] using
          IsHomogeneous.prod s _ (fun _ => n * k) fun i _ => isHomogeneous_X_pow (R := ℂ) i _)
    replace e (α) : value α (C (2 ^ n)⁻¹ * h) = (2 ^ n)⁻¹ * esym (α ^ (n * k)) j := by
      rw [map_mul, e, algHom_C]; simp [esym, MvPolynomial.esymm]
    simpa [e, -map_mul, inv_mul_le_iff₀] using s _ _ ⟨d.C_mul (2 ^ n)⁻¹, fun β u => by
      have : ‖esym (β ^ (n * k)) j‖ ≤ 2 ^ n := (norm_sum_le ..).trans (by simpa [u] using mod_cast n.choose_le_two_pow j)
      simpa [e, -map_mul, inv_mul_le_iff₀]⟩
  have le (i) : ‖α i‖ ≤ 1 := not_lt.1 fun l => by
    obtain ⟨k, big⟩ := pow_unbounded_of_one_lt (n * 2 ^ n : ℝ) (one_lt_pow₀ l i.pos.ne')
    have one : 1 ≤ ‖α i‖ ^ (n * k) := one_le_pow₀ l.le
    have z := (sum_esym (α ^ (n * k)) (-(α i ^ (n * k))⁻¹)).trans (Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp [norm_pos_iff.1 (one_pos.trans l)]))
    rw [Finset.sum_range_succ', show esym (α ^ (n * k)) 0 = 1 by simp [esym], add_eq_zero_iff_eq_neg] at z
    have := congr(‖$z‖).ge.trans <| norm_sum_le_of_le _ (n := fun _ => (‖α i‖ ^ (n * k))⁻¹ * 2 ^ n) fun j _ => norm_mul_le_of_le
      (by simpa using pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ one) j.succ_ne_zero) (bound ..)
    rw [← Finset.mul_sum, le_inv_mul_iff₀ (by linarith), pow_mul] at this
    exact big.not_ge (by simpa using this)
  refine (le i).antisymm ?_
  rw [← u, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (by simp) fun j _ => le j)

def adjoint : Hecke n →+* Hecke n := eval₂Hom (C.comp (starRingEnd ℂ)) fun j => gen n (n - (j.1 + 1)) * gen n n ^ j.1

theorem adjoint_X (j : Fin n) : adjoint (X j) = gen n (n - (j.1 + 1)) * gen n n ^ j.1 := eval₂_X ..

@[simp] theorem adjoint_C (r : ℂ) : adjoint (C r : Hecke n) = C (star r) := eval₂_C ..

theorem degree_adjoint : HasDegree d h → HasDegree ((n - 1) * d) (adjoint h) := degree_map _ (fun _ => ⟨_, adjoint_C _⟩) fun j => by
  rw [adjoint_X]
  convert degree_gen.mul (degree_gen.pow j) using 1
  zify [show 1 ≤ n from j.pos, show j.1 + 1 ≤ n from j.2, smul_eq_mul]; ring

theorem value_adjoint (e : HasDegree d h) (ne : ∀ i, α i ≠ 0) : value α (adjoint h) = (∏ i, α i) ^ d * star (value (star α⁻¹) h) := by
  refine degree_induction (Q := fun d h => value α (adjoint h) = (∏ i, α i) ^ d * star (value (star α⁻¹) h)) (by simp) (by simp) (fun j => ?_)
    (fun _ _ _ p q => by simp [p, q, mul_add]) (fun _ _ _ _ p q => by simp only [map_mul, p, q, star_mul]; ring) e
  have := heckeValue_inv (q := 1) ne (Nat.add_sub_of_le j.2)
  simp only [heckeValue, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_pow, one_mul] at this
  rw [adjoint_X, map_mul, map_pow, value_gen, value_gen, ← this, esym_last, value_X,
    show star (esym (star α⁻¹) (j + 1)) = esym α⁻¹ (j + 1) by simp [esym]]
  simp only [Nat.succ_eq_add_one]; ring

theorem Small.adjoint (s : Small d h) : Small ((n - 1) * d) (adjoint h) := ⟨degree_adjoint s.1, fun α u => by
  rw [value_adjoint s.1 fun i => norm_ne_zero_iff.1 (by simp [u])]
  simpa [u] using s.2 (star α⁻¹) (by simp [u])⟩

theorem adjoint_square : adjoint (square h) = square (adjoint h) := by
  refine congr($(ringHom_ext (f := adjoint.comp square.toRingHom) (g := square.toRingHom.comp adjoint) (by simp) fun j => ?_) h)
  refine mul_left_cancel₀ (a := gen n n) (fun z => by simpa [esym_last] using congr(value 1 $z)) (eq_of_value fun α => ?_)
  change value α (_ * adjoint (square _)) = value α (_ * square (adjoint _))
  simp only [map_mul, value_gen, esym_last, mul_eq_mul_left_iff, or_iff_not_imp_right, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists]
  intro ne
  have d : HasDegree _ (X j) := isWeightedHomogeneous_X ℂ _ j
  rw [value_adjoint (degree_square d) ne, value_square, value_square, value_adjoint d (by simpa), pow_mul, Finset.prod_pow]
  congr 4; ext; simp

end RamanujanBound.Change
