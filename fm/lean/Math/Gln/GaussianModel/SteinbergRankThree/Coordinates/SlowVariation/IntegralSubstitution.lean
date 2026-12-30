import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.RationalSubstitution
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Binomials
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Lagrange

noncomputable section

namespace SteinbergRankThree.Coordinates
open Half MvPolynomial Real

theorem gauss_aeval_X_le {F : Type} [NontriviallyNormedField F] {p : Polynomial F} {r c : ℝ} (n : 0 ≤ r) (h : ∀ n, ‖p.coeff n‖ * r ^ n ≤ c)
    (j) : gauss (fun _ => r) (p.aeval (X j : Pol F)) ≤ c := by
  refine (gauss_le_iff fun _ => n).2 fun α => ?_
  simp only [Polynomial.aeval_eq_sum_range, coeff_sum, coeff_smul, coeff_X_pow]
  have : 0 ≤ c := (h 0).trans' (by positivity)
  obtain ⟨k, rfl⟩ | e := em (∃ k, Finsupp.single j k = α)
  · simp only [(Finsupp.single_injective j).eq_iff, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.prod_pow_eq_pow_sum]
    split_ifs <;> simp [*]
  · simpa [not_exists.1 e]

variable [Datum] {z z' : Fin 3 → Cl} {B : ℝ} {m : ℕ}

theorem drift_eq (z e m) : drift z e m = ∑ i, e i • lagrangeInterpolant z m i := by
  simp only [drift, lagrangeInterpolant, lagrange, Lagrange.interpolate_apply, Finset.smul_sum, Polynomial.C_mul', add_zero]
  rw [Finset.sum_comm]
  simp only [dot_apply e, Finset.sum_smul, smul_assoc, smul_comm (e _)]

def Close (B : ℝ) (z z' : Fin 3 → Cl) : Prop := ∀ m, ∀ a ∈ matricesWithRowsInSubgroup m, ∀ ζ ζ' : Fin 3 → Cl, (∀ j, ‖ζ' j‖ ≤ B) → (∀ j, ‖ζ' j - ζ j‖ ≤ 1) →
  ∀ f, gauss 1 (recentre (site z a + ζ) (site z' a + ζ') (subst z z' m) f) ≤ gauss 1 f

theorem exists_close (b : 1 ≤ B) : ∃ δ > 0, ∀ z z', HasBoundedDistortion z' B → (∀ i, ‖z i - z' i‖ ≤ δ) → Close B z z' := by
  have p : 0 ≤ B := by positivity
  obtain ⟨c, o, h⟩ := exists_lagrangeInterpolant_le B p
  refine ⟨c⁻¹, by positivity, fun z z' d n m a ha ζ ζ' k l f => ?_⟩
  rw [aeval_unique (recentre ..)]
  refine gauss_aeval_le (fun j => ?_) f
  have : recentre (site z a + ζ) (site z' a + ζ') (subst z z' m) (X j) = X j + C (ζ' j - ζ j) + ∑ i, (z i - z' i) •
      shifted ζ' (((lagrangeInterpolant z' m i).taylor (dot z' (a j)) - .C (algebraMap _ Cl (a j i))).aeval (X j : Pol Cl)) := by
    simp only [map_sub, ← site_apply, ← shifted_aeval, shifted_shifted, Polynomial.aeval_C, algebraMap_eq, shifted_C, add_comm ζ']
    simp [recentre, subst, drift_eq, Fin.sum_univ_three, site_apply, dot_apply, Algebra.smul_def]
    ring
  have s {f g : Pol Cl} (a : gauss 1 f ≤ 1) (b : gauss 1 g ≤ 1) : gauss 1 (f + g) ≤ 1 := (gauss_add_le ..).trans (max_le a b)
  rw [Function.comp_apply, this]
  refine s (s ?_ (by rw [gauss_C]; exact l j)) (Finset.sum_induction _ (gauss 1 · ≤ 1) (fun _ _ => s) ?_ fun i _ => ?_)
  · exact (gauss_le_iff zero_le_one).2 fun α => by rw [coeff_X]; split_ifs <;> simp
  · simp [gauss_le_iff zero_le_one]
  · grw [gauss_smul, gauss_mono (ρ' := fun _ => B) zero_le_one fun _ => b, gauss_shifted k, gauss_aeval_X_le p (h Cl z' d m _ (ha j) i), n]
    exact inv_mul_le_one

namespace Close

theorem size_le (h : Close B z z') (b : 0 ≤ B) (f) : size z' m 1 (subst z z' m f) ≤ size z m 1 f :=
  size_le_iff_gauss.2 fun a k => le_trans
    (by simpa [recentre_shifted] using h m a k 0 0 (by simpa) (by simp) (shifted (site z a) f)) (gauss_le_size k)

theorem size_approxInvSubst_le (h : Close B z z') (k : Close B z' z) (b : 0 ≤ B) (n f) : size z m 1 (approxInvSubst z z' m n f) ≤ size z' m 1 f := by
  rw [approxInvSubst, Module.End.mul_apply, LinearMap.sum_apply]
  refine size_sum_le size_nonneg fun i l => ?_
  clear l
  induction i with
  | zero => exact k.size_le b f
  | succ i l => rw [pow_succ']; exact (size_sub_le.trans (max_le le_rfl ((k.size_le b _).trans (h.size_le b _)))).trans l

end Close

theorem exists_binom₃_le (b : 0 ≤ B) : ∃ c ≥ 0, ∀ z : Fin 3 → Cl, HasBoundedDistortion z B → ∀ m d : ℕ, ∀ k ∈ cube (d * ℓ ^ (3 * m)),
    size z m (fun _ => B) (binom₃ z m k) ≤ exp (c * (m + d)) ∧ ∀ f, ‖coef₃ z m k f‖ ≤ exp (c * (m + d)) * size z m 1 f := by
  refine ⟨3 * slack B * (ℓ ^ 3 + 3) + 3 * (B * B) ^ 3, by positivity, fun z h m d k l => ?_⟩
  rw [mem_cube] at l
  have o : (1 : ℝ) ≤ d * ℓ ^ (3 * m) := mod_cast (l 0).pos
  replace l (j) : (k j : ℝ) ≤ d * ℓ ^ (3 * m) := mod_cast (l j).le
  have e : (d * ℓ ^ (3 * m) + 2 : ℝ) ^ (3 * slack B) ≤ exp (3 * slack B * (ℓ ^ 3 + 3) * (m + d)) := by
    have x (t : ℝ) : t ≤ exp t := by linarith [add_one_le_exp t]
    rw [mul_assoc, show (3 * slack B : ℝ) = (3 * slack B : ℕ) by simp, exp_nat_mul]
    gcongr
    calc _ ≤ (3 * d : ℝ) * (ℓ ^ 3) ^ m := by rw [← pow_mul]; linarith
      _ ≤ exp (3 * d) * exp (ℓ ^ 3) ^ m := by gcongr <;> apply x
      _ ≤ _ := by rw [← exp_nat_mul, ← exp_add, exp_le_exp]; linarith [(by positivity : (0 : ℝ) ≤ ℓ ^ 3 * d + 3 * m)]
  rw [add_mul, exp_add]
  refine ⟨(h.size_binom₃_le (fun _ => b) k).trans ?_, fun f => (h.norm_coef₃_le_size l f).trans ?_⟩
  · have q (j) : (k j / ℓ ^ (3 * m) : ℝ) ≤ m + d := (div_le_of_le_mul₀ (by positivity) (by positivity) (l j)).trans (by simp)
    gcongr ?_ * exp ?_
    · grw [← e, pow_mul', ← Fin.prod_const 3]; gcongr; apply l
    · refine (Finset.sum_le_sum fun j _ => mul_le_mul (q j) (h.potential_le b) (potential_nonneg ..) (by positivity)).trans_eq ?_
      simp; ring
  · exact mul_le_mul (e.trans (le_mul_of_one_le_right (exp_nonneg _) (one_le_exp (by positivity)))) (size_mono le_rfl zero_le_one) size_nonneg
      (by positivity)

theorem norm_coeff_le_gauss_one (f : Pol Cl) (α) : ‖f.coeff α‖ ≤ gauss 1 f := by simpa using (gauss_le_iff (f := f) zero_le_one).1 le_rfl α

theorem norm_jetsAt_le (b : 1 ≤ B) {ζ : Fin 3 → Cl} (h : ∀ j, ‖ζ j‖ ≤ B) {a} (l : a ∈ matricesWithRowsInSubgroup m) (α k) :
    ‖jetsAt z ζ m a α k‖ ≤ size z m (fun _ => B) (binom₃ z m k) := by
  grw [jetsAt, Matrix.of_apply, norm_coeff_le_gauss_one, gauss_mono (ρ' := fun _ => B) zero_le_one fun _ => b, add_comm, ← shifted_shifted,
    gauss_shifted h, gauss_le_size l]

end SteinbergRankThree.Coordinates
