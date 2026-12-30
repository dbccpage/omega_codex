import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.Minors

noncomputable section
namespace AutomorphicGLn.Family.Ground
open MvPolynomial ComplexConjugate
open Matrix (single unitaryGroup)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Pol (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

variable {n : ℕ} {Y κ : Mat n} {a b : Fin n}

def ev (g : Mat n) : Pol n →ₐ[ℂ] ℂ := aeval fun x => g x.1 x.2

@[simp] theorem ev_X (g : Mat n) (x) : ev g (X x) = g x.1 x.2 := aeval_X _ _

def lie : Mat n →ₗ[ℂ] Derivation ℂ (Pol n) (Pol n) where
  toFun Y := mkDerivation ℂ fun x => ∑ l, Y x.1 l • X (l, x.2)
  map_add' _ _ := derivation_ext fun x => by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := derivation_ext fun x => by simp [Finset.smul_sum, mul_smul]

theorem lie_X (Y : Mat n) (x) : lie Y (X x) = ∑ l, Y x.1 l • X (l, x.2) := mkDerivation_X _ _ _

theorem lie_lie (Y Z : Mat n) (p : Pol n) : lie Y (lie Z p) = lie Z (lie Y p) + lie (Z * Y - Y * Z) p := by
  have e (Y Z : Mat n) (x) : lie Y (lie Z (X x)) = lie (Z * Y) (X x) := by
    simp only [lie_X, map_sum, Derivation.map_smul, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm
  have : lie (Z * Y - Y * Z) = ⁅lie Y, lie Z⁆ := derivation_ext fun x => by simp [Derivation.commutator_apply, e]
  rw [this, Derivation.commutator_apply]; ring

theorem hasDerivAt_ev {γ : ℝ → Mat n} {t : ℝ} (h : ∀ i j, HasDerivAt (γ · i j) ((Y * γ t) i j) t) (p : Pol n) :
    HasDerivAt (fun s => ev (γ s) p) (ev (γ t) (lie Y p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p x hp =>
    simp only [map_mul, ev_X]
    refine (hp.fun_mul (h x.1 x.2)).congr_deriv ?_
    simp [lie_X, Matrix.mul_apply]; ring

theorem hasDerivAt_exp_smul_mul_apply (Y g : Mat n) (t : ℝ) (i j) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • Y) * g) i j) ((Y * (NormedSpace.exp (t • Y) * g)) i j) t := by
  let _ : NormedRing (Mat n) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Mat n) := Matrix.linftyOpNormedAlgebra
  rw [← Matrix.mul_assoc]
  exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_exp_smul_const' Y t).mul_const g)

theorem exp_smul_mem_unitaryGroup (h : star Y = -Y) (s : ℝ) : NormedSpace.exp (s • Y) ∈ unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    ← Matrix.star_eq_conjTranspose, star_smul, h, star_trivial, smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (s • Y)).neg_right]
  simp

theorem exists_ev_le (p : Pol n) : ∃ C ≥ 0, ∀ κ ∈ unitaryGroup (Fin n) ℂ, ‖ev κ p‖ ≤ C := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨A, h0, hA⟩ := hp; obtain ⟨B, h1, hB⟩ := hq
    exact ⟨A + B, by positivity, fun κ h => by rw [map_add]; exact norm_add_le_of_le (hA κ h) (hB κ h)⟩
  | mul_X p x hp =>
    obtain ⟨A, h0, hA⟩ := hp
    exact ⟨A * 1, by positivity, fun κ h => by
      rw [map_mul, ev_X]; exact norm_mul_le_of_le (hA κ h) (entry_norm_bound_of_unitary h _ _)⟩

def topPol (n : ℕ) : Pol n := top (.of fun i j => X (i, j))

@[simp] theorem ev_topPol (g : Mat n) : ev g (topPol n) = top g :=
  (map_top (ev g).toRingHom _).trans (by congr 1; ext; simp)

theorem lie_topPol (h : a ≤ b) : lie (single a b 1) (topPol n) = (if a = b then 2 * (a.1 + 1 : ℂ) else 0) • topPol n := by
  refine MvPolynomial.funext fun x => ?_
  let g : Mat n := .of fun i j => x (i, j)
  change ev g _ = ev g _
  have h1 := hasDerivAt_ev (Y := single a b 1) (γ := fun s => (1 + (s : ℂ) • single a b 1) * g) (t := 0) (fun i j => by
    simp only [add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ((single a b (1 : ℂ) * g) i j))) (topPol n)
  have e (s : ℂ) : top ((1 + s • single a b 1) * g) = (1 + s * if a = b then 1 else 0) ^ (2 * (a.1 + 1)) * top g := by
    rw [top_upper_mul (Matrix.blockTriangular_one.add (by simpa using Matrix.blockTriangular_single (b := id) h s)),
      Finset.prod_eq_single a (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp [Matrix.single_apply, eq_comm]
  simp only [ev_topPol, e] at h1
  have h2 := h1.unique (((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const _).const_add 1).fun_pow _).mul_const _)
  split_ifs at h2 ⊢ <;> simpa using h2

theorem taylor_topPol (h : star Y = -Y) : ∃ C ≥ 0, ∀ κ ∈ unitaryGroup (Fin n) ℂ, ∀ s : ℝ, 0 ≤ s →
    ‖top κ + s * ev κ (lie Y (topPol n))‖ ≤ 1 + C * s ^ 2 := by
  obtain ⟨C, h0, hC⟩ := exists_ev_le (lie Y (lie Y (topPol n)))
  refine ⟨C, h0, fun κ hκ s hs => ?_⟩
  have d (p t) := hasDerivAt_ev (hasDerivAt_exp_smul_mul_apply Y κ t) p
  have u (t) := mul_mem (exp_smul_mem_unitaryGroup h t) hκ
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (fun t _ => (d (lie Y (topPol n)) t).hasDerivWithinAt) fun t _ => hC _ (u t)
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s) (C := C * s)
    (fun t _ => ((d (topPol n) t).fun_sub ((hasDerivAt_id t).ofReal_comp.mul_const (ev κ (lie Y (topPol n))))).hasDerivWithinAt)
    (fun t ht => le_trans (by simpa using h1 t ⟨ht.1, ht.2.le⟩) (mul_le_mul_of_nonneg_left ht.2.le h0)) s ⟨hs, le_rfl⟩
  convert norm_sub_le_of_le (norm_top_le (u s)) h2 using 2
  · simp; ring
  · ring

theorem exists_root_le (h : a ≠ b) : ∃ C ≥ 0, ∀ κ ∈ unitaryGroup (Fin n) ℂ, ∀ s : ℝ, 0 ≤ s →
    s * ‖ev κ (lie (single a b 1) (topPol n))‖ ≤ 2 * (1 - ‖top κ‖) + C * s ^ 2 := by
  rcases h.lt_or_gt with lt | lt
  · exact ⟨0, le_rfl, fun κ hκ s _ => by simpa [lie_topPol lt.le, h] using norm_top_le hκ⟩
  have key (z : ℂ) := taylor_topPol (Y := z • single a b 1 - conj z • single b a 1) (by simp [Matrix.star_eq_conjTranspose])
  simp only [map_sub, map_smul, Derivation.sub_apply, Derivation.smul_apply, lie_topPol lt.le, h.symm, ite_false, zero_smul,
    smul_zero, sub_zero, smul_eq_mul] at key
  choose C h0 hC using key
  refine ⟨C 1 + C (-1) + C .I + C (-.I), by linarith [h0 1, h0 (-1), h0 .I, h0 (-.I)], fun κ hκ s hs => ?_⟩
  obtain ⟨u, h1, hu⟩ := Complex.exists_norm_eq_mul_self (top κ)
  set ξ := u * ev κ (lie (single a b 1) (topPol n)) with hξ
  have k (z : ℂ) : s * (z * ξ).re ≤ 1 - ‖top κ‖ + C z * s ^ 2 ∧ 0 ≤ C z * s ^ 2 := by
    have := (Complex.re_le_norm _).trans (norm_mul_le_of_le h1.le (hC z κ hκ s hs))
    rw [mul_add, ← hu, mul_left_comm, mul_left_comm u, ← hξ, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at this
    exact ⟨by linarith, mul_nonneg (h0 z) (sq_nonneg s)⟩
  have k1 := k 1; have k2 := k (-1); have k3 := k .I; have k4 := k (-.I)
  simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re] at k1 k2 k3 k4
  rw [show ‖ev κ (lie (single a b 1) (topPol n))‖ = ‖ξ‖ by simp [hξ, h1]]
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im ξ) hs).trans ?_
  rcases abs_choice ξ.re with e | e <;> rcases abs_choice ξ.im with e' | e' <;> rw [e, e'] <;>
    linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]

def eps (m : ℕ+) : ℂ := ((√(m : ℕ))⁻¹ : ℝ)

theorem eps_sq (m : ℕ+) : eps m ^ 2 * (m : ℕ) = 1 := by
  rw [eps]; norm_cast; simp

theorem norm_eps_sq (m : ℕ+) : ‖eps m‖ ^ 2 * (m : ℕ) = 1 := by simpa using congrArg norm (eps_sq m)

theorem one_le_cast (m : ℕ+) : (1 : ℝ) ≤ (m : ℕ) := by exact_mod_cast m.pos

theorem norm_eps_le (m : ℕ+) : ‖eps m‖ ≤ 1 := by
  refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  nlinarith [norm_eps_sq m, one_le_cast m, sq_nonneg ‖eps m‖]

inductive Mild : (ℕ+ → Pol n) → Prop
  | base (a : ℕ) : Mild fun m => topPol n ^ ((m : ℕ) - a)
  | add {p q} : Mild p → Mild q → Mild fun m => p m + q m
  | smul {p} (c : ℕ+ → ℂ) : (∀ m, ‖c m‖ ≤ 1) → Mild p → Mild fun m => c m • p m
  | mul {p} (P : Pol n) : Mild p → Mild fun m => P * p m
  | root {p} {a b : Fin n} : a ≠ b → Mild p → Mild fun m => (eps m * (m : ℕ)) • (lie (single a b 1) (topPol n) * p m)

variable {p : ℕ+ → Pol n}

theorem Mild.decay (h : Mild p) (r : ℕ) : ∃ C ≥ 0, ∀ m : ℕ+, ∀ κ ∈ unitaryGroup (Fin n) ℂ,
    ‖ev κ (p m)‖ * (1 + (m : ℕ) * (1 - ‖top κ‖)) ^ r ≤ C := by
  have nn {κ : Mat n} (h : κ ∈ unitaryGroup (Fin n) ℂ) := sub_nonneg.2 (norm_top_le h)
  induction h generalizing r with
  | base a =>
    refine ⟨r.factorial * Real.exp (a + 1), by positivity, fun m κ hκ => ?_⟩
    have h0 := nn hκ
    have h1 : ‖top κ‖ ≤ Real.exp (‖top κ‖ - 1) := by linarith [Real.add_one_le_exp (‖top κ‖ - 1)]
    have h2 := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (1 + (m : ℕ) * (1 - ‖top κ‖)) (by positivity) r)
    have h3 : ((m : ℕ) : ℝ) ≤ ((m : ℕ) - a : ℕ) + a := by exact_mod_cast le_tsub_add
    simp only [map_pow, ev_topPol, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) h2 (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
    gcongr _ * Real.exp ?_
    nlinarith [norm_nonneg (top κ), a.cast_nonneg (α := ℝ)]
  | add _ _ hp hq =>
    obtain ⟨A, h0, hA⟩ := hp r; obtain ⟨B, h1, hB⟩ := hq r
    refine ⟨A + B, by positivity, fun m κ hκ => le_trans ?_ (add_le_add (hA m κ hκ) (hB m κ hκ))⟩
    have := nn hκ
    rw [← add_mul, map_add]; gcongr; exact norm_add_le _ _
  | smul c hc _ hp =>
    obtain ⟨A, h0, hA⟩ := hp r
    refine ⟨1 * A, by positivity, fun m κ hκ => ?_⟩
    have := nn hκ
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul (hc m) (hA m κ hκ) (by positivity) zero_le_one
  | mul P _ hp =>
    obtain ⟨A, h0, hA⟩ := hp r; obtain ⟨B, h1, hB⟩ := exists_ev_le P
    refine ⟨B * A, by positivity, fun m κ hκ => ?_⟩
    have := nn hκ
    rw [map_mul, norm_mul, mul_assoc]
    exact mul_le_mul (hB κ hκ) (hA m κ hκ) (by positivity) h1
  | @root p a b ne _ hp =>
    obtain ⟨A, h0, hA⟩ := hp (r + 1); obtain ⟨B, h1, hB⟩ := exists_root_le ne
    refine ⟨(2 + B) * A, by positivity, fun m κ hκ => ?_⟩
    have := nn hκ
    have h2 : ‖eps m‖ * (m : ℕ) * ‖ev κ (lie (single a b 1) (topPol n))‖ ≤ (2 + B) * (1 + (m : ℕ) * (1 - ‖top κ‖)) := by
      have h3 := mul_le_mul_of_nonneg_right (hB κ hκ _ (norm_nonneg (eps m))) (Nat.cast_nonneg (m : ℕ))
      rw [add_mul, mul_assoc B, norm_eps_sq] at h3
      have : 0 ≤ B * ((m : ℕ) * (1 - ‖top κ‖)) := by positivity
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA m κ hκ) (by positivity))
    simp only [map_smul, map_mul, norm_smul, norm_mul, Complex.norm_natCast, pow_succ]
    have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ ‖ev κ (p m)‖ * (1 + (m : ℕ) * (1 - ‖top κ‖)) ^ r by positivity)
    linarith

theorem Mild.bounded (h : Mild p) : ∃ C, ∀ m, ∀ κ ∈ unitaryGroup (Fin n) ℂ, ‖ev κ (p m)‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := h.decay 0
  exact ⟨C, by simpa using hC⟩

theorem Mild.deriv (h : Mild p) (L : Derivation ℂ (Pol n) (Pol n)) {e : ℕ+ → ℂ} (h1 : ∀ m, ‖e m‖ ≤ 1)
    (h2 : ∀ m, ‖e m * (eps m * (m : ℕ))‖ ≤ 1)
    (hL : ∀ p, Mild p → Mild fun m => (e m * (m : ℕ)) • (L (topPol n) * p m)) : Mild fun m => e m • L (p m) := by
  induction h with
  | base a =>
    convert (hL _ (.base (a + 1))).smul (fun m => ((m : ℕ) - a : ℕ) / (m : ℕ)) fun m => ?_ using 2 with m
    · rw [smul_smul, mul_left_comm, div_mul_cancel₀ _ (by simp), mul_smul, Derivation.leibniz_pow, Nat.cast_smul_eq_nsmul,
        smul_eq_mul, mul_comm, Nat.sub_sub]
    · rw [norm_div]; exact div_le_one_of_le₀ (by simp) (norm_nonneg _)
  | add _ _ hp hq => simpa only [map_add, smul_add] using hp.add hq
  | smul c hc _ hp => simpa only [Derivation.map_smul, smul_comm (e _)] using hp.smul c hc
  | mul P h hp =>
    convert (hp.mul P).add ((h.mul (L P)).smul e h1) using 2
    simp only [Derivation.leibniz, smul_eq_mul, smul_eq_C_mul]; ring
  | @root p a b ne h hp =>
    convert (hp.root ne).add ((h.mul (L (lie (single a b 1) (topPol n)))).smul _ h2) using 2
    simp only [Derivation.map_smul, Derivation.leibniz, smul_eq_mul]
    simp only [smul_eq_C_mul, map_mul]; ring

theorem Mild.lie_root (h : Mild p) (ne : a ≠ b) : Mild fun m => eps m • lie (single a b 1) (p m) :=
  h.deriv _ norm_eps_le (fun m => by rw [← mul_assoc, ← sq, eps_sq, norm_one]) fun _ h => h.root ne

theorem Mild.lie (h : Mild p) (Y : Mat n) : Mild fun m => eps m ^ 2 • lie Y (p m) :=
  h.deriv _ (fun m => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_eps_le m))
    (fun m => by rw [mul_left_comm, eps_sq, mul_one]; exact norm_eps_le m)
    fun _ h => by simpa only [eps_sq, one_smul] using h.mul _

end AutomorphicGLn.Family.Ground
