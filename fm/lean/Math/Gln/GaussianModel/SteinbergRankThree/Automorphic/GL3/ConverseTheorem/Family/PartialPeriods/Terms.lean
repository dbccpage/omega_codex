import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.Splitting
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.HeckePolynomialSize
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean

noncomputable section
namespace AutomorphicGLn.Family.Orthogonal
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse MvPolynomial Finset Real

variable {k : Type} [Field k] [NumberField k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle} {b : Poly k}
  {a a' : Power k →₀ ℕ} {y y' t A : ℝ} {W : G k n → ℂ}

theorem factor_pow (x : Power k) : factor m x.1 ^ (x.2 : ℕ) = exp ((m - 1) / 2 * deg x) := by
  rw [factor, ← Complex.ofReal_pow, ← exp_log (placeNorm_pos₈ x.1), ← exp_half, ← exp_nat_mul, ← exp_sub, ← exp_nat_mul, deg_eq]
  congr 2; ring

theorem norm_coeff_parts (b : Poly k) (a a') :
    ‖((parts m b).coeff a).coeff a'‖ ≤ ‖b.coeff (a + a')‖ * exp ((m + 1) * monomialDegree (a + a')) := by
  refine norm_coeff_coprod b a a' fun x => ?_
  have d := deg_pos x
  have h₁ : 1 ≤ exp (m * deg x) := one_le_exp (by positivity)
  have h₂ : exp ((m - 1) / 2 * deg x) ≤ exp (m * deg x) := by gcongr; linarith [m.cast_nonneg (α := ℝ)]
  have h₃ : 2 ≤ exp (deg x) := by rw [exp_deg]; exact_mod_cast two_le_size x
  rw [factor_pow, Complex.norm_real, norm_of_nonneg (exp_pos _).le, add_one_mul, exp_add]
  nlinarith

theorem add_mem_support (h : a' ∈ ((parts m b).coeff a).support) : a + a' ∈ b.support := by
  rw [mem_support_iff] at h ⊢
  exact fun h0 => h (by simpa [h0] using norm_coeff_parts (m := m) b a a')

theorem vars_parts (a) : ((parts m b).coeff a).vars ⊆ b.vars := fun x hx => by
  obtain ⟨a', ha', hx⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (mem_vars_iff_mem_support x).2 ⟨_, add_mem_support ha', Finsupp.support_mono le_add_self hx⟩

theorem exists_le_of_mem_parts (h : a ∈ (parts m b).support) : ∃ a' ∈ b.support, a ≤ a' := by
  obtain ⟨a', ha'⟩ := support_nonempty.2 (mem_support_iff.1 h)
  exact ⟨_, add_mem_support ha', le_self_add⟩

theorem degLE_parts (h : HasDegreeLE y b) (a) : HasDegreeLE (y - monomialDegree a) ((parts m b).coeff a) := fun a' ha' => by
  linarith [h _ (add_mem_support ha'), map_add monomialDegree a a']

theorem quotSupp_subset (h : y ≤ y') : quotSupp k n y ⊆ quotSupp k n y' :=
  fun _ hg => ⟨hg.1, le_trans (by gcongr) hg.2⟩

theorem support_act_subset (hW : Function.support W ⊆ quotSupp k n y) (hb : HasDegreeLE y' b) :
    Function.support (act b W) ⊆ quotSupp k n (y + y') := fun g hg => by
  obtain ⟨S, c, eq, mem, le⟩ := act_eq_sum n b
  obtain ⟨a, ha, ne⟩ := exists_ne_zero_of_sum_ne_zero ((eq W g).symm.trans_ne hg)
  obtain ⟨⟨u, hu, box⟩, det⟩ := hW (right_ne_zero_of_mul ne)
  refine ⟨⟨u, hu, fun i j => ?_⟩, ?_⟩
  · rw [show u * g = u * (g * a⁻¹) * a by group]
    generalize u * (g * a⁻¹) = x at box
    refine ⟨IsInt.sum fun l _ => (box i l).1.mul ((mem a ha).2 l j), ?_⟩
    have : Agree (x * a) (x * 1) none := Agree.rfl.mul ((mem a ha).1 none (by simp))
    rw [this i j, mul_one]
    exact (box i j).2
  · rw [← inv_mul_cancel_right g a, absDet_mul, neg_add, exp_add]
    exact mul_le_mul det ((le _ hb).2 a ha).1 (exp_pos _).le (absDet_pos _).le

theorem norm_act_le (hW : ∀ g, ‖W g‖ ≤ A) (hb : HasDegreeLE y b) (g) : ‖act b W g‖ ≤ mass b * exp ((2 * n + 1) * y) * A := by
  obtain ⟨S, c, eq, -, le⟩ := act_eq_sum n b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le _ hb).1 ((norm_nonneg _).trans (hW 1)))
  rw [eq, sum_mul]
  exact norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le le_rfl (hW _)

variable [IsImaginaryQuadratic k] (e : r + (m + 1) = n) {f : G k n → ℂ} (z : Fin r → Adele k) {h : G k r}

theorem continuous_onShort (hf : IsTest p₀ ψ y f) : Continuous (onShort e f z h b) := by
  obtain ⟨S, c, eq, -⟩ := act_eq_sum r b
  unfold onShort
  simp only [eq]
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_reduced e hf.compactWhittaker z _)

theorem of_onShort_ne_zero (hf : IsTest p₀ ψ y f) (hb : HasDegreeLE y' b) (hh : absDet h ≤ exp (-t)) {g}
    (hg : onShort e f z h b g ≠ 0) : g ∈ quotSupp k (m + 1) (y + y' - t) ∧ ∀ j, IsInt (g (Fin.last m) j) := by
  obtain ⟨S, c, eq, -, le⟩ := act_eq_sum r b
  obtain ⟨a, ha, ne⟩ := exists_ne_zero_of_sum_ne_zero ((eq _ h).symm.trans_ne hg)
  have fr := isFramed_of_sharp_ne_zero e hf.support (left_ne_zero_of_mul (right_ne_zero_of_mul ne))
  refine ⟨⟨fr.quotient, le_of_mul_le_mul_left ?_ (exp_pos (-t))⟩, fun j => (fr.lastRow j).1⟩
  have := absDet_pos g
  calc _ = exp (-y) * exp (-y') := by simp only [← exp_add]; congr 1; ring
    _ ≤ absDet (h * a⁻¹) * absDet g * absDet a :=
      mul_le_mul fr.le_absDet ((le _ hb).2 a ha).1 (exp_pos _).le (mul_pos (absDet_pos _) this).le
    _ ≤ _ := by rw [mul_right_comm, ← absDet_mul, inv_mul_cancel_right]; gcongr

theorem high_term (hψ : IsChar p₀ ψ) (hf : IsTest p₀ ψ y f) (hb : HasDegreeLE y' b) (hh : absDet h ≤ exp (-t))
    (ha : ∀ x ∈ a.support, below x.1 ≠ p₀ ∧ ¬(below x.1 : ℤ) ∣ NumberField.discr k ∧ 2 * monomialDegree a ≤ (m + 1 : ℕ) * log (below x.1))
    (high : y + y' - t + ((m + 1).factorial * 2 ^ (m + 1)) ^ 2 ≤ monomialDegree a) :
    flickerIntegral₂ (act (normal (monomial a 1)) (onShort e f z h b)) = 0 := by
  have fix {H} (hH : ∀ h, Fixed H (reduced e f z h)) : Fixed H (onShort e f z h b) :=
    fun κ hκ g => congrArg (act b · h) (funext fun h => hH h κ hκ g)
  refine flickerIntegral₂_act_normal_eq_zero hψ (fun u hu g => ?_) (continuous_onShort e z hf)
    (compactMod_of_quotSupp fun g hg => (of_onShort_ne_zero e z hf hb hh hg).1) (fix (fixed_real_reduced e hf.real z))
    (fun x hx => ⟨(ha x hx).1, (ha x hx).2.1, (ha x hx).2.2, fun v hv =>
      fixed_of_level (fix (fixed_level_reduced e hf.level z)) hψ.prime (hv ▸ (ha x hx).1)⟩) fun g hg => ?_
  · simp only [onShort, isWhittaker_reduced e hf.whittaker z _ u hu]
    exact congrFun (act_smul_right b (reduced e f z · g) (generic ψ u)) h
  obtain ⟨⟨box, le⟩, row⟩ := of_onShort_ne_zero e z hf hb hh hg
  obtain ⟨int, inf, -⟩ := det_of_mul_mem_intBox box
  refine ⟨fun i j hi => (Fin.ext (by simpa using hi) : i = Fin.last m) ▸ row j, int, not_le.1 fun fin => le.not_gt ?_⟩
  generalize ((m + 1).factorial * 2 ^ (m + 1) : ℝ) = C at inf high
  have := finNorm_nonneg g.1.det
  calc absDet g ≤ C ^ 2 * exp (-monomialDegree a) := by unfold absDet; gcongr
    _ < exp (C ^ 2) * exp (-monomialDegree a) := by gcongr; linarith [add_one_le_exp (C ^ 2)]
    _ ≤ _ := by rw [← exp_add]; gcongr; linarith

variable (k) in
theorem low_term : ∃ C : ℝ, ∀ M ≥ 1, ∀ ε ≥ 0, ∀ (f : G k n → ℂ) (z h b a), monomialDegree a ≤ M → totalExponent a ≤ n →
    Function.support (onShort e f z h b) ⊆ quotSupp k (m + 1) (M - monomialDegree a) →
    (∀ g, exp (-M) ≤ absDet g → ‖act b (fun h => sharp e f (frame e h z g)) h‖ ≤ ε) →
    ‖flickerIntegral₂ (act (normal (monomial a 1)) (onShort e f z h b))‖ ≤ ε * exp (C * M) := by
  obtain ⟨C, C0, hC⟩ := norm_flickerIntegral₂_le_of_quotSupp k (m + 1)
  refine ⟨(n + 2) ^ n + (2 * (m + 1 : ℕ) + 1) + r / 2 + 2 * C, fun M hM ε hε f z h b a ha hn sub le => ?_⟩
  have deg := (HasDegreeLE.monomial a 1).normal
  have sup (g) : ‖onShort e f z h b g‖ ≤ exp (r / 2 * M) * ε := by
    by_cases ne : onShort e f z h b g = 0
    · rw [ne, norm_zero]; positivity
    have hg := (quotSupp_subset (sub_le_self M (monomialDegree_nonneg a)) (sub ne)).2
    have : onShort e f z h b g = (absDet g ^ (-(r / 2) : ℝ) : ℝ) * act b (fun h => sharp e f (frame e h z g)) h := by
      simp only [onShort, reduced, mul_comm (sharp e f _)]
      exact congrFun (act_smul_right b _ _) h
    rw [this]
    refine norm_mul_le_of_le ?_ (le g hg)
    rw [Complex.norm_real, norm_of_nonneg (rpow_nonneg (absDet_pos g).le _)]
    refine (rpow_le_rpow_of_nonpos (exp_pos _) hg (neg_nonpos.2 (by positivity))).trans_eq ?_
    rw [← exp_mul]; congr 1; ring
  have ms : mass (normal (monomial a 1)) ≤ exp ((n + 2) ^ n * M) := by
    refine ((normal_monomial_le a).2 n hn).trans ((pow_le_pow_right₀ (by linarith [n.cast_nonneg (α := ℝ)]) hn).trans ?_)
    linarith [add_one_le_exp ((n + 2) ^ n * M), le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (n + 2) ^ n) hM]
  refine (hC M (by linarith) _ _ (by simpa only [sub_add_cancel] using support_act_subset sub deg)
    (norm_act_le sup (deg.mono ha))).trans ?_
  calc _ ≤ exp ((n + 2) ^ n * M) * exp ((2 * (m + 1 : ℕ) + 1) * M) * (exp (r / 2 * M) * ε) * exp (2 * C * M) := by
        gcongr ?_ * _ * _ * exp ?_; nlinarith
    _ = _ := by simp only [add_mul _ _ M, exp_add]; ring

end AutomorphicGLn.Family.Orthogonal
