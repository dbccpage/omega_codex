import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Converse MvPolynomial Real

variable {k : Type} [Field k] {ι : Type*} {b B : Poly k} {y y' : ℝ}

theorem mass_nonneg (B : Poly k) : 0 ≤ mass B := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem mass_eq_sum {s : Finset (Power k →₀ ℕ)} (h : B.support ⊆ s) : mass B = ∑ a ∈ s, ‖B.coeff a‖ :=
  Finset.sum_subset h fun a _ ha => by simpa using ha

@[simp] theorem mass_zero : mass (0 : Poly k) = 0 := by simp [mass]

@[simp] theorem mass_monomial (a : Power k →₀ ℕ) (c : ℂ) : mass (monomial a c) = ‖c‖ := by
  classical
  simp [mass_eq_sum support_monomial_subset]

@[simp] theorem mass_C (c : ℂ) : mass (C c : Poly k) = ‖c‖ := mass_monomial 0 c

@[simp] theorem mass_one : mass (1 : Poly k) = 1 := (mass_C 1).trans norm_one

@[simp] theorem mass_X (x : Power k) : mass (X x : Poly k) = 1 := (mass_monomial _ 1).trans norm_one

@[simp] theorem mass_neg (B : Poly k) : mass (-B) = mass B := by simp [mass]

theorem mass_smul (c : ℂ) (B : Poly k) : mass (c • B) = ‖c‖ * mass B := by
  rw [mass_eq_sum support_smul]; simp [mass, Finset.mul_sum]

theorem mass_C_mul (c : ℂ) (B : Poly k) : mass (C c * B) = ‖c‖ * mass B := by rw [C_mul', mass_smul]

theorem mass_add_le (b B : Poly k) : mass (b + B) ≤ mass b + mass B := by
  classical
  rw [mass_eq_sum support_add, mass_eq_sum (B := b) (Finset.subset_union_left (s₂ := B.support)),
    mass_eq_sum (B := B) (Finset.subset_union_right (s₁ := b.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using norm_add_le _ _

theorem mass_sum_le (s : Finset ι) (B : ι → Poly k) : mass (∑ i ∈ s, B i) ≤ ∑ i ∈ s, mass (B i) :=
  Finset.le_sum_of_subadditive mass mass_zero.le mass_add_le s B

theorem mass_mul_le (b B : Poly k) : mass (b * B) ≤ mass b * mass B := by
  conv_lhs => rw [b.as_sum, B.as_sum, Finset.sum_mul_sum]
  refine (mass_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => mass_sum_le _ _).trans ?_)
  simp only [monomial_mul_monomial, mass_monomial, norm_mul]
  rw [mass, mass, Finset.sum_mul_sum]

theorem mass_prod_le (s : Finset ι) (B : ι → Poly k) : mass (∏ i ∈ s, B i) ≤ ∏ i ∈ s, mass (B i) :=
  Finset.le_prod_of_submultiplicative_of_nonneg mass mass_nonneg mass_one.le mass_mul_le s B

theorem mass_pow_le (B : Poly k) (l : ℕ) : mass (B ^ l) ≤ mass B ^ l := by
  simpa using mass_prod_le (Finset.range l) fun _ => B

abbrev totalExponent : (Power k →₀ ℕ) →+ ℕ := Finsupp.weight fun x : Power k => (x.2 : ℕ)

variable [NumberField k]

theorem monomialDegree_mono {a a' : Power k →₀ ℕ} (h : a ≤ a') : monomialDegree a ≤ monomialDegree a' := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  simpa using monomialDegree_nonneg c

namespace HasDegreeLE

theorem mono (h : HasDegreeLE y B) (le : y ≤ y') : HasDegreeLE y' B := fun a ha => (h a ha).trans le

protected theorem zero : HasDegreeLE y (0 : Poly k) := by simp [HasDegreeLE]

protected theorem monomial (a : Power k →₀ ℕ) (c : ℂ) : HasDegreeLE (monomialDegree a) (monomial a c) := fun _ h => by
  rw [Finset.mem_singleton.1 (support_monomial_subset h)]

protected theorem C (c : ℂ) : HasDegreeLE 0 (C c : Poly k) := (HasDegreeLE.monomial 0 c).mono (map_zero _).le

protected theorem one : HasDegreeLE 0 (1 : Poly k) := HasDegreeLE.C 1

protected theorem X (x : Power k) : HasDegreeLE (deg x) (X x : Poly k) := (HasDegreeLE.monomial _ 1).mono (by simp)

protected theorem add (h : HasDegreeLE y b) (h' : HasDegreeLE y B) : HasDegreeLE y (b + B) := fun a ha => by
  classical
  exact (Finset.mem_union.1 (support_add ha)).elim (h a) (h' a)

protected theorem smul (h : HasDegreeLE y B) (c : ℂ) : HasDegreeLE y (c • B) := fun a ha => h a (support_smul ha)

protected theorem sum {s : Finset ι} {B : ι → Poly k} (h : ∀ i ∈ s, HasDegreeLE y (B i)) : HasDegreeLE y (∑ i ∈ s, B i) :=
  Finset.sum_induction B (HasDegreeLE y) (fun _ _ => HasDegreeLE.add) HasDegreeLE.zero h

protected theorem mul (h : HasDegreeLE y b) (h' : HasDegreeLE y' B) : HasDegreeLE (y + y') (b * B) := fun a ha => by
  classical
  obtain ⟨a, ha₁, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  simpa using add_le_add (h a ha₁) (h' a' ha')

theorem eq_zero (h : HasDegreeLE y B) (hy : y < 0) : B = 0 :=
  support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => by linarith [h a ha, monomialDegree_nonneg a])

theorem mass_aeval_le (h : HasDegreeLE y B) {c : ℝ} (hc : 0 ≤ c) {f : Power k → Poly k}
    (hf : ∀ x ∈ B.vars, mass (f x) ≤ exp (c * deg x)) : mass (aeval f B) ≤ mass B * exp (c * y) := by
  rw [aeval_def, eval₂_eq, mass.eq_1 B, Finset.sum_mul]
  refine (mass_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [algebraMap_eq, mass_C_mul]
  gcongr
  calc _ ≤ ∏ x ∈ a.support, exp (c * deg x) ^ a x := by
        refine (mass_prod_le _ _).trans ?_
        gcongr with x hx
        · exact fun _ _ => mass_nonneg _
        exact (mass_pow_le _ _).trans
          (pow_le_pow_left₀ (mass_nonneg _) (hf x ((mem_vars_iff_mem_support x).2 ⟨a, ha, hx⟩)) _)
    _ = exp (c * monomialDegree a) := by
        simp [monomialDegree, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, exp_sum, ← exp_nat_mul, mul_left_comm]
    _ ≤ _ := by gcongr; exact h a ha

theorem norm_eval_le (h : HasDegreeLE y B) {c : ℝ} (hc : 0 ≤ c) {f : Power k → ℂ}
    (hf : ∀ x ∈ B.vars, ‖f x‖ ≤ exp (c * deg x)) : ‖eval f B‖ ≤ mass B * exp (c * y) := by
  have e : aeval (fun x => (C (f x) : Poly k)) B = C (eval f B) := by
    clear h hf
    induction B using MvPolynomial.induction_on <;> simp_all
  simpa only [e, mass_C] using h.mass_aeval_le hc (f := fun x => C (f x)) (by simpa only [mass_C] using hf)

end HasDegreeLE

variable [IsImaginaryQuadratic k]

variable (k) in
theorem exists_card_monomials_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ (y : ℝ) (s : Finset (Power k →₀ ℕ)), (∀ a ∈ s, monomialDegree a ≤ y) →
    s.card ≤ exp (2 * y + c) := by
  classical
  set u : Power k → ℝ := fun x => exp (-2 * deg x)
  refine ⟨2 * ∑' x, u x, by positivity, fun y s hs => ?_⟩
  set top := s.sup id
  have geom (x : Power k) (l : ℕ) : ∑ i ∈ Finset.range l, u x ^ i ≤ 2 * u x + 1 := by
    have h0 : 0 < u x := exp_pos _
    have h1 : u x ≤ 2⁻¹ := by
      rw [← exp_log two_pos, ← exp_neg]
      exact exp_le_exp.2 (by linarith [log_two_le_deg x, deg_pos x])
    induction l with
    | zero => simp; positivity
    | succ l ih => rw [geom_sum_succ]; nlinarith
  have le {a} (ha : a ∈ s) : a ≤ top := Finset.le_sup (f := id) ha
  have inj : Set.InjOn (fun (a : Power k →₀ ℕ) (x : top.support) => a x) s := fun a ha a' ha' e => by
    ext x
    by_cases hx : x ∈ top.support
    · exact congrFun e ⟨x, hx⟩
    · have := le ha x; have := le ha' x; have := Finsupp.notMem_support_iff.1 hx; omega
  have key := calc s.card * exp (-2 * y) = ∑ a ∈ s, exp (-2 * y) := by simp
    _ ≤ ∑ a ∈ s, ∏ x : top.support, u x ^ a x := Finset.sum_le_sum fun a ha => by
        have e : monomialDegree a = ∑ x ∈ top.support, a x * deg x := by
          rw [monomialDegree, Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (Finsupp.support_mono (le ha))] <;> simp
        rw [Finset.prod_coe_sort _ fun x => u x ^ a x]
        simp only [u, ← exp_nat_mul, ← exp_sum, mul_left_comm _ (-2 : ℝ), ← Finset.mul_sum, ← e]
        exact exp_le_exp.2 (by linarith [hs a ha])
    _ ≤ ∏ x : top.support, ∑ i ∈ Finset.range (top x + 1), u x ^ i := by
        rw [Finset.prod_univ_sum, ← Finset.sum_image (f := fun a : top.support → ℕ => ∏ x : top.support, u x ^ a x) inj]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun a ha => ?_) fun _ _ _ => by positivity
        exact Fintype.mem_piFinset.2 fun x => Finset.mem_range_succ_iff.2 (le ha x)
    _ ≤ ∏ x : top.support, exp (2 * u x) := by
        gcongr with x
        exact (geom x _).trans (add_one_le_exp _)
    _ ≤ exp (2 * ∑' x, u x) := by
        rw [← exp_sum, ← Finset.mul_sum, Finset.sum_coe_sort _ u]
        gcongr
        exact (summable_deg k one_lt_two).sum_le_tsum _ fun _ _ => (exp_pos _).le
  rwa [neg_mul, exp_neg, mul_inv_le_iff₀' (exp_pos _), ← exp_add] at key

variable (k) in
theorem exists_mass_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ (y : ℝ) (B : Poly k), HasDegreeLE y B → (∀ a, ‖B.coeff a‖ ≤ 1) →
    mass B ≤ exp (2 * y + c) := by
  obtain ⟨c, hc, h⟩ := exists_card_monomials_le k
  exact ⟨c, hc, fun y B hB le => (Finset.sum_le_sum fun a _ => le a).trans (by simpa using h y _ hB)⟩

omit [IsImaginaryQuadratic k] in
theorem HasDegreeLE.totalExponent_le (h : HasDegreeLE y B) {t : ℝ} {w : ℕ} (ht : 0 < t) (hy : y ≤ w * t)
    (large : ∀ x ∈ B.vars, exp t ≤ below x.1) : ∀ a ∈ B.support, totalExponent a ≤ w := fun a ha => by
  refine Nat.cast_le.1 (le_of_mul_le_mul_right (le_trans ?_ ((h a ha).trans hy)) ht)
  simp only [monomialDegree, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_mul, mul_assoc, deg_eq]
  gcongr with x hx
  refine (le_log_iff_exp_le (placeNorm_pos₈ _)).2 ((large x ((mem_vars_iff_mem_support x).2 ⟨a, ha, hx⟩)).trans ?_)
  exact_mod_cast Nat.minFac_le (by have := two_le_placeNorm₃ x.1; omega)

theorem normal_monomial_le (a : Power k →₀ ℕ) : (∀ a' ∈ (normal (monomial a 1)).support, a' ≤ a) ∧
    ∀ w : ℕ, totalExponent a ≤ w → mass (normal (monomial a 1)) ≤ (w + 2) ^ totalExponent a := by
  classical
  induction a using WellFoundedLT.induction with | _ a ih
  obtain rfl | ⟨x, hx⟩ := (eq_or_ne a 0).imp_right Finsupp.ne_iff.1
  · simp
  obtain ⟨a, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hx))
  have lt : a < Finsupp.single x 1 + a := lt_add_of_pos_left _ (pos_iff_ne_zero.2 (by simp))
  set a₁ := a - Finsupp.single (conjPower x) 1
  have le : a₁ ≤ a := tsub_le_self
  obtain ⟨s, m⟩ := ih a lt
  obtain ⟨s₁, m₁⟩ := ih a₁ (le.trans_lt lt)
  have e : normal (monomial (Finsupp.single x 1 + a) 1) = X x * normal (monomial a 1) +
      -drift x • normal (monomial a 1) + -((a (conjPower x) * x.2 : ℕ) : ℂ) • normal (monomial a₁ 1) := by
    rw [monomial_single_add, pow_one, normal_X_mul, pderiv_monomial, mul_comm 1, ← C_mul_monomial, normal_C_mul]
    simp only [smul_eq_C_mul, map_neg, Nat.cast_mul, map_mul]; ring
  rw [e]
  refine ⟨fun a' h => ?_, fun w hw => ?_⟩
  · rcases Finset.mem_union.1 (support_add h) with h | h
    · rcases Finset.mem_union.1 (support_add h) with h | h
      · rw [support_X_mul] at h
        obtain ⟨a', h', rfl⟩ := Finset.mem_map.1 h
        exact add_le_add le_rfl (s _ h')
      · exact (s _ (support_smul h)).trans lt.le
    · exact (s₁ _ (support_smul h)).trans (le.trans lt.le)
  have w₀ : totalExponent a + 1 ≤ totalExponent (Finsupp.single x 1 + a) := by
    have := x.2.pos
    rw [map_add, Finsupp.weight_single, one_smul]; omega
  have w₁ : totalExponent a₁ ≤ totalExponent a := by
    obtain ⟨c, hc⟩ := exists_add_of_le le
    rw [congrArg totalExponent hc]; simp
  have w₂ : a (conjPower x) * x.2 ≤ totalExponent a := by
    conv_rhs => rw [← Finsupp.single_add_erase (conjPower x) a]
    rw [map_add, Finsupp.weight_single]; simp
  have one : (1 : ℝ) ≤ w + 2 := by linarith [w.cast_nonneg (α := ℝ)]
  have m := m w (by omega)
  have m₁ := (m₁ w (by omega)).trans (pow_le_pow_right₀ one w₁)
  have h₁ := mass_mul_le (X x) (normal (monomial a 1))
  have h₂ := mul_le_mul (show ‖drift x‖ ≤ 1 by unfold drift; split_ifs <;> simp) m (mass_nonneg _) zero_le_one
  have h₃ := mul_le_mul (Nat.cast_le.2 (show a (conjPower x) * x.2 ≤ w by omega)) m₁ (mass_nonneg _) w.cast_nonneg
  refine ((mass_add_le _ _).trans (add_le_add (mass_add_le _ _) le_rfl)).trans (le_trans ?_ (pow_le_pow_right₀ one w₀))
  rw [mass_X] at h₁
  rw [mass_smul, mass_smul, norm_neg, norm_neg, Complex.norm_natCast, pow_succ]
  linarith

omit [IsImaginaryQuadratic k] in
theorem normal_eq_sum (b : Poly k) : normal b = ∑ a ∈ b.support, b.coeff a • normal (monomial a 1) := by
  conv_lhs => rw [b.as_sum, map_sum]
  simp only [← map_smul, smul_eq_mul, mul_one]

theorem exists_le_of_mem_normal {a : Power k →₀ ℕ} (h : a ∈ (normal b).support) : ∃ a' ∈ b.support, a ≤ a' := by
  classical
  rw [normal_eq_sum] at h
  obtain ⟨a', ha, h⟩ := Finset.mem_biUnion.1 (support_sum h)
  exact ⟨a', ha, (normal_monomial_le a').1 a (support_smul h)⟩

protected theorem HasDegreeLE.normal (h : HasDegreeLE y b) : HasDegreeLE y (normal b) := fun _ ha =>
  let ⟨a', ha', le⟩ := exists_le_of_mem_normal ha
  (monomialDegree_mono le).trans (h a' ha')

theorem vars_normal_subset (b : Poly k) : (normal b).vars ⊆ b.vars := fun x hx => by
  obtain ⟨a, ha, hx⟩ := (mem_vars_iff_mem_support x).1 hx
  obtain ⟨a', ha', le⟩ := exists_le_of_mem_normal ha
  exact (mem_vars_iff_mem_support x).2 ⟨a', ha', Finsupp.support_mono le hx⟩

theorem mass_normal_le {w : ℕ} (h : ∀ a ∈ b.support, totalExponent a ≤ w) : mass (normal b) ≤ mass b * (w + 2) ^ w := by
  rw [normal_eq_sum, mass.eq_1 b, Finset.sum_mul]
  refine (mass_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [mass_smul]
  gcongr
  exact ((normal_monomial_le a).2 w (h a ha)).trans (pow_le_pow_right₀ (by linarith [w.cast_nonneg (α := ℝ)]) (h a ha))

end AutomorphicGLn.Family
