import Gln.GaussianModel.RationalPoints.TestFunctions.BumpFunctions
import Gln.GaussianModel.RationalPoints.TestFunctions.ClassesAndDivisors
import Gln.GaussianModel.Foundations.Zeros.Margin.PositiveTrace

noncomputable section
namespace GaussianFoundations.Zeros.Spectrum
open Filter Topology MeasureTheory Set Points Tests
open scoped Matrix Matrix.Norms.Frobenius
variable {Z : Flow} {S : Spectrum Z} {A f g w : Z → ℝ} {k : ℝ} {𝓔 : Energy Z}

theorem Zero.one_le_root (π : S.Zero) : 1 ≤ π.rep.root :=
  (one_le_sq_iff₀ π.rep.root_nonneg).1 (π.rep.root_sq ▸ Nat.one_le_cast.2 π.irreducible.dim_pos)

theorem Zero.Slow.le_norm {π : S.Zero} (h : π.Slow k) (a : Rough A) (p : 0 ≤ A) (s : ∀ z, A z ≠ 0 → |Z.pos z| ≤ 1 ∧ k * size z ≤ 1 / 2) :
    (∫ z, A z * √(Z.exp z)) * π.rep.root ≤ 2 * ‖S.cls A π‖ := by
  obtain ⟨i, e⟩ := π.rep.map_hat π.t a (Complex.reLm ∘ₗ Matrix.traceLinearMap _ ℝ ℂ)
  have d : (0 : ℝ) < π.rep.dim := Nat.cast_pos.2 π.irreducible.dim_pos
  have l : ∫ z, A z * √(Z.exp z) * (π.rep.dim / 2) ≤ (S.cls A π).trace.re := by
    refine (integral_mono_of_nonneg (.of_forall fun z => by have : 0 ≤ A z := p z; simp only [Pi.zero_apply]; positivity) i (.of_forall fun z => ?_)).trans e.le
    by_cases n : A z = 0
    · simp [n]
    have := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans ((h z (s z n).1).trans (s z n).2))
    rw [Complex.sub_re, Complex.div_natCast_re, le_sub_iff_add_le, le_div_iff₀ d, Complex.one_re] at this
    exact (mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans (by linarith) this) (Real.sqrt_nonneg _)) (p z))
  have t : _ ≤ _ * π.rep.root := (Complex.re_le_norm _).trans (norm_trace_mul_le (S.cls A π) 1)
  rw [integral_mul_const, ← π.rep.root_sq] at l; rw [mul_one] at t
  nlinarith [π.one_le_root]

theorem normSq_eq_cls (a : IsBdd A) (π : S.Zero) : normSq π.char π.t A = ‖S.cls A π‖ ^ 2 := π.char_rep ▸ π.rep.normSq_eq _ a

theorem Gives.sum_le (G : S.Gives 𝓔) (a : 𝓔.Fin A) (F : Finset S.Zero) : ∑ π ∈ F, π.m * ‖S.cls A π‖ ^ 2 ≤ 2 * 𝓔.E A := by
  refine sum_le_hasSum F (fun π _ => by have := π.m_pos; positivity) (L := .unconditional _) ?_
  simp only [← normSq_eq_cls (𝓔.profile a).isBdd]
  exact (hasSum_subtype_iff_of_support_subset (Function.support_mul_subset_left _ _)).2 (G.hasSum a)

theorem Gives.growth {𝓔 : Energy Z} (h : S.Gives 𝓔) (lie : Z.Lie) : S.Growth := by
  let P : Z → ℝ := cutoff 0
  let Q : Z → ℝ := cutoff 0 * quad
  have p : 𝓔.Fin P := (h.of_test (cutoff_mem 0) (cutoff_nonneg 0)).1
  have q : 𝓔.Fin Q := (h.of_test quad_mem (mul_nonneg (cutoff_nonneg 0) quad_nonneg)).1
  obtain ⟨C, n, vol⟩ := exists_volume_ge Z
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (𝓔.E P + 2 * 𝓔.E Q + 2 * (mass (P + Q) * comass (P + Q))) := ⟨_, rfl⟩
  refine ⟨lie, (2 * C * 16 ^ (n + 2)) ^ 2 * K, (n + 2) * 2, fun k k1 F slow => ?_⟩
  obtain ⟨r, r0, e⟩ : ∃ r > 0, 16 * k * r = 1 := ⟨(16 * k)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have r1 : r ≤ 1 / 16 := by nlinarith
  have δ1 : 32 * r ^ 2 ≤ 1 := by nlinarith
  obtain ⟨p', e'⟩ := 𝓔.smul (t := 32 * r ^ 2) p (by positivity)
  obtain ⟨b, b', lat⟩ := 𝓔.lattice p' q
  have rough {A} (a : 𝓔.Fin A) := Rough.of_isBdd (𝓔.profile a).isBdd
  let A := (32 * r ^ 2) • P ⊔ Q - Q
  have a : Rough A := (rough b).sub (rough q)
  have a0 : 0 ≤ A := sub_nonneg.2 le_sup_right
  have energy : ∑ π ∈ F, π.m * ‖S.cls A π‖ ^ 2 ≤ K := by
    have m := 𝓔.profile (𝓔.add p q).1
    have deg {A} (a : 𝓔.Fin A) (l : A ≤ P + Q) := have a := 𝓔.profile a
      mul_le_mul (mass_mono a.isBdd m.isBdd l) (comass_mono a.isBdd m.isBdd l) (comass_nonneg a.1) (mass_nonneg m.1)
    have pos {A} (a : 𝓔.Fin A) := mul_nonneg (mass_nonneg (𝓔.profile a).1) (comass_nonneg (𝓔.profile a).1)
    have le : (32 * r ^ 2) • P ⊔ Q ≤ P + Q :=
      sup_le (le_add_of_le_of_nonneg (smul_le_of_le_one_left (𝓔.profile p).1 δ1) (𝓔.profile q).1) (le_add_of_nonneg_left (𝓔.profile p).1)
    have := Finset.sum_le_sum (s := F) fun π _ => mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (S.cls ((32 * r ^ 2) • P ⊔ Q) π) (S.cls (-Q) π)) 2).trans add_sq_le) π.m_pos.le
    simp only [← Pi.add_apply (S.cls _), ← cls_add_rough (rough b) (rough q).neg] at this
    simp only [cls_neg, Pi.neg_apply, norm_neg, mul_left_comm _ (2 : ℝ), mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    refine this.trans ?_
    linarith [h.sum_le b F, h.sum_le q F, deg b le, deg b' (inf_le_sup.trans le), pos p', pos q, 𝓔.nonneg b',
      mul_le_of_le_one_left (𝓔.nonneg p) (pow_le_one₀ (n := 2) (by positivity) δ1)]
  have low : r ^ 2 * volume.real {z : Z | size z ≤ 4 * r} ≤ ∫ z, A z * √(Z.exp z) := by
    have i := a.integrable_sqrt (g := fun z => √(Z.exp z)) (c := 1) (by fun_prop) (by simp [abs_of_nonneg])
    refine le_trans (setIntegral_ge_of_const_le_real (isClosed_le continuous_size continuous_const).measurableSet (measure_ne_top_of_subset
      (fun z m => (abs_pos_le_size z).trans m) (isCompact_abs_pos_le (4 * r)).measure_ne_top) (fun z (m : size z ≤ _) => ?_) i.integrableOn)
      (setIntegral_le_integral i (.of_forall fun z => mul_nonneg (a0 z) (Real.sqrt_nonneg _)))
    have s := (abs_pos_le_size z).trans m
    have l : 16 * r ^ 2 ≤ A z := by
      simp only [A, P, Q, Pi.sub_apply, Pi.sup_apply, Pi.smul_apply, Pi.mul_apply, cutoff_eq_one (n := 0) (z := z) (by push_cast; linarith), smul_eq_mul]
      grw [← le_max_left]; nlinarith [quad_le z, size_nonneg z]
    have : 1 / 2 ≤ √(Z.exp z) := by grw [sqrt_exp, ← Real.add_one_le_exp]; linarith [neg_le_of_abs_le s]
    rw [smul_eq_mul]; nlinarith
  have c0 : 0 ≤ C := (pos_of_mul_pos_left ((pow_pos r0 n).trans_le (vol r r0 (by linarith))) measureReal_nonneg).le
  grw [mul_right_comm, ← energy, Finset.mul_sum]
  refine Finset.sum_le_sum fun π m => ?_
  have key := (slow π m).le_norm a a0 fun z n => by
    have : quad z < 32 * r ^ 2 := lt_of_not_ge fun l => n (sub_eq_zero.2 (max_eq_right ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_left l (cutoff_nonneg 0 z)))))
    have : size z ≤ 8 * r := le_of_sq_le_sq (by linarith [le_quad z]) (by positivity)
    exact ⟨by linarith [abs_pos_le_size z], by nlinarith⟩
  have := π.rep.root_nonneg; have := π.m_pos
  have l : π.rep.root ≤ (16 * k) ^ (n + 2) * C * (2 * ‖S.cls A π‖) := calc
    _ = (16 * k * r) ^ (n + 2) * π.rep.root := by simp [e]
    _ = (16 * k) ^ (n + 2) * r ^ 2 * π.rep.root * r ^ n := by ring
    _ ≤ _ := by grw [vol r r0 (by linarith), ← key, ← low]; exact le_of_eq (by ring)
  grw [← π.rep.root_sq, l]; exact le_of_eq (by ring)

theorem Zero.norm_integral_le (π : S.Zero) {n} (p : 0 ≤ k) (h : n ≠ 0 → ¬π.Slow k) (c : Continuous g) (b : Below n g w) (i : Integrable w) :
    k ^ n * ‖∫ z, g z • π.rep.twist π.t z‖ ≤ (∫ z, w z) * π.rep.root := by
  have le {n} {g w : Z → ℝ} (b : Below n g w) : ∀ᵐ z, ‖g z • π.rep.twist π.t z‖ ≤ w z * π.rep.root := .of_forall fun z => by
    rw [norm_smul, URep.norm_twist]; exact mul_le_mul_of_nonneg_right (b.le z) π.rep.root_nonneg
  induction n generalizing g w with
  | zero => simpa [integral_mul_const] using norm_integral_le_of_norm_le (i.mul_const _) (le b)
  | succ n ih =>
    have int {n} {g w : Z → ℝ} (c : Continuous g) (b : Below n g w) (i : Integrable w) : Integrable fun z => g z • π.rep.twist π.t z :=
      (i.mul_const _).mono' (c.smul (π.rep.continuous_twist _)).aestronglyMeasurable (le b)
    replace h := h n.succ_ne_zero
    set T := ∫ z, g z • π.rep.twist π.t z
    have step (z) (l : |Z.pos z| ≤ 1) : k ^ n * ‖(π.rep.twist π.t z - 1) * T‖ ≤ size z * ((∫ z, w z) * π.rep.root) := by
      have := ih (fun _ => h) (by unfold Tests.diff; fun_prop) (b.2 z⁻¹ (by simpa)) (i.const_mul _)
      simp only [Tests.diff, sub_smul, Pi.smul_apply, smul_eq_mul] at this
      rw [integral_sub (int (by fun_prop) (b.left z⁻¹) (i.comp_mul_left _)) (int c b i), ← integral_mul_left_eq_self _ z] at this
      rw [sub_mul, one_mul, ← integral_const_mul_of_integrable (int c b i)]
      simpa [integral_const_mul, mul_assoc] using this
    obtain ⟨z, l, lt⟩ := by simpa only [Slow, not_forall, not_le, exists_prop] using h
    have j : Integrable (fun u : Z.ker => π.rep.twist π.t (u * z * (u : Z)⁻¹) - 1) (haar Z) :=
      integrable_haar (((π.rep.continuous_twist _).comp (by fun_prop)).sub continuous_const)
    have mean : ∫ u, π.rep.twist π.t (u * z * (u : Z)⁻¹) - 1 ∂haar Z = π.rep.average π.rep (π.rep.twist π.t z - 1) := by
      ext a b
      refine ((Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap.integral_comp_comm j).symm.trans (integral_congr_ae (.of_forall fun u => ?_))
      refine congrFun₂ (?_ : π.rep.twist π.t (u * z * (u : Z)⁻¹) - 1 = π.rep.hom u * (π.rep.twist π.t z - 1) * π.rep.hom (u : Z)⁻¹) a b
      simp [URep.twist_apply, mul_sub, sub_mul, -map_mul]; simp
    have := norm_integral_le_of_norm_le_const (μ := haar Z) (f := fun u => k ^ n • ((π.rep.twist π.t (u * z * (u : Z)⁻¹) - 1) * T))
      (C := size z * ((∫ z, w z) * π.rep.root)) (.of_forall fun u => by
        rw [norm_smul_of_nonneg (by positivity), ← size_conj z u]; exact step _ (by simpa))
    rw [integral_smul, integral_mul_const_of_integrable j, mean, π.irreducible.average, norm_smul_of_nonneg (by positivity), smul_one_mul, norm_smul,
      Matrix.trace_sub, Matrix.trace_one, sub_div, div_self (Nat.cast_ne_zero.2 π.irreducible.dim_pos.ne'), probReal_univ, mul_one] at this
    refine le_of_mul_le_mul_left ?_ ((mul_nonneg p (size_nonneg z)).trans_lt lt)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left this p, mul_le_mul_of_nonneg_right lt.le (mul_nonneg (integral_nonneg (μ := volume) b.nonneg) π.rep.root_nonneg)]

theorem exists_summable (S : Spectrum Z) [S.Growth] : ∃ (n : ℕ) (b : S.Zero → ℝ), Summable b ∧
    ∀ {f} {c : ℝ}, Below n f (c • decay) → ∀ π, π.m * π.rep.root * ‖S.cls f π‖ ≤ c * b π := by
  classical
  obtain ⟨C, n, h⟩ := Growth.le (S := S)
  obtain ⟨A, a0, a⟩ := exists_below_exp (Z := Z) (n + 1)
  let q : ℝ := (2 ^ (n + 1))⁻¹
  have q0 : 0 < q := by positivity
  have q1 : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two n.succ_ne_zero)
  let t (π : S.Zero) (j : ℕ) := if π.Slow (2 ^ j) then q ^ j else 0
  have t0 (π j) : 0 ≤ t π j := by positivity
  have s (π) : Summable (t π) := (summable_geometric_of_lt_one q0.le q1).indicator {j | π.Slow (2 ^ j)}
  have sum : Summable fun π : S.Zero => π.m * π.rep.dim * ∑' j, t π j := by
    refine summable_of_sum_le (c := C * 2) (fun π => by have := π.m_pos; simp only [Pi.zero_apply]; positivity) fun F =>
      hasSum_le (fun j => ?_) (hasSum_sum fun π _ => (s π).hasSum.mul_left _) (hasSum_geometric_two.mul_left C)
    simp only [t, mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
    grw [h (2 ^ j) (one_le_pow₀ one_le_two) _ (by simp), mul_assoc, pow_right_comm, ← mul_pow]
    simp [q, pow_succ', mul_inv_rev]
  let K := ∫ z : Z, Real.exp (-1 * |Z.pos z|)
  refine ⟨n + 1, _, sum.mul_left (A * K / q), fun {f c} b π => ?_⟩
  have c0 : 0 ≤ c := by simpa using b.nonneg 1
  have := b.continuous; have := π.rep.root_nonneg; have := π.m_pos
  have k0 : 0 ≤ K := by positivity
  have g : Below (n + 1) (fun z => f z * √(Z.exp z)) fun z => c * A * Real.exp (-1 * |Z.pos z|) :=
    (a (a := 2⁻¹) (by norm_num) b).congr (fun x => by rw [sqrt_exp]; ring_nf) fun x => le_of_eq (by simp [← sqrt_mul_decay, sqrt_exp]; ring_nf)
  have i := (integrable_exp_abs (Z := Z) one_pos).const_mul (c * A)
  have e : S.cls f π = ∫ z, (f z * √(Z.exp z)) • π.rep.twist π.t z := by
    simpa only [mul_smul, cls] using π.rep.hat_rough π.t ⟨by fun_prop, c, c0, b.le⟩
  suffices q * ‖S.cls f π‖ ≤ c * A * K * π.rep.root * ∑' j, t π j by grw [(le_div_iff₀' q0).2 this, ← π.rep.root_sq]; exact le_of_eq (by ring)
  by_contra c'
  have (j : ℕ) : q * ‖S.cls f π‖ ≤ c * A * K * π.rep.root * q ^ j := by
    induction j with
    | zero =>
      have := π.norm_integral_le (n := 0) le_rfl (by simp) (by fun_prop) g.le i
      rw [← e, integral_const_mul] at this
      grw [pow_zero, q1]; simpa [K] using this
    | succ j ih =>
      have := π.norm_integral_le (k := 2 ^ j) (by positivity) (fun _ l => c' (ih.trans (by
        gcongr; simpa [t, l] using (s π).le_tsum j fun _ _ => t0 _ _))) (by fun_prop) g i
      rw [← e, integral_const_mul, pow_right_comm, ← le_mul_inv_iff₀' (by positivity), ← inv_pow] at this
      grw [this]; exact le_of_eq (by simp only [q, K]; ring)
  exact c' ((ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).const_mul _) this).trans (by rw [mul_zero]; positivity))

end GaussianFoundations.Zeros.Spectrum
