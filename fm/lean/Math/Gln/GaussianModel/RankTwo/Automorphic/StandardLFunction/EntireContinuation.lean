import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.HeckeIntegral
import Gln.GaussianModel.RankTwo.Automorphic.Twists.StripGrowth
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Existence

noncomputable section
namespace Automorphic.Standard
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate Vectors
open Filter hiding map_mul map_one map_inv
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {R : Space f} {φ : Fn F} {y y₀ : Idele F} {s : ℂ}

theorem eq_of_far {L M : ℂ → ℂ} (d : Differentiable ℂ L) (e : Differentiable ℂ M) (σ : ℝ) (h : ∀ s : ℂ, σ < s.re → L s = M s) (s) : L s = M s :=
  congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun s _ => d.analyticAt s) (fun s _ => e.analyticAt s)
    (((Complex.continuous_re.tendsto (σ + 1)).eventually_const_lt (by simp)).mono h)) s

theorem eqOn_of_far {L M : ℂ → ℂ} {a : ℝ} (d : DifferentiableOn ℂ L {s | a < s.re}) (e : DifferentiableOn ℂ M {s | a < s.re}) {σ : ℝ} (l : a ≤ σ)
    (h : ∀ s : ℂ, σ < s.re → L s = M s) (m : a < s.re) : L s = M s :=
  have o := isOpen_lt (continuous_const (y := a)) Complex.continuous_re
  (d.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (e.analyticOnNhd o) (convex_halfSpace_re_gt a).isPreconnected (l.trans_lt (by simp))
    (((Complex.continuous_re.tendsto (σ + 1)).eventually_const_lt (by simp)).mono h) m

theorem continuous_archIdele : Continuous (archIdele (K := F)) := .units_map _ (continuous_withArch continuous_id continuous_const)

theorem exists_power (y : Idele F) (τ : ℂ) : ∃ V : mixedSpace F → ℂ, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
    ∀ᶠ t in 𝓝 1, V (arch (y * archIdele t).1) = Complex.exp (τ * pos ((y * archIdele t : Idele F) : Class F)) := by
  have ne (y : Idele F) := left_ne_zero_of_mul (inorm_eq y ▸ (inorm_pos y).ne')
  obtain ⟨r, p, sub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((mixedEmbedding.continuous_norm F).continuousAt.eventually_ne (ne y))
  let b : ContDiffBump (arch y.1) := ⟨r / 2, r, half_pos p, half_lt_self p⟩
  refine ⟨fun z => b z • Complex.exp (τ * (-Real.log (mixedEmbedding.norm z * ∏ᶠ v, ‖ev v y.1‖) : ℝ)), contDiff_iff_contDiffAt.2 fun z => ?_, b.hasCompactSupport.smul_right,
    (((Units.continuous_val.const_mul (arch y.1)).tendsto' 1 _ (mul_one _)).eventually b.eventuallyEq_one).mono fun t e => by rw [pos_mk, inorm_eq]; simp [e]⟩
  by_cases m : z ∈ tsupport b; swap
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono (by simp +contextual))
  replace m := sub (b.tsupport_eq ▸ m :)
  have : ContDiffAt ℝ ∞ mixedEmbedding.norm z := contDiffAt_prod fun w _ => .pow (f := fun z => mixedEmbedding.normAtPlace w z) (by
    have n := mixedEmbedding.norm_ne_zero_iff.1 m w
    obtain h | h := w.isReal_or_isComplex
    · simp only [mixedEmbedding.normAtPlace_apply_of_isReal h] at n ⊢; exact .norm ℝ (n := ∞) (f := fun z : mixedSpace F => z.1 ⟨w, h⟩) (by fun_prop) (norm_ne_zero_iff.1 n)
    · simp only [mixedEmbedding.normAtPlace_apply_of_isComplex h] at n ⊢; exact .norm ℂ (n := ∞) (f := fun z : mixedSpace F => z.2 ⟨w, h⟩) (by fun_prop) (norm_ne_zero_iff.1 n)) _
  exact b.contDiffAt.smul (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt _
    ((this.mul contDiffAt_const).log (mul_ne_zero m (right_ne_zero_of_mul (inorm_eq y ▸ (inorm_pos y).ne')))).neg)).cexp

namespace Twist
variable (X : Twist f)

theorem W_near (b : Base R φ) {u} (h : Near X.𝔠 u) (y) : W φ (diagonalGL (y * u) 1) = W φ (diagonalGL y 1) := by
  have := Near.mem ⟨h.1, fun v => (h.2 v).imp_right (X.le v).trans'⟩ .one
  simp only [W_apply, show diagonalGL (y * u) 1 = diagonalGL y 1 * diagonalGL u 1 by rw [diagonalGL_mul, mul_one], ← mul_assoc, b.right _ this]

theorem exists_point (m : IsVector f X.S φ) (n : W φ (diagonalGL y 1) ≠ 0) : ∃ y ∈ unitsOff X.S, W φ (diagonalGL (y / different F) 1) ≠ 0 := by
  rw [← mul_div_cancel_right y (different F)] at n
  generalize y * different F = y at n
  obtain ⟨𝔫, ⟨z, p⟩, e⟩ := exists_ideal_off (X.support m n)
  have u : y / ideleOf 𝔫 ∈ unitsOff X.S := fun v o => by simp [div_eq_mul_inv, e v o, norm_ideleOf z, (absAt_pos ..).ne']
  refine ⟨_, u, right_ne_zero_of_mul ((X.factor m u z p).symm.trans_ne ?_)⟩
  simpa [n, Ideal.absNorm_eq_zero_iff]

theorem exists_bump (b : Base R φ) (o : y₀ ∈ unitsOff X.S) {U : Set (mixedSpace F)ˣ} (n : U ∈ 𝓝 1) : ∃ φ' ∈ translates R X.S, ∃ h : Idele F → ℝ, 0 ≤ h ∧ h y₀ ≠ 0 ∧
    (∀ s y, X.kirillovIntegrand φ' s y = h y * X.kirillovIntegrand φ s y) ∧ ∀ s, ∀ y ∈ unitsOff X.S, X.kirillovIntegrand φ' s y ≠ 0 → ∃ t ∈ U, ∃ u, Near X.𝔠 u ∧ y₀ * archIdele t * u = y := by
  let a : Idele F →* (mixedSpace F)ˣ := Units.map arch.toMonoidHom
  obtain ⟨V, sub, c, d, r, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) ((Units.isOpenMap_val.comp (isOpenMap_mul_left (a (y₀ / different F)))).image_mem_nhds n)
  obtain ⟨_, -, h⟩ := exists_multiplier (R := R) (Complex.ofRealCLM.contDiff.comp d) (c.comp_left rfl) 0 0
  obtain ⟨φ₁, -, e, b₁, -⟩ := h b.has
  obtain ⟨φ', m, h, p, ne, eq⟩ := exists_finite_cutoff (b₁ b rfl) X.S (y₀ / different F).1 fun v => mul_pos (norm_ev_pos v (y₀ / different F)) (absAt_pos v X.𝔠)
  refine ⟨φ', m, fun y => h (y / different F).1 * V (arch (y / different F).1), fun y => mul_nonneg (p _) (r ⟨_, rfl⟩).1,
    mul_ne_zero ne (ne_zero_of_eq_one (by rwa [Function.comp, mul_one] at one)), fun s y => by simp only [kirillovIntegrand, (eq _).1, e, Complex.ofReal_mul, mul_assoc]; rfl, fun s y u z => ?_⟩
  replace z := left_ne_zero_of_mul z
  have near := (eq _).2 z
  rw [(eq _).1, e] at z
  obtain ⟨t, m, k⟩ := sub (subset_tsupport _ (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul z))))
  obtain ⟨w, rfl⟩ := mul_left_surjective (y₀ * archIdele t) y
  rw [show y₀ * archIdele t * w / different F = y₀ / different F * archIdele t * w by simp only [div_mul_eq_mul_div]] at k near
  generalize y₀ / different F = x at k near
  refine ⟨t, m, w, ⟨(a x * t).mul_right_inj.1 (by simpa [a] using k.symm), fun v => ?_⟩, rfl⟩
  by_cases i : v ∈ X.S
  · have l : ‖ev v w.1 - 1‖ < absAt v X.𝔠 := lt_of_mul_lt_mul_left (by simpa [← mul_sub_one] using near v i) (norm_ev_pos v x).le
    exact ⟨by simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := ev v w.1) (y := -1) (lt_max_of_lt_right (by
      simpa [sub_eq_add_neg] using l.trans_le (absAt_le_one ..))), l.le⟩
  have e : ‖ev v w.1‖ = 1 := by simpa [o v i] using u v i
  exact ⟨e, (norm_sub_le_max ..).trans (by simp [e, X.one i])⟩

theorem exists_good (b : Base R φ) (n : W φ (diagonalGL y 1) ≠ 0) (s τ : ℂ) : ∃ φ ∈ translates R X.S, X.zeta φ s ≠ 0 ∧ Differentiable ℂ (X.zeta φ) ∧
    ∃ V : mixedSpace F → ℂ, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ ∀ z, ∀ y ∈ unitsOff X.S, V (arch (y / different F).1) * X.kirillovIntegrand φ (z + τ) y = X.kirillovIntegrand φ z y := by
  obtain ⟨y₀, o, n⟩ := X.exists_point (b.has.mono X.S.empty_subset).1 n
  replace n : X.kirillovIntegrand φ s y₀ ≠ 0 := mul_ne_zero n (X.quasi_ne _ _)
  obtain ⟨V, d, c, pow⟩ := exists_power (y₀ / different F) τ
  obtain ⟨K, k, nhds⟩ := exists_compact_mem_nhds (1 : (mixedSpace F)ˣ)
  have re : ∀ᶠ t in 𝓝 1, 0 < (X.kirillovIntegrand φ s (y₀ * archIdele t) / X.kirillovIntegrand φ s y₀).re :=
    ((Complex.continuous_re.comp (((X.kirillov_continuous_heckeIntegrand φ s).comp (continuous_archIdele.const_mul y₀)).div_const _)).tendsto 1).eventually_const_lt (by simp [n])
  obtain ⟨φ', m, h, p, ne, eq, sup⟩ := X.exists_bump b o (pow.and (re.and nhds))
  have i z : IntegrableOn (X.kirillovIntegrand φ' z) (unitsOff X.S) := ((X.kirillov_continuous_heckeIntegrand ..).continuousOn.integrableOn_compact
    ((k.image (continuous_archIdele.const_mul y₀)).mul (isCompact_level (N := 1)))).of_forall_sdiff_eq_zero measurableSet_unitsOff fun y m => not_not.1 fun n =>
      let ⟨t, h, u, l, e⟩ := sup z y m.1 n; m.2 ⟨_, ⟨t, h.2.2, rfl⟩, u, l.level, e⟩
  refine ⟨φ', m, fun z => ?_, fun _ => X.differentiableAt_mellin continuous_shift.measurable (.of_forall i), V, d, c, fun z y u => ?_⟩
  · refine ((setIntegral_pos_iff_support_of_nonneg_ae (f := fun y => (X.kirillovIntegrand φ' s y / X.kirillovIntegrand φ s y₀).re) (ae_restrict_of_forall_mem measurableSet_unitsOff fun y u => ?_)
      ((i s).div_const _).re).2 (((Complex.continuous_re.comp ((X.kirillov_continuous_heckeIntegrand ..).div_const _)).isOpen_support.inter isOpen_unitsOff).measure_pos _
        ⟨y₀, by simpa [eq, n], o⟩)).ne' ((integral_re ((i s).div_const _)).trans (by rw [integral_div, ← zeta, z]; simp))
    by_cases z : X.kirillovIntegrand φ' s y = 0; simp [z]
    obtain ⟨t, m, w, l, rfl⟩ := sup s y u z
    have (y : Idele F) : X.kirillovIntegrand φ s (y * w) = X.kirillovIntegrand φ s y := by rw [kirillovIntegrand, mul_div_right_comm, X.W_near b l]; simp [kirillovIntegrand, quasi, X.kills l, l.pos_eq]
    simp only [eq, this, mul_div_assoc, Complex.re_ofReal_mul]; exact mul_nonneg (p _) m.2.1.le
  rw [kirillovIntegrand, quasi_add, mul_left_comm (W _ _), ← kirillovIntegrand]
  by_cases n : X.kirillovIntegrand φ' z y = 0; simp [n]
  obtain ⟨t, m, w, l, rfl⟩ := sup z y u n
  rw [mul_div_right_comm, mul_div_right_comm, Units.val_mul, map_mul, l.1, mul_one, m.1, QuotientGroup.mk_mul _ _ w, pos_mul, l.pos_eq, ← mul_assoc, ← Complex.exp_add]; simp

theorem exists_L : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasSum (fun 𝔫 => X.coeff 𝔫 / (𝔫.absNorm : ℂ) ^ s) (L s) := by
  obtain ⟨R, _, m, e, y, n⟩ := exists_space f
  choose φ m n d _ using fun s => X.exists_good ⟨m, e.right⟩ n s 0
  replace m s := (has_of_mem (m s)).1
  have p s := X.differentiable_period (m s)
  refine ⟨fun s => X.period (φ s) s / X.zeta (φ s) s, fun s => ((p s s).div (d s s) (n s)).congr_of_eventuallyEq ?_,
    fun s l => by simpa [n s] using (X.hasSum_period (m s) l).div_const (X.zeta (φ s) s)⟩
  filter_upwards [(d s s).continuousAt.eventually_ne (n s)] with z ne
  exact (div_eq_div_iff (n z) ne).2 (eq_of_far ((p z).mul (d s)) ((p s).mul (d z)) _
    (fun w l => ((X.hasSum_period (m z) l).mul_right _).unique (((X.hasSum_period (m s) l).mul_right _).congr_fun fun _ => mul_right_comm ..)) z)

def L : ℂ → ℂ := X.exists_L.choose
theorem entire : Differentiable ℂ X.L := X.exists_L.choose_spec.1
theorem hasSum (l : 3 / 2 < s.re) : HasSum (fun 𝔫 => X.coeff 𝔫 / (𝔫.absNorm : ℂ) ^ s) (X.L s) := X.exists_L.choose_spec.2 s l

theorem period_eq (m : IsVector f X.S φ) (l : 1 / 2 < s.re) : X.period φ s = X.L s * X.zeta φ s :=
  eqOn_of_far (X.differentiable_period m).differentiableOn (X.entire.differentiableOn.mul (X.differentiable_zeta m)) (by norm_num)
    (fun _ l => (X.hasSum_period m l).unique ((X.hasSum l).mul_right _)) l

theorem growth (s) {τ : ℂ} (r : τ.re = 0) : ∀ᶠ p : ℝ × ℂ in atTop ×ˢ 𝓝 s, ∀ k : ℕ, ‖X.L (p.2 + k * τ)‖ ≤ p.1 ^ k * p.1 := by
  obtain ⟨R, _, m, e, y, n⟩ := exists_space f
  obtain ⟨φ, m, ne, d, V, sm, c, e⟩ := X.exists_good ⟨m, e.right⟩ n s τ
  obtain ⟨n, M, M₀, small⟩ := exists_small (has_of_mem m).1 (A := |1 / 2 - s.re| + 2) (by positivity)
  obtain ⟨C, C₀, step⟩ := exists_multiplier (R := R) sm c (|1 / 2 - s.re| + 2) n
  have (k : ℕ) : ∃ φ', R.Has X.S φ' ∧ Small (|1 / 2 - s.re| + 2) n (C ^ k * M) φ' ∧ ∀ z, ∀ y ∈ unitsOff X.S, X.kirillovIntegrand φ' (z + k * τ) y = X.kirillovIntegrand φ z y := by
    refine k.rec ⟨φ, has_of_mem m, by simpa using small⟩ fun k ⟨_, m, h, eq⟩ => ?_
    obtain ⟨φ', m, w, -, l⟩ := step m
    refine ⟨φ', m, by rw [pow_succ', mul_assoc]; exact l _ (by positivity) h, fun z y u => ?_⟩
    rw [← e z y u, ← eq _ y u, kirillovIntegrand, w, kirillovIntegrand, mul_assoc]; congr 3; push_cast; ring
  have near := ((continuousAt_const (y := M * ∫ c : Class F, Real.exp (-|pos c|))).div (d s).continuousAt.norm (norm_ne_zero_iff.2 ne)).eventually_le_const (lt_add_one _)
  filter_upwards [(eventually_ge_atTop C).prod_mk ((d s).continuousAt.eventually_ne ne), (eventually_ge_atTop ((M * ∫ c : Class F, Real.exp (-|pos c|)) / ‖X.zeta φ s‖ + 1)).prod_mk near,
    ((Continuous.tendsto (f := fun z : ℂ => |1 / 2 - z.re| + 1) (by fun_prop) s).eventually_le_const (add_lt_add_right one_lt_two _)).prod_inr _] with ⟨D, z⟩ ⟨a, ne⟩ b l k
  obtain ⟨φ', m, h, e⟩ := this k
  have eq (z) : X.zeta φ' (z + k * τ) = X.zeta φ z := setIntegral_congr_fun measurableSet_unitsOff (e z)
  have := X.differentiable_period m.1; have := X.entire
  have le := (X.period_le (s := z + k * τ) h (by positivity) (by simpa [r] using l)).2
  rw [eq_of_far (L := fun z => X.period φ' (z + k * τ)) (M := fun z => X.L (z + k * τ) * X.zeta φ z) (by fun_prop) (by fun_prop) (1 / 2)
    fun z l => by rw [X.period_eq m.1 (by simpa [r] using l), eq], norm_mul, ← le_div_iff₀ (norm_pos_iff.2 ne), mul_assoc, mul_div_assoc] at le
  exact le.trans (mul_le_mul (by gcongr) (b.2.trans b.1) (by positivity) (pow_nonneg (C₀.trans a) _))

theorem tame (a b) : Twists.Tame X.L a b := by
  have h {τ : ℂ} (r : τ.re = 0) := (Eventually.curry (((isCompact_Icc (a := a) (b := b)).reProdIm (isCompact_Icc (a := 0) (b := 1))).mem_prod_nhdsSet_of_forall
    fun s _ => X.growth s r)).mono fun _ h => h.self_of_nhdsSet
  obtain ⟨C, one, up, down⟩ := ((eventually_ge_atTop 1).and ((h Complex.I_re).and (h (τ := -.I) (by simp)))).exists
  refine .of_le X.entire.differentiableOn C C.log fun s m => le_trans (b := C ^ ⌊s.im⌋.natAbs * C) ?_ ?_
  · have i : s - ⌊s.im⌋ * .I ∈ Set.Icc a b ×ℂ Set.Icc 0 1 := by simpa [Complex.mem_reProdIm, (Int.fract_lt_one _).le] using m
    obtain ⟨k, e | e⟩ := ⌊s.im⌋.eq_nat_or_neg
    · simpa [e] using up _ i k
    · simpa [e] using down _ i k
  have := Real.log_nonneg one
  rw [mul_comm, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; gcongr
  grw [← le_self_pow₀ (by simp) two_ne_zero, ← Complex.abs_im_le_norm, Nat.cast_natAbs, Int.cast_abs, abs_le]
  constructor <;> linarith [Int.floor_le s.im, Int.lt_floor_add_one s.im, le_abs_self s.im, neg_abs_le s.im]

end Automorphic.Standard.Twist
