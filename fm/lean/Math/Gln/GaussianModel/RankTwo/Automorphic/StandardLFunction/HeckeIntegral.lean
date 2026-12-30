import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.WhittakerCutoff
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.TateConvergence

noncomputable section
namespace Automorphic.Standard
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate Vectors
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (map upperRightHom)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {φ : Fn F} {𝔠 : Ideal (𝓞 F)} {u y : Idele F} {s : ℂ} {v : Place F}

def Near (𝔠 : Ideal (𝓞 F)) (u : Idele F) : Prop := arch u.1 = 1 ∧ ∀ v, ‖ev v u.1‖ = 1 ∧ ‖ev v u.1 - 1‖ ≤ absAt v 𝔠

theorem Near.one : Near 𝔠 1 := by simp [Near, (absAt_pos ..).le]

theorem Near.inv (h : Near 𝔠 u) : Near 𝔠 u⁻¹ := ⟨by simpa [h.1] using congrArg arch u.mul_inv |>.symm.trans (map_mul ..) |>.symm, fun v => ⟨by simp [h.2 v], by
  rw [← one_mul ‖_‖, ← (h.2 v).1, ← norm_mul, mul_sub_one, ← map_mul, u.mul_inv, map_one, norm_sub_rev]; exact (h.2 v).2⟩⟩

theorem Near.level (h : Near 𝔠 u) : u ∈ level F 1 := mem_level.2 ⟨h.1, fun v => ⟨(h.2 v).1, by simpa using (h.2 v).2.trans (absAt_le_one ..)⟩⟩
theorem Near.pos_eq (h : Near 𝔠 u) : pos (u : Class F) = 0 := pos_of_U ⟨u, h.level, rfl⟩

theorem Near.mem (h : Near 𝔠 u) (k : Near 𝔠 y) : diagonalGL u y ∈ congruence 𝔠 := by
  have key {u y} (h : Near 𝔠 u) (k : Near 𝔠 y) (v) : ∀ i j, ‖((map (ev v) (diagonalGL u y)).1 - 1) i j‖ ≤ absAt v 𝔠 := by
    simp [h.2 v, k.2 v, (absAt_pos ..).le]
  exact mem_congruence.2 ⟨by ext : 1; simp [h.1, k.1, Matrix.one_fin_two], fun v => ⟨key h k v, by rw [← map_inv, diagonalGL_inv]; exact key h.inv k.inv v⟩ |> mem_localLevel.2⟩

structure Twist (f : Eigenform F) where
  𝔠 : Ideal (𝓞 F)
  ne : 𝔠 ≠ ⊥
  le (v : Place F) : absAt v 𝔠 ≤ absAt v f.level
  χ : Class F →ₜ* Circle
  kills {u : Idele F} : Near 𝔠 u → χ u = 1

theorem integrable_exp_pos : Integrable fun c : Class F => Real.exp (-|pos c|) := by
  refine (Facts.measurePreserving_pos.integrable_comp (g := fun x => Real.exp (-|x|)) (by fun_prop)).2 ?_
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := 0)]
  exact ((integrableOn_exp_Iic 0).congr_fun (fun x m => by simp [abs_of_nonpos m.out]) measurableSet_Iic).union
    ((integrableOn_exp_neg_Ioi 0).congr_fun (fun x m => by simp [abs_of_pos m.out]) measurableSet_Ioi)

namespace Twist
variable (X : Twist f)

def S := primeFactors X.𝔠
theorem mem_S : v ∈ X.S ↔ v.asIdeal ∣ X.𝔠 := mem_primeFactors X.ne
theorem one (n : v ∉ X.S) : absAt v X.𝔠 = 1 := absAt_eq_one (mt X.mem_S.2 n)
theorem out (v) (n : v ∉ X.S) : ¬v.asIdeal ∣ f.level := (absAt_eq_one_iff f.level_ne_bot).1 ((absAt_le_one ..).antisymm (X.one n ▸ X.le v))

def quasi (s : ℂ) (c : Class F) : ℂ := X.χ c * Complex.exp ((1 / 2 - s) * pos c)

theorem quasi_mul (s c d) : X.quasi s (c * d) = X.quasi s c * X.quasi s d := by simp [quasi, mul_add, Complex.exp_add, mul_mul_mul_comm]
theorem quasi_add (s z c) : X.quasi (s + z) c = Complex.exp (-z * pos c) * X.quasi s c := by rw [quasi, quasi, mul_left_comm, ← Complex.exp_add]; ring_nf
theorem norm_quasi (s c) : ‖X.quasi s c‖ = Real.exp ((1 / 2 - s.re) * pos c) := by simp [quasi, Complex.norm_exp]
theorem quasi_ne (s c) : X.quasi s c ≠ 0 := by simp [quasi]
@[fun_prop] theorem continuous_quasi (s) : Continuous (X.quasi s) := (continuous_subtype_val.comp X.χ.continuous).mul (by fun_prop)

theorem differentiableAt_mellin {Y} [MeasurableSpace Y] {μ : Measure Y} {G : Y → ℂ} {c : Y → Class F} (m : Measurable c)
    (i : ∀ᶠ z in 𝓝 s, Integrable (fun y => G y * X.quasi z (c y)) μ) : DifferentiableAt ℂ (fun z => ∫ y, G y * X.quasi z (c y) ∂μ) s := by
  obtain ⟨ε, p, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 i
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z y => -pos (c y) * (G y * X.quasi z (c y))) (Metric.ball_mem_nhds s (half_pos p)) (i.mono fun _ => And.left)
    i.self_of_nhds (.mul (Measurable.aestronglyMeasurable (f := fun y => -(pos (c y) : ℂ)) (by fun_prop)) i.self_of_nhds.1) (.of_forall fun y z l => ?_)
    (((h (x := s + ε) (by simp [abs_of_pos p])).norm.add (h (x := s - ε) (by simp [abs_of_pos p])).norm).div_const (ε / 2))
    (.of_forall fun y z _ => (((((hasDerivAt_id' z).const_sub _).mul_const _).cexp.const_mul _).const_mul _).congr_deriv (by rw [quasi]; ring))).2.differentiableAt
  replace l := abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_ball_iff_norm.1 l).le)
  simp only [Pi.add_apply, norm_mul, norm_quasi, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.sub_re, Complex.add_re, Complex.ofReal_re] at l ⊢
  rw [le_div_iff₀' (half_pos p), ← mul_assoc, mul_left_comm, ← mul_add]; gcongr
  grw [(le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (ε / 2 * _)), ← Real.exp_add]
  obtain ⟨e, n⟩ | ⟨e, n⟩ := abs_cases (pos (c y)) <;> rw [e]
  exacts [le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.2 (by nlinarith)), le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by nlinarith)) (by positivity)]

def period (φ : Fn F) (s : ℂ) : ℂ := ∫ c, φ (diagonalGL (classRep c) 1) * X.quasi s c

def kirillovIntegrand (φ : Fn F) (s : ℂ) (y : Idele F) : ℂ := W φ (diagonalGL (y / different F) 1) * X.quasi s (y / different F : Idele F)

def zeta (φ : Fn F) (s : ℂ) : ℂ := ∫ y in unitsOff X.S, X.kirillovIntegrand φ s y

def coeff (𝔫 : Ideal (𝓞 F)) : ℂ := Automorphic.coeff f X.S 𝔫 * X.χ (ideleOf 𝔫)

theorem continuous_torus (φ : Fn F) : Continuous fun y : Idele F => φ (diagonalGL y 1) :=
  φ.continuous.comp (continuous_diagonalGL (a := fun y => y) (d := fun _ => 1) continuous_id continuous_const)

theorem torus_le {A n M} (h : Small A n M φ) (p : 0 ≤ M) (l : |1 / 2 - s.re| + 1 ≤ A) (y : Idele F) :
    ‖φ (diagonalGL y 1) * X.quasi s y‖ ≤ M * Real.exp (-|pos (y : Class F)|) := by
  replace h := h y 0
  simp only [AddChar.map_zero_eq_one, map_one, mul_one, norm_zero, add_zero, one_pow] at h
  grw [norm_mul, h, norm_quasi, mul_assoc, ← Real.exp_add, ← l, le_abs_self (_ * pos _), abs_mul]; ring_nf; rfl

theorem period_le {A n M} (h : Small A n M φ) (p : 0 ≤ M) (l : |1 / 2 - s.re| + 1 ≤ A) :
    Integrable (fun c => φ (diagonalGL (classRep c) 1) * X.quasi s c) ∧ ‖X.period φ s‖ ≤ M * ∫ c : Class F, Real.exp (-|pos c|) := by
  have le c := X.torus_le h p l (classRep c)
  simp only [mk_classRep] at le
  have i := (integrable_exp_pos (F := F)).const_mul M
  exact ⟨i.mono' (((continuous_torus φ).measurable.comp measurable_classRep).mul (X.continuous_quasi s).measurable).aestronglyMeasurable (.of_forall le),
    (norm_integral_le_of_norm_le i (.of_forall le)).trans_eq (integral_const_mul ..)⟩

theorem integrable_period {S} (m : IsVector f S φ) (s) : Integrable fun c => φ (diagonalGL (classRep c) 1) * X.quasi s c :=
  let ⟨_, _, p, h⟩ := exists_small m (A := |1 / 2 - s.re| + 1) (by positivity); (X.period_le h p le_rfl).1

theorem differentiable_period {S} (m : IsVector f S φ) : Differentiable ℂ (X.period φ) := fun _ =>
  X.differentiableAt_mellin measurable_id (.of_forall (X.integrable_period m))

theorem continuous_shift : Continuous fun y : Idele F => ((y / different F : Idele F) : Class F) := continuous_quot_mk.comp (continuous_mul_const _)

theorem kirillov_continuous_heckeIntegrand (φ s) : Continuous (X.kirillovIntegrand φ s) := ((continuous_torus _).comp (continuous_mul_const _)).mul ((X.continuous_quasi s).comp continuous_shift)

variable (m : IsVector f X.S φ)
include m

theorem kirillov_exists_norm_heckeIntegrand_le_envelope (s : ℂ) : ∃ N ≠ 0, ∃ k : ℕ, Module.finrank ℚ F * (s.re - 1 / 2) < k ∧ ∃ C, ∀ y, ‖X.kirillovIntegrand φ s y‖ ≤ C * (envelope N k y.1 * inorm y ^ (s.re - 1 / 2)) := by
  obtain ⟨N, n, le⟩ := m.le_envelope (isCompact_singleton (x := diagonalGL (different F)⁻¹ 1))
  obtain ⟨k, l⟩ := exists_nat_gt (Module.finrank ℚ F * (s.re - 1 / 2))
  obtain ⟨C, -, le⟩ := le k
  simp only [Set.mem_singleton_iff, forall_eq, diagonalGL_mul, mul_one] at le
  refine ⟨N, n, k, l, C * ‖X.quasi s ((different F)⁻¹ : Idele F)‖, fun y => ?_⟩
  grw [kirillovIntegrand, div_eq_mul_inv, norm_mul, le, QuotientGroup.mk_mul, quasi_mul, norm_mul, X.norm_quasi s y, inorm_eq_exp, ← Real.exp_mul]; ring_nf; rfl

theorem kirillov_integrableOn_heckeIntegrand (l : 1 / 2 < s.re) : IntegrableOn (X.kirillovIntegrand φ s) (unitsOff X.S) :=
  let ⟨_, n, _, k, C, le⟩ := X.kirillov_exists_norm_heckeIntegrand_le_envelope m s
  ((integrableOn_envelope_rpow n (sub_pos.2 l) k).const_mul C).mono' (X.kirillov_continuous_heckeIntegrand ..).aestronglyMeasurable (.of_forall le)

theorem differentiable_zeta : DifferentiableOn ℂ (X.zeta φ) {s | 1 / 2 < s.re} := fun _ l =>
  (X.differentiableAt_mellin continuous_shift.measurable ((Complex.continuous_re.tendsto _).eventually_const_lt l |>.mono fun _ => X.kirillov_integrableOn_heckeIntegrand m)).differentiableWithinAt

theorem support (n : W φ (diagonalGL (y / different F) 1) ≠ 0) (v) (o : v ∉ X.S) : ‖ev v y.1‖ ≤ 1 := not_lt.1 fun l => n <| by
  simpa only [mul_one] using m.W_eq_zero (g := 1) (y := y / different F) o (X.out v o) (by simp) (by rwa [mul_div_cancel])

theorem factor (u : y ∈ unitsOff X.S) {𝔫} (n : 𝔫 ≠ ⊥) (p : ∀ v ∈ X.S, ¬v.asIdeal ∣ 𝔫) :
    √(𝔫.absNorm : ℝ) * W φ (diagonalGL (y * ideleOf 𝔫 / different F) 1) = Automorphic.coeff f X.S 𝔫 * W φ (diagonalGL (y / different F) 1) := by
  simpa only [mul_one, div_mul_eq_mul_div] using m.factor (g := 1) (y := y / different F) X.out (by simp) (by rwa [mul_div_cancel]) n arch_ideleOf
    (fun v m => ev_ideleOf_eq_one (p v m)) (norm_ideleOf n)

theorem hasSum_period (l : 3 / 2 < s.re) : HasSum (fun 𝔫 => X.coeff 𝔫 / (𝔫.absNorm : ℂ) ^ s * X.zeta φ s) (X.period φ s) := by
  obtain ⟨_, n, _, k, C, le⟩ := X.kirillov_exists_norm_heckeIntegrand_le_envelope m s
  have i := ((integrable_envelope_rpow n (by linarith) k).const_mul C).mono' (X.kirillov_continuous_heckeIntegrand ..).aestronglyMeasurable (.of_forall le)
  have : X.period φ s = ∫ y, X.kirillovIntegrand φ s y := by
    rw [← integral_mul_right_eq_self _ (different F), ← (integral_classSum (i.comp_mul_right _)).2]
    refine integral_congr_ae (.of_forall fun c => ?_)
    simpa only [classSum, kirillovIntegrand, mul_div_cancel_right, QuotientGroup.mk_mul, mk_diag, one_mul, mk_classRep, diagonalGL_mul] using
      ((m.hasSum (diagonalGL (classRep c) 1)).mul_right (X.quasi s c)).tsum_eq.symm
  rw [this]
  refine hasSum_factor i (fun y n => X.support m (left_ne_zero_of_mul n)) (fun 𝔫 h => ?_) fun 𝔫 n p y u => ?_
  · have n : 𝔫 ≠ ⊥ := by rintro rfl; simp [Complex.ne_zero_of_re_pos (s := s) (by linarith)] at h
    exact ⟨n, fun v m d => h (by simp [coeff, coeff_eq_zero f n m d])⟩
  have q := absNorm_pos n
  have e : X.quasi s (ideleOf 𝔫) = √(𝔫.absNorm : ℝ) * X.χ (ideleOf 𝔫) / (𝔫.absNorm : ℂ) ^ s := by
    rw [quasi, pos_mk, inorm_ideleOf n, Real.log_inv, neg_neg, sub_mul, Complex.exp_sub, Real.sqrt_eq_rpow, Real.rpow_def_of_pos q, Complex.cpow_def_of_ne_zero (mod_cast q.ne')]
    push_cast; ring_nf
  rw [kirillovIntegrand, kirillovIntegrand, coeff, congrArg (fun y : Idele F => X.quasi s y) (mul_div_right_comm ..), QuotientGroup.mk_mul, quasi_mul, e]
  linear_combination X.quasi s (y / different F : Idele F) * X.χ (ideleOf 𝔫) / (𝔫.absNorm : ℂ) ^ s * X.factor m u n p

end Automorphic.Standard.Twist
