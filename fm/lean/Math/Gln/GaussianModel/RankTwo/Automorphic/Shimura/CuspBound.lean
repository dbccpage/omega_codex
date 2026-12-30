import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Sobolev
import Gln.GaussianModel.RankTwo.Automorphic.Shimura.HilbertWaveEquationVectors
import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Local.Main
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Cusp

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F] {v : Place F} {X Y : Tensor F} {g : GA F} {c : ℕ →₀ ℂ}
open scoped ENNReal

variable (v c X Y) in
def cross : GA F → ℂ := form (c.support.sigma (digits v)) (fun i => c i.1 * (√(pnorm v : ℝ) : ℂ)⁻¹ ^ (3 * i.1)) (fun i => X.piece v i.1 i.2) fun i => Y.piece v i.1 i.2

@[fun_prop] theorem continuous_cross : Continuous (cross v X Y c) := continuous_form ..

theorem cross_eq : cross v X X c g = quad (fun n m => (√(pnorm v : ℝ) : ℂ)⁻¹ ^ (3 * (n + m)) * X.kernel v n m g) c := by
  simp only [cross, form, quad, Tensor.kernel, Finset.sum_sigma, Finset.mul_sum, map_mul, map_pow, map_inv₀, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_comm.trans ?_
  congr! 3; ring

theorem integrable_cross : Integrable (cross v X Y c) (slLaw F) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => (Tensor.integrable_density ..).const_mul _

theorem integral_cross : ∫ g, ‖cross v X X c g‖ ∂slLaw F = (quad (X.gram v) c).re := by
  have := Tensor.integrable_density (F := F)
  rw [← Complex.ofReal_re (∫ _, _ ∂_), ← integral_complex_ofReal,
    integral_congr_ae (f := fun g => (‖cross v X X c g‖ : ℂ)) (g := cross v X X c) (ae_det_slLaw.mono fun g d => norm_form_self _ _ _ d)]
  simp (disch := intros; fun_prop) only [cross_eq, quad, Tensor.kernel, integral_finsetSum, integral_const_mul]; rfl

theorem Fit.isWave (h : Fit v X) : SatisfiesWaveEquation (pnorm v) (X.gram v) where
  symm n m := by rw [Tensor.gram, Finset.sum_comm]; simp [Tensor.gram, Tensor.conj_pair, add_comm]
  nonneg c := by rw [← integral_cross]; positivity
  wave := h.gram_wave_equation
  growth := ⟨2 * ‖X.pair X‖, fun n => by
    have p := pnorm_pos v
    grw [Tensor.gram, norm_mul, norm_sum_le, norm_sum_le, Tensor.norm_pair_le (X.piece ..)]
    rw [show 3 * (n + n) = 2 * (3 * n) by ring, pow_mul]
    simp [Tensor.piece, Tensor.pair_act, card_digits]
    apply le_of_eq; field_simp; ring⟩

variable (v) in
def energies : AddSubmonoid ((ℕ →₀ ℂ) → GA F → ℝ≥0∞) := .closure {fun c g => ‖cross v X X c g‖ₑ | (X) (_ : Fit v X)}

theorem Fit.mem (h : Fit v X) : (fun c g => ‖cross v X X c g‖ₑ) ∈ energies v := AddSubmonoid.subset_closure ⟨X, h, rfl⟩

theorem energies_spec {P} (m : P ∈ energies v) : (∀ c, Measurable (P c)) ∧ (∀ c, IsModular (P c)) ∧
    (∃ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ ∧ ∀ c g, ∀ k ∈ congruence 𝔫, k.det = 1 → P c (g * k) = P c g) ∧
      ∃ G, SatisfiesWaveEquation (pnorm v) G ∧ ∀ c, ∫⁻ g, P c g ∂slLaw F = .ofReal (quad G c).re := by
  induction m using AddSubmonoid.closure_induction with
  | mem P m =>
    obtain ⟨X, h, rfl⟩ := m
    exact ⟨fun _ => continuous_cross.measurable.enorm, fun c γ d g => congrArg enorm (modular_form _ _ _ _ γ d g),
      h.kernel_right.imp fun _ => .imp_right fun e c g k m d => by simp only [cross_eq, e _ _ g k m d], _, h.isWave,
      fun c => by rw [← integral_cross, ofReal_integral_norm_eq_lintegral_enorm integrable_cross]⟩
  | zero => exact ⟨fun _ => measurable_const, fun _ _ _ _ => rfl, ⟨⊤, by simp⟩, 0, .zero, by simp [quad]⟩
  | add P Q _ _ p q =>
    obtain ⟨a, b, ⟨𝔪, m, r⟩, G, w, e⟩ := p
    obtain ⟨a', b', ⟨𝔫, n, r'⟩, G', w', e'⟩ := q
    have le {𝔪 𝔫 : Ideal (𝓞 F)} (m : 𝔪 ≠ ⊥) (n : 𝔫 ≠ ⊥) : congruence (𝔪 * 𝔫) ≤ congruence 𝔪 := fun k i => mem_congruence.2 <| (mem_congruence.1 i).imp_right
      fun i v => localLevel_mono ((absAt_mul m n).trans_le (mul_le_of_le_one_right (absAt_pos ..).le (absAt_le_one ..))) (i v)
    refine ⟨fun c => (a c).add (a' c), fun c γ d g => congrArg₂ (· + ·) (b c γ d g) (b' c γ d g),
      ⟨𝔪 * 𝔫, mul_ne_zero m n, fun c g k i d => congrArg₂ (· + ·) (r c g k (le m n i) d) (r' c g k (le n m (mul_comm 𝔪 𝔫 ▸ i)) d)⟩, _, w.add w', fun c => ?_⟩
    rw [quad_add, Complex.add_re, ENNReal.ofReal_add (w.nonneg c) (w'.nonneg c), ← e, ← e']
    exact lintegral_add_left (a c) _

theorem energies_step {f} (m : f ∈ energies v) (e) : ∃ P ∈ energies v, ∀ c g, g.det = 1 → f c g ≤ ∫⁻ t : ℝ in .Ioc 0 1, P c (g * lower (t • e)) := by
  induction m using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨P, m, a⟩ := p
    obtain ⟨Q, n, b⟩ := q
    exact ⟨_, add_mem m n, fun c g d => (add_le_add (a c g d) (b c g d)).trans (le_lintegral_add ..)⟩
  | mem _ m =>
    obtain ⟨X, h, rfl⟩ := m
    obtain ⟨n, z, D, a, r⟩ := exists_derivative v e
    refine ⟨_, add_mem h.mem (sum_mem (t := .univ) fun i _ => nsmul_mem (add_mem h.mem ((a i).derivativePreserves h).mem) (2 * ⌈‖z i‖₊⌉₊)), fun c g d => ?_⟩
    have := sobolev_line (u := fun t => cross v X X c (g * lower (t • e)))
      (w := fun t => ∑ i, (z i * cross v (D i X) X c (g * lower (t • e)) + conj (z i) * cross v X (D i X) c (g * lower (t • e)))) (fun t => ?_) (by fun_prop)
    · rw [zero_smul, lower_zero, mul_one] at this
      refine this.trans (lintegral_mono fun t => ?_)
      have d : (g * lower (t • e)).det = 1 := by simp [d]
      generalize g * lower (t • e) = g at d ⊢
      have l (X Y) : ‖cross v X Y c g‖ₑ ≤ ‖cross v X X c g‖ₑ + ‖cross v Y Y c g‖ₑ := ENNReal.coe_le_coe (r := ‖_‖₊) (q := ‖_‖₊ + ‖_‖₊) |>.2 (norm_form_le _ _ _ _ d)
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      grw [enorm_sum_le]; gcongr with i
      grw [enorm_add_le, enorm_mul, enorm_mul, l (D i X) X, l X (D i X), RCLike.enorm_conj, show ‖z i‖ₑ ≤ ⌈‖z i‖₊⌉₊ from ENNReal.coe_le_coe.2 (Nat.le_ceil _)]
      apply le_of_eq; rw [nsmul_eq_mul]; push_cast; ring
    · refine (HasDerivAt.fun_sum fun i _ => .fun_sum fun j _ =>
        (r (X.piece v i.1 i.2) (X.piece v j.1 j.2) (h.smooth.right _) (h.smooth.right _) g t).const_mul _).congr_deriv ?_
      have (i : Fin n) (n x) : D i (X.piece v n x) = (D i X).piece v n x := (a i).act h (by simp) (by simp)
      simp only [cross, form, this, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm_cycle]; congr! 3; ring

namespace Tensor

theorem continuous_value (X : Tensor F) (t) : Continuous fun x => (X.act x t).value := by
  have f := (X.test.chirp 0 t).finite
  have (x : Adele F) : ∑' a : F, (X.act x t).Φ (algebraMap F _ a) = ∑ a ∈ f.toFinset, chirp x t X.Φ (algebraMap F _ a) := tsum_eq_sum (by simp [chirp])
  simp only [value, this]
  exact .mul (X.φ.continuous.comp ((Matrix.GeneralLinearGroup.continuous_upperRightHom.mul_const _).const_mul 1)) 
    (continuous_finsetSum _ fun _ _ => .fun_mul (continuous_coe_psi.comp' (.fun_neg (continuous_mul_const _))) continuous_const)

theorem periodic_value (X : Tensor F) (t) : Periodic fun x => (X.act x t).value := fun a x => by
  refine congrArg₂ (· * ·) ?_ (tsum_congr fun b => ?_)
  · simp only [act_φ, Vectors.rightBy_apply, one_mul, borelGL]
    rw [AddChar.map_add_eq_mul, ← map_upper, mul_assoc, X.modular _ (det_upper a)]
  · simp only [act_Φ, chirp]
    rw [add_mul, neg_add, ← psi_mul_psi, ← map_pow, ← map_mul, ← map_neg, psi_algebraMap, Circle.coe_one, one_mul]

theorem const_piece (X : Tensor F) (n x t) : (X.piece v n x).const t = X.const (t * primeIdele v ^ n) := by
  simp only [const, piece, act_act]
  exact (X.periodic_value _).integral_add _

theorem const_le (X : Tensor F) (t : Idele F) :
    ENNReal.ofReal (inorm t) * ‖∑ n ∈ c.support, c n * (√(pnorm v : ℝ) ^ n * X.const (t * primeIdele v ^ n))‖ₑ ^ 2 ≤ ∫⁻ x in domain F, ‖cross v X X c (borelGL x t)‖ₑ := by
  simp only [cross, form_borel, enorm_mul, RCLike.enorm_conj, ← sq]
  rw [lintegral_const_mul' _ _ enorm_ne_top, ← ofReal_norm (inorm t : ℂ), Complex.norm_of_nonneg (inorm_pos t).le]
  have j {f : Adele F → ℂ} (c : Continuous f) : ‖∫ x in domain F, f x‖ₑ ^ 2 ≤ ∫⁻ x in domain F, ‖f x‖ₑ ^ 2 := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (domain F)) .two_two c.measurable.enorm.aemeasurable (aemeasurable_const (b := 1))
    grw [enorm_integral_le_lintegral_enorm]
    simpa [ENNReal.le_rpow_inv_iff] using this
  grw [← j (continuous_finsetSum _ fun _ _ => (continuous_value ..).const_mul _)]
  rw [integral_finsetSum _ fun _ _ => integrableOn_domain ((continuous_value ..).const_mul _)]
  simp only [integral_const_mul, ← const.eq_1, const_piece, Finset.sum_sigma, Finset.sum_const, card_digits]
  apply le_of_eq; congr! 4 with n
  have : (√(pnorm v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pnorm_pos v)).ne'
  rw [nsmul_eq_mul, Nat.cast_pow, show (pnorm v : ℂ) = √(pnorm v : ℝ) ^ 2 by norm_cast; simp, inv_pow]; field_simp; ring

end Tensor

def profile (a : Class F → ℂ) (y : Class F) : ℂ := Real.exp (-pos y / 2) * a y⁻¹

theorem Fit.exists_lintegral_profile_le_quad (h : Fit v X) {a : Class F → ℂ} (e : ∀ t : Idele F, X.const t = a t) (T : ℝ) : ∃ G, SatisfiesWaveEquation (pnorm v) G ∧ ∀ c : ℕ →₀ ℂ,
    ∫⁻ y in {y | T ≤ pos y}, ‖∑ n ∈ c.support, c n * profile a (y / primeClass v ^ n)‖ₑ ^ 2 ≤ .ofReal (quad G c).re := by
  obtain ⟨P, i, A, R, l⟩ := sobolev (M := (energies v).carrier) (fun _ m => (energies_spec m).1) (fun _ => energies_step) h.mem
  obtain ⟨m, o, ⟨𝔫, n, r⟩, -⟩ := energies_spec i
  obtain ⟨B, b⟩ := lintegral_cusp_le n T R
  obtain ⟨G, w, q⟩ := (energies_spec ((energies v).nsmul_mem i ⌈A * B⌉₊)).2.2.2
  refine ⟨G, w, fun c => ?_⟩
  rw [← q]; simp only [Pi.smul_apply]; simp only [nsmul_eq_mul]
  grw [lintegral_const_mul _ (m c), ← show (A * B : ℝ≥0∞) ≤ ⌈A * B⌉₊ by exact_mod_cast Nat.le_ceil _, mul_assoc,
    ← b _ (m c) (o c) fun g k _ d i => r c g k i d, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun y => ?_
  simp only [lintegralConstantTerm, ← mul_assoc (Matrix.GeneralLinearGroup.upperRightHom _)]
  have k := (m c).fun_comp (((Matrix.GeneralLinearGroup.continuous_upperRightHom.comp' continuous_snd).mul_const (diagonalGL y.out⁻¹ y.out)).fun_mul
    (continuous_lower.comp' continuous_fst)).measurable
  rw [mul_left_comm, lintegral_lintegral_swap (by exact k.aemeasurable), ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have := (X.const_le y.out⁻¹).trans (lintegral_mono fun x => l c _ (det_borelGL ..))
  simp only [borelGL, inv_inv, lower] at this
  grw [← this, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [show Real.exp (-2 * pos y) * inorm y.out⁻¹ = ‖(Real.exp (-pos y / 2) : ℂ)‖ ^ 2 by
    rw [inorm_eq_exp, Complex.norm_real]; simp [sq, ← Real.exp_add]; ring, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← mul_pow, ← enorm_mul, Finset.mul_sum]
  apply le_of_eq; congr! 3 with n
  rw [profile, show -pos (y / primeClass v ^ n) / 2 = -pos y / 2 + n * (Real.log (pnorm v) / 2) by simp; ring, Real.exp_add, Real.exp_nat_mul,
    Real.exp_half (Real.log _), Real.exp_log (pnorm_pos v), e, inv_div, div_eq_inv_mul _ y]
  simp [primeClass]; ring

end Automorphic.Shimura
