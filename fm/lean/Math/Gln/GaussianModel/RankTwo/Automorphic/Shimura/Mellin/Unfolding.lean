import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.WhittakerDecay
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.TateConvergence
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.EulerProducts

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {T : Finset (Place F)} {φ : Vectors.Fn F} {Φ : Adele F → ℂ} {v : Place F} {s : ℂ} {y : Idele F}
open Vectors (W IsVector)

structure Cut (T : Finset (Place F)) (Φ : Adele F → ℂ) : Prop extends Test Φ where
  zero : Φ 0 = 0
  le (x) : ‖Φ x‖ ≤ 1
  mem {x} : Φ x ≠ 0 → x ∈ cube F 2
  off {v x y} : v ∉ T → arch x = arch y → (∀ w ≠ v, ev w x = ev w y) → ‖ev v x - ev v y‖ ≤ 1 → Φ x = Φ y

def torus (φ : Vectors.Fn F) (t : Idele F) : ℂ := W φ (diagonalGL t t⁻¹)

@[fun_prop] theorem continuous_torus : Continuous (torus φ) := by unfold torus; fun_prop

def integrand (φ : Vectors.Fn F) (Φ : Adele F → ℂ) (χ : Class F →ₜ* Circle) (s : ℂ) (t : Idele F) : ℂ :=
  Φ t.1 * torus φ t * χ t * Complex.exp ((1 - s) * pos (t : Class F))

theorem torus_eq (m : IsVector f T φ) (t) : torus φ t = (f.ω t : ℂ)⁻¹ * W φ (diagonalGL (t ^ 2) 1) := by
  simpa [diagonalGL_mul, sq, torus] using m.W_central t⁻¹ (diagonalGL (t * t) 1)

theorem central_diag (f : Eigenform F) (a : Fˣ) : f.ω (diag a) = 1 := by
  obtain ⟨g, n⟩ := Function.ne_iff.1 f.ne_zero
  have := f.left (diagonalGL a a) g
  rw [map_diagonalGL, f.central] at this
  exact Circle.ext ((mul_eq_right₀ n).1 this)

theorem mode_sq (m : IsVector f T φ) (a : Fˣ) (t) : mode (fun x => φ (borelGL x t)) (a ^ 2) = torus φ (diag a * t) := by
  have e := m.mode_eq (diagonalGL t t⁻¹) (a ^ 2)
  have c := m.W_central (diag a) (diagonalGL (diag a * t) (diag a * t)⁻¹)
  rw [diagonalGL_mul, map_pow, sq (diag a), one_mul, mul_assoc] at e
  rw [← torus, central_diag, Circle.coe_one, one_mul, diagonalGL_mul, mul_inv, mul_inv_cancel_left] at c
  exact e.trans c

theorem const_eq {X : Tensor F} (m : IsVector f T X.φ) (z : X.Φ 0 = 0) (t : Idele F) : X.const t = classSum (fun t => X.Φ t.1 * torus X.φ t) t := by
  have fin := finite_of_isCompact (X.test.chirp 0 t).compact
  have out (a) (n : a ∉ fin.toFinset) : X.Φ (t.1 * algebraMap F _ a) = 0 := by
    simpa [chirp] using image_eq_zero_of_notMem_tsupport (mt fin.mem_toFinset.2 n)
  have c : Continuous fun x => X.φ (borelGL x t) := X.φ.continuous.comp (Matrix.GeneralLinearGroup.continuous_upperRightHom.mul_const _)
  trans ∑' a : F, X.Φ (t.1 * algebraMap F _ a) * mode (fun x => X.φ (borelGL x t)) (a ^ 2)
  · rw [tsum_eq_sum (s := fin.toFinset) fun a n => by simp [out a n]]
    simp only [mode, ← integral_const_mul]
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_finsetSum _ fun a _ => integrableOn_domain (continuous_const.fun_mul (c.fun_mul
      (continuous_coe_psi.comp' (continuous_const_mul _).fun_neg))))
    simp only [Tensor.value]
    rw [tsum_eq_sum (s := fin.toFinset) fun a n => by simp [chirp, out a n], Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp [chirp]; ring_nf
  rw [classSum_mk, ← (Units.val_injective (α := F)).tsum_eq fun a n => ⟨.mk0 a (by rintro rfl; simp [z] at n), rfl⟩]
  exact tsum_congr fun a => by rw [mode_sq m, Units.val_mul, mul_comm t.1]; rfl

theorem valued_prime (v : Place F) : Valued.v (algebraMap F (v.adicCompletion F) (uniformiser v)) = WithZero.exp (-1 : ℤ) :=
  ((valued_algebraMap v _).trans (v.valuation_of_algebraMap _)).trans (intValuation_uniformiser v)

namespace Cut
variable (c : Cut T Φ) (χ : Class F →ₜ* Circle)
include c

theorem vanish (φ) : ∃ R, ∀ x, pos x < R → classSum (fun t => Φ t.1 * torus φ t) x = 0 := by
  refine ⟨-Real.log (2 ^ Module.finrank ℚ F), QuotientGroup.mk_surjective.forall.2 fun t l => ?_⟩
  rw [pos_mk, neg_lt_neg_iff, Real.log_lt_log_iff (by positivity) (inorm_pos t)] at l
  have z (a : Fˣ) : Φ (diag a * t).1 = 0 := by_contra fun n => l.not_ge (by simpa using inorm_le (c.mem n) ∅)
  simp only [classSum_mk, z, zero_mul, tsum_zero]

theorem integrable (φ) (l : 2 < s.re) : Integrable (integrand φ Φ χ s) := by
  obtain ⟨k, lt⟩ := exists_nat_gt (Module.finrank ℚ F * (s.re - 1))
  have := c.continuous
  refine ((integrable_envelope_rpow one_ne_zero (by linarith) lt).const_mul (3 ^ k * ‖φ‖)).mono'
    (Continuous.aestronglyMeasurable (by unfold integrand; fun_prop)) (.of_forall fun t => ?_)
  have le : ‖Φ t.1‖ ≤ 3 ^ k * envelope 1 k t.1 := by
    by_cases n : Φ t.1 = 0
    · rw [n, norm_zero, envelope]; positivity
    rw [envelope, ite_eq_left (by simpa using (c.mem n).2)]
    grw [c.le, (c.mem n).1]; norm_num
  have e : ‖Complex.exp ((1 - s) * pos (t : Class F))‖ = inorm t ^ (s.re - 1) := by
    rw [inorm_eq_exp, ← Real.exp_mul, Complex.norm_exp]; simp; ring_nf
  have p := inorm_pos t
  simp only [integrand, norm_mul, e, Circle.norm_coe, torus]
  grw [Vectors.W_le, le]; exact le_of_eq (by ring)

variable (m : IsVector f T φ) (b : ∀ v ∉ T, ¬v.asIdeal ∣ f.level ∧ ‖ev v (different F).1‖ = 1)
include m b

theorem step (n : v ∉ T) (u : ‖ev v y.1‖ = 1) (k : ℕ) : integrand φ Φ χ s (y * primeIdele v ^ k) =
    sym (f.α v) (f.β v) (2 * k) / (f.α v * f.β v) ^ k * χ (primeClass v) ^ k * ((pnorm v : ℂ) ^ (-s)) ^ k * integrand φ Φ χ s y := by
  have p : (pnorm v : ℂ) ≠ 0 := mod_cast (one_lt_pnorm v).ne_zero
  have w := m.step (g := 1) (y := y ^ 2) n (b v n).1 (by simp) (by simp [u, (b v n).2]) (2 * k)
  rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by simp), Complex.ofReal_natCast, mul_one, mul_one, pow_mul', ← mul_pow,
    ← eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ p)] at w
  have e : Φ (y * primeIdele v ^ k).1 = Φ y.1 := c.off n (by simp) (by simp +contextual [ev_primeIdele_ne]) <| by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (by simp [u]))
    simpa [u] using (strictAnti_inv_pnorm v).antitone k.zero_le
  have d : f.α v * f.β v = f.ω (primeIdele v) := f.det v _ (b v n).1 (valued_prime v)
  have x : Complex.exp ((1 - s) * (k * Real.log (pnorm v) : ℝ)) = (pnorm v * (pnorm v : ℂ) ^ (-s)) ^ k := by
    rw [Complex.ofReal_mul, mul_left_comm, Complex.ofReal_natCast, Complex.exp_nat_mul, Complex.natCast_log, mul_comm, ← Complex.cpow_def_of_ne_zero p,
      sub_eq_add_neg, Complex.cpow_add _ _ p, Complex.cpow_one]
  simp only [integrand, e, torus_eq m, w, d, QuotientGroup.mk_mul, QuotientGroup.mk_pow, ← primeClass.eq_1, map_mul, map_pow, pos_mul, pos_pow,
    pos_primeClass, Complex.ofReal_add, mul_add, Complex.exp_add, x, Circle.coe_mul, Circle.coe_pow]
  rw [mul_pow]; field_simp

theorem integral_eq {d : Place F → ℕ → ℂ} (e : ∀ v ∉ T, ∀ k, d v k = sym (f.α v) (f.β v) (2 * k) / (f.α v * f.β v) ^ k * χ (primeClass v) ^ k)
    (l : 2 < s.re) {P : ℂ} (h : HasProd (fun v => ∑' k, without T d v k * ((pnorm v : ℂ) ^ (-s)) ^ k) P) :
    ∫ y, integrand φ Φ χ s y = P * ∫ y in unitsOff T, integrand φ Φ χ s y := by
  have z : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have one (v) : without T d v 0 = 1 := by by_cases n : v ∈ T <;> simp [n, e]
  have sum := hasSum_factor (S := T) (c := fun 𝔫 => euler (without T d) 𝔫 / (𝔫.absNorm : ℂ) ^ s) (c.integrable χ φ l)
    (fun y n v _ => (c.mem fun z => by simp [integrand, z] at n).2 v) (fun 𝔫 n => ?_) fun 𝔫 n o y u => ?_
  · by_cases n : ∫ y in unitsOff T, integrand φ Φ χ s y = 0
    · simp [← sum.tsum_eq, n]
    rw [h.unique (hasProd_euler one z ((summable_mul_right_iff n).1 sum.summable)), ← tsum_mul_right, sum.tsum_eq]
  · have ne : 𝔫 ≠ ⊥ := by rintro rfl; simp [z] at n
    refine ⟨ne, fun v i p => n ?_⟩
    rw [euler_eq one ne, Finset.prod_eq_zero ((mem_primeFactors ne).2 p), zero_div]
    simp [i, sym_zero_zero, multiplicity_eq_zero (finite_mult v ne), p]
  have key (k : Place F → ℕ) (R : Finset (Place F)) (r : ∀ v ∈ R, v ∉ T) : integrand φ Φ χ s (y * ∏ v ∈ R, primeIdele v ^ k v) =
      (fun 𝔫 => euler (without T d) 𝔫 / (𝔫.absNorm : ℂ) ^ s) (∏ v ∈ R, v.asIdeal ^ k v) * integrand φ Φ χ s y := by
    induction R using Finset.induction with
    | empty => simp [euler_top one]
    | insert v R i ih =>
      obtain ⟨n, r⟩ := (Finset.forall_mem_insert ..).1 r
      rw [Finset.prod_insert i, Finset.prod_insert i, euler_div one s v _ _ (not_dvd_prod i k), mul_assoc _ _ (integrand ..), ← ih r, without_of_notMem n,
        e v n, ← c.step χ m b n, mul_right_comm, mul_assoc]
      simpa [u v n] using Finset.prod_eq_one fun w j => by simp [ev_primeIdele_ne (ne_of_mem_of_not_mem j i).symm]
  rw [ideleOf, key _ _ fun v i t => o v t ((mem_primeFactors n).1 i), prod_primeFactors n]

end Cut
end Automorphic.Shimura
