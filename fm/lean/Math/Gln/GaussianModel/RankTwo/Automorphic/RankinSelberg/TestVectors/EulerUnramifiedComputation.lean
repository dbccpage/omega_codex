import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.EulerProducts
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Tate.MellinTransform
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.IdeleHaarMeasure
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.WhittakerDecay
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic

noncomputable section
namespace Automorphic.Rankin
open NumberField Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open Filter hiding map map_mul map_inv map_one map_add map_smul map_zero map_sub map_neg
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open Vectors (Fn W IsVector rightBy)
open Tate (psi different tr)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {S : Finset (Place F)} {φ φ' : Fn F} {s : ℂ} {g : GA F} {v : Place F}

def shell (S : Finset (Place F)) : Set (Idele F) := {y | ∀ v ∉ S, ‖ev v (different F * y).1‖ = 1}

def torus (φ φ' : Fn F) (χ : Class F →ₜ* Circle) (s : ℂ) (g : GA F) (y : Idele F) : ℂ :=
  W φ (diagonalGL y 1 * g) * conj (W φ' (diagonalGL y 1 * g)) * power χ (s - 1) y

@[fun_prop] theorem continuous_torus (φ φ' : Fn F) (χ s g) : Continuous (torus φ φ' χ s g) := by
  have : Continuous fun y : Idele F => power χ (s - 1) y := (continuous_power χ _).comp QuotientGroup.continuous_mk
  have c : Continuous fun y : Idele F => diagonalGL y 1 * g := (continuous_diagonalGL continuous_id continuous_const).mul_const g
  exact (((W φ).continuous.comp c).mul ((W φ').continuous.comp c).star).mul this

theorem measurableSet_radius (v : Place F) (r : ℝ) : MeasurableSet {y : Idele F | ‖ev v (different F * y).1‖ = r} :=
  (isClosed_eq (by fun_prop) continuous_const).measurableSet

theorem measurableSet_radii (T : Set (Place F)) : MeasurableSet {y : Idele F | ∀ v ∈ T, ‖ev v (different F * y).1‖ = 1} := by
  simp only [Set.ofPred_forall]
  exact (isClosed_biInter fun v _ => isClosed_eq (by fun_prop) continuous_const).measurableSet

theorem measurableSet_shell (S : Finset (Place F)) : MeasurableSet (shell S) := measurableSet_radii {v | v ∉ S}

theorem sum_sym_mul {α β γ δ X J J' : ℂ} (h : HasSum (fun k => sym α β k * sym γ δ k * X ^ k * J') J) :
    (1 - α * γ * X) * (1 - β * γ * X) * (1 - α * δ * X) * (1 - β * δ * X) * J = (1 - α * β * (γ * δ) * X ^ 2) * J' := by
  have t (n) := (hasSum_nat_add_iff' n).2 h
  have := ((((t 4).sub ((t 3).mul_left ((α + β) * (γ + δ) * X))).add ((t 2).mul_left
    (((α + β) ^ 2 * γ * δ + (γ + δ) ^ 2 * α * β - 2 * α * β * γ * δ) * X ^ 2))).sub
      ((t 1).mul_left ((α + β) * (γ + δ) * α * β * γ * δ * X ^ 3))).add (h.mul_left ((α * β * γ * δ) ^ 2 * X ^ 4))
  have := this.unique (hasSum_zero.congr_fun fun k => by simp only [sym_add_two]; ring)
  have a (α β) : sym α β 0 = 1 := by simp [sym]
  have b (α β) : sym α β 1 = β + α := by simp [sym, Finset.sum_range_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sym_add_two, a, b, zero_add] at this
  linear_combination this

section
variable (m : IsVector f S φ) (m' : IsVector f S φ') (χ : Class F →ₜ* Circle)
include m

theorem integrable_torus (φ' : Fn F) (h : 3 ≤ s.re) (g) : Integrable (torus φ φ' χ s g) := by
  obtain ⟨C, p, a⟩ := m.tsum_le (isCompact_singleton (x := g)) (A := s.re - 2) (by linarith)
  obtain ⟨D, q, b⟩ := m.tsum_le (isCompact_singleton (x := g)) (A := s.re) (by linarith)
  obtain ⟨K, l⟩ : ∃ K, ∀ y : Idele F, (∑' a : Fˣ, ‖W φ (diagonalGL (diag a * y) 1 * g)‖) * inorm y ^ (s.re - 1) ≤ K * Real.exp (-1 * |pos (y : Class F)|) := by
    obtain ⟨i, a⟩ := a
    obtain ⟨j, b⟩ := b
    refine ⟨max (C * Vectors.stretch (1 : GA F) ^ i) (D * Vectors.stretch (1 : GA F) ^ j), fun y => ?_⟩
    have z := Real.rpow_nonneg (inorm_pos y).le (s.re - 1)
    have a := mul_le_mul_of_nonneg_right (a g rfl y 1) z
    have b := mul_le_mul_of_nonneg_right (b g rfl y 1) z
    simp only [map_one, mul_one] at a b
    obtain e | e := abs_choice (pos (y : Class F))
    · refine a.trans ?_
      grw [← le_max_left]
      simp only [mul_assoc, inorm_eq_exp, ← Real.exp_mul, ← Real.exp_add, e]; apply le_of_eq; congr 3; ring
    · refine b.trans ?_
      grw [← le_max_right]
      simp only [mul_assoc, inorm_eq_exp, ← Real.exp_mul, ← Real.exp_add, e]; apply le_of_eq; congr 3; ring
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_classSum (by fun_prop)]
  refine (lintegral_mono (QuotientGroup.mk_surjective.forall.2 fun y => ?_)).trans_lt
    (((integrable_exp_neg_mul_abs_pos (F := F) one_pos).const_mul K).mul_const ‖φ'‖).lintegral_lt_top
  have u : Summable fun a : Fˣ => ‖W φ (diagonalGL (diag a * y) 1 * g)‖ := by
    simpa only [← mul_assoc, diagonalGL_mul, mul_one] using (m.hasSum (diagonalGL y 1 * g)).summable.norm
  have := inorm_pos y
  grw [← l, ← tsum_mul_right, ← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ((u.mul_right _).mul_right _), classSum_mk]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← ofReal_norm, torus, norm_mul, norm_mul, norm_power_mk, map_mul inorm, inorm_diag, one_mul, mul_right_comm, RCLike.norm_conj]
  grw [Vectors.W_le φ']; simp

include m'

theorem zeta_eq_integral (h : 3 ≤ s.re) (g) : zeta (fun g => φ g * conj (φ' g)) χ s g = ∫ y, torus φ φ' χ s g y := by
  rw [← (integral_classSum (integrable_torus m χ φ' h g)).2, zeta]
  congr 1 with c
  conv_rhs => rw [← QuotientGroup.out_eq' c, classSum_mk]
  rw [← (m.parseval m' _).tsum_eq, ← tsum_mul_right]
  simp only [torus, ← mul_assoc, diagonalGL_mul, QuotientGroup.mk_mul, mk_diag, one_mul, QuotientGroup.out_eq']

theorem torus_step (a : v ∉ S) (b : ¬v.asIdeal ∣ f.level) (i : map (ev v) g ∈ localLevel v ⊤) {y} (e : ‖ev v (different F * y).1‖ = 1) (k : ℕ) :
    torus φ φ' χ s g (y * primeIdele v ^ k) =
      sym (f.α v) (f.β v) k * sym (conj (f.α v)) (conj (f.β v)) k * power χ s (primeClass v) ^ k * torus φ φ' χ s g y := by
  have p : power χ (s - 1) (primeIdele v) = √(pnorm v : ℝ) ^ 2 * power χ s (primeClass v) := by
    rw [← primeClass, power_prime, power_prime, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), neg_sub, sub_eq_add_neg,
      Complex.cpow_add _ _ (mod_cast (one_lt_pnorm v).ne_bot)]
    simp [mul_left_comm]
  have := congr($(m.step a b i e k) * conj $(m'.step a b i e k))
  simp only [map_mul, map_pow, Complex.conj_ofReal, show conj (sym (f.α v) (f.β v) k) = sym (conj (f.α v)) (conj (f.β v)) k by simp [sym]] at this
  simp only [torus, QuotientGroup.mk_mul, QuotientGroup.mk_pow, map_mul, map_pow, p]
  linear_combination power χ (s - 1) y * power χ s (primeClass v) ^ k * this

theorem hasSum_torus (h : 3 ≤ s.re) (a : v ∉ S) (b : ¬v.asIdeal ∣ f.level) (i : map (ev v) g ∈ localLevel v ⊤) {U : Set (Idele F)} (u : MeasurableSet U)
    (inv : ∀ y (k : ℕ), y * primeIdele v ^ k ∈ U ↔ y ∈ U) :
    HasSum (fun k => sym (f.α v) (f.β v) k * sym (conj (f.α v)) (conj (f.β v)) k * power χ s (primeClass v) ^ k *
      ∫ y in {y | ‖ev v (different F * y).1‖ = 1} ∩ U, torus φ φ' χ s g y) (∫ y in U, torus φ φ' χ s g y) := by
  have q : (1 : ℝ) < pnorm v := mod_cast one_lt_pnorm v
  have := hasSum_integral_iUnion (fun k : ℕ => (measurableSet_radius v ((pnorm v : ℝ)⁻¹ ^ k)).inter u)
    (fun j k n => Set.disjoint_left.2 fun y p q => n ((strictAnti_inv_pnorm v).injective (p.1.symm.trans q.1))) (integrable_torus m χ φ' h g).integrableOn
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero u (Set.iUnion_subset fun _ => Set.inter_subset_right)] at this
  · refine this.congr_fun fun k => ?_
    conv_rhs => rw [← (measurePreserving_mul_right volume (primeIdele v ^ k)).setIntegral_preimage_emb (measurableEmbedding_mulRight _)]
    rw [← integral_const_mul, ← setIntegral_congr_fun ((measurableSet_radius v 1).inter u) fun y e => torus_step m m' χ a b i e.1 k]
    congr 2 with y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, inv, ← mul_assoc, Units.val_mul (_ * y), map_mul, norm_mul, Units.val_pow_eq_pow_val,
      map_pow, norm_pow, norm_ev_primeIdele]
    rw [mul_eq_right₀ (by positivity)]
  rintro y ⟨p, n⟩
  rw [torus, m.W_eq_zero a b i, zero_mul, zero_mul]
  obtain ⟨k, e⟩ := exists_norm_eq_zpow ((different F * y).isUnit.map (ev v)).ne_zero
  rw [e, one_lt_zpow_iff_right₀ q]
  contrapose! n
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat n
  exact Set.mem_iUnion.2 ⟨k, e.trans (by simp), p⟩

theorem double_mul_zeta (l : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) (i : ∀ v ∉ S, map (ev v) g ∈ localLevel v ⊤) (h : 3 < s.re) :
    double S χ s * zeta (fun g => φ g * conj (φ' g)) χ s g = (∫ y in shell S, torus φ φ' χ s g y) * product f S χ s := by
  have : Countable (Place F) := Set.countable_univ_iff.1 ((Set.countable_iUnion fun n : ℕ => (primes F n).countable_toSet).mono
    fun v _ => Set.mem_iUnion.2 ⟨pnorm v, mem_primes.2 le_rfl⟩)
  let U (T : Finset {v // v ∉ S}) := {y | ∀ v ∈ T, ‖ev v.1 (different F * y).1‖ = 1}
  have u (T) : MeasurableSet (U T) := by simpa only [Set.forall_mem_image] using! measurableSet_radii (Subtype.val '' (T : Set {v // v ∉ S}))
  have t := tendsto_setIntegral_of_antitone u (fun _ _ l y p v m => p v (Finset.mem_of_subset l m)) ⟨∅, (integrable_torus m χ φ' h.le g).integrableOn⟩
  rw [show ⋂ T, U T = shell S from Set.ext fun y => Set.mem_iInter.trans ⟨fun p v n => p {⟨v, n⟩} ⟨v, n⟩ (by simp), fun p _ v _ => p v v.2⟩] at t
  have P := hasProd_product f χ l h
  refine tendsto_nhds_unique (Tendsto.mul_const _ (hasProd_double χ S (by linarith))) ((t.mul P).congr fun T => ?_)
  induction T using Finset.induction with
  | empty => simp [U, zeta_eq_integral m m' χ h.le]
  | insert v T n ih =>
    have e := sum_sym_mul (hasSum_torus m m' χ h.le v.2 (l v v.2) (i v v.2) (u T) fun y k => forall₂_congr fun w p => by
      simp [ev_primeIdele_ne (Subtype.val_injective.ne (ne_of_mem_of_not_mem p n))])
    obtain ⟨ϖ, w⟩ := GaussianFoundations.HeckeCharacters₂.exists_uniformizer v.1
    rw [← map_mul conj, f.det v ϖ (l v v.2) w, Complex.mul_conj' (f.ω _), Circle.norm_coe,
      show {y | ‖ev v.1 (different F * y).1‖ = 1} ∩ U T = U (insert v T) from Set.ext fun y =>
      (Finset.forall_mem_insert v T fun v => ‖ev v.1 (different F * y).1‖ = 1).symm] at e
    generalize q : (1 - f.α v * _ * _) * _ * _ * (1 - _) = Q at e
    have r : rankinFactor f v (χ (primeClass v.1)) s = Q⁻¹ := by
      simp only [rankinFactor, eulerFactor, Finset.prod_inv_distrib, ← mul_inv, ← q, power_prime]
      congr 1; simp [Finset.prod_range_succ]; ring
    have a : Q ≠ 0 := fun z => product_ne_zero f χ l h (P.unique (hasProd_zero_of_exists_eq_zero ⟨v, by simp [r, z]⟩))
    have b : 1 - power χ s (primeClass v.1) ^ 2 ≠ 0 := fun z => double_ne_zero χ S (s := s) (by linarith)
      ((hasProd_double χ S (by linarith)).unique (hasProd_zero_of_exists_eq_zero ⟨v, by simp [z]⟩))
    rw [Finset.prod_insert n, Finset.prod_insert n, mul_assoc, ← ih, r, (eq_inv_mul_iff_mul_eq₀ a).2 e]
    simp only [Complex.ofReal_one, one_pow, one_mul]; field_simp

end
end Automorphic.Rankin
