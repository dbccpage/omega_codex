import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Eigenspace
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FourierSeries

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate Tate
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {S : Finset (Place F)} {φ : Fn F} {v : Place F} {g : GA F} {𝔫 : Ideal (𝓞 F)}

variable (F) in
theorem exists_W : ∃ W : Fn F →L[ℂ] Fn F, ∀ φ g, W φ g = ∫ x in domain F, φ (upperRightHom x * g) * psi (-x) :=
  exists_mean (continuous_psi.comp' continuous_neg)

def W : Fn F →L[ℂ] Fn F := (exists_W F).choose

theorem W_apply (φ : Fn F) (g) : W φ g = ∫ x in domain F, φ (upperRightHom x * g) * psi (-x) := (exists_W F).choose_spec φ g
theorem W_le (φ : Fn F) (g) : ‖W φ g‖ ≤ ‖φ‖ := W_apply φ g ▸ norm_mean_le (fun x => psi (-x)) φ g
theorem W_rightBy (h : GA F) : W (rightBy h φ) = rightBy h (W φ) := by ext; simp only [W_apply, rightBy_apply, mul_assoc]
theorem Smooth.whittaker (s : Smooth φ) : Smooth (W φ) := s.comp (W.restrictScalars ℝ) fun _ _ => W_rightBy _
theorem Smooth.der_W (s : Smooth φ) (X) : der X (W φ) = W (der X φ) := s.der_comp (W.restrictScalars ℝ) (fun _ _ => W_rightBy _) X

theorem torus_mul_upper (y : Idele F) (x) : diagonalGL y 1 * upperRightHom x = upperRightHom (y.1 * x) * diagonalGL y 1 := by
  rw [diagonalGL_mul_upper, inv_one, mul_one]

theorem continuous_along (φ : Fn F) (g : GA F) : Continuous fun x : Adele F => φ (upperRightHom x * g) :=
  have u : Continuous fun x : Adele F => upperRightHom x := by fun_prop
  φ.continuous.comp' (u.mul_const g)

namespace Eigen
variable (e : Eigen f 𝔫 φ)
include e

theorem periodic (g : GA F) : Periodic fun x : Adele F => φ (upperRightHom x * g) := fun a x => by
  simpa only [AddChar.map_add_eq_mul, mul_assoc, map_upper] using e.left (upperRightHom a) (upperRightHom x * g)

theorem mode_eq (g) (a : Fˣ) : mode (fun x => φ (upperRightHom x * g)) a.1 = W φ (diagonalGL (diag a) 1 * g) := by
  have p : Periodic fun x : Adele F => φ (upperRightHom x * (diagonalGL (diag a) 1 * g)) * psi (-x) := fun b x =>
    congrArg₂ _ (e.periodic _ b x) (by simp only [← conj_psi]; exact congrArg _ (periodic_psi b x))
  rw [W_apply, ← p.integral_mul a.ne_zero, mode]
  refine congrArg _ (funext fun x => ?_)
  rw [← e.left (diagonalGL a 1), map_diagonalGL, map_one, ← mul_assoc, torus_mul_upper, mul_assoc]; rfl

theorem W_upper (z g) : W φ (upperRightHom z * g) = psi z * W φ g := by
  have p : Periodic fun x : Adele F => φ (upperRightHom x * g) * psi (-x) := fun b x =>
    congrArg₂ _ (e.periodic _ b x) (by simp only [← conj_psi]; exact congrArg _ (periodic_psi b x))
  rw [W_apply, W_apply, ← p.integral_add z, ← integral_const_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [mul_left_comm (psi z : ℂ), ← coe_psi_add, neg_add_rev, add_neg_cancel_left, AddChar.map_add_eq_mul, mul_assoc]

theorem W_torus (y : Idele F) (x g) : W φ (diagonalGL y 1 * upperRightHom x * g) = psi (y.1 * x) * W φ (diagonalGL y 1 * g) := by
  rw [torus_mul_upper, mul_assoc, e.W_upper]

theorem W_central (z g) : W φ (diagonalGL z z * g) = f.ω z * W φ g := by
  simp only [W_apply, ← mul_assoc, ← diagonalGL_comm]; simp only [mul_assoc, e.central, integral_const_mul]

theorem W_right (g) {k} (m : k ∈ congruence 𝔫) : W φ (g * k) = W φ g := by simp only [W_apply, ← mul_assoc, e.right _ m]

theorem W_hecke (v : Place F) (ϖ : (v.adicCompletion F)ˣ) (n : ¬v.asIdeal ∣ 𝔫) (u : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (g) :
    ∑ᶠ b : 𝓞 F ⧸ v.asIdeal, W φ (g * upperRightHom (adeleAt v (algebraMap (𝓞 F) _ b.out)) * diagonalGL (atFin v ϖ) 1) +
      W φ (g * diagonalGL 1 (atFin v ϖ)) = √(pnorm v : ℝ) * (f.α v + f.β v) * W φ g := by
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have key (a : 𝓞 F ⧸ v.asIdeal → GA F) (h : GA F) (c : ℂ) (e : ∀ g, ∑ b, φ (g * a b) + φ (g * h) = c * φ g) : ∑ b, W φ (g * a b) + W φ (g * h) = c * W φ g := by
    have : ∑ b, rightBy (a b) φ + rightBy h φ = c • φ := by ext g; simpa using e g
    simpa [W_rightBy] using congr(W $this g)
  have := e.hecke v ϖ n u
  simp only [finsum_eq_sum_of_fintype, mul_assoc (G := GA F)] at this ⊢
  exact key _ _ _ this

theorem W_support (n : 𝔫 ≠ ⊥) {y : Idele F} (z : W φ (diagonalGL y 1) ≠ 0) (v : Place F) : ‖ev v (different F * y).1‖ * absAt v 𝔫 ≤ 1 := by
  obtain ⟨a, -, q⟩ := exists_norm_eq_absAt v n
  rw [← q, ← norm_mul, Units.val_mul, map_mul, mul_assoc, ← psi_local_iff]
  refine fun u l => Circle.ext (mul_right_cancel₀ z ?_)
  have := e.W_torus y (adeleAt v (u * algebraMap F _ a)) 1
  rw [mul_one, mul_one, ← localGL_upper, e.W_right _ (localGL_mem (upper_mem_localLevel (by grw [norm_mul, l, one_mul, q]))), mul_adeleAt, mul_left_comm] at this
  simp only [← this, Circle.coe_one, one_mul]

theorem W_units {u : Idele F} (a : arch u.1 = 1) (b : ∀ v, ‖ev v u.1‖ = 1) (c : ∀ v : Place F, v.asIdeal ∣ 𝔫 → ev v u.1 = 1) (y) :
    W φ (diagonalGL (y * u) 1) = W φ (diagonalGL y 1) := by
  refine Eq.trans (by rw [diagonalGL_mul, mul_one]) (e.W_right _ (k := diagonalGL u 1) (mem_congruence.2 ⟨?_, fun v => ?_⟩))
  · rw [map_diagonalGL]; ext : 1; simp [a, Matrix.one_fin_two]
  rw [map_diagonalGL]
  by_cases d : v.asIdeal ∣ 𝔫
  · simp [mem_localLevel, diagonalGL_inv, c v d, (absAt_pos ..).le]
  · simp only [localLevel_eq_top (absAt_eq_one d), mem_localLevel_top, Fin.forall_fin_two]
    exact ⟨⟨⟨(b v).le, by simp⟩, by simp⟩, ⟨show ‖ev v u⁻¹.1‖ ≤ 1 by rw [ev_inv, norm_inv, b, inv_one], by simp [diagonalGL_inv]⟩, by simp [diagonalGL_inv]⟩

theorem W_eq_zero (n : ¬v.asIdeal ∣ 𝔫) {y : Idele F} (l : 1 < ‖ev v (different F * y).1‖) : W φ (diagonalGL y 1) = 0 :=
  by_contra fun z => l.not_ge (by simpa only [absAt_eq_one n, mul_one] using e.W_support (ne_bot_of_not_dvd n) z v)

theorem W_recursion (n : ¬v.asIdeal ∣ 𝔫) (out : ¬v.asIdeal ∣ f.level) {y : Idele F} (l : ‖ev v (different F * y).1‖ ≤ 1) :
    √(pnorm v : ℝ) ^ 2 * W φ (diagonalGL (y * primeIdele v) 1) + f.α v * f.β v * W φ (diagonalGL (y / primeIdele v) 1) =
      √(pnorm v : ℝ) * (f.α v + f.β v) * W φ (diagonalGL y 1) := by
  obtain ⟨ϖ, val, p⟩ : ∃ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) ∧ atFin v ϖ = primeIdele v :=
    ⟨.mk0 _ _, ((valued_algebraMap v _).trans (v.valuation_of_algebraMap _)).trans (intValuation_uniformiser v), rfl⟩
  refine Eq.trans (congrArg₂ _ ?_ ?_) (e.W_hecke v ϖ n val _)
  · have a (b : 𝓞 F) : psi (y.1 * adeleAt v (algebraMap (𝓞 F) _ b)) = 1 := by
      rw [mul_adeleAt, mul_comm]; exact psi_local_iff.2 l _ (norm_int_le v b)
    have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
    simp only [e.W_torus, a, diagonalGL_mul]
    simp [finsum_eq_sum_of_fintype, p, ← Complex.ofReal_pow, pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  · rw [f.det v ϖ out val, ← e.W_central, diagonalGL_mul, diagonalGL_mul, ← p, mul_one, mul_one, one_mul, mul_div_cancel]

theorem step (n : ¬v.asIdeal ∣ 𝔫) (out : ¬v.asIdeal ∣ f.level) {y : Idele F} (u : ‖ev v (different F * y).1‖ = 1) : ∀ k : ℕ,
    √(pnorm v : ℝ) ^ k * W φ (diagonalGL (y * primeIdele v ^ k) 1) = sym (f.α v) (f.β v) k * W φ (diagonalGL y 1) := by
  have norm (t : Idele F) : ‖ev v (different F * (y * t)).1‖ = ‖ev v t.1‖ := by rw [← mul_assoc, Units.val_mul, map_mul, norm_mul, u, one_mul]
  have zero := e.W_eq_zero n (y := y / primeIdele v) (by rw [div_eq_mul_inv, norm]; simpa using one_lt_pnorm v)
  refine Nat.twoStepInduction (by simp) (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pnorm_pos v)).ne') ?_) fun k a b => ?_
  · simp only [pow_one, sym_one]; linear_combination e.W_recursion n out u.le - f.α v * f.β v * zero
  have := e.W_recursion n out (y := y * primeIdele v ^ (k + 1)) (by
    simpa only [norm, Units.val_pow_eq_pow_val, map_pow, norm_pow, norm_ev_primeIdele, pow_zero] using (strictAnti_inv_pnorm v).antitone (k + 1).zero_le)
  rw [mul_assoc y, ← pow_succ, mul_div_assoc, pow_succ _ k, mul_div_cancel_right, ← pow_succ] at this
  rw [sym_add_two]
  linear_combination (√(pnorm v : ℝ) : ℂ) ^ k * this + (f.α v + f.β v) * b - f.α v * f.β v * a

theorem factor (d : ∀ v ∉ S, ¬v.asIdeal ∣ 𝔫) (b : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) {y : Idele F} {𝔪 : Ideal (𝓞 F)}
    (u : ∀ v ∉ S, ‖ev v (different F * y).1‖ = 1) (ne : 𝔪 ≠ ⊥) : ∀ t : Idele F, arch t.1 = 1 → (∀ v ∈ S, ev v t.1 = 1) → (∀ v, ‖ev v t.1‖ = absAt v 𝔪) →
    √(𝔪.absNorm : ℝ) * W φ (diagonalGL (y * t) 1) = coeff f S 𝔪 * W φ (diagonalGL y 1) := by
  refine ideal_induction ne (fun t p q r => ?_) fun v k 𝔪 out ih t p q r => ?_
  · simp [e.W_units p (by simpa using r) fun v c => q v (not_imp_not.1 (d v) c)]
  obtain rfl | pos := eq_or_ne k 0
  · rw [pow_zero, one_mul] at *; exact ih t p q r
  have n : v ∉ S := fun m => (absAt_eq_one_iff (mul_ne_zero (pow_ne_zero _ v.ne_bot) (ne_bot_of_not_dvd out))).1
    (by rw [← r, q v m, norm_one]) ((dvd_pow_self _ pos).mul_right _)
  obtain ⟨t, rfl⟩ := mul_right_surjective (primeIdele v ^ k) t
  replace r (w : Place F) : ‖ev w t.1‖ = absAt w 𝔪 := mul_right_cancel₀ (norm_ev_pos w (primeIdele v ^ k)).ne' <| by
    rw [← norm_mul, ← map_mul, ← Units.val_mul, r, absAt_mul (pow_ne_zero _ v.ne_bot) (ne_bot_of_not_dvd out), mul_comm]
    obtain rfl | n := eq_or_ne w v
    · simp [absAt]
    · simp [absAt, ev_primeIdele_ne n, mult_eq_zero (mt (eq_of_dvd_pow (k := k)) n)]
  rw [coeff_mul f (isCoprime_place.2 out).pow_left, coeff_pow f n, mul_assoc,
    ← ih t (by simpa using p) (fun w m => by simpa [ev_primeIdele_ne (ne_of_mem_of_not_mem m n)] using q w m) r, mul_left_comm (sym ..),
    ← e.step (d v n) (b v n) (by rw [← mul_assoc, Units.val_mul, map_mul, norm_mul, u v n, r, absAt_eq_one out, one_mul]), ← mul_assoc, ← mul_assoc]
  congr 1; norm_cast
  exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 (by simp [mul_pow, pow_right_comm _ k, mul_comm])

end Eigen

namespace IsVector
variable (m : IsVector f S φ)
include m

theorem W_upper (x g) : W φ (upperRightHom x * g) = psi x * W φ g := m.level.choose_spec.2.2.W_upper x g
theorem W_central (z g) : W φ (diagonalGL z z * g) = f.ω z * W φ g := m.level.choose_spec.2.2.W_central z g
theorem mode_eq (g) (a : Fˣ) : mode (fun x => φ (upperRightHom x * g)) a.1 = W φ (diagonalGL (diag a) 1 * g) := m.level.choose_spec.2.2.mode_eq g a
theorem periodic (g : GA F) : Periodic fun x : Adele F => φ (upperRightHom x * g) := m.level.choose_spec.2.2.periodic g

section Spherical
variable (a : v ∉ S) (b : ¬v.asIdeal ∣ f.level) (i : map (ev v) g ∈ localLevel v ⊤) {y : Idele F}
include a b i

theorem exists_spherical : ∃ 𝔪, ¬v.asIdeal ∣ 𝔪 ∧ Eigen f 𝔪 (rightBy g φ) := by
  obtain ⟨𝔫, n, d, e⟩ := m.level
  obtain ⟨T, o⟩ := (eventually_outside (eventually_localLevel g ⊤)).exists
  obtain ⟨𝔪, -, c, e⟩ := e.exists_level_outside (T := T.erase v) n (isCompact_singleton (x := g)) fun w n k e =>
    e ▸ (eq_or_ne w v).elim (· ▸ i) fun q => o w (by simpa [q] using n)
  exact ⟨𝔪, fun p => b (d v a (c v (by simp) p)), e g rfl⟩

theorem W_unit {u : (v.adicCompletion F)ˣ} (e : ‖u.1‖ = 1) : W φ (diagonalGL (y * atFin v u) 1 * g) = W φ (diagonalGL y 1 * g) := by
  obtain ⟨𝔪, n, q⟩ := m.exists_spherical a b i
  simpa only [W_rightBy, rightBy_apply] using q.W_units (arch_atFin u)
    (fun w => (eq_or_ne w v).elim (by rintro rfl; rwa [ev_atFin]) fun n => by rw [ev_atFin_ne n, norm_one])
    (fun w d => ev_atFin_ne (by rintro rfl; exact n d) u) y

theorem W_eq_zero (l : 1 < ‖ev v (different F * y).1‖) : W φ (diagonalGL y 1 * g) = 0 := by
  obtain ⟨𝔪, n, q⟩ := m.exists_spherical a b i
  simpa only [W_rightBy, rightBy_apply] using q.W_eq_zero n l

theorem step (e : ‖ev v (different F * y).1‖ = 1) (k : ℕ) :
    √(pnorm v : ℝ) ^ k * W φ (diagonalGL (y * primeIdele v ^ k) 1 * g) = sym (f.α v) (f.β v) k * W φ (diagonalGL y 1 * g) := by
  obtain ⟨𝔪, n, q⟩ := m.exists_spherical a b i
  simpa only [W_rightBy, rightBy_apply] using q.step n b e k

end Spherical

theorem factor (b : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) (i : ∀ v ∉ S, map (ev v) g ∈ localLevel v ⊤) {y t : Idele F} {𝔪 : Ideal (𝓞 F)}
    (e : ∀ v ∉ S, ‖ev v (different F * y).1‖ = 1) (n : 𝔪 ≠ ⊥) (p : arch t.1 = 1) (q : ∀ v ∈ S, ev v t.1 = 1) (r : ∀ v, ‖ev v t.1‖ = absAt v 𝔪) :
    √(𝔪.absNorm : ℝ) * W φ (diagonalGL (y * t) 1 * g) = coeff f S 𝔪 * W φ (diagonalGL y 1 * g) := by
  obtain ⟨𝔫, z, d, h⟩ := m.level
  obtain ⟨𝔯, -, c, h⟩ := h.exists_level_outside (T := S) z (isCompact_singleton (x := g)) (by simpa using i)
  simpa only [W_rightBy, rightBy_apply] using (h g rfl).factor (fun v o p => b v o (d v o (c v o p))) b e n t p q r

end IsVector

end Automorphic.Vectors
