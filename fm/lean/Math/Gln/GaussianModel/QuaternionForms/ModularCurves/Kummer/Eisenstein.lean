import Gln.GaussianModel.QuaternionForms.ModularCurves.Kummer.Characters

noncomputable section
namespace QuaternionForms.Modular
open UpperHalfPlane EisensteinSeries CongruenceSubgroup Filter Topology Matrix
open scoped MatrixGroups Manifold

namespace Eisenstein

def series (φ : (Fin 2 → ℤ) → ℂ) (τ : ℍ) : ℂ := ∑' v, φ v * eisSummand 12 v τ

variable {φ : (Fin 2 → ℤ) → ℂ}

theorem series_smul (φ) (γ : SL(2, ℤ)) (τ : ℍ) : series φ (γ • τ) = denom γ τ ^ 12 * series (fun v => φ (v ᵥ* γ⁻¹.1)) τ := by
  have e (γ : SL(2, ℤ)) (v) : v ᵥ* γ.1 ᵥ* γ⁻¹.1 = v := by rw [vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul]; simp
  rw [series, series, ← tsum_mul_left, eq_comm, ← Equiv.tsum_eq ⟨(· ᵥ* γ.1), (· ᵥ* γ⁻¹.1), e γ, fun v => by simpa only [inv_inv] using e γ⁻¹ v⟩]
  exact tsum_congr fun v => by simp only [Equiv.coe_fn_mk, e, eisSummand_SL2_apply, zpow_ofNat]; ring

variable (h : ∀ v, ‖φ v‖ ≤ 1)

theorem exists_bound (A : ℝ) {B : ℝ} (hB : 0 < B) : ∃ u : (Fin 2 → ℤ) → ℝ, Summable u ∧
    ∀ τ ∈ verticalStrip A B, ∀ v (c : ℂ), ‖c‖ ≤ 1 → ‖c * eisSummand 12 v τ‖ ≤ u v :=
  ⟨_, (summable_one_div_norm_rpow (k := 12) (by norm_num)).mul_left (r ⟨⟨A, B⟩, hB⟩ ^ (-12 : ℝ)), fun τ m v c l => by
    grw [norm_mul, l, ← summand_bound_of_mem_verticalStrip (k := 12) (by norm_num) v hB m]; simp [eisSummand]⟩

include h

theorem holomorphic : MDiff (series φ) := fun τ => by
  have p := τ.im_pos
  obtain ⟨u, s, b⟩ := exists_bound (|τ.re| + 1) (half_pos p)
  have o : IsOpen {z : ℂ | |z.re| < |τ.re| + 1 ∧ τ.im / 2 < z.im} := (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  exact UpperHalfPlane.mdifferentiableAt_iff.2 <| (Complex.differentiableOn_tsum_of_summable_norm s
    (fun v => ((eisSummand_extension_differentiableOn 12 v).mono fun z m => by exact (half_pos p).trans m.2).const_mul (φ v)) o fun v z m =>
      b _ (by rw [ofComplex_apply_of_im_pos ((half_pos p).trans m.2)]; exact ⟨m.1.le, m.2.le⟩) v _ (h v)).differentiableAt (o.mem_nhds (by simp [p]))

theorem bounded : IsBoundedAtImInfty (series φ) := by
  obtain ⟨u, s, b⟩ := exists_bound (1 : ℕ) one_pos
  refine isBoundedAtImInfty_iff.2 ⟨∑' v, u v, 1, fun τ l => ?_⟩
  obtain ⟨n, m⟩ := ModularGroup_T_zpow_mem_verticalStrip τ one_pos
  generalize (1 : ℕ) * n = n at m
  rw [← inv_smul_smul (ModularGroup.T ^ n) τ, series_smul, ← _root_.zpow_neg, ModularGroup.denom_apply, ModularGroup.coe_T_zpow, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by simp)).trans (tsum_of_norm_bounded s.hasSum fun v => b _ (verticalStrip_anti_right _ l m) v _ (h _))

theorem ne_zero (k : ∀ v, v 0 = 0 → φ v = 0 ∨ φ v = 1) (e : φ ![0, 1] = 1) : series φ ≠ 0 := fun z => by
  obtain ⟨u, s, b⟩ := exists_bound 0 one_pos
  let τ (n : ℕ) : ℍ := ⟨⟨0, n + 1⟩, n.cast_add_one_pos⟩
  let g (v : Fin 2 → ℤ) : ℝ := if v 0 = 0 then ‖φ v‖ * (v 1 ^ 12 : ℝ)⁻¹ else 0
  have t (v) : Tendsto (fun n => φ v * eisSummand 12 v (τ n)) atTop (𝓝 (g v)) := by
    by_cases c : v 0 = 0
    · obtain e | e := k v c <;> simp [g, c, e, eisSummand]
    have : Tendsto (fun n => ‖v 0 * (τ n : ℂ) + v 1‖) atTop atTop := tendsto_atTop_mono (fun n => le_trans (by
      have : (1 : ℝ) ≤ |(v 0 : ℝ)| := mod_cast Int.one_le_abs c
      simp [τ]; grw [← this, ← le_abs_self]; simp) (Complex.abs_im_le_norm _)) tendsto_natCast_atTop_atTop
    simpa [g, c, eisSummand] using ((tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 this)).pow 12).const_mul (φ v)
  replace b (n v) := b (τ n) (by simp [verticalStrip, τ]) v _ (h v)
  have z (n) : ∑' v, φ v * eisSummand 12 v (τ n) = 0 := congrFun z (τ n)
  have := tendsto_nhds_unique ((tendsto_tsum_of_dominated_convergence s t (.of_forall b)).congr z) tendsto_const_nhds
  refine ((s.of_norm_bounded (f := g) fun v => by simpa using le_of_tendsto' (t v).norm (b · v)).tsum_pos (fun v => ?_) ![0, 1] (by simp [g, e])).ne' (mod_cast this)
  simp only [g]; split <;> positivity

end Eisenstein
open Eisenstein

theorem exists_has {N m : ℕ} [NeZero N] (χ : Gamma0 N →* ℂ) (hm : m ≠ 0) (e : ∀ γ, χ γ ^ m = 1) (up : ∀ γ : Gamma0 N, γ.1 1 0 = 0 → χ γ = 1) :
    ∃ w, Has χ w := by
  let row (γ : Gamma0 N) : Fin 2 → ℤ := γ.1.1 1
  have rm (γ δ : Gamma0 N) : row γ ᵥ* δ.1.1 = row (γ * δ) := rfl
  let φ := Function.extend row (χ ·⁻¹) 0
  have on (γ) : φ (row γ) = χ γ⁻¹ := Function.FactorsThrough.extend_apply (fun γ δ e => by
    have : row (γ * δ⁻¹) = row 1 := by rw [← rm, e, rm, mul_inv_cancel]
    rw [← mul_one (χ γ⁻¹), ← up _ (congrFun this 0), ← map_mul, inv_mul_cancel_left]) _ _
  have off (v) (n : ¬ ∃ γ, row γ = v) : φ v = 0 := Function.extend_apply' _ _ _ n
  have b (v) : ‖φ v‖ ≤ 1 := by
    obtain ⟨γ, rfl⟩ | n := em (∃ γ, row γ = v)
    exacts [on γ ▸ (Complex.norm_eq_one_of_pow_eq_one (e _) hm).le, by simp [off v n]]
  have tr (δ : Gamma0 N) (v) : φ (v ᵥ* δ⁻¹.1.1) = χ δ * φ v := by
    obtain ⟨γ, rfl⟩ | n := em (∃ γ, row γ = v)
    · rw [rm, on, on]; simp
    · rw [off v n, off _ fun ⟨γ, e⟩ => n ⟨γ * δ, by rw [← rm, e, vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul]; simp⟩, mul_zero]
  let w := series φ / ModularForm.discriminant
  have sl (γ : SL(2, ℤ)) (τ) : w (γ • τ) = series (fun v => φ (v ᵥ* γ⁻¹.1)) τ / ModularForm.discriminant τ := by
    simp only [w, Pi.div_apply, series_smul, LevelOne.Δ_smul]; exact mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero _ _))
  have sw (γ : Gamma0 N) (τ) : w (γ.1 • τ) = χ γ * w τ := by
    rw [sl]; simp only [← Subgroup.coe_inv, tr, w, Pi.div_apply, series, mul_assoc, tsum_mul_left, mul_div_assoc]
  refine ⟨.mk w ⟨(Eisenstein.holomorphic b).div LevelOne.expands_Δ.holomorphic.1 ModularForm.discriminant_ne_zero, ?_, fun γ => ?_⟩, fun z => ?_,
    fun γ => Fn.ext fun τ => by rw [Fn.smul_apply, inv_inv]; exact sw γ τ⟩
  · refine (((Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.prod (Set.finite_univ (α := SL(2, ℤ) ⧸ Gamma0 N))).image
      fun x τ => x.1 * w (x.2.out⁻¹ • τ)).subset (Set.range_subset_iff.2 fun γ => ?_)
    obtain ⟨δ, k⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 N) γ⁻¹
    exact ⟨(χ δ, (γ⁻¹ : SL(2, ℤ))), by simp [Nat.pos_of_ne_zero hm, e], funext fun τ => by simp only [k, ← sw, ← mul_smul]; group⟩
  · refine LevelOne.expands_Δ.moderate_of_mul (LevelOne.lead_Δ.ne_zero one_ne_zero) one_ne_zero ?_
    simpa only [sl, pow_one, Pi.mul_def, mul_div_cancel₀ _ (ModularForm.discriminant_ne_zero _)] using (bounded fun v => b (v ᵥ* γ⁻¹.1)).moderate
  · refine Eisenstein.ne_zero b (fun v z => ?_) (by rw [show ![0, 1] = row 1 by ext i; fin_cases i <;> rfl, on]; simp) (funext fun τ => by
      simpa [w, ModularForm.discriminant_ne_zero] using DFunLike.congr_fun z τ)
    obtain ⟨γ, rfl⟩ | n := em (∃ γ, row γ = v)
    exacts [.inr (by simp [on, up γ z]), .inl (off v n)]

end QuaternionForms.Modular
