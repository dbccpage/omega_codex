import Gln.GaussianModel.TensorProducts.CuspForms.PoincareSeriesKernels
import Gln.GaussianModel.TensorProducts.CuspForms.TruncatedWeights

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp
open Grand Grand.𝔸 Grand.Limit
open Matrix hiding vec
open scoped SchwartzMap ContDiff

variable {n N : ℕ} {α : GaussianFoundations.Ideles.Place ℚ → Fin (n + 1) → ℂ} {F : GL (Fin (n + 1)) 𝔸 → ℂ} {Ψ : 𝓢(Euc (Fin (n + 1)), ℂ)} {ι : Type} {R : ι → ℝ}
  {h : ι → GL (Fin (n + 1)) 𝔸}

theorem exists_schwartz {f : Euc (Fin n) → ℝ} (d : ContDiff ℝ ∞ f) (c : HasCompactSupport f) : ∃ Ψ : 𝓢(Euc (Fin n), ℂ), ∀ x, Ψ x = f x :=
  ⟨(c.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp d), fun _ => rfl⟩

theorem negligible_theta (v : IsVector N α F) (one : ∫ x, Ψ x = 1) {r} (l : ∀ i, |position (h i)| ≤ r) :
    Negligible R fun i => (theta Ψ (big (R i)) (h i) - absDet (h i)) * F (h i) := fun K => by
  obtain ⟨C, c, le⟩ := theta_le Ψ one K
  obtain ⟨B, b, ex⟩ := Smooth.exists_small (n := n + 1)
  have more : K ≤ (n + 1) * 4 + K := by omega
  generalize (n + 1) * 4 + K = m at le more
  obtain ⟨A, rapid⟩ := v.rapid m
  refine ⟨r.exp * C * (r.exp * B) ^ m * A, fun i => ?_⟩
  obtain ⟨g, k, γ, small, e⟩ := ex (h i)
  have p := big_pos (R i)
  have : 0 < high (h i) := Grand.Cusp.height_pos _
  have key := le _ p _ (by positivity) g k γ small
  rw [← e, show absDet (Chain.join g k) = absDet (h i) by simp [e]] at key
  have det : absDet (h i) ≤ r.exp := (Real.log_le_iff_le_exp (absDet_pos _)).1 (le_of_abs_le ((abs_neg _).ge.trans (l i)))
  grw [det, l i] at key
  grw [norm_mul, key, big_pow_le _ more, ← rapid (h i)]
  exact le_of_eq (by simp only [div_pow, mul_pow]; field_simp)

variable (two : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ 2)
include two

theorem tsum_bump_le : ∃ C ≥ 0, ∀ {Q r u g}, 0 < r → 0 ≤ Q → IsSmall Q g → ∀ k γ,
    ‖∑' l, bump Ψ u r (rat l ᵥ* (Chain.join g k * ratGL γ)⁻¹.1)‖ ≤ C * (1 + (n + 1) * ((‖u‖ + 2 * r) * Q)) ^ ((n + 1) * 4) := by
  refine ⟨Ψ.seminorm ℝ 0 0 * ∑' t : Fin (n + 1) → ℚ, (Test.ratHeight t ^ 4)⁻¹, by positivity, fun {Q r u g} p q small k γ => ?_⟩
  rw [← (Equiv.mk (· ᵥ* γ.1) (· ᵥ* γ⁻¹.1) (fun _ => by simp) fun _ => by simp).tsum_eq]
  refine tsum_of_norm_bounded (((Test.summable_ratHeight _).hasSum.mul_left _).mul_right _) fun t => ?_
  have := Test.ratHeight_pos t
  rw [Equiv.coe_fn_mk, show rat (t ᵥ* γ.1) = rat t ᵥ* (ratGL γ).1 from funext ((algebraMap ℚ 𝔸).map_vecMul _ _)]
  have e : rat t = rat t ᵥ* (ratGL γ).1 ᵥ* (Chain.join g k * ratGL γ)⁻¹.1 ᵥ* (Chain.join g k).1 := by simp [-coe_units_inv]
  generalize rat t ᵥ* (ratGL γ).1 ᵥ* (Chain.join g k * ratGL γ)⁻¹.1 = x at e ⊢
  by_cases z : bump Ψ u r x = 0
  · rw [z, norm_zero]; positivity
  obtain ⟨a, b⟩ := mem_of_bump two p z
  have : Test.ratHeight t ≤ (1 + (n + 1) * ((‖u‖ + 2 * r) * Q)) ^ (n + 1) := by
    refine (Finset.prod_le_prod₀ (g := fun _ => 1 + (n + 1) * ((‖u‖ + 2 * r) * Q)) (fun _ _ => by positivity) fun i _ => ?_).trans (by simp)
    replace e : algebraMap ℚ 𝔸 (t i) = ∑ j, x j * (g.1 j i, (k.1 j i).1) := congrFun e i
    obtain ⟨m, o⟩ := (algebraMap_mem_Zhat (q := t i)).1 (by
      rw [show algebraMap ℚ 𝔸f _ = _ from congrArg Prod.snd e, Prod.snd_sum]
      exact sum_mem fun j _ => mul_mem (mem_lattice_one.1 b j) (k.1 j i).2)
    rw [show (t i).den = 1 by simp [← o], Nat.cast_one, one_mul, show (t i : ℝ) = _ from congrArg Prod.fst e, Prod.fst_sum, add_le_add_iff_left]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ ((‖u‖ + 2 * r) * Q) fun j _ => ?_).trans (by simp))
    exact norm_mul_le_of_le (α := ℝ) ((PiLp.norm_apply_le (real x) j).trans (norm_le_of_mem_closedBall (mem_closedBall_iff_norm.2 a))) (small j i).1
  grw [pow_mul, ← this, inv_mul_cancel_right₀ (by positivity), norm_bump_le]

theorem negligible_high (v : IsVector N α F) {u : ι → Euc (Fin (n + 1))} {r : ι → ℝ} (p : ∀ i, 0 < r i) (bu : Bounded R fun i => ‖u i‖ + 2 * r i)
    (bh : Bounded R fun i => Real.exp |position (h i)|) (z : ∀ i, trunc F (R i) (h i) = 0) :
    Negligible R fun i => (∑' l, bump Ψ (u i) (r i) (rat l ᵥ* (h i)⁻¹.1)) * F (h i) := by
  obtain ⟨C, c, le⟩ := tsum_bump_le two
  obtain ⟨B, b, ex⟩ := Smooth.exists_small (n := n + 1)
  generalize (n + 1) * 4 = m at le
  obtain ⟨A, rapid⟩ := v.rapid (m * 2)
  refine (((Bounded.const C).mul (((Bounded.const 1).add ((Bounded.const (n + 1 : ℝ)).mul (bu.mul (bh.mul (.const B))))).pow m)).mul_negligible
    ((v.negligible_floor R).mul_bounded (.const A)).sqrt).of_le fun i => ?_
  obtain ⟨g, k, γ, small, e⟩ := ex (h i)
  have o : 1 ≤ high (h i) := Grand.Cusp.one_le_height _
  have key := le (u := u i) (p i) (by positivity) small k γ
  have := p i
  have low : ‖F (h i)‖ ≤ floor F (R i) := by simpa [z] using norm_trunc_sub F (R i) (h i)
  have root : high (h i) ^ m * ‖F (h i)‖ ≤ √(floor F (R i) * A) :=
    Real.le_sqrt_of_sq_le (le_of_eq_of_le (by ring) (mul_le_mul low (rapid (h i)) (by positivity) (floor_nonneg ..)))
  rw [← e] at key
  grw [norm_mul, key, ← root, ← mul_assoc _ _ ‖F _‖, mul_assoc C _ (_ ^ m), ← mul_pow]
  gcongr C * ?_ ^ m * _
  linarith

end GaussianTensorProducts.Cusp
