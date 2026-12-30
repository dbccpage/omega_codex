import Gln.GaussianModel.RankTwo.Automorphic.Shimura.WignerDecay

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F] {Φ Ψ : Adele F → ℂ}

theorem conj_theta (g) : conj (theta Φ Ψ g) = theta Ψ Φ g := by
  rw [theta, Complex.conj_tsum, ← tsum_comp_neg]
  refine tsum_congr fun v => (conj_wigner _).trans (congrArg _ (funext fun i => ?_))
  simp [vec_apply, add_comm]

theorem modular_theta : IsModular (theta Φ Ψ) := fun γ _ g => by
  simp only [theta, vec_rationalToAdelicGL2_mul]
  exact Equiv.tsum_eq ⟨(· ᵥ* γ.1), (· ᵥ* γ⁻¹.1), fun _ => by simp, fun _ => by simp⟩ fun v => wigner Φ Ψ (vec v g)

theorem Test.theta_one (h : Test Φ) (k : Test Ψ) : theta Φ Ψ 1 = (∑' a : F, Φ (algebraMap F _ a)) * conj (∑' a : F, Ψ (algebraMap F _ a)) := by
  let e : F × F ≃ F × F := ⟨fun z => (z.2 + z.1, z.2 - z.1), fun z => ((z.1 - z.2) / 2, (z.1 + z.2) / 2), fun _ => by ext <;> simp, fun _ => by ext <;> dsimp <;> ring⟩
  have a := h.bruhat.summable.norm
  have b := k.bruhat.conjugate.summable.norm
  rw [Complex.conj_tsum, tsum_mul_tsum_of_summable_norm a b, ← e.tsum_eq, theta, ← (finTwoArrowEquiv F).symm.tsum_eq,
    Summable.tsum_prod (by exact (finTwoArrowEquiv F).symm.summable_iff.2 ((h.rapid k).summable_vec 1)),
    Summable.tsum_prod (by exact e.summable_iff.2 (summable_mul_of_summable_norm a b))]
  refine tsum_congr fun p => ?_
  have := ((h.translate (algebraMap F _ p)).mul (k.translate (-algebraMap F _ p)).regular.conjugate).bruhat.poisson
  conv_rhs at this => rw [← (Equiv.mulLeft₀ (4 : F) (by simp)).tsum_eq]
  simpa [e, wigner, transform₁, vec_apply, sub_eq_add_neg, map_ofNat] using this.symm

namespace Tensor
variable (X Y : Tensor F)

theorem act_act (x t y s) : (X.act y s).act x t = X.act (x + t.1 ^ 2 * y) (t * s) := by
  have : borelGL x t * borelGL y s = borelGL (x + t.1 ^ 2 * y) (t * s) := by
    rw [borelGL, borelGL, mul_assoc, ← mul_assoc (diagonalGL ..), diagonalGL_mul_upper, mul_assoc, diagonalGL_mul, ← mul_assoc, ← AddChar.map_add_eq_mul,
      borelGL, inv_inv, mul_inv, sq]; rfl
  ext z
  · simp only [act_φ, Vectors.rightBy_apply, mul_assoc, this]
  · simp only [act_Φ, chirp, ← mul_assoc, psi_mul_psi, Units.val_mul]; ring_nf

@[simp] theorem act_zero_one : X.act 0 1 = X := by
  ext z
  · simp only [act_φ, borelGL, AddChar.map_zero_eq_one]; simp
  · simp [chirp]

theorem density_act (x t g) : (X.act x t).density (Y.act x t) g = (inorm t : ℂ)⁻¹ * X.density Y (g * borelGL x t) := by
  simp only [density, theta, act, wigner_chirp, vec_mul, tsum_mul_left, Vectors.rightBy_apply]; ring

@[fun_prop] theorem continuous_density : Continuous (X.density Y) := .mul (by fun_prop) (X.test.rapid Y.test).continuous_theta

theorem modular_density : IsModular (X.density Y) := fun γ d g => by rw [density, X.modular γ d, Y.modular γ d, modular_theta γ d]; rfl

theorem integrable_density : Integrable (X.density Y) (slLaw F) := by
  have r := X.test.rapid Y.test
  have := (IsModular.siegel (H := ⇑(X.φ * star Y.φ)) (fun γ d g => by simp [X.modular γ d, Y.modular γ d]) (map_continuous _).measurable
    ⟨_, BoundedContinuousFunction.norm_coe_le_norm _⟩ r.continuous.measurable r.integrable).1
  refine ((((X.φ * star Y.φ).integrable _).mul_const (wigner X.Φ Y.Φ 0)).add this).congr (.of_forall fun g => ?_)
  rw [density, theta, ← (r.summable_vec g).tsum_subtype_add_tsum_subtype_compl {0}, tsum_singleton 0 fun v => wigner X.Φ Y.Φ (vec v g), vec_zero, mul_add]; rfl

theorem conj_density (g) : conj (X.density Y g) = Y.density X g := by simp [density, conj_theta, mul_comm]

theorem conj_pair : conj (X.pair Y) = Y.pair X := by simp only [pair, ← integral_conj, conj_density]

theorem integral_density_mul {h : GA F} (d : h.det = 1) : ∫ g, X.density Y (g * h) ∂slLaw F = X.pair Y :=
  (X.modular_density Y).integral_mul (X.continuous_density Y).stronglyMeasurable d

theorem pair_act (x t) : (X.act x t).pair (Y.act x t) = (inorm t : ℂ)⁻¹ * X.pair Y := by
  rw [pair, funext (density_act X Y x t), integral_const_mul, integral_density_mul _ _ (det_borelGL x t)]

theorem density_borel (x t) : X.density Y (borelGL x t) = inorm t * ((X.act x t).value * conj (Y.act x t).value) := by
  rw [← inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.2 (inorm_pos t).ne'), ← one_mul (borelGL x t), ← density_act, density,
    Test.theta_one (test _) (test _), value, value, map_mul]; ring

end Tensor
end Automorphic.Shimura
