import Gln.GaussianModel.TensorProducts.CuspForms.Smooth.Convolution
import Gln.GaussianModel.TensorProducts.CuspForms.Smooth.BoundedHeightLattices
import Gln.GaussianModel.TensorProducts.Zeros.Defs
import Gln.GaussianModel.AllRanks.CuspForms.CentralCharacter

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Filter Topology GaussianTensorProducts.Cusp.Smooth
open GaussianTensorProducts.Cusp (old)
open GaussianFoundations.Ideles (Place)

variable {n N M ℓ : ℕ} {α : Place ℚ → Fin n → ℂ} {F : GL (Fin n) 𝔸 → ℂ}

namespace Cusp.Smooth

theorem apply_inv_toGL_eq (F : GL (Fin n) 𝔸 → ℂ) (h) : old F (toGL h)⁻¹ = F h := by simp [old]

open Rat.HeightOneSpectrum in
theorem mem_place (p : ℓ.Prime) : ↑N ∈ (place ℓ).asIdeal ↔ ℓ ∣ N := by
  have : natGenerator (place ℓ) = ℓ := (congrArg Subtype.val (primesEquiv.apply_symm_apply _)).trans (by simp [p])
  conv_rhs => rw [← this, natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ)), Ideal.apply_mem_of_equiv_iff]

theorem eventually_lipschitz {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : Mat n → V} (d : DifferentiableAt ℝ θ 0) {p : Mat n → Prop}
    (e : ∀ᶠ x in 𝓝 0, p x) : ∀ᶠ Q : ℝ in atTop, ∀ (g : GL (Fin n) ℝ) (ε : ℝ), 0 ≤ ε → ε ≤ Q⁻¹ → (∀ i j, |(g.1 - 1) i j| ≤ ε) →
      ∃ x, g.1 = 1 + .of x ∧ p x ∧ ‖θ x - θ 0‖ ≤ Q * ε := by
  obtain ⟨C, pos, le⟩ := d.isBigO_sub.exists_pos
  obtain ⟨r, o, ball⟩ := Metric.eventually_nhds_iff.1 (e.and le.bound)
  filter_upwards [eventually_ge_atTop C, tendsto_inv_atTop_zero.eventually_lt_const o] with Q a b g ε z l h
  have l' : ‖Matrix.of.symm (g.1 - 1)‖ ≤ ε := (pi_norm_le_iff_of_nonneg z).2 fun i => (pi_norm_le_iff_of_nonneg z).2 (h i)
  obtain ⟨p, k⟩ := ball ((dist_zero_right _).trans_lt ((l'.trans l).trans_lt b))
  exact ⟨_, by simp, p, by grw [k, sub_zero, l', a]⟩

end Cusp.Smooth

theorem exists_vector (f : FormsOfAllRanks.Statement.Eigenform n ℚ) : ∃ N F, IsVector N f.α F := by
  obtain ⟨ne, c⟩ := Grand.Cusp.isCuspForm_iff.1 f.cusp
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨N, z, F, level, smooth, c, d, ne⟩ := exists_smooth ⟨c, f.satake⟩ ne
  refine ⟨N * ∏ v ∈ f.S, v.asIdeal.absNorm, F, fun e => ne (congrFun e _),
    mul_ne_zero z (Finset.prod_ne_zero_iff.2 fun v _ => mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot),
    fun k d => level k fun i j => (Nat.cast_dvd_cast (dvd_mul_right ..)).trans (d i j), smooth, c.1, d, fun v o => c.satake v fun m => o ?_⟩
  exact Ideal.mem_of_dvd _ (Nat.cast_dvd_cast ((Finset.dvd_prod_of_mem (·.asIdeal.absNorm) m).mul_left N)) v.asIdeal.absNorm_mem

namespace IsVector
variable (v : IsVector N α F)
include v

theorem mono (d : N ∣ M) (ne : M ≠ 0) : IsVector M α F := { v with
  level_ne := ne
  level k h := v.level k fun i j => (Nat.cast_dvd_cast d).trans (h i j)
  satake p o := v.satake p (mt (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast d)) o) }

theorem satake_place (p : ℓ.Prime) (out : ¬ℓ ∣ N) : RamanujanBound.Statement.HasSatake (place ℓ) (old F) (α (place ℓ)) := v.satake _ (mt (mem_place p).1 out)

theorem exists_isForm : ∃ S : Finset (Place ℚ), Grand.Cusp.IsForm S α (old F) ∧ ∀ p, p ∈ S ↔ ↑N ∈ p.asIdeal := by
  have : {p : Place ℚ | ↑N ∈ p.asIdeal}.Finite := by
    simpa only [Ideal.dvd_span_singleton] using Ideal.finite_factors (I := .span {(N : NumberField.RingOfIntegers ℚ)}) (by simpa using v.level_ne)
  exact ⟨this.toFinset, ⟨v.cusp, fun p o => v.satake p (by simpa using o)⟩, by simp⟩

theorem translate (g k) : IsVector N α fun h => F (Chain.join g k * h) := by
  have e : old (fun h => F (Chain.join g k * h)) = fun x => old F (x * (toGL (Chain.join g k))⁻¹) := by unfold old; simp
  obtain ⟨S, c, mem⟩ := v.exists_isForm
  replace c := e ▸ c.translate (inv_mem (Grand.Cusp.unitsOff_mono S.empty_subset (join_mem g k)))
  refine ⟨fun z => v.ne_zero (funext fun h => by simpa using congrFun z ((Chain.join g k)⁻¹ * h)), v.level_ne, fun l d h => ?_, ?_, c.1,
    e ▸ v.decays.translate _, fun p o => c.satake p (mt (mem p).1 o)⟩
  · refine .trans (by simp [← mul_assoc, Cusp.Smooth.join_mul]) (v.level (k * l * k⁻¹) (fun i j => ?_) _)
    rw [show (k * l * k⁻¹).1 - 1 = k.1 * (l.1 - 1) * k⁻¹.1 by rw [mul_sub, sub_mul, mul_one, k.mul_inv]; rfl]
    simp only [Matrix.mul_apply]
    exact Finset.dvd_sum fun a _ => (Finset.dvd_sum fun b _ => (d b a).mul_left _).mul_right _
  obtain ⟨θ, d, e⟩ := v.smooth
  let L : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap (E := Mat n) (F' := Mat n) (LinearMap.mulLeftRight ℝ (g.1, g⁻¹.1) :)
  refine ⟨_, ((L.map_zero ▸ d : ContDiffAt _ _ _ (L 0)).comp 0 L.contDiff.contDiffAt).continuousLinearMap_comp
    (BoundedContinuousFunction.compContinuousCLM ℂ ℝ (.mulLeft (Chain.join g k))), ?_⟩
  filter_upwards [(L.continuous.tendsto' 0 0 L.map_zero).eventually e, eventually_unit] with x e ⟨X, o⟩ h
  refine (e _).trans ?_
  rw [germ_eq o, germ_eq (g := g * X * g⁻¹) (by rw [Units.val_mul, Units.val_mul, o, mul_add, add_mul, mul_one, g.mul_inv]; rfl)]
  simp [← mul_assoc, Cusp.Smooth.join_mul]

theorem isCuspForm : RamanujanBound.Statement.IsCuspForm (old F) :=
  Grand.Cusp.isCuspForm_iff.2 ⟨fun z => v.ne_zero (funext fun h => (apply_inv_toGL_eq F h).symm.trans (congrFun z _)), v.cusp⟩

theorem continuous : Continuous F := (v.cusp.continuous.comp toGL.continuous.inv).congr (apply_inv_toGL_eq F)
theorem bounded : ∃ C, ∀ h, ‖F h‖ ≤ C := v.cusp.bounded.imp fun _ l h => apply_inv_toGL_eq F h ▸ l _

theorem right (h γ) : F (h * ratGL γ) = F h := by
  rw [← apply_inv_toGL_eq F, ← apply_inv_toGL_eq F h, map_mul, mul_inv_rev, ← map_inv toGL (ratGL γ), ← map_inv (ratGL (ι := Fin n)), toGL_rationalGL]; exact v.cusp.left _ _

theorem exists_frequency : ∃ τ : ℝ, ∀ t h, F (dilation n t * h) = Complex.exp (τ * t * .I) * F h := by
  obtain ⟨S, c, -⟩ := v.exists_isForm
  obtain ⟨τ, e⟩ := Grand.Cusp.exists_frequency S α
  refine ⟨-τ / n, fun t h => ?_⟩
  rw [← apply_inv_toGL_eq F, (commute_dilation t h).eq, map_mul, mul_inv_rev, ← map_inv, Cusp.Smooth.dilation_inv, toGL_dilation, e _ c, apply_inv_toGL_eq]
  congr 2; push_cast; ring

theorem norm_dilation (t h) : ‖F (dilation n t * h)‖ = ‖F h‖ := let ⟨τ, e⟩ := v.exists_frequency; by simp [e, Complex.norm_exp]

theorem lipschitz : ∀ᶠ Q : ℝ in atTop, ∀ (g : GL (Fin n) ℝ) (h) (ε : ℝ), 0 ≤ ε → ε ≤ Q⁻¹ → (∀ i j, |(g.1 - 1) i j| ≤ ε) →
    ‖F (Chain.join g 1 * h) - F h‖ ≤ Q * ε := by
  obtain ⟨θ, d, e⟩ := v.smooth
  filter_upwards [eventually_lipschitz (d.differentiableAt (by simp)) e] with Q l g h ε a b c
  obtain ⟨x, o, k, l⟩ := l g ε a b c
  simpa [k, e.self_of_nhds, germ_eq o, germ_eq (x := (0 : Mat n)) (g := 1) (by simp)] using ((θ x - θ 0).norm_coe_le_norm h).trans l

theorem rapid (k : ℕ) : ∃ C, ∀ h, Cusp.high h ^ k * ‖F h‖ ≤ C := (v.decays k).imp fun _ l h => by simpa [old, Cusp.high] using l (toGL h⁻¹)

end IsVector
end GaussianTensorProducts
