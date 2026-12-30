import Gln.GaussianModel.QuaternionForms.Spectral.Quotient.PowerSeriesLattices
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.BaseChange
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.Theorems
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Order.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MulOpposite
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {F κ : Type} [VField F] [Fintype κ]

namespace SeriesMeasure

variable {K J : RIdeal (𝒪 F)⟦X⟧} {p : κ → 𝒪 F} {b : κ → (𝒪 F)⟦X⟧} {f g : (𝒪 F)⟦X⟧} {r : ℝ}

theorem rk_basis {A : Type} [NRing A] [HasRank A] [Bezout A] {I : RIdeal A⟦X⟧} {p : κ → A} {b} (B : IsBasisMod C I p b) :
    SRk ⊤ I = ∑ i, .ofReal (rkOf (p i)) := by
  refine (DiscSeries.along_eq Rk B.rem (fun f a => funext (B.rem_mul f a)) (Y := .pi univ fun i => img (p i)) (Y' := ⊥) (fun y => ?_)
    fun _ => B.rem_eq_zero.symm).trans (by rw [← Submodule.pi_univ_bot, Gauge.pi]; simp)
  simp only [Submodule.mem_pi, mem_img_idem (B.idem _)]
  exact ⟨fun k => ⟨_, trivial, funext fun i => (DiscSeries.rem_sum B y i).trans (k i trivial)⟩, fun ⟨f, _, e⟩ i _ => e ▸ B.idem_rem f i⟩

theorem len_add_le (B : IsBasisMod C K p b) (m : f ∈ J) (i) {s : ℝ} (o : 0 ≤ s) :
    SLen ⊤ (K ⊔ J ⊔ deep s) + .ofReal (s * rks 0 (B.rem f i : F)) ≤ .ofReal s * SRk ⊤ K := by
  classical
  let j := Refine.rem B
  have e : Refine.sub (K ⊔ deep s) = (mulϖ s ⊤).comap j := Submodule.ext fun _ => B.mem_sup_deep_iff.trans mem_mulϖ_top_pi.symm
  have g : j.range = Mx.img (.diagonal p) := le_antisymm
    (by rintro _ ⟨f, rfl⟩; exact ⟨j f, funext fun i => (Matrix.mulVec_diagonal ..).trans (B.idem_rem f i)⟩)
    (by rintro _ ⟨r, rfl⟩; exact ⟨∑ i, b i * C (r i), funext fun i => (B.rem_eq (r := r) (by simp) i).trans (Matrix.mulVec_diagonal ..).symm⟩)
  calc _ ≤ SLen ⊤ (K ⊔ J ⊔ deep s) + SLen (K ⊔ J ⊔ deep s) (K ⊔ deep s) := add_le_add le_rfl ?_
    _ = Len j.range (mulϖ s ⊤) := by rw [SLen.add_of_le le_top (sup_le_sup_right le_sup_left _), Refine.along_eq, e, Len.range_left]; rfl
    _ ≤ Len j.range (mulϖ s j.range ⊔ ⊥) := by rw [sup_bot_eq]; gcongr; exact le_top
    _ = _ := by
      rw [saturated_bot_pi.Len_level (g ▸ DiscSeries.fg_img _), Rk.range_left, Refine.along_eq]
      congr 2; exact Submodule.ext fun _ => B.rem_eq_zero
  refine (le_add_self.trans (sub_zero s ▸ add_le_poleAt o (B.rem f i : F))).trans ?_
  rw [← Len_img_mulϖ, Refine.along_eq]
  refine le_trans (Len.mono (img_le.2 ?_) ?_) (Len.map_le (.proj i ∘ₗ j) ..)
  · exact ⟨f, Submodule.mem_sup_left (S := K ⊔ J) (Submodule.mem_sup_right m), rfl⟩
  rintro _ ⟨f, m, rfl⟩; exact mem_mulϖ_top.2 (B.mem_sup_deep_iff.1 m i)

theorem red_dvd (B : IsBasisMod C (img g) p b) (k : SRk ⊤ (img g) = .ofReal r)
    (t : Tendsto (fun s => SLen ⊤ (img g ⊔ J ⊔ deep s) / .ofReal s) (𝓝[>] 0) (𝓝 (.ofReal r))) (m : f ∈ J) : ∃ q, red.series f = red.series (g * q) := by
  have z (i) : red (B.rem f i) = 0 := by
    have : ENNReal.ofReal r + .ofReal (rks 0 (B.rem f i : F)) ≤ .ofReal r + 0 := le_of_tendsto (t.add_const _) (eventually_nhdsWithin_of_forall fun s o => by
      have n := (ENNReal.ofReal_pos.2 o).ne'
      rw [← ENNReal.mul_le_mul_iff_right n (by simp), mul_add, ENNReal.mul_div_cancel n (by simp), ← ENNReal.ofReal_mul (le_of_lt o), add_zero, ← k]
      exact len_add_le B m i (le_of_lt o))
    exact red_eq_zero.2 (le_antisymm (by simpa using ENNReal.le_of_add_le_add_left (by simp) this) (rks_nonneg ..))
  exact (mem_img.1 (B.sub_rem f)).imp fun q e => by simp [← e, z]

end SeriesMeasure

open SeriesMeasure

theorem SeriesSpace.IsKernel.constReduction_of_tendsto {T : SeriesSpace F} [VComplete F] {K : RIdeal (𝒪 F)⟦X⟧} (h : T.IsKernel K) {r : ℝ}
    (k : SRk ⊤ K = .ofReal r)
    (t : Tendsto (fun s => SLen ⊤ (K ⊔ T.orderOver (𝒪.ofConst F) r ⊔ deep s) / .ofReal s) (𝓝[>] 0) (𝓝 (.ofReal r))) : ConstReduction K := by
  obtain ⟨f, rfl, -⟩ := h.exists_img
  obtain ⟨_, _, _, B⟩ := h.lattice
  obtain ⟨g, n, -, e, d⟩ := T.exists_order_eq r
  obtain ⟨p, -, -, D⟩ := QuaternionForms.exists_division (z := ()) d apart_unit
  have B' : IsBasisMod C (img ((𝒪.ofConst F).series g)) _ _ := (D.map_of_dvd (𝒪.ofConst F).toRingHom d).1
  have k' : SRk ⊤ (img ((𝒪.ofConst F).series g)) = .ofReal r := by
    simpa [T.order_of_nonpos, ← e, rk_basis D.1, rk_basis B'] using T.rk_order (s' := r) le_rfl
  rw [orderOver, ← e, RIdeal.push_img] at t
  obtain ⟨q, u⟩ := red_dvd B k t (self_mem_img _)
  obtain ⟨q', w⟩ := red_dvd B' k' (by rwa [sup_comm (img f)] at t) (self_mem_img f)
  obtain ⟨g', d⟩ := d
  have d : g' * g = X ^ n := sub_eq_zero.1 (D.regular (by rw [mul_sub, ← mul_assoc, ← d, PowerSeries.X_pow_mul, sub_self]))
  have o : red.series (q' * q) = 1 := PowerSeries.X_pow_mul_cancel (k := n) (by
    have := congrArg (red.series ((𝒪.ofConst F).series g') * ·) u
    rw [map_mul, w] at this
    simp only [← map_mul, ← mul_assoc, d] at this
    simpa [mul_assoc] using this.symm)
  refine ⟨f * q, img_mul_unit (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_red.1 (.of_mul_eq_one_right (red (PowerSeries.constantCoeff q')) ?_))),
    fun m => ⟨_, (coeff m g).mem, red_eq_red.1 (?_ : _ = red (𝒪.ofConst F (coeff m g)))⟩⟩
  · simpa only [NHom.coeff_series₁, PowerSeries.coeff_zero_one, PowerSeries.coeff_zero_eq_constantCoeff_apply (q' * q), map_mul (PowerSeries.constantCoeff),
      map_mul red] using congrArg (coeff 0) o
  · simpa only [NHom.coeff_series₁] using congrArg (coeff m) u.symm

end QuaternionForms
