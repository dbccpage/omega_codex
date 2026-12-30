import Gln.GaussianModel.TensorProducts.CuspForms.Smooth.Germs
import Gln.GaussianModel.AllRanks.CuspForms.CuspHeight

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp.Smooth
open Grand.𝔸
open Grand (𝔸)
open Grand.Cusp (unitsOff scale)

variable {n : ℕ} {h : GL (Fin n) 𝔸}

theorem mem_unitsOff : toGL h ∈ unitsOff n ∅ ↔ ∃ k, Grand.Chain.join (realGL h) k = h := by
  have : toGL h ∈ unitsOff n ∅ ↔ finiteGL h ∈ integralGL _ := by
    simp only [Grand.Cusp.mem_unitsOff_empty, ← map_inv, val_toGL, Matrix.map_apply, toAdele_mem_integral, mem_integralGL, forall_and]; rfl
  exact this.trans (exists_congr fun k => ⟨fun e => by rw [Grand.Chain.join, e, joinGL_parts], fun e => by rw [← e, Grand.Chain.join, finiteGL_joinGL]⟩)

theorem join_mem (g : GL (Fin n) ℝ) (k) : toGL (Grand.Chain.join g k) ∈ unitsOff n ∅ := mem_unitsOff.2 ⟨k, by simp [Grand.Chain.join]⟩

theorem toGL_dilation (t : ℝ) : toGL (dilation n t) = scale (t / n) := by
  have : toAdele (Real.exp (t / n), 1) = (RamanujanBound.Cusp.dilate ℚ (t / n)).1 := GaussianFoundations.Ideles.Adele.ext (by simp [RamanujanBound.Cusp.arch_dilate]) fun v => by
    simpa [RamanujanBound.Cusp.ev_dilate] using congrArg (GaussianFoundations.Ideles.ev v) (withArch_toAdele (Real.exp (t / n)) 1).symm
  ext i j : 2
  by_cases e : i = j <;> simp [val_toGL, val_dilation, scale, e, this]

theorem high_pos (h : GL (Fin n) 𝔸) : 0 < high h := Grand.Cusp.height_pos _

variable (n) in
theorem exists_small [NeZero n] : ∃ B ≥ 0, ∀ h : GL (Fin n) 𝔸, ∃ g k γ, IsSmall (Real.exp |position h| * (B * high h)) g ∧ h = Grand.Chain.join g k * ratGL γ := by
  obtain ⟨B, red⟩ := Grand.Cusp.exists_reduced_mem (Grand.Cusp.isOpen_unitsOff (n := n) (E := ℚ) (S := ∅))
    (fun g m h e => by simpa only [SetLike.mem_coe, Grand.Cusp.mem_unitsOff, e] using m) fun g => by
      obtain ⟨h, γ, _, ⟨k, rfl⟩, e⟩ := exists_joinGL_mul (toGL.symm g⁻¹)
      refine ⟨γ, SetLike.mem_coe.2 (inv_mem_iff.1 ?_)⟩
      rw [mul_inv_rev, toGL.symm_apply_eq.1 e, map_mul, toGL_rationalGL]
      exact (mul_inv_cancel_right _ (RamanujanBound.Cusp.global γ)).symm ▸ join_mem h k
  refine ⟨max B 1, by simp, fun h => ?_⟩
  obtain ⟨γ, x, m, e, le⟩ := red (toGL h⁻¹)
  obtain ⟨x, rfl⟩ : ∃ y, toGL y⁻¹ = x := ⟨(toGL.symm x)⁻¹, by simp⟩
  obtain ⟨k, parts⟩ := mem_unitsOff.1 (inv_mem_iff.1 (map_inv toGL x ▸ m))
  have f : Framed {1} (max B 1 * high h) x := by
    refine ⟨fun i j => ?_, 1, rfl, mod_cast one_le_mul_of_one_le_of_one_le (le_max_right B 1) (Grand.Cusp.one_le_height _), fun i j => ?_⟩
    · have := le i j
      simp only [← map_inv, inv_inv, val_toGL, Matrix.map_apply, norm_arch_toAdele] at this
      have l := mul_le_mul_of_nonneg_right (le_max_left B 1) (high_pos h).le
      exact ⟨this.2.trans l, this.1.trans l⟩
    · rw [← parts, join_inv, Nat.cast_one, one_mul, one_mul]; exact ⟨(k.1 i j).2, (k⁻¹.1 i j).2⟩
  have d : -RamanujanBound.Change.detPos (toGL h⁻¹) = position h := by
    rw [← Grand.Cusp.log_detNorm, Grand.Cusp.detNorm_apply, inorm_det_toGL, map_inv, Real.log_inv]; rfl
  rw [d, Module.finrank_self, Nat.cast_one, mul_one, ← toGL_dilation, show RamanujanBound.Cusp.global γ = _ from (toGL_rationalGL γ).symm, ← map_mul, ← map_mul] at e
  refine ⟨realGL (dilation n (-position h) * x), k, γ⁻¹, (abs_neg (position h) ▸ framed_dilation f _).1, ?_⟩
  refine (inv_eq_iff_eq_inv.1 (toGL.injective e)).trans ?_
  rw [mul_inv_rev, mul_inv_rev, inv_inv, dilation_inv, ← mul_assoc, ← (commute_dilation ..).eq, map_inv, ← parts, dilation, join_mul]
  simp [Grand.Chain.join]

end GaussianTensorProducts.Cusp.Smooth
