import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.CodesAndCurves.Rigidity.Jets
import Gln.GaussianModel.Foundations.CodesAndCurves.Rigidity.AnyConstant
import Gln.GaussianModel.Foundations.LargeExtensions.TiltedSlopes

namespace LanglandsGroupTheory.Steps
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Rigid Lin.Sub Filter Topology

variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι] {Y' Y : L.Sub ι} {φ : Ext L L'} {a : ℝ}

theorem subquotient_map_iff : IsSubbundlePair (φ Y') (φ Y) ↔ IsSubbundlePair Y' Y :=
  ⟨fun h => ⟨φ.bdl_iff.1 h.1, φ.bdl_iff.1 h.2, φ.le_iff.1 h.3⟩, fun h => ⟨φ.bdl_iff.2 h.1, φ.bdl_iff.2 h.2, φ.le_iff.2 h.3⟩⟩

theorem h0_ext (k : φ.KeepsSlopes) (h : IsSubbundlePair Y' Y) (w) : h0 (φ Y') (φ Y) w = h0 Y' Y w := by
  have := Ext.keepsSlopes_iff.1 k 0 h w
  rwa [show (fun i => φ.div ((0 : ι → L.Div) i)) = 0 from funext fun _ => map_zero _] at this

theorem step_ext (k : φ.KeepsSlopes) (h : IsSubbundlePair Y' Y) (a) : step (φ Y') (φ Y) a = φ (step Y' Y a) := by
  have S : Scales (φ.toEmb.toPartialRankEmbedding ⊤) 1 := ⟨zero_le_one, ⟨Class.closed_top, fun _ _ _ => trivial⟩, fun g _ _ => φ.map_perm g _, fun _ => φ.bdl_iff.2,
    fun _ b => by simpa using φ.ht_eq b, fun _ _ h t => by simpa using h0_ext k h t⟩
  simpa using S.step_eq (Y' := Y') (Y := Y) trivial trivial h (fun _ _ _ _ _ _ _ _ => trivial) one_pos a

theorem high_ext (k : φ.KeepsSlopes) : High (φ Y') (φ Y) a ↔ High Y' Y a := by
  have e (h : IsSubbundlePair Y' Y) : SlopesGe 0 (φ Y') (φ Y) a ↔ SlopesGe 0 Y' Y a := by
    have := h0_sub_h1 (φ Y') (φ Y) (-a)
    rw [h0_ext k h, φ.ht_eq h.1, φ.ht_eq h.2, φ.rk_eq, φ.rk_eq, ← h0_sub_h1, sub_right_inj] at this
    rw [slopesGe_iff h, slopesGe_iff (subquotient_map_iff.2 h), this]
  exact ⟨fun h => ⟨subquotient_map_iff.1 h.1, (e (subquotient_map_iff.1 h.1)).1 h.2⟩, fun h => ⟨subquotient_map_iff.2 h.1, (e h.1).2 h.2⟩⟩

variable [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z)

theorem hasSteps : N.field.toClass.HasSteps := fun ι _ Y' Y h y' y a => by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  refine R.ext.mem_of_above R.keeps R.swaps (R.alg_le_above (R.curve.reg_le_alg ?_))
  rw [← step_ext R.keeps.slopes h]
  exact Constants.regular_step (subquotient_map_iff.2 h) (R.curve.reg_of_alg (R.alg y')) (R.curve.reg_of_alg (R.alg y)) a

theorem exists_exp (Z : Flow) (p : 0 < a) : ∃ u, Z.exp u = a := ⟨Z.real (.log a), by rw [Z.exp_real, Real.exp_log p]⟩

end LanglandsGroupTheory.Steps
