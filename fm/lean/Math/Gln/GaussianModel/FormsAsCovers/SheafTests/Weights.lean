import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

noncomputable section
namespace FormsAsCovers.Tests
variable (Λ : Type) [PseudoMetricSpace Λ]

def weights : Subalgebra ℝ (Λ → ℝ) where
  carrier := {w | LocallyLipschitz w}
  add_mem' a b := LocallyLipschitz.add a b
  mul_mem' a b := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ)).locallyLipschitz.comp (LocallyLipschitz.prodMk a b)
  algebraMap_mem' := LocallyLipschitz.const

def Weight : Type := weights Λ

namespace Weight
variable {Λ} (w w' : Weight Λ) (x : Λ) (c : ℝ)

instance instCommRing : CommRing (Weight Λ) := inferInstanceAs (CommRing (weights Λ))
instance : Algebra ℝ (Weight Λ) := inferInstanceAs (Algebra ℝ (weights Λ))
instance : FunLike (Weight Λ) Λ ℝ := ⟨Subtype.val, Subtype.val_injective⟩

def mk (f : Λ → ℝ) (h : LocallyLipschitz f) : Weight Λ := ⟨f, h⟩
def const : Weight Λ := mk _ (.const c)

theorem lipschitz : LocallyLipschitz w := w.2
@[fun_prop] theorem continuous : Continuous w := w.lipschitz.continuous
@[ext] theorem ext {w w' : Weight Λ} (h : ∀ x, w x = w' x) : w = w' := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : Λ → ℝ) (h) : ⇑(mk f h) = f := rfl
@[simp] theorem const_apply : const c x = c := rfl
@[simp] theorem zero_apply : (0 : Weight Λ) x = 0 := rfl
@[simp] theorem one_apply : (1 : Weight Λ) x = 1 := rfl
@[simp] theorem add_apply : (w + w') x = w x + w' x := rfl
@[simp] theorem sub_apply : (w - w') x = w x - w' x := rfl
@[simp] theorem neg_apply : (-w) x = -w x := rfl
@[simp] theorem mul_apply : (w * w') x = w x * w' x := rfl
@[simp] theorem smul_apply : (c • w) x = c * w x := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (w : ι → Weight Λ) : (∑ i ∈ s, w i) x = ∑ i ∈ s, w i x :=
  map_sum (AddMonoidHom.mk' (fun w : Weight Λ => w x) fun _ _ => rfl) ..

def clip : Weight Λ := mk _ ((w.lipschitz.const_min 1).const_max (-1))

theorem clip_apply : w.clip x = max (-1) (min 1 (w x)) := rfl
theorem abs_clip_apply_le_one : |w.clip x| ≤ 1 := by simp [clip, abs_le]

theorem mul_clip_inv_smul_of_abs_le {w : Weight Λ} {x} {c : ℝ} (p : 0 < c) (h : |w x| ≤ c) : c * (c⁻¹ • w).clip x = w x := by
  simp [clip, mul_max_of_nonneg _ _ p.le, mul_min_of_nonneg _ _ p.le, p.ne', abs_le.1 h]

theorem exists_bump {U} (h : U ∈ nhds x) : ∃ w : Weight Λ, 1 < w x ∧ ∀ y, 0 ≤ w y ∧ (w y ≠ 0 → y ∈ U) := by
  obtain ⟨r, p, s⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨(2 / r) • mk _ (((LocallyLipschitz.const r).sub (LipschitzWith.dist_left x).locallyLipschitz).const_max 0), by simp [p.le, p.ne'],
    fun y => ⟨by simp [p], fun h => s (by simpa [p.ne'] using h)⟩⟩

theorem exists_lipschitz {K : Set Λ} (h : IsCompact K) (b : ∀ x, |w x| ≤ 1) : ∃ (f : Λ → ℝ) (L : _), LipschitzWith L f ∧ (∀ x, |f x| ≤ 1) ∧ K.EqOn w f := by
  obtain ⟨L, l⟩ := w.lipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact h
  obtain ⟨f, l, e⟩ := l.extend_real
  exact ⟨_, L, (l.const_min 1).const_max (-1), by simp [abs_le], fun x m => by simp [← e m, abs_le.1 (b x)]⟩

end Weight
end FormsAsCovers.Tests
