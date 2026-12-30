import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Defs

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations Filter

variable {Ω : Lin} [Tensor Ω] (V : Variety Ω)

class Scales (f : Filter ℝ) : Prop where
  out : f = atTop ∨ V.IsSharp ∧ f = 𝓟 (.Ioi 0)

instance : V.Scales atTop := ⟨.inl rfl⟩

variable (f : Filter ℝ) [i : V.Scales f]
include i

theorem scale_pos : ∀ᶠ t in f, 0 < t := by
  obtain rfl | ⟨-, rfl⟩ := i.out; exacts [eventually_gt_atTop 0, mem_principal_self _]

variable {f} {P : ℝ → Prop} {c : ℝ}

theorem scale_ge (h : ∀ᶠ t in f, P t) : ∀ᶠ t in f, ∀ s, t ≤ s → P s := by
  obtain rfl | ⟨-, rfl⟩ := i.out; exacts [eventually_forall_ge_atTop.2 h, fun t p s l => h (lt_of_lt_of_le p l)]

theorem scale_mul (p : 0 < c) (h : ∀ᶠ t in f, P t) : ∀ᶠ t in f, P (t * c) := by
  obtain rfl | ⟨-, rfl⟩ := i.out; exacts [(tendsto_id.atTop_mul_const p).eventually h, fun t z => h (mul_pos z p)]

theorem mul_scale (p : 0 < c) (h : ∀ᶠ t in f, P t) : ∀ᶠ t in f, P (c * t) := by simpa only [mul_comm c] using V.scale_mul p h

theorem scale_div (p : 0 < c) (h : ∀ᶠ t in f, P t) : ∀ᶠ t in f, P (t / c) := V.scale_mul (inv_pos.2 p) h

end SteinbergRankThree.Hodge.Variety
