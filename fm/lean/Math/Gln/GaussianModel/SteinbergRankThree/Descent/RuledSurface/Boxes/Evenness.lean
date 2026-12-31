import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Identification
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.FineLineBundles
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.TiltedHeights

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
variable {G : HaarGroup} {B : Base G} {h : Height B.V.const B.V.field} {N ξ : B.SurfaceClass} {X : Sys B.Ω} {ε t : ℝ}

def Base.Flow.Rescales (Φ : B.Flow) (h : Height B.V.const B.V.field) : Prop := ∀ ⦃X : Sys B.Ω⦄, X.Over B.V.const B.V.field → ∀ s, ∀ Λ > 0,
  h.tilt (Φ.sys s X) (Real.exp s * Λ) = Real.exp s * h.tilt X Λ

namespace Measures
variable (m : Measures h N)
include m

theorem tendsto_tilt (x : B.V.Finite X) : Tendsto (h.tilt X) atTop (𝓝 (N ⬝ B.V.cls X)) := by
  have f : B.V.Finite (sys X.source X.kernel) := by simpa
  convert (Gauss.tendsto_tilt (m.bdl f)).div_const X.rank using 2
  · rfl
  · simp [m.ht f, chern, x.over.pos.ne']

theorem tilt_le (x : B.V.Finite X) {Λ : ℝ} (l : 0 ≤ Λ) : h.tilt X Λ ≤ N ⬝ B.V.cls X :=
  ge_of_tendsto (m.tendsto_tilt x) ((eventually_ge_atTop Λ).mono fun _ => h.tilt_mono X l)

theorem even_pad (e : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ p in B.V.pads η, h.Even p.1 0 ε ε := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_mul_const (N ⬝ B.H)).tendsto 0).eventually_lt_const (u := min ε (ε * ε))
    (by simp [e]))] with η n small
  filter_upwards [B.eventually_width (lt_add_one η), (((show Continuous fun a => N ⬝ a by fun_prop).tendsto _).comp
    (B.v.tower.tendsto_pads n)).eventually_le_const (u := min ε (ε * ε)) (by rwa [dot_smul])] with p w l
  exact (Height.block_of_tilt (B.V.width_over w) e ((m.tilt_le (.of_width w) e.le).trans l) (min_le_right ..)).even (min_le_left ..) le_rfl le_rfl

theorem even_fine {Φ : B.Flow} (r : Φ.Rescales h) (ξ) (t0 : 0 < t) (e : 0 < ε) :
    ∀ᶠ Z in B.near ξ, ∀ᶠ n in atTop, h.Even (Φ.fine t n Z) (t * (N ⬝ ξ)) ε ε := by
  wlog e1 : ε ≤ 1
  · exact (this m r ξ t0 one_pos le_rfl).mono fun _ k => k.mono fun _ k => k.mono (le_of_not_ge e1) (le_of_not_ge e1)
  obtain ⟨c, c0, c1, c2⟩ := ((eventually_le_nhds (show 0 < ε / 5 by positivity)).and (((show Continuous fun c => c * (t * (N ⬝ ξ) + 9 * (c * ε / 8))
    by fun_prop).tendsto 0).eventually_le_const (u := (ε / 5) ^ 2) (by simp [e]))).exists_gt
  have g : 0 < c * ε / 8 / t := by positivity
  filter_upwards [B.near_finite ξ, (((show Continuous fun a => N ⬝ a by fun_prop).tendsto _).comp (B.tendsto_near ξ)).eventually
    (Ioo_mem_nhds (sub_lt_self _ g) (lt_add_of_pos_right _ g))] with Z z ⟨lo, hi⟩
  filter_upwards [eventually_gt_atTop 0, ((m.tendsto_tilt z).comp (tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos c0 t0)
    |>.atTop_div_const two_pos)).eventually_const_le lo] with n n0 lo
  have eq {Λ : ℝ} (l : 0 < Λ) : h.tilt (Φ.sys (Real.log (t / n)) Z) Λ = t / n * h.tilt Z (Λ / t * n) := by
    have := r z.over (Real.log (t / n)) (Λ / t * n) (by positivity)
    rwa [Real.exp_log (by positivity), show t / n * (Λ / t * n) = Λ by field] at this
  dsimp only [Function.comp] at lo hi
  rw [Base.Flow.fine, Φ.sys_pow z.over]
  convert Height.even_pow (h := h) (D := t * (N ⬝ ξ) / n) (δ := c * ε / 8 / n) (m := n) (Φ.over_sys z.over (Real.log (t / n))) c0 ?_ ?_ e1
    (le_of_eq (by field)) c1 (c2.trans_eq' (by field)) using 1
  · field
  · field
  · grw [eq c0, m.tilt_le z (by positivity), hi]; exact le_of_eq (by field)
  · grw [eq (half_pos c0), show c / 2 / t * n = c / t * n / 2 by ring, ← lo]; exact le_of_eq (by field)

end Measures
end SteinbergRankThree.Descent
