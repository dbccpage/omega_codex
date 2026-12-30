import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Growth.RiemannRochBound
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.LineBundles

namespace RankTwoForms.Hybrid.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology
open Maass.Varieties.Growth (hasRoots_of_ray)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] [Nonempty ι] {V : Variety Ω ι} {X : Sys Ω} {u k : ℕ → ℕ} {t v : ℝ}
  (x : V.family.Rational fun _ => X)
include x

local notation "d" => Fintype.card ι

theorem vol_line (p : ∀ᶠ i in hyperfilter ℕ, 1 ≤ u i) : (NS.cls (V.family.scale u) fun i => X ^ u i).vol = V.family.vol (V.family.cls fun _ => X) := by
  rw [show V.family.scale u = V.family.scale fun i => max (u i) 1 by simp [scale], NS.vol_mk,
    cls_congr (Y := fun i => X ^ max (u i) 1) (p.mono fun _ h => by rw [max_eq_left h])]
  simpa [Varieties.vol] using congrArg (· / ((d).factorial : ℝ)) (inter_line (X := fun _ : Unit => X) (u := fun i => max (u i) 1) (fun _ => x) (by simp) (.X (.inl ()) ^ d))

variable (top : Tendsto u (hyperfilter ℕ) atTop)
include top

omit [Complete Ω] [Nonempty ι] in
theorem even_pow (h : Tendsto (fun n => (k n / u n : ℝ)) (hyperfilter ℕ) (𝓝 t)) : (V.family.scale u).Even (fun n => X ^ k n) (t • V.family.deg fun _ => X) := by
  refine Over.even_of_tendsto (x.over.pows k) (fun i => h.mul_const (V.family.deg (fun _ => X) i)) fun i ε e => ?_
  filter_upwards [top.eventually (x.eventually_even i (C := |t| + 1) (by positivity) e), top.eventually_ge_atTop 1,
    h.eventually_le_const ((le_abs_self t).trans_lt (lt_add_one _))] with n h p c
  have q : (1 : ℝ) ≤ u n := mod_cast p
  obtain ⟨_, h⟩ := h.exists
  have := h (k n) ((div_le_iff₀ (by positivity)).1 c)
  simp only [scale_unit, Variety.family_unit, max_eq_left q] at this ⊢
  rwa [show k n / u n * V.family.deg (fun _ => X) i * (1 * u n) = k n * (V.family.deg (fun _ => X) i * 1) by field_simp]

theorem line (e : V.family.vol (V.family.cls fun _ => X) = v) (p : 0 < v) : Line (V.family.scale u) (fun i => X ^ u i) v := by
  have o : (V.family.scale u).Over fun n => X ^ u n := x.over.pows _
  have one := top.eventually_ge_atTop 1
  refine ⟨p, ⟨_, hasRoots_of_ray (𝓕 := V.family.scale u) (s := 1) (tendsto_natCast_atTop_atTop.comp top) (fun _ _ => even_pow x top)
    (tendsto_const_nhds.congr' (one.mono fun _ h => (div_self (by positivity)).symm))⟩, (vol_line x one).trans e, (price_hull_le_parameter₂ o p.le).antisymm ?_⟩
  refine le_of_forall_sub_le fun ε ε0 => ge_of_tendsto (x := 𝓝[>] 0) ((tendsto_hullAt o p.le).comp
    ((continuous_pi fun _ : ι => continuous_id (X := ℝ)).continuousWithinAt.tendsto_nhdsWithin fun _ p _ => p)) ?_
  filter_upwards [hasVolume x v p.le ε ε0, self_mem_nhdsWithin] with η h (z : 0 < η)
  refine ge_of_tendsto (Volume.tendsto_term_hull o (fun _ => z) p.le) ?_
  filter_upwards [top.eventually h, one] with n h z
  simpa [volume_eq_vol (.cls _), e, hullAt, z, add_comm] using (abs_le.1 h).1

theorem line_pow (e : (NS.cls (V.family.scale u) fun i => X ^ u i).vol = v) (p : 0 < v) (t : ℕ) (t0 : t > 0) : Line (V.family.scale u) ((fun i => X ^ u i) ^ t) (t ^ d * v) := by
  rw [vol_line x (top.eventually_ge_atTop 1)] at e
  rw [show (fun i => X ^ u i) ^ t = fun i => (X ^ t) ^ u i from funext fun _ => pow_right_comm ..]
  exact line (x.pow t) top ((congrArg _ (cls_pow x t)).trans (e ▸ vol_smul ..)) (by positivity)

end RankTwoForms.Hybrid.Growth
