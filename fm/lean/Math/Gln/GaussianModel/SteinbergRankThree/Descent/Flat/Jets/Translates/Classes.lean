import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Translates.Systems

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology

theorem Hodge.exists_norm_le_of_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [LorentzAxis E] {h : E} (p : h ⬝ h = 1) :
    ∃ C > 0, ∀ a : E, ‖a‖ ^ 2 ≤ C * (2 * (h ⬝ a) ^ 2 - a ⬝ a) := by
  obtain l | l := lt_or_gt_of_ne fun e : axis ⬝ h = 0 => one_pos.not_ge (p.ge.trans (by rw [dot_self, e]; simp))
  · simpa [p] using Timelike.exists_norm_le (h := -h) ⟨by simp [p], by simpa⟩
  · simpa [p] using Timelike.exists_norm_le ⟨by simp [p], l⟩

namespace Surface.Var

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) [v.Pointed]
  {X : Sys Ω} {c ε : ℝ}

def shiftCl (g : G) : v.variety.Cl →L[ℝ] v.variety.Cl := (Map.act v g).towerHom.cl

@[simp] theorem dot_shiftCl (g a b) : v.shiftCl g a ⬝ v.shiftCl g b = a ⬝ b := by simp [shiftCl]

@[simp] theorem shiftCl_H (g) : v.shiftCl g v.H = v.H := (Map.cl_H ..).trans (one_smul ..)

@[simp] theorem H_dot_shiftCl (g a) : v.H ⬝ v.shiftCl g a = v.H ⬝ a := by rw [← v.dot_shiftCl g v.H a, shiftCl_H]

theorem exists_norm_shiftCl_le : ∃ C, ∀ g a, ‖v.shiftCl g a‖ ≤ C * ‖a‖ := by
  obtain ⟨C, -, le⟩ := exists_norm_le_of_unit v.tower.H_dot_H
  obtain ⟨D, k⟩ := banach_steinhaus (g := v.shiftCl) fun a =>
    ⟨_, fun g => Real.le_sqrt_of_sq_le (y := C * (2 * (v.H ⬝ a) ^ 2 - a ⬝ a)) (by simpa using le (v.shiftCl g a))⟩
  exact ⟨D, fun g => ContinuousLinearMap.le_of_opNorm_le _ (k g)⟩

variable {v} {ξ ζ : v.variety.Cl}

theorem finite_shifted (x : v.variety.Finite X) (g) : v.variety.Finite (v.shifted g X) := (Map.act v g).towerHom.finite x

theorem cls_shifted (x : v.variety.Finite X) (g) : v.variety.cls (v.shifted g X) = v.shiftCl g (v.variety.cls X) :=
  ((Map.act v g).towerHom.cl_cls x).symm

theorem isClosed_shiftCl {I : Type} (l : Filter I) (u : I → G) {h : v.variety.Cl → ℝ} {k : v.variety.Cl → v.variety.Cl} (c : Continuous h)
    (d : Continuous k) : IsClosed {a | ∀ ε > 0, ∀ᶠ i in l, h a ≤ k a ⬝ v.shiftCl (u i) a + ε} := isClosed_of_closure_subset fun a m ε e => by
  obtain ⟨C, le⟩ := v.exists_norm_shiftCl_le
  let f (b) := h a - h b + ‖k b - k a‖ * (C * ‖a‖) + ‖k b‖ * (C * ‖b - a‖)
  obtain ⟨b, near : f b ≤ ε / 2, p⟩ := mem_closure_iff_nhds.1 m _
    ((Continuous.tendsto' (f := f) (by fun_prop) a 0 (by simp [f])).eventually_le_const (half_pos e))
  filter_upwards [p _ (half_pos e)] with i p
  have q (x y) := le_of_abs_le ((abs_dot_le x _).trans (mul_le_mul_of_nonneg_left (le (u i) y) (norm_nonneg _)))
  have := add_le_add (q (k b - k a) a) (q (k b) (b - a))
  simp only [map_sub, dot_sub, sub_dot, f] at this near; linarith

theorem eventually_le_dot_shiftCl (x : Nef ξ) (z : Nef ζ) : ∀ ε > 0, ∀ᶠ g in 𝓝 1, ξ ⬝ ζ ≤ ξ ⬝ v.shiftCl g ζ + ε := by
  refine Nef.induction (isClosed_shiftCl _ id (by fun_prop) continuous_const) (fun X f t t0 ε e => ?_) z
  obtain ⟨C, le⟩ := v.exists_norm_shiftCl_le
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e t
  obtain ⟨δ, d, k⟩ := exists_dot_le f x p (C * ‖v.variety.cls X‖)
  filter_upwards [eventually_covers_shifted (v := v) f.over d] with g c
  have := mul_le_mul_of_nonneg_left (k _ (finite_shifted f g) (cls_shifted f g ▸ le g _) c.1 c.2) t0
  simp only [map_smul, dot_smul, ← cls_shifted f]; linarith

theorem eventually_dot_shiftCl_le (x : Nef ξ) (z : Nef (c • v.H - ξ)) (e : 0 < ε) : ∀ᶠ g in 𝓝 1, ξ ⬝ v.shiftCl g ξ ≤ ξ ⬝ ξ + ε :=
  (eventually_le_dot_shiftCl z x ε e).mono fun g h => by simp only [sub_dot, smul_dot, H_dot_shiftCl] at h; linarith

end Surface.Var
end SteinbergRankThree
