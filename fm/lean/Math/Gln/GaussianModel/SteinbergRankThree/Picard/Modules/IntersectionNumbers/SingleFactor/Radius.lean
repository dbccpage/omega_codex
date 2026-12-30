import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Tame
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.Main
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.StableHulls
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.GrowthBounds

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Family Filter Topology

theorem Hodge.IsHull.mem_Icc_radius {h : ℝ → ℝ} {a : ℝ} (i : IsHull h) (z : 0 ≤ a) :
    h (a ^ 2) ∈ Set.Icc (meanRadius h a ^ 2) (a * meanRadius h a) := by
  obtain ⟨σ, m, k⟩ := i.exists_tail
  have start {x} (z : 0 ≤ x) : σ x * x ≤ meanRadius h x ∧ meanRadius h x ≤ x := by
    have := (k le_rfl z).2.2
    simp only [meanRadius_zero, sub_zero] at this
    exact ⟨this.1, this.2.trans (mul_le_of_le_one_left z (m 0).2)⟩
  constructor
  · refine sub_nonpos.1 ((le_of_steps (fun x => meanRadius h x ^ 2 - h (x ^ 2)) (2 * a * σ ·) z fun x y z l b => ?_).trans_eq (by simp [i.zero]))
    obtain ⟨s, ⟨p, -⟩, -, q⟩ := k z l
    linarith [mul_le_mul_of_nonneg_left (add_le_add (start z).2 (start (z.trans l)).2) (sub_nonneg.2 (i.radius_mono z l)),
      mul_le_mul_of_nonneg_right q (add_nonneg z (z.trans l)),
      mul_le_mul_of_nonneg_left (add_le_add (l.trans b) b) (mul_nonneg (sub_nonneg.2 s) (sub_nonneg.2 l))]
  · refine sub_nonpos.1 ((le_of_steps (fun x => h (x ^ 2) - x * meanRadius h x) (a * σ ·) z fun x y z l b => ?_).trans_eq (by simp [i.zero]))
    obtain ⟨s, ⟨-, p⟩, q, -⟩ := k z l
    linarith [mul_le_mul_of_nonneg_left (start z).1 (sub_nonneg.2 l), mul_le_mul_of_nonneg_right q (z.trans l),
      mul_le_mul_of_nonneg_left b (mul_nonneg (sub_nonneg.2 s) (sub_nonneg.2 l))]

namespace Picard.Modules.Numbers

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {T : ℕ → Frame Ω G P} {β : Profile G} {L L' Y : ℕ → Sys Ω} {w r : ℝ}

theorem Single.radiiAdd : 𝓕.RadiiAdd := fun _ _ _ _ => le_hull_mul v.tower.isSharp v.tower.isTame

variable (c : IsCell S β) (one : 1 ≤ w) (t : ∀ᶠ n in 𝓕.𝒰, T n ∈ v.frames ∧ (T n).width = w * 𝓕.unit n)
include c one t

theorem Single.fits : ∀ᶠ n in 𝓕.𝒰, v.tower.Fits (T n) (𝓕.unit n • β) := t.mono fun n t => by
  have u := 𝓕.unit_pos n
  refine ⟨t.1, ⟨v.subset t.1, (Divisor.tsupport_smul_subset ..).trans (c.small.trans interior_subset), ?_⟩, Level.bot_fixes, Divisor.area_pos.1 ?_⟩
  · rw [Divisor.peak_smul, max_eq_left u.le, t.2]; nlinarith [c.wide]
  · simpa [u.le, u] using Divisor.area_pos.2 c.ne_zero

theorem Single.width : ∀ᶠ n in 𝓕.𝒰, v.variety.Width (v.pad (T n) (𝓕.unit n • β)) (3 * w * 𝓕.unit n) := by
  filter_upwards [Single.fits c one t, t] with n f t
  rw [mul_assoc, ← t.2]; exact v.width_pad' f.mem f.fits f.ne_zero f.fixes

theorem Single.le_radius : ∀ᶠ W in 𝓕.pads 𝓕.unit,
    1 + w - 14 * S.bound * β.peak ≤ 𝓕.radius (fun n => (W n).1 * v.pad (T n) (𝓕.unit n • β)) (1 + w) := by
  have x := Single.width c one t
  have tame : 𝓕.IsTame fun n => v.pad (T n) (𝓕.unit n • β) := fun _ e => ⟨_, x.mono fun _ x => .of_width x e.le⟩
  have area := Divisor.area_pos.2 c.ne_zero
  have own := tame.hullIn_eq (B := w ^ 2 / β.area) (by
    filter_upwards [Single.fits c one t, t] with n f t
    rw [v.size_pad, v.rank_pad f.fits, t.2, Divisor.area_smul, max_eq_left (𝓕.unit_pos n).le]
    exact le_of_eq (by field)) one_pos
  simp only [one_mul] at own
  have : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in v.variety.pads (𝓕.unit n), (1 + w) * (1 + w - 14 * S.bound * β.peak) - (𝓕.unit n)⁻¹ ≤
      (p.1 * v.pad (T n) (𝓕.unit n • β)).hull v.const (p.2 * 𝓕.unit n ^ 2 * (1 + w) ^ 2) / (p.2 * 𝓕.unit n ^ 2) := by
    filter_upwards [Single.fits c one t, t] with n f t
    have u := 𝓕.unit_pos n
    refine v.tower.eventually_pads.2 fun R m e => ?_
    filter_upwards [Surface.Var.Leaves.le_hull (ι := Unit) (w := (1 + w) * 𝓕.unit n) (p := S.bound * (𝓕.unit n * β.peak)) v.tower.small u
      ⟨fun _ => f.mem, fun _ => f.fits, fun _ => f.fixes, fun _ => f.ne_zero⟩ (by simp [t.2, add_mul]) (by simp [u.le]) (by nlinarith [c.wide]) u,
      Level.thin_ne_zero _] with α h z
    have := Divisor.area_pos.2 z
    replace h := h R m e _ (sq_nonneg ((1 + w) * 𝓕.unit n))
    rw [min_self, Fintype.prod_unique, show ((1 + w) * 𝓕.unit n) ^ 2 / α.area = 1 / α.area * 𝓕.unit n ^ 2 * (1 + w) ^ 2 by ring] at h
    linear_combination (norm := (apply le_of_eq; field)) h / 𝓕.unit n ^ 2
  filter_upwards [own, pads_of_eventually this, 𝓕.pads_over 𝓕.unit_pos] with W own h o
  refine le_of_mul_le_mul_left (a := 1 + w) (le_trans ?_ ((o.1.mul tame.over).isHull.mem_Icc_radius (by positivity)).2) (by positivity)
  refine le_of_le_of_eq ?_ (own _ (sq_nonneg _))
  simpa using! le_of_tendsto_of_tendsto (𝓕.large.inv_tendsto_atTop.const_sub _) (tendsto_hullIn (o.1.mul tame.over) o.2 (sq_nonneg _)) h

theorem Single.le_dim (i : 𝓕.Inverse L L') (y : 𝓕.Mild Y) (z : 0 ≤ r) (full : r ^ 2 ≤ 𝓕.hull Y (r ^ 2)) :
    (r + (1 + w - 14 * S.bound * β.peak)) ^ 2 ≤ 𝓕.dim ((fun n => v.pad (T n) (𝓕.unit n • β)) * Y * (L * L')) := by
  have := 𝓕.neBot_pads 𝓕.unit_pos
  obtain ⟨W, e, l, o, -⟩ := (i.equivalent.and ((Single.le_radius c one t).and (𝓕.pads_over 𝓕.unit_pos))).exists
  have x := Mild.of_width (Single.width c one t)
  have m := (x.mul y).mul (i.mild.mul i.symm.mild)
  have p : 0 ≤ 1 + w := by positivity
  refine le_trans ?_ (m.modest.finiteDim.hull_le m.over.sourced (sq_nonneg (r + (1 + w))))
  rw [e.hull_eq (x.mul y).modest (sq_nonneg _), mul_rotate _ Y, mul_assoc Y]
  exact le_trans (pow_le_pow_left₀ (by linarith [c.wide]) ((add_le_add (y.over.isHull.le_radius z full) l).trans
    (Single.radiiAdd.radius_mul y.over (o.mul x.over) z p)) 2) ((y.over.mul (o.mul x.over)).isHull.mem_Icc_radius (add_nonneg z p)).1

end Picard.Modules.Numbers

end SteinbergRankThree
