import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X : Sys Ω} {ν : V.Cl} {η ε : ℝ}

theorem IsSharp.eventually_rawHull_le_sqrt (sharp : V.IsSharp) (x : V.Finite X) {Λ : ℝ} (l : 0 ≤ Λ) (w : 0 < η) (e : 0 < ε) : ∀ᶠ p in V.pads η, ∀ Y : Sys Ω,
    Y.IsSub V.const (p.1 * X) → Y.raw V.const (p.2 * Λ) ≤ p.2 * (Y.rank * √(Λ * (V.cls Y ⬝ V.cls Y)) + ε * (p.1 * X).rank) := by
  have r : (single sharp).Rational fun _ => X :=
    ⟨.of_forall fun _ => x.over, fun ε e => (x.covered ε e).imp fun _ h => h.mono fun j h => .of_forall fun _ => ⟨x.over.pow j, by simpa using h⟩⟩
  have e' : 0 < ε / (Λ + 1) := by positivity
  obtain ⟨⟨C, c⟩, ⟨B, b⟩, A, a0, a⟩ := And.intro V.pad_width (And.intro V.exists_norm_cls_le (V.exists_norm_sub_le e'))
  refine sharp.of_pads ?_
  filter_upwards [(single sharp).eventually_isPad w, r.hullIn_le_sqrt w,
    pads_of_eventually (.of_forall fun n => c _ (mul_pos w ((single sharp).unit_pos n)))] with p pad h c
  by_contra! bad
  simp only [Ultrafilter.frequently_iff_eventually, Filter.skolem, eventually_and] at bad
  obtain ⟨Y, sub, bad⟩ := bad
  have large : ∀ᶠ n in (single sharp).𝒰, ε / (Λ + 1) * ((p n).1 * X).rank ≤ (Y n).rank := by
    filter_upwards [sub, bad, pad.pos] with n sub bad z
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left (by linear_combination bad.le.trans (Sys.raw_le_mul_rank sub.source (by positivity)) +
      (p n).2 * (1 + √(Λ * V.cls (Y n) ⬝ V.cls (Y n))) * (Y n).rank_nonneg) z
  obtain ⟨σ, s⟩ := exists_hasShare sub
  replace r := pad.rational.mul r
  have s0 : 0 < σ := e'.trans_le (ge_of_tendsto s.share ((large.and r.over).mono fun _ h => (le_div_iff₀ h.2.pos).2 h.1))
  have y := s.rational r s0
  obtain ⟨δ, d, lt⟩ : ∃ δ > 0, (single sharp).hullIn Y (fun i => (p i).2) Λ < √(Λ * ((single sharp).vol Y - δ)) + ε :=
    (((show Continuous fun δ => √(Λ * ((single sharp).vol Y - δ)) + ε by fun_prop).tendsto 0).eventually_const_lt
      ((h Y σ s0 s Λ l).trans_lt (by simpa))).exists_gt
  have v := vol_le_cls (B := A * (B * (C * η) + ‖V.cls X‖)) y (by
    filter_upwards [sub, large, c] with i sub large ⟨c, _⟩
    have f := (Polarised.Finite.of_width c).mul x
    exact ⟨f.of_isSub sub ((mul_pos e' f.over.pos).trans_le large), by grw [a _ _ f sub large, cls_mul (.of_width c) x, norm_add_le, b _ _ c]; simp⟩) d
  obtain ⟨n, bad, near, v, z, o, sub⟩ := (bad.and (((tendsto_hullIn y.over pad.pos l).eventually_le_const lt).and (v.and (pad.pos.and (y.over.and sub))))).exists
  simp only [show (single sharp).unit n = 1 from rfl, one_pow, mul_one, div_le_iff₀ z] at near v
  have := o.pos
  grw [o.raw_eq_rank_mul_hull, near, v] at bad
  exact bad.not_ge (by linear_combination (p n).2 * ε * sub.rank_le)

theorem IsSharp.eventually_rawHull_le_dot_chern (sharp : V.IsSharp) (x : V.Finite X) (n : Nef ν) (w : 0 < η) (e : 0 < ε) : ∀ᶠ p in V.pads η, ∀ Y : Sys Ω,
    Y.IsSub V.const (p.1 * X) → Y.raw V.const (p.2 * (ν ⬝ ν)) ≤ p.2 * (ν ⬝ V.chern Y + ε * (p.1 * X).rank) := by
  filter_upwards [sharp.eventually_rawHull_le_sqrt x (n.dot_nonneg n) w e, V.pad_over w] with p h ⟨_, _⟩ Y y
  have := Y.rank_nonneg
  grw [h Y y, Real.sqrt_mul (n.dot_nonneg n), n.sqrt_mul_le (nef_cls Y), chern, dot_smul]

end SteinbergRankThree.Hodge.Variety
