import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.CommonGrid
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Ranks
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Variance

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] [FiniteDimensional ℝ U]

namespace Compare
variable {W : Stages c U I} (M : Master W) (n : I) (j : (W n).J) {X : L.Sub Unit} (a : ℝ)

omit [c.spectrum.Growth] in
theorem _root_.GaussianFoundations.Points.Construction.Flat.Master.degree_even {A} (p : 0 ≤ A) : M.HasDegree (M.first A) A := ⟨1, fun i _ => by
  have q := (M.good i.2.2).pos
  have a := (div_le_iff₀ q).1 (Nat.le_ceil (A / _))
  have b := (lt_div_iff₀ q).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_nonneg p q.le)))
  rw [Master.first, Grid.even, card_image_of_injective _ fun _ _ => by simp, card_range, abs_le]; constructor <;> linarith⟩

theorem tendsto_rk_H (h : (W n j).Fin X) (o : On W.sites X) : Tendsto (fun p : ℕ × M.Γ =>
    2 * (M.F p.1).width * (rk ((M.spot (n, p) j).H a X) - rk ((M.spot (n, p) j).H a (W n j).lo))) (atTop.curry M.𝒱) (𝓝 ((W n j).h0 M.x (W n j).lo X a)) := by
  have q : (W n j).vars.IsFiniteDegreeSubquotient ((W n j).probe M.x) ⊥ (W n j).lo := ⟨Class.bot _, (Piece.fin_lo _).fin _, bot_le, (Piece.fin_lo _).le_ambient_pow⟩
  have t := (GaussianFoundations.tendsto_h1 (evaluated q)).comp (tendsto_atTop_add_const_right _ ((W n j).vars.ν ((W n j).vars.lift ((W n j).probe M.x)))
    (tendsto_atTop_add_const_left _ (a - (W n j).form M.x) M.order))
  refine Metric.tendsto_nhds.2 fun ε p => eventually_curry_iff.2 ?_
  filter_upwards [t.eventually_lt_const (half_pos p), M.eventually_width n j a] with m l w using .of_forall fun γ => by
    have s : (M.spot (n, m, γ) j).Has X := ⟨h.toHas, o⟩
    have k := s.h0_movingSubsheaf_bounds (h.fin _) a
    simp only [Piece.bot, pow_unit] at k
    rw [← s.rk_H (w γ), ← (M.spot (n, m, γ) j).has_lo.rk_H (w γ), Vars.h1] at k
    exact abs_sub_lt_iff.2 ⟨by linarith [k.2], by have := k.1; dsimp only [Function.comp] at *; linarith⟩

theorem tendsto_excess_sections_zero {A} (pos : 0 < A) (h : (W n j).Has X) (o : On W.sites X) : Tendsto (fun p : ℕ × M.Γ =>
    2 * (M.F p.1).width * exc ((M.spot (n, p) j).H a X) ((M.spot (n, p) j).Φ ((M.grid p.2).even A) X)) (atTop.curry M.𝒱) (𝓝 0) := by
  classical
  have k : W.Has fun n j => if (W n j).Has X then X else (W n j).lo :=
    ⟨fun n j => by split; exacts [‹_›, (Piece.fin_lo _).toHas], fun n j => by split; exacts [o, W.on_lo n j]⟩
  refine Metric.tendsto_nhds.2 fun ε p => eventually_curry_iff.2 (.of_forall fun m => ?_)
  filter_upwards [(M.degree_even pos.le).eventually_width_mul_excess_le k n m j (η := ε / 4) (by positivity)] with γ l
  have w := (M.F m).width_pos
  simp only [Master.Φ, ite_eq_left h] at l
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (by positivity) (exc_nonneg ..))]
  have := (mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_left : (M.spot (n, m, γ) j).H a X ≤ _) le_rfl) w.le).trans l
  dsimp only [Master.first] at *; linarith

theorem excess_grading_le_sum_excess {α T₀ T M : Type} [Lattice α] [OrderBot α] [RankLattice α] [Fintype T₀] (H R : Regrading α T₀ T M) (e₀ : R.over₀ = H.over₀)
    (e : R.over₁ = H.over₁) (l : ∀ t, H.part t ≤ H.hi₀ t) (l' : ∀ t, R.part t ≤ R.hi₀ t) (j) :
    exc (H.hi j ⊓ R.hi j ⊔ R.lo j) (R.gr (fun t => (H.hi₀ t ⊓ R.hi₀ t ⊔ R.lo₀ t) ⊓ R.part t) j) ≤ exc (H.hi j) (H.gr H.part j) +
      (∑ t, exc (H.part t) (R.part t) + exc (H.bot (H.over₁ j)) (R.bot (H.over₁ j)) + exc (H.hi j) (R.hi j) + exc (H.lo j) (R.lo j)) := by
  refine ((excess_sup_right_le ..).trans' (excess_mono₃ le_rfl (sup_le le_rfl le_sup_right))).trans ((excess_mono₃ inf_le_left le_rfl).trans ((excess_triangle₄ _ (H.gr H.part j) _).trans ?_))
  obtain ⟨⟩ := R; subst e₀ e
  dsimp only [Regrading.gr, Regrading.sum]
  refine add_le_add le_rfl ((excess_sup_sup ..).trans (add_le_add ((excess_inf_inf ..).trans (add_le_add ((Regrading.excess_sup_le_sum ..).trans (add_le_add ?_ le_rfl)) le_rfl)) le_rfl))
  refine (sum_le_univ_sum_of_nonneg fun _ => exc_nonneg ..).trans (sum_le_sum fun t _ => ?_)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  exact sub_le_sub_left (rk_mono (le_inf inf_le_left (le_inf (le_sup_of_le_left (inf_le_inf (l t) (l' t))) inf_le_right))) _

abbrev sections (A : ℝ) (b : ∀ n, (W n).J → ℝ) (i : M.Index I) (j : (W i.1).J) : L.Sub Unit := (M.spot i j).Ψ (M.first A i j) (b i.1 j) (W i.1 j).hi

theorem has_sections (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N] (A b) : (M.stages N (M.first A)).Has (sections M A b) :=
  have h : W.Fin fun n j => (W n j).hi := .of (fun _ _ => Piece.fin_hi _) W.on_hi
  M.has_induce N _ (fun i j => M.sh_H h (b i.1 j) i j) fun i j => M.on_H h.toHas (b i.1 j) i j

end Compare

namespace Stages.Comparison
variable {V W₀ W : Stages c U I} (C : Comparison V W₀ W) (a : ℝ) {A : ℝ}

abbrev width₀ (n : I) (j : (W₀ n).J) : ℝ := a - (V n (C.over₀ n j)).form C.x + (W₀ n j).form C.x
abbrev width₁ (n : I) (j : (W n).J) : ℝ := a - (V n (C.over₁ n j)).form C.x + (W n j).form C.x

theorem sum_h0_le (n) : (W n).sum (fun j => (W n j).h0 C.x (W n j).lo (W n j).hi (C.width₁ a n j) - (W n j).h1 C.x (W n j).lo (W n j).hi (C.width₁ a n j)) ≤
    (W₀ n).sum fun j => (V n (C.over₀ n j)).h0 C.x (V n (C.over₀ n j)).lo (C.part n j) a := by
  let d m (X : L.Sub Unit) := (V n m).vars.deg ((V n m).probe C.x) X + (a - (V n m).form C.x) * rk X
  have v := C.valid n
  simp only [Stage.sum, C.weight, C.weight₀]
  calc _ = ∑ j, (V n).weight (C.over₁ n j) * (d (C.over₁ n j) ((V n (C.over₁ n j)).hi ⊓ (W n j).hi) - d (C.over₁ n j) ((V n (C.over₁ n j)).hi ⊓ (W n j).lo)) := by
        refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
        rw [inf_eq_right.2 (C.hi_le n j), inf_eq_right.2 ((W n j).lo_le_hi.trans (C.hi_le n j)), Piece.h0, Piece.h1,
          Vars.h0_sub_h1 (W n j).sh_lo (W n j).sh_hi, C.vars, C.same.2]
        simp only [d, width₁]; ring
    _ = ∑ j, (V n).weight (C.over₀ n j) * (d (C.over₀ n j) ((V n (C.over₀ n j)).hi ⊓ (W₀ n j).hi) - d (C.over₀ n j) ((V n (C.over₀ n j)).hi ⊓ (W₀ n j).lo)) := by
        rw [Regrading.sum_over (C.over₁ n) _ fun m j => d m ((V n m).hi ⊓ (W n j).hi) - d m ((V n m).hi ⊓ (W n j).lo),
          Regrading.sum_over (C.over₀ n) _ fun m j => d m ((V n m).hi ⊓ (W₀ n j).hi) - d m ((V n m).hi ⊓ (W₀ n j).lo)]
        exact Finset.sum_congr rfl fun m _ => congrArg _ ((v.fills m (d m)).trans (v.fills₀ m (d m)).symm)
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
        have p := C.fin_part n j
        have l := (v.part_inf j).ge.trans inf_le_left
        have h₁ := Vars.h0_sub_h1 (x := (V n (C.over₀ n j)).probe C.x) (V n _).sh_lo p.sh (a - (V n (C.over₀ n j)).form C.x)
        have h₂ := (Piece.fin_lo _).h1_nonneg p l C.x a
        have h₃ := Vars.deg_super (Class.inf _ ((Piece.fin_hi _).fin C.x) (C.fin₀ (W₀ n j).fin_hi C.x)) (C.fin₀ (W₀ n j).fin_lo C.x)
        have h₄ := rk_sup_add_inf ((V n (C.over₀ n j)).hi ⊓ (W₀ n j).hi) (W₀ n j).lo
        have h₅ := rk_sup_add_inf (C.part n j) (W₀ n j).lo
        have s := (C.spans n).sup j
        have h₆ := (C.spans n).deg j C.x
        rw [s, show C.part n j ⊓ _ = _ from v.part_inf j] at h₅
        rw [show (V n (C.over₀ n j)).hi ⊓ (W₀ n j).hi ⊔ (W₀ n j).lo = (W₀ n j).hi by have := v.part_le_top j; dsimp only at this; order, inf_assoc,
          inf_eq_right.2 (W₀ n j).lo_le_hi] at h₃ h₄
        simp only [d, Piece.h0, Piece.h1] at *
        linear_combination h₂ - h₁ + h₃ + h₆ + (a - (V n (C.over₀ n j)).form C.x) * (h₅ - h₄)) ((V n).nonneg _)

abbrev secs (i : C.τ.Index I) := C.apply i (V i.1).weight fun m σ X => Spot.H σ (a - (V i.1 m).form C.x + σ.P.form σ.x) X

abbrev vals (A : ℝ) (i : C.τ.Index I) := C.apply i (V i.1).weight fun _ σ X => Spot.Φ σ ((C.τ.grid i.2.2).even A) X

theorem excess_sections_le₄ (i : C.τ.Index I) (j) : let H := C.secs a i; let R := C.vals A i
    exc (Compare.sections C.M₁ A (C.width₁ a) i j) ((C.values A).gr (Compare.sections C.M₀ A (C.width₀ a)) i j) ≤ exc (H.hi j) (H.gr H.part j) +
      (∑ t, exc (H.part t) (R.part t) + exc (H.bot (C.over₁ i.1 j)) (R.bot (C.over₁ i.1 j)) + exc (H.hi j) (R.hi j) + exc (H.lo j) (R.lo j)) := by
  intro H R
  have e : (C.values A).gr (Compare.sections C.M₀ A (C.width₀ a)) i j = R.gr (fun t => (H.hi₀ t ⊓ R.hi₀ t ⊔ R.lo₀ t) ⊓ R.part t) j := by
    simp only [CommonGrading.gr, Regrading.gr, Regrading.sum, H, Spot.H, Compare.sections, Spot.Ψ, Spot.induce, Piece.top, Piece.bot, pow_unit]; rfl
  have e' : Compare.sections C.M₁ A (C.width₁ a) i j = H.hi j ⊓ R.hi j ⊔ R.lo j := by
    simp only [H, Spot.H, Compare.sections, Spot.Ψ, Spot.induce, Piece.top, Piece.bot, pow_unit]; rfl
  have v : H.Valid := C.valid_apply i _ fun _ _ _ _ _ u h h' => Spot.Under.H_inf u h h' _
  exact (congrArg₂ exc e' e).trans_le (Compare.excess_grading_le_sum_excess H R rfl rfl v.part_le ((C.values A).valid i).part_le j)

theorem eventually_excess_sections_le₂ (pos : 0 < A) (n) {b} (l : (W n).sum (fun j => (W n j).h1 C.x (W n j).lo (W n j).hi (C.width₁ a n j)) < b * A) : ∀ᶠ p in atTop.curry C.τ.𝒱,
    (C.S₁ A (n, p)).exc (Compare.sections C.M₁ A (C.width₁ a) (n, p)) ((C.values A).gr (Compare.sections C.M₀ A (C.width₀ a)) (n, p)) ≤ b := by
  have o t := On.mono (C.on_part n t) C.same.1.le
  let w m := a - (V n m).form C.x + (V n m).form C.x
  have t₁ := tendsto_finsetSum univ fun j _ => (Compare.tendsto_rk_H C.M₁ n j (C.width₁ a n j) (Piece.fin_hi _) (W.on_hi n j)).const_mul ((W n).weight j)
  have t₂ := tendsto_finsetSum univ fun j _ => (Compare.tendsto_rk_H C.M n _ (w (C.over₀ n j)) (C.fin_part n j) (o j)).const_mul ((W₀ n).weight j)
  have t₃ := tendsto_finsetSum univ fun j _ => ((((tendsto_finsetSum univ fun t _ =>
    Compare.tendsto_excess_sections_zero C.M n _ (w (C.over₀ n t)) pos (C.fin_part n t).toHas (o t)).add
    (Compare.tendsto_excess_sections_zero C.M n (C.over₁ n j) (w (C.over₁ n j)) pos (Piece.fin_lo _).toHas (V.on_lo ..))).add
    (Compare.tendsto_excess_sections_zero C.M₁ n j (C.width₁ a n j) pos (Piece.fin_hi _).toHas (W.on_hi ..))).add
    (Compare.tendsto_excess_sections_zero C.M₁ n j (C.width₁ a n j) pos (Piece.fin_lo _).toHas (W.on_lo ..))).const_mul ((W n).weight j)
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (W n).J
  · refine .of_forall fun _ => ?_
    simp only [Stage.exc, Stage.sum, univ_eq_empty, sum_empty] at l ⊢; exact ((mul_pos_iff_of_pos_right pos).1 l).le
  have t₄ : Tendsto (fun p : ℕ × C.τ.Γ => ((C.τ.grid p.2).even A).card * (C.τ.grid p.2).ε) (atTop.curry C.τ.𝒱) (𝓝 A) :=
    fun s h => Eventually.of_forall (f := atTop) fun _ => (C.M₁.degree_even pos.le).tendsto_degree n 0 j h
  have k := C.sum_h0_le a n
  refine ((((t₁.sub t₂).add t₃).div t₄ pos.ne').eventually_le_const ?_).mono fun p h => le_trans ?_ h
  · rw [Stage.sum_sub] at k
    simp only [sum_const_zero, add_zero, mul_zero, div_lt_iff₀ pos, w, sub_add_cancel, Stage.sum] at l k ⊢; linarith
  clear t₁ t₂ t₃ t₄ h k l
  have v : (C.secs a (n, p)).Valid := C.valid_apply _ _ fun _ _ _ _ _ u h h' => Spot.Under.H_inf u h h' _
  have r := v.rk_gr (fun t => (v.part_inf t).ge.trans inf_le_left) fun _ => le_rfl
  have h := (W n).sum_le fun j => (C.excess_sections_le₄ a (A := A) (n, p) j).trans_eq (congrArg (· + _) ((excess_of_ge₂ (sup_le inf_le_right (v.le j))).trans
    (sub_sub_sub_cancel_right _ _ (rk ((C.secs a (n, p)).lo j))).symm))
  rw [Stage.sum_add, Stage.sum_sub] at h
  simp only [← C.weight, ← C.weight₀] at r
  replace h := h.trans_eq (congrArg (_ - · + _) r)
  have := (C.τ.F p.1).width_pos; have := (C.τ.good p.2).pos
  refine le_of_eq_of_le ?_ ((div_le_div_of_nonneg_right (c := ((C.τ.grid p.2).even A).card * (C.τ.grid p.2).ε)
    (mul_le_mul_of_nonneg_left h (a := 2 * (C.τ.F p.1).width) (by positivity)) (by positivity)).trans_eq (congrArg (· / _) ?_))
  · simp only [Stage.exc, Stage.sum, mul_sum, sum_div]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [Master.first]; ring
  · simp only [← mul_sum, ← mul_add, mul_left_comm _ (2 * (C.τ.F p.1).width), ← mul_sub]; rfl

end Stages.Comparison
end GaussianFoundations.Points.Construction.Flat
