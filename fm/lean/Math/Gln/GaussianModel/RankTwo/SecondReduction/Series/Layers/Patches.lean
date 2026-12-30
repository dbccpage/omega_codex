import Gln.GaussianModel.RankTwo.Square.Margins.SmoothProfiles
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace RankTwoForms.Integers
open Filter Topology MeasureTheory Square Set Metric
open Real (exp)

variable {A B U : Set Posn} {u : Posn} {ε ℓ r : ℝ}

private theorem volume_closedBall (u : Posn) (p : 0 < r) (l : r ≤ 16⁻¹) : volume (closedBall u (3 * r)) ≤ .ofReal (volOf (8 * r)) := by
  have e := sideOf_volOf (a := 8 * r) (by positivity)
  rw [← volume_boxAt (ξ := u - (8 * r / 2, 0)), boxAt_eq_ball (.inl (by linarith)), e, sub_add_cancel]
  exact measure_mono (closedBall_subset_ball (by linarith))

theorem exists_of_boxes {P : Set Posn → Prop} (c : IsCompact U) (start : P ∅)
    (step : ∀ u ∈ U, ∀ᶠ ℓ in 𝓝[>] 0, ∀ A, Disjoint A (boxAt u ℓ) → P A → P (A ∪ boxAt u ℓ)) (e : 0 < ε) : ∃ A, P A ∧ volume.real (U \ A) < ε := by
  classical
  obtain ⟨s, m, n, d, z⟩ := Vitali.exists_disjoint_covering_ae volume U {x : Posn × ℝ | (0 < x.2 ∧ sideOf x.2 ≤ 16⁻¹) ∧ ∀ A, Disjoint A (boxAt x.1 x.2) → P A → P (A ∪ boxAt x.1 x.2)}
    (8 ^ boxDim) (sideOf ·.2) Prod.fst (fun x => closure (boxAt x.1 x.2)) (fun _ _ => closure_minimal boxAt_subset_closedBall isClosed_closedBall)
    (fun x m => by
      have := sideOf_nonneg x.2
      grw [← subset_closure, volume_boxAt, volume_closedBall _ (sideOf_pos m.1.1) m.1.2, volOf_mul_le this (by norm_num), volOf_sideOf m.1.1.le]; norm_num)
    (fun _ m => (nonempty_boxAt m.1.1).mono isOpen_boxAt.subset_interior_closure) (fun _ _ => isClosed_closure) fun u m δ p =>
      have ⟨ℓ, h, l⟩ := ((eventually_mem_nhdsWithin.and (step u m)).and (tendsto_sideOf (Ioc_mem_nhdsGT (lt_min p (c := 16⁻¹) (by simp))))).exists
      ⟨(u, ℓ), ⟨⟨h.1, (le_min_iff.1 l.2).2⟩, h.2⟩, (le_min_iff.1 l.2).1, rfl⟩
  have := n.to_subtype
  let V (t : Finset s) := ⋃ x ∈ t, boxAt x.1.1 x.1.2
  have lim := tendsto_measure_iInter_atTop (μ := volume) (s := fun t => U \ V t) (fun t => (c.measurableSet.diff (t.measurableSet_biUnion (by simp))).nullMeasurableSet)
    (fun _ _ l => sdiff_le_sdiff_left (biUnion_subset_biUnion_left l)) ⟨∅, by simpa [V] using c.measure_ne_top⟩
  rw [← sdiff_iUnion, ← iUnion_eq_iUnion_finset, ← measure_congr (EventuallyEqSet.diff .rfl (.countable_iUnion fun x : s => closure_boxAt_ae_eq (ξ := x.1.1) (ℓ := x.1.2))), iUnion_coe_set, z] at lim
  obtain ⟨t, l⟩ := (lim.eventually_lt_const (ENNReal.ofReal_pos.2 e)).exists
  refine ⟨V t, t.induction (by simpa [V]) fun x t o h => ?_, ENNReal.toReal_lt_of_lt_ofReal l⟩
  simpa only [V, Finset.set_biUnion_insert, union_comm] using (m x.2).2 _ (disjoint_iUnion₂_left.2 fun y i =>
    (d y.2 x.2 (by grind)).mono subset_closure subset_closure) h

structure IsPatch (A : Set Posn) : Prop where
  measurable : MeasurableSet A
  near {u : Posn} : u ∈ A → |u.1| ≤ 3⁻¹

theorem IsPatch.union (a : IsPatch A) (b : IsPatch B) : IsPatch (A ∪ B) := ⟨a.1.union b.1, (·.elim a.2 b.2)⟩

theorem IsPatch.isBounded (a : IsPatch A) : Bornology.IsBounded A := isBounded_iff_forall_norm_le.2 ⟨_, fun u m => u.norm_le.trans (max_le_max (a.2 m) le_rfl)⟩

def depthTwoCell (A : Set Posn) : Posn → ℝ := A.indicator fun u => exp (-u.1) * 2

theorem profile_depthTwoCell (m : MeasurableSet A) (b : Bornology.IsBounded A) : Profile (depthTwoCell A) :=
  ⟨indicator_nonneg fun _ _ => by positivity, (integrable_indicator_iff m).2 ((ContinuousOn.integrableOn_compact b.isCompact_closure (by fun_prop)).mono_set subset_closure),
    .intro b.isCompact_closure fun _ n => indicator_of_notMem (mt (subset_closure ·) n) _⟩

theorem slab_union_of_disjoint (d : Disjoint A B) : depthTwoCell (A ∪ B) = depthTwoCell A + depthTwoCell B := indicator_union_of_disjoint d _

theorem depthTwoCell_inf_of_disjoint (d : Disjoint A B) : depthTwoCell A ⊓ depthTwoCell B = 0 := by
  ext u; have := Real.exp_pos (-u.1); have := @disjoint_left.1 d u
  simp only [depthTwoCell, Pi.inf_apply, indicator, Pi.zero_apply]; grind

theorem exp_le_two {u : ℝ} (l : u ≤ 3⁻¹) : exp u ≤ 2 := (Real.le_log_iff_exp_le two_pos).1 (by linarith [Real.log_two_gt_d9])

namespace IsPatch
variable (a : IsPatch A)
include a

theorem profile : Profile (depthTwoCell A) := profile_depthTwoCell a.1 a.isBounded

theorem depthTwoCell_le_indicator : depthTwoCell A ≤ A.indicator fun _ => 4 := fun u =>
  indicator_le_indicator' fun m => by linarith [exp_le_two ((neg_le_abs _).trans (a.2 m))]

theorem mass_le : mass (depthTwoCell A) ≤ volume.real A * 4 :=
  (integral_mono a.profile.2 ((integrable_indicator_iff a.1).2 (integrableOn_const a.isBounded.measure_lt_top.ne)) a.depthTwoCell_le_indicator).trans_eq (integral_indicator_const _ a.1)

theorem mass_le_three : mass (depthTwoCell A) ≤ 3 := by
  have : volume A ≤ volume (Prod.fst ⁻¹' Icc (-3⁻¹) 3⁻¹ : Set Posn) := measure_mono fun _ m => abs_le.1 (a.2 m)
  rw [Posn.measurePreserving_fst.measure_preimage nullMeasurableSet_Icc, Real.volume_Icc] at this
  grw [a.mass_le, Measure.real, ENNReal.toReal_le_of_le_ofReal (by norm_num) this]; norm_num

theorem cross_eq_zero (b : IsPatch B) (d : Disjoint A B) (p : RayPrime) (n : ℤ) : cross (n • p.frob) (depthTwoCell A) (depthTwoCell B) = 0 :=
  integral_eq_zero_of_ae <| .of_forall fun u => by
    simp only [depthTwoCell, indicator]; split_ifs with h k <;> simp
    have z : n ≠ 0 := fun z => disjoint_left.1 d h (by simpa [z] using k)
    have l := Real.log_two_gt_d9.trans_le (Real.log_le_log two_pos (show (2 : ℝ) ≤ p.1 from mod_cast p.2.two_le))
    have ⟨_, _⟩ := abs_le.1 (a.2 h); have k := abs_le.1 (b.2 k)
    rw [Prod.fst_add, Prod.smul_fst, p.frob_fst, zsmul_eq_mul] at k
    obtain o | o : (n : ℝ) ≤ -1 ∨ 1 ≤ (n : ℝ) := by norm_cast; omega
    all_goals nlinarith

theorem exists_continuous (z : closure A =ᵐ[volume] A) (l : mass (depthTwoCell A) < r) : ∃ ψ, Profile ψ ∧ Continuous ψ ∧ depthTwoCell A ≤ ψ ∧ mass ψ < r := by
  let ψ t (u : Posn) := exp (-u.1) * 2 * plateauOn A t u
  have c t : Continuous (ψ t) := by fun_prop
  have n t u : 0 ≤ ψ t u := mul_nonneg (by positivity) (plateauOn_nonneg u)
  have out {t u} (m : u ∉ thickening t A) : ψ t u = 0 := mul_eq_zero_of_right _ (rampOn_eq_zero m)
  have eq {t u} (p : 0 < t) (m : u ∈ A) : ψ t u = depthTwoCell A u := by simp [ψ, depthTwoCell, m, plateauOn_eq_one p m]
  have hi {t} (l : t ≤ 1) : ψ t ≤ depthTwoCell (thickening 1 A) := le_indicator (fun u _ => mul_le_of_le_one_right (by positivity) (plateauOn_le_one u))
    fun u m => (out (mt (thickening_mono l A ·) m)).le
  have q := profile_depthTwoCell isOpen_thickening.measurableSet (a.isBounded.thickening (δ := 1))
  have small := eventually_mem_set.2 (Ioc_mem_nhdsGT (one_pos (α := ℝ)))
  have : Tendsto (fun t => mass (ψ t)) (𝓝[>] 0) (𝓝 (mass (depthTwoCell A))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun t => (c t).aestronglyMeasurable)
      (small.mono fun t l => .of_forall fun u => (Real.norm_of_nonneg (n t u)).trans_le (hi l.2 u)) q.2 (z.mem_iff.mono fun u z => tendsto_nhds_of_eventually_eq ?_)
    by_cases m : u ∈ A
    · exact small.mono fun _ p => eq p.1 m
    · exact ((eventually_notMem_thickening_of_infEDist_pos (mt z.1 m)).filter_mono nhdsWithin_le_nhds).mono fun _ k => (out k).trans (indicator_of_notMem m _).symm
  obtain ⟨t, l, p, o⟩ := ((this.eventually_lt_const l).and small).exists
  exact ⟨ψ t, q.of_le (c t).aestronglyMeasurable (n t) (hi o), c t, indicator_le' (fun u m => by simp [eq p m, depthTwoCell, m]) fun u _ => n t u, l⟩

end IsPatch
end RankTwoForms.Integers
