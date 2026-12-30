import Gln.GaussianModel.RationalPoints.Construction.Plane.PositiveMatrices
import Gln.GaussianModel.RationalPoints.Construction.Instability.BogomolovInequality
import Gln.GaussianModel.RationalPoints.Construction.Instability.HarderNarasimhanRefinement

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open Matrix Zeros Zeros.Spectrum SlopeInstability SlopeInstability.DegreeData Mixture Filter Topology
open scoped ENNReal
variable {Z : Flow} {S : Spectrum Z} {π : S.Zero} {e : S.N} {I α : Type*} [Fintype I] [DecidableEq I] [Lattice α] [BoundedOrder α] [RankLattice α]
  {X X' : Mats I} {t t' : ℝ}

namespace Member
variable (M : Member e I α) {c c' : Chain M.V.Fin}

def rise (c : Chain M.V.Fin) : LinearMap.BilinForm ℝ (Mats I) :=
  .mk₂ ℝ (fun X X' => (M.V.mean M.split fun g => dual X g * dual X' g) - (M.V.mean M.split fun g => ∑ σ, (mat σ g * X σ * mat σ g * X' σ).trace / σ.m e) +
    (M.V.mean c fun g => ∑ σ, (mat σ g * X σ * mat σ g * X' σ).trace / σ.m e) - ∑ b, dual X (M.size b) * dual X' (M.size b))
    (fun _ _ _ => by simp [mul_add, add_mul, add_div, Finset.sum_add_distrib, mean_add]; ring)
    (fun t _ _ => by simp [mul_assoc t, mul_div_assoc, ← Finset.mul_sum, mean_const_mul]; ring)
    (fun _ _ _ => by simp [mul_add, add_div, Finset.sum_add_distrib, mean_add]; ring)
    (fun t _ _ => by simp [mul_left_comm _ t, mul_div_assoc, ← Finset.mul_sum, mean_const_mul]; ring)

variable (minimal : N.Minimal π e)
include minimal

theorem rise_le {P P'} (h : HasMoments P X) (h' : HasMoments P' X') : M.rise c X X' ≤ M.V.rise c M.χ (.map (intDir e) P) (.map (intDir e) P') := by
  simp only [← h.eval₂ h', DegreeData.rise, eval_map]
  refine P.eval_mono fun x => P'.eval_mono fun v => ?_
  have A := le_of_abs_le (M.disc_split (intDir e x) (intDir e v))
  have B := M.V.mean_mono c fun g => (mixed_intDir minimal x v g).1
  simp only [disc, M.mean_split, Directions.ch, ev_intDir, fun a => (mixed_intDir minimal x v _).2 (M.real a), mul_sub, Finset.sum_sub_distrib] at A
  simp only [rise, LinearMap.mk₂_apply, M.mean_split]; linarith

variable [CompleteSpace α] (f : M.V.FiniteMeanSquareSlope c)
include f

theorem chainInstability_dual_shift_le (l : c' ≤ c) (h : X.Pos) (h' : X'.Pos) (p : 0 < t) (p' : 0 < t') : c.heat (M.V.along (dual (X + t • 1))) ≠ ∞ ∧
    M.V.heat c (dual (X + t • 1)) ≤ M.V.heat c (dual (X + X' + (t + t') • 1)) - 2 * M.rise c' (X' + t' • 1) (X + t • 1) -
      M.rise c' (X' + t' • 1) (X' + t' • 1) := by
  obtain ⟨P, k, -⟩ := h.exists_mixture (e := e) p
  obtain ⟨P', k', -⟩ := h'.exists_mixture (e := e) p'
  have := M.cools.chainInstability_add_rise_le_mix_add (.map (intDir e) P) (.map (intDir e) P') f
  grw [← rise_mono l, ← rise_mono l, ← M.rise_le minimal k' k, ← M.rise_le minimal k' k'] at this
  rw [Directions.mix_add, k.mix, k'.mix, ← dual_add, add_add_add_comm X, ← add_smul] at this
  exact ⟨by rw [← k.mix]; exact f.mix _, by linarith⟩

theorem finite_dual (h : X.Pos) : c.heat (M.V.along (dual X)) ≠ ∞ :=
  (chainInstability_le_of_forall_pos (K := fun t => M.V.heat c (dual (X + X + (1 : ℝ) • 1)) - 2 * M.rise c (X + (1 - t) • 1) (X + t • 1) -
    M.rise c (X + (1 - t) • 1) (X + (1 - t) • 1)) (by simp only [rise, LinearMap.mk₂_apply, mean]; fun_prop) (dual 1) fun t m => by
      simpa only [add_sub_cancel, ← dual_smul, ← dual_add] using M.chainInstability_dual_shift_le minimal f le_rfl h h m.1 (sub_pos.2 m.2)).1

theorem chainInstability_dual_add_smul_le (h : X.Pos) (p : 0 ≤ t) : M.V.heat c (dual (X + t • 1)) ≤ (√(M.V.heat c (dual X)) + √(t ^ 2 * M.V.heat c (dual 1))) ^ 2 := by
  rw [← M.V.finiteSecondMoment_smul _ _ p, dual_add, dual_smul]
  exact (Real.sqrt_le_iff.1 (sqrt_chainInstability_add_le (M.finite_dual minimal f h) (finite_smul (M.finite_dual minimal f fun _ => .one) p))).2

theorem chainInstability_dual_le_add (l : c' ≤ c) (h : X.Pos) (h' : X'.Pos) :
    M.V.heat c (dual X) ≤ M.V.heat c (dual (X + X')) - 2 * M.rise c' X' X - M.rise c' X' X' := by
  have := (chainInstability_le_of_forall_pos (V := M.V) (c := c) (p := dual X) (K := fun t => (√(M.V.heat c (dual (X + X'))) + √((t + t) ^ 2 * M.V.heat c (dual 1))) ^ 2 -
    2 * M.rise c' (X' + t • 1) (X + t • 1) - M.rise c' (X' + t • 1) (X' + t • 1)) (by simp only [rise, LinearMap.mk₂_apply, mean]; fun_prop) (dual 1) fun t m => by
      rw [← dual_smul, ← dual_add]
      refine (M.chainInstability_dual_shift_le minimal f l h h' m.1 m.1).imp_right fun k => ?_
      linarith [M.chainInstability_dual_add_smul_le (X := X + X') minimal f (fun σ => (h σ).add (h' σ)) (add_pos m.1 m.1).le]).2
  simpa using this

theorem continuousOn_chainInstability_dual : ContinuousOn (fun X => M.V.heat c (dual X)) {X | X.Pos} := fun X h => by
  refine tendsto_order.2 ⟨fun r lt => ?_, fun r lt => ?_⟩
  · obtain p | p := lt_or_ge r 0
    · exact .of_forall fun _ => p.trans_le (finiteSecondMoment_nonneg ..)
    have : FirstCountableTopology (Mats I) := inferInstanceAs (FirstCountableTopology (Side → I → I → ℝ))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (c.lowerSemicontinuous_chainInstability (d := fun X => M.V.along (dual X)) (fun _ => continuous_dual _) X _
      ((ENNReal.ofReal_lt_iff_lt_toReal p (M.finite_dual minimal f h)).2 lt))] with Y k q
    exact (ENNReal.ofReal_lt_iff_lt_toReal p (M.finite_dual minimal f k)).1 q
  let K (t : ℝ) Y := (√(M.V.heat c (dual X)) + √(t ^ 2 * M.V.heat c (dual 1))) ^ 2 - 2 * M.rise c (X + t • 1 - Y) Y - M.rise c (X + t • 1 - Y) (X + t • 1 - Y)
  have cont : Continuous K.uncurry := by simp only [K, rise, LinearMap.mk₂_apply, mean]; fun_prop
  obtain ⟨t, p, q⟩ := (((cont.uncurry_right X).tendsto 0).eventually_lt_const (u := r) (by simpa [K])).exists_gt
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((((cont.uncurry_left t).tendsto X).eventually_lt_const q).and (Mats.eventually_pos h p))] with Y k l
  have := M.chainInstability_dual_le_add minimal f le_rfl k (l.2 k)
  rw [add_sub_cancel] at this
  exact lt_of_le_of_lt (by linarith [M.chainInstability_dual_add_smul_le minimal f h p.le]) l.1

theorem tendsto_chainInstability_dual_shift (h : X.Pos) : Tendsto (fun t : ℝ => M.V.heat c (dual (X + t • 1))) (𝓝[>] 0) (𝓝 (M.V.heat c (dual X))) :=
  (M.continuousOn_chainInstability_dual minimal f X h).tendsto.comp <| tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)),
    eventually_nhdsWithin_of_forall fun t (p : 0 < t) σ => (h σ).add (PosSemidef.one.smul p.le)⟩

theorem chainInstability_dual_mono (l : c' ≤ c) (h : X.Pos) : M.V.heat c' (dual X) ≤ M.V.heat c (dual X) :=
  le_of_tendsto_of_tendsto (M.tendsto_chainInstability_dual_shift minimal (f.of_le l) h) (M.tendsto_chainInstability_dual_shift minimal f h) <| eventually_nhdsWithin_of_forall fun t p => by
    obtain ⟨P, k, -⟩ := h.exists_mixture (e := e) (t := t) p
    simp only [← k.mix]; exact ENNReal.toReal_mono (f.mix _) (Chain.chainSecondMoment_mono (M.V.isDegree_mix _) l)

theorem exists_settled (h' : X'.Pos) {ε : ℝ} (pos : 0 < ε) : ∃ c' ≥ c, M.V.FiniteMeanSquareSlope c' ∧ M.V.heat c' (dual X') ≤ M.V.heat c (dual X') + ε ∧
    ∀ X : Mats I, X.Pos → √(M.V.instability c (dual X')) ≤
      √(M.V.instability c (dual X)) + √(M.V.mean c' (dual (X' - X) · ^ 2) - M.V.mean c (dual (X' - X) · ^ 2)) + ε := by
  have T := M.tendsto_chainInstability_dual_shift minimal f h'
  have C (K : ℝ → ℝ) (k : Continuous K) : Tendsto K (𝓝[>] 0) (𝓝 (K 0)) := k.continuousWithinAt
  have A := (T.sub (C (fun t => 2 * M.rise c (t • 1) X' + M.rise c (t • 1) (t • 1)) (by simp only [rise, LinearMap.mk₂_apply, mean]; fun_prop))).eventually_le_const
    (u := M.V.heat c (dual X') + ε) (by simpa)
  have B := ((T.sub (C (fun t => M.V.mean c (dual (X' + t • 1) · ^ 2) + t) (by simp only [mean]; fun_prop))).sqrt.sub
    (C (fun t => √(t ^ 2 * M.V.instability c (dual 1))) (by fun_prop))).eventually_const_le (u := √(M.V.instability c (dual X')) - ε) (by simpa [instability])
  obtain ⟨t, p : 0 < t, A, B⟩ := (eventually_mem_nhdsWithin.and (A.and B)).exists
  obtain ⟨P, k, positive⟩ := h'.exists_mixture (e := e) p
  obtain ⟨c', l, eq, H⟩ := DegreeData.exists_settled (M.V.isClosedDegree positive) (f.mix _) p
  have g := M.cools.finiteHeat (c := c') positive (eq ▸ f.mix _)
  rw [k.mix] at eq H
  refine ⟨c', l, g, ?_, fun X h => ?_⟩
  · have : M.V.heat c' _ = M.V.heat c _ := congrArg ENNReal.toReal eq
    linarith [M.chainInstability_dual_le_add (X' := t • 1) minimal g l h' fun _ => PosSemidef.one.smul p.le]
  have a := M.finite_dual minimal f h
  have b := finite_smul (M.finite_dual (X := 1) minimal f fun _ => .one) p.le
  have H := H _ (finite_add a b)
  have := sqrt_instability_add a b
  rw [show dual (e := e) (X' + t • 1) - (dual X + t • dual 1) = dual (X' - X) by simp] at H
  rw [M.V.instability_smul _ _ p.le] at this
  rw [← sub_sub, ← instability] at B
  linarith

end Member
end GaussianFoundations.Points.Construction.Plane
