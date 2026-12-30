import Gln.GaussianModel.Foundations.Motives.Ramps.Properties

noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (y z : Flag α) {A B : α}

def spread (k : ℝ) : ℝ := excess y 0 k + excess 0 y k

theorem spread_nonneg (k) : 0 ≤ spread y k := add_nonneg (by simp) (by simp)

theorem summable_spread {c : ℝ} (p : 0 < c) : Summable fun k : ℕ => spread y (c * k) :=
  AntitoneOn.summable_of_integrableOn_Ioi_zero (f := fun k => spread y (c * k))
    ((((antitone_excess ..).add (antitone_excess ..)).comp_monotone (monotone_mul_left_of_nonneg p.le)).antitoneOn _)
    ((integrableOn_Ioi_comp_mul_left_iff (spread y) 0 p).2 (by rw [mul_zero]; exact (d2_sq_eq_excess y 0).1)) fun _ _ => spread_nonneg ..

theorem mean_sup_shift (c) : (y ⊔ z.shift c).mean = z.mean + rk (⊤ : α) * c + excess y z c := by
  rw [mean_sup, mean_shift, ← (integrates_excess₂ ..).eq, ← (integrates_excess ..).eq, ← integral_add_right_eq_self _ c]; simp

variable {y z} in
theorem meanOn_sub_mono (h : y ≤ z) (l : A ≤ B) : y.meanOn B - y.meanOn A ≤ z.meanOn B - z.meanOn A := by
  simpa only [(integrates_excess y z 0).unique .zero fun t => by simpa using h t, zero_mul, add_zero] using meanOn_sub_le y z 0 l

end

variable {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) (N a c : ℝ) (y z : L.SubspaceFlag) (X : L.Sub Unit) {Z : L.Sub Unit}

def sumFlag : (Loc v N).SubspaceFlag := rampFlag v N (unit a) y ⊔ rampFlag v N (unit a) (z.shift c)

def sumRampPairing : ℝ := limUnder atTop fun N => (sumFlag v N a c y z).meanOn (redAt v N X)

theorem tendsto_sumRampPairing : Tendsto (fun N => (sumFlag v N a c y z).meanOn (redAt v N X)) atTop (𝓝 (sumRampPairing v a c y z X)) := by
  refine tendsto_nhds_limUnder <| exists_limit_of_approx (e := fun R => dist (clip y R) y + dist (clip (z.shift c) R) (z.shift c))
    (g := fun R N => (rampFlag v N (unit a) (clip y R) ⊔ rampFlag v N (unit a) (clip (z.shift c) R)).meanOn (redAt v N X)) (fun R p => ?_) (fun R N _ => ?_)
    (by simpa using (tendsto_dist_clip y).add (tendsto_dist_clip (z.shift c)))
  · have := ((isLattice_ramp_of_lawSupportedIn v (unit_pos a) p (lawSupportedIn_clip₂ y p)).sup (isLattice_ramp_of_lawSupportedIn v (unit_pos a) p (lawSupportedIn_clip₂ (z.shift c) p))).tendsto_meanOn X
    exact ⟨_, this⟩
  · have l (x y x' y' : (Loc v N).SubspaceFlag) : dist (x ⊔ y) (x' ⊔ y') ≤ dist x x' + dist y y' :=
      (integrates_dist (x ⊔ y) _).le ((integrates_dist x x').add (integrates_dist y y')) fun t => dist_sup_sup (x t) (y t) (x' t) (y' t)
    grw [abs_meanOn_sub_le_dist, sumFlag, l, dist_ramp_ramp_le, dist_ramp_ramp_le]

theorem tendsto_meanOn_ramp_response_ind : Tendsto (fun N => (rampFlag v N (unit a) y).meanOn (redAt v N X)) atTop (𝓝 (response v a y (ind X))) := by
  simpa using tendsto_rampPairing v a y (ind X)

@[simp] theorem rampPairing_top : response v a y (ind ⊤) = y.mean := by at_order N p; simp [mean_ramp_eq_mean p (unit_pos a)]

theorem response_ind_le_mul_rk_add_excess : response v a y (ind X) ≤ c * rk X + excess y 0 c := by
  at_order N p
  simpa [meanOn_base p (unit_pos a)] using (meanOn_sub_le _ _ c (bot_le (a := redAt v N X))).trans (add_le_add le_rfl (excess_ramp_ramp_le v N (unit a) y 0 c))

theorem sumRampPairing_self : sumRampPairing v a 0 y y X = response v a y (ind X) := eq_of_limits (tendsto_sumRampPairing ..) (tendsto_meanOn_ramp_response_ind ..) (by simp [sumFlag])
theorem sumRampPairing_bot : sumRampPairing v a c y z ⊥ = 0 := eq_of_limits (tendsto_sumRampPairing ..) tendsto_const_nhds (by simp)

theorem sumRampPairing_top : sumRampPairing v a c y z ⊤ = z.mean + c + rampExcess v a y z c :=
  eq_of_limits (tendsto_sumRampPairing ..) ((tendsto_rampExcess ..).const_add _) fun N p => by simp [sumFlag, mean_sup_shift, mean_ramp_eq_mean p (unit_pos a)]

theorem measurable_sumRampPairing {Ω : Type} [MeasurableSpace Ω] {v : Ω → L.Place} {a c : Ω → ℝ} (h : Measurable v) (k : Measurable a) (l : Measurable c) :
    Measurable fun ω => sumRampPairing (v ω) (a ω) (c ω) y z X := measurable_limit (fun _ => tendsto_sumRampPairing ..) fun N p => by
  simp only [← pair_ind, ← redMap_apply, ← map_ind]
  exact ((MeasFlag.measFlag_rampFlag p (fun _ => unit_pos _) (by fun_prop) y).sup (.measFlag_rampFlag_shift p (fun _ => unit_pos _) (by fun_prop) l z)).integral (.hat _) h p (by fun_prop)

variable {X}

theorem le_sumRampPairing_sub (l : X ≤ Z) : response v a y (ind Z) - response v a y (ind X) ≤ sumRampPairing v a c y z Z - sumRampPairing v a c y z X ∧
    response v a z (ind Z) - response v a z (ind X) + c * (rk Z - rk X) ≤ sumRampPairing v a c y z Z - sumRampPairing v a c y z X := by
  have e (w) (h : ∀ N, rampFlag v N (unit a) w ≤ sumFlag v N a c y z) := le_of_limits ((tendsto_meanOn_ramp_response_ind v a w Z).sub (tendsto_meanOn_ramp_response_ind v a w X))
    ((tendsto_sumRampPairing v a c y z Z).sub (tendsto_sumRampPairing v a c y z X)) fun N _ => meanOn_sub_mono (h N) ((redAt v N).mono l)
  exact ⟨e y fun _ => le_sup_left, le_of_eq_of_le (by simp [rampPairing_shift_left]; ring) (e (z.shift c) fun _ => le_sup_right)⟩

theorem abs_sumFlag_sub {A B : (Loc v N).Sub Unit} (l : A ≤ B) (k : ℝ) :
    |(sumFlag v N a c y z).meanOn B - (sumFlag v N a c y z).meanOn A - ((base v N (unit a)).meanOn B - (base v N (unit a)).meanOn A)| ≤
      (k + |c|) * (rk B - rk A) + (spread y k + spread z k) := by
  have up : excess (sumFlag v N a c y z) (base v N (unit a)) (k + |c|) ≤ excess y 0 k + excess z 0 k := by
    refine le_trans ((integrates_excess ..).le ((integrates_excess ..).add (integrates_excess ..)) fun t => (excess_sup_le₂ ..).trans ?_)
      (add_le_add (excess_ramp_ramp_le v N (unit a) ..) (excess_ramp_ramp_le v N (unit a) ..))
    simp only [rampFlag_zero, rampFlag_shift, shift_apply]
    exact add_le_add (excess_mono₃ (Flag.step_le _ (by simp)) le_rfl) (excess_mono₃ (Flag.step_le _ (by linarith [le_abs_self c])) le_rfl)
  have down : excess (base v N (unit a)) (sumFlag v N a c y z) (k + |c|) ≤ excess 0 y k :=
    le_trans ((integrates_excess ..).le (integrates_excess ..) fun t => excess_mono₃ (by rw [rampFlag_zero]; exact Flag.step_le _ (by simp)) le_sup_left)
      (excess_ramp_ramp_le v N (unit a) ..)
  rw [abs_le, spread, spread]; constructor <;> linarith [meanOn_sub_le (sumFlag v N a c y z) (base v N (unit a)) (k + |c|) l,
    meanOn_sub_le (base v N (unit a)) (sumFlag v N a c y z) (k + |c|) l, excess_nonneg y 0 k, excess_nonneg z 0 k, excess_nonneg 0 y k, excess_nonneg 0 z k]

theorem abs_sumRampPairing_sub (l : X ≤ Z) (k : ℝ) :
    |sumRampPairing v a c y z Z - sumRampPairing v a c y z X| ≤ (k + |c|) * (rk Z - rk X) + (spread y k + spread z k) :=
  le_of_limits ((tendsto_sumRampPairing ..).sub (tendsto_sumRampPairing ..)).abs tendsto_const_nhds fun N p => by
    simpa [meanOn_base p (unit_pos a)] using abs_sumFlag_sub v N a c y z ((redAt v N).mono l) k

theorem sumRampPairing_supermodular {a δ : ℝ} (q : 0 < a) (h : ∀ N > 0, N / a * (rk (X ⊔ Z) - rk (redAt v N X ⊔ redAt v N Z)) ≤ δ) :
    sumRampPairing v a c y z X + sumRampPairing v a c y z Z ≤ sumRampPairing v a c y z (X ⊔ Z) + sumRampPairing v a c y z (X ⊓ Z) + δ := by
  have t := (((summable_spread y one_pos).add (summable_spread z one_pos)).tendsto_atTop_zero.const_mul 2).const_add
    (sumRampPairing v a c y z (X ⊔ Z) + sumRampPairing v a c y z (X ⊓ Z) + δ + 0)
  refine (ge_of_tendsto' t fun k => ?_).trans (by simp)
  refine le_of_limits ((tendsto_sumRampPairing ..).add (tendsto_sumRampPairing ..)) (((((tendsto_sumRampPairing ..).add (tendsto_sumRampPairing ..)).add_const δ).add
    (tendsto_id.const_div_atTop (2 * (k + |c|) * δ * a))).add_const _) fun N p => ?_
  have b {A B : (Loc v N).Sub Unit} (l : A ≤ B) := (lawSupportedIn_Icc_iff₄.1 (lawSupportedIn_base (v := v) p q)).imp (meanOn_sub_mono · l) (meanOn_sub_mono · l)
  have s := (b ((redAt v N).sup_le X Z)).1
  have i := (b ((redAt v N).inf_le X Z)).2
  have s' := neg_le_of_abs_le (abs_sumFlag_sub v N a c y z ((redAt v N).sup_le X Z) k)
  have i' := le_of_abs_le (abs_sumFlag_sub v N a c y z ((redAt v N).inf_le X Z) k)
  have e : rk (redAt v N X ⊓ redAt v N Z) - rk (X ⊓ Z) = rk (X ⊔ Z) - rk (redAt v N X ⊔ redAt v N Z) := by
    linarith [rk_sup_add_inf X Z, rk_sup_add_inf (redAt v N X) (redAt v N Z), (redAt v N).rk_eq X, (redAt v N).rk_eq Z]
  simp only [meanOn_const, ← mul_sub, Spec.rk_eq, e, unit_eq q, show N / (2 * a) = N / a / 2 by ring] at s i s' i'
  have r : 2 * (k + |c|) * (rk (X ⊔ Z) - rk (redAt v N X ⊔ redAt v N Z)) ≤ 2 * (k + |c|) * δ * a / N := by grw [← h N p]; field_simp; rfl
  simp only [id, one_mul]; linarith [h N p, meanOn_supermodular (sumFlag v N a c y z) (redAt v N X) (redAt v N Z)]

end GaussianFoundations.Motives.RampLaws
