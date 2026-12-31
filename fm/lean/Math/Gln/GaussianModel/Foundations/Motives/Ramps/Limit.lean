import Gln.GaussianModel.Foundations.Motives.Ramps.DistancePairing
import Gln.GaussianModel.Foundations.Motives.Ramps.Lattice
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.FiniteFlagDensity

noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology

theorem unit_pos (a : ℝ) : 0 < unit a := by unfold unit; split_ifs <;> simp [*]
theorem unit_eq {a : ℝ} (h : 0 < a) : unit a = a := by simp [unit, h]
@[fun_prop] theorem measurable_unit : Measurable unit := .ite measurableSet_Ioi measurable_id measurable_const

theorem exists_limit {f : ℝ → ℝ} (h : ∀ ε > 0, ∃ c, ∀ᶠ N in atTop, |f N - c| < ε) : ∃ c, Tendsto f atTop (𝓝 c) :=
  cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff'.2 fun ε p => by
    obtain ⟨c, h⟩ := h _ (half_pos p)
    exact (eventually_atTop.1 h).imp fun M h N l => by have := h M le_rfl; have := h N l; rw [Real.dist_eq]; grind

theorem exists_limit_of_approx {f e : ℝ → ℝ} {g : ℝ → ℝ → ℝ} (h : ∀ R > 0, ∃ c, Tendsto (g R) atTop (𝓝 c))
    (l : ∀ R, ∀ N > 0, |g R N - f N| ≤ e R) (t : Tendsto e atTop (𝓝 0)) : ∃ c, Tendsto f atTop (𝓝 c) := exists_limit fun ε p => by
  obtain ⟨R, q, s⟩ := ((eventually_gt_atTop 0).and (t.eventually_lt_const (half_pos p))).exists
  refine (h R q).imp fun c k => ?_
  filter_upwards [k (Metric.ball_mem_nhds c (half_pos p)), eventually_gt_atTop 0] with N (k : |g R N - c| < _) n
  have := l R N n; grind

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (y z : Flag α) {R : ℝ}

abbrev clip (R : ℝ) : Flag α := (y.comp _ (.min R)).comp _ (.max (-R))

theorem lawSupportedIn_clip₂ (p : 0 < R) : (clip y R).LawSupportedIn (Icc (-R) R) := by
  rw [clip, comp_comp]; exact lawSupportedIn_comp _ _ measurableSet_Icc fun x => by grind

theorem tendsto_dist_clip : Tendsto (fun R => dist (clip y R) y) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 (converges_cut y).tendsto

theorem l2Dist_truncation_le (p : 0 < R) : d2 (clip y R) y ≤ √(y.sqTail (R ^ 2)) := Real.le_sqrt_of_sq_le <| by
  rw [clip, comp_comp, d2_comp_sq]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_sqTail ..) (.of_forall fun x => ?_)
  simp only [max_def, min_def]; split_ifs <;> nlinarith

theorem dist_truncation_le₃ : dist (clip y R) (clip z R) ≤ dist y z := by
  simp only [clip, comp_comp, dist_def]
  rw [integral_joint_comp _ _ _ _ _]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((memLp_sub y z).integrable one_le_two).abs (.of_forall fun x => by dsimp; grind)

theorem d2_sq_eq_excess : IntegrableOn (fun c => excess y z c + excess z y c) (Ioi 0) ∧ d2 y z ^ 2 = 2 * ∫ c in Ioi 0, (excess y z c + excess z y c) := by
  simpa only [excess, integral_swap y z, d2_sq_eq_integral, neg_sub] using integral_sq_eq (by fun_prop) (memLp_sub y z)

end

variable {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) (a : ℝ) (y y' z : L.SubspaceFlag)

theorem tendsto_rampDist₁ : Tendsto (fun N => dist (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)) atTop (𝓝 (rampDist₁ v a y z)) := by
  unfold rampDist₁
  exact tendsto_nhds_limUnder <| exists_limit_of_approx
    (fun R p => ⟨_, (isLattice_ramp_of_lawSupportedIn v (unit_pos a) p (lawSupportedIn_clip₂ y p)).tendsto_dist (isLattice_ramp_of_lawSupportedIn v (unit_pos a) p (lawSupportedIn_clip₂ z p))⟩)
    (fun R N _ => (dist_dist_dist_le ..).trans (add_le_add (dist_ramp_ramp_le ..) (dist_ramp_ramp_le ..)))
    (by simpa using (tendsto_dist_clip y).add (tendsto_dist_clip z))

def rampExcess (c : ℝ) : ℝ := (rampDist₁ v a (y.shift (-c)) z + y.mean - z.mean - c) / 2

theorem tendsto_rampExcess (c) : Tendsto (fun N => excess (rampFlag v N (unit a) y) (rampFlag v N (unit a) z) c) atTop (𝓝 (rampExcess v a y z c)) :=
  (((((tendsto_rampDist₁ v a _ z).add_const _).sub_const _).sub_const c).div_const 2).congr' <|
    (eventually_gt_atTop 0).mono fun N p => by simp [excess_eq, mean_ramp_eq_mean p (unit_pos a)]

theorem tendsto_rampDist : Tendsto (fun N => d2 (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)) atTop (𝓝 (rampDist v a y z)) := by
  have := tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun N => (d2_sq_eq_excess (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)).1.1)
    (.of_forall fun N => .of_forall fun c => (abs_of_nonneg (add_nonneg (by simp) (by simp))).trans_le (add_le_add (excess_ramp_ramp_le ..) (excess_ramp_ramp_le ..)))
    (d2_sq_eq_excess y z).1 (.of_forall fun c => (tendsto_rampExcess v a y z c).add (tendsto_rampExcess v a z y c))
  unfold rampDist
  exact tendsto_nhds_limUnder ⟨_, (this.const_mul 2).sqrt.congr fun N => by rw [← (d2_sq_eq_excess ..).2, Real.sqrt_sq (by simp)]⟩

variable {v a z} in
theorem IsLattice.exists_pair {B b : ℝ} {u : ∀ N, (Loc v N).SubspaceFlag} (h : IsLattice a B u) (p : 0 ≤ b) (s : z.LawSupportedIn (Icc (-b) b)) :
    ∃ c, Tendsto (fun N => pair (u N) (hat v N z)) atTop (𝓝 c) := exists_limit fun ε e => by
  have t := ((tendsto_id.const_div_atTop (16 * a * B ^ 2)).const_mul (4 * b)).eventually_lt_const ((mul_zero _).trans_lt (half_pos e))
  obtain ⟨M, k, l⟩ := (t.and (eventually_ge_atTop (2 * a * B))).exists
  exact ⟨_, (t.and (eventually_ge_atTop _)).mono fun N n => (h.abs_pair_sub n.2 l p s).trans_lt (by have := n.1; dsimp at k this; linarith)⟩

theorem d2_mid_base (N) : d2 (mid (rampFlag v N a y) (rampFlag v N a y')) (base v N a) ≤ (‖y‖ + ‖y'‖) / 2 := by
  simpa using d2_mid_mid_le (rampFlag v N a y) (rampFlag v N a y') (base v N a) (base v N a)

theorem tendsto_midRampPairing :
    Tendsto (fun N => pair (mid (rampFlag v N (unit a) y) (rampFlag v N (unit a) y')) (hat v N z)) atTop (𝓝 (midRampPairing v a y y' z)) := by
  unfold midRampPairing
  refine tendsto_nhds_limUnder <| exists_limit_of_approx
    (e := fun R => (d2 (clip y R) y + d2 (clip y' R) y') / 2 * ‖clip z R‖ + (‖y‖ + ‖y'‖) / 2 * d2 (clip z R) z)
    (fun R p => (isLattice_mid v (unit_pos a) p le_rfl (lawSupportedIn_clip₂ y p) (lawSupportedIn_clip₂ y' p)).exists_pair p.le (lawSupportedIn_clip₂ z p))
    (fun R N p => ?_) (by simpa using (((Tendsto.add (converges_cut y) (converges_cut y')).div_const 2).mul
      (converges_cut z).norm).add (Tendsto.const_mul ((‖y‖ + ‖y'‖) / 2) (converges_cut z)))
  refine (abs_sub_le _ (pair (mid (rampFlag v N (unit a) y) (rampFlag v N (unit a) y')) (hat v N (clip z R))) _).trans (add_le_add ?_ ?_)
  · grw [Flag.abs_pair_sub_le, norm_hat, d2_mid_mid_le, d2_ramp_ramp_le, d2_ramp_ramp_le] <;> simp
  · grw [abs_pair_hat_sub p (unit_pos a), d2_mid_base]; simp

theorem tendsto_rampPairing : Tendsto (fun N => pair (rampFlag v N (unit a) y) (hat v N z)) atTop (𝓝 (response v a y z)) := by
  unfold response; exact tendsto_nhds_limUnder ⟨_, by simpa only [mid_self] using tendsto_midRampPairing v a y y z⟩

variable {a y y' z} {B b N : ℝ}

theorem le_ramp_iff_forall_le_sup {A : (Loc v N).Sub Unit} {t} : A ≤ rampFlag v N a y t ↔ ∀ τ, A ≤ redAt v N (y τ) ⊔ base v N a (t - τ) := by
  rw [rampFlag, add_comm]; exact ⟨fun h τ => h.trans (add_le_sup (hat v N y) _ (by simp)), fun h => le_glb fun τ => h τ⟩

theorem redAt_inf_base_le_ramp (t τ) : redAt v N (y τ) ⊓ base v N a (t - τ) ≤ rampFlag v N a y t := by
  rw [rampFlag, add_comm]; exact inf_le_add (hat v N y) _ (by simp)

theorem response_ind_eq_lenIn_ramp (q : 0 < a) (p : 0 < B) (h : y.LawSupportedIn (Icc (-B) B)) (X) : response v a y (ind X) = lenIn B (rampFlag v (2 * a * B) a y 0) X :=
  tendsto_nhds_unique (by simpa [unit_eq q] using tendsto_rampPairing v a y (ind X)) ((isLattice_ramp_of_lawSupportedIn v q p h).tendsto_meanOn X)

theorem midRampPairing_ind_eq (q : 0 < a) (p : 0 < b) (l : 3 * b ≤ B) (h : y.LawSupportedIn (Icc (-b) b)) (k : y'.LawSupportedIn (Icc (-b) b)) (X) :
    midRampPairing v a y y' (ind X) = lenIn B (mid (rampFlag v (2 * a * B) a y) (rampFlag v (2 * a * B) a y') 0) X :=
  tendsto_nhds_unique (by simpa [unit_eq q] using tendsto_midRampPairing v a y y' (ind X)) ((isLattice_mid v q p l h k).tendsto_meanOn X)

theorem rampDist₁_eq (q : 0 < a) (p : 0 < B) (h : y.LawSupportedIn (Icc (-B) B)) (k : z.LawSupportedIn (Icc (-B) B)) :
    rampDist₁ v a y z = 2 * B * dist (rampFlag v (2 * a * B) a y 0) (rampFlag v (2 * a * B) a z 0) := by
  have s := tendsto_rampDist₁ v a y z
  have t := (isLattice_ramp_of_lawSupportedIn v q p h).tendsto_dist (isLattice_ramp_of_lawSupportedIn v q p k)
  rw [unit_eq q] at s
  exact tendsto_nhds_unique s t

theorem abs_sub_midRampPairing (q : 0 < a) (p : 0 < b) (h : y.LawSupportedIn (Icc (-b) b)) (k : y'.LawSupportedIn (Icc (-b) b)) (s : z.LawSupportedIn (Icc (-b) b))
    (l : 6 * a * b ≤ N) : |pair (mid (rampFlag v N a y) (rampFlag v N a y')) (hat v N z) - midRampPairing v a y y' z| ≤ 576 * a * b ^ 3 / N := by
  have t := tendsto_midRampPairing v a y y' z
  rw [unit_eq q] at t
  exact (le_of_tendsto_of_tendsto (t.const_sub _).abs (((tendsto_id.const_div_atTop _).const_add _).const_mul _) <|
    (eventually_ge_atTop _).mono fun M m => (isLattice_mid v q p le_rfl h k).abs_pair_sub (N := N) (by linarith) m p.le s).trans_eq (by ring)

end GaussianFoundations.Motives.RampLaws
