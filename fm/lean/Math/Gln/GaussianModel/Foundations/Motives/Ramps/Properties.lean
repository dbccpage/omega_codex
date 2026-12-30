import Gln.GaussianModel.Foundations.Motives.Ramps.Defs
import Gln.GaussianModel.Foundations.Motives.Ramps.Limit
import Gln.GaussianModel.Foundations.Motives.Ramps.Measurable
import Gln.GaussianModel.Foundations.Motives.Ramps.Means
import Gln.GaussianModel.Foundations.Motives.Reductions.ConstantMaps

noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem le_of_limits {f g : ℝ → ℝ} {x y : ℝ} (s : Tendsto f atTop (𝓝 x)) (t : Tendsto g atTop (𝓝 y)) (h : ∀ N, 0 < N → f N ≤ g N) : x ≤ y :=
  le_of_tendsto_of_tendsto s t ((eventually_gt_atTop 0).mono h)

theorem eq_of_limits {f g : ℝ → ℝ} {x y : ℝ} (s : Tendsto f atTop (𝓝 x)) (t : Tendsto g atTop (𝓝 y)) (h : ∀ N, 0 < N → f N = g N) : x = y :=
  tendsto_nhds_unique_of_eventuallyEq s t ((eventually_gt_atTop 0).mono h)

scoped macro "as_limit" : tactic => `(tactic| repeat' with_reducible first
  | exact tendsto_rampDist .. | exact tendsto_rampDist₁ .. | exact tendsto_rampPairing .. | exact tendsto_midRampPairing .. | exact tendsto_rampExcess ..
  | apply Tendsto.add | apply Tendsto.sub | apply Tendsto.mul | apply Tendsto.div_const | apply Tendsto.pow | apply Tendsto.abs
  | apply Tendsto.sqrt | exact tendsto_const_nhds)

scoped macro "at_order" n:ident p:ident : tactic => `(tactic| (
  first | apply le_of_limits | apply eq_of_limits
  focus as_limit
  focus as_limit
  intro $n $p
  beta_reduce))

private theorem pair_neutral {v : L.Place} {N a : ℝ} (p : 0 < N) (q : 0 < a) {y z : L.SubspaceFlag} (h : y.In (Neutral ·)) (k : z.In (Neutral ·)) :
    pair (rampFlag v N a y) (hat v N z) = pair y z := by
  obtain ⟨Q, f, m⟩ := factors_red (v := v) (N := N) (S := ∅) (isLat_class Neutral) (by simp) fun _ _ => redAt_inf
  rw [rampFlag, add_comm, f.symm.pair_add_left (m y h) (on_base p q) (m z k), mean_base p q, zero_mul, add_zero]
  exact (isSpec_redMap v N).pair_eq fun s t => redAt_inf (h s) (k t)

private theorem add_apart {v : L.Place} {N a : ℝ} (p : 0 < N) (q : 0 < a) {S} {y z w : L.SubspaceFlag} (h : y.In (On S ·)) (k : z.In (On S ·))
    (o : w.In (On Sᶜ ·)) : d2 (rampFlag v N a (y + w)) (rampFlag v N a (z + w)) = d2 (rampFlag v N a y) (rampFlag v N a z) ∧
      pair (rampFlag v N a (y + w)) (hat v N z) = pair (rampFlag v N a y) (hat v N z) + w.mean * z.mean := by
  obtain ⟨Q, f, m⟩ := factors_hat v N o
  rw [rampFlag_add p q h o, rampFlag_add p q k o, f.d2_add_right (ramp_in_on_of_in_on p q h) (ramp_in_on_of_in_on p q k) m,
    f.pair_add_left (z := hat v N z) (ramp_in_on_of_in_on p q h) m fun t => on_redAt (k t)]; simp

section
variable {v : L.Place} {N a : ℝ} (p : 0 < N)

theorem hat_aut (τ : Aut L) (y : L.SubspaceFlag) : hat v N (τ • y) = (hat v N y).map (Aut.locMap v N τ) := (Aut.map_locMap τ y).symm
theorem hat_perm (g) (y : L.SubspaceFlag) : hat v N (y.map (.ofEmb (perm g))) = (hat v N y).map (permAt v N g) := Flag.ext (by simp)

include p

theorem ramp_aut_smul_eq_map (τ : Aut L) (y : L.SubspaceFlag) : rampFlag v N (unit a) (τ • y) = (rampFlag v N (unit a) y).map (Aut.locMap v N τ) := by
  rw [rampFlag, rampFlag, (Aut.isEmb_locMap v N τ).map_add, hat_aut]; congr 1; exact Flag.ext (by simp [base_apply p (unit_pos a)])

theorem ramp_map_perm_eq_map_permAt (g) (y : L.SubspaceFlag) : rampFlag v N (unit a) (y.map (.ofEmb (perm g))) = (rampFlag v N (unit a) y).map (permAt v N g) := by
  rw [rampFlag, rampFlag, (isEmb_permAt v N g).map_add, hat_perm]; congr 1; exact Flag.ext (by simp [base_apply p (unit_pos a)])

end

theorem ae_abs_sub_le (v : L.Place) (N a) {s t : ℝ} {y z : L.SubspaceFlag} (h : y.LawSupportedIn (Icc s t)) (k : z.LawSupportedIn (Icc s t)) :
    ∀ᵐ x ∂joint (rampFlag v N a y) (rampFlag v N a z), |x.1 - x.2| ≤ t - s := by
  have l {y z : L.SubspaceFlag} (h : y.LawSupportedIn (Icc s t)) (k : z.LawSupportedIn (Icc s t)) : ∀ᵐ x ∂joint (rampFlag v N a y) (rampFlag v N a z), x.1 - x.2 ≤ t - s := by
    have : excess y z (t - s) ≤ 0 := integral_nonpos_of_ae (by filter_upwards [ae_fst y z h, ae_snd y z k] with x a b; dsimp; grind)
    exact ((integral_eq_zero_iff_of_nonneg (fun _ => le_max_right ..) (integrable_excess ..)).1
      (((excess_ramp_ramp_le ..).trans this).antisymm (excess_nonneg ..))).mono fun x e => by dsimp at e; grind
  filter_upwards [l h k, ae_of_ae_map measurable_swap.aemeasurable (joint_swap (rampFlag v N a y) _ ▸ l k h)] with x a b using abs_sub_le_iff.2 ⟨a, b⟩

private theorem sq_le (v : L.Place) (a) {s t : ℝ} {y z : L.SubspaceFlag} (h : y.LawSupportedIn (Icc s t)) (k : z.LawSupportedIn (Icc s t)) :
    rampDist v a y z ^ 2 ≤ (t - s) * rampDist₁ v a y z := by
  at_order N p
  rw [d2_sq_eq_integral, dist_def, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (((memLp_sub ..).integrable one_le_two).abs.const_mul _) ?_
  filter_upwards [ae_abs_sub_le v N (unit a) h k] with x l
  rw [← sq_abs, sq]; gcongr

private theorem le_reduced {v : L.Place} (r : RegularPlace v) {a b s t : ℝ} {y z : L.SubspaceFlag} (h : y.LawSupportedIn (Icc s t)) (k : z.LawSupportedIn (Icc s t))
    (q : 0 < a) (p : 0 < b) (l : 2 * (t - s) * a ≤ b) : rampDist₁ v a y z ≤ 2 * flagDist v b y z := by
  have w : (t - s) / 2 ≤ b / (4 * a) := by field_simp; linarith
  have i {y : L.SubspaceFlag} (h : y.LawSupportedIn (Icc s t)) := isLattice_ramp_of_lawSupportedIn (B := b / (4 * a)) (y := y.shift (-(s + t) / 2)) v q (by positivity)
    (h.comp _ measurableSet_Icc fun x m => by constructor <;> linarith [m.1, m.2])
  have e := (i h).le_dist (N := b) (i k) (by field_simp; rfl)
  rw [tendsto_nhds_unique (tendsto_rampDist₁ v a y z) (((i h).tendsto_dist (i k)).congr (by simp [unit_eq q])), r.flagDist_eq p, mul_assoc]
  grw [e]; simpa using dist_ramp_ramp_le_dist_hat ..

instance : Distances L where
  measurable_rampDist y z := measurable_limit (fun _ => tendsto_rampDist ..) fun _ p =>
    ((MeasFlag.measFlag_rampFlag p (fun _ => unit_pos _) (by fun_prop) y).integral (.measFlag_rampFlag p (fun _ => unit_pos _) (by fun_prop) z) measurable_fst p (by fun_prop)).sqrt
  rampDist_nonneg v a y z := by at_order N p; simp
  rampDist_comm v a y z := by at_order N p; exact d2_comm ..
  rampDist_triangle v a x y z := by at_order N p; exact d2_triangle ..
  rampDist_four_point v a x x' y y' := by at_order N p; exact d2_cross_le ..
  rampDist_le_l2Dist v a y z := by at_order N p; exact d2_ramp_ramp_le ..
  rampDist_mono v a b y z q l := by at_order N p; simp only [unit_eq q, unit_eq (q.trans_le l), ramp_eq_ramp_add_smul_base p q l, d2_add_le]
  rampDist_neutral v a y z h k := by
    at_order N p
    have := (le_of_abs_le (abs_pair_cross_le (rampFlag v N (unit a) y) (rampFlag v N (unit a) z) _ _)).trans
      (mul_le_mul_of_nonneg_left ((isSpec_redMap v N).d2_le y z) (by simp))
    simp only [pair_neutral p (unit_pos a), h, k, pair_self, Flag.pair_comm z y] at this
    nlinarith [d2_ramp_ramp_le v N (unit a) y z, d2_sq y z, d2_nonneg (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)]
  rampDist_zero v a y := by at_order N p; simp
  rampDist_smul v a c y z q h := by at_order N p; simp only [unit_eq q, unit_eq (mul_pos h q), ramp_smul_eq_smul_ramp p q h, d2_smul _ _ h.le]
  rampDist_aut v a τ y z := by at_order N p; simp only [ramp_aut_smul_eq_map p, (Aut.isEmb_locMap ..).d2]
  rampDist_perm v a g y z := by at_order N p; simp only [ramp_map_perm_eq_map_permAt p, (isEmb_permAt ..).d2]
  rampDist_add_apart v a S y z w h k o := by at_order N p; exact (add_apart p (unit_pos a) h k o).1
  measurable_rampDist₁ y z := measurable_limit (fun _ => tendsto_rampDist₁ ..) fun _ p =>
    (MeasFlag.measFlag_rampFlag p (fun _ => unit_pos _) (by fun_prop) y).integral (.measFlag_rampFlag p (fun _ => unit_pos _) (by fun_prop) z) measurable_fst p (by fun_prop)
  rampDist₁_nonneg v a y z := by at_order N p; simp
  rampDist₁_comm v a y z := by at_order N p; exact dist_comm ..
  rampDist₁_triangle v a x y z := by at_order N p; exact dist_triangle ..
  rampDist₁_le_dist v a y z := by at_order N p; exact dist_ramp_ramp_le ..
  rampDist₁_mono v a b y z q l := by at_order N p; simp only [unit_eq q, unit_eq (q.trans_le l), ramp_eq_ramp_add_smul_base p q l, dist_add_le]
  rampDist₁_aut v a τ y z := by at_order N p; simp only [ramp_aut_smul_eq_map p, (Aut.isEmb_locMap ..).dist]
  rampDist₁_le v a y z := by at_order N p; exact (dist_le_d2 ..).trans (by simp)
  rampDist_sq_le := sq_le
  rampDist₁_le_reduced r _ _ _ _ _ _ := le_reduced r
  rampDist_le_reduced {v} r a b R y z q h l := by
    have p : 0 < b := lt_of_lt_of_le (by positivity) l
    have c : rampDist v a (clip y R) (clip z R) ≤ √(4 * R * flagDist v b y z) := Real.le_sqrt_of_sq_le <| by
      have := le_reduced r (lawSupportedIn_clip₂ y h) (lawSupportedIn_clip₂ z h) q p (by linarith)
      simp only [r.flagDist_eq p, Flag.map_comp] at this ⊢
      nlinarith [sq_le v a (lawSupportedIn_clip₂ y h) (lawSupportedIn_clip₂ z h), dist_truncation_le₃ (R := R) (hat v b y) (hat v b z)]
    refine le_trans ?_ (add_le_add (add_le_add (l2Dist_truncation_le y h) (l2Dist_truncation_le z h)) c)
    at_order N p
    grw [d2_triangle _ (rampFlag v N (unit a) (clip y R)), d2_triangle (rampFlag v N (unit a) (clip y R)) (rampFlag v N (unit a) (clip z R)) (rampFlag v N (unit a) z)]
    linarith [d2_ramp_ramp_le v N (unit a) y (clip y R), d2_ramp_ramp_le v N (unit a) (clip z R) z, d2_comm y (clip y R)]
  reduced_le_rampDist₁ {v} r a b y z q p := by
    have l := ge_of_tendsto ((tendsto_rampDist₁ v a y z).comp (tendsto_natCast_atTop_atTop.atTop_mul_const p))
      ((eventually_gt_atTop 0).mono fun n k => dist_ramp_le_dist_ramp_mul (unit_pos a) p k y z)
    have e (y : L.SubspaceFlag) : dist (hat v b y) (rampFlag v b (unit a) y) ≤ b / a / 2 := by
      refine le_trans (by simpa [rampFlag, unit_eq q] using dist_add_le 0 (base v b a) (hat v b y)) (?_ : dist 0 (base v b a) ≤ _)
      rw [dist_comm, dist_def, ← Flag.const_zero, integral_joint_const _ _ _]
      exact (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const (b / (2 * a)))
        ((lawSupportedIn_base p q).mono fun x m => abs_le.2 (by simpa using m))).trans_eq (by simp; ring)
    refine (r.flagDist_eq p y z).trans_le ?_
    linarith [dist_triangle4_right (hat v b y) (hat v b z) (rampFlag v b (unit a) y) (rampFlag v b (unit a) z), e y, e z]

private theorem le_pair_hat_add {v : L.Place} {N : ℝ} {z z' : L.SubspaceFlag} (h : z.In (Neutral ·)) (k : z'.In (Neutral ·)) (u : (Loc v N).SubspaceFlag) :
    pair u (hat v N z) + pair u (hat v N z') ≤ pair u (hat v N (z + z')) := by
  unfold hat; rw [(isSpec_redMap v N).scales.map_add fun s t => redAt_inf (h s) (k t)]; exact le_pair_add_right ..

theorem meanOn_base {v : L.Place} {N a : ℝ} (p : 0 < N) (q : 0 < a) (X : L.Sub Unit) : (base v N a).meanOn (redAt v N X) = 0 := by
  simpa using pair_base (v := v) p q (ind X)

theorem integrates_midRampPairing (v : L.Place) (a) (y y' z : L.SubspaceFlag) :
    Integrates (fun t => midRampPairing v a y y' (ind (z t)) - if t ≤ 0 then (y.mean + y'.mean) / 2 else 0) (midRampPairing v a y y' z) := by
  let E c := excess y 0 c + excess 0 y c + (excess y' 0 c + excess 0 y' c)
  let u N := mid (rampFlag v N (unit a) y) (rampFlag v N (unit a) y')
  have e : Integrable fun t => E |t| := by
    have i := ((d2_sq_eq_excess y 0).1.add (d2_sq_eq_excess y' 0).1).integrable_indicator measurableSet_Ioi
    refine (i.add i.comp_neg).congr ((volume.ae_ne 0).mono fun t n => ?_)
    obtain h | h := n.lt_or_gt <;> simp [h, h.le, E, abs_of_pos, abs_of_neg]
  have i (N) := integrates_pair (u N) (hat v N z)
  have b {N} (p : 0 < N) (t) : ‖(u N).meanOn (hat v N z t) - if t ≤ 0 then (u N).mean else 0‖ ≤ (z.meanOn (z t) - if t ≤ 0 then z.mean else 0) + E |t| := by
    have k {X Y : L.Sub Unit} (l : X ≤ Y) : |(u N).meanOn (redAt v N Y) - (u N).meanOn (redAt v N X)| ≤ |t| * (rk Y - rk X) + E |t| := by
      have s (y z y' z') := (meanOn_sub_le _ _ |t| ((redAt v N).mono l)).trans (add_le_add le_rfl ((excess_mid_le ..).trans
        (div_le_div_of_nonneg_right (add_le_add (excess_ramp_ramp_le v N (unit a) y z |t|) (excess_ramp_ramp_le v N (unit a) y' z' |t|)) zero_le_two)))
      have := And.intro (s y 0 y' 0) (s 0 y 0 y')
      simp only [rampFlag_zero, mid_self, meanOn_base p (unit_pos a), Spec.rk_eq] at this
      rw [abs_le]; constructor <;> simp only [E, u] <;>
        linarith [this.1, this.2, excess_nonneg y 0 |t|, excess_nonneg 0 y |t|, excess_nonneg y' 0 |t|, excess_nonneg 0 y' |t|]
    rw [meanOn_apply_eq_mul_rk_add_excess]; split_ifs with h
    · refine le_trans (by simp [abs_sub_comm]) ((k (le_top (a := z t))).trans (add_le_add ?_ le_rfl))
      have := excess_swap z 0 t
      simp [abs_of_nonpos h] at this ⊢; linarith [excess_nonneg 0 z (-t)]
    · exact le_trans (by simp) ((k (bot_le (a := z t))).trans (by simp [abs_of_pos (not_le.1 h)]))
  have l (t) : Tendsto (fun N => (u N).meanOn (hat v N z t) - if t ≤ 0 then (u N).mean else 0) atTop
      (𝓝 (midRampPairing v a y y' (ind (z t)) - if t ≤ 0 then (y.mean + y'.mean) / 2 else 0)) :=
    ((tendsto_midRampPairing ..).sub_const _).congr' ((eventually_gt_atTop 0).mono fun N p => by simp [u, mean_ramp_eq_mean p (unit_pos a)])
  have g := (integrates_pair z z).integrable.add e
  exact ⟨g.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun N => (i N).integrable.1) (.of_forall l))
    (.of_forall fun t => le_of_tendsto (l t).norm ((eventually_gt_atTop 0).mono fun _ p => b p t)),
    eq_of_limits (tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun N => (i N).integrable.1)
      ((eventually_gt_atTop 0).mono fun _ p => .of_forall (b p)) g (.of_forall l)) (tendsto_midRampPairing ..) fun N _ => (i N).eq⟩

private theorem near_add {v : L.Place} {N a : ℝ} (p : 0 < N) (q : 0 < a) (y R : L.SubspaceFlag) :
    d2 (rampFlag v N a (y + R)) (rampFlag v N a y) ^ 2 ≤ ‖R‖ ^ 2 ∧ ‖R‖ ^ 2 + pair y R ≤ pair (rampFlag v N a (y + R)) (hat v N R) :=
  ⟨by grw [d2_ramp_ramp_le, d2_add_self]; simp, le_of_eq_of_le (by rw [add_comm y, pair_add_self, Flag.pair_comm]) (pair_le_pair_ramp_hat p q ..)⟩

instance : Responses L where
  measurable_rampPairing y z := measurable_limit (fun _ => tendsto_rampPairing ..) fun _ p =>
    (MeasFlag.measFlag_rampFlag p (fun _ => unit_pos _) (by fun_prop) y).integral (.hat z) measurable_fst p (by fun_prop)
  pair_le_rampPairing v a y z := by at_order N p; exact pair_le_pair_ramp_hat p (unit_pos a) y z
  rampPairing_anti v a b y z q l := by
    at_order N p
    rw [unit_eq q, unit_eq (q.trans_le l), ramp_eq_ramp_add_smul_base p q l]
    refine le_of_eq_of_le ?_ (le_pair_add_left ..)
    simp [pair_smul_left _ _ (sub_nonneg.2 ((one_le_div q).2 l)), pair_base p (q.trans_le l)]
  rampPairing_neutral v a y z h k := by at_order N p; exact pair_neutral p (unit_pos a) h k
  abs_rampPairing_le v a y z := by at_order N p; simpa using abs_pair_hat_sub p (unit_pos a) (rampFlag v N (unit a) y) z 0
  abs_rampPairing_sub_left v a y y' z := by at_order N p; exact (Flag.abs_pair_sub_le ..).trans (by simp)
  abs_rampPairing_sub_right v a y z z' := by at_order N p; exact (abs_pair_hat_sub p (unit_pos a) ..).trans (by simp)
  response_four_point v a y y' z z' := by
    at_order N p; exact (abs_pair_cross_le ..).trans (mul_le_mul_of_nonneg_left ((isSpec_redMap v N).d2_le ..) (by simp))
  le_rampPairing_add v a y z z' h k := by at_order N p; exact le_pair_hat_add h k _
  rampPairing_smul_right v a c y z h := by at_order N p; simp [pair_smul_right _ _ h]
  rampPairing_smul_left v a c y z q h := by
    at_order N p
    obtain rfl | h := h.eq_or_lt
    · simp [pair_base p (unit_pos a)]
    · simp only [unit_eq q, unit_eq (mul_pos h q), ramp_smul_eq_smul_ramp p q h, pair_smul_left _ _ h.le]
  rampPairing_shift_left v a y z c := by at_order N p; simp [pair_shift_left]
  rampPairing_shift_right v a y z c := by at_order N p; simp [pair_shift_right, mean_ramp_eq_mean p (unit_pos a)]
  integrates_rampPairing v a y z := by
    have e (z) : midRampPairing v a y y z = response v a y z := by at_order N p; simp
    simpa [e] using integrates_midRampPairing v a y y z
  rampPairing_aut v a τ y z := by at_order N p; rw [ramp_aut_smul_eq_map p, hat_aut, (Aut.isEmb_locMap ..).pair]
  rampPairing_perm v a g y z := by at_order N p; rw [ramp_map_perm_eq_map_permAt p, hat_perm, (isEmb_permAt ..).pair]
  rampPairing_add_disjoint_left v a S y z w h k o := by at_order N p; exact (add_apart p (unit_pos a) h k o).2
  rampPairing_add_disjoint_right v a S y z w h k o := by at_order N p; rw [pair_add_hat_eq (ramp_in_on_of_in_on p (unit_pos a) h) k o, mean_ramp_eq_mean p (unit_pos a)]
  rampPairing_exchange v a ε y z q e := by
    at_order N p
    have s := d2_add_sq_le (x := rampFlag v N a y) (y := base v N a) (z := hat v N (ε • z))
    have t := le_of_abs_le (Flag.abs_pair_sub_le (rampFlag v N a y) (rampFlag v N a (ε • z)) (hat v N y))
    rw [← rampFlag, d2_ramp_base_eq_norm, pair_base p q, norm_hat, Flag.norm_smul _ e.le, hat, Flag.map_smul, pair_smul_right _ _ e.le] at s
    generalize d2 (rampFlag v N a y) _ = δ at s t
    rw [ramp_smul_eq_smul_ramp p q e, pair_smul_left _ _ e.le, norm_hat] at t
    rw [unit_eq q, unit_eq (mul_pos e q)]
    exact le_of_mul_le_mul_left (by linarith [pair_le_pair_ramp_hat (v := v) p q y y, pair_self y, sq_nonneg (δ - ‖y‖)]) e
  rampDist_add_le v a y y' R := by
    at_order N p
    have e (y : L.SubspaceFlag) : d2 (rampFlag v N (unit a) (y + R)) (rampFlag v N (unit a) y + hat v N R) ≤ √(2 * (pair (rampFlag v N (unit a) y) (hat v N R) - pair y R)) :=
      Real.le_sqrt_of_sq_le ((d2_add_sq_le ..).trans (by have := near_add (v := v) p (unit_pos a) y R; rw [norm_hat]; linarith [this.1, this.2]))
    refine (dist_triangle4_right (Sq.mk (rampFlag v N (unit a) (y + R))) ⟨rampFlag v N (unit a) (y' + R)⟩
      ⟨rampFlag v N (unit a) y + hat v N R⟩ ⟨rampFlag v N (unit a) y' + hat v N R⟩).trans ?_
    simp only [Sq.dist_eq]; linarith [e y, e y', d2_add_le (rampFlag v N (unit a) y) (rampFlag v N (unit a) y') (hat v N R)]

instance : Midpoints L where
  measurable_midRampPairing y y' z := measurable_limit (fun _ => tendsto_midRampPairing ..) fun _ p =>
    ((MeasFlag.measFlag_rampFlag p (fun _ => unit_pos _) (by fun_prop) y).mid (.measFlag_rampFlag p (fun _ => unit_pos _) (by fun_prop) y')).integral (.hat z) measurable_fst p (by fun_prop)
  midRampPairing_self v a y z := by at_order N p; simp
  midRampPairing_comm v a y y' z := by at_order N p; rw [mid_comm]
  le_midRampPairing v a y y' z := by at_order N p; exact (div_le_iff₀' two_pos).1 (le_pair_mid ..)
  abs_midRampPairing_le v a y y' z := by
    at_order N p; simpa using (abs_pair_hat_sub p (unit_pos a) _ z 0).trans (mul_le_mul_of_nonneg_right (d2_mid_base v _ y y' N) (by simp))
  abs_midRampPairing_sub_left v a y y' w w' z := by at_order N p; grw [Flag.abs_pair_sub_le, norm_hat, d2_mid_mid_le]; simp
  abs_midRampPairing_sub_right v a y y' z z' := by at_order N p; grw [abs_pair_hat_sub p (unit_pos a), d2_mid_base]; simp
  midResponse_four_point v a y y' w w' z z' := by
    at_order N p; exact (abs_pair_cross_le ..).trans (mul_le_mul_of_nonneg (d2_mid_mid_le ..) ((isSpec_redMap v N).d2_le ..) (by simp) (by simp))
  le_midRampPairing_add v a y y' z z' h k := by at_order N p; exact le_pair_hat_add h k _
  midRampPairing_smul_right v a c y y' z h := by at_order N p; simp [pair_smul_right _ _ h]
  midRampPairing_shift_right v a y y' z c := by at_order N p; simp [pair_shift_right, mean_ramp_eq_mean p (unit_pos a)]
  midRampPairing_aut v a τ y y' z := by at_order N p; rw [ramp_aut_smul_eq_map p, ramp_aut_smul_eq_map p, hat_aut, ← (Aut.isEmb_locMap ..).map_mid, (Aut.isEmb_locMap ..).pair]
  midRampPairing_add_disjoint_right v a S y y' z w h h' k o := by
    at_order N p
    rw [pair_add_hat_eq ((ramp_in_on_of_in_on p (unit_pos a) h).mid (ramp_in_on_of_in_on p (unit_pos a) h') (isLat_class _) (On.closed S _)) k o]
    simp [mean_ramp_eq_mean p (unit_pos a)]
  sq_rampDist_sub_le v a y y' R h k := by
    at_order N p
    obtain ⟨s, t⟩ := near_add (v := v) p (unit_pos a) y R
    obtain ⟨s', t'⟩ := near_add (v := v) p (unit_pos a) y' R
    rw [← norm_hat v N] at s t s' t'
    generalize rampFlag v N (unit a) (y + R) = x, rampFlag v N (unit a) (y' + R) = x', rampFlag v N (unit a) y = u, rampFlag v N (unit a) y' = u', hat v N R = r at *
    linarith [d2_mid_mid_sq_le x x' u u', le_pair_mid r x x', le_of_abs_le (Flag.abs_pair_sub_le (mid x x') (mid u u') r),
      sq_nonneg (d2 (mid x x') (mid u u') - ‖r‖)]

end GaussianFoundations.Motives.RampLaws
