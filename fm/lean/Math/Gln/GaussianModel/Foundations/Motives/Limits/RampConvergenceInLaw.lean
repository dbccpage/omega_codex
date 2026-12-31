import Gln.GaussianModel.Foundations.Motives.Limits.ReducedFlags
import Gln.GaussianModel.Foundations.Motives.Ramps.Properties

noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set Sheaf Places GaussianFoundations.Flag RampLaws

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y u : Flag α} {S : Finset ℝ} {a b c d : ℝ}

theorem add_eq_sup [CompleteSpace α] (s : y.LawSupportedIn S) (h : y.LawSupportedIn (Icc a b)) (k : u.LawSupportedIn (Icc c d)) (t) :
    (y + u) t = S.sup fun s => y s ⊓ u (t - s) := by
  let T t := S.sup fun s => y s ⊓ u (t - s)
  have up t : T t ≤ (y + u) t := Finset.sup_le fun _ _ => inf_le_add _ _ (by simp)
  have low x x' : y x ⊓ u x' ≤ T (x + x') := by
    obtain e | n := (S.filter (x ≤ ·)).eq_empty_or_nonempty
    · simp [lawSupportedIn_Iio_iff.1 (s.mono fun _ m => not_le.1 (Finset.filter_eq_empty_iff.1 e m))]
    obtain ⟨m, a, l⟩ := Finset.exists_min_image _ id n
    simp only [Finset.mem_filter] at a l
    rw [s.step_eq (s := x) (t := m) fun z i => ⟨fun j => l z ⟨i, j⟩, a.2.trans⟩]
    exact Finset.le_sup_of_le a.1 (by gcongr; linarith)
  rw [lawSupportedIn_Icc_iff] at h k
  have tame : Flag.Tame T := .of_bounded (a := a + c) (b := b + 1 + (d + 1)) (fun _ _ l => Finset.sup_mono_fun fun _ _ => by gcongr)
    (by simpa [h.1, k.1] using low a c) (le_bot_iff.1 ((up _).trans ((add_le_sup y u le_rfl).trans (by simp [h.2, k.2]))))
  refine le_antisymm ((add_le_iff (w := ofSteps T tame fun t => Flag.tendsto_rk (.finset_sup_nhds_apply fun s _ => ?_))).2 low t) (up t)
  exact tendsto_const_nhds.inf_nhds ((u.tendsto_lt _).comp ((continuous_sub_right s).continuousWithinAt.tendsto_nhdsWithin fun _ => by simp))

theorem exists_radius (S : Finset ℝ) : ∃ B > 0, ↑S ⊆ Icc (-B) (B : ℝ) := by
  simpa [Real.closedBall_eq_Icc] using S.finite_toSet.isBounded.subset_closedBall_lt 0 0

theorem exists_nodes (S : Finset ℝ) : ∃ c t : (S → Prop) → ℝ, ∀ {G : ℝ → ℝ} {I}, Integrates G I →
    (∀ s t, (∀ x ∈ S, s ≤ x ↔ t ≤ x) → G s = G t) → ∑ j, c j * G (t j) = I := by
  let key (t : ℝ) (s : S) := t ≤ s
  have m j : MeasurableSet (key ⁻¹' {j}) := (show Measurable key by fun_prop) (.singleton j)
  refine ⟨fun j => volume.real (key ⁻¹' {j}), key.invFun, fun {G I} i e => ?_⟩
  rw [← i.2, ← setIntegral_univ, ← show ⋃ j, key ⁻¹' {j} = univ by ext; simp, integral_iUnion_fintype m (pairwise_disjoint_fiber key) fun _ => i.1.integrableOn]
  congr 1 with j
  rw [← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_congr_fun (m j) fun t k => e _ _ fun x s => iff_of_eq (congrFun ((Function.invFun_eq ⟨t, k⟩).trans k.symm) ⟨x, s⟩)

end

variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Sheaves L'] [Places L] [Places L'] {Λ : SubspaceLimitRule 𝒰 L L'}

theorem abs_sum_sub_rampDist (v : L.Place) (a) {y z : L.SubspaceFlag} {B δ : ℝ} {K : ℕ} (p : 0 ≤ δ) (e : K * δ = 2 * B) (h : y.LawSupportedIn (Icc (-B) B))
    (k : z.LawSupportedIn (Icc (-B) B)) :
    |∑ j ∈ .range K, δ * (rampExcess v a y z (j * δ) + rampExcess v a z y (j * δ)) - rampDist v a y z ^ 2 / 2| ≤ δ * (4 * B) := by
  refine le_of_tendsto' ((tendsto_finsetSum _ fun j _ => ((tendsto_rampExcess ..).add (tendsto_rampExcess ..)).const_mul δ).sub
    (((tendsto_rampDist v a y z).pow 2).div_const 2)).abs fun N => ?_
  have small {y z : L.SubspaceFlag} (h : y.LawSupportedIn (Icc (-B) B)) (k : z.LawSupportedIn (Icc (-B) B)) c :
      excess (rampFlag v N (unit a) y) (rampFlag v N (unit a) z) c ≤ max (2 * B - c) 0 := by
    refine (excess_ramp_ramp_le ..).trans ((integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (integrable_const (max (2 * B - c) 0)) ?_).trans (by simp))
    filter_upwards [ae_fst y z h, ae_snd y z k] with x a b using max_le_max_right _ (by linarith [a.2, b.1])
  have b c := add_le_add (small h k c) (small k h c)
  generalize rampFlag v N (unit a) y = u, rampFlag v N (unit a) z = w at b
  have anti (u w : (Loc v N).SubspaceFlag) : Antitone (excess u w) := fun s t l => integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..)
    (((memLp_sub u w).integrable one_le_two).sub (integrable_const s)).pos_part (.of_forall fun _ => by dsimp; gcongr)
  have pos c : 0 ≤ excess u w c + excess w u c := add_nonneg (by simp) (by simp)
  have q : 0 ≤ 2 * B := e ▸ by positivity
  have r := Joint.abs_riemann_le ((anti u w).add (anti w u)) le_rfl p K
  simp only [zero_add, e, intervalIntegral.integral_of_le q] at r
  rw [(d2_sq_eq_excess u w).2, mul_div_cancel_left₀ _ two_ne_zero, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioc_subset_Ioi_self (a := 2 * B)) fun c m => le_antisymm ((b c).trans (by clear * - m; grind)) (pos c)]
  refine r.trans ?_
  gcongr; linarith [b 0, pos (2 * B), max_eq_left (sub_nonneg.2 q)]

namespace Over
variable {V V' μ μ'} (h : Λ.Over V V' μ μ') {Δ : ℝ} {y z : ℕ → L.SubspaceFlag} {y' z' : L'.SubspaceFlag} {S : Finset ℝ}

theorem law_rk_sup {I : Type} (s : Finset I) {X : I → ℕ → L.Sub Unit} {Y : I → L'.Sub Unit} (l : ∀ i, Λ.To (X i) (Y i)) (t : I → ℝ) (p : 0 < Δ) :
    h.joint.Law (fun n v => rk (s.sup fun i => redAt v (Δ * order V v) (X i n) ⊓ twistAt v _ (t i * order V v)))
      fun v => rk (s.sup fun i => redAt v (Δ * order V' v) (Y i) ⊓ twistAt v _ (t i * order V' v)) := h.law_of_near (ι := Unit) p fun ε e => by
  choose B B' m d using fun i => (l i).exists_bundle_approx
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt e (s.card : ℝ)
  have K {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} (o : 0 ≤ V) {B X : I → L.Sub Unit} (b : ∀ i ∈ s, Bdl (B i) ∧ dist (B i) (X i) ≤ δ) :
      ∀ᵐ v, 0 < order V v → |lenTo (s.sup fun i => sheaf (B i) ⊓ ideal (max (t i) 0 • V)) v (Δ * order V v) / (Δ * order V v) -
        rk (s.sup fun i => redAt v (Δ * order V v) (X i) ⊓ twistAt v _ (t i * order V v))| ≤ ε := (ae_hasOrder o).mono fun v o q => by
    have a := mul_pos p q
    rw [← (o.regular q).rk_imAt a, mul_div_cancel_left₀ _ a.ne', imAt_finsetSup]
    refine (abs_rk_sub_le ..).trans (le_trans ?_ lt.le)
    clear lt
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at b
    have e := (o.regular q).imAt_inf_ideal a (o.smul (le_max_right (t i) 0)) (sheaf (B i))
    simp only [Lin.Sub.pow_unit, imAt_sheaf _ _ b.1.1, max_mul_of_nonneg _ _ q.le, zero_mul, ← twistAt_inf, twistAt_eq_top a le_rfl, inf_top_eq] at e
    grw [Finset.sup_cons, Finset.sup_cons, dist_sup_sup, ih b.2, e, dist_inf_inf, Spec.dist_le, b.1.2]; simp; linarith
  refine ⟨_, _, ?_, (s.eventually_all.2 fun i _ => d i δ q).mono fun n k =>
    ⟨h.ae_left.2 (K h.nonneg fun i m => ⟨(k i m).1, (k i m).2.2.1⟩), h.ae_right.2 (K h.nonneg' fun i m => ⟨(k i m).2.1, (k i m).2.2.2⟩)⟩⟩
  clear K lt
  induction s using Finset.cons_induction with
  | empty => exact matched_bot
  | cons i s _ ih =>
    have q := le_max_right (t i) 0
    simpa only [Finset.sup_cons] using ((m i).inf (matched_ideal (smul_div_nonneg q h.nonneg) (smul_div_nonneg q h.nonneg') (smul_mem_divisors h.mem _))).sup ih

private theorem ramp_eq_sup_redAt_inf_twistAt {y : L.SubspaceFlag} (s : y.LawSupportedIn S) (v : L.Place) {B c : ℝ} (b : 0 < B) (p : 0 < Δ) (q : 0 < c) :
    rampFlag v (2 * Δ * B * c) (Δ * c) y 0 = S.sup fun s => redAt v _ (y s) ⊓ twistAt v _ (Δ * (B - s) * c) := by
  obtain ⟨R, -, r⟩ := exists_radius S
  have n : 0 < 2 * Δ * B * c := by positivity
  rw [rampFlag, add_comm, add_eq_sup (s.map _) ((s.mono r).map _) (lawSupportedIn_base n (mul_pos p q))]
  refine Finset.sup_congr rfl fun s _ => ?_
  rw [base_apply n (mul_pos p q)]; congr 2; ring

private theorem law_steps (a : Λ.Stepwise S y y') (b : Λ.Stepwise S z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => rampDist₁ v (Δ * order V v) (y n) (z n)) fun v => rampDist₁ v (Δ * order V' v) y' z' := by
  obtain ⟨B, q, r⟩ := exists_radius S
  have n : 0 < 2 * Δ * B := by positivity
  let t s := Δ * (B - s)
  have l := h.law_rk_sup (S.disjSum S) (X := Sum.elim (fun s n => y n s) fun s n => z n s) (Y := Sum.elim y' z') (Sum.rec a.step b.step) (Sum.elim t t) n
  have e c : 2 * (Δ * c) * B = 2 * Δ * B * c := by ring
  refine ((((l.const_mul 2).sub (h.law_rk_sup S a.step t n)).sub (h.law_rk_sup S b.step t n)).const_mul (2 * B)).congr
    (.of_forall fun k => h.ae_left.2 (.of_forall fun v o => ?_)) (h.ae_right.2 (.of_forall fun v o => ?_))
  · rw [rampDist₁_eq v (mul_pos p o) q ((a.1 k).mono r) ((b.1 k).mono r), e, ramp_eq_sup_redAt_inf_twistAt (a.1 k) v q p o, ramp_eq_sup_redAt_inf_twistAt (b.1 k) v q p o]
    simp only [dist_eq_two_mul_excess, exc, Finset.sup_disjSum, Sum.elim_inl, Sum.elim_inr, t]; ring
  · rw [rampDist₁_eq v (mul_pos p o) q (a.2.mono r) (b.2.mono r), e, ramp_eq_sup_redAt_inf_twistAt a.2 v q p o, ramp_eq_sup_redAt_inf_twistAt b.2 v q p o]
    simp only [dist_eq_two_mul_excess, exc, Finset.sup_disjSum, Sum.elim_inl, Sum.elim_inr, t]; ring

theorem law_rampDist₁ (a : Λ.Tends y y') (b : Λ.Tends z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => rampDist₁ v (Δ * order V v) (y n) (z n)) fun v => rampDist₁ v (Δ * order V' v) y' z' := by
  have lip {L : Lin} [World L] [Sheaves L] [Places L] (v a) (y z y' z' : L.SubspaceFlag) : |rampDist₁ v a y z - rampDist₁ v a y' z'| ≤ d2 y y' + d2 z z' := by
    refine le_of_tendsto' ((tendsto_rampDist₁ ..).sub (tendsto_rampDist₁ ..)).abs fun N => (dist_dist_dist_le ..).trans (add_le_add ?_ ?_) <;>
      exact (dist_ramp_ramp_le ..).trans (le_of_sq_le_sq ((dist_sq_le ..).trans (by simp)) (d2_nonneg ..))
  exact h.law_of_stepwise a b (fun v => rampDist₁ v (Δ * order V v)) (fun v => rampDist₁ v (Δ * order V' v)) (.of_forall fun v => lip v _)
    (.of_forall fun v => lip v _) fun _ _ _ _ _ a b => h.law_steps a b p

theorem law_rampExcess (a : Λ.Tends y y') (b : Λ.Tends z z') (p : 0 < Δ) (c) :
    h.joint.Law (fun n v => rampExcess v (Δ * order V v) (y n) (z n) c) fun v => rampExcess v (Δ * order V' v) y' z' c :=
  (((h.law_rampDist₁ (a.shift (-c)) b p).add (.of_tendsto a.mean)).sub (.of_tendsto b.mean)).comp (Φ := fun x => (x - c) / 2) (by fun_prop)

omit [Sheaves L] [Sheaves L'] [Places L] [Places L'] in
theorem _root_.GaussianFoundations.Motives.SubspaceLimitRule.Stepwise.tends (a : Λ.Stepwise S y y') : Λ.Tends y y' :=
  let ⟨B, _, r⟩ := exists_radius S
  ⟨fun _ e => ⟨B ^ 2, .of_forall fun n => (integral_nonpos_of_ae (Eventually.mono (a.1 n) fun _ m =>
    max_le (sub_nonpos.2 (sq_le_sq' (r m).1 (r m).2)) le_rfl)).trans e.le⟩, .of_forall a.step⟩

theorem law_rampDist (a : Λ.Tends y y') (b : Λ.Tends z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => rampDist v (Δ * order V v) (y n) (z n)) fun v => rampDist v (Δ * order V' v) y' z' := by
  have lip {L : Lin} [World L] [Sheaves L] [Places L] (v a) (y z y' z' : L.SubspaceFlag) : |rampDist v a y z - rampDist v a y' z'| ≤ d2 y y' + d2 z z' :=
    le_of_tendsto' ((tendsto_rampDist ..).sub (tendsto_rampDist ..)).abs fun N =>
      (dist_dist_dist_le (Sq.mk _) ⟨_⟩ ⟨_⟩ ⟨_⟩).trans (add_le_add (d2_ramp_ramp_le ..) (d2_ramp_ramp_le ..))
  refine h.law_of_stepwise a b (fun v => rampDist v (Δ * order V v)) (fun v => rampDist v (Δ * order V' v)) (.of_forall fun v => lip v _)
    (.of_forall fun v => lip v _) fun S y z y' z' a b => ?_
  suffices h.joint.Law (fun n v => rampDist v (Δ * order V v) (y n) (z n) ^ 2 / 2) fun v => rampDist v (Δ * order V' v) y' z' ^ 2 / 2 by
    simpa using this.comp (Φ := fun x => √(x * 2)) (by fun_prop)
  obtain ⟨B, q, r⟩ := exists_radius S
  refine .of_near fun ε e => ?_
  obtain ⟨K, pos, small⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat (2 * B)).mul_const (4 * B)).eventually_le_const (u := ε) (by simpa))).exists
  have d : 0 ≤ 2 * B / K := by positivity
  have k : K * (2 * B / K) = 2 * B := by field_simp
  refine ⟨_, _, ?_, .of_forall fun n => .of_forall fun v => (abs_sum_sub_rampDist v _ d k ((a.1 n).mono r) ((b.1 n).mono r)).trans small,
    .of_forall fun v => (abs_sum_sub_rampDist v _ d k (a.2.mono r) (b.2.mono r)).trans small⟩
  exact .sum fun j _ => ((h.law_rampExcess a.tends b.tends p _).add (h.law_rampExcess b.tends a.tends p _)).const_mul _

private theorem law_response_of_stepwise (a : Λ.Stepwise S y y') (b : Λ.Stepwise S z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => response v (Δ * order V v) (y n) (z n)) fun v => response v (Δ * order V' v) y' z' := by
  suffices l : ∀ t, h.joint.Law (fun n v => response v (Δ * order V v) (y n) (ind (z n t))) fun v => response v (Δ * order V' v) y' (ind (z' t)) by
    obtain ⟨c, t, e⟩ := exists_nodes (insert 0 S)
    have K {L : Lin} [World L] [Sheaves L] [Places L] (v a y) {z : L.SubspaceFlag} (k : z.LawSupportedIn S) := e (integrates_rampPairing v a y z) fun s t e => by
      rw [Finset.forall_mem_insert] at e; simp only [k.step_eq e.2, e.1]
    refine .congr ?_ (.of_forall fun n => .of_forall fun v => K v _ _ (b.1 n)) (.of_forall fun v => K v _ _ b.2)
    refine .sum fun j _ => ((l _).sub (.of_tendsto ?_)).const_mul _
    split; exacts [a.tends.mean, tendsto_const_nhds]
  intro τ
  obtain ⟨B, q, r⟩ := exists_radius S
  have n : 0 < 2 * Δ * B := by positivity
  let t s := Δ * (B - s)
  have l := h.law_rk_sup (S.disjSum {τ}) (X := Sum.elim (fun s n => y n s) fun s n => z n s) (Y := Sum.elim y' z') (Sum.rec a.step b.step) (Sum.elim t 0) n
  have e c : 2 * (Δ * c) * B = 2 * Δ * B * c := by ring
  have inf {L : Lin} [Ranked L] (X Y : L.Sub Unit) := eq_sub_of_add_eq' (rk_sup_add_inf X Y)
  refine (((((h.law_rk_sup S a.step t n).sub l).const_mul 2).add (.of_tendsto (b.step τ).tendsto_rk)).const_mul B).congr
    (.of_forall fun k => h.ae_left.2 (.of_forall fun v o => ?_)) (h.ae_right.2 (.of_forall fun v o => ?_))
  · rw [response_ind_eq_lenIn_ramp v (mul_pos p o) q ((a.1 k).mono r), e, ramp_eq_sup_redAt_inf_twistAt (a.1 k) v q p o, lenIn, inf]
    simp only [Finset.sup_disjSum, Finset.sup_singleton, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, twistAt_eq_top (mul_pos n o) le_rfl, inf_top_eq, Spec.rk_eq, t]; ring
  · rw [response_ind_eq_lenIn_ramp v (mul_pos p o) q (a.2.mono r), e, ramp_eq_sup_redAt_inf_twistAt a.2 v q p o, lenIn, inf]
    simp only [Finset.sup_disjSum, Finset.sup_singleton, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, twistAt_eq_top (mul_pos n o) le_rfl, inf_top_eq, Spec.rk_eq, t]; ring

theorem law_response_of_tends (a : Λ.Tends y y') (b : Λ.Tends z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => response v (Δ * order V v) (y n) (z n)) fun v => response v (Δ * order V' v) y' z' := .of_near fun ε e => by
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt e (‖y'‖ + ‖z'‖ + 2)
  have K {L : Lin} [World L] [Sheaves L] [Places L] (v a) {u w y z : L.SubspaceFlag} (d : d2 u y ≤ min δ 1) (k : d2 w z ≤ min δ 1)
      (n : ‖y‖ + ‖z‖ ≤ ‖y'‖ + ‖z'‖ + 1) : |response v a u w - response v a y z| ≤ ε := by
    rw [le_min_iff] at d k
    have : ‖w‖ ≤ ‖z‖ + 1 := by linarith [abs_le.1 (Flag.abs_norm_sub_le w z)]
    have := y.norm_nonneg; have := w.norm_nonneg
    grw [abs_sub_le _ (response v a y w), abs_rampPairing_sub_left, abs_rampPairing_sub_right, rampDist_le_l2Dist, d.1, k.1]; nlinarith
  obtain ⟨u, u', s, d, d'⟩ := a.exists_round (lt_min q one_pos)
  obtain ⟨w, w', t, k, k'⟩ := b.exists_round (lt_min q one_pos)
  obtain ⟨S, s, t⟩ := (s.and t).exists
  exact ⟨_, _, h.law_response_of_stepwise s t p, (d.and (k.and ((a.norm.add b.norm).eventually_le_const (lt_add_one _)))).mono fun n l =>
    .of_forall fun v => K v _ l.1 l.2.1 l.2.2, .of_forall fun v => K v _ d' k' (by simp)⟩

end Over
end GaussianFoundations.Motives.SubspaceLimitRule
