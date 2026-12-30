import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Invariance.Pairs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Alike
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {y : L.SubspaceFlag}

theorem exists_small (K : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ e ∈ Ioc (0 : ℝ) (1 / 10), 2 * e ≤ ε ∧ K * e < ε :=
  have t (K : ℝ) : ∀ᶠ e in 𝓝[>] 0, K * e < ε := (((continuous_const_mul K).tendsto' 0 0 (by simp)).eventually_lt_const p).filter_mono nhdsWithin_le_nhds
  (Eventually.and (Ioc_mem_nhdsGT (by norm_num)) (((t 2).mono fun _ => le_of_lt).and (t K))).exists

theorem exists_bounded (n : y.In (Neutral ·)) {e : ℝ} (p : 0 < e) :
    ∃ (x : L.SubspaceFlag) (c : ℝ), x.In (Neutral ·) ∧ x.mean = 0 ∧ d2 (x.shift c) y ≤ e ∧ ∀ᶠ M in atTop, x.LawSupportedIn (Icc (-M) M) := by
  obtain ⟨φ, s, f, d⟩ := Flag.exists_finite y p
  refine ⟨(y.comp φ s).shift (-(y.comp φ s).mean), (y.comp φ s).mean, (n.comp (isLat_class _) s).shift _, by simp, by simpa, ?_⟩
  filter_upwards [f.eventually_all.2 fun x _ => eventually_ge_atTop |x + -(y.comp φ s).mean|] with M k
  exact (lawSupportedIn_comp y s f.measurableSet mem_range_self).comp _ measurableSet_Icc fun x m => abs_le.1 (k x m)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {f : PrimePlace L → ℝ} {m : Z → L.SubspaceFlag} {B ξ h e : ℝ}

theorem tendsto_error (C c : ℝ) : Tendsto (fun P => C * exp (-(P + c) / 4)) atTop (𝓝 0) := by
  simpa using (tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ c tendsto_id)).atBot_div_const four_pos)).const_mul C

theorem heavy (D : PrimeDivisors L Nat.Primes) : ∀ᶠ P in atTop, 1 / 2 < (window D 1 P).real univ := by
  obtain ⟨C, -, k⟩ := weights_interval D
  filter_upwards [(tendsto_error C 0).eventually_lt_const one_half_pos] with P l
  rw [add_zero] at l; rw [window_eq_restrict, measureReal_restrict_apply_univ]
  linarith [(abs_le.1 (k P (P + 1) _ (by simp) Ioo_subset_Ico_self Ico_subset_Icc_self)).1]

theorem long_windows {Q : PrimePlace L → Prop} (k : ∀ ε > 0, ∀ᶠ P in atTop, Nearly (window D 1 P) ε Q) (n : ℕ) :
    ∀ ε > 0, ∀ᶠ P in atTop, Nearly (window D n P) ε Q := by
  induction n with
  | zero => exact fun ε p => by simp [Nearly, window_eq_restrict, p.le]
  | succ n ih =>
    intro ε p
    filter_upwards [ih _ (half_pos p), (tendsto_atTop_add_const_right _ (n : ℝ) tendsto_id).eventually (k _ (half_pos p))] with P a b
    have : window D ↑(n + 1) P = window D n P + window D 1 (P + n) := by
      simp only [window_eq_restrict]
      rw [← Measure.restrict_union (disjoint_left.2 fun _ a b => a.2.not_ge b.1) (measurableSet_prime fun p => log p ∈ Ico _ _)]
      congr 1; ext; have := n.cast_nonneg (α := ℝ); simp; grind
    rw [Nearly, this, measureReal_add_apply]; exact (add_le_add a b).trans (by simp)

theorem exists_limit (K : ℝ) (k : ∀ e ∈ Ioc (0 : ℝ) (1 / 10), ∀ᶠ P₀ in atTop, ∀ᶠ P in atTop, ∃ a,
    Nearly (window D 1 P₀) (2 * e) (|f · - a| ≤ K * e) ∧ Nearly (window D 1 P) (2 * e) (|f · - a| ≤ K * e)) :
    ∃ r, ∀ c > 0, ∀ ε > 0, ∀ᶠ P in atTop, Nearly (window D 1 P) ε (|f · - r| ≤ c) := by
  have one (e : Ioc (0 : ℝ) (1 / 10)) : ∃ a, ∀ᶠ P in atTop, Nearly (window D 1 P) (2 * e) (|f · - a| ≤ 3 * K * e) := by
    obtain ⟨P₀, k, w⟩ := ((k e e.2).and (heavy D)).exists
    obtain ⟨_, a, u, -⟩ := k.exists
    refine ⟨a, k.mono fun P ⟨b, x, y⟩ => y.imp fun ω l => ?_⟩
    obtain ⟨_, i, j⟩ := (u.and x).exists (by linarith [e.2.2])
    rw [abs_le] at i j l ⊢; constructor <;> linarith
  choose a k using one
  have le (e e') : a e - 3 * K * e ≤ a e' + 3 * K * e' := by
    obtain ⟨P, ⟨u, v⟩, w⟩ := (((k e).and (k e')).and (heavy D)).exists
    obtain ⟨_, i, j⟩ := (u.and v).exists (by linarith [e.2.2, e'.2.2])
    rw [abs_le] at i j; linarith
  refine ⟨⨆ e, a e - 3 * K * e, fun c p ε q => ?_⟩
  obtain ⟨e, m, x, y⟩ := exists_small (6 * K) (lt_min p q)
  have : Nonempty (Ioc (0 : ℝ) (1 / 10)) := ⟨e, m⟩
  have u := ciSup_le (le · ⟨e, m⟩); have v := le_ciSup ⟨_, forall_mem_range.2 (le · ⟨e, m⟩)⟩ ⟨e, m⟩
  refine (k ⟨e, m⟩).mono fun P n => n.mono (x.trans (by simp)) fun ω l => ?_
  rw [abs_le] at l ⊢; constructor <;> linarith [min_le_left c ε]

variable [Averaging L] (T : Tower D Z)

theorem abs_response_mul_sub_le (v : L.Place) {a c : ℝ} (p : 0 < a) (q : 0 < c) (y z : L.SubspaceFlag) :
    |response v (c * a) y z - response v a y z| ≤ 2 * |c - 1| * (‖y‖ * ‖z‖) := by
  have u := (abs_rampPairing_sub_left v a (c • y) ((1 : ℝ) • y) z).trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp))
  rw [d2_smul_smul _ q.le zero_le_one, Flag.one_smul, rampPairing_smul_left _ _ _ p q.le] at u
  have w := mul_le_mul_of_nonneg_left (abs_rampPairing_le v (c * a) y z) (abs_nonneg (c - 1))
  rw [← abs_mul] at w; rw [abs_le] at u w ⊢; constructor <;> linarith

def seen (m : Z → L.SubspaceFlag) (y : L.SubspaceFlag) (h : ℝ) (x : Z) (ω : PrimePlace L) : ℝ := response ω.2 (D.thick h (Z.pos x) ω) y (T.avg m 0 (x * T.θ ω))

theorem exists_hole (k : IsMarking B ξ m) (s : ℝ) (p : 0 < e) : ∃ l > 0, ∃ m', IsMarking (max B 0) ξ m' ∧ (∀ ζ, -Z.pos ζ ∈ Icc (s - l) (s + l) → m' ζ = 0) ∧
    ∃ F, ∀ z, F ≤ Z.pos z → d2 (T.avg m' 0 z) (T.avg m 0 z) ≤ e := by
  obtain ⟨b, bound⟩ := k.marked.bounded
  have pb := (Flag.norm_nonneg _).trans (bound 1)
  obtain ⟨l, ⟨q, -⟩, -, small⟩ := exists_small (3 * b) p
  obtain ⟨C, -, w⟩ := weights_interval D
  obtain ⟨F, f⟩ := eventually_atTop.1 ((tendsto_error C (-s - l)).eventually_lt_const q)
  have k' : IsMarking (max B 0) ξ fun ζ => if -Z.pos ζ ∈ Icc (s - l) (s + l) then 0 else m ζ := by
    refine ⟨SqMeasurable.ite (Z.measurable_pos.neg measurableSet_Icc) (.const 0) k.measurable, fun ζ => ?_, fun ζ => ?_, fun ζ => ?_, fun n => k.support ?_⟩
    · split_ifs; exacts [(isLat_class _).zero, k.neutral ζ]
    · split_ifs <;> simp [k.mean_eq]
    · split_ifs
      · by_contra n; exact n (by simpa [not_not.1 (mt (k.support (ζ := Z.real (|ξ| + 1))) (by simp; grind))] using (k.moment (Z.real (|ξ| + 1))).mono (le_max_left B 0))
      · exact (k.moment ζ).mono (by simp)
    · exact fun z => n (by simp [z])
  refine ⟨l, q, _, k', fun _ => (ite_eq_left ·), F, fun z high => (T.d2_avg_le k'.marked k.marked 0 z).trans ?_⟩
  grw [T.total_le_weights (B := b) (a := -s - l) (b := -s + l) (fun ζ => by split_ifs <;> simp [d2_comm (0 : L.SubspaceFlag), abs_of_nonneg, bound, pb])
    (fun ζ => by split_ifs with i; exacts [fun _ => ⟨by linarith [i.2], by linarith [i.1]⟩, by simp]), ← small, mul_comm 3, mul_assoc]
  gcongr; linarith [f _ high, le_of_abs_le (w (Z.pos z + (-s - l)) (Z.pos z + (-s + l)) _ (by linarith) Ioo_subset_Icc_self le_rfl)]

section
variable (k : IsMarking B ξ m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (p : 0 < h)
include k c p

theorem equicontinuous (y x) (q : 0 < e) : ∃ U ∈ 𝓝 x, ∀ᶠ P in atTop, ∀ ι, ∀ᵐ ω ∂window D ι P, ∀ z ∈ U, |seen T m y h z ω - seen T m y h x ω| ≤ e := by
  obtain ⟨b, bound⟩ : ∃ b, ∀ z, ‖T.avg m 0 z‖ ≤ b := (T.bddFlags_avg k.marked measurable_const measurable_id).bounded
  obtain ⟨d, ⟨pd, -⟩, -, small⟩ := exists_small (‖y‖ + 1) q
  obtain ⟨δ, pδ, u⟩ := T.continuous_avg k.marked c d pd
  obtain ⟨F, u⟩ := eventually_atTop.1 (eventually_comap.1 u)
  have : ∀ᶠ z in 𝓝 x, 2 * |exp (Z.pos z - Z.pos x) - 1| * (‖y‖ * b) < d := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  refine ⟨_, inter_mem this (Metric.closedBall_mem_nhds x pδ), (eventually_ge_atTop (F - Z.pos x)).mono fun P l ι =>
    Marks.ae_window fun r i => (ae_liesOver D r).mono fun v o z ⟨s, t⟩ => ?_⟩
  have a := u _ (by simp [T.pos_θ]; linarith [i.1]) (x * T.θ (r, v)) rfl 0 (z * T.θ (r, v)) (by simpa [dist_comm] using t)
  have e : D.thick h (Z.pos z) (r, v) = exp (Z.pos z - Z.pos x) * D.thick h (Z.pos x) (r, v) := by rw [exp_sub]; unfold PrimeDivisors.thick; field_simp
  refine (abs_sub_le _ (response v (D.thick h (Z.pos z) (r, v)) y (T.avg m 0 (x * T.θ (r, v)))) _).trans ?_
  have := y.norm_nonneg
  grw [seen, abs_rampPairing_sub_right, d2_comm, a, e, seen, abs_response_mul_sub_le _ (Marks.thick_pos (ω := (r, v)) o p _) (exp_pos _), bound]
  linarith [s.out]

variable [HasModels T] (n : y.In (Neutral ·))
include n

theorem settles (x) : ∃ r, ∀ c > 0, ∀ ε > 0, ∀ᶠ P in atTop, Nearly (window D 1 P) ε (|seen T m y h x · - r| ≤ c) := by
  obtain ⟨b, bound⟩ : ∃ b, ∀ z, ‖T.avg m 0 z‖ ≤ b := (T.bddFlags_avg k.marked measurable_const measurable_id).bounded
  refine exists_limit (5 + 2 * ‖y‖ + b) fun e ⟨pe, le⟩ => ?_
  obtain ⟨U, nU, equi⟩ := equicontinuous T k c p y x pe
  obtain ⟨l, pl, m', k', hole, F, moved⟩ := exists_hole T k (Z.pos x) pe
  obtain ⟨y', s, n', mean, near, scores⟩ := exists_bounded n pe
  obtain ⟨S, cS, lies⟩ := exists_sites y'
  set V := U ∩ Z.pos ⁻¹' Icc (Z.pos x - l) (Z.pos x + l)
  have vol : 0 < (onBand Z (Z.pos x - 1 / 2)).real V := ENNReal.toReal_pos (by
    rw [Measure.restrict_apply' (band_measurableSet ..)]
    exact (Measure.measure_pos_of_mem_nhds _ (inter_mem (inter_mem nU (Z.continuous_pos.tendsto x (Icc_mem_nhds (by linarith) (by linarith))))
      (Z.continuous_pos.tendsto x (Ico_mem_nhds (by linarith) (by linarith))))).ne') (by finiteness)
  obtain ⟨d, ⟨pd, -⟩, -, small⟩ := exists_small 6 (lt_min pe vol)
  rw [lt_min_iff] at small
  obtain ⟨b', stage⟩ := HasModels.fixed (T := T) k' hole (d ^ 3) (by positivity)
  obtain ⟨M, scores, big⟩ := (scores.and (eventually_ge_atTop (1 ⊔ b' ⊔ h ⊔ h⁻¹ ⊔ d⁻¹ ⊔ (exp (Z.pos x - 1 / 2))⁻¹))).exists
  simp only [sup_le_iff] at big
  obtain ⟨⟨⟨⟨⟨one, bM⟩, hM⟩, hM'⟩, dM⟩, low⟩ := big
  replace dM := inv_le_of_inv_le₀ pd dM
  have sizes : Sizes M ⌈288 * M ^ 4⌉₊ := ⟨one, Nat.le_ceil _⟩
  obtain ⟨Z', q, A, o, eb, eε, free⟩ := stage (min ((⌈288 * M ^ 4⌉₊ : ℝ) ^ 34)⁻¹ (1 / 10000)) ⟨by positivity, min_le_right ..⟩ 0 S cS
  obtain ⟨a, key⟩ := Tests.responds (A := A) (h := h) ⟨sizes, o.levels, eb.trans_le bM, eε.trans_le (min_le_left ..), n', fun τ => On.mono (lies τ) o.subset,
    mean, scores⟩ ⟨inv_le_of_inv_le₀ p hM', hM⟩ (inv_le_of_inv_le₀ (exp_pos _) low)
  have main : ∀ᶠ P in atTop, Nearly (onBand Z (Z.pos x - 1 / 2)) (3 * d) fun z => z ∈ V →
      Nearly (window D 1 P) (2 * e) (|seen T m y h x · - a (q z)| ≤ (5 + 2 * ‖y‖ + b) * e) := by
    filter_upwards [equi, tendsto_exp_atTop.eventually_ge_atTop (A.R ^ 20), eventually_ge_atTop (F - Z.pos x + l)] with P equi far high
    refine (((key P far).onto q).and (near_translates T o k'.marked pd ((A.le_pow 20).trans far) _)).mono (by linarith) fun z ⟨u, v⟩ i =>
      ((u (free (q.pos_hom z ▸ i.2))).and v).mono_ae (by linarith) ?_
    filter_upwards [equi 1, Marks.ae_window (Q := fun ω => P ≤ log ω.1) fun _ m => .of_forall fun _ => m.1] with ω equi up ⟨u, v⟩
    replace v := (d2_triangle ..).trans (add_le_add (v.trans (by linarith : d ≤ e)) (moved _ (by simp [T.pos_θ]; linarith [i.2.1])))
    rw [q.pos_hom, o.t_eq, sub_zero, midRampPairing_self] at u
    have r := (abs_rampPairing_sub_right ω.2 (D.thick h (Z.pos z) ω) y ..).trans (mul_le_mul_of_nonneg_left v (by simp))
    have t := (abs_rampPairing_sub_left ω.2 (D.thick h (Z.pos z) ω) (y'.shift s) y (A.Y (q z * A.C.frob ω))).trans
      (mul_le_mul (d := b + 1) ((rampDist_le_l2Dist ..).trans near) (by linarith [(le_of_abs_le (abs_norm_sub_le ..)).trans v, bound (z * T.θ ω)]) (by simp) pe.le)
    rw [rampPairing_shift_left, A.mean_Y] at t
    specialize equi z i.1; rw [seen] at equi
    rw [abs_le] at equi u r t ⊢; constructor <;> linarith
  refine main.mono fun P₀ u => main.mono fun P v => by_contra fun no => ?_
  have := (u.and v).imp (Q := (· ∉ V)) fun z w i => no ⟨_, w.1 i, w.2 i⟩
  simp only [Nearly, not_not, ofPred_mem_eq] at this; linarith

end

theorem responses [HasModels T] {B ξ₀ m} {y : L.SubspaceFlag} {h : ℝ} (k : IsMarking B ξ₀ m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (n : y.In (Neutral ·))
    (p : 0 < h) : ∃ r : C(Z, ℝ), ∀ C, Tendsto (fun z => ∫ ω in {ω | |log ω.1 - Z.pos z| ≤ C},
      |response ω.2 (D.thick h (Z.pos z - log ω.1) ω) y (T.avg m 0 z) - r (T.θ ω * z⁻¹)| ∂weights D) (comap Z.pos atTop) (𝓝 0) := by
  choose r lim using settles T k c p n
  have cont : Continuous r := continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.2 fun ε q => by
    have q4 : 0 < ε / 4 := by positivity
    obtain ⟨U, nU, equi⟩ := equicontinuous T k c p y x q4
    filter_upwards [nU] with z i
    obtain ⟨P, equi, u, v, w⟩ := (equi.and ((lim x _ q4 (1 / 4) (by simp)).and ((lim z _ q4 (1 / 4) (by simp)).and (heavy D)))).exists
    obtain ⟨ω, ⟨u, v⟩, w⟩ := ((u.and v).and (.of_ae (equi 1) le_rfl)).exists (by linarith)
    specialize w z i; rw [abs_le] at u v w; exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨⟨fun ζ => r ζ⁻¹, by fun_prop⟩, fun C => tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (by positivity), fun ε q => ?_⟩⟩
  obtain ⟨b, bound⟩ : ∃ b, ∀ z, ‖T.avg m 0 z‖ ≤ b := (T.bddFlags_avg k.marked measurable_const measurable_id).bounded
  obtain ⟨b', bound'⟩ := (Z.isCompact_setOf_pos_mem_Icc (-C) C).exists_bound_of_continuousOn cont.continuousOn
  obtain ⟨N, long⟩ := exists_nat_gt (2 * C)
  obtain ⟨e, ⟨pe, -⟩, -, small⟩ := exists_small ((4 * N + 4) * 3 + |‖y‖ * b + b'|) q
  choose U nU equi using fun x => equicontinuous T k c p y x pe
  obtain ⟨J, -, cover⟩ := (Z.isCompact_setOf_pos_mem_Icc (-C) C).elim_nhds_subcover _ fun x _ => inter_mem (nU x) (cont.tendsto x (Metric.closedBall_mem_nhds _ pe))
  filter_upwards [(tendsto_atTop_add_const_right _ (-C) tendsto_comap).eventually
    (J.eventually_all.2 fun x _ => (equi x).and (long_windows (lim x e pe) N (e / (J.card + 1)) (by positivity)))] with z all
  set μ := (weights D).restrict {ω | |log ω.1 - Z.pos z| ≤ C}
  have le : μ ≤ window D N (Z.pos z + -C) := window_eq_restrict D .. ▸
    Measure.restrict_mono (fun ω i => by have := abs_le.1 i.out; constructor <;> linarith) le_rfl
  have mass : μ.real univ ≤ 4 * N + 4 := ENNReal.toReal_le_of_le_ofReal (by positivity) <| (le univ).trans <| by
    rw [window_eq_restrict, Measure.restrict_apply_univ]
    refine le_trans ?_ ((weights_Icc_le (D := D) (Z.pos z + -C) (Z.pos z + -C + N)).trans (by simp))
    exact measure_mono fun _ i => ⟨i.1, i.2.le⟩
  have slab : ∀ᵐ ω ∂μ, -C ≤ Z.pos (z * (T.θ ω)⁻¹) ∧ Z.pos (z * (T.θ ω)⁻¹) ≤ C :=
    ae_restrict_of_forall_mem (measurableSet_prime fun p => |log p - Z.pos z| ≤ C) fun ω i => by
      have := abs_le.1 i.out; simp only [Z.pos_mul, Z.pos_inv, T.pos_θ]; constructor <;> linarith
  have near : Nearly μ e fun ω => min |seen T m y h (z * (T.θ ω)⁻¹) ω - r (z * (T.θ ω)⁻¹)| |‖y‖ * b + b'| ≤ 3 * e := by
    refine Nearly.mono_ae ((ENNReal.toReal_mono (by finiteness) (le _)).trans (Nearly.all J fun x i => (all x i).2.and (.of_ae ((all x i).1 N) le_rfl)))
      (by field_simp; linarith) (slab.mono fun ω i u => (min_le_left ..).trans ?_)
    obtain ⟨x, j, v, w : |_| ≤ e⟩ := mem_iUnion₂.1 (cover i)
    replace v := (u x j).2 _ v; replace u := (u x j).1
    rw [abs_le] at u v w ⊢; constructor <;> linarith
  refine (integral_congr_ae (slab.mono fun ω i => ?_)).trans_lt ((near.integral_le (by positivity) (abs_nonneg _) fun _ => min_le_right ..).trans_lt
    (by grw [mass]; linarith))
  have := y.norm_nonneg
  refine .trans (by simp [seen, T.pos_θ, sub_eq_add_neg]) (min_eq_left ?_).symm
  grw [abs_sub, seen, abs_rampPairing_le, bound, show |r _| ≤ b' from bound' _ i, ← le_abs_self]

end GaussianFoundations.SlidingFunctions.Cells.Alike
