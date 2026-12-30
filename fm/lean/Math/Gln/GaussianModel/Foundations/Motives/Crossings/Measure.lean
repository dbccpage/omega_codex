import Gln.GaussianModel.Foundations.Motives.Crossings.LocalMeasure

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
open Zeros (RadonOn corr)
open scoped Pointwise ENNReal
variable {Z : Flow} {A B C P : Z → ℝ} {a b : ℝ} {K U V : Set Z} {κ : Measure Z} {z : Z}

theorem eq_zero_of_local {f : (Z → ℝ) → ℝ} (add : ∀ A B, Zeros.Within U A → Zeros.Within U B → f (A + B) = f A + f B)
    (h : ∀ σ ∈ U, ∀ ε > 0, ∃ V ∈ 𝓝 σ, ∀ B, Zeros.Within U B → tsupport B ⊆ V → |f B| ≤ mass B * ε) (w : Zeros.Within U B) : f B = 0 := by
  refine abs_nonpos_iff.1 (le_of_forall_mul (mass B) fun ε p => ?_)
  choose V m h using fun σ m => h σ m ε p
  obtain ⟨t, s⟩ := IsCompact.elim_nhds_subcover' w.2 (fun σ m => interior (V σ (w.4 m))) fun _ _ => interior_mem_nhds.2 (m ..)
  obtain ⟨g, sub, one, n, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact (s := fun i => interior (V _ (w.4 (t.equivFin.symm i).1.2)))
    (fun _ => isOpen_interior) w.2 (s.trans (iUnion₂_subset fun x m => subset_iUnion_of_subset (t.equivFin ⟨x, m⟩) (by rw [Equiv.symm_apply_apply])))
  have (s : Finset _) : Zeros.Within U (∑ i ∈ s, ⇑(g i) * B) ∧ |f (∑ i ∈ s, ⇑(g i) * B)| ≤ mass (∑ i ∈ s, ⇑(g i) * B) * ε :=
    Finset.sum_induction _ (fun B => Zeros.Within U B ∧ |f B| ≤ mass B * ε)
      (fun A B a b => ⟨a.1.add b.1, by grw [add A B a.1 b.1, abs_add_le, a.2, b.2, mass_add a.1.profile b.1.profile, add_mul]⟩)
      ⟨.zero, by simpa using add 0 0 .zero .zero⟩ fun i _ =>
        have w : Zeros.Within U (⇑(g i) * B) := ⟨(g i).2.mul w.1, w.2.mul_left, fun z => mul_nonneg (n i z).1 (w.3 z), tsupport_mul_subset_right.trans w.4⟩
        ⟨w, h _ _ _ w (tsupport_mul_subset_left.trans ((sub i).trans interior_subset))⟩
  have e : ∑ i, ⇑(g i) * B = B := Finset.sum_mul _ _ B ▸ funext fun z => by
    by_cases m : z ∈ tsupport B
    exacts [(congrArg (· * B z) (one m)).trans (one_mul _), by simp [image_eq_zero_of_notMem_tsupport m]]
  simpa [e] using (this .univ).2

theorem radon_of (null : κ {1} = 0) (h : ∀ K, IsCompact K → K ⊆ {1}ᶜ → κ K < ∞) : RadonOn {1}ᶜ κ := by
  obtain ⟨R, -, k, all⟩ := exists_rings Z
  have : SigmaFinite κ := ⟨⟨⟨fun n => {1} ∪ R n, fun _ => trivial, fun n => measure_union_lt_top (by simp [null]) (h _ (k n).1 (k n).2),
    iUnion_eq_univ_iff.2 fun z => (em (z = 1)).elim (⟨0, .inl ·⟩) fun ne => (all {z} isCompact_singleton (singleton_subset_iff.2 ne)).imp fun _ s => .inr (s rfl)⟩⟩⟩
  exact ⟨by simpa, h _, inferInstance⟩

theorem exists_outer (k : IsCompact K) (s : K ⊆ {1}ᶜ) : ∃ g : ℕ → Z → ℝ, (∀ n, Zeros.Within {1}ᶜ (g n) ∧ ∀ z ∈ K, g n z = 1) ∧
    ∀ κ, RadonOn {1}ᶜ κ → Tendsto (fun n => ∫ z, g n z ∂κ) atTop (𝓝 (κ.real K)) := by
  obtain ⟨g, one, k', s', n⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k isOpen_compl_singleton s
  have w (i) : Zeros.Within {1}ᶜ fun z => k.isClosed.apprSeq i z * g z :=
    ⟨by fun_prop, HasCompactSupport.mul_left k', fun z => mul_nonneg (by simp) (n z).1, tsupport_mul_subset_right.trans s'⟩
  refine ⟨_, fun i => ⟨w i, fun z m => by simp [one m, HasOuterApproxClosed.apprSeq_apply_eq_one _ _ m]⟩, fun κ r => ?_⟩
  rw [← integral_indicator_one k.measurableSet]
  refine tendsto_integral_of_dominated_convergence g (w · |>.1.aestronglyMeasurable) (r.integrable ⟨g.2, k', (n · |>.1), s'⟩)
    (fun i => .of_forall fun z => (Real.norm_of_nonneg ((w i).3 z)).trans_le (mul_le_of_le_one_left (n z).1
      (HasOuterApproxClosed.apprSeq_apply_le_one k.isClosed i z))) (.of_forall fun z => ?_)
  convert (NNReal.tendsto_coe.2 (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq k.isClosed) z)).mul_const (g z)
  by_cases m : z ∈ K; exacts [by simp [m, one m], by simp [m]]

theorem measurable_of_integral {X : Type*} [MeasurableSpace X] {κ : X → Measure Z} (r : ∀ x, RadonOn {1}ᶜ (κ x))
    (h : ∀ P, Zeros.Within {1}ᶜ P → Measurable fun x => ∫ z, P z ∂κ x) : Measurable κ := by
  have cpt {K} (k : IsCompact K) (s : K ⊆ {1}ᶜ) : Measurable (κ · K) := by
    obtain ⟨g, w, t⟩ := exists_outer k s
    simpa only [ofReal_measureReal ((r _).finite k s).ne] using
      (measurable_of_tendsto_metrizable (fun i => h _ (w i).1) (tendsto_pi_nhds.2 fun x => t _ (r x))).ennreal_ofReal
  obtain ⟨R, mono, k, all⟩ := exists_rings Z
  have res n : Measurable fun x => (κ x).restrict (R n) :=
    have this x := isFiniteMeasure_restrict.2 ((r x).finite (k n).1 (k n).2).ne
    .measure_of_isPiSystem (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
      (fun s c => by simpa only [Measure.restrict_apply' (k n).1.measurableSet] using cpt ((k n).1.inter_left c) (inter_subset_right.trans (k n).2))
      (by simpa using cpt (k n).1 (k n).2)
  refine Measure.measurable_of_measurable_coe _ fun s m => ?_
  convert Measurable.iSup fun n => (Measure.measurable_coe m).comp (res n) with x
  refine .trans ?_ (Measure.restrict_iUnion_apply_eq_iSup mono.directed_le m)
  rw [Measure.restrict_eq_self_of_ae_mem (mem_of_superset (r x).null fun z m => by simpa using all {z} isCompact_singleton (singleton_subset_iff.2 m))]

theorem corr_shift_self_pos (w : Zeros.Within U B) (p : 0 < B 1) (z) : 0 < corr B (Z.shift z B) z := by
  have := w.1
  simp only [corr, Flow.shift, mul_inv_cancel_right]
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) w.2.mul_left
    (fun x => mul_nonneg (w.exp.3 x) (w.3 x)) (by simp [p.ne'])

theorem tsupport_shift (z : Z) : tsupport (Z.shift z B) = (· * z⁻¹) ⁻¹' tsupport B := tsupport_comp_eq_preimage B (Homeomorph.mulRight z⁻¹)

variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}

theorem Good.len (g : Good c v) (lim : c.IsLimit v κ) (b : Zeros.Within U B) (q : Zeros.Within (tsupport B)ᶜ C) :
    c.crossLen B C v = ∫ z, corr B C z ∂κ := by
  have sw {B} (b : Zeros.Within (tsupport C)ᶜ B) := q.mono (subset_compl_comm.1 b.4)
  have comm {B} (b : Zeros.Within (tsupport C)ᶜ B) := crossLen_comm (c := c) (v := v) b.profile q.profile
  have co := q.1
  refine sub_eq_zero.1 (eq_zero_of_local (f := fun B => c.crossLen B C v - ∫ z, corr B C z ∂κ) (fun A B a b => ?_) (fun σ m ε p => ?_)
    (b.mono (subset_compl_comm.1 q.4)))
  · have i {B} (b : Zeros.Within (tsupport C)ᶜ B) := lim.radon.integrable (b.within_compl_one_corr_of_disjoint q (disjoint_left.2 b.4))
    have j {B} (b : Zeros.Within (tsupport C)ᶜ B) z : Integrable fun σ => Z.exp σ * B σ * C (σ * z) :=
      (b.exp.1.mul (by fun_prop)).integrable_of_hasCompactSupport b.exp.2.mul_right
    have e z : corr (A + B) C z = corr A C z + corr B C z := by simpa only [corr, Pi.add_apply, mul_add, add_mul] using integral_add (j a z) (j b z)
    simp only [comm (a.add b), g.add q.isOpen a b, comm a, comm b, e, integral_add (i a) (i b)]; ring
  have ts (B : Z → ℝ) : tsupport (fun z => B (σ * z)) = _ := tsupport_comp_eq_preimage B (Homeomorph.mulLeft σ)
  let F z := Z.exp σ * C (σ * z)
  have f : Zeros.Within {1}ᶜ F := ⟨by fun_prop, (q.profile.pullback σ).3, (q.profile.pullback σ).1,
    tsupport_mul_subset_right.trans (by simpa [ts] using m)⟩
  obtain ⟨Q, w, one⟩ := exists_larger f
  have nQ := integral_nonneg (μ := κ) w.3; have nF := integral_nonneg (μ := κ) f.3
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p ((∫ z, Q z ∂κ) + (∫ z, F z ∂κ) + 2)
  have sub : tsupport (fun z => max (F z - η) 0) ⊆ {z | η ≤ F z} := closure_minimal (fun z m => by simp at m; exact m.le) (isClosed_le (by fun_prop) f.1)
  have sub' := sub.trans fun z m => subset_tsupport F (p.trans_le m).ne'
  have lo : Zeros.Within {1}ᶜ fun z => max (F z - η) 0 := ⟨by fun_prop, f.2.mono' ((subset_tsupport _).trans sub'), fun _ => le_max_right .., sub'.trans f.4⟩
  obtain ⟨A, a, pos, h⟩ := exists_squeeze c σ q lo (f.add (w.smul p.le)) (fun y m => max_lt (sub_lt_self _ p) (p.trans_le (sub m))) fun y m => by
    have := one (σ⁻¹ * y) (closure_mono (fun z => mul_ne_zero (Z.exp_pos σ).ne') ((ts C).ge (by simpa)))
    simp [F, this, p]
  obtain ⟨δ, p', near⟩ := lim.radon.abs_integral_crossCorrelation_sub_le isOpen_compl_singleton f p
  have t : Tendsto (σ⁻¹ * ·) (𝓝 σ) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨_, (a.2.continuousAt.eventually (lt_mem_nhds (half_lt_self pos))).and <| (t.eventually_mem (ball_mem_nhds 1 p')).and
    (((Z.continuous_exp.tendsto 1).comp t).eventually_mem (closedBall_mem_nhds _ (lt_min p one_pos))), fun B b s => ?_⟩
  have α : Zeros.Within _ fun z => B (σ * z) := ⟨b.1.comp (by fun_prop), b.2.comp_homeomorph (.mulLeft σ), fun z => b.3 (σ * z), (ts B).subset.trans (preimage_mono s)⟩
  have e z : corr (fun z => B (σ * z)) F z = corr B C z := by
    rw [corr, corr, ← integral_mul_left_eq_self (fun x => Z.exp x * B x * C (x * z)) σ]; congr 1; ext; simp [F, mul_assoc]; ring
  replace near := near _ (α.mono fun z m => by simpa using (α.4 m).2.1)
  have mean := α.mean (a := 1) (ε := min η 1) Z.continuous_exp fun z m => by simpa [Real.dist_eq] using m.2.2
  simp only [mul_comm (B _), Zeros.mass, integral_mul_left_eq_self, e, Zeros.comass] at mean near
  obtain ⟨x, le⟩ := b.isOpen.3
  obtain ⟨r, n, lt⟩ := exists_pos_mul_lt (half_pos pos) x
  have b' := b.smul n.le
  obtain ⟨h₁, h₂⟩ := h _ b'.profile (fun z => by
    by_cases m : z ∈ tsupport B
    · exact (mul_le_mul_of_nonneg_left (le ⟨z, rfl⟩) n.le).trans (by linarith [(s m).1])
    · simpa [image_eq_zero_of_notMem_tsupport m] using a.nonneg z) v κ lim
  replace h₁ := h₁.le_crossLen b'.profile q.profile h₂
  replace h₂ := crossLen_le b'.profile q.profile (integral_nonneg (f.add (w.smul p.le)).3) h₂
  have sum {P} (k : Zeros.Within {1}ᶜ P) : ∫ z, (P + η • Q) z ∂κ = ∫ z, P z ∂κ + η * ∫ z, Q z ∂κ :=
    (integral_add (lim.radon.integrable k) (lim.radon.integrable (w.smul p.le))).trans (congrArg _ (integral_const_mul ..))
  have h₃ := integral_mono (lim.radon.integrable f) (lim.radon.integrable (lo.add (w.smul p.le))) fun z => by
    by_cases m : z ∈ tsupport F
    · simp [one z m, ← sub_le_iff_le_add]
    · exact (image_eq_zero_of_notMem_tsupport m).trans_le ((lo.add (w.smul p.le)).3 z)
  rw [comm b', g.smul q.isOpen b n.le, ← comm b, mass_smul, mul_left_comm, mul_le_mul_iff_right₀ n] at h₁ h₂
  rw [sum f] at h₂; rw [sum lo] at h₃
  have nB := mass_nonneg b.profile
  have m₁ := abs_le.1 (mean.trans (mul_le_mul_of_nonneg_left (min_le_left ..) nB))
  have m₂ := abs_le.1 (mean.trans (mul_le_mul_of_nonneg_left (min_le_right ..) nB))
  rw [abs_le] at near ⊢; unfold mass at *
  constructor <;> linarith [near.1, near.2, mul_le_mul_of_nonneg_left h₃ nB, mul_le_mul_of_nonneg_left small.le nB,
    mul_le_mul_of_nonneg_left m₁.1 nF, mul_le_mul_of_nonneg_left m₁.2 nF, mul_le_mul_of_nonneg_left m₂.2 p.le]

theorem crossTail_of_apart (b : IsOpenProfile B) (q : IsOpenProfile C) (h : ∀ x y, 0 < B x → 0 < C y → x⁻¹ * y ∉ c.stab v) :
    c.crossTail B C v 0 = 0 := by
  obtain ⟨f, x, hf⟩ := exists_inner c.square b; obtain ⟨g, y, hg⟩ := exists_inner c.square q
  refine le_antisymm (le_of_tendsto' (x.crossTail y v 0) fun n => ?_) (crossTail_nonneg x.2 y.2)
  replace h s (m : s ∈ tsupport (f n)) s' (m' : s' ∈ tsupport (g n)) :=
    h s s' (((x.1 n).1 s).trans_lt ((hf n).2.3 s m)) (((y.1 n).1 s').trans_lt ((hg n).2.3 s' m'))
  have p (i : Bool) : IsProfile (cond i (f n) (g n)) := i.rec (y.1 n) (x.1 n)
  have t := c.tendsto_corank_val v (fun i => (p i).3) (fun i => c.pureOn_graph (p i) (subset_tsupport _)) (by
    rintro (_ | _) (_ | _) ne s m s' m' k
    exacts [ne rfl, h s' m' s m (by simpa using inv_mem k), h s m s' m' k, ne rfl])
  refine ge_of_tendsto (sub_self (G := ℝ) _ ▸ t.const_sub _) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass (f n ⊔ g n))).mono fun k l => ?_)
  have e := (excess_val_le_excessAt _ _ v 0).trans (excAt_curve (c := c) (k := k) .zero (x.1 n) (y.1 n) (by simpa) v 0).le
  rw [zero_add, zero_add, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, c.rk_K (y.1 n), mass] at e
  rw [Fintype.sum_bool, c.mass_graph (p _), c.mass_graph (p _), Fibres.corank, Nat.card_fin,
    show Lin.Sub.inter _ = val v (c.K k (g n)) ⊓ val v (c.K k (f n)) by ext; simp [Curve.K]]
  dsimp only [cond]; linarith [le_max_left (k - ∫ σ, g n σ) 0]

theorem ae_excAt_val {ι : Type} [Finite ι] {K : (Z → ℝ) → L.Sub ι} (h : TopologicalSpace.IsSeparable (K '' {B | IsProfile B})) :
    ∀ᵐ v, ∀ B C, IsProfile B → IsProfile C → excessAtDepth (K B) (K C) v 0 = exc (val v (K B)) (val v (K C)) := by
  obtain ⟨s, n, sub⟩ := h.prod h
  filter_upwards [(ae_ball_iff n).2 fun x _ => ae_excAt_zero x.1 x.2] with v h B C b q
  have cl := isClosed_eq (continuous_excAt (ι := ι) continuous_fst continuous_snd v 0)
    (continuous_excess₃ ((val v).continuous.comp' continuous_fst) ((val v).continuous.comp' continuous_snd))
  have := cl.closure_subset_iff.2 h (@sub (K B, K C) ⟨⟨B, b, rfl⟩, C, q, rfl⟩)
  simpa only [mem_ofPred_eq] using this

theorem Good.support (g : Good c v) (lim : c.IsLimit v κ) {F : Factor c.square}
    (h : ∀ B C, IsProfile B → IsProfile C → excessAtDepth (F.K B) (F.K C) v 0 = exc (val v (F.K B)) (val v (F.K C))) (ne : z ≠ 1) :
    z ∈ κ.support ↔ z ∈ c.stab v := by
  have key {U} (m : U ∈ 𝓝 z) : ∃ B, IsOpenProfile B ∧ 0 < mass B ∧ mass B ≤ F.width / 2 ∧ Zeros.Within U (corr B (Z.shift z B)) ∧
      0 < corr B (Z.shift z B) z ∧ (∀ x ∈ tsupport B, ∀ y ∈ tsupport (Z.shift z B), x⁻¹ * y ∈ U) ∧
      (c.crossTail B (Z.shift z B) v 0 = 0 ↔ corr B (Z.shift z B) =ᵐ[κ] 0) := by
    obtain ⟨V, n, s⟩ := mem_prod_self_iff.1 (nhds_prod_eq (X := Z) (Y := Z) ▸ Continuous.tendsto' (f := fun x : Z × Z => x.1⁻¹ * (x.2 * z)) (by fun_prop) (1, 1) z (by simp)
      (inter_mem m (compl_singleton_mem_nhds ne)))
    obtain ⟨B, ⟨b, f, p⟩, d, l⟩ := ((thin_within (c := c) n).and <| (c.square.eventually_diagonal one_pos).and (c.square.eventually_mass_le (half_pos F.width_pos))).exists
    replace s x (m : x ∈ tsupport B) y (m' : y ∈ tsupport (Z.shift z B)) : x⁻¹ * y ∈ U ∧ x⁻¹ * y ≠ 1 := by
      simpa using s (mk_mem_prod (b.4 m) (b.4 ((tsupport_shift z).le m')))
    have q : Zeros.Within (tsupport B)ᶜ (Z.shift z B) := ⟨b.1.comp (by fun_prop), (f.1.shift z).4, (f.1.shift z).1, fun x m m' => (s x m' x m).2 (by simp)⟩
    have w := b.within_compl_one_corr_of_disjoint q (disjoint_right.2 q.4)
    refine ⟨B, f.1, p, l, w.mono ((b.corr q).4.trans (mul_subset_iff.2 fun x m y m' => by simpa using (s _ m y m').1)), corr_shift_self_pos b d.pos z, (s · · · · |>.1), ?_⟩
    rw [← integral_eq_zero_iff_of_nonneg w.3 (lim.radon.integrable w), ← g.len lim b q]
    refine ⟨fun h => by simp [crossLen_eq b.profile q.profile h, crossTo], fun e => le_antisymm (le_of_not_gt fun pos => ?_) (crossTail_nonneg b.profile q.profile)⟩
    obtain ⟨a, lt, pos⟩ := exists_gt_crossTail b.profile q.profile pos
    obtain ⟨x, k⟩ := lim.bounded (b.mono (subset_univ _)) q
    have anti := antitone_crossTail (c := c) (v := v) b.profile q.profile
    rw [crossLen_eq b.profile q.profile (crossTail_of_le b.profile q.profile k (le_max_right a x))] at e
    exact e.not_gt ((setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => crossTail_nonneg b.profile q.profile) anti.intervalIntegrable.1).2
      (lt_of_lt_of_le (by simpa) (measure_mono (s := Ioc 0 a) fun y m => ⟨(pos.trans_le (anti m.2)).ne', m.1, le_max_of_le_left m.2⟩)))
  rw [Measure.mem_support_iff_forall]
  refine ⟨fun k => by_contra fun n => ?_, fun m U u => pos_iff_ne_zero.2 fun null => ?_⟩
  · obtain ⟨B, b, -, -, w, p, s, e⟩ := key ((c.isClosed_stab v).compl_mem_nhds n)
    exact (k _ (w.1.isOpen_support.mem_nhds p.ne')).ne' (e.1 (crossTail_of_apart b (b.shift z) fun x y p q =>
      s x (subset_tsupport _ p.ne') y (subset_tsupport _ q.ne')))
  · obtain ⟨B, b, p, l, w, -, -, e⟩ := key u
    replace b := b.profile
    have := excAt_kernel F b (b.shift z) (by linarith [mass_sup_add_inf b (b.shift z), mass_nonneg (b.inf (b.shift z)), mass_shift (φ := B) z]) v 0
    rw [e.2 (measure_mono_null ((subset_tsupport _).trans w.4) null), h _ _ (b.shift z) b, ← F.tr_K b,
      show val v (c.square.tr z (F.K B)) = _ from c.mem_stab.1 m _ (F.alg_K B)] at this
    simp [p.ne] at this

theorem Good.inv (g : Good c v) (lim : c.IsLimit v κ) : κ.map (·⁻¹) = κ.withDensity fun z => .ofReal (Z.exp z)⁻¹ := by
  have r := lim.radon; have := r.sfinite
  suffices (κ.withDensity fun z => .ofReal (Z.exp z)⁻¹).inv = κ from (congrArg Measure.inv this.symm).trans (Measure.inv_inv _)
  refine c.square.energy.measure_ext (radon_of ?_ fun K k s => ?_) r fun B C b q d => ((Homeomorph.inv Z).measurableEmbedding.integral_map _).trans ?_
  · rw [Measure.inv_apply]; exact withDensity_absolutelyContinuous _ _ (by simpa using r.null)
  · rw [Measure.inv_apply, withDensity_apply']
    exact setLIntegral_lt_top_of_isCompact (r.finite k.inv (by simpa using s)).ne k.inv
      (continuous_real_toNNReal.comp (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne'))
  have e z : corr B C z⁻¹ = Z.exp z * corr C B z := by
    rw [corr, corr, ← integral_mul_right_eq_self _ z, ← integral_const_mul]; congr 1; ext σ; simp; ring
  rw [← g.len lim b.self (q.within d.subset_compl_left), crossLen_comm b.self.profile q.self.profile, g.len lim q.self (b.within d.subset_compl_right),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [e, (Z.exp_pos _).le, (Z.exp_pos _).ne']

variable (c)

theorem exists_local : ∃ κ : L.Place → Measure Z, Measurable κ ∧ (∀ v, RadonOn {1}ᶜ (κ v)) ∧ ∀ᵐ v, c.IsLocal v (κ v) := by
  have : ∀ᵐ v, ∃ κ, c.IsLocal v κ := by
    filter_upwards [ae_good c, ae_excAt_val (c.factor 1).isSeparable_K] with v g h
    refine g.exists_limit.imp fun κ lim => ⟨lim, g.len lim, g.support lim h, g.inv lim, fun b p o l => ?_⟩
    obtain ⟨B₁, t, l, h⟩ := Inside.vanishes ⟨o, ⟨b.2, b.1, b.3⟩, ⟨p.2, p.1, p.3⟩, l⟩ (p.4 · rfl)
    rw [← setIntegral_tsupport]
    exact (h v κ lim).mono t.self.profile o.profile b.profile o.profile (Within.le ⟨b.profile, b.1, l⟩ t.self.isOpen) le_rfl
  obtain ⟨s, a, m, h⟩ := this.exists_measurable_mem
  choose! κ h using h
  have r v : RadonOn {1}ᶜ (s.indicator κ v) := by
    by_cases m : v ∈ s
    exacts [by simpa [m] using (h v m).radon, radon_of (by simp [m]) (by simp [m])]
  obtain ⟨α, p, t⟩ := exists_thin_seq c
  refine ⟨_, measurable_of_integral r fun P w => measurable_of_tendsto_metrizable
    (fun n => ((measurable_crossLen (c := c) (p n) w.profile).div_const (mass (α n))).indicator m) (tendsto_pi_nhds.2 fun v => ?_), r,
    mem_of_superset a fun v m => by simpa [m] using h v m⟩
  by_cases m : v ∈ s
  exacts [by simpa [m, Function.comp_def] using ((h v m).tendsto w).comp t, by simp [m]]

theorem κ_spec : Measurable c.κ ∧ (∀ v, RadonOn {1}ᶜ (c.κ v)) ∧ ∀ᵐ v, c.IsLocal v (c.κ v) := Classical.epsilon_spec (exists_local c)

theorem total_apply (m : MeasurableSet U) : c.κTotal U = ∫⁻ v, c.κ v U := Measure.bind_apply m (κ_spec c).1.aemeasurable

variable {c} in
theorem integral_total (i : Integrable P c.κTotal) :
    (∀ᵐ v, Integrable P (c.κ v)) ∧ (Integrable fun v => ∫ z, P z ∂c.κ v) ∧ ∫ z, P z ∂c.κTotal = ∫ v, ∫ z, P z ∂c.κ v := by
  obtain ⟨k, e⟩ : ∃ k : ProbabilityTheory.Kernel L.Place Z, c.κ = k := ⟨⟨c.κ, (κ_spec c).1⟩, (ProbabilityTheory.Kernel.coe_mk ..).symm⟩
  rw [Curve.κTotal, e, Measure.comp_eq_comp_const_apply] at i ⊢
  exact ⟨i.ae_of_comp, i.integral_comp, ProbabilityTheory.Kernel.integral_comp i⟩

theorem crosses_total : c.square.energy.Crosses c.κTotal := by
  obtain ⟨κ, k⟩ := exists_crosses c.square
  have key {B C} (b : c.square.energy.Tame B) (q : c.square.energy.Tame C) (d : Disjoint (tsupport B) (tsupport C)) :
      Integrable (corr B C) c.κTotal ∧ ∫ z, corr B C z ∂c.κTotal = ∫ z, corr B C z ∂κ := by
    have w := b.self.within_compl_one_corr_of_disjoint q.self d
    have e : c.crossLen B C =ᵐ[volume] fun v => ∫ z, corr B C z ∂c.κ v :=
      (κ_spec c).2.2.mono fun v h => h.len (b.within (subset_univ _)) (q.within d.subset_compl_left)
    obtain ⟨i, h⟩ := integral_crossLen (c := c) b.1 q.1 d
    have i : Integrable (corr B C) c.κTotal := ⟨w.1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall w.3)).2 <| by
      rw [Curve.κTotal, Measure.lintegral_bind (κ_spec c).1.aemeasurable w.1.measurable.ennreal_ofReal.aemeasurable]
      simpa only [ofReal_integral_eq_lintegral_ofReal (((κ_spec c).2.1 _).integrable w) (.of_forall w.3)] using (i.congr e).lintegral_lt_top⟩
    exact ⟨i, by rw [(integral_total i).2.2, ← integral_congr_ae e, h]; exact k.len .zero b q d⟩
  refine c.square.energy.measure_ext (radon_of ?_ fun K co s => ?_) k.radon (fun B C b q d => (key b q d).2) ▸ k
  · simp [total_apply, show ∀ v, c.κ v {1} = 0 from fun v => by simpa using ((κ_spec c).2.1 v).null]
  obtain ⟨C, q, s, one⟩ := c.square.energy.exists_one_le co isOpen_compl_singleton s
  obtain ⟨δ, p, near⟩ := q.self.abs_crossCorrelation_sub_le one_half_pos
  obtain ⟨B, ⟨b, f, m⟩, d⟩ := ((thin_within (c := c) (inter_mem (ball_mem_nhds 1 p) ((isClosed_tsupport C).compl_mem_nhds (s · rfl)))).and
    (c.square.eventually_diagonal one_pos)).exists
  refine (measure_mono fun z i => ?_).trans_lt ((key ⟨f, b.1⟩ q (disjoint_left.2 fun _ m => (b.4 m).2)).1.measure_ge_lt_top (half_pos m))
  have := (abs_le.1 (near B (b.mono fun _ m => (b.4 m).1) z)).1
  rw [show Zeros.comass B = mass B from d.comass] at this
  exact show _ ≤ corr B C z by nlinarith [one z i]

end GaussianFoundations.Crossings
