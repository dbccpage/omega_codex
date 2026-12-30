import Gln.GaussianModel.Foundations.Motives.Ramps.Limit
import Gln.GaussianModel.Foundations.Motives.Averages.Definition
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry

noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag Sheaf MeasureTheory Set Places Filter Topology
open scoped Pointwise
variable {L : Lin} [World L] {S : Set Site} {y z w : L.SubspaceFlag} {T : Finset ℝ} {a b c c' r t N : ℝ} {X : L.Sub Unit} {V U : L.Div}

structure Fits (T : Finset ℝ) (b : ℝ) (y : L.SubspaceFlag) : Prop where
  pos : 0 < b
  bound : ∀ τ ∈ T, τ ∈ Icc (-b) b
  lawSupportedInSet : y.LawSupportedIn T
  bdl (t : ℝ) : Bdl (y t)

theorem exists_fits {A : Set L.SubspaceFlag} (f : A.Finite) (h : ∀ y ∈ A, y.Simple) : ∃ T b, ∀ y ∈ A, Fits T b y := by
  obtain ⟨T, t⟩ := ((f.eventually_all (l := atTop) (p := fun y (T : Finset ℝ) => y.LawSupportedIn T)).2 fun y m =>
    eventually_atTop.2 ((h y m).scores.imp fun _ s _ l => s.mono l)).exists
  obtain ⟨b, p, l⟩ := T.finite_toSet.isBounded.exists_pos_norm_le
  exact ⟨T, b, fun y m => ⟨p, fun τ k => abs_le.1 (l τ k), t y m, (h y m).bdl⟩⟩

theorem Fits.bounded (h : Fits T b y) : y.LawSupportedIn (Icc (-b) b) := h.lawSupportedInSet.mono h.bound

theorem Fits.add (h : Fits T b y) (k : Fits T b z) : Fits (T + T) (b + b) (y + z) := by
  refine ⟨add_pos h.pos k.pos, Finset.forall_mem_image₂.2 fun s a t c => ?_, ?_, (Simple.add ⟨⟨T, h.lawSupportedInSet⟩, h.bdl⟩ ⟨⟨T, k.lawSupportedInSet⟩, k.bdl⟩).bdl⟩
  · have := h.bound s a; have := h.bound t c; grind
  · rw [LawSupportedIn, law_add, ae_map_iff (by fun_prop) (by exact (T + T).measurableSet)]
    filter_upwards [ae_fst y z h.lawSupportedInSet, ae_snd y z k.lawSupportedInSet] with x using Finset.add_mem_add

theorem Fits.cases (h : Fits T b y) (t) : y t = ⊥ ∨ ∃ τ ∈ T, t ≤ τ ∧ y t = y τ := by
  obtain e | n := (T.filter (t ≤ ·)).eq_empty_or_nonempty
  · exact .inl (lawSupportedIn_Iio_iff.1 (h.lawSupportedInSet.mono fun x m => not_le.1 (Finset.filter_eq_empty_iff.1 e m)))
  · obtain ⟨τ, m, l⟩ := Finset.exists_min_image _ id n
    simp only [Finset.mem_filter] at m l
    exact .inr ⟨τ, m.1, m.2, h.lawSupportedInSet.step_eq fun x k => ⟨fun i => l x ⟨k, i⟩, m.2.trans⟩⟩

theorem exists_simple_off (c : S.Countable) (h : y.In (On Sᶜ ·)) : ∃ z : ℕ → L.SubspaceFlag, (∀ n, (z n).Simple ∧ (z n).In (On Sᶜ ·)) ∧ Converges z atTop y := by
  obtain ⟨A, l, a, o⟩ := h.exists_countable
  have (n : ℕ) : ∃ z : L.SubspaceFlag, (z.Simple ∧ z.In (On Sᶜ ·)) ∧ d2 z y ≤ 1 / (n + 1) := by
    obtain ⟨z, s, d, -⟩ := exists_simple y n.one_div_pos_of_nat
    obtain ⟨B, b, i⟩ := exists_sites z
    obtain ⟨g, fix, new⟩ := exists_copy a (b.mono (sdiff_subset (t := A))) c disjoint_sdiff_right
    refine ⟨_, ⟨s.perm g, fun t => On.mono (On.copy (On.mono (i t) (by simp)) fix) (union_subset l new.subset_compl_left)⟩, ?_⟩
    rwa [← o.perm_eq fix, (Map.isEmb_ofEmb _).d2]
  choose z s d using this
  exact ⟨z, s, .of_le tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall d)⟩

theorem exists_simple_apart {A B : Set L.SubspaceFlag} (a : A.Countable) (b : B.Countable) (h : ∀ y ∈ A, y.In (On S ·)) (k : ∀ y ∈ B, y.In (On Sᶜ ·)) :
    ∃ (S : Set Site) (f g : L.SubspaceFlag → ℕ → L.SubspaceFlag), (∀ y ∈ A, (∀ n, (f y n).Simple ∧ (f y n).In (On S ·)) ∧ Converges (f y) atTop y) ∧
      ∀ y ∈ B, (∀ n, (g y n).Simple ∧ (g y n).In (On Sᶜ ·)) ∧ Converges (g y) atTop y := by
  choose! P l c o using fun y m => (k y m).exists_countable
  choose! f s t using fun y m => exists_simple_off (y := y) (b.biUnion c) fun t => On.mono (h y m t) (subset_compl_comm.1 (iUnion₂_subset l))
  choose! Q l' c' o' using fun y m n => (s y m n).2.exists_countable
  choose! g u using fun y m => exists_simple_off (y := y) (a.biUnion fun y m => countable_iUnion (c' y m)) fun t =>
    On.mono (o y m t) ((subset_biUnion_of_mem m).trans (subset_compl_comm.1 (iUnion₂_subset fun y m => iUnion_subset (l' y m))))
  exact ⟨_, f, g, fun y m => ⟨fun n => ⟨(s y m n).1, fun t => On.mono (o' y m n t) (subset_iUnion₂_of_subset y m (subset_iUnion _ n))⟩, t y m⟩, u⟩

variable [Sheaves L] {F G : L.Sheaf Unit}

theorem lies_rampSheaf (h : y.In (On S ·)) : Lies S (rampSheaf V T c y) := (Lies S).finsetSup fun τ _ => (Lies S).inf (lies_sheaf (h τ)) (lies_ideal _)

theorem ideal_smul_anti (h : 0 ≤ V) (l : c ≤ c') : ideal (c' • V) ≤ ideal (c • V) := ideal_anti fun i => mul_le_mul_of_nonneg_right l (h i)

theorem Fits.ideal_le (h : Fits T b y) (n : 0 ≤ V) (l : c + b ≤ c') : ideal (c' • V) ≤ rampSheaf V T c y := by
  have e := (lawSupportedIn_Icc_iff.1 h.bounded).1
  obtain k | ⟨τ, m, i, k⟩ := h.cases (-b)
  · simpa using congrArg rk (e.symm.trans k)
  · exact Finset.le_sup_of_le m (by rw [← k, e, sheaf_top, top_inf_eq]; exact ideal_smul_anti n (by linarith))

theorem inf_mul_inf_le {F' G' : L.Sheaf Unit} (f : Lies S F) (f' : Lies S F') (g : Lies Sᶜ G) (g' : Lies Sᶜ G') :
    (F ⊓ F') * (G ⊓ G') ≤ F * G ⊓ F' * G' :=
  le_inf ((Apart.mul_le_mul_left ⟨S, f, (Lies _).inf g g'⟩ inf_le_left).trans (Apart.mul_le_mul_right ⟨S, f, g⟩ inf_le_left))
    ((Apart.mul_le_mul_left ⟨S, f', (Lies _).inf g g'⟩ inf_le_right).trans (Apart.mul_le_mul_right ⟨S, f', g'⟩ inf_le_right))

theorem sup_mul_sup_le {α β : Type*} {s : Finset α} {t : Finset β} {F : α → L.Sheaf Unit} {G : β → L.Sheaf Unit} {H} (f : ∀ i, Lies S (F i))
    (g : ∀ j, Lies Sᶜ (G j)) (l : ∀ i ∈ s, ∀ j ∈ t, F i * G j ≤ H) : s.sup F * t.sup G ≤ H := by
  rw [Sheaf.mul_def, finsetSup_smul fun i _ => ⟨S, f i, (Lies _).finsetSup fun j _ => g j⟩]
  exact Finset.sup_le fun i m => by rw [smul_finsetSup fun j _ => ⟨S, f i, g j⟩]; exact Finset.sup_le (l i m)

theorem rampSheaf_mul_le (n : 0 ≤ V) (h : Fits T b y) (k : Fits T b w) (o : y.In (On S ·)) (o' : w.In (On Sᶜ ·)) (l : b ≤ c) (l' : b ≤ c') :
    rampSheaf V T c y * rampSheaf V T c' w ≤ rampSheaf V (T + T) (c + c') (y + w) := by
  refine sup_mul_sup_le (fun τ => (Lies S).inf (lies_sheaf (o τ)) (lies_ideal _)) (fun τ => (Lies _).inf (lies_sheaf (o' τ)) (lies_ideal _))
    fun σ s τ t => Finset.le_sup_of_le (Finset.add_mem_add s t) <|
      (inf_mul_inf_le (lies_sheaf (o σ)) (lies_ideal _) (lies_sheaf (o' τ)) (lies_ideal _)).trans (inf_le_inf ((Sheaf.mul_le_inf ..).trans ?_) ?_)
  · rw [← sheaf_inf (h.bdl σ) (k.bdl τ)]; exact sheaf_mono ((h.add k).bdl _) (inf_le_add y w le_rfl)
  · rw [← ideal_add (smul_div_nonneg (by linarith [(h.bound σ s).2]) n) (smul_div_nonneg (by linarith [(h.bound τ t).2]) n), ← add_smul, add_sub_add_comm]

variable [Places L] {v : L.Place}

theorem Fits.imAt_eq (h : Fits T b y) (o : HasOrder v V a) (q : 0 < a) (p : 0 < N) (l : b ≤ c) :
    imAt v N (rampSheaf V T c y) = rampFlag v N a y (c - N / (2 * a)) := by
  let Y t := T.sup fun τ => redAt v N (y τ) ⊓ base v N a (t - τ)
  have le (t) : Y t ≤ rampFlag v N a y t := Finset.sup_le fun τ _ => redAt_inf_base_le_ramp v t τ
  have ge (s t) : base v N a s ⊓ hat v N y t ≤ Y (s + t) := by
    obtain e | ⟨τ, m, i, e⟩ := h.cases t
    · simp [e]
    · exact Finset.le_sup_of_le m (by rw [inf_comm, ← e]; exact inf_le_inf_left _ (Flag.step_le _ (by linarith)))
  have tame : Tame Y := .of_bounded (a := -(N / (2 * a)) + -b) (b := N / (2 * a) + b) (fun s t l => Finset.sup_mono_fun fun _ _ => by gcongr)
    (top_le_iff.1 (le_trans (by simp [base_eq_top p q le_rfl, (lawSupportedIn_Icc_iff.1 h.bounded).1]) (ge ..)))
    (le_bot_iff.1 ((le _).trans (((ramp_between_base_shifts h.bounded).2 _).trans (by simp [base_eq_bot p q le_rfl]))))
  have cont : Continuous Y := by simp only [Y, base_apply p q]; exact .finset_sup_apply fun _ _ => continuous_const.inf ((continuous_twistAt p).comp (by fun_prop))
  refine Eq.trans ?_ ((le _).antisymm ((add_le_iff (w := ofSteps Y tame fun _ => tendsto_rk cont.continuousWithinAt)).2 ge _))
  rw [rampSheaf, imAt_finsetSup]
  refine Finset.sup_congr rfl fun τ m => ?_
  have := (o.regular q).imAt_inf_ideal p (o.smul (c := c - τ) (by linarith [(h.bound τ m).2])) (sheaf (y τ))
  simp only [Lin.Sub.pow_unit] at this
  rw [this, imAt_sheaf _ _ (h.bdl τ), base_apply p q]; congr 2; field_simp; ring

theorem sat_of_ideal_le (l : ideal U ≤ F) : sat F = ⊤ := top_le_iff.1 (by simpa using sat.mono l)

theorem tail_deep (o : HasOrder v U r) (l : ideal U ≤ F) (x : Bdl X) (k : r ≤ t) : tail (sheaf X ⊓ F) v t = 1 - rk X := by
  refine le_antisymm ((tail_anti (inf_le_inf_left _ l) v t).trans ?_) (le_trans (by simp [sheafCorank, x, sat_of_ideal_le l]) (corank_le_tail ..))
  simp [tail_inf (I := sheaf X) (I' := ideal U) ⟨univ, by simp⟩, o.tail_ideal (o.nonneg.trans k), k.not_gt, tail_sheaf, sheafCorank, x]

theorem lenTo_deep (o : HasOrder v U r) (q : 0 < r) (l : ideal U ≤ F) (x : Bdl X) (k : r ≤ N) :
    lenTo (sheaf X ⊓ F) v N = N * rk (imAt v N F ⊓ redAt v N X) := by
  rw [← (o.regular q).rk_imAt (q.trans_le k), (o.regular q).imAt_inf (q.trans_le k) o k _ (by simpa), imAt_sheaf _ _ x, inf_comm]

theorem locLen_deep (o : HasOrder v U r) (l : ideal U ≤ F) (x : Bdl X) : locLen (sheaf X ⊓ F) v = r * rk X - lenTo (sheaf X ⊓ F) v r := by
  have e : sheafCorank (sheaf X ⊓ F) = 1 - rk X := by simp [sheafCorank, x, sat_of_ideal_le l]
  rw [locLen, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 r) measurableSet_Ioi Ioc_subset_Ioi_self
    fun t m => by rw [tail_deep o l x (by grind), e, sub_self]]
  have := integral_sub (integrable_const (rk X)) (integrableOn_sub_tail (sheaf X ⊓ F) 1 v 0 r)
  simp only [e, lenTo]; convert this using 1
  · congr with t; ring
  · simp [o.nonneg]

theorem lenTo_mul (o : HasOrder v U r) (l : ideal U ≤ F) (l' : ideal U ≤ G) (x : Bdl X) (i : On S X) (f : Lies S F) (g : Lies Sᶜ G) (k : r + r ≤ N) :
    lenTo (sheaf X ⊓ F * G) v N = lenTo (sheaf X ⊓ F) v N - rk X * (N - lenTo G v N) := by
  have r0 := o.nonneg
  have rN : r ≤ N := by linarith
  have p := r0.trans rN
  have e : sheaf X ⊓ F * G = (sheaf X ⊓ F) * G := by
    rw [mul_comm, mul_comm _ G, inf_comm, inf_comm _ F]; exact (smul_inf_sheaf (Apart.symm ⟨S, f, g⟩) (Apart.symm ⟨S, lies_sheaf i, g⟩)).symm
  have big {t} (h : r ≤ t) : law (sheaf X ⊓ F) v (Ioi (.ofReal t)) = .ofReal (1 - rk X) := by rw [← tail_deep o l x h, tail, ofReal_measureReal]
  have a : ∀ᵐ t ∂law G v, t ≤ .ofReal r := by
    have := tail_deep o l' Bdl.top le_rfl
    simpa [ae_iff, tail, measureReal_eq_zero_iff, Ioi_def] using this
  have b := ae_eq_of_subset_of_measure_ge (Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal rN)) ((big le_rfl).trans (big rN).symm).le
    measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _)
  have c : ∀ᵐ s ∂law (sheaf X ⊓ F) v, ∫⁻ t, min (s + t) (.ofReal N) ∂law G v =
      min s (.ofReal N) + (Ioi (.ofReal r))ᶜ.indicator (fun _ => ∫⁻ t, min t (.ofReal N) ∂law G v) s := b.mono fun s e => by
    by_cases h : s ∈ Ioi (.ofReal r)
    · have : .ofReal N ≤ s := le_of_lt (e.mpr h)
      rw [indicator_of_notMem (not_not.2 h)]; simp [this, le_add_right this]
    · have h' : s ≤ .ofReal r := not_lt.1 h
      rw [indicator_of_mem (mem_compl h), min_eq_left (h'.trans (ENNReal.ofReal_le_ofReal rN))]
      refine (lintegral_congr_ae (g := fun t => s + min t (.ofReal N)) (a.mono fun t j => ?_)).trans (by simp [lintegral_add_left])
      dsimp only
      rw [min_eq_left (j.trans (ENNReal.ofReal_le_ofReal rN)), min_eq_left ((add_le_add h' j).trans (by rw [← ENNReal.ofReal_add r0 r0]; gcongr))]
  have n (H : L.Sheaf Unit) : 0 ≤ N - lenTo H v N := sub_nonneg.2 ((lenTo_mono le_top v le_rfl).trans (by simp [lenTo_top v p]))
  have := lintegral_min_law ((sheaf X ⊓ F) * G) v p
  rw [law_mul ⟨S, (Lies S).inf (lies_sheaf i) f, g⟩, Measure.lintegral_conv (by fun_prop), lintegral_congr_ae c, lintegral_add_left (by fun_prop),
    lintegral_indicator_const measurableSet_Ioi.compl, ← ofReal_measureReal, measureReal_compl measurableSet_Ioi, ← tail, tail_deep o l x le_rfl] at this
  simp only [lintegral_min_law _ v p, Nat.card_unique, Nat.cast_one, one_mul, probReal_univ, sub_sub_cancel] at this
  replace := congrArg ENNReal.toReal this
  rw [ENNReal.toReal_add (by simp) (by finiteness)] at this
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (n _), ENNReal.toReal_ofReal (rk_nonneg X)] at this
  rw [e]; linarith

theorem Fits.lenTo_eq (h : Fits T b y) (o : HasOrder v V a) (x : Bdl X) :
    lenTo (sheaf X ⊓ rampSheaf V T b y) v ((b + b) * a) = a * (b * rk X + response v a y (ind X)) := by
  obtain rfl | q := o.nonneg.eq_or_lt
  · simp
  have p := h.pos
  rw [lenTo_deep (o.smul (add_pos p p).le) (by positivity) (h.ideal_le o.effective le_rfl) x le_rfl, show (b + b) * a = 2 * a * b by ring,
    h.imAt_eq o q (by positivity) le_rfl, response_ind_eq_lenIn_ramp v q p h.bounded, lenIn, mul_div_cancel_left₀ _ (by positivity), sub_self]; ring

end GaussianFoundations.Motives.RampLaws
