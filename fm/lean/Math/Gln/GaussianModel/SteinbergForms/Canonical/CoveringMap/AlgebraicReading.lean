import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChowWeights
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Forms

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub HodgeMetricFramesVote
open SteinbergRankThree (Bop)
open Divisor (std ample_std)

theorem Tends.image_le {I ι κ : Type} [Countable I] [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
    {V : ValuedProd 𝒰 K M} {a : ∀ i, (K i).Map ι κ} {b} (h : Tends V a b) (X : ∀ i, (K i).Sub ι) : b.image (V.lim X) ≤ V.lim fun i => (a i).image (X i) := by
  have top : b.graph ⊔ (V.lim X).comap .fst = ⊤ := top_unique fun x _ => mem_sup.2
    ⟨Sum.elim (x ∘ .inl) (b (x ∘ .inl)), b.rel_graph.2 rfl, Sum.elim 0 (x ∘ .inr - b (x ∘ .inl)), by simp, by ext (_ | _) <;> simp⟩
  rw [← h.lim, ← V.lim_comap_fst] at top
  have : (V.lim fun i => (a i).graph ⊓ (X i).comap .fst) = V.lim (a · |>.graph) ⊓ V.lim fun i => (X i).comap .fst :=
    (congrArg _ (ultralimit_inf ..)).trans (Reduction.Valuation.map_inf_of_sup V.point.toSpec top)
  simpa only [Lin.Map.image, relImage, inf_comm (Lin.Sub.comap _ _), this, h.lim, V.lim_comap_fst] using V.map_lim_le (fun i => (a i).graph ⊓ (X i).comap .fst) .snd

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {ε : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {A : Y.Pt → K.Sub Unit} {D E : Divisor n} {a : Y.Pt → Bop K}

theorem Frames.List.Spanned.exists_single (h : Y.gauss.Spanned D ε A) (p : 0 < ε) : ∃ a ∈ Y.forms D, (Y.gauss.mean fun y => dist (Bop.val (a y)).range (A y)) ≤ 2 * ε := by
  obtain ⟨κ, _, g, m, l⟩ := h
  obtain ⟨c, k⟩ := Y.gauss.exists_column (a := g) (b := (0 : Matrix Unit Unit _)) (fun _ _ => ⟨_, m ..⟩) (fun _ _ => zero_mem _) p
  have e (y) : Bop.val ((∑ j, g () j * fun _ => c j () : Y.Pt → Bop K) y) = Bop.toMap (g.map (· y) * c) := by ext; simp [Bop.toMap, Matrix.mul_apply]
  have z (y : Y.Pt) : (Bop.toMap ((0 : Matrix Unit Unit (Y.Pt → Bop K)).map (· y))).range = ⊥ := bot_unique (Lin.Map.image_le_iff.2 fun _ _ => by simp [Bop.toMap, funext_iff])
  simp only [z, excess_bot₂, min_eq_right (rk_le_one _)] at k
  refine ⟨∑ j, g () j * fun _ => c j (), sum_mem fun _ _ => Y.mul_mem' (m ..) (Y.const_mem _), le_trans (b := Y.gauss.mean fun y =>
    rk (Bop.toMap (g.map (· y))).range - rk (Bop.toMap (g.map (· y) * c)).range + dist (Bop.toMap (g.map (· y))).range (A y)) ?_ ?_⟩
  · gcongr with y
    refine (dist_triangle ..).trans (add_le_add ?_ le_rfl)
    rw [e, dist_of_le]; rw [Bop.toMap_mul]; exact (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top)
  · simp only [Weight.map_add, Weight.map_sub]; linarith

theorem Fibre.exists_saturated (m : a ∈ Y.forms D) (ample : E.Ample) (p : 0 < ε) : ∃ c ∈ Y.forms E, Y.gauss.Integral (D + E) (a * c) ∧
    ∀ θ ≥ 0, θ * (E.volume * (Y.gauss.rank a - ε)) ≤ (D + E).volume * Y.gauss.depth (D + E) θ (a * c) := by
  wlog o : Off Y.sites a generalizing a with H
  · obtain ⟨g, o⟩ := Y.exists_off Y.countable m
    obtain ⟨c, k, i, l⟩ := H (Y.perm_mem g m) o
    have e : a * g⁻¹ • c = g⁻¹ • (g • a * c) := by simp [smul_mul']
    exact ⟨_, Y.perm_mem g⁻¹ k, e ▸ i.perm _, by rw [e]; simpa only [Y.gauss.depth_perm, Y.gauss.rank_perm] using l⟩
  have acts : Y.Acts E (D + E) a := .of_mem m o
  obtain ⟨t, l⟩ := (((continuous_rk.tendsto _).comp (tendsto_lead_red ((Y.act E (D + E) a).act (Y.gauss.lattice E)))).eventually_const_le
    (u := rk (Y.frame E) * (Y.gauss.rank a - ε)) (by
      rw [span_act, Y.gauss.span_lattice, Spec.rk_eq]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_self _ p) (Y.rk_frame_pos ample)) ((Y.gauss.le_rk_act acts).trans (rk_mono acts.image_frame.ge)))).exists
  obtain ⟨X, eq⟩ := FilledFibreForms.exists_act_ball (M := Y.gauss.lattice E ⊓ (Y.act E (D + E) a).submodulePreimage (ball t)) (inf_le_left.trans_within (Y.gauss.bounded E))
  obtain ⟨s, form, k⟩ := Y.gauss.exists_forms (J := Unit) (A := Unit) (fun _ => X) (fun _ => eq.trans_le inf_le_left) fun _ _ => acts.acts_power_mul (-t)
  have e : ((Y.act E (D + E) (pw (-t) * a)).comp X).act (ball 0) = twist (-t) ((Y.act E (D + E) a).act (Y.gauss.lattice E) ⊓ ball t) := by
    rw [act_comp, acts.act_power_mul, act_comp, act_scalarMap, eq]; exact congrArg _ (Lin.Map.image_inf_preimage ..)
  have le : twist (-t) ((Y.act E (D + E) a).act (Y.gauss.lattice E) ⊓ ball t) ≤ Y.gauss.lattice _ := by
    grw [acts.act_le_sub, Y.gauss_lattice]; simp [lat, inf_comm]
  replace k := k ()
  simp only [Fintype.sum_unique, e] at k
  rw [power_comm₂, mul_assoc] at k
  refine ⟨pw (-t) * s default, Y.mul_mem' (Y.const_mem _) (form _).1.mem, (k.1 0 (by rwa [twist_zero])).integral, fun θ q => le_of_mul_le_mul_left ?_ Y.unit_pos⟩
  have x := mul_rk_lead_le ((Y.act E (D + E) a).act (Y.gauss.lattice E)) (le_add_of_nonneg_right (a := t) q)
  rw [← len_twist (-t) .., add_sub_cancel_left] at x
  have y := ((mul_le_mul_of_nonneg_left l q).trans x).trans ((len_mono_right _ (by simp [Y.gauss_lattice, twist_lat]) (le.trans_within ⟨_, le_rfl⟩)).trans (k.2.2 θ le))
  simp only [Y.rk_frame] at y; linear_combination y

def slack (θ : ℝ) (a : Bop K) (X : K.Sub Unit) : ℝ := dist (Bop.val a).range X + (a.rank - lenIn 0 θ a / θ)

omit [SteinbergRankThree.Datum] in
theorem slack_mem {θ} (p : 0 < θ) (a : Bop K) (X) : slack θ a X ∈ Set.Icc (dist (Bop.val a).range X) 2 := by
  have : lenIn 0 θ a / θ ≤ a.rank := (div_le_iff₀' p).2 (by simpa [Bop.lattice, Lin.Map.range, abs_of_pos p] using! FilledFibreForms.len_inf_ball_le a.lattice 0 θ)
  have : 0 ≤ lenIn 0 θ a / θ := div_nonneg (len_nonneg ..) p.le
  unfold slack; constructor <;> linarith [show dist (Bop.val a).range X ≤ 1 by simpa using dist_le_card (Bop.val a).range X, show a.rank ≤ 1 from rk_le_one _]

omit [SteinbergRankThree.Datum] in
theorem abs_slack_le {θ} (p : 0 < θ) (a : Bop K) (X) : |slack θ a X| ≤ 2 := (abs_of_nonneg (dist_nonneg.trans (slack_mem p a X).1)).trans_le (slack_mem p a X).2

variable (n) in
theorem exists_tight (w : ℝ) (p : 0 < ε) : ∃ u : ℝ, ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {A : _ → K.Sub Unit}, Y.gauss.Spanned (w • std n 1) ε A →
    ∃ s, Y.gauss.Integral (std n (u • 1)) s ∧ ∀ θ > 0, (Y.gauss.mean fun y => slack θ (s y) (A y)) ≤ 4 * ε := by
  obtain ⟨t, pos, big, wide⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop (-w)).and
    (((ample_std.tendsto_volume (w • std n 1)).inv₀ one_ne_zero).eventually (Icc_mem_nhds (a := 1 - ε) (b := 2) (by simpa) (by simp))))).exists
  have vol := ((ample_std (n := n)).smul (t := w + t) (by linarith)).volume_pos
  rw [← add_smul, inv_div, le_div_iff₀ vol, div_le_iff₀ vol] at wide
  refine ⟨w + t, fun {K _ _ Y A} h => ?_⟩
  obtain ⟨a, m, near⟩ := h.exists_single p
  obtain ⟨c, -, int, long⟩ := Fibre.exists_saturated m (ample_std.smul pos) (half_pos p)
  rw [← add_smul] at int long
  refine ⟨a * c, by rwa [map_smul], fun θ q => le_trans (b := Y.gauss.mean fun y => dist (Bop.val (a y)).range (A y) + (a y).rank - lenIn 0 θ ((a * c) y) / θ)
    (Weight.mono_ae _ (.of_forall fun y => ?_) ⟨2, fun _ => abs_slack_le q ..⟩) ?_⟩
  · have := dist_of_le (a := (Bop.val ((a * c) y)).range) (b := (Bop.val (a y)).range) (by
      rw [Pi.mul_apply, map_mul]; exact (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top))
    simp only [slack, Bop.rank]; linarith [dist_triangle (Bop.val ((a * c) y)).range (Bop.val (a y)).range (A y)]
  have l := long _ q.le
  have : Y.gauss.rank a - 2 * ε ≤ Y.gauss.length 0 θ (a * c) / θ := by
    simp only [Frames.List.depth, map_smul, Y.height_standard, smul_zero, neg_zero, sub_zero] at l
    have := Y.gauss.rank_nonneg a
    refine (le_div_iff₀ q).2 (le_of_mul_le_mul_left ?_ vol)
    linear_combination l + θ * (Y.gauss.rank a * wide.1 + ε / 2 * wide.2 + ε * ((w + t) • std n 1).volume * Y.gauss.rank_le_one a)
  have e : (Y.gauss.mean fun y => lenIn 0 θ ((a * c) y) / θ) = Y.gauss.length 0 θ (a * c) / θ := by simp [Frames.List.length]
  rw [Weight.map_sub, Weight.map_add]; unfold Frames.List.rank at this; linarith
end

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Canonical.Sequence n V} (L : 𝒴.Limit)

theorem _root_.SteinbergForms.Canonical.Sequence.Limit.mean_le {f : ∀ i, (𝒴.Y i).Pt → ℝ} {g : L.Pt → ℝ} {C} (b : ∀ i y, |f i y| ≤ C)
    (h : ∀ᶠ x in L.gauss.mean.ae, ∀ r, Tendsto (fun i => f i (L.pt x i)) 𝒰 (𝓝 r) → g x ≤ r) (l : ∀ᶠ i in 𝒰, (𝒴.Y i).gauss.mean (f i) ≤ ε)
    (bdd : Bdd g := by fun_prop) : L.gauss.mean g ≤ ε := by
  have t (x : ∀ i, _) := tendsto_ultrafilterLimitMean_of_le (𝒰 := 𝒰) (.of_forall fun i => b i (x i))
  have k (x : ∀ i, _) := le_of_tendsto' (t x).abs fun i => b ..
  refine le_trans ?_ (le_of_tendsto (Weight.tendsto_ultralimit₃ _ t ⟨C, k⟩) l)
  rw [← L.mean_eq]
  exact Weight.mono_ae _ (h.mono fun _ h => h _ (t _)) bdd ⟨C, fun _ => k _⟩

variable {A : ∀ i, (𝒴.Y i).Pt → (K i).Sub Unit} {s : 𝒴.Fun} {w : Fin 2 → ℝ} {U : Set Site}

theorem regular_of_integral (h : ∀ i, (𝒴.Y i).gauss.Integral (std n w) (s i)) : 𝒴.Regular (std n w) 0 s :=
  ⟨⟨fun _ => _, fun i => ⟨le_rfl, (h i).mem⟩, tendsto_const_nhds⟩, fun i => (h i).vanishes.ae.mono fun _ l => by simpa [Fibre.height_standard, Bop.deep_iff] using l⟩

theorem mean_dist_le {f : L.Pt → Bop V.K} (goes : ∀ᶠ x in L.large, Canonical.Goes V (fun i => s i (L.pt x i)) (f x))
    (l : ∀ i, ((𝒴.Y i).gauss.mean fun y => slack (M i) (s i y) (A i y)) ≤ ε) : (L.gauss.mean fun x => dist (Bop.val (f x)).range (V.lim fun i => A i (L.pt x i))) ≤ ε := by
  have := 𝒴.countable
  refine L.mean_le (fun i _ => abs_slack_le (𝒴.scaled.pos i) ..) ((goes.filter_mono L.gauss.ae_le).mono fun x g r t => ?_) (.of_forall l)
  have le : (Bop.val (f x)).range ≤ V.lim fun i => (Bop.val (s i (L.pt x i))).range := by simpa using g.image_le fun _ => ⊤
  have d := t.sub ((V.tendsto_rk fun i => (Bop.val (s i (L.pt x i))).range).sub (Canonical.Goes.tendsto 𝒴.scaled g 0 1))
  simp only [slack, Bop.rank, zero_mul, one_mul, add_sub_cancel_right] at d
  have := le_of_forall_gt_imp_ge_of_dense fun _ l => V.dist_lim_le (d.eventually_le_const l)
  linarith [dist_triangle (Bop.val (f x)).range (V.lim fun i => (Bop.val (s i (L.pt x i))).range) (V.lim fun i => A i (L.pt x i)), dist_of_le le,
    show lenIn 0 1 (f x) ≤ rk (Bop.val (f x)).range by simpa [Bop.lattice, Lin.Map.range] using! FilledFibreForms.len_inf_ball_le (f x).lattice 0 1]

theorem Spanning.exists_tight (h : Spanning 𝒴.Y A) (p : 0 < ε) :
    ∃ (w : _) (s : 𝒴.Fun), ∀ i, (𝒴.Y i).gauss.Integral (std n w) (s i) ∧ ((𝒴.Y i).gauss.mean fun y => slack (M i) (s i y) (A i y)) ≤ ε := by
  obtain ⟨w, h⟩ := h (ε / 4) (by positivity)
  obtain ⟨u, k⟩ := Filling.exists_tight (ε := ε / 4) n w (by positivity)
  choose s a b using fun i => k (h i)
  exact ⟨_, s, fun i => ⟨a i, by linarith [b i _ (𝒴.scaled.pos i)]⟩⟩

theorem Spanning.approx (h : Spanning 𝒴.Y A) : Approx L.toFibre {L.gauss.mean} fun x => V.lim fun i => A i (L.pt x i) := .of_near (fun ε p => by
  obtain ⟨w, s, k⟩ := h.exists_tight p
  obtain ⟨f, form, -, goes⟩ := L.exists_form (S := ∅) (regular_of_integral (k · |>.1)) fun _ _ => by rw [Set.compl_empty]; exact on_univ _
  exact ⟨_, .val form, by simpa using mean_dist_le L goes (k · |>.2)⟩) le_rfl

open Cover.Lengths

theorem Spanning.reads_term (h : Spanning 𝒴.Y A) (u : U.Countable) (d : Disjoint L.sites U) (o : ∀ i y, On U (A i y)) (i) : Reads (𝒴.Y i) (A i) (value _ (A i)) :=
  (Approx.of_spanned fun ε p => (h ε p).elim fun _ k => ⟨_, k i⟩).reads u (Set.disjoint_iUnion_left.1 (L.sites_eq ▸ d) i) (o i)

theorem Spanning.reads (h : Spanning 𝒴.Y A) (u : U.Countable) (d : Disjoint L.sites U) (o : ∀ i y, On U (A i y)) :
    Reads L.toFibre (fun x => V.lim fun i => A i (L.pt x i)) (V.lim fun i => value _ (A i)) := .of_near fun ε p => by
  have := 𝒴.countable
  have r := h.reads_term L u d o
  have range {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {a D} (m : a ∈ Y.forms D) (o : Off Y.sites a) := (SteinbergForms.Sections.reads_form ⟨⟨_, m⟩, o⟩ .top).1
  obtain ⟨w, s, k, off⟩ : ∃ (w : _) (s : 𝒴.Fun), (∀ i, (𝒴.Y i).gauss.Integral (std n w) (s i) ∧
      ((𝒴.Y i).gauss.mean fun y => slack (M i) (s i y) (A i y)) ≤ ε / 4) ∧ ∀ i, Off L.sites (s i) := by
    obtain ⟨w, s, k⟩ := h.exists_tight (ε := ε / 4) (by positivity)
    choose g fix off using fun i => (𝒴.Y i).exists_fixing (a := fun _ : Unit => s i) (fun _ => ⟨_, (k i).1.mem⟩) u L.countable d.symm
    refine ⟨w, fun i => g i • s i, fun i => ⟨(k i).1.perm _, le_of_eq_of_le (congrArg _ (funext fun y => ?_)) (k i).2⟩, (off · ())⟩
    rw [slack, slack, ← (perm (g i)).dist_eq (Bop.val (s i y)).range]
    simp [-Emb.dist_eq, Bop.val_perm, On.fixed (o i y) (fix i), Lin.Map.range, HodgeMetricFramesVote.rank_smul]
  have reg := regular_of_integral (k · |>.1)
  obtain ⟨f, form, of, goes⟩ := L.exists_form reg off
  have near := mean_dist_le L goes (k · |>.2)
  have small : exc (Bop.val (L.gauss.value f)).range (V.lim fun i => value _ (A i)) ≤ ε / 4 :=
    (excess_mono₃ (by simpa using (L.goes_value reg off form of goes).image_le fun _ => ⊤) le_rfl).trans (V.excess_lim_le₂ (.of_forall fun i =>
      ((range (k i).1.mem ((off i).mono (L.sites_eq ▸ Set.subset_iUnion_of_subset i le_rfl))).excess_eq_gauss_mean (r i)).trans_le ((Weight.mono_ae _ (.of_forall fun _ =>
        (excess_le_dist₂ ..).trans (slack_mem (𝒴.scaled.pos i) ..).1) (by fun_prop) ⟨2, fun _ => abs_slack_le (𝒴.scaled.pos i) ..⟩).trans (k i).2)))
  have rank : (L.gauss.mean fun x => rk (V.lim fun i => A i (L.pt x i))) = rk (V.lim fun i => value _ (A i)) := congr($L.mean_eq _).trans
    (tendsto_nhds_unique (Weight.tendsto_ultralimit₃ (f := fun i y => rk (A i y)) _ fun x => V.tendsto_rk fun i => A i (x i)) ((V.tendsto_rk _).congr (r · |>.rk_eq)))
  have lim := (h.approx L).reads u d fun _ => V.on_lim (.of_forall fun _ => o ..)
  refine ⟨_, _, range form of, ?_⟩
  have := (range form of).dist_eq lim
  linarith [dist_eq_two_mul_excess (Bop.val (L.gauss.value f)).range (V.lim fun i => value _ (A i)), lim.rk_eq,
    (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl ((excess_le_dist₂ ..).trans_eq ((dist_comm ..).trans this)))]

end SteinbergForms.Filling
