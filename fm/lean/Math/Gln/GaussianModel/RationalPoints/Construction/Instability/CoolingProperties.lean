import Gln.GaussianModel.RationalPoints.Construction.Instability.CoolingExistence

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open MeasureTheory Set Filter Topology
open GaussianFoundations.Flag hiding Chain
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {C : α → Prop} {d f : α → ℝ} {a b x y : α} {F F' G G' : Flag α} {l h l' h' u v : ℝ}

theorem monotone_of_sub_le {θ n : ℝ → ℝ} (k : ∀ u v, u ≤ v → θ u - θ v ≤ (v - u) * (n u - n v)) : Monotone θ := fun u v l => by
  refine sub_nonpos.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat ((v - u) * (n u - n v))) ((eventually_gt_atTop 0).mono fun N p => ?_))
  obtain ⟨δ, q, rfl⟩ : ∃ δ ≥ 0, v = u + N * δ := ⟨(v - u) / N, div_nonneg (sub_nonneg.2 l) N.cast_nonneg, by field_simp; ring⟩
  have H (i : ℕ) : θ u - θ (u + i * δ) ≤ δ * (n u - n (u + i * δ)) := by
    induction i with
    | zero => simp
    | succ i ih => push_cast; linarith [k (u + i * δ) (u + (i + 1) * δ) (by linarith)]
  exact (H N).trans_eq (by field_simp; ring)

theorem sub_le_integral {ψ n : ℝ → ℝ} (anti : Antitone n) (k : ∀ u v, u ≤ v → ψ u - ψ v ≤ v * (n u - n v)) (le : l ≤ h) :
    ψ l - ψ h ≤ l * n l - h * n h + ∫ u in l..h, n u := by
  have := monotone_of_sub_le (θ := fun u => ψ u - u * n u + ∫ t in l..u, n t) (n := n) (fun u v p => by
    have A := intervalIntegral.integral_interval_sub_left (μ := volume) (a := l) (b := v) (c := u) anti.intervalIntegrable anti.intervalIntegrable
    have B := intervalIntegral.integral_mono_on (μ := volume) p intervalIntegrable_const anti.intervalIntegrable fun t m => anti m.2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at B; linarith [k u v p]) le
  simp only [intervalIntegral.integral_same] at this; linarith

theorem integral_le_sub {ψ n : ℝ → ℝ} (anti : Antitone n) (k : ∀ u v, u ≤ v → u * (n u - n v) ≤ ψ u - ψ v) (le : l ≤ h) :
    l * n l - h * n h + ∫ u in l..h, n u ≤ ψ l - ψ h := by
  have := sub_le_integral (ψ := fun u => ψ (-u)) (n := fun u => -n (-u)) (fun _ _ p => neg_le_neg (anti (neg_le_neg p)))
    (fun u v p => by linarith [k _ _ (neg_le_neg p)]) (neg_le_neg le)
  simp at this; linarith

variable (d F) in
def HasDeg : Prop := Integrable fun u => d (F u) - if u ≤ 0 then d ⊤ else 0

theorem HasDeg.integrates (k : HasDeg d F) : Integrates (fun u => d (F u) - if u ≤ 0 then d ⊤ else 0) (flagDeg d F) := ⟨k, rfl⟩

theorem Levels.integrates (L : Levels F l h) (bot : d ⊥ = 0) (i : IntervalIntegrable (fun u => d (F u)) volume l h) :
    Integrates (fun u => d (F u) - if u ≤ 0 then d ⊤ else 0) (l * d ⊤ + ∫ u in l..h, d (F u)) := by
  refine ((integrates_step l (d ⊤)).add ⟨i.1.integrable_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc⟩).congr (fun u => ?_)
    (by rw [intervalIntegral.integral_of_le L.le])
  have p := L.eq_top (u := u)
  have q := L.eq_bot (u := u)
  simp only [indicator_apply, mem_Ioc]; grind

theorem HasDeg.intervalIntegrable (k : HasDeg d F) : IntervalIntegrable (fun u => d (F u)) volume l h := by
  have : IntervalIntegrable ((Iic 0).indicator fun _ => d ⊤) volume l h :=
    intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 intervalIntegrable_const).indicator measurableSet_Iic)
  simpa [indicator_apply] using (Integrable.intervalIntegrable k).add this

theorem HasDeg.flagDeg_eq (k : HasDeg d F) (L : Levels F l h) (bot : d ⊥ = 0) : flagDeg d F = l * d ⊤ + ∫ u in l..h, d (F u) :=
  (L.integrates bot k.intervalIntegrable).eq

theorem Levels.hasDeg (L : Levels F l h) (bot : d ⊥ = 0) (bdd : ∃ K K', ∀ u, d (F u) ∈ Icc K K')
    (closed : ∀ r, ∃ s, IsClosed s ∧ ∀ u, r ≤ d (F u) ↔ F u ∈ s) : HasDeg d F := by
  borelize α
  have m : Measurable F := measurable_of_countable_not_continuousAt <| (rk_strictMono.monotone.comp_antitone F.antitone).countable_not_continuousAt.mono
    fun u n (c : ContinuousAt (rk ∘ F) u) => n <| tendsto_iff_dist_tendsto_zero.2 <| (tendsto_iff_dist_tendsto_zero.1 c).congr fun v => by
      obtain p | p := le_total u v
      · rw [dist_comm, dist_of_le (F.antitone p)]; exact abs_of_nonneg (sub_nonneg.2 (rk_mono (F.antitone p)))
      · rw [dist_comm (F v), dist_of_le (F.antitone p)]; exact abs_of_nonneg (sub_nonneg.2 (rk_mono (F.antitone p)))
  have M : Measurable fun u => d (F u) := measurable_of_Ici fun r => let ⟨s, c, e⟩ := closed r; (m c.measurableSet).congr (Set.ext fun u => (e u).symm)
  obtain ⟨K, K', k⟩ := bdd
  exact (L.integrates bot ((intervalIntegrable_const (c := max |K| |K'|)).mono_fun' M.aestronglyMeasurable
    (.of_forall fun u => abs_le_max_abs_abs (k u).1 (k u).2))).1

theorem hasDeg_of_finite (k : F.IsFinite) (bot : d ⊥ = 0) : HasDeg d F := by
  obtain ⟨l, h, L⟩ := exists_levels k
  obtain ⟨K, K', e⟩ := bddBelow_bddAbove_iff_subset_Icc.1 ⟨(k.image d).bddBelow, (k.image d).bddAbove⟩
  exact L.hasDeg bot ⟨K, K', fun u => e ⟨_, ⟨u, rfl⟩, rfl⟩⟩ fun r => ⟨_, (k.inter_of_left {a | r ≤ d a}).isClosed, by simp⟩

theorem integrates_norm_sq (F : Flag α) : Integrates (fun u => u * (rk (F u) - if u ≤ 0 then rk (⊤ : α) else 0)) (‖F‖ ^ 2 / 2) := by
  refine (integrates_swap (P := F.law) (f := fun _ => 1) (X := (· ^ 2 / 2)) (k := fun ω t => (if t ≤ ω then t else 0) - if t ≤ 0 then t else 0)
    ((Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)).sub
      (.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))) measurable_const (fun _ _ => by split_ifs <;> linarith)
    (fun ω => by simpa using integrates_interval continuous_id' ω) (by simpa using F.integrable_sq.div_const 2)).congr (fun u => ?_)
    (by simp [F.norm_sq, integral_div])
  simp only [one_mul]
  change ∫ ω, ((Ici u).indicator (fun _ => u) ω - _) ∂F.law = _
  rw [integral_sub ((integrable_const _).indicator measurableSet_Ici) (integrable_const _), integral_indicator_const _ measurableSet_Ici]
  split_ifs <;> simp <;> ring

theorem Chain.flagDeg_le (c : Chain C) (deg : IsDegree C d) (m : F.In C) : .ofReal (2 * flagDeg d F - ‖F‖ ^ 2) ≤ c.heat d := by
  by_cases k : HasDeg d F; swap
  · rw [ENNReal.ofReal_of_nonpos (by simp [flagDeg, integral_undef k])]; exact bot_le
  refine le_trans ?_ (Chain.chainSecondMoment_mono (c := .single deg.isLat) deg (range_subset_iff.2 fun j => ?_))
  · simpa [Chain.heat] using le_pieceMeanSquareSlope (C := C) (d := d) (a := ⊥) (b := ⊤) (v := 2 * flagDeg d F - ‖F‖ ^ 2)
      ((k.integrates.sub (integrates_norm_sq F)).congr (fun _ => rfl) (by ring))
      fun u => le_gain (m u) bot_le le_top (by split_ifs <;> simp only [tilt, deg.bot, rk_bot] <;> linarith)
  · simp only [Chain.single_step]; split_ifs; exacts [⟨_, c.bot⟩, ⟨_, c.top⟩]

def excess (F G : Flag α) (u : ℝ) : ℝ := ∫ p, max (p.1 - p.2 - u) 0 ∂joint F G

theorem integrates_excess (F G : Flag α) (u) : Integrates (fun t => exc (F.shift (-u) t) (G t)) (excess F G u) := by
  simpa [excess] using integrates_excess_shift F G u

theorem excess_eq (F G : Flag α) (u) : excess F G u = (F.shift (-u) ⊔ G).mean - G.mean :=
  (integrates_excess F G u).unique (integrates_rk_sub ..) fun _ => rfl

theorem ofReal_d2_sq (F G : Flag α) : .ofReal (d2 F G ^ 2) = 2 * ∫⁻ u in Ioi 0, .ofReal (excess F G u) + .ofReal (excess G F u) := by
  obtain ⟨i, e⟩ := integral_sq_eq (by fun_prop) (memLp_sub F G)
  have p (f : ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ)) : 0 ≤ ∫ p, max (f p) 0 ∂μ := integral_nonneg fun _ => le_max_right ..
  rw [d2_sq_eq_integral, e, ENNReal.ofReal_mul zero_le_two, ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => add_nonneg (p ..) (p ..))]
  simp [excess, integral_swap F G, ENNReal.ofReal_add (p ..) (p ..)]

theorem meanOn_shift (F : Flag α) (u x) : (F.shift u).meanOn x = F.meanOn x + u * rk x := by simp only [← pair_ind, pair_shift_left, mean_ind]

theorem meanOn_sub_le_excess (F G : Flag α) (p : a ≤ x) (q : x ≤ y) (r : y ≤ b) (u) :
    F.meanOn y - F.meanOn x - (G.meanOn y - G.meanOn x) - u * (rk y - rk x) ≤ excess (F.map (induce a b)) (G.map (induce a b)) u := by
  have := RankLattice.isModular (α := α)
  have ab := p.trans (q.trans r)
  have A Y {z} (s : a ≤ z) (t : z ≤ b) : rk ((Y ⊓ b ⊔ a) ⊓ z) = rk (Y ⊓ z) + rk a - rk (Y ⊓ a) := by
    rw [sup_comm, sup_inf_assoc_of_le _ s, inf_assoc, inf_eq_right.2 t, show Y ⊓ a = a ⊓ (Y ⊓ z) by order]; linarith [rk_sup_add_inf a (Y ⊓ z)]
  have H Y Z : rk (Y ⊓ y) - rk (Y ⊓ x) - (rk (Z ⊓ y) - rk (Z ⊓ x)) ≤ exc (induce a b Y) (induce a b Z) := by
    simp only [excess_eq_rank_sub_rank_inf₂, Between.rk_def, Between.val_inf, val_induce, inf_eq_left.2 ab]
    have s := inf_le_left (a := Y ⊓ b ⊔ a) (b := Z ⊓ b ⊔ a)
    have := rectangle s (le_top (a := y))
    simp only [inf_top_eq] at this
    linarith [rectangle (inf_le_right (a := Y ⊓ b ⊔ a) (b := Z ⊓ b ⊔ a)) q, rk_mono (inf_le_inf_right x s), A Y p (q.trans r), A Z p (q.trans r),
      A Y (p.trans q) r, A Z (p.trans q) r]
  refine le_trans (by simp only [meanOn_shift]; linarith) (((((F.shift (-u)).integrates_meanOn y).sub ((F.shift (-u)).integrates_meanOn x)).sub
    ((G.integrates_meanOn y).sub (G.integrates_meanOn x))).le (integrates_excess ..) fun t => ?_)
  simp only [shift_apply, map_apply]; linarith [H (F (t - -u)) (G t)]

namespace IsMaximisingFlag
variable (k : IsMaximisingFlag C d F G)
include k

theorem bddBelow (deg : IsDegree C d) (L : Levels F l h) (L' : Levels G l' h') : ∃ K, ∀ u, K ≤ d (G u) := by
  refine ⟨min (d ⊤) (-(|l' - h| * rk (⊤ : α))), fun u => ?_⟩
  obtain p | p := le_total u l'
  · simp [L'.eq_top p]
  have A := k.le u deg.isLat.bot
  have B := (L.meanOn_sub (bot_le (a := G u))).2
  simp only [weighted, deg.bot, meanOn_bot, rk_bot] at A B
  exact min_le_of_right_le (by nlinarith [rk_nonneg (G u), rk_le_top (G u), abs_nonneg (l' - h), neg_abs_le (l' - h)])

variable [CompleteSpace α] (deg : IsBoundedMixtureDegree C d) (L : Levels F l h)
include deg L

theorem hasDeg : HasDeg d G := by
  obtain ⟨l', h', L'⟩ := deg.levels L k
  obtain ⟨K, p⟩ := k.bddBelow deg.toIsDegree L L'
  obtain ⟨K', q⟩ := deg.bdd
  exact L'.hasDeg deg.bot ⟨K, K', fun u => ⟨p u, q _ (k.mem u)⟩⟩ fun r => ⟨_, deg.closed r, fun u => (and_iff_right (k.mem u)).symm⟩

theorem maximises (m : G'.In C) (i : HasDeg d G') : 2 * flagDeg d G' - d2 G' F ^ 2 ≤ 2 * flagDeg d G - d2 G F ^ 2 := by
  have := ((i.integrates.add (integrates_pair F G')).sub (integrates_norm_sq G')).le
    (((k.hasDeg deg L).integrates.add (integrates_pair F G)).sub (integrates_norm_sq G)) fun u => by
      have := k.le u (m u); simp only [weighted] at this; linarith
  simp only [d2_comm _ F, d2_sq]; linarith

theorem weighted_le (m : C x) : weighted d F x ≤ G.meanOn x := by
  obtain ⟨l', h', L'⟩ := deg.levels L k
  have w := deg.toIsClosedDegree.weighted F
  have anti : Antitone fun u => rk (G u ⊓ x) := fun _ _ p => rk_mono (inf_le_inf_right _ (G.antitone p))
  have I := (L'.integrates (d := fun y => rk (y ⊓ x)) (by simp) anti.intervalIntegrable).eq
  have := sub_le_integral (ψ := fun u => weighted d F (G u ⊓ x)) anti (fun u v p => by
    have n := deg.isLat.inf (k.mem u) m
    have A := (w.tilt v).super (k.mem v) n
    rw [← inf_assoc, inf_eq_left.2 (G.antitone p)] at A
    simp only [tilt] at A; linarith [k.le v (deg.isLat.sup (k.mem v) n)]) L'.le
  simp only [L'.top, L'.bot, top_inf_eq, bot_inf_eq, w.bot, rk_bot] at this I
  rw [meanOn, I]; linarith

theorem weighted_step (t) : weighted d F (G t) = G.meanOn (G t) := by
  refine (k.weighted_le deg L (k.mem t)).antisymm ?_
  obtain ⟨l', h', L'⟩ := deg.levels L k
  have anti : Antitone fun u => rk (G u ⊓ G t) := fun _ _ p => rk_mono (inf_le_inf_right _ (G.antitone p))
  have I := (L'.integrates (d := fun y => rk (y ⊓ G t)) (by simp) anti.intervalIntegrable).eq
  have := integral_le_sub (ψ := fun u => weighted d F (G u ⊓ G t)) anti (fun u v p => by
    have := anti p
    simp only [← G.antitone.map_sup] at this ⊢
    nlinarith [k.le (u ⊔ t) (k.mem (v ⊔ t)), le_max_left u t]) L'.le
  simp only [L'.top, L'.bot, top_inf_eq, bot_inf_eq, (deg.toIsClosedDegree.weighted F).bot, rk_bot] at this I
  rw [meanOn, I]; linarith

theorem mean_eq : G.mean = d ⊤ + F.mean := by
  obtain ⟨l', h', L'⟩ := deg.levels L k
  simpa [L'.top, weighted] using (k.weighted_step deg L l').symm

theorem excess_le (k' : IsMaximisingFlag C d F' G') (L' : Levels F' l' h') (u) : excess G G' u ≤ excess F F' u := by
  have M : Levels (F.shift (-u) ⊔ F') l' (max (h - u) h') := ⟨le_max_of_le_right L'.le, by simp [L'.top],
    by rw [Flag.sup_apply, shift_apply, L'.eq_bot (le_max_right ..), L.eq_bot (by linarith [le_max_left (h - u) h']), sup_idem]⟩
  have g := deg.isCooling M
  have := mean_mono (sup_le ((k.shift (-u)).mono g deg.toIsDegree le_sup_left) (k'.mono g deg.toIsDegree le_sup_right))
  simp only [excess_eq]; linarith [g.mean_eq deg M, k'.mean_eq deg L']

theorem d2_le (k' : IsMaximisingFlag C d F' G') (L' : Levels F' l' h') : d2 G G' ≤ d2 F F' := by
  rw [← sq_le_sq₀ (by simp) (by simp), ← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), ofReal_d2_sq, ofReal_d2_sq]
  gcongr with u
  exacts [k.excess_le deg L k' L' u, k'.excess_le deg L' k L u]

theorem secondMoment_le_dist_sq (c : Chain C) (steps : range c ⊆ range G) : c.heat d ≤ .ofReal (d2 G F ^ 2) := by
  grw [← c.isChain.grades.d2_sq_le G F, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_le_sum fun j _ => ?_
  have e j : d (c j) + F.meanOn (c j) = G.meanOn (c j) := by obtain ⟨t, e⟩ := steps ⟨j, rfl⟩; exact e ▸ k.weighted_step deg L t
  have N := (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage measurableSet_Iic
    (monotone_below (C := C) (d := d) (a := c j) (b := c (j + 1))).measurable (s := Iic (0 : ℝ))
  rw [show Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 by ext; simp, ← restrict_Ioi_eq_restrict_Ici] at N
  rw [one_mul, ofReal_d2_sq, pieceMeanSquareSlope, ← N, ← lintegral_add_left antitone_above.measurable]
  gcongr with u <;> refine iSup₂_le fun x m => ENNReal.ofReal_le_ofReal ?_ <;> have : d x + F.meanOn x ≤ _ := k.weighted_le deg L m.1
  exacts [by linarith [e j, meanOn_sub_le_excess G F le_rfl m.2.1 m.2.2 u], by linarith [e (j + 1), meanOn_sub_le_excess F G m.2.1 m.2.2 le_rfl u]]

end IsMaximisingFlag
end GaussianFoundations.Points.Construction.SlopeInstability
