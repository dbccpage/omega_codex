import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.CoverAveragesOneIndex
import Gln.Motives.AbelianVarieties.Shtukas.Average.Marking
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Means
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set
open scoped ENNReal
open Chart
open Average hiding simple_marks exists_simple_ae integrable_marks integral_le exists_sum simple_dil integral_scale avg_move avg_mono len_avg avg_shift avg_zero avg_anchor inCap_avg excess_hn_le call_avg calls_avg d1_avg dist_avg_sq dist_avg_le size_avg_le avg_oplus avg_dil le_pair_avg dist_avg_const inCap_dil simple_bound integral_bound height_avg integrable_local d1_avg_local dist_avg_scale marking_const marking_move marking_oplus marking_large marking_bound marking_nearly le_pairing_avg₂ marking_tame_avg marking_light_avg light_avg_const marking_same_avg mor_of_same marking_mor_avg marking_same_avg_local marking_mor_avg_local le_pairing_avg marking_state_avg marking_rk_avg_le marking_rk_avg_id
variable {W : HeightedPlaceSystem} {X : Colours W}

structure Marking {I : Index} {Ω : I → Type} (w : I → ColourProbabilityWeights X) (C : ∀ i, W.Place → W.Flag (Ω i)) : Prop where
  marks : ∀ᶠ i in I.𝒰, (w i).Marks (C i)
  tame (v : I → W.Place) : (∀ i, (w i).d (v i) ≠ 0) → I.Tame fun i => C i (v i)

section
variable {I : Index} {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {w : I → ColourProbabilityWeights X} {s : I → ℝ}
  {C : ∀ i, W.Place → W.Flag (Ω i)} {z z' : ∀ i, W.Flag (Ω i)}

theorem marking_const (h : I.Tame z) : Marking w fun i _ => z i := ⟨.of_forall fun _ => .const _, fun _ _ => h⟩

theorem marking_move (h : Marking w C) (e : ∀ i, Ω i ≃ Ω' i) : Marking w fun i v => W.move (e i) (C i v) :=
  ⟨h.marks.mono fun _ m => m.comp _, fun v d => tame_move (S := fun _ => W.toSystem) (h.tame v d) e⟩

theorem marking_oplus [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {C' : ∀ i, W.Place → W.Flag (Ω' i)} (h : Marking w C)
    (k : Marking w C') : Marking w fun i v => W.oplus (C i v) (C' i v) :=
  ⟨(h.marks.and k.marks).mono fun _ m => m.1.comp₂ m.2 _, fun v d => tame_oplus (S := fun _ => W.toSystem) (h.tame v d) (k.tame v d)⟩

theorem marking_large (h : Marking w C) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 →
    dist (C i v) (clip (C i v) (-(b * √(I.U i))) (b * √(I.U i))) ≤ ε * √(I.U i) := by
  let Q (b : ℝ) (i) (v : {v // (w i).d v ≠ 0}) := ∃ z, (z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i)))) ∧ dist (C i v) z ≤ ε / 2 * √(I.U i)
  have mono {b b' i v} (le : b ≤ b') (q : Q b i v) : Q b' i v := q.imp fun _ a => ⟨inCap_mono a.1 le, a.2⟩
  obtain ⟨k, e⟩ : ∃ k : ℕ, ∀ᶠ i in I.𝒰, ∀ v, Q k i v := by
    by_contra n
    simp only [not_exists, ← Ultrafilter.eventually_not, not_forall] at n
    have _ (i) : Nonempty {v // (w i).d v ≠ 0} := nonempty_subtype.2 (w i).exists_ne_zero
    obtain ⟨v, e⟩ := I.saturated (P := fun k i v => ¬ Q k i v) fun k => (I.skolem (n k)).imp fun v e j le =>
      e.mono fun i e q => e (mono (Nat.cast_le.2 le) q)
    obtain ⟨b, hb, t⟩ := h.tame _ (fun i => (v i).2) _ (half_pos hε)
    obtain ⟨i, t, e⟩ := (t.and (e ⌈b⌉₊)).exists
    exact e (mono (Nat.le_ceil b) ⟨_, inCap_clip' _ hb _, t⟩)
  filter_upwards [eventually_ge_atTop (k : ℝ)] with b le
  filter_upwards [e] with i e v d
  obtain ⟨z, c, d⟩ := mono le (e ⟨v, d⟩)
  exact (dist_clip_le_two_mul_dist _ c).trans (by linarith)

theorem marking_bound (h : Marking w C) : ∃ K > 0, ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 → ‖C i v‖ ≤ K * √(I.U i) := by
  obtain ⟨b, hb, e⟩ := ((eventually_gt_atTop 0).and (marking_large h one_pos)).exists
  refine ⟨1 + b, by positivity, e.mono fun i e v d => (size_triangle _ _).trans ((add_le_add (e v d)
    (size_le_of_cap (by positivity) (inCap_clip' _ hb _))).trans (add_mul _ _ _).ge)⟩

theorem marking_nearly (h : Marking w C) : ∀ᶠ v in I.nearly fun i => (w i).law, I.Tame fun i => C i (v i) := by
  filter_upwards [Index.nearly_of_ae (p := fun i v => (w i).d v ≠ 0) (.of_forall fun i => (w i).ae_ne_zero)] with v d ε hε
  obtain ⟨b, hb, e⟩ := ((eventually_gt_atTop 0).and (marking_large h hε)).exists
  exact ⟨b, hb, (e.and d).mono fun _ a => a.1 _ a.2⟩

theorem le_pairing_avg₂ (h : Marking w C) (hs : ∀ᶠ i in I.𝒰, 0 < s i) (t : I.Tame z) (t' : I.Tame z')
    (n : ∀ i, W.height (z i) = 0) (n' : ∀ i, W.height (z' i) = 0) {a : ℝ}
    (le : ∀ᶠ v in I.nearly fun i => (w i).law,
      a ≤ (W.generic I).pairing (fun i => C i (v i)) z + (W.generic I).pairing (fun i => C i (v i)) z')
    (ta : I.Tame fun i => (w i).avg (s i) (C i)) :
    a ≤ (W.generic I).pairing (fun i => (w i).avg (s i) (C i)) z + (W.generic I).pairing (fun i => (w i).avg (s i) (C i)) z' := by
  refine le_of_forall_lt_imp_le_of_dense fun b l => ge_of_tendsto ((tendsto_generic ta t).add (tendsto_generic ta t')) ?_
  obtain ⟨c, l, r⟩ := exists_between l
  obtain ⟨K, hK, k⟩ := marking_bound h
  obtain ⟨A, p⟩ := Index.Tame.normed (S := fun _ => W.toSystem) t
  obtain ⟨B, q⟩ := Index.Tame.normed (S := fun _ => W.toSystem) t'
  have := mean_le (μ := fun i => (w i).law) (f := fun i v => -(GaussianFoundations.Flag.pair (C i v) (z i) + GaussianFoundations.Flag.pair (C i v) (z' i))) (K := K * (A + B))
    I.U_pos ?_ ?_ (neg_lt_neg l)
  · filter_upwards [this, hs, h.marks] with i e hs m
    have x := integrable_marks (m.comp (GaussianFoundations.Flag.pair · (z i)))
    have y := integrable_marks (m.comp (GaussianFoundations.Flag.pair · (z' i)))
    have e := e (x.add y).neg
    rw [integral_neg, integral_add x y] at e
    rw [← add_div, le_div_iff₀ (I.U_pos i)]
    linarith [le_pair_avg hs m le_rfl ((n i).trans_le bot_le), le_pair_avg hs m le_rfl ((n' i).trans_le bot_le), zero_div (s i)]
  · filter_upwards [k, p, q] with i k p q
    filter_upwards [(w i).ae_ne_zero] with v d
    have f {z : W.Flag (Ω i)} {A : ℝ} (p : ‖z‖ ≤ A * √(I.U i)) : -(K * A * I.U i) ≤ GaussianFoundations.Flag.pair (C i v) z :=
      (abs_le.1 ((GaussianFoundations.Flag.abs_pair_le _ _).trans ((mul_le_mul (k v d) p (GaussianFoundations.Flag.norm_nonneg _) (by positivity)).trans
        (by rw [mul_mul_mul_comm, ← sq, I.sq_sqrt])))).1
    linarith [f p, f q]
  · filter_upwards [le, marking_nearly h] with v le tv
    filter_upwards [((tendsto_generic tv t).add (tendsto_generic tv t')).eventually_const_le (r.trans_le le)] with i e
    rw [← add_div, le_div_iff₀ (I.U_pos i)] at e
    linarith

end

theorem marking_tame_avg {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → ColourProbabilityWeights X} {s : I → ℝ} {C : ∀ i, W.Place → W.Flag (Ω i)} :
    Marking w C → I.Tame (fun i => (w i).avg (s i) (C i)) := fun h => tame_of_cap fun ε hε => by
  obtain ⟨b, hb, e⟩ := ((eventually_gt_atTop 0).and (marking_large h hε)).exists
  refine ⟨b, ?_⟩
  filter_upwards [e, h.marks] with i e m
  rcases le_or_gt (s i) 0 with hs | hs
  · exact ⟨0, inCap_mono (b := 0) (by simp [Set.mem_Icc]) hb.le, by rw [ColourProbabilityWeights.avg, dil_nonpos (inv_nonpos.2 hs), dist_self]; positivity⟩
  have m' := m.comp (clip · (-(b * √(I.U i))) (b * √(I.U i)))
  exact ⟨_, inCap_avg hs m' fun _ _ => inCap_clip' _ hb _, dist_avg_le hs m m' e⟩

theorem marking_light_avg {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → ColourProbabilityWeights X} {s : I → ℝ} {C : ∀ i, W.Place → W.Flag (Ω i)} :
    Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    W.Light (fun i => (w i).avg (s i) (C i)) fun i => s i * I.U i := fun h hs ε hε => by
  obtain ⟨b, hb, e⟩ := ((eventually_gt_atTop 0).and (marking_large h hε)).exists
  filter_upwards [e, h.marks, hs, (I.tendsto_sqrt.const_mul_atTop hε).eventually_ge_atTop (4 * b ^ 2)] with i e m hs l
  have m' := m.comp (clip · (-(b * √(I.U i))) (b * √(I.U i)))
  refine ⟨_, dist_avg_le hs m m' e, (height_avg hs m' fun _ _ => inCap_clip' _ hb _).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_pow, I.sq_sqrt]
  linarith [mul_le_mul_of_nonneg_left l (mul_pos hs (I.U_pos i)).le]

theorem light_avg_const {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → ColourProbabilityWeights X} {s : I → ℝ} {y : ∀ i, W.Flag (Ω i)} :
    W.Light y s → (∀ᶠ i in I.𝒰, 0 < s i) →
    (W.generic I).Same (fun i => (w i).avg (s i) fun _ => y i) y := fun h hs => same_generic.2 fun ε hε => by
  have p : 0 < (ε / 3) ^ 2 / 2 := by positivity
  filter_upwards [light_iff.1 h (ε / 3) (by positivity) _ p, hs] with i ⟨z, d, l⟩ hs
  rw [← ENNReal.ofReal_mul p.le] at l
  have a : dist ((w i).avg (s i) fun _ => z) z ≤ ε / 3 * √(I.U i) := by
    refine le_of_sq_le_sq ((dist_avg_const hs (by positivity) l).trans ?_) (by positivity)
    calc _ = (ε / 3) ^ 2 * √(I.U i) := by field_simp
      _ ≤ _ := by rw [mul_pow]; gcongr; nlinarith [I.one_le_sqrt i]
  have b := dist_avg_le (w := w i) hs (.const (y i)) (.const z) fun _ _ => d
  rw [dist_comm] at d
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add b a) d).trans (by linarith))

theorem marking_same_avg {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → ColourProbabilityWeights X} {s : I → ℝ} {C C' : ∀ i, W.Place → W.Flag (Ω i)} :
    Marking w C → Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).Same (fun i => C i (v i)) (fun i => C' i (v i))) →
    (W.generic I).Same (fun i => (w i).avg (s i) (C i)) (fun i => (w i).avg (s i) (C' i)) := fun h k hs e => same_generic.2 fun ε hε => by
  obtain ⟨A, hA, a⟩ := marking_bound h
  obtain ⟨B, hB, b⟩ := marking_bound k
  have := mean_small (μ := fun i => (w i).law) (fun i v => dist (C i v) (C' i v) ^ 2) (K := (A + B) ^ 2) I.U_pos ?_ ?_ (pow_pos hε 2)
  · filter_upwards [this, hs, h.marks, k.marks] with i e hs m m'
    exact le_of_sq_le_sq ((dist_avg_sq hs m m').trans (by rwa [mul_pow, I.sq_sqrt])) (by positivity)
  · filter_upwards [a, b] with i a b
    filter_upwards [(w i).ae_ne_zero] with v d
    rw [← I.sq_sqrt, ← mul_pow, add_mul]
    exact pow_le_pow_left₀ dist_nonneg ((dist_le_size_add _ _).trans (add_le_add (a v d) (b v d))) 2
  · filter_upwards [e] with v e δ hδ
    filter_upwards [same_generic.1 e _ (Real.sqrt_pos.2 hδ)] with i e
    simpa only [mul_pow, I.sq_sqrt, Real.sq_sqrt hδ.le] using pow_le_pow_left₀ dist_nonneg e 2

theorem mor_of_same {I : Index} {Y Y' : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    [∀ i, AddCommGroup (Y' i)] [∀ i, Finite (Y' i)] {w : I → ColourProbabilityWeights X} {s : I → ℝ} {C : ∀ i, W.Place → W.Flag (Y i)}
    {C' : ∀ i, W.Place → W.Flag (Y' i)} {f : ∀ i, Y i →+ Y' i} (h : Marking w C) (k : Marking w C')
    (e : (W.generic I).Same (fun i => (w i).avg (s i) fun v => W.move (shear (f i)) (W.oplus (C i v) (C' i v)))
      fun i => (w i).avg (s i) fun v => W.oplus (C i v) (C' i v)) :
    (W.generic I).Mor (fun i => (w i).avg (s i) (C i)) (fun i => (w i).avg (s i) (C' i)) f :=
  same_generic.2 fun ε hε => by
    filter_upwards [same_generic.1 e ε hε, h.marks, k.marks] with i e m m'
    rwa [avg_move _ (m.comp₂ m' W.oplus), avg_oplus m m'] at e

theorem marking_mor_avg {I : Index} {Y Y' : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y' i)] [∀ i, Finite (Y' i)]
    {w : I → ColourProbabilityWeights X} {s : I → ℝ} {C : ∀ i, W.Place → W.Flag (Y i)} {C' : ∀ i, W.Place → W.Flag (Y' i)} {f : ∀ i, Y i →+ Y' i} :
    Marking w C → Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).Mor (fun i => C i (v i)) (fun i => C' i (v i)) f) →
    (W.generic I).Mor (fun i => (w i).avg (s i) (C i)) (fun i => (w i).avg (s i) (C' i)) f := fun h k hs e =>
  mor_of_same h k (marking_same_avg (marking_move (marking_oplus h k) _) (marking_oplus h k) hs e)

theorem marking_same_avg_local {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → ColourProbabilityWeights X} {s : I → ℝ} {Δ : I → ℝ} {C C' : ∀ i, W.Place → W.Flag (Ω i)} :
    Marking w C → Marking w C' →
    (∀ᶠ i in I.𝒰, 0 < s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i) →
    (∀ᶠ ω in I.nearly fun i => (w i).law, (W.fibre I ω Δ).Same (fun i => C i (ω i)) (fun i => C' i (ω i))) →
    (W.generic I).Same (fun i => (w i).avg (s i) (C i)) (fun i => (w i).avg (s i) (C' i)) := fun h k hs e => same_generic.2 fun ε hε => by
  have p : 0 < ε / 5 := by positivity
  obtain ⟨b, hb, a, a'⟩ := ((eventually_gt_atTop 0).and ((marking_large h p).and (marking_large k p))).exists
  let c (i) (y : W.Flag (Ω i)) := clip y (-(b * √(I.U i))) (b * √(I.U i))
  let Δ' (i) := 2 * b / √(I.U i) * Δ i
  have q : 0 < (ε / 5) ^ 2 / (2 * b) / 100 := by positivity
  have := mean_small (μ := fun i => (w i).law) (fun i ω =>
    dist₁ ((W.red ω (Δ' i)).flag (c i (C i ω))) ((W.red ω (Δ' i)).flag (c i (C' i ω)))) (K := 2 * b) I.sqrt_pos ?_ ?_
    (div_pos (pow_pos q 2) hb)
  · filter_upwards [this, hs, h.marks, k.marks, a, a'] with i e ⟨hs, hΔ⟩ m m' a a'
    have z {C} (m : (w i).Marks C) : dist ((w i).avg (s i) fun v => c i (C v)) (c i ((w i).avg (s i) fun v => c i (C v))) ≤
        ε / 5 * √(I.U i) :=
      (dist_eq_zero.2 (FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc (inCap_avg hs (m.comp (c i)) fun _ _ => inCap_clip' _ hb _)).symm).trans_le (by positivity)
    have d := d1_avg_local (Δ := Δ' i) hs (mul_pos hb (I.sqrt_pos i)) (m.comp (c i)) (m'.comp (c i)) fun v _ =>
      ⟨inCap_clip' _ hb _, inCap_clip' _ hb _, le_trans (le_of_eq (by
        have := I.sqrt_pos i
        field_simp
        rw [I.sq_sqrt])) (mul_le_mul_of_nonneg_left (hΔ v) (a := 2 * b / √(I.U i)) (by positivity))⟩
    have d := dist_le_of_d1 hb p (z m) (z m') (d.trans (by linarith [sqrt_le_of_le hb (I.sqrt_pos i) q e]))
    exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add (dist_avg_le hs m (m.comp (c i)) a) d)
      ((dist_comm _ _).trans_le (dist_avg_le hs m' (m'.comp (c i)) a'))).trans (by linarith))
  · refine .of_forall fun i => .of_forall fun ω => ?_
    simp only [c, System.Hom.flag_truncate, mul_assoc]
    exact d1_le_of_cap (by positivity) (inCap_clip' _ hb _) (inCap_clip' _ hb _)
  · filter_upwards [e] with ω e δ hδ
    refine (sameAt_of_same (Δ' := Δ') e (fun c hc => ?_) δ hδ).mono fun i e => ?_
    · filter_upwards [hs, (I.tendsto_sqrt.const_div_atTop (2 * b)).eventually_le_const hc] with i ⟨hs, hΔ⟩ l
      exact mul_le_mul_of_nonneg_right l ((mul_nonneg (mul_nonneg hs.le ((w i).nonneg _)) (I.U_nonneg i)).trans (hΔ (ω i)))
    · simp only [c, System.Hom.flag_truncate]
      exact (distOne_clip_le _ _ _ _).trans ((d1_le _ _).trans (by simpa using e))

theorem marking_mor_avg_local {I : Index} {Y Y' : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y' i)] [∀ i, Finite (Y' i)]
    {w : I → ColourProbabilityWeights X} {s : I → ℝ} {Δ : I → ℝ} {C : ∀ i, W.Place → W.Flag (Y i)} {C' : ∀ i, W.Place → W.Flag (Y' i)} {f : ∀ i, Y i →+ Y' i} :
    Marking w C → Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i) →
    (∀ᶠ ω in I.nearly fun i => (w i).law, (W.fibre I ω Δ).Mor (fun i => C i (ω i)) (fun i => C' i (ω i)) f) →
    (W.generic I).Mor (fun i => (w i).avg (s i) (C i)) (fun i => (w i).avg (s i) (C' i)) f := fun h k hs e =>
  mor_of_same h k (marking_same_avg_local (marking_move (marking_oplus h k) _) (marking_oplus h k) hs e)

theorem le_pairing_avg {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {w : I → ColourProbabilityWeights X}
    {s : I → ℝ} {C : ∀ i, W.Place → W.Flag (Ω i)} {z : ∀ i, W.Flag (Ω i)} (h : Marking w C) (hs : ∀ᶠ i in I.𝒰, 0 < s i)
    (t : I.Tame z) (n : ∀ i, W.height (z i) = 0) {a : ℝ}
    (le : ∀ᶠ v in I.nearly fun i => (w i).law, a ≤ (W.generic I).pairing (fun i => C i (v i)) z) :
    a ≤ (W.generic I).pairing (fun i => (w i).avg (s i) (C i)) z := by
  simpa using le_pairing_avg₂ h hs t tame_zero n (fun _ => height_zero W) (a := a) (by simpa using le) (marking_tame_avg h)

theorem marking_state_avg {I : Index} {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {w : I → ColourProbabilityWeights X} {s : I → ℝ} {C : ∀ i, W.Place → W.Flag (Y i)} {b : ℝ} :
    Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) → 0 < b →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).State (fun i => C i (v i)) ∧
      (W.generic I).Mor (fun i => C i (v i)) (fun i => W.whole (Y i) (-b)) fun _ => .id _) → (W.generic I).State (fun i => (w i).avg (s i) (C i)) := fun h hs hb e => by
  obtain ⟨_, ⟨_, sm, -⟩, -⟩ := e.exists
  have t := tame_whole (S := fun _ => W.toSystem) sm
  refine ⟨inferInstance, sm, marking_tame_avg h, ?_, marking_mor_avg h h hs (e.mono fun _ e => e.1.self),
    (marking_mor_avg (marking_const tame_zero) h hs (e.mono fun _ e => e.1.zero)).congr
      (light_avg_const (light_of_neutral (.of_forall fun _ => height_zero W)) hs) (.refl _),
    ⟨b, hb, (marking_mor_avg h (marking_const (t (-b))) hs (e.mono fun _ e => e.2)).congr (.refl _)
      (light_avg_const (light_of_neutral (.of_forall fun _ => height_whole W _)) hs)⟩,
    (pairing_whole_le (W.generic I) (marking_tame_avg h) sm).antisymm (le_pairing_avg₂ h hs (t 1) (t (-1)) (fun _ => height_whole W _)
      (fun _ => height_whole W _) (e.mono fun _ e => e.1.cancel.ge) (marking_tame_avg h))⟩
  obtain ⟨K, -, k⟩ := marking_bound h
  refine (Index.tendsto_integral_of_nearly (μ := fun i => (w i).law) (f := fun i v => GaussianFoundations.Flag.mean (C i v) / √(I.U i)) (C := K)
    (h.marks.mono fun i m => (integrable_marks (m.comp (GaussianFoundations.Flag.mean · / √(I.U i)))).aemeasurable)
    (k.mono fun i k => (w i).ae_ne_zero.mono fun v d => ?_) (e.mono fun _ e => e.1.mean)).congr' ?_
  · rw [abs_div, abs_of_pos (I.sqrt_pos i), div_le_iff₀ (I.sqrt_pos i)]
    exact (abs_len_le _).trans (by simpa using k v d)
  · filter_upwards [hs, h.marks] with i hs m
    rw [integral_div, len_avg hs m]

theorem marking_rk_avg_le {I : Index} {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {Y' : I → Type} [∀ i, AddCommGroup (Y' i)] {w : I → ColourProbabilityWeights X} {s : I → ℝ} {C : ∀ i, W.Place → W.Flag (Y i)} {f : ∀ i, Y i →+ Y' i} {a : ℝ} :
    Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) → I.Sample Y → (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).rk (fun i => C i (v i)) f ≤ a) →
    (W.generic I).rk (fun i => (w i).avg (s i) (C i)) f ≤ a := fun h hs sm e =>
  neg_le.1 (le_pairing_avg h hs (tame_quot (S := fun _ => W.toSystem) sm _) (fun _ => height_quot W _) (e.mono fun _ => neg_le.1))

theorem marking_rk_avg_id {I : Index} {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {w : I → ColourProbabilityWeights X} {s : I → ℝ} {C : ∀ i, W.Place → W.Flag (Y i)} {a : ℝ} :
    Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).State (fun i => C i (v i)) ∧ (W.generic I).rk (fun i => C i (v i)) (fun _ => .id _) = a) →
    (W.generic I).rk (fun i => (w i).avg (s i) (C i)) (fun _ => .id _) = a := fun h hs e => by
  obtain ⟨_, ⟨_, sm, -⟩, -⟩ := e.exists
  refine (marking_rk_avg_le h hs sm (e.mono fun _ e => e.2.le)).antisymm ?_
  have := le_pairing_avg h hs (tame_whole (S := fun _ => W.toSystem) sm (-1)) (fun _ => height_whole W _) (a := a)
    (e.mono fun _ ⟨s, e⟩ => by rw [rk_id] at e; linarith [s.cancel])
  rw [rk_id]
  linarith [pairing_whole_le (W.generic I) (marking_tame_avg (s := s) h) sm]

end ShtukaTheory.Positive.Means
