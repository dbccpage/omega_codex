import Gln.Motives.AbelianVarieties.Shtukas.Average.Height
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Average

section
variable {w : Weight} {α β : Type*} {C : AlgebraicPrime → α}

theorem simple_marks [Zero β] (h : w.Marks C) (φ : ℝ → α → β) (z : ∀ a, φ 0 a = 0) : AlgebraicPrime.Simple fun v => φ (w.d v) (C v) := by
  obtain ⟨H, k⟩ := h
  obtain ⟨⟨H', k'⟩, S, s⟩ := w.simple
  refine ⟨⟨H ⊓ H', fun g hg v => ?_⟩, S, fun v hv => by rw [s v hv, z]⟩
  simp only [k' g hg.2]
  by_cases e : w.d v = 0
  · rw [e, z, z]
  · rw [k g hg.1 v e]

theorem exists_simple_ae [Zero α] (h : w.Marks C) : ∃ C' : AlgebraicPrime → α, AlgebraicPrime.Simple C' ∧ ∀ v, w.d v ≠ 0 → C' v = C v :=
  ⟨_, simple_marks h (fun d a => if d = 0 then 0 else a) (by simp), fun _ e => if_neg e⟩

theorem integrable_marks {f : AlgebraicPrime → ℝ} (h : w.Marks f) : Integrable f w.law :=
  let ⟨_, s, e⟩ := exists_simple_ae h
  (w.integrable_law s.loc).congr (w.ae_ne_zero.mono e)

theorem integral_le {f : AlgebraicPrime → ℝ} {B : ℝ} (h : w.Marks f) (le : ∀ v, w.d v ≠ 0 → f v ≤ B) : ∫ v, f v ∂w.law ≤ B := by
  simpa using integral_mono_ae (integrable_marks h) (integrable_const B) (w.ae_ne_zero.mono le)

theorem exists_sum [Zero α] (h : w.Marks C) :
    ∃ (S : Finset α) (μ : α → ℝ), ∀ f : α → ℝ, ∫ v, f (C v) ∂w.law = ∑ a ∈ S, μ a * f a := by
  classical
  obtain ⟨C', s, e⟩ := exists_simple_ae h
  refine ⟨s.finite_range.toFinset, fun a => ∫ v, (if C v = a then 1 else 0) ∂w.law, fun f => ?_⟩
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun a _ => integrable_marks (h.comp fun x => (if x = a then 1 else 0) * f a)]
  refine integral_congr_ae (w.ae_ne_zero.mono fun v hv => ?_)
  have : C v ∈ s.finite_range.toFinset := by simpa using ⟨v, e v hv⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, this, if_true]

theorem simple_dil {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {C : AlgebraicPrime → GaussianFoundations.Flag L} (h : w.Marks C) (s : ℝ) :
    AlgebraicPrime.Simple fun v => ((s * w.d v : ℝ) • C v) := simple_marks h (fun d a => ((s * d : ℝ) • a : GaussianFoundations.Flag _)) (by simp)

theorem integral_scale (s : ℝ) (f : AlgebraicPrime → ℝ) : ∫ v, s * w.d v * f v = s * ∫ v, f v ∂w.law := by
  simp only [w.integral_law, mul_assoc, integral_const_mul]

end

theorem avg_move (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {Ω' : Type} (e : Ω ≃ Ω') :
    w.Marks C →
    W.avg w s (fun v => W.move e (C v)) = W.move e (W.avg w s C) := fun h => by
  simp only [Preworld.avg, ← System.move_dil, W.harderNarasimhan_move e (simple_dil h s)]

theorem avg_mono (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} :
    w.Marks C → w.Marks C' →
    (∀ v, w.d v ≠ 0 → C v ≤ C' v) → W.avg w s C ≤ W.avg w s C' := fun h h' le =>
  dil_mono _ (W.harderNarasimhan_mono (simple_dil h s) (simple_dil h' s) fun v => by
    by_cases e : w.d v = 0
    · simp [e]
    · exact dil_mono _ (le v e))

theorem len_avg (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} :
    0 < s → w.Marks C →
    GaussianFoundations.Flag.mean (W.avg w s C) = ∫ v, GaussianFoundations.Flag.mean (C v) ∂w.law := fun hs h => by
  simp only [Preworld.avg, GaussianFoundations.Flag.mean_smul _ (inv_pos.2 hs).le, W.length_harderNarasimhan (simple_dil h s), GaussianFoundations.Flag.mean_smul _ (mul_nonneg hs.le (w.nonneg _)),
    integral_scale, inv_mul_cancel_left₀ hs.ne']

theorem avg_shift (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {c : AlgebraicPrime → ℝ} :
    0 < s → w.Marks C → w.Marks c →
    W.avg w s (fun v => GaussianFoundations.Flag.shift (C v) (c v)) = GaussianFoundations.Flag.shift (W.avg w s C) (∫ v, c v ∂w.law) := fun hs h k => by
  simp only [Preworld.avg, GaussianFoundations.Flag.smul_shift _ (mul_nonneg hs.le (w.nonneg _))]
  rw [W.harderNarasimhan_shift (simple_dil h s) (simple_marks k (fun d a => s * d * a) (by simp)), GaussianFoundations.Flag.smul_shift _ (inv_pos.2 hs).le,
    integral_scale, inv_mul_cancel_left₀ hs.ne']

theorem avg_chart (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {ι : Type} [Finite ι] {q : ι → Setoid Ω} {c : AlgebraicPrime → ι → ℝ} :
    0 < s → IsChart q → w.Marks c → W.avg w s (fun v => W.chart q (c v)) = W.chart q fun k => ∫ v, c v k ∂w.law := fun hs h k => by
  have := Fintype.ofFinite ι
  simp only [Preworld.avg, W.dil_chart h _ (mul_nonneg hs.le (w.nonneg _))]
  rw [W.harderNarasimhan_chart h (simple_marks k (fun d a => (s * d) • a) (by simp)), W.dil_chart h _ (inv_pos.2 hs).le]
  congr 1
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, integral_scale, inv_mul_cancel_left₀ hs.ne']

theorem avg_zero (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} :
    W.avg w s (fun _ => (0 : W.Flag Ω)) = 0 := by
  have h : IsChart fun _ : Unit => (⊥ : Setoid Ω) :=
    ⟨fun _ _ h => Quotient.exact (congrFun h ()), fun f => ⟨(f ()).out, funext fun _ => Quotient.out_eq _⟩⟩
  have := W.harderNarasimhan_chart (c := fun _ => 0) h .zero
  simp only [Pi.zero_apply, integral_zero] at this
  rw [← Pi.zero_def (M := fun _ : Unit => ℝ), W.chart_zero h] at this
  simp only [Preworld.avg, GaussianFoundations.Flag.smul_zero, this]

theorem avg_anchor (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} (hs : 0 < s) (a : ℝ) :
    W.avg w s (fun _ => (GaussianFoundations.Flag.const a : W.Flag Ω)) = GaussianFoundations.Flag.const a := by
  have := avg_shift W (w := w) (C := fun _ => (0 : W.Flag Ω)) hs (.const 0) (.const a)
  rw [avg_zero] at this
  simpa [FiniteCoverTheory.Flags.shift_origin] using this

theorem inCap_avg (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {a b : ℝ} :
    0 < s → w.Marks C →
    (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b))) → (W.avg w s C ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) := fun hs h k =>
  ⟨(avg_anchor W hs a).ge.trans (avg_mono W (.const _) h fun v e => (k v e).1),
    (avg_mono W h (.const _) fun v e => (k v e).2).trans (avg_anchor W hs b).le⟩

theorem excess_hn_le (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : AlgebraicPrime → W.Flag Ω} (h : AlgebraicPrime.Simple C) (h' : AlgebraicPrime.Simple C') :
    GaussianFoundations.Flag.excess (W.hn C) (W.hn C') 0 ≤ ∫ v, GaussianFoundations.Flag.excess (C v) (C' v) 0 := by
  have k := h.map₂ h' (· ⊓ ·) (inf_idem _)
  simp only [gap_eq]
  rw [integral_sub (h.map GaussianFoundations.Flag.mean GaussianFoundations.Flag.mean_zero).integrable (k.map GaussianFoundations.Flag.mean GaussianFoundations.Flag.mean_zero).integrable, ← W.length_harderNarasimhan h, ← W.length_harderNarasimhan k]
  exact sub_le_sub_left (len_mono (le_inf (W.harderNarasimhan_mono k h fun _ => inf_le_left) (W.harderNarasimhan_mono k h' fun _ => inf_le_right))) _

theorem call_avg (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} (t : ℝ) :
    0 < s → w.Marks C → w.Marks C' →
    GaussianFoundations.Flag.excess (W.avg w s C') (W.avg w s C) t ≤ ∫ v, GaussianFoundations.Flag.excess (C' v) (C v) t ∂w.law := fun hs h h' => by
  have e := avg_shift W hs h (.const t)
  simp only [integral_const, probReal_univ, one_smul] at e
  rw [FiniteCoverTheory.Flags.excess_eq_shift, ← e, Preworld.avg, Preworld.avg, gap_dil (inv_pos.2 hs).le, inv_mul_le_iff₀ hs]
  refine (excess_hn_le W (simple_dil h' s) (simple_dil (h.comp (GaussianFoundations.Flag.shift · t)) s)).trans ?_
  simp only [gap_dil (mul_nonneg hs.le (w.nonneg _)), integral_scale, ← FiniteCoverTheory.Flags.excess_eq_shift, le_rfl]

theorem calls_avg (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} (t : ℝ)
    (hs : 0 < s) (h : w.Marks C) (h' : w.Marks C') :
    GaussianFoundations.Flag.excess (W.avg w s C') (W.avg w s C) t + GaussianFoundations.Flag.excess (W.avg w s C) (W.avg w s C') t ≤
      ∫ v, GaussianFoundations.Flag.excess (C' v) (C v) t + GaussianFoundations.Flag.excess (C v) (C' v) t ∂w.law := by
  rw [integral_add (integrable_marks (h'.comp₂ h (GaussianFoundations.Flag.excess · · t))) (integrable_marks (h.comp₂ h' (GaussianFoundations.Flag.excess · · t)))]
  exact add_le_add (call_avg W t hs h h') (call_avg W t hs h' h)

theorem d1_avg (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} :
    0 < s → w.Marks C → w.Marks C' →
    dist₁ (W.avg w s C) (W.avg w s C') ≤ ∫ v, dist₁ (C v) (C' v) ∂w.law := fun hs h h' => by simpa [FiniteCoverTheory.Flags.d1_eq] using calls_avg W 0 hs h' h

theorem dist_avg_sq (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} :
    0 < s → w.Marks C → w.Marks C' →
    dist (W.avg w s C) (W.avg w s C') ^ 2 ≤ ∫ v, dist (C v) (C' v) ^ 2 ∂w.law := fun hs h h' => by
  obtain ⟨S, μ, e⟩ := exists_sum (h.comp₂ h' Prod.mk)
  have i (a : W.Flag Ω × W.Flag Ω) (_ : a ∈ S) := (integrable_calls a.1 a.2).const_mul (μ a)
  rw [e fun a => dist a.1 a.2 ^ 2]
  simp only [dist_sq_eq_calls, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, ← integral_const_mul (μ _)]
  rw [← integral_finsetSum _ i]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_calls _ _) (integrable_finsetSum _ i) fun t =>
    (calls_avg W t hs h h').trans (e fun a => GaussianFoundations.Flag.excess a.2 a.1 t + GaussianFoundations.Flag.excess a.1 a.2 t).le) two_pos.le

theorem dist_avg_le (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} {B : ℝ} :
    0 < s → w.Marks C → w.Marks C' →
    (∀ v, w.d v ≠ 0 → dist (C v) (C' v) ≤ B) → dist (W.avg w s C) (W.avg w s C') ≤ B := fun hs h h' le =>
  let ⟨v, e⟩ := w.exists_ne_zero
  le_of_sq_le_sq ((dist_avg_sq W hs h h').trans (integral_le (h.comp₂ h' (dist · · ^ 2)) fun v e =>
    pow_le_pow_left₀ dist_nonneg (le v e) 2)) (dist_nonneg.trans (le v e))

theorem size_avg_le (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s B : ℝ} {C : AlgebraicPrime → W.Flag Ω}
    (hs : 0 < s) (h : w.Marks C) (le : ∀ v, w.d v ≠ 0 → ‖C v‖ ≤ B) : ‖W.avg w s C‖ ≤ B := by
  simpa only [avg_zero, FiniteCoverTheory.Flags.norm_eq_dist] using dist_avg_le W hs h (.const 0) fun v e => (FiniteCoverTheory.Flags.dist_origin _).trans_le (le v e)

theorem avg_oplus (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {Ω' : Type} [Finite Ω'] [Nonempty Ω'] {w : Weight} {s : ℝ}
    {C : AlgebraicPrime → W.Flag Ω} {C' : AlgebraicPrime → W.Flag Ω'} :
    w.Marks C → w.Marks C' →
    W.avg w s (fun v => W.oplus (C v) (C' v)) = W.oplus (W.avg w s C) (W.avg w s C') := fun h h' => by
  simp only [Preworld.avg, System.dil_oplus, W.harderNarasimhan_oplus (simple_dil h s) (simple_dil h' s)]

theorem avg_dil (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} (C : AlgebraicPrime → W.Flag Ω) {t : ℝ} :
    0 < s → 0 < t →
    W.avg w s (fun v => ((t : ℝ) • C v)) = ((t : ℝ) • W.avg w (t * s) C) := fun hs ht => by
  simp only [Preworld.avg, GaussianFoundations.Flag.smul_smul _ (mul_nonneg hs.le (w.nonneg _)) ht.le, GaussianFoundations.Flag.smul_smul _ ht.le (inv_pos.2 (mul_pos ht hs)).le]
  congr 1
  · field_simp
  · congr 1; funext v; congr 1; ring

theorem le_pair_avg (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {z : W.Flag Ω} {H : ℝ} :
    0 < s → w.Marks C →
    0 ≤ H → W.height z ≤ .ofReal H → (∫ v, GaussianFoundations.Flag.pair (C v) z ∂w.law) - H / s ≤ GaussianFoundations.Flag.pair (W.avg w s C) z := fun hs h hH le => by
  have := (ENNReal.ofReal_le_ofReal_iff hH).1 ((W.le_pair_harderNarasimhan z (simple_dil h s)).trans le)
  simp only [GaussianFoundations.Flag.pair_smul_left _ _ (mul_nonneg hs.le (w.nonneg _)), integral_scale] at this
  rw [Preworld.avg, GaussianFoundations.Flag.pair_smul_left _ _ (inv_pos.2 hs).le, le_inv_mul_iff₀ hs, mul_sub, mul_div_cancel₀ _ hs.ne']
  linarith

theorem dist_avg_const (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {z : W.Flag Ω} {H : ℝ} :
    0 < s → 0 ≤ H → W.height z ≤ .ofReal H →
    dist (W.avg w s fun _ => z) z ^ 2 ≤ 2 * H / s := fun hs hH le => by
  have a := le_pair_avg W (w := w) hs (.const z) hH le
  have b := pow_le_pow_left₀ (GaussianFoundations.Flag.norm_nonneg _) (size_avg_le W (w := w) hs (.const z) fun _ _ => le_rfl) 2
  simp only [integral_const, probReal_univ, one_smul, GaussianFoundations.Flag.pair_self] at a
  rw [dist_sq_eq, mul_div_assoc]
  linarith

theorem inCap_dil {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {w : Weight} {s b : ℝ} {C : AlgebraicPrime → GaussianFoundations.Flag L} (hs : 0 < s)
    (k : ∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b))) (v : AlgebraicPrime) : ((s * w.d v : ℝ) • C v) ∈ Set.Icc (GaussianFoundations.Flag.const (-(s * w.d v * b))) (GaussianFoundations.Flag.const (s * w.d v * b)) := by
  by_cases e : w.d v = 0
  · simp [e, Set.mem_Icc]
  · simpa using FiniteCoverTheory.Flags.InCap.dil (k v e) (mul_nonneg hs.le (w.nonneg v))

theorem simple_bound (w : Weight) (s b : ℝ) : AlgebraicPrime.Simple fun v => s * w.d v * b := w.simple.map (s * · * b) (by simp)

theorem integral_bound (w : Weight) (s b : ℝ) : ∫ v, s * w.d v * b = s * b := by
  rw [integral_mul_const, integral_const_mul, w.total, mul_one]

theorem height_avg (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {b : ℝ} :
    0 < s → w.Marks C →
    (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b))) → W.height (W.avg w s C) ≤ .ofReal (4 * s * b ^ 2) := fun hs h k => by
  rw [Preworld.avg, height_dil]
  refine (mul_le_mul' le_rfl (W.height_harderNarasimhan (simple_dil h s) (simple_bound w s b) (inCap_dil hs k))).trans ?_
  rw [integral_bound, ← ENNReal.ofReal_mul (inv_pos.2 hs).le]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

theorem integrable_local (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {C C' : AlgebraicPrime → W.Flag Ω}
    (h : w.Marks C) (h' : w.Marks C') (Δ : ℝ) :
    Integrable (fun ω => dist₁ ((W.red ω Δ).flag (C (W.pri ω))) ((W.red ω Δ).flag (C' (W.pri ω)))) (W.weighted w) := by
  classical
  obtain ⟨D, s, e⟩ := exists_simple_ae (h.comp₂ h' Prod.mk)
  refine (integrable_finsetSum s.finite_range.toFinset (f := fun a => {ω | D (W.pri ω) = a}.indicator fun ω =>
    dist₁ ((W.red ω Δ).flag a.1) ((W.red ω Δ).flag a.2)) fun a _ => ?_).congr ((W.ae_weighted w).mono fun ω hω => ?_)
  · refine (Integrable.of_bound (measurable_d1_red W a.1 a.2 (Δ := fun _ => Δ) measurable_const).aestronglyMeasurable
      (1 * dist₁ a.1 a.2) (.of_forall fun ω => ?_)).indicator (W.measurable_underlyingPrime (s.loc.map (· = a)).measurableSet)
    rw [Real.norm_of_nonneg (d1_nonneg _ _), System.Hom.flag_eq_map, System.Hom.flag_eq_map]
    exact ((W.red ω Δ).grade Ω).scales.dist_le _ _
  · have : D (W.pri ω) ∈ s.finite_range.toFinset := by simp
    simp only [indicator_apply, mem_setOf_eq, Finset.sum_ite_eq, this, if_true]
    rw [e _ hω]

theorem d1_avg_local (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} {b Δ : ℝ} :
    0 < s → 0 < b →
    w.Marks C → w.Marks C' → (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) ∧ (C' v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) ∧ 2 * s * b * w.d v ≤ Δ) →
    dist₁ (W.avg w s C) (W.avg w s C') ≤
      100 * √(b * ∫ ω, dist₁ ((W.red ω Δ).flag (C (W.pri ω))) ((W.red ω Δ).flag (C' (W.pri ω))) ∂W.weighted w) := fun hs hb h h' k => by
  rw [Preworld.avg, Preworld.avg, d1_dil (inv_pos.2 hs).le, inv_mul_le_iff₀ hs]
  refine (W.distOne_harderNarasimhan (simple_dil h s) (simple_dil h' s) (simple_bound w s b) (inCap_dil hs fun v e => (k v e).1)
    (inCap_dil hs fun v e => (k v e).2.1)).trans ?_
  have e (x : ℝ) : s * (100 * √(b * x)) = 100 * √(s * b * (s * x)) := by
    rw [show s * b * (s * x) = s ^ 2 * (b * x) by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]; ring
  rw [e, integral_bound, W.integral_weighted, ← integral_const_mul s]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by norm_num)
  refine integral_mono_of_nonneg (.of_forall fun _ => d1_nonneg _ _) (.const_mul ?_ s) (.of_forall fun ω => ?_)
  · have := (integrable_withDensity_iff_integrable_smul' (W.measurable_density w).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).1 (integrable_local W h h' Δ)
    simpa only [ENNReal.toReal_ofReal (w.nonneg _), smul_eq_mul] using this
  have p := mul_nonneg hs.le (w.nonneg (W.pri ω))
  simp only [System.Hom.flag_dil, d1_dil p]
  rw [← mul_assoc s]
  by_cases z : w.d (W.pri ω) = 0
  · exact (mul_eq_zero_of_left (by simp [z]) _).le.trans (mul_nonneg p (d1_nonneg _ _))
  · exact mul_le_mul_of_nonneg_left (monotone_d1 W ω _ _ (by linarith [(k _ z).2.2])) p

theorem dist_avg_scale (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {s' B : ℝ} {C : AlgebraicPrime → W.Flag Ω} :
    0 < s → 0 < s' → w.Marks C →
    (∀ v, w.d v ≠ 0 → ‖C v‖ ≤ B) → dist (W.avg w s C) (W.avg w s' C) ≤ 2 * B * |Real.log (s' / s)| := fun hs hs' h k => by
  wlog le : s ≤ s' generalizing s s'
  · rw [dist_comm, ← inv_div, Real.log_inv, abs_neg]
    exact this hs' hs (le_of_not_ge le)
  obtain ⟨t, rfl⟩ : ∃ t, s' = t * s := ⟨s' / s, by field_simp⟩
  have one : 1 ≤ t := by nlinarith
  have ht : 0 < t := by linarith
  have b := size_avg_le W hs' h k
  have hB := (GaussianFoundations.Flag.norm_nonneg _).trans b
  have d (y : W.Flag Ω) (l : ‖y‖ ≤ B) : dist ((t⁻¹ : ℝ) • y) y ≤ Real.log t * B := by
    rw [dist_to_dil (inv_pos.2 ht).le, abs_of_nonpos (sub_nonpos.2 (inv_le_one_of_one_le₀ one)), neg_sub]
    exact mul_le_mul (Real.one_sub_inv_le_log_of_pos ht) l (GaussianFoundations.Flag.norm_nonneg _) (Real.log_nonneg one)
  have := dist_avg_le W hs' (h.comp (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul t⁻¹)) h fun v e => d _ (k v e)
  rw [avg_dil W C hs' (inv_pos.2 ht), inv_mul_cancel_left₀ ht.ne'] at this
  rw [mul_div_cancel_right₀ _ hs.ne', abs_of_nonneg (Real.log_nonneg one)]
  linarith [d _ (size_avg_le W hs h k), dist_triangle_left (W.avg w s C) (W.avg w (t * s) C) ((t⁻¹ : ℝ) • W.avg w s C)]

theorem avg_reweight (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {w' : Weight} {C C' : AlgebraicPrime → W.Flag Ω} :
    0 < s →
    (∀ v, ((w.d v : ℝ) • C v) = ((w'.d v : ℝ) • C' v)) → W.avg w s C = W.avg w' s C' := fun hs h => by
  simp only [Preworld.avg, dil_mul hs.le (Weight.nonneg _ _), h]

theorem d1_avg_weight (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {w' : Weight} {C C' : AlgebraicPrime → W.Flag Ω} :
    0 < s → w.Marks C → w'.Marks C' →
    dist₁ (W.avg w s C) (W.avg w' s C') ≤ ∫ v, dist ((w.d v : ℝ) • C v) ((w'.d v : ℝ) • C' v) := fun hs h h' => by
  have k := simple_dil h s
  have k' := simple_dil h' s
  rw [Preworld.avg, Preworld.avg, d1_dil (inv_pos.2 hs).le, inv_mul_le_iff₀ hs, ← integral_const_mul]
  simp only [← dist_dil hs.le, GaussianFoundations.Flag.smul_smul _ hs.le (Weight.nonneg _ _)]
  rw [FiniteCoverTheory.Flags.d1_eq]
  refine (add_le_add (excess_hn_le W k k') (excess_hn_le W k' k)).trans ?_
  rw [← integral_add (k.map₂ k' (GaussianFoundations.Flag.excess · · 0) (gap_self _)).integrable (k'.map₂ k (GaussianFoundations.Flag.excess · · 0) (gap_self _)).integrable]
  simp only [← FiniteCoverTheory.Flags.d1_eq]
  exact integral_mono (k.map₂ k' dist₁ (d1_self _)).integrable (k.map₂ k' dist (dist_self _)).integrable fun v =>
    (d1_le _ _).trans (by simp)

end Average
end ShtukaTheory
