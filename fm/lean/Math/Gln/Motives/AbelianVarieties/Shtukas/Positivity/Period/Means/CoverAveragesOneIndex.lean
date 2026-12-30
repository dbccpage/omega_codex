import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.SimpleFunctions
import Gln.Motives.AbelianVarieties.Shtukas.Average.Height
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Means
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set
open scoped ENNReal
open Average
variable {W : HeightedPlaceSystem} {X : Colours W}

def _root_.ShtukaTheory.Positive.ColourProbabilityWeights.Marks (_ : ColourProbabilityWeights X) {α : Type*} (C : W.Place → α) : Prop := X.Visible C

section
variable {w : ColourProbabilityWeights X} {α β γ : Type*} {C : W.Place → α}

theorem _root_.ShtukaTheory.Positive.ColourProbabilityWeights.Marks.const (a : α) : w.Marks fun _ => a := Colours.Visible.const a

theorem _root_.ShtukaTheory.Positive.ColourProbabilityWeights.Marks.comp (h : w.Marks C) (f : α → β) : w.Marks fun v => f (C v) := Colours.Visible.comp h f

theorem _root_.ShtukaTheory.Positive.ColourProbabilityWeights.Marks.comp₂ {C' : W.Place → β} (h : w.Marks C) (k : w.Marks C') (f : α → β → γ) :
    w.Marks fun v => f (C v) (C' v) := Colours.Visible.comp₂ h k f

theorem simple_marks [Zero β] (h : w.Marks C) (φ : ℝ → α → β) (z : ∀ a, φ 0 a = 0) : X.Step fun v => φ (w.d v) (C v) :=
  let ⟨T, p, e⟩ := w.simple.supp
  (w.simple.visible.comp₂ h φ).step T p fun ω m => by rw [e ω m, z]

theorem exists_simple_ae [Zero α] (h : w.Marks C) : ∃ C' : W.Place → α, X.Step C' ∧ ∀ v, w.d v ≠ 0 → C' v = C v :=
  ⟨_, simple_marks h (fun d a => if d = 0 then 0 else a) (by simp), fun _ e => if_neg e⟩

theorem integrable_marks {f : W.Place → ℝ} (h : w.Marks f) : Integrable f w.law :=
  let ⟨_, s, e⟩ := exists_simple_ae h
  (w.integrable_law s).congr (w.ae_ne_zero.mono e)

theorem integral_le {f : W.Place → ℝ} {B : ℝ} (h : w.Marks f) (le : ∀ v, w.d v ≠ 0 → f v ≤ B) : ∫ v, f v ∂w.law ≤ B := by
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

theorem simple_dil {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {C : W.Place → GaussianFoundations.Flag L} (h : w.Marks C) (s : ℝ) :
    X.Step fun v => ((s * w.d v : ℝ) • C v) := simple_marks h (fun d a => ((s * d : ℝ) • a : GaussianFoundations.Flag _)) (by simp)

theorem integral_scale (s : ℝ) (f : W.Place → ℝ) : ∫ v, s * w.d v * f v = s * ∫ v, f v ∂w.law := by
  simp only [w.integral_law, mul_assoc, integral_const_mul]

end

theorem avg_move {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C : W.Place → W.Flag Ω} {Ω' : Type} (e : Ω ≃ Ω') :
    w.Marks C →
    w.avg s (fun v => W.move e (C v)) = W.move e (w.avg s C) := fun h => by
  simp only [ColourProbabilityWeights.avg, ← System.move_dil, w.means.harderNarasimhan_move e (simple_dil h s)]

theorem avg_mono {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C C' : W.Place → W.Flag Ω} :
    w.Marks C → w.Marks C' →
    (∀ v, w.d v ≠ 0 → C v ≤ C' v) → w.avg s C ≤ w.avg s C' := fun h h' le =>
  dil_mono _ (w.means.harderNarasimhan_mono (simple_dil h s) (simple_dil h' s) <| .of_forall fun v => by
    by_cases e : w.d v = 0
    · simp [e]
    · exact dil_mono _ (le v e))

theorem len_avg {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C : W.Place → W.Flag Ω} :
    0 < s → w.Marks C →
    GaussianFoundations.Flag.mean (w.avg s C) = ∫ v, GaussianFoundations.Flag.mean (C v) ∂w.law := fun hs h => by
  simp only [ColourProbabilityWeights.avg, GaussianFoundations.Flag.mean_smul _ (inv_pos.2 hs).le, w.means.length_harderNarasimhan (simple_dil h s), GaussianFoundations.Flag.mean_smul _ (mul_nonneg hs.le (w.nonneg _)),
    integral_scale, inv_mul_cancel_left₀ hs.ne']

theorem avg_shift {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C : W.Place → W.Flag Ω} {c : W.Place → ℝ} :
    0 < s → w.Marks C → w.Marks c →
    w.avg s (fun v => GaussianFoundations.Flag.shift (C v) (c v)) = GaussianFoundations.Flag.shift (w.avg s C) (∫ v, c v ∂w.law) := fun hs h k => by
  simp only [ColourProbabilityWeights.avg, GaussianFoundations.Flag.smul_shift _ (mul_nonneg hs.le (w.nonneg _))]
  rw [w.means.harderNarasimhan_shift (simple_dil h s) (simple_marks k (fun d a => s * d * a) (by simp)), GaussianFoundations.Flag.smul_shift _ (inv_pos.2 hs).le,
    integral_scale, inv_mul_cancel_left₀ hs.ne']

theorem avg_zero {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} :
    w.avg s (fun _ => (0 : W.Flag Ω)) = 0 := by
  have h : IsChart fun _ : Unit => (⊥ : Setoid Ω) :=
    ⟨fun _ _ h => Quotient.exact (congrFun h ()), fun f => ⟨(f ()).out, funext fun _ => Quotient.out_eq _⟩⟩
  have := HeightedPlaceSystem.harderNarasimhan_chart W (c := fun _ => 0) h .zero
  simp only [Pi.zero_apply, integral_zero] at this
  rw [← Pi.zero_def (M := fun _ : Unit => ℝ), W.chart_zero h] at this
  simp only [ColourProbabilityWeights.avg, GaussianFoundations.Flag.smul_zero, w.means.harderNarasimhan_prime (C := fun _ => (0 : W.Flag Ω)) .zero .zero, this]

theorem avg_anchor {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} (hs : 0 < s) (a : ℝ) :
    w.avg s (fun _ => (GaussianFoundations.Flag.const a : W.Flag Ω)) = GaussianFoundations.Flag.const a := by
  have := avg_shift (w := w) (C := fun _ => (0 : W.Flag Ω)) hs (.const 0) (.const a)
  rw [avg_zero] at this
  simpa [shift_origin] using this

theorem inCap_avg {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C : W.Place → W.Flag Ω} {a b : ℝ} :
    0 < s → w.Marks C →
    (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b))) → (w.avg s C ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) := fun hs h k =>
  ⟨(avg_anchor hs a).ge.trans (avg_mono (.const _) h fun v e => (k v e).1),
    (avg_mono h (.const _) fun v e => (k v e).2).trans (avg_anchor hs b).le⟩

theorem excess_hn_le_integral (w : ColourProbabilityWeights X) {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : W.Place → W.Flag Ω} (h : X.Step C) (h' : X.Step C') :
    GaussianFoundations.Flag.excess (X.hn C) (X.hn C') 0 ≤ ∫ v, GaussianFoundations.Flag.excess (C v) (C' v) 0 := by
  have k := h.map₂ h' (· ⊓ ·) (inf_idem _)
  simp only [gap_eq]
  rw [integral_sub (h.map GaussianFoundations.Flag.mean GaussianFoundations.Flag.mean_zero).integrable (k.map GaussianFoundations.Flag.mean GaussianFoundations.Flag.mean_zero).integrable, ← w.means.length_harderNarasimhan h, ← w.means.length_harderNarasimhan k]
  exact sub_le_sub_left (len_mono (le_inf (w.means.harderNarasimhan_mono k h <| .of_forall fun _ => inf_le_left) (w.means.harderNarasimhan_mono k h' <| .of_forall fun _ => inf_le_right))) _

theorem call_avg {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C C' : W.Place → W.Flag Ω} (t : ℝ) :
    0 < s → w.Marks C → w.Marks C' →
    GaussianFoundations.Flag.excess (w.avg s C') (w.avg s C) t ≤ ∫ v, GaussianFoundations.Flag.excess (C' v) (C v) t ∂w.law := fun hs h h' => by
  have e := avg_shift hs h (.const t)
  simp only [integral_const, probReal_univ, one_smul] at e
  rw [FiniteCoverTheory.Flags.excess_eq_shift, ← e, ColourProbabilityWeights.avg, ColourProbabilityWeights.avg, gap_dil (inv_pos.2 hs).le, inv_mul_le_iff₀ hs]
  refine (excess_hn_le_integral w (simple_dil h' s) (simple_dil (h.comp (GaussianFoundations.Flag.shift · t)) s)).trans ?_
  simp only [gap_dil (mul_nonneg hs.le (w.nonneg _)), integral_scale, ← FiniteCoverTheory.Flags.excess_eq_shift, le_rfl]

theorem calls_avg {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C C' : W.Place → W.Flag Ω} (t : ℝ)
    (hs : 0 < s) (h : w.Marks C) (h' : w.Marks C') :
    GaussianFoundations.Flag.excess (w.avg s C') (w.avg s C) t + GaussianFoundations.Flag.excess (w.avg s C) (w.avg s C') t ≤
      ∫ v, GaussianFoundations.Flag.excess (C' v) (C v) t + GaussianFoundations.Flag.excess (C v) (C' v) t ∂w.law := by
  rw [integral_add (integrable_marks (h'.comp₂ h (GaussianFoundations.Flag.excess · · t))) (integrable_marks (h.comp₂ h' (GaussianFoundations.Flag.excess · · t)))]
  exact add_le_add (call_avg t hs h h') (call_avg t hs h' h)

theorem d1_avg {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C C' : W.Place → W.Flag Ω} :
    0 < s → w.Marks C → w.Marks C' →
    dist₁ (w.avg s C) (w.avg s C') ≤ ∫ v, dist₁ (C v) (C' v) ∂w.law := fun hs h h' => by simpa [FiniteCoverTheory.Flags.d1_eq] using calls_avg 0 hs h' h

theorem dist_avg_sq {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C C' : W.Place → W.Flag Ω} :
    0 < s → w.Marks C → w.Marks C' →
    dist (w.avg s C) (w.avg s C') ^ 2 ≤ ∫ v, dist (C v) (C' v) ^ 2 ∂w.law := fun hs h h' => by
  obtain ⟨S, μ, e⟩ := exists_sum (h.comp₂ h' Prod.mk)
  have i (a : W.Flag Ω × W.Flag Ω) (_ : a ∈ S) := (integrable_calls a.1 a.2).const_mul (μ a)
  rw [e fun a => dist a.1 a.2 ^ 2]
  simp only [dist_sq_eq_calls, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, ← integral_const_mul (μ _)]
  rw [← integral_finsetSum _ i]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_calls _ _) (integrable_finsetSum _ i) fun t =>
    (calls_avg t hs h h').trans (e fun a => GaussianFoundations.Flag.excess a.2 a.1 t + GaussianFoundations.Flag.excess a.1 a.2 t).le) two_pos.le

theorem dist_avg_le {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C C' : W.Place → W.Flag Ω} {B : ℝ} :
    0 < s → w.Marks C → w.Marks C' →
    (∀ v, w.d v ≠ 0 → dist (C v) (C' v) ≤ B) → dist (w.avg s C) (w.avg s C') ≤ B := fun hs h h' le =>
  let ⟨v, e⟩ := w.exists_ne_zero
  le_of_sq_le_sq ((dist_avg_sq hs h h').trans (integral_le (h.comp₂ h' (dist · · ^ 2)) fun v e =>
    pow_le_pow_left₀ dist_nonneg (le v e) 2)) (dist_nonneg.trans (le v e))

theorem size_avg_le {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s B : ℝ} {C : W.Place → W.Flag Ω}
    (hs : 0 < s) (h : w.Marks C) (le : ∀ v, w.d v ≠ 0 → ‖C v‖ ≤ B) : ‖w.avg s C‖ ≤ B := by
  simpa only [avg_zero, FiniteCoverTheory.Flags.norm_eq_dist] using dist_avg_le hs h (.const 0) fun v e => (FiniteCoverTheory.Flags.dist_origin _).trans_le (le v e)

theorem avg_oplus {Ω : Type} [Finite Ω] [Nonempty Ω] {Ω' : Type} [Finite Ω'] [Nonempty Ω'] {w : ColourProbabilityWeights X} {s : ℝ}
    {C : W.Place → W.Flag Ω} {C' : W.Place → W.Flag Ω'} :
    w.Marks C → w.Marks C' →
    w.avg s (fun v => W.oplus (C v) (C' v)) = W.oplus (w.avg s C) (w.avg s C') := fun h h' => by
  simp only [ColourProbabilityWeights.avg, System.dil_oplus, w.means.harderNarasimhan_oplus (simple_dil h s) (simple_dil h' s)]

theorem avg_dil {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} (C : W.Place → W.Flag Ω) {t : ℝ} :
    0 < s → 0 < t →
    w.avg s (fun v => ((t : ℝ) • C v)) = ((t : ℝ) • w.avg (t * s) C) := fun hs ht => by
  simp only [ColourProbabilityWeights.avg, GaussianFoundations.Flag.smul_smul _ (mul_nonneg hs.le (w.nonneg _)) ht.le, GaussianFoundations.Flag.smul_smul _ ht.le (inv_pos.2 (mul_pos ht hs)).le]
  congr 1
  · field_simp
  · congr 1; funext v; congr 1; ring

theorem le_pair_avg {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C : W.Place → W.Flag Ω} {z : W.Flag Ω} {H : ℝ} :
    0 < s → w.Marks C →
    0 ≤ H → W.height z ≤ .ofReal H → (∫ v, GaussianFoundations.Flag.pair (C v) z ∂w.law) - H / s ≤ GaussianFoundations.Flag.pair (w.avg s C) z := fun hs h hH le => by
  have := (ENNReal.ofReal_le_ofReal_iff hH).1 ((w.means.le_pair_harderNarasimhan z (simple_dil h s)).trans le)
  simp only [GaussianFoundations.Flag.pair_smul_left _ _ (mul_nonneg hs.le (w.nonneg _)), integral_scale] at this
  rw [ColourProbabilityWeights.avg, GaussianFoundations.Flag.pair_smul_left _ _ (inv_pos.2 hs).le, le_inv_mul_iff₀ hs, mul_sub, mul_div_cancel₀ _ hs.ne']
  linarith

theorem dist_avg_const {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {z : W.Flag Ω} {H : ℝ} :
    0 < s → 0 ≤ H → W.height z ≤ .ofReal H →
    dist (w.avg s fun _ => z) z ^ 2 ≤ 2 * H / s := fun hs hH le => by
  have a := le_pair_avg (w := w) hs (.const z) hH le
  have b := pow_le_pow_left₀ (GaussianFoundations.Flag.norm_nonneg _) (size_avg_le (w := w) hs (.const z) fun _ _ => le_rfl) 2
  simp only [integral_const, probReal_univ, one_smul, GaussianFoundations.Flag.pair_self] at a
  rw [dist_sq_eq, mul_div_assoc]
  linarith

theorem inCap_dil {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {w : ColourProbabilityWeights X} {s b : ℝ} {C : W.Place → GaussianFoundations.Flag L} (hs : 0 < s)
    (k : ∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b))) (v : W.Place) : ((s * w.d v : ℝ) • C v) ∈ Set.Icc (GaussianFoundations.Flag.const (-(s * w.d v * b))) (GaussianFoundations.Flag.const (s * w.d v * b)) := by
  by_cases e : w.d v = 0
  · simp [e, Set.mem_Icc]
  · simpa using FiniteCoverTheory.Flags.InCap.dil (k v e) (mul_nonneg hs.le (w.nonneg v))

theorem simple_bound (w : ColourProbabilityWeights X) (s b : ℝ) : X.Step fun v => s * w.d v * b := w.simple.map (s * · * b) (by simp)

theorem integral_bound (w : ColourProbabilityWeights X) (s b : ℝ) : ∫ v, s * w.d v * b = s * b := by
  rw [integral_mul_const, integral_const_mul, w.total, mul_one]

theorem height_avg {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C : W.Place → W.Flag Ω} {b : ℝ} :
    0 < s → w.Marks C →
    (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b))) → W.height (w.avg s C) ≤ .ofReal (4 * s * b ^ 2) := fun hs h k => by
  rw [ColourProbabilityWeights.avg, height_dil]
  refine (mul_le_mul' le_rfl (w.means.height_harderNarasimhan (simple_dil h s) (simple_bound w s b) (inCap_dil hs k))).trans ?_
  rw [integral_bound, ← ENNReal.ofReal_mul (inv_pos.2 hs).le]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

theorem integrable_local {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {C C' : W.Place → W.Flag Ω}
    (h : w.Marks C) (h' : w.Marks C') (Δ : ℝ) :
    Integrable (fun ω => dist₁ ((W.red ω Δ).flag (C ω)) ((W.red ω Δ).flag (C' ω))) (w.law) := by
  classical
  obtain ⟨D, s, e⟩ := exists_simple_ae (h.comp₂ h' Prod.mk)
  refine (integrable_finsetSum s.finite_range.toFinset (f := fun a => {ω | D ω = a}.indicator fun ω =>
    dist₁ ((W.red ω Δ).flag a.1) ((W.red ω Δ).flag a.2)) fun a _ => ?_).congr (w.ae_ne_zero.mono fun ω hω => ?_)
  · refine (Integrable.of_bound (measurable_d1_red W a.1 a.2 (Δ := fun _ => Δ) measurable_const).aestronglyMeasurable
      (1 * dist₁ a.1 a.2) (.of_forall fun ω => ?_)).indicator (s.visible.measurableSet (· = a))
    rw [Real.norm_of_nonneg (d1_nonneg _ _), System.Hom.flag_eq_map, System.Hom.flag_eq_map]
    exact ((W.red ω Δ).grade Ω).scales.dist_le _ _
  · have : D ω ∈ s.finite_range.toFinset := by simp
    simp only [indicator_apply, mem_setOf_eq, Finset.sum_ite_eq, this, if_true]
    rw [e _ hω]

theorem d1_avg_local {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {C C' : W.Place → W.Flag Ω} {b Δ : ℝ} :
    0 < s → 0 < b →
    w.Marks C → w.Marks C' → (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) ∧ (C' v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) ∧ 2 * s * b * w.d v ≤ Δ) →
    dist₁ (w.avg s C) (w.avg s C') ≤
      100 * √(b * ∫ ω, dist₁ ((W.red ω Δ).flag (C ω)) ((W.red ω Δ).flag (C' ω)) ∂w.law) := fun hs hb h h' k => by
  rw [ColourProbabilityWeights.avg, ColourProbabilityWeights.avg, d1_dil (inv_pos.2 hs).le, inv_mul_le_iff₀ hs]
  refine (w.means.distOne_harderNarasimhan (simple_dil h s) (simple_dil h' s) (simple_bound w s b) (inCap_dil hs fun v e => (k v e).1)
    (inCap_dil hs fun v e => (k v e).2.1)).trans ?_
  have e (x : ℝ) : s * (100 * √(b * x)) = 100 * √(s * b * (s * x)) := by
    rw [show s * b * (s * x) = s ^ 2 * (b * x) by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]; ring
  rw [e, integral_bound, w.integral_law, ← integral_const_mul s]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by norm_num)
  refine integral_mono_of_nonneg (.of_forall fun _ => d1_nonneg _ _) (.const_mul ?_ s) (.of_forall fun ω => ?_)
  · have := (integrable_withDensity_iff_integrable_smul' w.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).1 (integrable_local h h' Δ)
    simpa only [ENNReal.toReal_ofReal (w.nonneg _), smul_eq_mul] using this
  have p := mul_nonneg hs.le (w.nonneg ω)
  simp only [System.Hom.flag_dil, d1_dil p]
  rw [← mul_assoc s]
  by_cases z : w.d ω = 0
  · exact (mul_eq_zero_of_left (by simp [z]) _).le.trans (mul_nonneg p (d1_nonneg _ _))
  · exact mul_le_mul_of_nonneg_left (monotone_d1 W ω _ _ (by linarith [(k _ z).2.2])) p

theorem dist_avg_scale {Ω : Type} [Finite Ω] [Nonempty Ω] {w : ColourProbabilityWeights X} {s : ℝ} {s' B : ℝ} {C : W.Place → W.Flag Ω} :
    0 < s → 0 < s' → w.Marks C →
    (∀ v, w.d v ≠ 0 → ‖C v‖ ≤ B) → dist (w.avg s C) (w.avg s' C) ≤ 2 * B * |Real.log (s' / s)| := fun hs hs' h k => by
  wlog le : s ≤ s' generalizing s s'
  · rw [dist_comm, ← inv_div, Real.log_inv, abs_neg]
    exact this hs' hs (le_of_not_ge le)
  obtain ⟨t, rfl⟩ : ∃ t, s' = t * s := ⟨s' / s, by field_simp⟩
  have one : 1 ≤ t := by nlinarith
  have ht : 0 < t := by linarith
  have b := size_avg_le hs' h k
  have hB := (GaussianFoundations.Flag.norm_nonneg _).trans b
  have d (y : W.Flag Ω) (l : ‖y‖ ≤ B) : dist ((t⁻¹ : ℝ) • y) y ≤ Real.log t * B := by
    rw [dist_to_dil (inv_pos.2 ht).le, abs_of_nonpos (sub_nonpos.2 (inv_le_one_of_one_le₀ one)), neg_sub]
    exact mul_le_mul (Real.one_sub_inv_le_log_of_pos ht) l (GaussianFoundations.Flag.norm_nonneg _) (Real.log_nonneg one)
  have := dist_avg_le hs' (h.comp (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul t⁻¹)) h fun v e => d _ (k v e)
  rw [avg_dil C hs' (inv_pos.2 ht), inv_mul_cancel_left₀ ht.ne'] at this
  rw [mul_div_cancel_right₀ _ hs.ne', abs_of_nonneg (Real.log_nonneg one)]
  linarith [d _ (size_avg_le hs h k), dist_triangle_left (w.avg s C) (w.avg (t * s) C) ((t⁻¹ : ℝ) • w.avg s C)]

end ShtukaTheory.Positive.Means
