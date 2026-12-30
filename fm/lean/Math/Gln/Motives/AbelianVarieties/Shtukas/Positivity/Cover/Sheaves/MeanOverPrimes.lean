import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.MarkingSections
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.CoverAveragesOneIndex
import Gln.Motives.AbelianVarieties.Shtukas.Galois.PrimeIntervalSum
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Sheaves
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter
open AbelianMotives (Z kappa logPrime QGroup)

def win (x : ℝ) : Finset Nat.Primes := (Galois.window ∅ x).subtype Nat.Prime

theorem mem_window_iff₂ {x : ℝ} {q : Nat.Primes} : q ∈ win x ↔ q.val ∈ Galois.window ∅ x := Finset.mem_subtype

def wt (q : Nat.Primes) : ℝ := Real.log q.val / q.val

theorem prime_pos (q : Nat.Primes) : (0 : ℝ) < q.val := mod_cast q.2.pos

theorem logPrime_eq (q : Nat.Primes) : logPrime q = Real.log q.val := rfl

theorem wt_pos (q) : 0 < wt q := div_pos (Real.log_pos (mod_cast q.2.one_lt)) (prime_pos q)

theorem mem_primeWindow_iff {x : ℝ} (h : 0 < x) {q : Nat.Primes} : q ∈ win x ↔ logPrime q ∈ Icc (Real.log x) (Real.log x + 1 / 2) := by
  rw [mem_window_iff₂, Galois.mem_window, mem_Icc, logPrime_eq, Real.log_le_log_iff h (prime_pos q),
    Real.log_le_iff_le_exp (prime_pos q), Real.exp_add, Real.exp_log h, mul_comm]
  simp [q.2]

section Primes
variable {ε P : ℝ} (hε : 0 < ε)
include hε

theorem short_sum (h : P ∈ Icc 0 2) : ∀ᶠ a in atTop, ∀ s : Finset Nat.Primes, (∀ q ∈ s, logPrime q ∈ Icc a (a + P)) →
    (∀ q, logPrime q ∈ Ioo a (a + P) → q ∈ s) → |∑ q ∈ s, wt q - P| ≤ ε := by
  obtain ⟨C, -, k⟩ := sum_pWeight
  have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (r := 5) (by norm_num))).const_mul C
  filter_upwards [this.eventually_le_const (u := ε) (by simpa), eventually_ge_atTop 0] with a small a0 s u v
  have := k a (a + P) s ∅ a0 (by linarith [h.1]) (by linarith [h.2]) u fun q _ l r => v q ⟨l, r⟩
  simp only [add_sub_cancel_left, Finset.sum_empty, zero_mul, add_zero] at this
  exact this.trans small

theorem eventually_sum_window_sub_half_le : ∀ᶠ x in atTop, |∑ q ∈ win x, wt q - 1 / 2| ≤ ε := by
  filter_upwards [Real.tendsto_log_atTop.eventually (short_sum hε (P := 1 / 2) (by norm_num)), eventually_gt_atTop 0] with x h x0
  exact h _ (fun _ => (mem_primeWindow_iff x0).1) fun _ k => (mem_primeWindow_iff x0).2 (Ioo_subset_Icc_self k)

theorem long_sum (h : 0 < P) : ∀ᶠ a in atTop, ∀ s : Finset Nat.Primes, (∀ q, logPrime q ∈ Ioo a (a + P) → q ∈ s) →
    (1 - ε) * P ≤ ∑ q ∈ s, wt q := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt P
  have n0 := h.trans hn
  obtain ⟨b, b0, b1, rfl⟩ : ∃ b, 0 < b ∧ b ≤ 2 ∧ P = n * b := ⟨P / n, by positivity, by rw [div_le_iff₀ n0]; linarith, by field_simp⟩
  filter_upwards [eventually_forall_ge_atTop.2 (short_sum (mul_pos hε b0) ⟨b0.le, b1⟩)] with a k
  clear hn n0 h
  induction n with
  | zero => exact fun s _ => by simpa using Finset.sum_nonneg fun q _ => (wt_pos q).le
  | succ n ih =>
    intro s hs
    push_cast at hs ⊢
    have : 0 ≤ n * b := by positivity
    rw [← Finset.sum_filter_add_sum_filter_not s fun q => logPrime q ∈ Icc (a + n * b) (a + n * b + b)]
    have u := k (a + n * b) (by linarith) (s.filter fun q => logPrime q ∈ Icc (a + n * b) (a + n * b + b))
      (fun q m => (Finset.mem_filter.1 m).2)
      fun q m => Finset.mem_filter.2 ⟨hs q ⟨by linarith [m.1], by linarith [m.2]⟩, Ioo_subset_Icc_self m⟩
    have v := ih (s.filter fun q => logPrime q ∉ Icc (a + n * b) (a + n * b + b))
      fun q m => Finset.mem_filter.2 ⟨hs q ⟨m.1, by linarith [m.2]⟩, fun l => m.2.not_ge l.1⟩
    linarith [(abs_le.1 u).1]

end Primes

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p : Nat.Primes} {N : OpenNormalSubgroup GalQ} {S : Stage X k p N}
  {Ω : Type} [Finite Ω] [Nonempty Ω] {α β γ : Type*} {x s : ℝ} {N' : Subgroup GalQ}

theorem char_stagePlace_eq_val {q} (y : S.Pl q) : 𝒲.char (S.pl y) = q.val := S.charPlace _

theorem measurable_char : Measurable 𝒲.char := 𝒲.law.measurable.fst

variable (S) in
theorem measurePreserving_pl (q : Nat.Primes) : MeasurePreserving S.pl (S.law q) (𝒲.above q.val) := S.measurePreservingPlace q

theorem simple₂ {C : X.Γ → α} {C' : X.Γ → β} (h : X.Simple N' C) (h' : X.Simple N' C') (f : α → β → γ) :
    X.Simple N' fun z => f (C z) (C' z) := inf_idem N' ▸ (h.pair h').comp fun a => f a.1 a.2

theorem integrable_simple {f : X.Γ → ℝ} (h : X.Simple N' f) (q) : Integrable (fun y => f (X.lab (S.pl y))) (S.law q) := by
  obtain ⟨B, k⟩ := h.finite.isBounded.exists_norm_le
  have m : Measurable fun ω => f (X.lab ω) := fun A _ => h.measurableSet_simple_colour (· ∈ A)
  exact .of_bound (m.comp (measurePreserving_pl S q).measurable).aestronglyMeasurable B (.of_forall fun _ => k _ ⟨_, rfl⟩)

theorem large_of_mem (hx : X.q₀ ≤ x) {q : ℕ} (h : q ∈ Galois.window ∅ x) : X.q₀ ≤ q :=
  mod_cast hx.trans (Galois.mem_window.1 h).2.2.1

theorem step_ite_mem_window [Zero α] (hx : X.q₀ ≤ x) {C : ℕ → X.Γ → α} (h : ∀ q, X.Simple N' (C q)) :
    X.Step fun ω => if 𝒲.char ω ∈ Galois.window ∅ x then C (𝒲.char ω) (X.lab ω) else 0 :=
  ⟨_, N', C, fun _ m => ⟨(Galois.mem_window.1 m).1, large_of_mem hx m⟩, h, fun _ => rfl⟩

variable (X) in
def depths (x s : ℝ) (C : ℝ → X.Γ → 𝒲.Flag Ω) (ω : 𝒲.Place) : 𝒲.Flag Ω :=
  if 𝒲.char ω ∈ Galois.window ∅ x then ((s * (Real.log (𝒲.char ω) / 𝒲.char ω) : ℝ) • C (𝒲.char ω / x) (X.lab ω)) else 0

variable {C C' : ℝ → X.Γ → 𝒲.Flag Ω}

theorem mean_eq : X.mean x s C = ((s⁻¹ : ℝ) • X.hn (depths X x s C)) := rfl

theorem step_depths (hx : X.q₀ ≤ x) (h : ∀ u, X.Simple N' (C u)) : X.Step (depths X x s C) :=
  step_ite_mem_window hx (C := fun q θ => ((s * (Real.log q / q) : ℝ) • C (q / x) θ)) fun _ => (h _).comp _

variable (me : X.Means) (hx : X.q₀ ≤ x) (hs : 0 < s) (h : ∀ u, X.Simple N' (C u)) (h' : ∀ u, X.Simple N' (C' u))

include hx in
variable (S) in
theorem integral_window_eq_sum {f : ℕ → X.Γ → ℝ} (h : ∀ q, X.Simple N' (f q)) :
    ∫ ω, (if 𝒲.char ω ∈ Galois.window ∅ x then f (𝒲.char ω) (X.lab ω) else 0) =
      ∑ q ∈ win x, ∫ y, f q.val (X.lab (S.pl y)) ∂S.law q := by
  have i := (step_ite_mem_window hx h).integrable
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ q ∈ win x, {ω | 𝒲.char ω = q.val}),
    integral_biUnion_finset (win x) (s := fun q => {ω | 𝒲.char ω = q.val}) (fun q _ => by exact measurable_char (measurableSet_singleton q.val))
      (fun a _ b _ n => Set.disjoint_left.2 fun _ (u : _ = _) (v : _ = _) => n (Subtype.ext (u.symm.trans v)))
      fun _ _ => i.integrableOn]
  · refine Finset.sum_congr rfl fun q m => ?_
    rw [← Preworld.above, ← (measurePreserving_pl S q).map_eq, integral_map (measurePreserving_pl S q).aemeasurable
      (step_ite_mem_window hx h).visible.measurable.aestronglyMeasurable]
    simp only [char_stagePlace_eq_val, mem_window_iff₂.1 m, ↓reduceIte]
  · exact fun ω n => ite_eq_right fun m => n (mem_iUnion₂.2 ⟨⟨_, (Galois.mem_window.1 m).1⟩, mem_window_iff₂.2 m, rfl⟩)

include me hx h h' in
theorem mean_mono (le : ∀ u θ, C u θ ≤ C' u θ) : X.mean x s C ≤ X.mean x s C' :=
  dil_mono _ <| me.harderNarasimhan_mono (step_depths hx h) (step_depths hx h') <| .of_forall fun ω => by
    split_ifs
    exacts [dil_mono _ (le _ _), le_rfl]

include me hx hs h

variable (S) in
theorem len_mean : GaussianFoundations.Flag.mean (X.mean x s C) = ∑ q ∈ win x, wt q * ∫ y, GaussianFoundations.Flag.mean (C (q.val / x) (X.lab (S.pl y))) ∂S.law q := by
  have := integral_window_eq_sum S hx (f := fun q θ => GaussianFoundations.Flag.mean ((s * (Real.log q / q) : ℝ) • C (q / x) θ))
    fun q => (h _).comp fun y => GaussianFoundations.Flag.mean ((s * (Real.log q / q) : ℝ) • y : GaussianFoundations.Flag _)
  rw [mean_eq, GaussianFoundations.Flag.mean_smul _ (by positivity), me.length_harderNarasimhan (step_depths hx h)]
  simp only [depths, apply_ite GaussianFoundations.Flag.mean, GaussianFoundations.Flag.mean_zero]
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [← wt.eq_1, GaussianFoundations.Flag.mean_smul _ (mul_pos hs (wt_pos q)).le, integral_const_mul]
  field_simp

theorem cap_mean (S : Stage X k p N) (cap : ∀ u θ, (C u θ ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) (w : ∑ q ∈ win x, wt q ≤ 1) :
    X.mean x s C ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
  have c (a : ℝ) (_ : ℝ) : X.Simple N' fun _ => (GaussianFoundations.Flag.const a : 𝒲.Flag Ω) := (h 0).comp fun _ => _
  have e (a : ℝ) : X.mean x s (fun _ _ => (GaussianFoundations.Flag.const a : 𝒲.Flag Ω)) = GaussianFoundations.Flag.const ((∑ q ∈ win x, wt q) * a) := by
    have f (q : ℕ) : X.Simple N' fun _ => s * (Real.log q / q) * a := (h 0).comp fun _ => _
    have z : X.hn (fun _ => (0 : 𝒲.Flag Ω)) = 0 := by
      simpa [ColourProbabilityWeights.avg, GaussianFoundations.Flag.one_smul] using Means.avg_zero (Ω := Ω) (w := (ColourProbabilityWeights.nonempty me).some) (s := 1)
    have := me.harderNarasimhan_shift (Ω := Ω) Colours.Step.zero (step_ite_mem_window hx f)
    rw [integral_window_eq_sum S hx f, z] at this
    rw [mean_eq, show depths X x s (fun _ _ => (GaussianFoundations.Flag.const a : 𝒲.Flag Ω)) = fun ω => GaussianFoundations.Flag.shift 0
      (if 𝒲.char ω ∈ Galois.window ∅ x then s * (Real.log (𝒲.char ω) / 𝒲.char ω) * a else 0) from funext fun ω => ?_, this, shift_origin]
    · refine (dil_anchor (by positivity) _).trans (congrArg _ ?_)
      simp only [← wt.eq_1, integral_const, probReal_univ, one_smul, ← Finset.sum_mul, ← Finset.mul_sum]
      field_simp
    · unfold depths
      split_ifs
      exacts [(dil_anchor (by positivity) _).trans (const_eq_shift _), by simp]
  refine ⟨le_trans ?_ (mean_mono me hx (c (-1)) h fun u θ => (cap u θ).1),
    (mean_mono me hx h (c 0) fun u θ => (cap u θ).2).trans ?_⟩
  · rw [e]; exact anchor_mono (by linarith)
  · rw [e, mul_zero]

include h' in
variable (S) in
theorem mean_le {f : ℝ → X.Γ → ℝ} (hf : ∀ u, X.Simple N' (f u))
    (le : ∀ q ∈ win x, ∀ θ, GaussianFoundations.Flag.mean (C (q.val / x) θ) + dist₁ (C (q.val / x) θ) (C' (q.val / x) θ) ≤ f (q.val / x) θ) :
    GaussianFoundations.Flag.mean (X.mean x s C) + dist₁ (X.mean x s C) (X.mean x s C') ≤
      ∑ q ∈ win x, wt q * ∫ y, f (q.val / x) (X.lab (S.pl y)) ∂S.law q := by
  have a (u) := simple₂ (h u) (h' u) (· ⊔ ·)
  have b (u) := simple₂ (h u) (h' u) (· ⊓ ·)
  have u := len_mono (sup_le (mean_mono (s := s) me hx h a fun _ _ => le_sup_left) (mean_mono me hx h' a fun _ _ => le_sup_right))
  have v := len_mono (le_inf (mean_mono (s := s) me hx b h fun _ _ => inf_le_left) (mean_mono me hx b h' fun _ _ => inf_le_right))
  grw [d1_eq_sub, u, ← v, len_mean S me hx hs h, len_mean S me hx hs a, len_mean S me hx hs b, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q m => ?_
  have i (g : _ → _ → ℝ) := integrable_simple (S := S) (simple₂ (h (q.val / x)) (h' (q.val / x)) g) q
  rw [← mul_sub, ← mul_add, ← integral_sub (i fun y z => GaussianFoundations.Flag.mean (y ⊔ z)) (i fun y z => GaussianFoundations.Flag.mean (y ⊓ z)),
    ← integral_add (i fun y _ => GaussianFoundations.Flag.mean y) (i fun y z => GaussianFoundations.Flag.mean (y ⊔ z) - GaussianFoundations.Flag.mean (y ⊓ z))]
  simp only [← d1_eq_sub]
  exact mul_le_mul_of_nonneg_left (integral_mono (i fun y z => GaussianFoundations.Flag.mean y + dist₁ y z) (integrable_simple (hf _) q)
    fun _ => le q m _) (wt_pos q).le

end ShtukaTheory.Positive.Cover.Sheaves
