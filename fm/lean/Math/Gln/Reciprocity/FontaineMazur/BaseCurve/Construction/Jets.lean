import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Arcs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.SmallSubspaces
import Gln.Reciprocity.FontaineMazur.WeilPairing.Approximation

open MeasureTheory Real Filter Topology MetricLattice

namespace FontaineMazurTheory.BaseCurve

open Weil FirstCurve

variable {D D' ν : ℝ → ℝ} {a b s ε : ℝ}

theorem isLowStep_sup (h : IsLowStep D) (h' : IsLowStep D') : IsLowStep (D ⊔ D') :=
  ⟨h.1.sup h'.1, le_sup_of_le_left h.2, fun u => sup_le (h.3 u) (h'.3 u)⟩

theorem isLowStep_inf (h : IsLowStep D) (h' : IsLowStep D') : IsLowStep (D ⊓ D') :=
  ⟨h.1.inf h'.1, le_inf h.2 h'.2, fun u => inf_le_of_left_le (h.3 u)⟩

theorem exists_step_near (hν : Regular ν) (h0 : 0 ≤ ν) (pos : 0 < ε) :
    ∃ D, IsStep D ∧ 0 ≤ D ∧ D ≤ ν ∧ ∫ u, |D u - ν u| ≤ ε ∧ deg ν - ε ≤ deg D := by
  obtain ⟨F, hF, lim⟩ := hν.exists_step_below h0
  obtain ⟨n, near⟩ := ((lim.tendsto_integral_abs.eventually_le_const pos).and
    (lim.tendsto_deg.eventually_const_le (sub_lt_self _ pos))).exists
  exact ⟨F n, (hF n).1, (hF n).2.1, (hF n).2.2, near⟩

theorem IsDivisor.exists_lowStep_near (hD : IsDivisor D) (le : ∀ u, D u ≤ 1 / 2) (ε : ℝ) (pos : 0 < ε) :
    ∃ T, IsLowStep T ∧ IsDivisor T ∧ ∫ u, |T u - D u| ≤ ε := by
  obtain ⟨T, test, h0, near⟩ := hD.exists_test_near (half_pos pos)
  obtain ⟨F, step, F0, -, near', -⟩ := exists_step_near test.regular h0 (half_pos pos)
  have hF := IsDivisor.of_regular step.regular F0
  have low : IsLowStep fun u => min (F u) (1 / 2) :=
    ⟨step.comp (min · (1 / 2)) (by simp), fun u => le_min (F0 u) one_half_pos.le, fun _ => min_le_right ..⟩
  have div := isDivisor_of_isLowStep low
  refine ⟨_, low, div, (integral_mono (div.integrable_abs_sub hD) (hF.integrable_abs_sub hD) fun u => ?_).trans ?_⟩
  · simpa only [min_eq_left (le u)] using abs_inf_sub_inf_le_abs (F u) (D u) (1 / 2)
  · linarith [hF.integral_triangle (.of_isTest test h0) hD]

theorem lowStep_induction {C : (ℝ → ℝ) → Prop} (period : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ a, C (s • block a (a + log 2)))
    (sup : ∀ {D D'}, IsLowStep D → IsLowStep D' → C D → C D' → C (D ⊔ D'))
    (inf : ∀ {D D'}, IsLowStep D → IsLowStep D' → deg (D ⊔ D') ≤ 1 → C D → C D' → C (D ⊓ D'))
    (hD : IsLowStep D) : C D := by
  have two : 0 < log 2 := log_pos one_lt_two
  have short {s a b} (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 2)) (le : b ≤ a + log 2) : C (s • block a b) := by
    have low (a : ℝ) := isLowStep_block hs.1.le hs.2 a (a + log 2)
    have div (a : ℝ) := isDivisor_of_isLowStep (low a)
    have small (a : ℝ) : deg (s • block a (a + log 2)) ≤ 1 / 2 := by
      rw [deg_smul, deg_block (by linarith)]; nlinarith [hs.2, log_two_lt_d9]
    convert inf (low a) (low (b - log 2)) (by linarith [(div a).deg_inf_add_deg_sup (div (b - log 2)),
      ((div a).inf (div (b - log 2))).deg_nonneg, small a, small (b - log 2)]) (period s hs _) (period s hs _) using 1
    ext u; have := hs.1
    simp only [Pi.inf_apply, Pi.smul_apply, block_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]; grind
  have zero : C 0 := by simpa [block_eq_zero] using short (a := 0) (b := 0) ⟨one_half_pos, le_rfl⟩ (by linarith)
  have long {s : ℝ} (h0 : 0 ≤ s) (le : s ≤ 1 / 2) (a b : ℝ) : C (s • block a b) := by
    rcases h0.eq_or_lt with rfl | pos
    · simpa
    obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / log 2)
    rw [div_le_iff₀ two] at hn
    induction n generalizing b with
    | zero => exact short ⟨pos, le⟩ (by push_cast at hn; linarith)
    | succ n ih =>
      convert sup (isLowStep_block h0 le _ _) (isLowStep_block h0 le _ _) (ih (b - log 2) (by push_cast at hn; linarith))
        (short (a := max a (b - log 2)) (b := b) ⟨pos, le⟩ (by grind)) using 1
      ext u
      simp only [Pi.sup_apply, Pi.smul_apply, block_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      clear * - pos two; grind
  refine (hD.1.induction_cells (P := fun D => IsLowStep D ∧ C D)
    ⟨⟨.zero, le_rfl, fun _ => one_half_pos.le⟩, zero⟩ fun A a b _ _ vanish hA => ?_).2
  have h0 : 0 ≤ D b := hD.2 b
  have low := isLowStep_block h0 (hD.3 b) a b
  have eq := add_sup_add_of_disjoint (L := 0) hA.1.2 low.2 fun u =>
    (lt_or_ge a u).imp (vanish u) fun le => by simp [block_apply, le.not_gt]
  simp only [zero_add] at eq
  exact eq ▸ ⟨isLowStep_sup hA.1 low, sup hA.1 low hA.2 (long h0 (hD.3 b) a b)⟩

namespace Jets

variable {Λ Λ' : DepthSpace} {E : Bundle Λ} {F : Bundle Λ'} {P : PrimeDepths Λ} {c : Scales ℕ} {φ : DepthHom Λ Λ'}
  (X : RoughJets E P c)

theorem tendsto_val_sup (h : IsLowStep D) (h' : IsLowStep D') :
    Tendsto (fun n => val (X.J D n ⊔ X.J D' n) / val (X.span n)) c.filter (𝓝 (min 1 (deg (D ⊔ D')))) :=
  (X.tendsto_val (isLowStep_sup h h')).congr_dist <| squeeze_zero (fun _ => dist_nonneg) (fun n => by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (X.val_span_pos n)]
    exact div_le_div_of_nonneg_right (abs_val_sub_val_le _ _) (X.val_span_pos n).le) (X.tendsto_sup h h')

theorem tendsto_relVal (h : IsLowStep D) (h' : IsLowStep D') :
    Tendsto (fun n => relVal (X.J D n) (X.J D' n) / val (X.span n)) c.filter
      (𝓝 (min 1 (deg (D ⊔ D')) - min 1 (deg D'))) := by
  simpa only [relVal_eq_val_sup_sub, sub_div] using (tendsto_val_sup X h h').sub (X.tendsto_val h')

theorem eventually_dist_le (h : IsLowStep D) (h' : IsLowStep D') (pos : 0 < ε) :
    ∀ᶠ n in c.filter, dist (X.J D n) (X.J D' n) / val (X.span n) ≤ (∫ u, |D u - D' u|) + ε := by
  simp only [dist_eq_relVal_add_relVal, add_div]
  refine ((tendsto_relVal X h h').add (tendsto_relVal X h' h)).eventually_le_const ?_
  have eq (x : ℝ) : min 1 x = 1 - max (1 - x) 0 := by grind
  simp only [eq, sup_comm D']
  linarith [(isDivisor_of_isLowStep h).dim_gap_le (isDivisor_of_isLowStep h') 1]

theorem tendsto_inf (h : IsLowStep D) (h' : IsLowStep D') (le : deg (D ⊔ D') ≤ 1) :
    Tendsto (fun n => dist (X.J (D ⊓ D') n) (X.J D n ⊓ X.J D' n) / val (X.span n)) c.filter (𝓝 0) := by
  have i := isLowStep_inf h h'
  have d := isDivisor_of_isLowStep h
  have d' := isDivisor_of_isLowStep h'
  have lim := (((tendsto_relVal X i h).add (tendsto_relVal X i h')).const_mul 2).add
    (((X.tendsto_val h).sub (tendsto_relVal X h h')).sub (X.tendsto_val i))
  have eq {A} (hA : IsDivisor A) (below : A ≤ D ⊔ D') := min_eq_right ((hA.deg_mono (d.sup d') below).trans le)
  rw [sup_of_le_right (inf_le_left : D ⊓ D' ≤ D), sup_of_le_right (inf_le_right : D ⊓ D' ≤ D'), eq d le_sup_left,
    eq d' le_sup_right, eq (d.inf d') inf_le_sup, min_eq_right le] at lim
  refine squeeze_zero (fun n => div_nonneg dist_nonneg (X.val_span_pos n).le) (fun n => ?_)
    (lim.mono_right (congrArg 𝓝 (by linarith [d.deg_inf_add_deg_sup d'])).le)
  simp only [← add_div, ← sub_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (X.val_span_pos n).le
  have := relVal_inf_le (X.J (D ⊓ D') n) (X.J D n) (X.J D' n)
  simp only [dist_eq_val_add_sub, relVal] at this ⊢
  linarith

variable (Z : Zoom c (fun n => val (X.span n)) X.span F φ)

theorem exists_near_balanced (hν : IsBalancedDivisor ν) (le : ∀ u, ν u ≤ 1 / 2) (pos : 0 < deg ν) (lt : deg ν < 1)
    (hε : 0 < ε) : ∃ T T', Z.Lim T T' ∧ T'.DegGE (-((1 - deg ν) * wt ν + ε)) ∧ ∀ D, IsLowStep D →
      ∀ᶠ n in c.filter, dist (X.J D n) (T n) / val (X.span n) ≤ (∫ u, |D u - ν u|) + 5 * ε := by
  obtain ⟨T, below, holds, bound⟩ := X.exists_balanced hν pos lt hε
  obtain ⟨T', lim, ge⟩ := Z.exists_of_degGE (a := -((1 - deg ν) * wt ν + ε)) (.of_forall below)
    (bound.mono fun n h => by simpa only [neg_mul] using h.2)
  obtain ⟨A, step, A0, under, near, large⟩ := exists_step_near hν.regular hν.nonneg hε
  have low : IsLowStep A := ⟨step, A0, fun u => (under u).trans (le u)⟩
  refine ⟨T, T', lim, ge, fun D hD => ?_⟩
  filter_upwards [eventually_dist_le X hD low hε, bound, (holds A low under).eventually_le_const (u := ε / 4) (by positivity),
    (X.tendsto_val low).eventually_const_le (u := deg ν - 3 * ε / 2) (lt_min (by linarith) (by linarith))]
    with n h₁ h₂ h₃ h₄
  have unit := X.val_span_pos n
  have := (isDivisor_of_isLowStep hD).integral_triangle (.of_regular hν.regular hν.nonneg) (isDivisor_of_isLowStep low)
  rw [integral_abs_sub_comm ν] at this
  replace h₁ := h₁.trans (show _ ≤ (∫ u, |D u - ν u|) + 2 * ε by linarith)
  simp only [div_le_iff₀ unit, le_div_iff₀ unit, relVal] at h₁ h₃ h₄ ⊢
  linarith [dist_triangle (X.J D n) (X.J A n) (T n), dist_eq_val_add_sub (X.J A n) (T n), h₂.1]

theorem exists_lim (D : ℝ → ℝ) (hD : IsLowStep D) : ∃ T, Z.Lim (X.J D) T := by
  refine lowStep_induction (C := fun D => ∃ T, Z.Lim (X.J D) T) (fun s hs a => ?_)
    (fun h h' ⟨_, l⟩ ⟨_, l'⟩ => Z.exists_of_tendsto (X.le_span _) (Z.sup l l') (X.tendsto_sup h h'))
    (fun h h' le ⟨_, l⟩ ⟨_, l'⟩ => Z.exists_of_tendsto (X.le_span _) (Z.inf l l') (tendsto_inf X h h' le)) hD
  refine Z.exists_of_approx (.of_forall (X.le_span _)) fun ε pos => ?_
  obtain ⟨ν, hν, deg_eq, le, near⟩ := exists_balanced_near_block a pos
  obtain ⟨T, T', lim, -, close⟩ := exists_near_balanced X Z (ε := ε / 10) (hν.smul hs.1.le)
    (fun u => (mul_le_of_le_one_right hs.1.le (le u)).trans hs.2)
    (by rw [deg_smul, deg_eq]; exact mul_pos hs.1 (log_pos one_lt_two))
    (by rw [deg_smul, deg_eq]; nlinarith [hs.1, hs.2, log_two_lt_d9]) (by positivity)
  refine ⟨T, T', lim, (close _ (isLowStep_block hs.1.le hs.2 _ _)).mono fun n h => h.trans ?_⟩
  rw [integral_abs_sub_comm]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hs.1, integral_const_mul]
  nlinarith [hs.1, hs.2]

end Jets

end FontaineMazurTheory.BaseCurve
