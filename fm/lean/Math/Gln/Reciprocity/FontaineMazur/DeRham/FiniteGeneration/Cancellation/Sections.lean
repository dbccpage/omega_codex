import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Cancellation.CollidingPoints
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors

noncomputable section

open MeasureTheory Real Set MetricLattice RealFiltration
open scoped CatZeroCone

namespace FontaineMazurTheory.DeRham.Generation.Cancel

open Bundle Bundle.Sub Cover

variable {Λ : DepthSpace} {E W B : Bundle Λ} {K : Type} [Group K] [SheetGroup K] [Fintype K] {P : PrimeDepths Λ}
  {law : FrobeniusLaw K} {V : Cover.Places P law} {S : (Pt K → ℝ) → E.Sub} {D : Pt K → ℝ} {c d e τ θ : ℝ} {q j : ℕ}

abbrev quarter (u : ℝ) : Set ℝ := Ico u (u + 1 / 4)

def block (u c : ℝ) : ℝ → ℝ := (quarter u).indicator fun _ => c

theorem isDivisor_block (u : ℝ) (hc : 0 ≤ c) : BaseCurve.IsDivisor (block u c) :=
  ⟨indicator_nonneg fun _ _ => hc, (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))⟩

theorem deg_block (u c : ℝ) : Weil.deg (block u c) = c / 4 := by
  simp [Weil.deg, block, integral_indicator, div_eq_inv_mul]

open Classical in
theorem smul_cell (u c : ℝ) (κ : K) (x : Pt K) :
    (c • cell (quarter u) κ) x = if x.sheet = κ then block u c x.u else 0 := by
  simp only [cell, block, indicator_apply, Pi.smul_apply, mem_setOf_eq]
  split_ifs <;> simp_all

theorem sum_cell (u c : ℝ) : ∑ κ : K, c • cell (quarter u) κ = base (block u c) := by
  ext x
  simp only [Finset.sum_apply, smul_cell]
  classical
  simp [base]

theorem isDivisor_cell (u : ℝ) (κ : K) : IsDivisor (cell (quarter u) κ) := by
  refine ⟨indicator_nonneg fun _ _ => zero_le_one, ?_⟩
  refine (((isDivisor_block u zero_le_one).base (K := K)).integrable.indicator
    (isClosed_eq Pt.continuous_sheet (continuous_const (y := κ))).measurableSet).congr (.of_forall fun x => ?_)
  rw [← one_smul ℝ (cell _ κ), smul_cell]
  rfl

theorem half_lt_mul_log (hq : q.Prime) {m : ℝ} (hm : 1 ≤ m) : 1 / 2 < m * log q := by
  nlinarith [log_two_gt_d9, log_le_log two_pos (show (2 : ℝ) ≤ q from mod_cast hq.two_le)]

theorem apart_block (hq : q.Prime) (u c c' : ℝ) : BaseCurve.Apart q (block (u - 1 / 4) c) (block u c') := by
  intro v m
  by_contra! both
  obtain ⟨h₁, h₂⟩ := mem_of_indicator_ne_zero both.1
  obtain ⟨h₃, h₄⟩ := mem_of_indicator_ne_zero both.2
  have pos : (0 : ℝ) < m := pos_of_mul_pos_left (by linarith) (log_natCast_nonneg q)
  linarith [half_lt_mul_log hq (m := m) (mod_cast (Int.cast_pos.1 pos : 0 < m))]

variable (h : IsPrecurve V d S) (t : Tensor E W B)
include h

theorem smul_anti (hD : IsDivisor D) (hc : 0 ≤ c) (le : c ≤ τ) : S (τ • D) ≤ S (c • D) :=
  h.anti (hD.smul hc) (hD.smul (hc.trans le)) fun x => mul_le_mul_of_nonneg_right le (hD.nonneg x)

theorem condition_le_sup (hD : IsDivisor D) (y : RealFiltration W.Sub) (σ : ℝ) :
    condition t S D y ≤ t.left (S (max σ 0 • D)) ⊔ t.right (y.step (-σ)) :=
  iSup₂_le fun s hs => (le_total σ s).elim
    (fun le => le_sup_of_le_left (inf_le_of_left_le
      (OrderHomClass.mono t.left (smul_anti h hD (le_max_right ..) (max_le le hs)))))
    fun le => le_sup_of_le_right (inf_le_of_right_le (OrderHomClass.mono t.right (y.antitone_step (neg_le_neg le))))

theorem condition_scalar (hD : IsDivisor D) (hτ : 0 ≤ τ) : condition t S D (const (-τ)) = t.left (S (τ • D)) := by
  refine le_antisymm (iSup₂_le fun s _ => ?_) (le_iSup₂_of_le τ hτ (by simp [step_const]))
  by_cases le : τ ≤ s
  · exact inf_le_of_left_le (OrderHomClass.mono t.left (smul_anti h hD hτ le))
  · simp [step_const, le]

variable (good : law.Good q) (hj : 1 ≤ j) (pos : 0 < θ) (hτ : 0 ≤ τ) (room : τ / 4 < d) (u : ℝ)
include good hj pos hτ room

theorem red_inf_le (g κ : K) (σ : ℝ) :
    (S (max σ 0 • cell (quarter u) κ) ⊓ S (max (τ + θ - σ) 0 • cell (quarter (u + j * log q)) (g ^ j * κ))).red
      ((θ * exp u) • V.above q {g}) ≤ (S (τ • cell (quarter u) κ)).red ((θ * exp u) • V.above q {g}) := by
  have ψ := isDivisor_cell u κ
  have ψ' := isDivisor_cell (u + j * log q) (g ^ j * κ)
  have far := half_lt_mul_log good.1 (m := j) (mod_cast hj)
  obtain le | le := le_total τ (max σ 0)
  · exact red_mono (inf_le_of_left_le (smul_anti h ψ hτ le)) _
  have split : max σ 0 • cell (quarter u) κ + (τ - max σ 0) • cell (quarter u) κ = τ • cell (quarter u) κ := by module
  rw [← h.map_add (ψ.smul (le_max_right ..)) (ψ'.smul (le_max_right ..)) fun x => by
    simp only [smul_cell, block, indicator_apply, mem_Ico]; grind, ← split]
  refine h.fermat (j := j) good (by omega) (by positivity) (measurableSet_singleton g) (ψ.smul (le_max_right ..))
    (ψ'.smul (le_max_right ..)) (ψ.smul (sub_nonneg.2 le)) ?_ ?_
  · refine .of_le_base ?_ (isDivisor_block u hτ).integrable (by rwa [deg_block])
    rw [split, ← sum_cell]
    exact Finset.single_le_sum (fun κ _ => ((isDivisor_cell u κ).smul hτ).nonneg) (Finset.mem_univ κ)
  · rintro g rfl x hx
    obtain ⟨⟨ge, lt⟩, rfl⟩ := mem_of_indicator_ne_zero (right_ne_zero_of_mul hx.ne')
    have low : exp u ≤ min x.freq (Pt.frob q g ^ (j : ℤ) * x).freq :=
      le_min (exp_le_exp.2 ge) (exp_le_exp.2 (by simp; linarith))
    rw [smul_cell, smul_cell, if_pos rfl, if_pos (by simp), block, block, indicator_of_mem (mem_Ico.2 ⟨ge, lt⟩),
      indicator_of_mem (by constructor <;> simp <;> linarith)]
    grw [← low, mul_div_cancel_right₀ _ (exp_ne_zero u)]
    linarith [le_max_left σ 0, le_max_left (τ + θ - σ) 0]

theorem exists_val_sections_le [IsSpace W] (apart : IsLoss t S d (P q) 0 0) {g : K} (place : 0 < V.above q {g})
    (within : V.above q {g} ≤ P q) {y y' : K → RealFiltration W.Sub} (hy : ∀ κ, HtLE (y κ) 0) (hy' : ∀ κ, HtLE (y' κ) 0)
    (le : ∀ κ, y κ ≤ const 0) (le' : ∀ κ, y' κ ≤ const 0)
    (small : ∀ κ, val ((y κ ∔ y' (g ^ j * κ)).step (-(τ + θ) - θ)) ≤ e) :
    ∃ L : Pt K → ℝ, IsDivisor L ∧ (∀ x, u ≤ x.u → L x = 0) ∧ Cover.deg L - d = -(τ / 4) ∧
      d * val (t.left (S L) ⊓ (sections t S (quarter u) y ⊓ sections t S (quarter (u + j * log q)) y')) ≤ τ / 4 * e := by
  have hL := isDivisor_block (u - 1 / 4) (c := 4 * d - τ) (by linarith)
  have hD := isDivisor_block u hτ
  have ψ (κ : K) := (isDivisor_cell u κ).smul hτ
  refine ⟨_, hL.base, fun x hx => by simp [base, block, hx.not_gt], by rw [deg_base, deg_block]; ring, ?_⟩
  have fermat := red_inf_le h good hj pos hτ room u g
  have depth : 0 < θ * exp u := by positivity
  have hδ : 0 < (θ * exp u) • V.above q {g} := 
    (smul_nonneg depth.le place.le).lt_of_ne' (smul_ne_zero depth.ne' place.ne')
  have deeper := smul_le_smul_of_nonneg_left within depth.le
  generalize (θ * exp u) • V.above q {g} = δ at fermat hδ deeper
  have mass : 0 < size δ := size_pos hδ
  have hd := h.pos
  set U := sections t S (quarter u) y ⊓ sections t S (quarter (u + j * log q)) y'
  have sheet (κ : K) : d * lengthMod δ U (t.left (S (τ • cell (quarter u) κ))) ≤
      size δ * (Cover.deg (τ • cell (quarter u) κ) * e) := by
    have red := red_le_sup_coneAdd t hδ (U := U) (C := S (τ • cell (quarter u) κ)) (τ := τ + θ) pos (hy κ)
      (hy' (g ^ j * κ)) (le _) (le' _) fun σ => by
      have sup (C : E.Sub) (X : W.Sub) := (contact_eq_zero_iff_sup hδ.le).1 (t.contact_left_right (S := C) (T := X) hδ.le)
      grw [sup, ← t.red_left_le (fermat κ σ), ← sup, t.left_inf_sup_right]
      refine red_mono (inf_le_inf ?_ ?_) δ
      · exact (Finset.inf_le (Finset.mem_univ κ)).trans ((condition_le_sup h t (isDivisor_cell ..) _ σ).trans
          (sup_le_sup_left (OrderHomClass.mono t.right le_sup_left) _))
      · exact (Finset.inf_le (Finset.mem_univ (g ^ j * κ))).trans ((condition_le_sup h t (isDivisor_cell ..) _ _).trans
          (sup_le_sup_left (OrderHomClass.mono t.right (by rw [neg_sub]; exact le_sup_right)) _))
    have length := (relVal_mono red le_rfl).trans_eq (lengthMod_of_ge hδ.le le_sup_left)
    rw [t.val_sup, t.val_left, h.dim_eq] at length
    have := mul_le_mul (sub_le_comm.1 (h.le_val (ψ κ))) (small κ) (CompleteMetricLattice.val_nonneg _)
      (integral_nonneg (ψ κ).nonneg)
    rw [lengthMod]
    linear_combination d * length + size δ * this
  have joint := apart (y := fun _ => const (-τ)) (u := u) (r := 1 / 4) (δ := θ * exp u) hτ
    (fun _ => ⟨le_rfl, translate_le_translate le_rfl (by linarith)⟩) (by norm_num) (by norm_num) (by linarith) (by simpa)
  simp only [zero_div, zero_mul, Pi.zero_apply, sub_self, intervalIntegral.integral_zero, mul_zero, mul_eq_zero, hd.ne',
    false_or, sheetContact, condition_scalar h t (isDivisor_cell u _) hτ] at joint
  have all : d * lengthMod δ U (t.left (S (base (block u τ)))) ≤ size δ * (τ / 4 * e) := by
    rw [← deg_block u τ, ← deg_base (K := K), ← sum_cell, deg_sum fun κ _ => (ψ κ).integrable,
      h.map_sum (fun κ _ => ψ κ) fun κ _ κ' _ ne x => by simp only [smul_cell]; grind, map_finset_inf]
    grw [Function.comp_def, lengthMod_inf_le_sum joint hδ.le deeper, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun κ _ => sheet κ
  have none := h.unramified_base (L := 0) good.1 ⟨le_rfl, integrable_zero ..⟩ hL hD depth (apart_block good.1 _ _ _)
  rw [zero_add, zero_add] at none
  have bot : S (base (block (u - 1 / 4) (4 * d - τ))) ⊓ S (base (block u τ)) = ⊥ := by
    rw [← h.map_add hL.base hD.base fun x => by simpa [base] using apart_block good.1 u (4 * d - τ) τ x.u 0, ← base_add]
    exact h.base_eq_bot (hL.integrable.add hD.integrable) (add_nonneg hL.nonneg hD.nonneg)
      (by rw [Weil.deg, integral_add' hL.integrable hD.integrable, ← Weil.deg, ← Weil.deg, deg_block, deg_block]; linarith)
  generalize S (base (block (u - 1 / 4) (4 * d - τ))) = X, S (base (block u τ)) = Y at bot none all ⊢
  have last := lengthMod_inf_le hδ.le (t.left X ⊓ U) (t.left X) (t.left Y)
  grw [← map_inf, bot, map_bot, lengthMod_of_ge hδ.le bot_le, lengthMod_of_le inf_le_left, contact_mono hδ.le deeper,
    t.contact_left, none, CompleteMetricLattice.val_bot, lengthMod_mono le_rfl inf_le_right le_rfl] at last
  exact le_of_mul_le_mul_left (by linear_combination d * last + all) mass

end FontaineMazurTheory.DeRham.Generation.Cancel
