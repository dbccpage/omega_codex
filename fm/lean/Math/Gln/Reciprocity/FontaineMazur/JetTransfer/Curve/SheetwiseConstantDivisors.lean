import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.Defs
import Gln.Reciprocity.FontaineMazur.Cover.SheetGroup
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation

open Finset Filter Topology MetricLattice CompleteMetricLattice RealFiltration
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {Λ : DepthSpace} {G : Ground Λ} {K : Type} [Group K] [SheetGroup K] [Fintype K] {P : PrimeDepths Λ}
  {law : FrobeniusLaw K} {V : Cover.Places P law} {Q : Form K}

open MeasureTheory

variable {u η d a : ℝ} {t : K → ℝ} {S : (Pt K → ℝ) → G.Sub} {L D D' : Pt K → ℝ} {δ : Λ}

def intervalSheetOrder (u η : ℝ) (t : K → ℝ) (x : Pt K) : ℝ := (Set.Ico u (u + η)).indicator 1 x.u * t x.sheet

theorem isDivisor_intervalSheetOrder (nonneg : 0 ≤ t) : IsDivisor (intervalSheetOrder u η t) :=
  ⟨fun x => mul_nonneg (Set.indicator_nonneg (by simp) _) (nonneg _), Pt.integrable_iff.2 <|
    Integrable.mul_prod ((integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (C := (1 : ℝ)) (by simp)))
      (.of_finite (f := t))⟩

theorem card_mul_deg_band (nonneg : 0 ≤ η) (t : K → ℝ) : Fintype.card K * deg (intervalSheetOrder u η t) = η * ∑ γ, t γ := by
  simp only [Cover.deg, intervalSheetOrder, Pt.integral_mul, SheetGroup.integral_eq_sum, integral_indicator_one measurableSet_Ico,
    Real.volume_real_Ico, add_sub_cancel_left, max_eq_left nonneg]
  field_simp

omit [Group K] [SheetGroup K] [Fintype K] in
theorem cell_Ico_eq_band_single [DecidableEq K] (γ : K) : DeRham.cell (Set.Ico u (u + η)) γ = intervalSheetOrder u η (Pi.single γ 1) := by
  ext x
  by_cases h : x.sheet = γ <;> simp [DeRham.cell, intervalSheetOrder, Set.indicator_apply, h]

theorem isDivisor_cell (u η : ℝ) (γ : K) : IsDivisor (DeRham.cell (Set.Ico u (u + η)) γ) := by
  classical exact cell_Ico_eq_band_single γ ▸ isDivisor_intervalSheetOrder (Pi.single_nonneg.2 zero_le_one)

theorem deg_cell (nonneg : 0 ≤ η) (γ : K) : deg (DeRham.cell (Set.Ico u (u + η)) γ) = η / Fintype.card K := by
  classical
  rw [eq_div_iff (by positivity), mul_comm, cell_Ico_eq_band_single, card_mul_deg_band nonneg]
  simp

theorem admissible_of_deg_lt (h : IsDivisor D) (lt : Fintype.card K * deg D < d) : Admissible d D := by
  refine ⟨fun u => Fintype.card K * ∫ κ, D ⟨u, κ⟩, (Pt.integrable_iff.1 h.integrable).integral_prod_left.const_mul _,
    fun x => ?_, by rwa [Weil.deg, integral_const_mul, ← Pt.integral_eq h.integrable]⟩
  rw [base, SheetGroup.integral_eq_sum, mul_inv_cancel_left₀ (by positivity)]
  exact single_le_sum (f := fun κ => D ⟨x.u, κ⟩) (fun _ _ => h.nonneg _) (mem_univ x.sheet)

theorem inf_cells (h : IsPrecurve V d S) (nonneg : 0 ≤ t) :
    (univ.inf fun γ => S (t γ • DeRham.cell (Set.Ico u (u + η)) γ)) = S (intervalSheetOrder u η t) := by
  classical
  rw [← h.map_sum (fun γ _ => (isDivisor_cell u η γ).smul (nonneg γ)) fun i _ j _ ne x => by
    by_cases e : x.sheet = i <;> simp [DeRham.cell, e, ne]]
  congr 1
  ext x
  simp [cell_Ico_eq_band_single, intervalSheetOrder, Pi.single_apply, mul_comm]

theorem Short.inf_jets (h : IsPrecurve V d S) (ν : ℝ) (nonneg : 0 ≤ t) :
    (univ.inf fun γ => jets ⟨η, d, S⟩ ν γ (t γ)) = S (intervalSheetOrder (log ν) η t) := by
  simpa only [jets, max_eq_left (show 0 ≤ t _ from nonneg _)] using inf_cells h nonneg

theorem Short.isJets (h : IsPrecurve V d S) (ν : ℝ) (pos : 0 < η) (lt : η * (Fintype.card K * a) < d) :
    IsJets a (unit (K := K) ⟨η, d, S⟩) (jets ⟨η, d, S⟩ ν) where
  pos := by have := h.pos; unfold unit; positivity
  antitone γ s s' le := h.anti ((isDivisor_cell ..).smul (le_max_right ..)) ((isDivisor_cell ..).smul (le_max_right ..))
    (smul_le_smul_of_nonneg_right (max_le_max_right _ le) (isDivisor_cell ..).nonneg)
  val_inf t ht := by
    have hD : IsDivisor (intervalSheetOrder (log ν) η t) := isDivisor_intervalSheetOrder fun γ => (ht γ).1
    have eq := h.val_of_admissible hD <| admissible_of_deg_lt hD <| lt.trans_le' <| by
      rw [card_mul_deg_band pos.le]
      gcongr
      simpa using sum_le_sum (s := univ) fun γ _ => (ht γ).2
    have := h.pos
    rw [inf_jets h ν fun γ => (ht γ).1, unit]
    field_simp
    linear_combination (Fintype.card K : ℝ) * eq - card_mul_deg_band (u := log ν) pos.le t

omit [Fintype K] in
theorem prod_add_left (hL : IsTest L) (hD : IsTest D) (hD' : IsTest D') : Q.prod (L + D) D' = Q.prod L D' + Q.prod D D' := by
  have int {L} (hL : IsTest L) : Integrable fun x => Q L x * D' x :=
    ((Q.continuous hL).mul hD'.continuous).integrable_of_hasCompactSupport hD'.hasCompactSupport.mul_left
  simp only [Form.prod, Q.map_add hL hD, add_mul, integral_add (int hL) (int hD)]

theorem contact_le_prod (h : IsCurve V Q d S) (hδ : 0 ≤ δ) (hL : IsDivisor L) (hD : IsTestDivisor D) (hD' : IsTestDivisor D')
    (apart : ∀ x, D x = 0 ∨ D' x = 0) (lt : Fintype.card K * (deg L + deg D + deg D') < d) {E E' : Pt K → ℝ}
    (hE : IsDivisor E) (hE' : IsDivisor E') (le : E ≤ D) (le' : E' ≤ D') :
    d * contact δ (S (L + E)) (S (L + E')) ≤ Q.prod D D' := by
  choose F hF near using fun n : ℕ => hL.exists_test_near (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => ∫ x, |F n x - L x|) atTop (𝓝 0) := squeeze_zero (fun _ => by positivity)
    (by simpa only [abs_sub_comm] using near) tendsto_one_div_add_atTop_nhds_zero_nat
  have limS {E} (hE : IsDivisor E) := h.toIsPrecurve.tendsto (l := atTop) (.of_forall fun n => (hF n).isDivisor.add hE)
    (hL.add hE) (by simpa using lim)
  have limD : Tendsto (fun n => deg (F n)) atTop (𝓝 (deg L)) := tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm
    (fun n => by rw [Cover.deg, Cover.deg, ← integral_sub (hF n).isDivisor.integrable hL.integrable]; exact abs_integral_le_integral_abs) lim
  refine le_of_tendsto ((Filter.Tendsto.contact (tendsto_const_nhds (x := δ)) (limS hE) (limS hE')).const_mul d) ?_
  filter_upwards [(((limD.add_const _).add_const _).const_mul _).eventually_lt_const lt] with n lt
  replace hF := hF n
  generalize F n = M at hF lt
  have h1 := hF.add hD
  have h2 := hF.add hD'
  have h3 := h1.add hD'
  have a3 : Admissible d (M + D + D') := admissible_of_deg_lt h3.isDivisor <| by
    rwa [deg_add h1.isDivisor.integrable hD'.isDivisor.integrable, deg_add hF.isDivisor.integrable hD.isDivisor.integrable]
  have l1 : M + D ≤ M + D + D' := le_add_of_nonneg_right hD'.nonneg
  have l2 : M + D' ≤ M + D + D' := add_le_add_left (le_add_of_nonneg_right hD.nonneg) _
  have sup : S (M + D) ⊔ S (M + D') = S M := by
    rw [← h.toIsPrecurve.map_inf_of_admissible h1.isDivisor h2.isDivisor (a3.mono (sup_le l1 l2))]
    congr 1
    ext x
    rcases apart x with e | e <;> simp [e, show 0 ≤ D x from hD.nonneg x, show 0 ≤ D' x from hD'.nonneg x]
  have li := liouville (h.finDeg h1 (a3.mono l1)) (h.finDeg h2 (a3.mono l2)) hδ
  have mono := contact_le_of_ge hδ (h.toIsPrecurve.anti (hF.isDivisor.add hE) h1.isDivisor (add_le_add_right le _))
    (h.toIsPrecurve.anti (hF.isDivisor.add hE') h2.isDivisor (add_le_add_right le' _))
  have small := mul_le_mul_of_nonneg_left (val_mono (sup_le (h.toIsPrecurve.add_le_left hF.isDivisor hE)
    (h.toIsPrecurve.add_le_left hF.isDivisor hE'))) (size_nonneg hδ)
  rw [sup] at li mono
  rw [← h.toIsPrecurve.map_add_add hF.isDivisor hD.isDivisor hD'.isDivisor apart] at li
  have step {M} (hM : IsTestDivisor M) (adm : Admissible d (M + D')) :
      d * (S (M + D')).deg - d * (S M).deg = Q.prod M D' + Q.prod D' D' / 2 - d * wt D' := by
    have symm {A B} (hA : IsTestDivisor A) (hB : IsTestDivisor B) : Q.prod A B = Q.prod B A := Q.symm hA.1 hB.1
    have int {A : Pt K → ℝ} (hA : IsTestDivisor A) : Integrable fun x : Pt K => x.freq * A x :=
      (Pt.continuous_frequency.mul hA.1.continuous).integrable_of_hasCompactSupport hA.hasCompactSupport.mul_left
    rw [h.deg_eq (hM.add hD') adm, h.deg_eq hM (adm.mono (le_add_of_nonneg_right hD'.nonneg)),
      prod_add_left hM.1 hD'.1 (hM.add hD').1, symm hM (hM.add hD'), symm hD' (hM.add hD'), prod_add_left hM.1 hD'.1 hM.1,
      prod_add_left hM.1 hD'.1 hD'.1, symm hD' hM]
    simp only [wt, Pi.add_apply, mul_add, integral_add (int hM) (int hD')]
    ring
  have := h.pos
  linear_combination d * (li + mono + small) + step h1 a3 - step hF (a3.mono l2) + prod_add_left (Q := Q) hF.1 hD.1 hD'.1

variable (G V Q) in
theorem exists_thin [DecidableEq K] (u a : ℝ) : ∃ C : ℝ, ∀ᶠ d in atTop, ∀ S : (Pt K → ℝ) → G.Sub, IsCurve V Q d S →
    ∀ ⦃δ : Λ⦄ ⦃η t σ : ℝ⦄, 0 ≤ δ → η ∈ Set.Icc 0 1 → 0 ≤ t → 0 ≤ σ → t + σ ≤ a → ∀ s s' : Finset K, Disjoint s s' →
    d * contact δ (S (intervalSheetOrder u η fun γ => t + if γ ∈ s then 0 else σ)) (S (intervalSheetOrder u η fun γ => t + if γ ∈ s' then 0 else σ)) ≤
      C * σ ^ 2 := by
  choose χ hχ _ one inside using fun s : Finset K => Cover.exists_plateau (U := Pt.sheet ⁻¹' (s : Set K))
    (Pt.isometryProd.toHomeomorph.isCompact_preimage.2 ((isCompact_Icc (a := u) (b := u + 1)).prod s.finite_toSet.isCompact))
    ((isOpen_discrete (s : Set K)).preimage Pt.continuous_sheet) fun _ h => h.2
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Finset K × Finset K => Q.prod (χ p.1) (χ p.2)
  obtain ⟨B, hB⟩ := Finite.exists_le fun s => deg (χ s)
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (Fintype.card K * (a + a * B + a * B))] with d lt S h δ η t σ hδ ⟨η0, η1⟩ ht hσ le s s' apart
  have nonneg (s : Finset K) : 0 ≤ fun γ => if γ ∈ s then σ else 0 := fun _ => ite_nonneg hσ le_rfl
  have below (s : Finset K) : intervalSheetOrder u η (fun γ => if γ ∈ s then σ else 0) ≤ σ • χ s := fun x => by
    by_cases m : x.u ∈ Set.Ico u (u + η) ∧ x.sheet ∈ s
    · simp [intervalSheetOrder, m.1, m.2, one s x ⟨⟨m.1.1, show x.u ≤ _ by linarith [m.1.2]⟩, m.2⟩, -Set.mem_Ico]
    · exact le_of_eq_of_le (by rcases not_and_or.1 m with m | m <;> simp [intervalSheetOrder, m, -Set.mem_Ico]) (((hχ s).smul hσ).nonneg x)
  have size (s) : deg (σ • χ s) ≤ a * B := by
    rw [deg_smul]
    exact mul_le_mul (by linarith) (hB s) (integral_nonneg (hχ s).nonneg) (by linarith)
  have key := contact_le_prod (L := intervalSheetOrder u η fun γ => t + if γ ∈ s ∪ s' then 0 else σ) h hδ
    (isDivisor_intervalSheetOrder fun _ => add_nonneg ht (ite_nonneg le_rfl hσ)) ((hχ s').smul hσ) ((hχ s).smul hσ)
    (fun x => by
      by_contra! c
      exact disjoint_left.1 apart (inside s (subset_tsupport _ (right_ne_zero_of_mul c.2)))
        (inside s' (subset_tsupport _ (right_ne_zero_of_mul c.1))))
    (lt.trans_le' <| by
      grw [size, size]
      simp only [mul_add, card_mul_deg_band η0, add_le_add_iff_right]
      grw [η1, one_mul]
      exact (sum_le_sum fun γ _ => show _ ≤ a by split_ifs <;> linarith).trans (by simp))
    (isDivisor_intervalSheetOrder (nonneg s')) (isDivisor_intervalSheetOrder (nonneg s)) (below s') (below s)
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 3 <;> ext x <;> simp only [intervalSheetOrder, Pi.add_apply, ← mul_add] <;> congr 1 <;> grind [Finset.disjoint_left]
  grw [← hC (s', s)]
  simp only [Form.prod, Q.map_smul (hχ _).1, ← integral_mul_const, Pi.smul_apply, smul_eq_mul]
  exact le_of_eq (by congr 1; ext; ring)

end FontaineMazurTheory.Transfer
