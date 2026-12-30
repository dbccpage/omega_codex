import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.LargePrimePowers
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.NonatomicTerm

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open Finset MeasureTheory Filter Topology

theorem bonferroni_le {ν : Measure ℝ} [IsFiniteMeasure ν] {E : ℕ → Set ℝ} (m : ∀ i, MeasurableSet (E i)) {τ : ℝ} (p : 0 ≤ τ) {M : ℕ}
    (h : ∀ j < M, ∀ i < j, ν.real (E j ∩ E i) ≤ τ) : ∑ i ∈ range M, ν.real (E i) ≤ ν.real (⋃ i ∈ range M, E i) + M ^ 2 * τ := by
  induction M with
  | zero => simp
  | succ M i =>
    have a := measureReal_union_add_inter' (μ := ν) (t := ⋃ i ∈ range M, E i) (m M) (measure_ne_top _ _) (measure_ne_top _ _)
    have b := (measureReal_biUnion_finset_le (μ := ν) (range M) (E M ∩ E ·)).trans (sum_le_sum fun i u => h M (by simp) i (mem_range.1 u))
    rw [sum_const, card_range, nsmul_eq_mul, ← Set.inter_iUnion₂] at b
    rw [sum_range_succ, range_add_one, set_biUnion_insert, Nat.cast_succ]
    linarith [i fun j _ => h j (by omega), mul_nonneg M.cast_nonneg p]

theorem recurrence {E : Set ℝ} (m : MeasurableSet E) {B s τ : ℝ} (b : ∀ t ∈ E, |t| ≤ B) (p : 0 ≤ τ) {M : ℕ} (l : M * |s| ≤ 1)
    (h : ∀ i ∈ Icc 1 M, volume.real {t ∈ E | t + i * s ∈ E} ≤ τ) : M * volume.real E ≤ volume.real (.Icc (-(B + 1)) (B + 1)) + M ^ 2 * τ := by
  have sub (i : ℕ) (u : i < M) : (· + i * s) ⁻¹' E ⊆ .Icc (-(B + 1)) (B + 1) := fun t e => abs_le.1 <| by
    grw [← add_sub_cancel_right t (i * s), abs_sub, b _ e, abs_mul, Nat.abs_cast, u, l]
  have shift (x : ℝ) (E) : volume.real ((· + x) ⁻¹' E) = volume.real E := congr(ENNReal.toReal $(measure_preimage_add_right ..))
  have := bonferroni_le (ν := volume.restrict (.Icc (-(B + 1)) (B + 1))) (E := fun i => (· + i * s) ⁻¹' E) (fun _ => m.preimage (by fun_prop)) p (M := M) fun j u i v => by
    rw [measureReal_restrict_apply' measurableSet_Icc, Set.inter_eq_left.2 (Set.inter_subset_left.trans (sub j u))]
    obtain ⟨k, rfl⟩ := exists_add_of_le v.le
    refine le_trans (le_of_eq ?_) ((shift (i * s) _).trans_le (h k (by grind)))
    congr 1; ext; simp [add_mul, add_assoc, and_comm]
  rw [sum_congr rfl fun i u => by rw [measureReal_restrict_apply' measurableSet_Icc, Set.inter_eq_left.2 (sub i (mem_range.1 u)), shift]] at this
  rw [sum_const, card_range, nsmul_eq_mul] at this
  exact this.trans (add_le_add_left ((measureReal_mono (Set.subset_univ _)).trans (measureReal_restrict_apply_univ _).le) _)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {B : ℝ} {f : ℝ → Hecke F → ℝ → Circle}

def Rare (S : Finset (Place F)) (B : ℝ) (f : ℝ → Hecke F → ℝ → Circle) : Prop :=
  ∀ η > 0, ∀ᶠ δ in 𝓝 0, ∀ᶠ Q in atTop, share S B Q (fun ψ t => dist (f Q ψ t) 1 ≤ δ) ≤ η

def diff (h : ℝ) (f : ℝ → Hecke F → ℝ → Circle) (Q : ℝ) (ψ : Hecke F) (t : ℝ) : Circle := f Q ψ (t + h) / f Q ψ t

def Cont (f : ℝ → Hecke F → ℝ → Circle) : Prop := ∀ Q ψ, ψ.Primitive → Continuous (f Q ψ)

theorem Cont.diff (c : Cont f) (h) : Cont (diff h f) := fun Q ψ p => by have := c Q ψ p; unfold Phase.diff; fun_prop

theorem Cont.measurableSet (c : Cont f) {Q ψ} (m : ψ ∈ chars S B Q) (δ) : MeasurableSet {t | |t| ≤ B ∧ dist (f Q ψ t) 1 ≤ δ} :=
  ((isClosed_le continuous_abs continuous_const).and (isClosed_le ((c Q ψ (inFamily_of_mem m).1).dist continuous_const) continuous_const)).measurableSet

theorem volume_ne_top (P : ℝ → Prop) : volume {t | |t| ≤ B ∧ P t} ≠ ⊤ := measure_ne_top_of_subset (s := .Icc (-B) B) (fun _ h => abs_le.1 h.1) (by simp)

theorem Cont.rare [HasSieve F] (c : Cont f) (h : ∀ᵐ h, Rare S B (Phase.diff h f)) : Rare S B f := by
  intro η p
  obtain ⟨C, -, card⟩ := card_le S B
  obtain ⟨M, hM, pos⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos p)).eventually_ge_atTop (C * volume.real (.Icc (-(B + 1)) (B + 1))) |>.and
    (eventually_gt_atTop 0)).exists
  obtain ⟨s, r, l⟩ := (Measure.dense_of_ae ((Icc 1 M).eventually_all.2 fun i m =>
    (Measure.quasiMeasurePreserving_smul volume (r := (i : ℝ)) (by simp; grind)).ae h)).exists_mem_open
      (U := {s : ℝ | M * |s| < 1}) (isOpen_lt (by fun_prop) continuous_const) ⟨0, by simp⟩
  filter_upwards [((continuous_id.add continuous_id).tendsto' 0 0 (add_zero _)).eventually
    ((Icc 1 M).eventually_all.2 fun i m => r i m (η / 2 / M ^ 2) (by positivity))] with δ h
  filter_upwards [(Icc 1 M).eventually_all.2 h, eventually_ge_atTop 1] with Q h q
  simp only [share, div_le_iff₀ (by positivity : 0 < Q ^ 2)] at h ⊢
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 pos)
  rw [mul_sum]
  refine (sum_le_sum fun ψ m => recurrence (τ := ∑ i ∈ Icc 1 M, volume.real {t | |t| ≤ B ∧ dist (Phase.diff (i * s) f Q ψ t) 1 ≤ δ + δ})
    (c.measurableSet m δ) (fun _ h => h.1) (by positivity) l.le fun i m => le_trans ?_ (single_le_sum (fun _ _ => by positivity) m)).trans ?_
  · exact measureReal_mono (fun t h => ⟨h.1.1, by grw [Phase.diff, ← div_one (1 : Circle), dist_div_le, h.1.2, h.2.2]⟩) (volume_ne_top _)
  rw [sum_add_distrib, ← mul_sum, sum_comm, sum_const, nsmul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity))).trans ?_
  grw [card Q q, mul_right_comm, hM]
  exact le_of_eq (by simp; field_simp; ring)

open Classical in
theorem Cont.share_le (c : Cont f) {Q δ η : ℝ} (p : 0 < Q) (h : ∀ t, |t| ≤ B → #{ψ ∈ chars S B Q | dist (f Q ψ t) 1 ≤ δ} ≤ η * Q ^ 2) :
    share S B Q (fun ψ t => dist (f Q ψ t) 1 ≤ δ) ≤ volume.real (.Icc (-B) B) * η := by
  have i (ψ) (m : ψ ∈ chars S B Q) : Integrable ({t | |t| ≤ B ∧ dist (f Q ψ t) 1 ≤ δ}.indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (volume_ne_top _)).integrable_indicator (c.measurableSet m δ)
  rw [share, div_le_iff₀ (by positivity), mul_assoc, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Icc,
    ← sum_congr rfl fun ψ m => integral_indicator_one (c.measurableSet m δ), ← integral_finsetSum _ i]
  refine integral_mono (integrable_finsetSum _ i) ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) fun t => ?_
  by_cases l : |t| ≤ B <;> simp [Set.indicator_apply, ← abs_le, l, h]

end SteinbergRankThree.Analysis.Phase
