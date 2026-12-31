import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.SpacesOfReadings
import Gln.Motives.AbelianVarieties.Flags
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Chart
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Finset

section Lattice
variable {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {n : ℕ} {A : ℕ → L}

structure IsGrading (n : ℕ) (A : ℕ → L) : Prop where
  mono : Monotone A
  zero : A 0 = ⊥
  top : A n = ⊤

theorem len_piece {B C : L} (h : B ≤ C) (X : L) : GaussianFoundations.rk (X ⊓ C ⊔ B) = GaussianFoundations.rk (X ⊓ C) - GaussianFoundations.rk (X ⊓ B) + GaussianFoundations.rk B := by
  have := GaussianFoundations.rk_sup_add_inf (X ⊓ C) B
  rw [inf_assoc, inf_of_le_right h] at this
  linarith

theorem gap_piece_le (B C X Y : L) : GaussianFoundations.exc (X ⊓ C ⊔ B) (Y ⊓ C ⊔ B) ≤ GaussianFoundations.exc X Y :=
  (GaussianFoundations.excess_sup_right_le _ _ _).trans (GaussianFoundations.excess_inf_right_le _ _ _)

theorem IsGrading.sum_gap_le (h : IsGrading n A) (X Y : L) :
    ∑ k ∈ range n, GaussianFoundations.exc (X ⊓ A (k + 1) ⊔ A k) (Y ⊓ A (k + 1) ⊔ A k) ≤ GaussianFoundations.exc X Y := by
  have e := sum_range_sub (fun k => GaussianFoundations.rk (X ⊓ A k) - GaussianFoundations.rk (X ⊓ Y ⊓ A k)) n
  simp only [h.zero, h.top, inf_top_eq, inf_bot_eq, sub_self, sub_zero] at e
  refine (sum_le_sum fun k _ => ?_).trans (e.trans (GaussianFoundations.excess_eq_rank_sub_rank_inf₂ X Y).symm).le
  refine (FiniteCoverTheory.Flags.excess_anti_right _ (y := X ⊓ Y ⊓ A (k + 1) ⊔ A k) (by gcongr; exact inf_le_right)).trans ?_
  rw [GaussianFoundations.excess_of_ge₂ (by gcongr; exact inf_le_left), len_piece (h.mono k.le_succ), len_piece (h.mono k.le_succ)]
  linarith

theorem grDist_nonneg (X Y : L) : 0 ≤ grDist n A X Y := sum_nonneg fun _ _ => _root_.dist_nonneg

theorem IsGrading.grDist_le (h : IsGrading n A) (X Y : L) : grDist n A X Y ≤ dist X Y := by
  simp only [grDist, GaussianFoundations.dist_eq_excess_add_excess, sum_add_distrib]
  exact add_le_add (h.sum_gap_le X Y) (h.sum_gap_le Y X)

theorem continuous_gap_piece (B C : L) : Continuous fun x : L × L => GaussianFoundations.exc (x.1 ⊓ C ⊔ B) (x.2 ⊓ C ⊔ B) := by
  simp -failIfUnchanged only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]; fun_prop

end Lattice

section Flags
variable {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (B C : L) (y z w : GaussianFoundations.Flag L)

def pieceGap : ℝ := ∫ t, GaussianFoundations.exc (y t ⊓ C ⊔ B) (z t ⊓ C ⊔ B)

theorem integrable_piece : Integrable fun t => GaussianFoundations.exc (y t ⊓ C ⊔ B) (z t ⊓ C ⊔ B) :=
  (integrable_gap_cut y z).mono' ((continuous_gap_piece B C).comp_stronglyMeasurable
    ((measurable_cut y).prodMk (measurable_cut z))).aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_of_nonneg (GaussianFoundations.exc_nonneg _ _)).trans_le (gap_piece_le _ _ _ _))

theorem pieceGap_nonneg : 0 ≤ pieceGap B C y z := integral_nonneg fun _ => GaussianFoundations.exc_nonneg _ _

theorem pieceGap_triangle : pieceGap B C y w ≤ pieceGap B C y z + pieceGap B C z w := by
  unfold pieceGap
  rw [← integral_add (integrable_piece ..) (integrable_piece ..)]
  exact integral_mono (integrable_piece ..) ((integrable_piece ..).add (integrable_piece ..)) fun t => GaussianFoundations.excess_triangle₄ _ _ _

theorem IsGrading.sum_pieceGap_le {n : ℕ} {A : ℕ → L} (h : IsGrading n A) :
    ∑ k ∈ range n, pieceGap (A k) (A (k + 1)) y z ≤ GaussianFoundations.Flag.excess y z 0 := by
  unfold pieceGap
  rw [← integral_finsetSum _ fun _ _ => integrable_piece .., ← integral_gap_cut]
  exact integral_mono (integrable_finsetSum _ fun _ _ => integrable_piece ..) (integrable_gap_cut y z) fun t => h.sum_gap_le _ _

theorem pieceGap_clip_clip_le (a b : ℝ) : pieceGap B C (clip y a b) (clip z a b) ≤ pieceGap B C y z := by
  refine integral_mono (integrable_piece ..) (integrable_piece ..) fun t => ?_
  simp only [clip_apply_eq_ite]
  split_ifs <;> simp [GaussianFoundations.exc_nonneg]

variable {B C} in
theorem pieceGap_clip_le_mul_rank_sub (le : B ≤ C) {a b : ℝ} (ab : a ≤ b) :
    pieceGap B C (clip y a b) (clip z a b) ≤ (b - a) * (GaussianFoundations.rk C - GaussianFoundations.rk B) := by
  have i : Integrable ((Set.Ioc a b).indicator fun _ => GaussianFoundations.rk C - GaussianFoundations.rk B) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  refine (integral_mono (integrable_piece ..) i fun t => ?_).trans_eq (by simp [ab])
  simp only [clip_apply_eq_ite]
  split_ifs with p q
  · simp [p.not_gt]
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc a b from ⟨not_le.1 p, q⟩), ← GaussianFoundations.excess_of_ge₂ le]
    exact GaussianFoundations.excess_mono₃ (sup_le inf_le_right le) le_sup_right
  · simp [q]

theorem pieceGap_dil {c : ℝ} (hc : 0 ≤ c) : pieceGap B C ((c : ℝ) • y) ((c : ℝ) • z) = c * pieceGap B C y z := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [pieceGap]
  simp only [pieceGap, GaussianFoundations.Flag.smul_apply _ hc]
  rw [Measure.integral_comp_div (fun t => GaussianFoundations.exc (y t ⊓ C ⊔ B) (z t ⊓ C ⊔ B)), abs_of_pos hc, smul_eq_mul]

theorem add_apply_inf_le (r : GaussianFoundations.Flag L) (a b t : ℝ) : (r + z) (b + t) ⊓ r a ≤ z t ⊓ r a ⊔ r b := by
  exact AbelianMotives.Flags.flag_add_apply_inf_le z r a b t

theorem pieceGap_cancel (r : GaussianFoundations.Flag L) (a h : ℝ) : pieceGap (r (a + h)) (r a) y z ≤
    pieceGap (r (a + h)) (r a) (r + y) (r + z) + pieceGap (r (a + h)) (r a) (GaussianFoundations.Flag.shift z h) z := by
  refine (pieceGap_triangle _ _ y (GaussianFoundations.Flag.shift z h) z).trans (add_le_add ?_ le_rfl)
  unfold pieceGap
  rw [← integral_add_left_eq_self (fun t => GaussianFoundations.exc ((r + y) t ⊓ _ ⊔ _) ((r + z) t ⊓ _ ⊔ _)) a]
  refine integral_mono (integrable_piece ..) ((integrable_piece _ _ (r + y) (r + z)).comp_add_left a) fun t =>
    GaussianFoundations.excess_mono₃ (sup_le_sup_right (le_inf ?_ inf_le_right) _) (sup_le ?_ le_sup_right)
  · exact (inf_comm _ _).trans_le (FiniteCoverTheory.Flags.inf_le_add_apply_add r y a t)
  · rw [GaussianFoundations.Flag.shift_apply, show a + t = a + h + (t - h) by ring]
    exact add_apply_inf_le z r _ _ _

end Flags

variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {n : ℕ} {A : ℕ → L} (y z w : GaussianFoundations.Flag L)

theorem grD1_eq_sum_pieceGap : gradedFlagDist n A y z =
    ∑ k ∈ range n, pieceGap (A k) (A (k + 1)) y z + ∑ k ∈ range n, pieceGap (A k) (A (k + 1)) z y := by
  have i (y z : GaussianFoundations.Flag L) (k) := integrable_piece (A k) (A (k + 1)) y z
  rw [← sum_add_distrib]
  exact (integral_finsetSum _ fun k _ => (i y z k).add (i z y k)).trans (sum_congr rfl fun k _ => integral_add (i y z k) (i z y k))

theorem grD1_nonneg : 0 ≤ gradedFlagDist n A y z := integral_nonneg fun _ => grDist_nonneg _ _

theorem grD1_comm : gradedFlagDist n A y z = gradedFlagDist n A z y := by rw [grD1_eq_sum_pieceGap, grD1_eq_sum_pieceGap, add_comm]

@[simp] theorem grD1_self : gradedFlagDist n A y y = 0 := by simp [gradedFlagDist, grDist]

theorem grD1_triangle : gradedFlagDist n A y w ≤ gradedFlagDist n A y z + gradedFlagDist n A z w := by
  simp only [grD1_eq_sum_pieceGap, ← sum_add_distrib]
  exact sum_le_sum fun k _ => by
    linarith [pieceGap_triangle (A k) (A (k + 1)) y z w, pieceGap_triangle (A k) (A (k + 1)) w z y]

theorem IsGrading.grD1_le_dist1 (h : IsGrading n A) : gradedFlagDist n A y z ≤ dist₁ y z :=
  ((grD1_eq_sum_pieceGap y z).trans_le (add_le_add (h.sum_pieceGap_le y z) (h.sum_pieceGap_le z y))).trans_eq (FiniteCoverTheory.Flags.d1_eq y z).symm

theorem gradedDistOne_clip_le (a b : ℝ) : gradedFlagDist n A (clip y a b) (clip z a b) ≤ gradedFlagDist n A y z := by
  rw [grD1_eq_sum_pieceGap, grD1_eq_sum_pieceGap]; gcongr <;> apply pieceGap_clip_clip_le

theorem grD1_smul {c : ℝ} (hc : 0 ≤ c) : gradedFlagDist n A ((c : ℝ) • y) ((c : ℝ) • z) = c * gradedFlagDist n A y z := by
  simp only [grD1_eq_sum_pieceGap, pieceGap_dil _ _ _ _ hc, mul_add, mul_sum]

def steps (r : GaussianFoundations.Flag L) (a h : ℝ) (n k : ℕ) : L := if k = 0 then ⊥ else if k < n then r (a - k * h) else ⊤

theorem isGrading_steps (r : GaussianFoundations.Flag L) (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (hn : n ≠ 0) : IsGrading n (steps r a h n) := by
  refine ⟨monotone_nat_of_le_succ fun k => ?_, by simp [steps], by simp [steps, hn]⟩
  unfold steps
  split_ifs <;> first | exact bot_le | exact le_top | omega | contradiction | skip
  exact GaussianFoundations.Flag.antitone r (by push_cast; linarith)

theorem grD1_steps_le (one : GaussianFoundations.rk (⊤ : L) = 1) (r : GaussianFoundations.Flag L) (a : ℝ) {h lo hi : ℝ} (hh : 0 ≤ h) (le : lo ≤ hi) (m : ℕ) :
    gradedFlagDist (m + 2) (steps r a h (m + 2)) (clip y lo hi) (clip z lo hi) ≤ dist₁ (r + y) (r + z) + 2 * h +
      2 * (hi - lo) * (GaussianFoundations.rk (r (a - h)) + (1 - GaussianFoundations.rk (r (a - (m + 1) * h)))) := by
  have g := isGrading_steps (n := m + 2) r a hh (by omega)
  set A := steps r a h (m + 2) with hA
  have mid {k} (p : k < m + 1) : A (k + 1) = r (a - (k + 1) * h) := by simp [hA, steps, p]
  have key (y z : GaussianFoundations.Flag L) : ∑ k ∈ range (m + 2), pieceGap (A k) (A (k + 1)) (clip y lo hi) (clip z lo hi) ≤
      GaussianFoundations.Flag.excess (r + y) (r + z) 0 + h + (hi - lo) * (GaussianFoundations.rk (A 1) + (1 - GaussianFoundations.rk (A (m + 1)))) := by
    have inner (y z : GaussianFoundations.Flag L) : ∑ k ∈ range m, pieceGap (A (k + 1)) (A (k + 1 + 1)) y z ≤ GaussianFoundations.Flag.excess y z 0 := by
      have := g.sum_pieceGap_le y z
      rw [sum_range_succ, sum_range_succ'] at this
      linarith [pieceGap_nonneg (A 0) (A (0 + 1)) y z, pieceGap_nonneg (A (m + 1)) (A (m + 1 + 1)) y z]
    have s : GaussianFoundations.Flag.excess (GaussianFoundations.Flag.shift z h) z 0 = h := by
      rw [gap_of_ge ((shift_zero z).symm.trans_le (monotone_shift z hh)), GaussianFoundations.Flag.mean_shift, one]; ring
    have c : ∑ k ∈ range m, pieceGap (A (k + 1)) (A (k + 1 + 1)) (clip y lo hi) (clip z lo hi) ≤
        GaussianFoundations.Flag.excess (r + y) (r + z) 0 + GaussianFoundations.Flag.excess (GaussianFoundations.Flag.shift z h) z 0 := by
      refine le_trans ?_ (add_le_add (inner _ _) (inner _ _))
      rw [← sum_add_distrib]
      refine sum_le_sum fun k p => (pieceGap_clip_clip_le _ _ _ _ _ _).trans ?_
      rw [mem_range] at p
      rw [mid (k := k) (by omega), mid (k := k + 1) (by omega),
        show a - (k + 1) * h = a - ((k + 1 : ℕ) + 1) * h + h by push_cast; ring]
      exact pieceGap_cancel y z r _ h
    have l := pieceGap_clip_le_mul_rank_sub y z (g.mono (Nat.le_succ 0)) le
    have u := pieceGap_clip_le_mul_rank_sub y z (g.mono (Nat.le_succ (m + 1))) le
    have l0 : GaussianFoundations.rk (A 0) = 0 := by rw [g.zero, GaussianFoundations.rk_bot]
    have l1 : GaussianFoundations.rk (A (m + 2)) = 1 := by rw [g.top]; exact one
    change _ ≤ _ * (GaussianFoundations.rk (A 1) - GaussianFoundations.rk (A 0)) at l
    change _ ≤ _ * (GaussianFoundations.rk (A (m + 2)) - GaussianFoundations.rk (A (m + 1))) at u
    rw [l0] at l; rw [l1] at u
    rw [sum_range_succ, sum_range_succ']
    linarith
  have e0 : GaussianFoundations.rk (A 1) = GaussianFoundations.rk (r (a - h)) := by rw [mid (k := 0) (by omega)]; simp
  have e1 : GaussianFoundations.rk (A (m + 1)) = GaussianFoundations.rk (r (a - (m + 1) * h)) := by rw [mid (k := m) (by omega)]
  rw [grD1_eq_sum_pieceGap, FiniteCoverTheory.Flags.d1_eq, ← e0, ← e1]
  linarith [key y z, key z y]

theorem exists_steps (one : GaussianFoundations.rk (⊤ : L) = 1) (r : GaussianFoundations.Flag L) {lo hi ε : ℝ} (le : lo ≤ hi) (hε : 0 < ε) :
    ∃ (a h : ℝ) (n : ℕ), 0 < h ∧ 2 ≤ n ∧ ∀ {L' : Type} [CompleteLattice L'] [GaussianFoundations.RankLattice L'] [CompleteSpace L'], GaussianFoundations.rk (⊤ : L') = 1 → ∀ r' : GaussianFoundations.Flag L',
      (∀ t, GaussianFoundations.rk (DFunLike.coe (F := GaussianFoundations.Flag _) r' t) = GaussianFoundations.rk (r t)) → ∀ y z,
      gradedFlagDist n (steps r' a h n) (clip y lo hi) (clip z lo hi) ≤ dist₁ (r' + y : GaussianFoundations.Flag _) (r' + z : GaussianFoundations.Flag _) + ε := by
  have c : Continuous (GaussianFoundations.rk : L → ℝ) := by fun_prop
  have t0 := ((c.tendsto _).comp (GaussianFoundations.Flag.tendsto_atTop r)).const_mul (2 * (hi - lo))
  have t1 := (((c.tendsto _).comp (GaussianFoundations.Flag.tendsto_atBot r)).const_sub 1).const_mul (2 * (hi - lo))
  rw [GaussianFoundations.rk_bot, mul_zero] at t0
  rw [show GaussianFoundations.rk (⊤ : L) = 1 from one, sub_self, mul_zero] at t1
  have q : 0 < ε / 4 := by positivity
  obtain ⟨a, ha⟩ := (t0.eventually (gt_mem_nhds q)).exists
  have t2 : Tendsto (fun m : ℕ => a + -(m * (ε / 4))) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const q))
  obtain ⟨m, hm⟩ := ((t1.comp t2).eventually (gt_mem_nhds q)).exists
  refine ⟨a + ε / 4, ε / 4, m + 2, q, by omega, fun one' r' law y z => (grD1_steps_le y z one' r' _ q.le le m).trans ?_⟩
  rw [law, law, add_sub_cancel_right, show a + ε / 4 - (m + 1) * (ε / 4) = a + -(m * (ε / 4)) by ring]
  simp only [Function.comp] at ha hm
  linarith

end ShtukaTheory.Chart
