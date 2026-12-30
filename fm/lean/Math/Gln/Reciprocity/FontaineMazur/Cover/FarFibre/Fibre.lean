import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Sections
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {d ε η θ : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D F f ψ : Pt K → ℝ}

structure _root_.FontaineMazurTheory.Scales.IsFibre (X : Scales ℕ) [X.IsFar] (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (ψ : Pt K → ℝ) (ε : ℝ)
    (Y : (X.farBundle E).Sub) : Prop where
  dist_le : dist Y (X.farSections S ψ) ≤ ε * (deg ψ / d)
  abs_codim_sub_le : |1 - val Y - deg ψ / d| ≤ ε * (deg ψ / d)
  slopesLE : SlopesLE Bundle.Sub.deg Y ⊤ (d + ε)
  slopesGE : SlopesGE Bundle.Sub.deg Y ⊤ (d - ε)
  slopesGE_bot : SlopesGE Bundle.Sub.deg ⊥ Y (-ε)

theorem exists_near_of_slopes [IsSpace E] {B A Y : E.Sub} {κ z m : ℝ} (hκ : 0 ≤ κ) (one : κ ≤ 1) (hm : 0 ≤ m) (md : m ≤ d - κ)
    (mε : m ≤ ε) (bot : SlopesGE Bundle.Sub.deg ⊥ B (-κ)) (top : SlopesGE Bundle.Sub.deg B ⊤ (d - κ)) (le : B ≤ A)
    (hz : 0 ≤ z) (codim : val A = 1 - z) (near : dist Y A ≤ κ * z) (ge : Y.DegGE (-((d + κ) * z))) :
    ∃ Y', m * dist Y' A ≤ (m + 3 + d) * κ * z ∧ SlopesLE Bundle.Sub.deg Y' ⊤ (d + ε) ∧
      SlopesGE Bundle.Sub.deg Y' ⊤ (d - κ) ∧ SlopesGE Bundle.Sub.deg ⊥ Y' (-κ) := by
  have near₁ : dist (B ⊔ Y) A ≤ κ * z := by
    have := dist_sup_sup_le_add B B Y A
    rw [sup_eq_right.2 le, dist_self] at this; linarith
  have rel : relVal B Y ≤ z := by
    nlinarith [relVal_mono le (le_refl Y), dist_eq_relVal_add_relVal Y A, relVal_nonneg Y A]
  have deg₁ := bot.deg_sup ge.1 bot_le
  have fin : FinLE B (B ⊔ Y) := ⟨le_sup_left, by fin_deg, by fin_deg⟩
  have ge₂ := slopesGE_harderNarasimhanStep Bundle.Sub.deg fin 0
  have le₂ := slopesLE_harderNarasimhanStep Bundle.Sub.deg fin 0
  generalize harderNarasimhanStep Bundle.Sub.deg B (B ⊔ Y) 0 = Y₂ at ge₂ le₂
  have ge₃ := slopesGE_harderNarasimhanStep Bundle.Sub.deg (.top ge₂.finDeg_right) (d + ε)
  have le₃ := slopesLE_harderNarasimhanStep Bundle.Sub.deg (.top ge₂.finDeg_right) (d + ε)
  generalize harderNarasimhanStep Bundle.Sub.deg Y₂ ⊤ (d + ε) = Y₃ at ge₃ le₃
  have top₃ := top.quot ge₃.finDeg_right (ge₂.le.trans ge₃.le) le_top
  refine ⟨Y₃, ?_, le₃, top₃, (bot.trans (ge₂.mono (by linarith))).trans (ge₃.mono (by linarith))⟩
  have tri := dist_triangle4 Y₃ Y₂ (B ⊔ Y) A
  rw [dist_comm Y₃ Y₂, dist_of_le ge₃.le, dist_of_le le₂.le] at tri
  have a := top₃.le_deg
  rw [Bundle.val_top, IsSpace.dim_eq, Bundle.IsNeutral.deg_top] at a
  have q := (abs_le.1 ((abs_val_sub_val_le _ _).trans near₁)).2
  rw [codim] at q
  linarith [ge₃.le_deg, le₂.deg_le, ge.2, mul_le_mul_of_nonneg_left rel hκ, mul_le_mul_of_nonneg_left tri hm,
    mul_le_mul_of_nonneg_left near₁ hm, mul_le_mul_of_nonneg_left q (hm.trans md), mul_nonneg (mul_nonneg hκ hκ) hz,
    mul_le_mul_of_nonneg_right md (sub_nonneg.2 (val_mono le₂.le)),
    mul_le_mul_of_nonneg_right (show m ≤ ε + κ by linarith) (sub_nonneg.2 (val_mono ge₃.le))]

theorem IsWeakCurve.exists_far_base (h : IsWeakCurve V d S) (X : Scales ℕ) [X.IsFar] (pos : 0 < ε) :
    ∃ B, SlopesGE Bundle.Sub.deg ⊥ B (-ε) ∧ SlopesGE Bundle.Sub.deg B ⊤ (d - ε) ∧ ∀ᶠ ψ in thin K, B ≤ X.farSections S ψ := by
  obtain ⟨r, hr, small⟩ := exists_pos_mul_lt (half_pos pos) d
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨C, -, hC⟩ := exists_slopes_base_smul (V := V) (D := χ) (a := -r) (b := r) ⟨χ.contDiff, χ.hasCompactSupport⟩ χ.nonneg'
    fun u hu => abs_le.1 (not_lt.1 fun lt => hu (χ.zero_of_le_dist (by simpa using lt.le)))
  obtain ⟨t, ht, lt⟩ := exists_pos_mul_lt (lt_min h.pos (half_pos pos)) C
  rw [lt_min_iff] at lt
  have div : IsDivisor (t • base χ : Pt K → ℝ) := (isDivisor_base χ.nonneg' χ.integrable).smul ht.le
  have lim := h.subLim_farSections X div
  simp only [left_smul, left_base, Pt.central_u] at lim
  have slopes (n) := hC h.toIsPrecurve t ht.le lt.1 (log (X.factor n))
  simp only [exp_log (X.factor_pos _), ← neg_mul, base_smul] at slopes
  have best := lim.best_of_slopes (.of_forall fun n => (slopes n).1) (.of_forall fun n => (slopes n).2.2)
  refine ⟨_, (lim.slopesGE_bot (.of_forall fun n => (slopes n).1)).mono (by linarith),
    (best.slopesGE .top (.of_forall fun n => (slopes n).2.1)).mono (by nlinarith [add_one_le_exp (-r), h.pos]), ?_⟩
  filter_upwards [thin_isBump, thin_le ht, thin_livesNear (half_pos hr)] with ψ hψ le near
  refine h.farSections_anti X hψ.isDivisor div fun x => ?_
  by_cases zero : ψ x = 0
  · exact zero.trans_le (div.1 x)
  · simpa [χ.one_of_mem_closedBall (x := x.u) (near x zero)] using le x

theorem IsWeakCurve.eventually_exists_isFibre (h : IsWeakCurve V d S) (X : Scales ℕ) [X.IsFar] (pos : 0 < ε) :
    ∀ᶠ ψ in thin K, ∃ Y, X.IsFibre d S ψ ε Y := by
  have := h.isSpace
  have hd := h.pos
  obtain ⟨m, hm, mε, md, one⟩ : ∃ m > 0, m ≤ ε ∧ m ≤ d / 2 ∧ m ≤ 1 := ⟨min ε (min (d / 2) 1), by positivity, by simp⟩
  obtain ⟨κ, hκ, small⟩ := exists_pos_mul_lt (mul_pos hm hm) (m + 3 + d)
  have κm : κ ≤ m := by nlinarith [mul_pos hd hκ]
  obtain ⟨B, bot, top, le⟩ := h.exists_far_base X hκ
  filter_upwards [le, thin_isBump, thin_deg_pos, h.eventually_val_farSections X,
    h.eventually_approx (show 0 < κ / (2 * d) by positivity)] with ψ le hψ posψ codim approx
  have hz : 0 < deg ψ / d := by positivity
  obtain ⟨Y, ge, near⟩ := (h.subLim_farSections X hψ.isDivisor).exists_degGE_near (a := -((d + κ) * (deg ψ / d)))
      (ε := κ * (deg ψ / d)) <| by
    filter_upwards [X.tendsto_log_factor.eventually (eventually_sup.1 approx).2,
      (Scales.IsFar.tendsto (c := X)).eventually_ge_atTop 1] with n hn big
    obtain ⟨Y, near, ge⟩ := hn 1
    refine ⟨Y, ge.mono ?_, (dist_comm _ _).trans_le (near.trans (by field_simp; norm_num))⟩
    rw [exp_log (X.factor_pos n), neg_mul, neg_le_neg_iff]
    field_simp
    nlinarith
  obtain ⟨Y', close, a, b, c⟩ := exists_near_of_slopes hκ.le (κm.trans one) hm.le (by linarith) mε bot top le hz.le codim
    ((dist_comm _ _).trans_le near) ge
  have close : dist Y' (X.farSections S ψ) ≤ ε * (deg ψ / d) :=
    le_of_mul_le_mul_left (close.trans (by rw [← mul_assoc m]; gcongr ?_ * _; nlinarith)) hm
  refine ⟨Y', close, le_trans ?_ ((abs_val_sub_val_le _ _).trans close), a, b.mono (by linarith), c.mono (by linarith)⟩
  rw [codim, abs_sub_comm (val Y'), sub_right_comm]

end FontaineMazurTheory.Cover
