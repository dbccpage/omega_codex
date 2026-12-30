import Gln.Reciprocity.FontaineMazur.Boxes.Excess.Main
import Gln.Reciprocity.FontaineMazur.Boxes.Local.LocalDistance
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.DisplacedReadings

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes.AdicRep.Reader.IsBalanced

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} {R : L.Reader} (hR : R.IsBalanced)
  (hI : R.IsIntegral W)

open Tight

private theorem mass_near (R : L.Reader) (W : FrobeniusSetting Γ) : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ L.coarse →
    ∀ {t n : ℕ}, t ≤ n → ∀ {b X : ℝ}, 0 < b → ((n : ℝ) + 2) ^ C ≤ X → ∀ γ,
    |S.mass (R.box S t n b X γ) - R.total * (t * B.unit)| ≤ B.unit + (R.total + 1) * B.carry := by
  refine (R.abs_integral_weight_sub_le W).imp fun C key S fine t n le b X hb far γ => ?_
  have mean := abs_le.1 (key S fine (by simp) far zero_le_one γ)
  have eq := (R.isBarycentre_box S t n hb (lt_of_lt_of_le (by positivity) far) γ).mass_eq
  simp only [mark, S.mass_smul] at eq
  have hi := eq.trans_le (S.integral_mono fun p _ v => mul_le_mul_of_nonneg_left
    (S.mass_reading_le (R.fills le _)) (NNReal.coe_nonneg _))
  have lo := (S.integral_mono fun p _ v => mul_le_mul_of_nonneg_left
    (S.le_mass_reading (R.fills le _)) (NNReal.coe_nonneg _)).trans eq.ge
  rw [S.integral_mul_const] at hi lo
  have carry : 0 ≤ B.carry := (sq_nonneg _).trans (S.dist_reading_info_sq_le (R.fills le γ))
  have size : 0 ≤ t * B.unit := mul_nonneg t.cast_nonneg B.unit_pos.le
  have h₁ : ((n : ℝ) + 2)⁻¹ * t ≤ 1 := inv_mul_le_one_of_le₀ (by norm_cast; omega) (by positivity)
  have h₂ : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right mean.1 size, mul_le_mul_of_nonneg_right mean.2 size,
    mul_le_mul_of_nonneg_right h₁ B.unit_pos.le, mul_le_mul_of_nonneg_right (mean.2.trans h₂) carry,
    mul_nonneg R.total_nonneg carry]

include hR hI

private theorem long : ∃ C : ℕ, ∀ (S : W.Stage) {t n : ℕ}, S.level ≤ L.kernel n → 1 ≤ t → t ≤ n →
    ∀ {b X : ℝ}, 0 < b → ((n : ℝ) + 2) ^ C ≤ X → ∀ γ : Γ,
    ‖L.low S.toPoints t n‖ ^ 2 - C * (t : ℝ) ^ (3 / 4 : ℝ) ≤ ‖R.box S t n b X γ‖ ^ 2 := by
  refine hI.le_norm_box_sq.imp fun C key S t n fine ht le b X hb far γ => ?_
  have := key S fine ht le hb far γ
  rw [hR.total_eq, sq (L.rank : ℝ), mul_self_div_self] at this
  linarith [L.norm_low_sq S.toPoints le]

theorem isTight_mark : ∃ C : ℕ, ∀ (S : W.Stage) {t n : ℕ}, S.level ≤ L.kernel n → 1 ≤ t → t ≤ n →
    ∀ {X : ℝ}, (2 * n) ^ C ≤ X → ∀ γ : Γ, S.IsTight (fun _ v => R.mark S.toPoints t n (γ⁻¹ * S.frob v))
      (L.low S.toPoints t n) (C * (t : ℝ) ^ (7 / 8 : ℝ)) X := by
  obtain ⟨C₀, data⟩ := hR.isBoxData_mark W
  obtain ⟨C₁, long⟩ := long hR hI
  obtain ⟨C₂, -, key⟩ := Model.exists_isTight_of_isBoxData C₀ C₁
  obtain ⟨C, h₀, h₁, h₂⟩ := ((large C₀).and ((large (2 * C₁)).and (large C₂))).exists
  exact ⟨C, fun S t n fine ht le X far γ => (key (t := t) (mod_cast ht)
    (data S (fine.trans inf_le_left) ht le (far_mono ht (le_trans (by gcongr) far) h₀) γ)
    fun b hb => long S fine ht le hb (far_add_two (ht.trans le) far h₁) γ).mono
      (mul_le_mul_of_nonneg_right h₂ (by positivity))⟩

theorem box_tight : ∃ C : ℕ, ∀ (S : W.Stage) {t n : ℕ}, S.level ≤ L.kernel n → 1 ≤ t → t ≤ n →
    ∀ {b X : ℝ}, 0 < b → (2 * n) ^ C ≤ X → ∀ γ : Γ,
    ‖R.box S t n b X γ ∔ L.low S.toPoints t n‖ ^ 2 ≤ C * (t : ℝ) ^ (3 / 4 : ℝ) ∧
    |‖R.box S t n b X γ‖ ^ 2 - L.rank * (t * B.unit)| ≤ C * (t : ℝ) ^ (3 / 4 : ℝ) ∧
    |S.mass (R.box S t n b X γ) - L.rank * (t * B.unit)| ≤ C ∧
    S.HeightLE (R.box S t n b X γ) (b * X * (C * (t : ℝ) ^ (7 / 8 : ℝ))) := by
  obtain ⟨C₀, data⟩ := hR.isBoxData_mark W
  obtain ⟨C₁, long⟩ := long hR hI
  obtain ⟨C₂, tight⟩ := hR.isTight_mark hI
  obtain ⟨C₃, mass⟩ := mass_near R W
  refine Filter.Eventually.exists (f := .atTop) ?_
  filter_upwards [large C₀, large (2 * C₁), large C₂, large (2 * C₃), large (4 * C₀ ^ 2 + C₁), large (6 * C₂),
    large (B.unit + (R.total + 1) * B.carry)] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆
  intro S t n fine ht le b X hb far γ
  have hn := ht.trans le
  have hX : 0 < X := lt_of_lt_of_le (by positivity) far
  have hη := R.isBarycentre_box S t n hb hX γ
  have hi := (data S (fine.trans inf_le_left) ht le (far_mono ht (le_trans (by gcongr) far) h₀) γ).norm_sq_add_le hη
  have lo := long S fine ht le hb (far_add_two hn far h₁) γ
  rw [L.norm_low_sq _ le] at hi lo
  have root : √t ≤ (t : ℝ) ^ (3 / 4 : ℝ) :=
    sqrt_eq_rpow t ▸ rpow_le_rpow_of_exponent_le (mod_cast ht) (by norm_num)
  have nonneg := (sqrt_nonneg _).trans root
  have e₁ := mul_le_mul_of_nonneg_left root (sq_nonneg (C₀ : ℝ))
  have e₂ := mul_le_mul_of_nonneg_right h₄ nonneg
  refine ⟨by linarith, abs_le.2 ⟨?_, ?_⟩, ?_, S.height_mono
    ((tight S fine ht le (far_mono hn far h₂) γ).heightLE hη) ?_⟩
  · linarith [mul_nonneg (sq_nonneg (C₀ : ℝ)) nonneg]
  · linarith [mul_nonneg C₁.cast_nonneg nonneg, sq_nonneg ‖R.box S t n b X γ ∔ L.low S.toPoints t n‖]
  · exact hR.total_eq ▸ (mass S (fine.trans inf_le_left) le hb (far_add_two hn far h₃) γ).trans h₆
  · rw [← mul_assoc 6]
    gcongr

theorem dist_box_sq_le : ∃ C : ℕ, ∀ (S : W.Stage) {t n : ℕ}, S.level ≤ L.kernel n → 1 ≤ t → t ≤ n →
    ∀ {b b' X X' Λ : ℝ}, 0 < b → 0 < b' → (2 * n) ^ C ≤ X → (2 * n) ^ C ≤ X' → 1 ≤ Λ →
    |log X - log X'| ≤ Λ → |log b - log b'| ≤ Λ → ∀ γ : Γ,
    dist (R.box S t n b X γ) (R.box S t n b' X' γ) ^ 2 ≤ C * Λ ^ 2 * (t : ℝ) ^ (7 / 8 : ℝ) := by
  obtain ⟨C, tight⟩ := hR.isTight_mark hI
  refine ⟨3600 * C, fun S t n fine ht le b b' X X' Λ hb hb' far far' one_le near near' γ => ?_⟩
  have hn := ht.trans le
  have hX : 0 < X := lt_of_lt_of_le (by positivity) far
  have hX' : 0 < X' := lt_of_lt_of_le (by positivity) far'
  have key := Model.dist_le_of_isTight (fun Y hY => tight S fine ht le
    (far_mono hn ((le_min far far').trans hY.1) (by norm_cast; omega)) γ) (R.isBarycentre_box S t n hb hX γ)
    (R.isBarycentre_box S t n hb' hX' γ) one_le near (by
      rw [log_mul hb.ne' hX.ne', log_mul hb'.ne' hX'.ne', add_sub_add_comm]
      exact (abs_add_le ..).trans (by linarith))
  refine (pow_le_pow_left₀ dist_nonneg key 2).trans_eq ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  push_cast
  ring

theorem box_flat (A : ℕ) : ∃ C : ℕ, ∀ (S : W.Stage) {t n : ℕ}, S.level ≤ L.kernel n → 1 ≤ t → t ≤ n →
    n ≤ (2 * t) ^ A → ∀ {b b' X X' : ℝ}, 0 < b → 0 < b' → (2 * t) ^ C ≤ X → (2 * t) ^ C ≤ X' →
    |log X - log X'| ≤ A * log (2 * t) → |log b - log b'| ≤ A * log (2 * t) → ∀ γ : Γ,
    dist (R.box S t n b X γ) (R.box S t n b' X' γ) ^ 2 ≤ C * (t : ℝ) ^ (9 / 10 : ℝ) := by
  obtain ⟨C₀, key⟩ := hR.dist_box_sq_le hI
  obtain ⟨C, h₀, h₁⟩ := ((large ((A + 1) * C₀ : ℕ)).and (large (C₀ * (81 * (A + 1)) ^ 2))).exists
  refine ⟨C, fun S t n fine ht le low b b' X X' hb hb' far far' near near' γ => ?_⟩
  have ht' : (1 : ℝ) ≤ t := mod_cast ht
  have level : (2 * n : ℝ) ^ C₀ ≤ (2 * t) ^ ((A + 1) * C₀) := by
    rw [pow_mul, pow_succ']
    norm_cast
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) low) _
  have one_le : 1 ≤ (t : ℝ) ^ (1 / 80 : ℝ) := one_le_rpow ht' (by norm_num)
  have slow : log (2 * t) ≤ 81 * (t : ℝ) ^ (1 / 80 : ℝ) := by
    rw [log_mul two_ne_zero (by positivity)]
    linarith [log_le_rpow_div t.cast_nonneg (ε := 1 / 80) (by norm_num), log_le_sub_one_of_pos two_pos]
  have ratio : A * log (2 * t) ≤ 81 * (A + 1) * (t : ℝ) ^ (1 / 80 : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left slow A.cast_nonneg]
  refine (key S fine ht le hb hb' (level.trans (far_mono ht far h₀)) (level.trans (far_mono ht far' h₀))
    (by nlinarith [A.cast_nonneg (α := ℝ)]) (near.trans ratio) (near'.trans ratio) γ).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity)))
  rw [show (9 / 10 : ℝ) = 1 / 80 + 1 / 80 + 7 / 8 by norm_num, rpow_add (by linarith), rpow_add (by linarith)]
  ring

theorem box_gap_le (A : ℕ) : ∃ C : ℕ, ∀ (S : W.Stage) {t n : ℕ}, S.level ≤ L.kernel n → 1 ≤ t → t ≤ n →
    n ≤ (2 * t) ^ A → ∀ {b X δ : ℝ}, 0 < b → (2 * t) ^ C ≤ X → 0 < δ → δ ≤ (2 * t) ^ A * (b * X) →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ (j : ℕ) (γ : S.Place q → Γ),
    𝔼 v, (S.atDepth v δ).gap (R.box S t n b X (γ v)) (R.box S t n b (q ^ j * X) (S.frob v ^ j * γ v)) ≤
      C * (t : ℝ) ^ (9 / 20 : ℝ) := by
  obtain ⟨C₀, congruent⟩ := R.box_congruent W
  obtain ⟨C₁, flat⟩ := hR.box_flat hI (A + (A + 3) * C₀)
  obtain ⟨C, h₀, h₁, h₂⟩ := ((large ((A + 3) * C₀ : ℕ)).and ((large C₁).and (large (1 + 2 * √C₁)))).exists
  refine ⟨C, fun S t n fine ht le low b X δ hb far hδ deep q hq good j γ => ?_⟩
  have ht' : (1 : ℝ) ≤ t := mod_cast ht
  have hX : 0 < X := lt_of_lt_of_le (by positivity) far
  have two : (2 : ℝ) ≤ n + 2 := by simp
  have level : 2 * ((n : ℝ) + 2) ≤ (2 * t) ^ (A + 3) := by
    rw [pow_add]
    norm_cast
    exact le_trans (by omega) (Nat.mul_le_mul low (Nat.pow_le_pow_left (show 2 ≤ 2 * t by omega) 3))
  have power {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 2 * (n + 2)) : x ^ C₀ ≤ (2 * t) ^ ((A + 3) * C₀) :=
    pow_mul (2 * t : ℝ) _ _ ▸ pow_le_pow_left₀ lo (hi.trans level) _
  have logs := log_nonneg (show (1 : ℝ) ≤ n + 2 by linarith)
  set b' := (2 * t) ^ (A + (A + 3) * C₀) * b with eq
  have hb' : 0 < b' := by positivity
  have key := congruent S le fine le_rfl hb' ((power (by linarith) (by linarith)).trans (far_mono ht far h₀)) hδ
    ((mul_le_mul deep (power (by linarith) (by linarith [log_le_self (show (0 : ℝ) ≤ n + 2 by linarith)]))
      (by positivity) (by positivity)).trans_eq (by rw [eq, pow_add]; ring)) hq good j γ
  have near {Y} (hY : X ≤ Y) (γ) :
      dist (R.box S t n b Y γ) (R.box S t n b' Y γ) ≤ √C₁ * (t : ℝ) ^ (9 / 20 : ℝ) := by
    have far := far_mono ht (far.trans hY) h₁
    have nonneg := mul_nonneg (A + (A + 3) * C₀).cast_nonneg (log_nonneg (show (1 : ℝ) ≤ 2 * t by linarith))
    refine le_of_sq_le_sq ((flat S fine ht le (low.trans (Nat.pow_le_pow_right (by omega) (by omega))) hb hb'
      far far (by rwa [sub_self, abs_zero]) ?_ γ).trans_eq ?_) (by positivity)
    · rw [eq, log_mul (by positivity) hb.ne', log_pow, abs_sub_comm, add_sub_cancel_right, abs_of_nonneg nonneg]
    · rw [mul_pow, sq_sqrt C₁.cast_nonneg, sq, ← rpow_add (by linarith)]
      norm_num
  have higher : X ≤ q ^ j * X := le_mul_of_one_le_left hX.le (one_le_pow₀ (mod_cast hq.one_le))
  refine (Finset.expect_le_expect fun v _ => ((S.atDepth v δ).gap_le_gap_add_dist ..).trans (add_le_add
    ((S.atDepth v δ).gap_le_localDistance ..) (add_le_add (near le_rfl (γ v)) (near higher (S.frob v ^ j * γ v))))).trans ?_
  have one_le : 1 ≤ (t : ℝ) ^ (9 / 20 : ℝ) := one_le_rpow ht' (by norm_num)
  rw [Finset.expect_add_distrib, Fintype.expect_const]
  linarith [inv_le_one_of_one_le₀ (one_le_two.trans two), mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans one_le)]

theorem box_congruent (A : ℕ) : ∃ C : ℕ, ∀ (S : W.Stage) {t n : ℕ}, S.level ≤ L.kernel n → 1 ≤ t → t ≤ n →
    n ≤ (2 * t) ^ A → ∀ {b X δ : ℝ}, 0 < b → (2 * t) ^ C ≤ X → 0 < δ → δ ≤ (2 * t) ^ A * (b * X) →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ (j : ℕ) (γ : S.Place q → Γ),
    𝔼 v, ((S.atDepth v δ).dis (R.box S t n b X (γ v)) (R.box S t n b (q ^ j * X) (S.frob v ^ j * γ v)) ^ 2 +
      (S.atDepth v δ).dis (R.box S t n b (q ^ j * X) (S.frob v ^ j * γ v)) (R.box S t n b X (γ v)) ^ 2) ≤
      C * (t : ℝ) ^ (19 / 20 : ℝ) := by
  obtain ⟨C₀, key⟩ := hR.box_gap_le hI A
  obtain ⟨C₁, bounds⟩ := R.box_bounds W
  obtain ⟨C, h₀, h₁⟩ := ((large C₀).and (large (4 * √C₁ * C₀))).exists
  refine ⟨C, fun S t n fine ht le low b X δ hb far hδ deep q hq good j γ => ?_⟩
  have hX : 0 < X := lt_of_lt_of_le (by positivity) far
  have hX' : 0 < q ^ j * X := by have := hq.pos; positivity
  have norm {Y} (hY : 0 < Y) (γ) : dist (R.box S t n b Y γ) 0 ≤ √(C₁ * t) :=
    le_sqrt_of_sq_le (bounds S le hb hY γ).1
  have mean := mul_le_mul_of_nonneg_left (key S fine ht le low hb (far_mono ht far h₀) hδ deep hq good j γ)
    (show 0 ≤ 2 * (√(C₁ * t) + √(C₁ * t)) by positivity)
  rw [Finset.mul_expect] at mean
  refine ((Finset.expect_le_expect fun v _ => ?_).trans mean).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity)))
  · exact ((S.atDepth v δ).localDistance_sq_add_sq_le ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((dist_triangle_right _ _ 0).trans (add_le_add (norm hX _) (norm hX' _)))
        two_pos.le) ((S.atDepth v δ).gap_nonneg ..))
  · rw [show (19 / 20 : ℝ) = 1 / 2 + 9 / 20 by norm_num, rpow_add (by positivity), ← sqrt_eq_rpow,
      sqrt_mul C₁.cast_nonneg]
    ring

end FontaineMazurTheory.Boxes.AdicRep.Reader.IsBalanced
