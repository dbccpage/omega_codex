import Gln.Reciprocity.FontaineMazur.BaseCurve.Span.FlatProfiles
import Gln.Reciprocity.FontaineMazur.BaseCurve.TailFamily.Main

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

theorem val_finset_sup_le_card_mul {X α : Type*} [CompleteMetricLattice X] (s : Finset α) {A : α → X} {c : ℝ}
    (h : ∀ a, val (A a) ≤ c) : val (s.sup A) ≤ s.card * c := by
  have := relVal_finset_sup_le_sum s A ⊥
  simp only [relVal, inf_bot_eq, CompleteMetricLattice.val_bot, sub_zero] at this
  exact this.trans (by simpa using Finset.sum_le_card_nsmul s _ c fun a _ => h a)

theorem exp_neg_cutoff_sub_le {L : ℕ} (hL : 2 ≤ L) : exp (-(cutoff L - 2 / L)) ≤ 3 * exp (-cutoff L) := by
  rw [neg_sub, sub_eq_add_neg, exp_add]
  gcongr
  have : exp (2 / L) ≤ exp 1 := exp_le_exp.2 (div_le_one_of_le₀ (by exact_mod_cast hL) (by positivity))
  linarith [exp_one_lt_d9]

namespace Stairs

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} (S : Stairs G.toBundle P)

def HoldsTails (L : ℕ) (F : Finset ℕ) (M : G.Sub) : Prop :=
  ∀ u, relVal (S.tails L F u) M ≤ exp (-cutoff L) / (L : ℝ) ^ 10

def spanDim (L : ℕ) (F : Finset ℕ) : ℝ := sInf (val '' {M | S.HoldsTails L F M})

def sumOver (L : ℕ) (F : Finset ℕ) (s : Finset ℝ) (a : ℝ) : G.Sub :=
  s.sup fun b => tail G (cutoff L - 2 / L) (S.profileSum L (insert 0 F) (a + b))

structure IsSparseNet (L : ℕ) (F : Finset ℕ) (s : Finset ℝ) : Prop where
  two_le : 2 ≤ L
  pos : 0 < S.spanDim L F
  holds : ∀ a u, relVal (S.tails L F u) (S.sumOver L F s a) ≤ exp (-cutoff L) / (L : ℝ) ^ 11
  card_le : s.card * exp (-cutoff L) ≤ 32 * (L : ℝ) ^ 9 * S.spanDim L F

variable {S} {L : ℕ} {F : Finset ℕ} {M : G.Sub} {s : Finset ℝ}

theorem holdsTails_of_le (hL : 2 ≤ L) {A : ℕ} (hA : 10 ≤ A)
    (h : ∀ u, relVal (S.tails L F u) M ≤ exp (-cutoff L) / (L : ℝ) ^ A) : S.HoldsTails L F M :=
  fun u => (h u).trans (by gcongr; exact_mod_cast (by omega : 1 ≤ L))

theorem HoldsTails.spanDim_le (h : S.HoldsTails L F M) : S.spanDim L F ≤ val M :=
  csInf_le ⟨0, by rintro _ ⟨M, -, rfl⟩; exact CompleteMetricLattice.val_nonneg M⟩ ⟨M, h, rfl⟩

theorem le_spanDim {c : ℝ} (X : G.Sub) (h : ∀ M, S.HoldsTails L F M → relVal X M ≤ c) :
    val X - c ≤ S.spanDim L F := by
  refine le_csInf ⟨_, ⊤, fun u => ?_, rfl⟩ ?_
  · rw [relVal_eq_zero_iff.2 le_top]; positivity
  · rintro _ ⟨M, hM, rfl⟩
    linarith [h M hM, val_sub_val X M, relVal_nonneg M X]

theorem HoldsTails.relVal_sup_le (h : S.HoldsTails L F M) {α : Type*} (s : Finset α) (pt : α → ℝ) :
    relVal (s.sup fun a => S.tails L F (pt a)) M ≤ s.card * (exp (-cutoff L) / (L : ℝ) ^ 10) :=
  (relVal_finset_sup_le_sum ..).trans <| by simpa using Finset.sum_le_card_nsmul s _ _ fun a _ => h (pt a)

variable (S) in
theorem exists_independent (hL : 2 ≤ L) (zero : 0 ∉ F) : ∃ (s : Finset (ℕ × ℕ)) (pt : ℕ × ℕ → ℝ),
    (s.card : ℝ) = F.card * (4 ^ L * L ^ 48 / 4) ∧ ∑ a ∈ s, val (S.tails L F (pt a)) ≤
      val (s.sup fun a => S.tails L F (pt a)) + s.card ^ 2 * (exp (-cutoff L) * exp (-((L : ℝ) ^ 2 / 3) / 8)) := by
  obtain ⟨n, pt, hn, short_flat, short_orth, long_flat⟩ := S.exists_groups hL
  refine ⟨F ×ˢ .range n, fun a => pt a.1 a.2, by simp [hn], sum_val_tail_le _ _
    (x := fun a b => S.profileSum L {if b.1 = a.1 then 0 else b.1} (pt b.1 b.2)) (by positivity)
    (fun _ => S.isGaussian_profileSum _ _ _) (fun _ _ _ => S.jointlyGaussian_profileSum _ _ _ _ _)
    (fun _ _ => by simp [S.norm_profileSum_sq hL]) ?_⟩
  simp only [Prod.forall, Finset.mem_product, Finset.mem_range]
  rintro i j ⟨hi, hj⟩
  have each : ∀ f, ∃ K, IsFlat K ∧ S.profile L (pt i j) f ∈ K ∧ ∀ i' ∈ F, ∀ j' < n, (i', j') ≠ (i, j) →
      (if i' = i then 0 else i') = f →
      S.profile L (pt i' j') f ∈ K ∧ ⟪S.profile L (pt i' j') f, S.profile L (pt i j) f⟫ = 0 := by
    intro f
    rcases eq_or_ne f 0 with rfl | ne
    · obtain ⟨K, flat, mem⟩ := short_flat i
      refine ⟨K, flat, mem j hj, fun i' hi' j' hj' other e => ?_⟩
      obtain rfl : i' = i := by grind
      exact ⟨mem j' hj', short_orth i' j j' (by simpa using other)⟩
    · obtain ⟨K, flat, own, mem⟩ := long_flat i (if f = i then i + 1 else f) (by grind) j hj
      simp only [S.profile_of_ne _ _ ne]
      refine ⟨K, flat, own, fun i' _ j' hj' _ e => ?_⟩
      rw [show i' = if f = i then i + 1 else f by grind]
      exact mem j' hj'
  choose K flat own other using each
  obtain ⟨K', flat', mem⟩ := exists_isFlat_copySum (insert 0 F) flat
  refine ⟨K', flat', mem _ le_rfl _ fun f _ => own f, ?_⟩
  rintro i' j' ⟨hi', hj'⟩ ne
  have h := other _ i' hi' j' hj' ne rfl
  have hf : (if i' = i then 0 else i') ∈ insert 0 F := by split_ifs <;> simp [hi']
  generalize (if i' = i then 0 else i') = f at h hf
  refine ⟨mem _ (Finset.singleton_subset_iff.2 hf) _ (by simpa using h.1), ?_, ?_⟩ <;>
    rw [profileSum, profileSum, S.inner_copySum fun _ _ => S.profile_mem .., Finset.singleton_inter_of_mem hf,
      Finset.sum_singleton]
  · exact h.2
  · rw [EuclideanCone.inner_self, S.norm_profile_sq hL]

variable (S) in
theorem eventually_le_spanDim : ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F →
    F.card * (4 ^ L * (L : ℝ) ^ 48 * exp (-cutoff L)) ≤ 16 * S.spanDim L F := by
  filter_upwards [eventually_ge_atTop 1000, eventually_exp_neg_sq_le one_pos 10, eventually_pow_le_card 1 48]
    with L hL small big F hF
  have hL' : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨s, pt, card, le⟩ := S.exists_independent (L := L) (by omega) hF.zero
  have h₁ := le_spanDim _ fun M (h : S.HoldsTails L F M) => h.relVal_sup_le s pt
  have h₂ := Finset.card_nsmul_le_sum s _ _ fun a _ => S.le_val_tails (by omega) hF (pt a)
  have quarter : 1 / (L : ℝ) ^ 10 ≤ 1 / 4 := by
    gcongr; exact le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have four : (4 : ℝ) ^ L ≤ exp (L * 3) := by rw [exp_nat_mul]; gcongr; linarith [add_one_le_exp 3]
  have k : (F.card : ℝ) ≤ exp (L * 3) := le_trans (by exact_mod_cast hF.card_le) four
  have few : s.card * exp (-((L : ℝ) ^ 2 / 3) / 8) ≤ 1 / 4 := calc
    _ ≤ exp (L * 3) * (exp (L * 3) * exp (L * 3) / 4) * exp (-((L : ℝ) ^ 2 / 3) / 8) := by
      rw [card]; gcongr; linarith [big F hF]
    _ = exp (L * 3 + L * 3 + L * 3 + -((L : ℝ) ^ 2 / 3) / 8) / 4 := by simp only [exp_add]; ring
    _ ≤ _ := by gcongr; exact exp_le_one_iff.2 (by nlinarith)
  rw [one_mul] at small
  rw [nsmul_eq_mul] at h₂
  have := mul_le_mul_of_nonneg_left (add_le_add_three few quarter (small.trans quarter))
    (show 0 ≤ s.card * exp (-cutoff L) by positivity)
  linear_combination 16 * (this + h₁ + h₂ + le) - 4 * exp (-cutoff L) * card

variable (S) in
theorem eventually_exists_isSparseNet : ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F → (∃ s, S.IsSparseNet L F s) ∧
    S.spanDim L F ≤ 6 * (L : ℝ) ^ 9 * (F.card * (4 ^ L * (L : ℝ) ^ 48 * exp (-cutoff L))) := by
  filter_upwards [eventually_ge_atTop 2, S.eventually_le_spanDim, S.eventually_exists_net] with L hL low net F hF
  obtain ⟨s, card, holds⟩ := net F hF
  have card : (s.card : ℝ) ≤ 2 * F.card * 4 ^ L * L ^ 57 := by exact_mod_cast card
  have low := low F hF
  have := hF.card_pos
  refine ⟨⟨s, hL, ?_, holds, ?_⟩, ?_⟩
  · linarith [show 0 < F.card * (4 ^ L * (L : ℝ) ^ 48 * exp (-cutoff L)) by positivity]
  · linear_combination exp (-cutoff L) * card + 2 * (L : ℝ) ^ 9 * low
  · refine (holdsTails_of_le hL (by norm_num) (holds 0)).spanDim_le.trans <|
      (val_finset_sup_le_card_mul s fun _ =>
        (val_tail_le (S.isGaussian_profileSum _ _ _) _).trans (exp_neg_cutoff_sub_le hL)).trans ?_
    linear_combination 3 * exp (-cutoff L) * card

namespace IsSparseNet

variable (h : S.IsSparseNet L F s) (a : ℝ)
include h

theorem holdsTails : S.HoldsTails L F (S.sumOver L F s a) := holdsTails_of_le h.two_le (by norm_num) (h.holds a)

theorem val_pos : 0 < val (S.sumOver L F s a) := h.pos.trans_le (h.holdsTails a).spanDim_le

theorem card_mul_le : s.card * (exp (-cutoff L) / (L : ℝ) ^ 10) ≤ 32 / L * S.spanDim L F := by
  have := h.two_le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact h.card_le.trans_eq (by field_simp)

theorem le_val_sup : (1 - 2 / L) * val (S.sumOver L F s a) ≤ val (s.sup fun b => S.tails L F (a + b)) := calc
  _ ≤ exp (-(2 / L)) * (exp (2 / L) * val (s.sup fun b => S.tails L F (a + b))) :=
    mul_le_mul (one_sub_le_exp_neg _) (val_sup_tail_sub_le s _ (by positivity) _) (h.val_pos a).le (exp_nonneg _)
  _ = _ := by rw [← mul_assoc, ← exp_add]; simp

theorem relVal_le (hM : S.HoldsTails L F M) : relVal (S.sumOver L F s a) M ≤ 34 / L * val (S.sumOver L F s a) := by
  have le : (s.sup fun b => S.tails L F (a + b)) ≤ S.sumOver L F s a :=
    Finset.sup_mono_fun fun _ _ => tail_anti (sub_le_self _ (by positivity)) _
  have := relVal_triangle (S.sumOver L F s a) (s.sup fun b => S.tails L F (a + b)) M
  rw [relVal_of_ge le] at this
  linear_combination this + h.le_val_sup a + hM.relVal_sup_le s (a + ·) + h.card_mul_le +
    32 / (L : ℝ) * (h.holdsTails a).spanDim_le

theorem le_spanDim : (1 - 34 / L) * val (S.sumOver L F s a) ≤ S.spanDim L F := by
  linear_combination Stairs.le_spanDim _ fun M => h.relVal_le a (M := M)

theorem exists_degGE {η : ℝ} (pos : 0 < η) : ∃ a, (S.sumOver L F s a).DegGE (-(η * val (S.sumOver L F s a))) := by
  obtain ⟨C, hC⟩ := S.exists_degGE_tail_profileSum h.two_le (insert 0 F) (cutoff L - 2 / L)
  have sum : ∀ (s : Finset ℝ) a, (S.sumOver L F s a).DegGE (-((∑ b ∈ s, C * exp b) * exp a)) := fun s a => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨by simp [sumOver], by simp [sumOver]⟩
    | cons b s _ ih =>
      have hb := hC (a + b)
      have := liouville hb.1 ih.1 le_rfl
      rw [contact_zero] at this
      rw [sumOver, Finset.sup_cons, Finset.sum_cons, ← sumOver]
      rw [exp_add] at hb
      exact ⟨hb.1.sup ih.1, by linarith [hb.2, ih.2, Bundle.IsNeutral.deg_nonpos (hb.1.inf ih.1)]⟩
  obtain ⟨a, ha⟩ := ((tendsto_exp_atBot.const_mul (∑ b ∈ s, C * exp b)).eventually_lt_const
    (u := η * S.spanDim L F) (by simpa using mul_pos pos h.pos)).exists
  exact ⟨a, (sum s a).1, by linear_combination (sum s a).2 + ha.le + η * (h.holdsTails a).spanDim_le⟩

end IsSparseNet

variable (S) in
theorem eventually_exists_factors {η : ℝ} (pos : 0 < η) : ∀ᶠ L : ℕ in atTop, ∃ F, IsLong L F ∧ ∀ F' ⊆ F,
    η ≤ F'.card / F.card → IsLong L F' ∧ (F'.card / F.card - η) * S.spanDim L F ≤ S.spanDim L F' := by
  have log_two : 0 < log 2 := by positivity
  have large : ∀ᶠ x : ℝ in atTop, log 6 + log 16 - η * log η + 9 * log x ≤ η * log 2 * x := by
    filter_upwards [((Asymptotics.isLittleO_const_id_atTop (log 6 + log 16 - η * log η)).add
      (isLittleO_log_id_atTop.const_mul_left 9)).bound (mul_pos pos log_two), eventually_ge_atTop 0] with x h hx
    exact (le_abs_self _).trans (by simpa [abs_of_nonneg hx] using h)
  filter_upwards [eventually_ge_atTop 2, S.eventually_le_spanDim, S.eventually_exists_isSparseNet,
    tendsto_natCast_atTop_atTop.eventually large] with L hL low up large
  have long : ∀ F ⊆ Finset.Icc 1 (4 ^ L), 2 ^ L ≤ F.card → IsLong L F := fun F sub le =>
    ⟨fun h => by simpa using sub h, le, by simpa using Finset.card_le_card sub⟩
  have dim_pos : ∀ {F}, IsLong L F → 0 < S.spanDim L F := fun h => (up _ h).1.choose_spec.pos
  have all : 2 ^ L ≤ (Finset.Icc 1 (4 ^ L)).card := by simpa using Nat.pow_le_pow_left (by norm_num) L
  obtain ⟨F, mem, least⟩ := ((Finset.Icc 1 (4 ^ L)).powerset.filter (2 ^ L ≤ ·.card)).exists_min_image
    (fun F => log (S.spanDim L F) - (1 + η) * log F.card) ⟨_, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, all⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset, and_imp] at mem least
  have hF := long F mem.1 mem.2
  have k_pos : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have many : (2 : ℝ) ^ L ≤ η * F.card := by
    have A_pos : 0 < 4 ^ L * (L : ℝ) ^ 48 * exp (-cutoff L) := by positivity
    generalize 4 ^ L * (L : ℝ) ^ 48 * exp (-cutoff L) = A at low up A_pos
    have := dim_pos hF
    have h₁ := log_le_log (by positivity) (low F hF)
    have h₂ := log_le_log (dim_pos (long _ le_rfl all)) (up _ (long _ le_rfl all)).2
    have h₃ := least _ le_rfl all
    rw [show ((Finset.Icc 1 (4 ^ L)).card : ℝ) = (2 ^ 2) ^ L by norm_num] at h₂ h₃
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_mul, log_pow] at h₁ h₂ h₃ ⊢
    push_cast at h₂ h₃
    exact le_of_mul_le_mul_left (by linarith) pos
  refine ⟨F, hF, fun F' sub le => ?_⟩
  have card : 2 ^ L ≤ F'.card := by exact_mod_cast many.trans ((le_div_iff₀ k_pos).1 le)
  have hF' := long F' (sub.trans mem.1) card
  have t_pos := pos.trans_le le
  have h₁ := least F' (sub.trans mem.1) card
  have h₂ := log_div (x := F'.card) (by exact_mod_cast hF'.card_pos.ne') k_pos.ne'
  generalize (F'.card / F.card : ℝ) = t at *
  have := dim_pos hF
  have h₃ : t - 1 ≤ t * log t := by
    have := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos t_pos) t_pos.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ t_pos.ne'] at this
  refine ⟨hF', ?_⟩
  calc (t - η) * S.spanDim L F ≤ t * exp (η * log t) * S.spanDim L F := by
        gcongr
        linear_combination t * add_one_le_exp (η * log t) + η * h₃ + η * t_pos.le
    _ ≤ _ := by
      rw [← log_le_log_iff (by positivity) (dim_pos hF')]
      simp (disch := positivity) only [log_mul, log_exp, h₂]
      linarith

end Stairs

end FontaineMazurTheory.FirstCurve
