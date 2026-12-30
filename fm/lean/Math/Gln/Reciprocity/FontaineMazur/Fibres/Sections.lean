import Gln.Reciprocity.FontaineMazur.Fibres.IntersectionOfConditions
import Gln.Reciprocity.FontaineMazur.Fibres.AvoidingDivisor

noncomputable section

open Finset Real MetricLattice RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.Fibres

open Bundle

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ} {b θ Γ T x₀ : ℝ}
  {J : Jets V S b θ Γ T} {z : Marking K W} {centres : Finset ℝ}

abbrev levels (θ : ℝ) : Set ℝ := Set.Icc 0 (1 - 6 * θ)

variable (J z centres) in
def Vanishes (τ : Tensor S W Q) (t : ℝ) (M : Q.Sub) : Prop := ∀ c ∈ centres, ∀ κ, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
  M ≤ τ.left (J.jet t σ c (θ / 2 + 3 * θ ^ 2) κ) ⊔ τ.right ((z c κ).step (-σ))

theorem Vanishes.mono {τ : Tensor S W Q} {t : ℝ} {M M' : Q.Sub} (h : Vanishes J z centres τ t M)
    (le : M' ≤ M) : Vanishes J z centres τ t M' := fun c hc κ σ hσ => le.trans (h c hc κ σ hσ)

variable (J z centres x₀) in
structure Sections (τ : Tensor S W Q) (U : Q.Sub) (M : ℝ → Q.Sub) : Prop extends Setup J z centres x₀ where
  le_val : 1 + gridMean θ centres z - 7 * (Γ * θ) ≤ val U
  le : ∀ t ∈ levels θ, M t ≤ τ.left (J.twist t) ⊓ U
  slopes : ∀ t ∈ levels θ, SlopesGE Sub.deg ⊥ (M t) (-(t * J.weight) - b * (T + 1) / θ ^ 7)
  val_le : ∀ t ∈ levels θ, val (τ.left (J.twist t) ⊓ U) - θ ^ 3 ≤ val (M t)
  vanishes : ∀ t ∈ levels θ, Vanishes J z centres τ t (τ.left (J.twist t) ⊓ U)

def conditions (J : Jets V S b θ Γ T) (τ : Tensor S W Q) (centres : Finset ℝ) (Y : ℝ → K → ℕ → W.Sub)
    (t : ℝ) : Q.Sub :=
  ((centres ×ˢ (univ : Finset K)) ×ˢ range ⌊1 / θ⌋₊).inf fun i =>
    τ.left (J.jet t ((i.2 + 1 : ℕ) * θ) i.1.1 (θ / 2 + 3 * θ ^ 2) i.1.2) ⊔ τ.right (Y i.1.1 i.1.2 i.2)

namespace Setup

variable (H : Setup J z centres x₀) (τ : Tensor S W Q) {Y : ℝ → K → ℕ → W.Sub} {t : ℝ}
include H

theorem two_mul_le : 2 * θ ≤ Γ * θ := mul_le_mul_of_nonneg_right H.two_le H.pos.le

theorem tiny : θ ≤ 1 / 200 := by linarith [H.two_mul_le, H.small]

theorem sq_le : θ ^ 2 ≤ θ / 200 := by nlinarith [H.tiny, H.pos]

theorem conductor_pos : 0 < Γ := by linarith [H.two_le]

theorem inv_le : Γ⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos H.two_le

theorem radius_mem : θ / 2 + 3 * θ ^ 2 ∈ Set.Icc 0 θ := by
  have := H.pos
  exact ⟨by positivity, by linarith [H.sq_le]⟩

theorem le_one (ht : t ∈ levels θ) : t ≤ 1 := by linarith [ht.2, H.pos]

theorem twist_zero : J.twist 0 = ⊤ :=
  eq_of_le_of_val_le le_top (by rw [J.val_twist ⟨le_rfl, zero_le_one⟩]; simp [H.dim_curve])

theorem isBounded (u : ℝ) (κ : K) : (z u κ).IsBounded Γ⁻¹ :=
  isBounded_of_le (inv_nonneg.2 H.conductor_pos.le) (H.const_le u κ) (H.le_zero u κ)

theorem neg_one_le_gridMean : -1 ≤ gridMean θ centres z := by
  have := H.conductor_pos
  have h : ∑ c ∈ centres, -Γ⁻¹ ≤ ∑ c ∈ centres, 𝔼 κ, (z c κ).mean := sum_le_sum fun c _ =>
    le_expect univ_nonempty fun κ _ => (mean_const_of H.dim_eq _).ge.trans (mean_mono (H.const_le c κ))
  rw [sum_const, nsmul_eq_mul] at h
  have le := (div_le_one this).2 H.card_le
  unfold gridMean
  linear_combination mul_le_mul_of_nonneg_left h H.pos.le + le

theorem inf_conditions {s : Finset ℝ} (sub : s ⊆ centres) (ht : 0 ≤ t) :
    τ.left (J.twist t) ⊓ conditions J τ s Y 0 = τ.left (J.twist t) ⊓ conditions J τ s Y t := by
  refine eq_of_forall_le_iff fun X => ?_
  simp only [conditions, le_inf_iff, Finset.le_inf_iff]
  refine and_congr_right fun le => forall₂_congr fun i hi => ?_
  rw [J.jet_eq_inf ht (mul_nonneg (Nat.cast_nonneg _) H.pos.le) H.radius_mem
    (H.avoids _ (sub (mem_product.1 (mem_product.1 hi).1).1)), τ.left_inf_sup_right, le_inf_iff]
  exact (and_iff_right (le_sup_of_le_left le)).symm

theorem vanishes_conditions (hY : ∀ c κ (j : ℕ), Y c κ j ≤ (z c κ).step (-(j * θ))) (ht : 0 ≤ t) :
    Vanishes J z centres τ t (conditions J τ centres Y t) := by
  intro c hc κ σ hσ
  have pos := H.pos
  have h₁ : ⌊σ / θ⌋₊ * θ ≤ σ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg hσ.1 pos.le))
  have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (σ / θ))
  rcases lt_or_ge ⌊σ / θ⌋₊ ⌊1 / θ⌋₊ with lt | ge
  · refine (inf_le (b := ((c, κ), ⌊σ / θ⌋₊)) (by simpa [hc] using lt)).trans (sup_le_sup
      (τ.left_mono (J.jet_anti ht H.radius_mem.1 hσ.1 (by simpa using h₂.le) _ _))
      (τ.right_mono ((hY _ _ _).trans ((z c κ).antitone_step (neg_le_neg h₁)))))
  · have h₃ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (1 / θ))
    have : (⌊1 / θ⌋₊ : ℝ) ≤ ⌊σ / θ⌋₊ := by exact_mod_cast ge
    simp [const_le_iff.1 (H.const_le c κ) (-σ) (by nlinarith [H.tiny, H.inv_le])]

theorem le_val_conditions (mono : ∀ c κ, Monotone (Y c κ))
    (sum : ∀ c κ q, ∑ j ∈ range q, θ * (1 - val (Y c κ j)) ≤ 2 * θ - (z c κ).mean) :
    1 + gridMean θ centres z - 7 * (Γ * θ) ≤ val (conditions J τ centres Y 0) := by
  have pos := H.pos
  have key : relVal ⊤ (conditions J τ centres Y 0) ≤
      ∑ c ∈ centres, 𝔼 κ, (θ + 7 * θ ^ 2) * (2 * θ - (z c κ).mean) := by
    simp only [Fintype.expect_eq_sum_div_card, sum_div]
    rw [conditions, inf_product_left, ← sum_product']
    refine (relVal_finset_inf_le_sum _ _ _).trans (sum_le_sum fun v _ => ?_)
    refine (relVal_conditions_le τ (A := fun j => J.jet 0 (j * θ) v.1 (θ / 2 + 3 * θ ^ 2) v.2)
      (by simp [J.jet_zero, H.twist_zero]) (mono v.1 v.2) _).trans ?_
    grw [← sum v.1 v.2 ⌊1 / θ⌋₊]
    rw [mul_sum, sum_div]
    refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (J.relVal_jet le_rfl H.radius_mem.1
      (by positivity) (by gcongr; simp) _ _) (sub_nonneg.2 (val_mono le_top))).trans (le_of_eq ?_)
    rw [Bundle.val_top, H.dim_eq]; push_cast; ring
  simp only [← mul_expect, expect_sub_distrib, Fintype.expect_const, ← mul_sum, sum_sub_distrib, sum_const,
    nsmul_eq_mul, relVal, top_inf_eq, Bundle.val_top, τ.dim_eq, H.dim_eq, H.dim_curve] at key
  have h₁ := mul_le_mul_of_nonneg_left H.neg_one_le_gridMean pos.le
  have h₂ := mul_le_mul_of_nonneg_left H.card_le (by positivity : 0 ≤ θ + 7 * θ ^ 2)
  have h₃ := mul_le_mul_of_nonneg_left H.sq_le H.conductor_pos.le
  unfold gridMean at *
  linarith [H.two_mul_le]

theorem order_mem {j : ℕ} (hj : j ∈ range ⌊1 / θ⌋₊) : ((j + 1 : ℕ) * θ) ∈ Set.Icc (0 : ℝ) 1 :=
  have pos := H.pos
  ⟨by positivity, (le_div_iff₀ pos).1 ((Nat.le_floor_iff (by positivity)).1 (mem_range.1 hj))⟩

theorem conductor_le : 3 * Γ ≤ 1 / θ := by rw [le_div_iff₀ H.pos]; linarith [H.small]

theorem slopes_centre (ht : t ∈ levels θ) {σ c : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ centres) (κ : K) :
    SlopesLE Sub.deg (J.jet t σ c (θ / 2 + 3 * θ ^ 2) κ) (J.twist t) (b * (1 / θ + T) - t * J.weight) := by
  have pos := H.pos; have hb := H.scale_pos; have hΓ := H.conductor_pos; have := hσ.1
  refine (J.slopes_jet ht hσ H.radius_mem _ _).mono ?_
  gcongr
  refine (mul_le_of_le_one_right (add_nonneg (sub_nonneg.2 (H.le_one ht)) (by positivity))
    (exp_le_one_iff.2 (H.centre_nonpos _ hc))).trans ?_
  nlinarith [hσ.2, ht.1, H.small, H.two_le, H.conductor_le]

theorem relVal_centre (ht : 0 ≤ t) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) (κ : K) :
    relVal (J.twist t) (J.jet t σ c (θ / 2 + 3 * θ ^ 2) κ) ≤ 3 * θ / Fintype.card K := by
  have pos := H.pos
  have := J.relVal_jet ht H.radius_mem.1 le_rfl hσ.1 c κ
  rw [J.jet_zero, sub_zero] at this
  grw [this, hσ.2]
  gcongr ?_ / _
  linarith [H.sq_le]

theorem cost_sum_conditions_le_div_pow_three {s : Finset ℝ} (sub : s ⊆ centres) :
    ∑ _ ∈ (s ×ˢ (univ : Finset K)) ×ˢ range ⌊1 / θ⌋₊, 3 * θ / Fintype.card K * (b / θ) ≤ b / θ ^ 3 := by
  have pos := H.pos; have hb := H.scale_pos
  calc _ = 3 * (θ * #s) * ⌊1 / θ⌋₊ * (b / θ) := by
        simp only [sum_const, card_product, card_univ, card_range, nsmul_eq_mul]; push_cast; field_simp
    _ ≤ 1 / θ * (1 / θ) * (b / θ) := by
        gcongr ?_ * ?_ * _
        exacts [by grw [sub]; linarith [H.card_le, H.conductor_le], Nat.floor_le (by positivity)]
    _ = _ := by ring

theorem mul_add_inv_pow_le_div_pow_four_for_cost : b * (2 * T + 1 / θ + 1 / θ ^ 3) ≤ b * (T + 1) / θ ^ 4 := by
  have pos := H.pos; have hb := H.scale_pos; have hT := H.nonneg
  calc _ = b * (2 * θ ^ 4 * T + (θ ^ 3 + θ)) / θ ^ 4 := by field_simp; ring
    _ ≤ b * (1 * T + 1) / θ ^ 4 := by gcongr b * (?_ * T + ?_) / _ <;> grw [H.tiny] <;> norm_num
    _ = _ := by ring

variable [W.IsNeutral]

theorem deg_conditions (hY : ∀ c κ j, (Y c κ j).DegGE (-(b / θ))) (ht : t ∈ levels θ) :
    (τ.left (J.twist t) ⊓ conditions J τ centres Y t).DegGE
      (-(t * J.weight) * val (τ.left (J.twist t) ⊓ conditions J τ centres Y t) - b * (T + 1) / θ ^ 4) := by
  have pos := H.pos; have hb := H.scale_pos; have hT := H.nonneg
  have fin := (J.slopes_twist ht).finDeg_right
  obtain ⟨fin', le⟩ := slopeExcess_conditions_le τ ((centres ×ˢ (univ : Finset K)) ×ˢ range ⌊1 / θ⌋₊) fin
    (fun i hi => H.slopes_centre ht (H.order_mem (mem_product.1 hi).2) (mem_product.1 (mem_product.1 hi).1).1 i.1.2)
    fun i _ => hY i.1.1 i.1.2 i.2
  have le' := (le_slopeExcess Sub.deg _ (τ.finDeg_left fin) inf_le_left le_rfl).trans (le.trans
    ((sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (H.relVal_centre ht.1 (H.order_mem (mem_product.1 hi).2) _ _) (by positivity)).trans (H.cost_sum_conditions_le_div_pow_three subset_rfl)))
  refine ⟨fin', ?_⟩
  rw [τ.deg_left fin, τ.val_left, H.dim_eq, J.val_twist ⟨ht.1, H.le_one ht⟩, ← conditions] at le'
  have := mul_nonneg (by positivity : 0 ≤ b * (1 / θ + T)) (add_nonneg ht.1
    (CompleteMetricLattice.val_nonneg (τ.left (J.twist t) ⊓ conditions J τ centres Y t)))
  linear_combination le' + H.mul_add_inv_pow_le_div_pow_four_for_cost + this + J.deg_twist ht

theorem exists_sections_of (mono : ∀ c κ, Monotone (Y c κ)) (deg : ∀ c κ j, (Y c κ j).DegGE (-(b / θ)))
    (le : ∀ c κ (j : ℕ), Y c κ j ≤ (z c κ).step (-(j * θ)))
    (sum : ∀ c κ q, ∑ j ∈ range q, θ * (1 - val (Y c κ j)) ≤ 2 * θ - (z c κ).mean) :
    ∃ M, Sections x₀ J z centres τ (conditions J τ centres Y 0) M := by
  have pos := H.pos; have hb := H.scale_pos; have hT := H.nonneg
  have (t) (ht : t ∈ levels θ) := exists_slopesGE (c := b * (T + 1) / θ ^ 7) (e := θ ^ 3)
    ((τ.slopesLE_bot (J.slopes_twist ht) (.of_neutral .top)).sub (H.deg_conditions τ deg ht).1 bot_le (by simp))
    (by positivity) (le_trans (le_of_eq (by field_simp; ring)) (H.deg_conditions τ deg ht).2)
  choose! M h₁ h₂ h₃ using this
  refine ⟨M, H, H.le_val_conditions τ mono sum, fun t ht => ?_, fun t ht => by simpa using h₂ t ht,
    fun t ht => ?_, fun t ht => ?_⟩ <;> rw [H.inf_conditions τ subset_rfl ht.1]
  exacts [h₁ t ht, h₃ t ht, (H.vanishes_conditions τ le ht.1).mono inf_le_right]

theorem exists_sections : ∃ U M, Sections x₀ J z centres τ U M := by
  choose Y mono deg le sum using fun c κ => exists_steps H.dim_eq H.pos (H.htLE c κ) (H.le_zero c κ)
  exact ⟨_, H.exists_sections_of τ mono deg le sum⟩

end Setup

end FontaineMazurTheory.Fibres
