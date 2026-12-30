import Gln.Reciprocity.FontaineMazur.Fibres.DivisibleValues

noncomputable section

open Finset Real MetricLattice RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.Fibres.Sections

open Bundle

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ} {b θ Γ T x₀ : ℝ}
  {J : Jets V S b θ Γ T} {z : Marking K W} {centres : Finset ℝ} {τ : Tensor S W Q} {t : ℝ}
  {U : Q.Sub} {M : ℝ → Q.Sub} (H : Sections x₀ J z centres τ U M)
include H

theorem val_sub_val_le (ht : t ∈ levels θ) {Y : ℝ → K → W.Sub}
    (h : ∀ u ∈ J.cells, ∀ κ, M t ≤ τ.left (J.jet t θ u (θ ^ 2) κ) ⊔ τ.right (Y u κ)) :
    val (τ.left (J.twist t) ⊓ U) - val (τ.left (J.twist (t + θ ^ 2)) ⊓ U) ≤
      θ ^ 3 + ∑ u ∈ J.cells, J.share u * 𝔼 κ, θ ^ 2 * val (Y u κ) := by
  obtain ⟨C, hC, inf⟩ := J.exists_parts ht.1
  obtain ⟨le, leU⟩ := le_inf_iff.1 (H.le t ht)
  have key : relVal (M t) (τ.left (J.twist (t + θ ^ 2))) ≤ ∑ u ∈ J.cells, J.share u * 𝔼 κ, θ ^ 2 * val (Y u κ) := by
    refine (relVal_mono le_rfl (τ.left_mono inf)).trans ?_
    simp only [Fintype.expect_eq_sum_div_card, sum_div, mul_sum]
    rw [map_inf, inf_comm, relVal_inf_eq_of_le le, map_finset_inf, ← sum_product']
    refine (relVal_finset_inf_le_sum _ _ _).trans (sum_le_sum fun v hv => ?_)
    have hu := (mem_product.1 hv).1
    refine (τ.relVal_le_of_le_sup le ((h _ hu v.2).trans (sup_le_sup_right (τ.left_mono (hC _ hu v.2).1) _))).trans ?_
    linear_combination mul_le_mul_of_nonneg_right (hC _ hu v.2).2 (CompleteMetricLattice.val_nonneg (Y v.1 v.2))
  rw [relVal, inf_comm] at key
  linarith [H.val_le t ht, val_mono (inf_le_inf_left (τ.left (J.twist (t + θ ^ 2))) leU)]

theorem le_val_add (level : t ∈ levels θ) {h : ℝ → K → RealFiltration W.Sub}
    (holds : ∀ u ∈ J.cells, ∀ κ, Holds τ (levels θ) M (J.jet · θ u (θ ^ 2) κ) (h u κ)) :
    gridMean θ centres z - 8 * (Γ * θ) ≤
      val (τ.left (J.twist t) ⊓ U) + ∑ u ∈ J.cells, J.share u * 𝔼 κ, (h u κ ⊓ const (t - 1)).mean := by
  have pos := H.pos; have sq : 0 < θ ^ 2 := by positivity
  have mono {f g : ℝ → K → ℝ} (le : ∀ u ∈ J.cells, ∀ κ, f u κ ≤ g u κ) :
      ∑ u ∈ J.cells, J.share u * 𝔼 κ, f u κ ≤ ∑ u ∈ J.cells, J.share u * 𝔼 κ, g u κ :=
    sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (expect_le_expect fun κ _ => le u hu κ) (J.share_nonneg u hu)
  have key (k : ℕ) (hk : k * θ ^ 2 ≤ 1 - 6 * θ + θ ^ 2) : val U - 1 - θ ^ 2 ≤ val (τ.left (J.twist (k * θ ^ 2)) ⊓ U) +
      k * θ ^ 3 + ∑ u ∈ J.cells, J.share u * 𝔼 κ, (h u κ ⊓ const (k * θ ^ 2 - 1 - θ ^ 2)).mean := by
    induction k with
    | zero =>
      have := mono (f := fun _ _ => -1 - θ ^ 2) (g := fun u κ => (h u κ ⊓ const (-1 - θ ^ 2)).mean) fun u hu κ => by
        rw [inf_of_le_right ((const_mono (by linarith)).trans (holds u hu κ).const_le), mean_const_of H.dim_eq]
      simp only [Fintype.expect_const, ← sum_mul, J.sum_share] at this
      simp only [Nat.cast_zero, zero_mul, zero_sub, H.twist_zero, map_top, top_inf_eq]
      linarith
    | succ k ih =>
      push_cast at hk ⊢
      have ht : k * θ ^ 2 ∈ levels θ := ⟨by positivity, by linarith⟩
      have h₁ := H.val_sub_val_le ht fun u hu κ => (holds u hu κ).le _ ht
      have h₂ := mono fun u _ κ => le_mean_inf_const_sub (h u κ) (sub_le_self (k * θ ^ 2 - 1) sq.le)
      simp only [sub_sub_cancel, expect_sub_distrib, mul_sub, sum_sub_distrib] at h₂
      rw [add_one_mul, show k * θ ^ 2 + θ ^ 2 - 1 - θ ^ 2 = k * θ ^ 2 - 1 by ring]
      linarith [ih (by linarith)]
  obtain ⟨k, h₁, h₂⟩ : ∃ k : ℕ, t ≤ k * θ ^ 2 ∧ k * θ ^ 2 ≤ t + θ ^ 2 := by
    refine ⟨⌈t / θ ^ 2⌉₊, (div_le_iff₀ sq).1 (Nat.le_ceil _), ?_⟩
    grw [(Nat.ceil_lt_add_one (div_nonneg level.1 sq.le)).le]
    rw [add_one_mul, div_mul_cancel₀ _ sq.ne']
  have one : k * θ ^ 2 ≤ 1 := by linarith [H.sq_le, level.2]
  have top := val_mono (inf_le_inf_right U (τ.left_mono (J.twist_anti level.1 h₁)))
  have := mono fun u _ κ => mean_mono (inf_le_inf_left (h u κ)
    (const_mono (by linarith : k * θ ^ 2 - 1 - θ ^ 2 ≤ t - 1)))
  linarith [key k (by linarith [level.2]), H.le_val, H.sq_le, H.two_mul_le, mul_le_mul_of_nonneg_left one pos.le]

theorem le_sum_mean {h : ℝ → K → RealFiltration W.Sub}
    (holds : ∀ u ∈ J.cells, ∀ κ, Holds τ (levels θ) M (J.jet · θ u (θ ^ 2) κ) (h u κ)) :
    gridMean θ centres z - 11 * (Γ * θ) ≤ ∑ u ∈ J.cells, J.share u * 𝔼 κ, (h u κ).mean := by
  have ht : 1 - 6 * θ ∈ levels θ := ⟨by linarith [H.tiny], le_rfl⟩
  have top := val_mono (inf_le_left (a := τ.left (J.twist (1 - 6 * θ))) (b := U))
  rw [τ.val_left, H.dim_eq, J.val_twist ⟨ht.1, H.le_one ht⟩] at top
  have := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (expect_le_expect (s := univ) fun κ _ =>
    mean_mono (inf_le_left (a := h u κ) (b := const (1 - 6 * θ - 1)))) (J.share_nonneg u hu)
  linarith [H.le_val_add ht holds, H.two_mul_le]

variable [W.IsNeutral]

theorem sum_mismatch_le {x μ δ : ℝ} {κ : K} {h h₀ : RealFiltration W.Sub}
    (least : ∀ h', Holds τ (levels θ) M (J.jet · θ x (θ ^ 2) κ) h' → μ ≤ h'.mean)
    (hh : Holds τ (levels θ) M (J.jet · θ x (θ ^ 2) κ) h) (le : h ≤ const 0) (bounded : h₀.IsBounded 1)
    (le₀ : h₀ ≤ h) {s : Finset ℕ} {j : ℕ → ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p ∉ bad ∧ 1 ≤ j p ∧ x₀ ≤ x + j p * log p)
    (hδ : 0 ≤ δ) (depth : 2 * Γ * δ ≤ b * exp x) {Y : W.Lat} {δ₀ δ₁ : Λ} (h₁ : 0 ≤ δ₀) (h₂ : 0 ≤ δ₁)
    (ge : -δ₀ +ᵥ W.o ≤ Y) (small : size δ₀ ≤ b * exp x)
    (maps : ∀ t ∈ levels θ, Maps τ (M t) (J.jet t θ x (θ ^ 2) κ) (δ₁ +ᵥ Y)) :
    ∑ p ∈ s, mismatch V p δ h₀ (fun g => eta V b z (x + j p * log p) (g ^ j p * κ)) ≤
      4 * (δ * (∑ p ∈ s, log p) * (h.mean - μ + 7 * (Γ * θ)) + (val Y + size δ₁ - b * exp x * μ +
        (2 * (Γ * θ) * (b * exp x) + θ * (b * exp x₀))) + size (δ₀ ⊓ ∑ p ∈ s, δ • P p)) +
      2 * ∑ p ∈ s, ∑ g, size (δ • V p g) * ((eta V b z (x + j p * log p) (g ^ j p * κ)).mean - h₀.mean) := by
  have hs' {v : ℕ × K} (hv : v ∈ s ×ˢ (univ : Finset K)) := hs _ (mem_product.1 hv).1
  have key := (H.steep x κ).sum_relVal_le (ι := ℕ × K) (d := fun v => δ • V v.1 v.2) least hh le
    ((V.apart (s ×ˢ univ)).smul fun _ _ => hδ)
    (y := fun v => eta V b z (x + j v.1 * log v.1) (v.2 ^ j v.1 * κ)) (ε := 7 * (Γ * θ))
    (fun v hv => H.isBounded_eta (hs' hv).2.2.2 _) (by linarith [H.two_mul_le, H.pos])
    (fun t ht v hv => H.maps_eta ht (hs' hv).1 (hs' hv).2.2.1 (hs' hv).2.2.2 hδ depth v.2 κ) h₁ h₂ ge small maps
  have total : ∑ v ∈ s ×ˢ (univ : Finset K), δ • V v.1 v.2 = ∑ p ∈ s, δ • P p := by
    rw [sum_product]
    exact sum_congr rfl fun p hp => by rw [← V.sum_eq (hs p hp).2.1, smul_sum]
  rw [total, P.size_sum_smul fun p hp => (hs p hp).1, ← mul_sum, sum_product] at key
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left key (by norm_num : (0 : ℝ) ≤ 4)) le_rfl)
  clear key
  simp only [mul_sum, ← sum_add_distrib, mismatch]
  refine sum_le_sum fun p hp => sum_le_sum fun g _ => ?_
  have hd : 0 ≤ δ • V p g := smul_nonneg hδ (V.nonneg p g)
  have hy := H.isBounded_eta (hs p hp).2.2.2 (g ^ j p * κ)
  generalize eta V b z (x + j p * log p) (g ^ j p * κ) = y at hy ⊢
  have e := val_sub_val (filtLat (δ • V p g) y) (filtLat (δ • V p g) h₀)
  rw [val_filtLat hd hy, val_filtLat hd bounded] at e
  linarith [defect_le_dist_filtLat hd bounded hy zero_le_one,
    dist_eq_relVal_add_relVal (filtLat (δ • V p g) h₀) (filtLat (δ • V p g) y),
    relVal_mono (filtLat_mono hd bounded (isBounded_of_le zero_le_one hh.const_le le) le₀)
      (le_refl (filtLat (δ • V p g) y))]

end FontaineMazurTheory.Fibres.Sections
