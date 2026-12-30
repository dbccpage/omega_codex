import Gln.Reciprocity.FontaineMazur.Fibres.LargeFibres

noncomputable section

open Finset Real RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.Fibres.Setup

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ} [W.IsNeutral] {b θ Γ T x₀ : ℝ}
  {J : Jets V S b θ Γ T} {z : Marking K W} {centres : Finset ℝ}

theorem exists_le_div {s t : Finset ℝ} {w f : ℝ → ℝ} {ω e : ℝ} (sub : t ⊆ s) (hw : ∀ u ∈ s, 0 ≤ w u)
    (hf : ∀ u ∈ s, 0 ≤ f u) (hω : 0 < ω) (le : ω ≤ ∑ u ∈ t, w u) (sum : ∑ u ∈ s, w u * f u ≤ e) :
    ∃ u ∈ t, f u ≤ e / ω := by
  obtain ⟨u, hu, min⟩ := t.exists_min_image f (nonempty_of_sum_ne_zero (hω.trans_le le).ne')
  refine ⟨u, hu, (le_div_iff₀' hω).2 ((mul_le_mul_of_nonneg_right le (hf u (sub hu))).trans ?_)⟩
  rw [sum_mul]
  exact (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (min v hv) (hw v (sub hv))).trans
    ((sum_le_sum_of_subset_of_nonneg sub fun v hv _ => mul_nonneg (hw v hv) (hf v hv)).trans sum)

omit [Group K] in
theorem sum_size_mul_le {p : ℕ} (hp : p.Prime) (good : p ∉ bad) {δ e : ℝ} (hδ : 0 ≤ δ) {f : K → ℝ}
    (h : ∀ g, f g ≤ e) : ∑ g, size (δ • V p g) * f g ≤ δ * log p * e := by
  rw [← P.size_eq hp, ← size_smul, ← V.sum_eq good, smul_sum, size_sum, sum_mul]
  exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (size_nonneg (smul_nonneg hδ (V.nonneg p g)))

theorem exists_far (H : Setup J z centres x₀) (τ : Tensor S W Q) (far : ∀ u ∈ J.cells, x₀ ≤ u)
    {near : Finset ℝ} (sub : near ⊆ J.cells) {ω : ℝ} (hω : 0 < ω) (le : ω ≤ ∑ u ∈ near, J.share u) :
    ∃ x ∈ near, ∀ {p : ℕ}, p.Prime → p ∉ bad → ∀ {j : ℕ}, 1 ≤ j →
      ∀ {δ : ℝ}, 0 ≤ δ → 2 * Γ * δ ≤ b * exp x →
        𝔼 κ, mismatch V p δ (eta V b z x κ) (fun g => eta V b z (x + j * log p) (g ^ j * κ)) ≤
          1000 * (Γ * θ / ω) * (b * exp x * log p) := by
  obtain ⟨U, M, HS⟩ := H.exists_sections τ
  choose h holds _ _ least using fun x κ => (HS.steep x κ).exists_fibre H.pos
  have pos := H.pos; have two := H.two_mul_le; have hb := H.scale_pos
  have below {u} (hu : u ∈ J.cells) : 𝔼 κ, (h u κ).mean ≤ 𝔼 κ, (eta V b z u κ).mean + 6 * (Γ * θ) := by
    rw [← sub_le_iff_le_add', ← expect_sub_distrib]
    refine expect_le univ_nonempty fun κ _ => ?_
    linarith [(least u κ _ (HS.holds_eta (far u hu) κ)).trans (mean_translate_of H.dim_eq _ _).le]
  obtain ⟨x, hx, good⟩ := exists_le_div (e := 18 * (Γ * θ))
    (f := fun u => gridMean θ centres z + 7 * (Γ * θ) - 𝔼 κ, (h u κ).mean) sub J.share_nonneg
    (fun u hu => by linarith [below hu, H.mean_le u (far u hu)]) hω le (by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, J.sum_share]
      linarith [HS.le_sum_mean fun u _ => holds u])
  have ge : Γ * θ ≤ Γ * θ / ω := le_div_self (by linarith) hω (le.trans
    ((sum_le_sum_of_subset_of_nonneg sub fun u hu _ => J.share_nonneg u hu).trans J.sum_share.le))
  rw [mul_div_assoc] at good
  generalize Γ * θ / ω = e at *
  refine ⟨x, hx, fun {p} hp hbad j hj δ hδ depth => ?_⟩
  have hx₀ := far x (sub hx)
  have hj₀ : x₀ ≤ x + j * log p := le_add_of_le_of_nonneg hx₀ (by positivity)
  have hl := H.mul_exp_pos₂ x
  have hlog : 1 / 2 ≤ log p := by
    linarith [log_two_gt_d9, log_le_log two_pos (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p)]
  have hd : 0 ≤ δ * log p := by positivity
  have key (κ : K) : mismatch V p δ (eta V b z x κ) (fun g => eta V b z (x + j * log p) (g ^ j * κ)) ≤
      4 * (δ * log p + b * exp x) * ((eta V b z x κ).mean - (h x κ).mean + 13 * (Γ * θ)) + 4 * (b * log p) +
      2 * ∑ g, size (δ • V p g) * ((eta V b z (x + j * log p) (g ^ j * κ)).mean - (eta V b z x κ).mean) := by
    have := HS.sum_mismatch_le (least x κ) ((HS.holds_eta hx₀ κ).inf_zero fun t => H.le_one) inf_le_right
      (H.isBounded_eta hx₀ κ) (le_inf (le_translate_of_nonneg _ (by linarith)) (H.eta_le_zero x κ))
      (s := {p}) (j := fun _ => j) (by simpa using ⟨hp, hbad, hj, hj₀⟩) hδ depth
      (smul_nonneg (inv_nonneg.2 H.conductor_pos.le) (H.dataDepth_nonneg x))
      (smul_nonneg (by positivity : 0 ≤ θ + θ) (H.dataDepth_nonneg x)) (H.le_markLat x κ) (H.size_smul_dataDepth hx₀)
      fun t ht => H.maps_markLat ((HS.vanishes t ht).mono (HS.le t ht)) ht pos.le
        ⟨by positivity, by linarith [sq_nonneg θ]⟩ x κ
    simp only [sum_singleton, H.val_markLat, size_smul (θ + θ)] at this
    have h₁ := mul_le_mul_of_nonneg_left ((mean_mono (inf_le_left (b := const 0))).trans
      (mean_translate_of H.dim_eq (eta V b z x κ) (5 * (Γ * θ))).le) hd
    have h₂ : θ * (b * exp x₀) ≤ θ * (b * exp x) := by gcongr
    linarith [H.size_overlap x hp hδ, mul_le_mul_of_nonneg_left (H.size_dataDepth hx₀) pos.le,
      mul_le_mul_of_nonneg_left two hd, mul_le_mul_of_nonneg_left two hl.le, mul_pos pos hl]
  refine (expect_le_expect fun κ _ => key κ).trans ?_
  simp only [expect_add_distrib, ← mul_expect, expect_sum_comm, expect_sub_distrib, Fintype.expect_const]
  have h₁ := sum_size_mul_le (V := V) hp hbad hδ (e := 18 * e)
    (f := fun g => 𝔼 κ, (eta V b z (x + j * log p) (g ^ j * κ)).mean - 𝔼 κ, (eta V b z x κ).mean) fun g => by
      rw [Fintype.expect_equiv (Equiv.mulLeft (g ^ j)) (fun κ => (eta V b z (x + j * log p) (g ^ j * κ)).mean)
        (fun κ => (eta V b z (x + j * log p) κ).mean) fun _ => rfl]
      linarith [H.mean_le _ hj₀, below (sub hx)]
  have h₂ : 𝔼 κ, (eta V b z x κ).mean - 𝔼 κ, (h x κ).mean + 13 * (Γ * θ) ≤ 25 * e := by
    linarith [H.mean_le _ hx₀]
  have he : 0 < e := by linarith
  have h₃ : δ ≤ b * exp x := by nlinarith [H.two_le]
  have h₄ : 1 ≤ e * exp x := H.one_le_far.trans (by gcongr; linarith)
  grw [h₁, h₂, h₃]
  linarith [mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ b * log p),
    mul_le_mul_of_nonneg_left hlog (mul_pos he hl).le, mul_pos he hl]

theorem exists_near (H : Setup J z centres x₀) (τ : Tensor S W Q)
    (mean_le : ∀ x ≥ x₀, ∀ κ, (eta V b z x κ).mean ≤ gridMean θ centres z + Γ * θ) :
    ∃ x ∈ J.cells, ∃ (κ : K) (h : RealFiltration W.Sub), h.IsBounded 1 ∧
      HtLE h (10 * b * (exp x + exp x₀) / θ) ∧ ∀ {δ : ℝ}, 0 < δ → 2 * Γ * δ ≤ b * exp x →
      ∃ exceptions : Finset ℕ, θ * δ * ∑ p ∈ exceptions, log p ≤ b * (exp x + exp x₀) ∧
        ∀ {p : ℕ}, p.Prime → p ∉ bad → p ∉ exceptions → x₀ ≤ x + log p → ∀ {j : ℕ}, 1 ≤ j →
          mismatch V p δ h (fun g => eta V b z (x + j * log p) (g ^ j * κ)) ≤
            1000 * (Γ * θ) * (δ * log p) := by
  obtain ⟨U, M, HS⟩ := H.exists_sections τ
  choose h holds le ht least using fun x κ => (HS.steep x κ).exists_fibre H.pos
  have pos := H.pos; have two := H.two_mul_le
  obtain ⟨x, hx, max⟩ := J.cells.exists_max_image (fun u => 𝔼 κ, (h u κ).mean)
    (nonempty_of_sum_ne_zero (J.sum_share.trans_ne one_ne_zero))
  have large := (HS.le_sum_mean fun u _ => holds u).trans
    (sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (max u hu) (J.share_nonneg u hu))
  rw [← sum_mul, J.sum_share, one_mul] at large
  obtain ⟨κ, -, large⟩ := exists_le_of_le_expect univ_nonempty large
  have bounded := isBounded_of_le zero_le_one (holds x κ).const_le (le x κ)
  have hl := H.mul_exp_pos₂ x; have hl₀ := H.mul_exp_pos₂ x₀
  have h₁ := mul_le_mul_of_nonneg_left H.small hl.le
  have h₂ := mul_le_mul_of_nonneg_left H.tiny hl₀.le
  refine ⟨x, hx, κ, h x κ, bounded, (ht x κ).mono (by gcongr ?_ / _; linarith), fun {δ} hδ depth => ?_⟩
  let fails : Set ℕ := {p | ∃ j : ℕ, (p.Prime ∧ p ∉ bad ∧ 1 ≤ j ∧ x₀ ≤ x + j * log p) ∧
    1000 * (Γ * θ) * (δ * log p) < mismatch V p δ (h x κ) fun g => eta V b z (x + j * log p) (g ^ j * κ)}
  have key (s : Finset ℕ) (sub : ∀ p ∈ s, p ∈ fails) : θ * δ * ∑ p ∈ s, log p ≤ b * (exp x + exp x₀) := by
    choose! j hs lt using sub
    have := (sum_le_sum fun p hp => (lt p hp).le).trans (HS.sum_mismatch_le (least x κ) (holds x κ) (le x κ)
      bounded le_rfl hs hδ.le depth (Y := W.o) le_rfl le_rfl (by simp) (by simpa using hl.le)
      fun t _ => by simpa using maps_o τ)
    have h₃ := sum_le_sum fun p hp => sum_size_mul_le (V := V) (hs p hp).1 (hs p hp).2.1 hδ.le (e := 12 * (Γ * θ))
      (f := fun g => (eta V b z (x + j p * log p) (g ^ j p * κ)).mean - (h x κ).mean) fun g => by
        linarith [mean_le _ (hs p hp).2.2.2 (g ^ j p * κ)]
    have h₄ := size_mono (inf_le_left (a := (0 : Λ)) (b := ∑ p ∈ s, δ • P p))
    simp only [← mul_sum, ← sum_mul, Bundle.val_o, size_zero] at this h₃ h₄
    have hd : 0 ≤ δ * ∑ p ∈ s, log p := by positivity
    have low := (mean_const_of H.dim_eq _).ge.trans (mean_mono (holds x κ).const_le)
    linarith [mul_le_mul_of_nonneg_left two hd, mul_le_mul_of_nonneg_left low hl.le,
      mul_le_mul_of_nonneg_left H.tiny hl.le]
  have fin : fails.Finite := (Set.finite_Iic ⌊exp (b * (exp x + exp x₀) / (θ * δ))⌋₊).subset fun p hp =>
    Nat.le_floor (le_exp_of_log_le ((le_div_iff₀' (by positivity)).2 (by simpa using key {p} (by simpa using hp))))
  refine ⟨fin.toFinset, key _ fun p => fin.mem_toFinset.1, fun {p} hp hbad not far j hj => ?_⟩
  refine le_of_not_gt fun lt => not (fin.mem_toFinset.2 ⟨j, ⟨hp, hbad, hj, far.trans ?_⟩, lt⟩)
  linarith [le_mul_of_one_le_left (log_natCast_nonneg p) (by exact_mod_cast hj : (1 : ℝ) ≤ j)]

end FontaineMazurTheory.Fibres.Setup
