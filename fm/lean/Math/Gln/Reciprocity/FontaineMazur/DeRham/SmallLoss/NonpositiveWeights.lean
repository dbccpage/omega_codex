import Gln.Reciprocity.FontaineMazur.DeRham.SmallLoss.SectionLemmas
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch

noncomputable section

open MeasureTheory Real Set MetricLattice RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.NoLoss

open Cover Fibres

section

variable {Λ : DepthSpace} {W : Bundle Λ} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) {b M : ℝ} {z : Marking K W}

theorem le_meanAbove_sub (y : RealFiltration W.Sub) {c e c' : ℝ} (he : 0 ≤ e) (le : c + e ≤ c') :
    e * val (y.step c') ≤ meanAbove y c - meanAbove y (c + e) := by
  have h1 := le_mean_inf_const_sub y (by linarith : c ≤ c + e)
  have h2 := mul_le_mul_of_nonneg_left (val_mono (y.antitone_step le)) he
  simp only [meanAbove, relVal, val_eq_mean]
  linarith

theorem isBounded_eta [IsSpace W] (h : HasSize b M z) (hb : 0 < b) (hM : 1 ≤ M) (x : ℝ) (κ : K) :
    (eta V b z x κ).IsBounded (4 * M ^ 2) := by
  classical
  have c := h.carries x
  rw [eta_eq V hb.le c.mem c.prime]
  refine ((isBounded_barycentre (apart_depth V hb x _) (R := fun _ => M) fun v _ => h.isBounded _ _).smul _).mono ?_
  rw [sum_size_depth_mul V (b * exp x) fun _ => M, coe_toNNReal _ (by positivity), inv_mul_cancel_left₀ (by positivity)]
  refine (placeSum_le_mul V (fun _ _ => le_rfl) h.nonneg
    (Primes.sum_weight_le (log_nonneg hM) fun p => Primes.mem_between_exp.1)).trans ?_
  nlinarith [log_le_sub_one_of_pos (one_pos.trans_le hM)]

theorem eta_nonpos [IsSpace W] (hb : 0 < b) (le : ∀ u κ, z u κ ≤ const 0) (x : ℝ) (κ : K) : eta V b z x κ ≤ const 0 := by
  refine (smul_le_smul_of_le _ (barycentre_le_const (apart_depth V hb x _) (c := fun _ => 0) fun v _ => le _ _)).trans ?_
  simp [RealFiltration.smul_const]

end

theorem exists_loss_le_of_nonpos (C : ℕ) : ∃ C' : ℕ, ∀ {Λ : DepthSpace} {E W B : Bundle Λ} [IsSpace W] {P : PrimeDepths Λ}
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
    {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {Q} {t : Tensor E W B} {loss} {b M γ Γ 𝔡 x : ℝ} {ℓ m : ℕ} {z : Marking Gal(F/ℚ) W},
    m = M → HasFibres V W C γ → IsCurve V.toPlaces Q (M ^ 4) S → Q.ConductorLE M → ℓ.Prime →
    IsLoss t S (M ^ 4) (P ℓ) 𝔡 loss → IsRegularLoss M loss → 𝔡 ∈ Icc 0 M → 0 < b → HasSize b M z →
    (∀ v κ, z v κ ≤ const 0) → C' ≤ M → γ ≤ M → Γ ∈ Icc 1 M → M ^ C' ≤ exp x →
    (∀ p : ℕ, p.Prime → p ∉ Primes.ramified F → log p ∈ Icc x (C' * x) →
      𝔼 κ, mismatch V p (b * exp x / Γ) (eta V b z x κ) (fun g => eta V b z (x + log p) (g * κ)) ≤
        b * exp x / Γ * log p / M ^ 64) →
    loss ((b * exp x / Γ).toNNReal • eta V b z x) ≤ (b * exp x / Γ) ^ 2 / M := by
  obtain ⟨C₁, passing⟩ := exists_passing C
  obtain ⟨C₂, thin⟩ := exists_contact_le
  refine ⟨32 * C₁ + C₂ + 122 * C + 16, ?_⟩
  intro Λ E W B _ P F _ _ _ V S Q t loss b M γ Γ 𝔡 x ℓ m z hm fibres curve conductor hℓ isLoss regular h𝔡 hb sized nonpos
    large hγ hΓ far congruent
  have big {k : ℕ} (le : k ≤ 32 * C₁ + C₂ + 122 * C + 16) : (k : ℝ) ≤ M := (Nat.cast_le.2 le).trans large
  have M16 : 16 ≤ M := by exact_mod_cast big (k := 16) (by omega)
  have M1 : 1 ≤ M := by linarith
  have M0 : 0 < M := by linarith
  have Γ0 : 0 < Γ := one_pos.trans_le hΓ.1
  have pow {i j : ℕ} (le : i ≤ j) : M ^ i ≤ M ^ j := pow_le_pow_right₀ M1 le
  have pow16 {i j : ℕ} (lt : i < j) : 16 * M ^ i ≤ M ^ j :=
    le_trans (by rw [pow_succ']; gcongr) (pow (Nat.succ_le_of_lt lt))
  have far' {k : ℕ} (le : k ≤ 32 * C₁ + C₂ + 122 * C + 16) : M ^ k ≤ exp x := (pow le).trans far
  have x0 : 0 ≤ x := by simpa using far' (Nat.zero_le _)
  have logM := log_nonneg M1
  have dim : W.dim = 1 := IsSpace.dim_eq
  have ν : exp (log b + x) = b * exp x := by rw [exp_add, exp_log hb]
  have ν0 : 0 < b * exp x := by positivity
  have short : 1 / M ^ 32 ≤ 1 / 2 := by gcongr; linarith [pow16 (i := 0) (j := 32) (by omega)]
  have logℓ : 1 / 2 ≤ size (P ℓ) := by
    rw [P.size_eq hℓ]
    linarith [log_two_gt_d9, log_le_log two_pos (by exact_mod_cast hℓ.two_le : (2 : ℝ) ≤ ℓ)]
  have room : M ^ 3 * (1 / M ^ 32) < M ^ 4 := by
    nlinarith [pow16 (i := 3) (j := 4) (by omega), pow_pos M0 3]
  have count : Count t S (M ^ 4) 𝔡 M (M ^ 3) (log b + x) (1 / M ^ 32) (M ^ 5 * (b * exp x)) (P ℓ) loss := by
    refine ⟨dim, isLoss, regular, P.pos hℓ, h𝔡.1, by positivity, by positivity, short, room, ?_, 
      condition_inf_eq t curve (by positivity) (by positivity) room,
      val_sections_eq t curve (by positivity) (by positivity) room⟩
    have h1 := exp_sub_le (u := log b + x) ⟨le_add_of_nonneg_right (by positivity), le_rfl⟩ short
    rw [ν] at h1
    calc _ ≤ 2 * M * M ^ 3 * (2 * (b * exp x)) := by gcongr; exacts [h𝔡.2, by nlinarith]
      _ = 4 * M ^ 4 * (b * exp x) := by ring
      _ < _ := by gcongr; linarith [pow16 (i := 4) (j := 5) (by omega), pow_pos M0 4]
  have Γinv : (Γ⁻¹.toNNReal : ℝ) = Γ⁻¹ := coe_toNNReal _ (by positivity)
  set y := fun κ => Γ⁻¹.toNNReal • eta V b z x κ with hy
  have mem (κ) : y κ ∈ Icc (const (-M ^ 3)) (const 0) := by
    refine ⟨(((isBounded_eta V sized hb M1 x κ).smul _).mono ?_).1, ?_⟩
    · rw [Γinv]
      linarith [mul_le_of_le_one_left (by positivity : 0 ≤ 4 * M ^ 2) (inv_le_one_of_one_le₀ hΓ.1),
        pow16 (i := 2) (j := 3) (by omega), pow_pos M0 2]
    · simpa [RealFiltration.smul_const] using smul_le_smul_of_le Γ⁻¹.toNNReal (eta_nonpos V hb nonpos x κ)
  have fills {s : ℝ} (hs : s ∈ Icc (1 / M ^ 16) (M ^ 3)) : ∃ U,
      Fills t S (M ^ 4) (log b + x) (1 / M ^ 32) (M ^ 5 * (b * exp x)) (1 / M ^ 16) (1 / M ^ 60) (P ℓ) y s U := by
    obtain ⟨J, r, card, step, within⟩ := sized.exists_isStep hb (by linarith)
    have s0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    have hσ : 0 ≤ 2 * (M ^ 4 - Γ * s) := by linarith [mul_le_mul hΓ.2 hs.2 s0.le M0.le]
    set L : Pt Gal(F/ℚ) → ℝ := intervalDivisor (log b - log M - 1 / 2) (1 / 2) (2 * (M ^ 4 - Γ * s)) with hL
    set D : Pt Gal(F/ℚ) → ℝ := intervalDivisor (log b + x) (1 / M ^ 32) (1 / M ^ 16) with hD
    have divL : IsDivisor L := isDivisor_intervalDivisor _ _ hσ
    have divD : IsDivisor D := isDivisor_intervalDivisor _ _ (by positivity)
    have degL : deg L = M ^ 4 - Γ * s := by rw [deg_intervalDivisor _ _ (by norm_num)]; ring
    have degD : deg D = 1 / M ^ 32 * (1 / M ^ 16) := deg_intervalDivisor _ _ (by positivity)
    have low (p : Pt Gal(F/ℚ)) (le : log b - log M ≤ p.u) : L p = 0 := slab_eq_zero_of_ge (by linarith)
    have high (p : Pt Gal(F/ℚ)) (lt : p.u < log b) : D p = 0 := slab_eq_zero_of_lt (by linarith)
    refine ⟨t.left (S L) ⊓ J.inf fun v => sections t S (Ico v (v + r v)) (z (v + r v / 2 - log b)), ?_, ?_, ?_⟩
    · have := passing (ρ := 1 / M ^ 32) (x := x) step fibres curve.isWeakCurve t sized nonpos (fun v hv => (within v hv).2)
        (big (by omega)) hγ (by linarith [pow16 (i := 2) (j := 4) (by omega), pow_pos M0 2]) divL low hΓ.1 (by positivity)
        (by rw [one_div_mul_eq_div, div_le_one (by positivity)]; simpa using pow (i := 1) (j := 32) (by omega))
        (by rw [one_div, inv_inv, ← pow_mul]; exact far' (by omega)) fun p hp good range =>
          (congruent p hp good ⟨range.1, range.2.trans (by gcongr; omega)⟩).trans_eq (by field_simp)
      have e : Γ⁻¹ * (M ^ 4 - deg L) = s := by rw [degL]; field_simp; ring
      simp only [RealFiltration.smul_translate, Γinv, e] at this
      exact this.trans_eq (by field_simp)
    · rw [sections_const_eq t curve (by positivity)]
      refine (thin t (y := fun v => z (v + r v / 2 - log b)) curve conductor hℓ (big (by omega)) hb (far' (by omega)) (by positivity) card
        (fun v hv => ⟨step.pos v hv, within v hv⟩) (fun v κ => ⟨⟨(sized.isBounded _ _).1, nonpos _ _⟩, sized.htLE _ _⟩) hσ
        (by linarith [hs.1, le_mul_of_one_le_left s0.le hΓ.1])).trans ?_
      calc _ = M ^ 5 * (b * exp x) * (1 / M) * (1 / M ^ 60) := by field_simp
        _ ≤ _ := by gcongr _ * ?_ * _; exact le_trans (by gcongr; linarith) logℓ
    · have roch {L : Pt Gal(F/ℚ) → ℝ} (div : IsDivisor L) (avoids) := abs_le.1 <| step.abs_val_sub_le (M' := M ^ 61) (x := x) fibres
        curve.isWeakCurve t sized nonpos (fun v hv => (within v hv).2) (by linarith) hγ (pow (by omega)) div avoids
        (by simpa using pow (i := 1) (j := 61) (by omega)) (by rw [← pow_mul]; exact far' (by omega))
      have r1 := (roch divL fun p hp => low p hp.1).1
      have r2 := (roch (divL.add divD) fun p hp => by simp [low p hp.1, high p hp.2]).2
      rw [curve.map_add divL divD fun p => (le_or_gt (log b) p.u).imp (fun le => low p (by linarith)) (high p),
        map_inf, inf_right_comm, divL.deg_add divD, add_sub_right_comm] at r2
      have gain : deg D * 𝔼 κ, val ((y κ).step (1 / M ^ 16 - s)) ≤
          𝔼 κ, meanAbove (eta V b z x κ) (deg L - M ^ 4) - 𝔼 κ, meanAbove (eta V b z x κ) (deg L - M ^ 4 + deg D) := by
        rw [Finset.mul_expect, ← Finset.expect_sub_distrib]
        refine Finset.expect_le_expect fun κ _ => ?_
        rw [step_smul (by simpa using Γ0), Γinv, div_inv_eq_mul]
        refine le_meanAbove_sub _ (by rw [degD]; positivity) ?_
        rw [degL, degD]
        linarith [mul_le_mul_of_nonneg_right (by linarith [hΓ.1] : 1 / M ^ 32 ≤ Γ) (by positivity : 0 ≤ 1 / M ^ 16)]
      have err : 2 * (1 / M ^ 61) ≤ 1 / M ^ 60 :=
        calc _ ≤ M * (1 / M ^ 61) := by gcongr; linarith
          _ = _ := by field_simp
      rw [sections_const_eq t curve (by positivity), relVal, ← degD]
      simp only [id] at r1 r2
      linarith
  have summed := count.lossOver_le (θ := 1 / M ^ 16) (e := 1 / M ^ 60) (n := m ^ 19) mem (by positivity)
    (by push_cast; rw [hm]; field_simp) fun j hj => by
      rcases j.eq_zero_or_pos with rfl | pos
      · have bot (κ) : (y κ).step (1 / M ^ 16 - (0 : ℕ) * (1 / M ^ 16)) = ⊥ :=
          le_const_iff.1 (mem κ).2 _ (by simp; positivity)
        refine ⟨⊥, ?_, ?_, ?_⟩
        · rw [relVal_eq_zero_iff.2 bot_le, mul_zero]; positivity
        · rw [contact_of_le bot_le, mul_zero]; positivity
        · simp only [bot, relVal_eq_zero_iff.2 bot_le, CompleteMetricLattice.val_bot]
          simp; positivity
      · refine fills ⟨le_mul_of_one_le_left (by positivity) (by exact_mod_cast pos), ?_⟩
        calc _ ≤ M ^ 19 * (1 / M ^ 16) := by gcongr; rw [← hm]; exact_mod_cast hj.le
          _ = _ := by field_simp
  have inv {i j : ℕ} (le : i ≤ j) : 1 / M ^ j ≤ 1 / M ^ i := one_div_le_one_div_of_le (by positivity) (pow le)
  have final := regular.le_of_lossOver_le dim (R := M ^ 3) (by positivity) (fun κ => isBounded_of_mem (mem κ) (by positivity))
    (e := 6 * (1 / M ^ 4)) (by positivity) short (by positivity) <| summed.trans <| by
      push_cast; rw [hm, ν]
      calc _ = 1 / M ^ 32 * ((3 * (1 / M ^ 4) + 𝔡 / M * (1 / M ^ 12) + 2 * (1 / M ^ 11)) * (b * exp x)) := by field_simp
        _ ≤ _ := by
          gcongr _ * (?_ * _)
          linarith [inv (i := 4) (j := 12) (by omega), inv (i := 4) (j := 11) (by omega),
            mul_le_of_le_one_left (by positivity : 0 ≤ 1 / M ^ 12) ((div_le_one M0).2 h𝔡.2)]
  have e : (b * exp x / Γ).toNNReal • eta V b z x = (b * exp x).toNNReal • y := funext fun κ => by
    rw [div_eq_mul_inv, toNNReal_mul ν0.le]; exact RealFiltration.mul_smul ..
  rw [ν] at final
  rw [e]
  refine final.trans ?_
  calc _ = (12 * (1 / M ^ 4) + 4 * (1 / M ^ 25)) * (b * exp x) ^ 2 := by field_simp; ring
    _ ≤ M * (1 / M ^ 4) * (b * exp x) ^ 2 := by
      gcongr ?_ * _
      linarith [inv (i := 4) (j := 25) (by omega), mul_le_mul_of_nonneg_right M16 (by positivity : 0 ≤ 1 / M ^ 4)]
    _ = (b * exp x / M) ^ 2 / M := by field_simp
    _ ≤ _ := by gcongr; exact hΓ.2

end FontaineMazurTheory.DeRham.NoLoss
