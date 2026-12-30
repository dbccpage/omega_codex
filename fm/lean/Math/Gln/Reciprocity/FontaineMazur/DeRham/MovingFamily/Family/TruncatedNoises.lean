import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.Family.Parameters
import Gln.Reciprocity.FontaineMazur.DeRham.Noise.Main
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Submodularity
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Height
import Gln.Reciprocity.FontaineMazur.Zeros.Conductor

noncomputable section

open Real Set Filter FontaineMazurTheory.Traces FontaineMazurTheory.Registers CatZeroCone EuclideanCone RealFiltration
open scoped NNReal BigOperators

namespace FontaineMazurTheory.DeRham.Moving

open Integral

section

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} [Registers G] {F : Type} [Field F] [NumberField F]
  [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)} {Q : Cover.Form Gal(F/ℚ)} {E W : Bundle Λ}
  {t : Tensor E G.toBundle W} {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {ϖ : Λ} {γ Δ 𝔡 H : ℝ} {L : Energy G Gal(F/ℚ) ϖ Δ}

theorem sum_defect_places {q : ℕ} (good : q ∉ Primes.ramified F) {δ : ℝ} (hδ : 0 ≤ δ)
    (y z : RealFiltration G.Sub) : ∑ g, defect (δ • V q g) y z = defect (δ • P q) y z := by
  rw [← V.sum_eq good, Finset.smul_sum, defect, pairing_sum_depth (fun g _ => smul_nonneg hδ (V.nonneg q g))
    fun g _ g' _ ne => by simp only [← Depth.smul_inf hδ, V.disjoint q ne, _root_.smul_zero]]
  simp only [defect, Finset.sum_sub_distrib, size_sum, Finset.sum_mul]

variable (curve : IsGaloisCurve V Q γ t S) (hl : IsLoss t S 4 ϖ 𝔡 L) (hH : 5 ≤ H)
  (discr : sheetConductor (NumberField.logRootDiscr F + 4 - 𝔡 * size ϖ) (1 / 2) ≤ H)
include curve hl hH discr

theorem hasBoundedSectionHeights_of_htLE_for_cost {ρ : Gal(F/ℚ) →* Discrete.LocalPerm} {x : RealFiltration G.Sub} {b : ℝ} (hb : 0 < b)
    (ht : HtLE x b) (cost : L.FiltrationFunctionalLECost b (fun κ => (ρ κ)⁻¹ • x) b) : HasBoundedSectionHeights ρ t S H b x := by
  refine ⟨(ht.truncate 1).mono (by nlinarith), fun u le => ?_⟩
  obtain ⟨h, ht, cost⟩ : L.FiltrationFunctionalLECost b (marks ρ x) b := (cost.truncate hb 1).translate (-1)
  have mem (κ) : marks ρ x κ ∈ Icc (const (-2)) (const 0) := by
    have bounded := ((ρ κ)⁻¹ • x).isBounded_truncate 1
    exact ⟨const_le_iff.2 fun a le => bounded.top _ (by push_cast; linarith),
      le_const_iff.2 fun a lt => bounded.bot _ (by push_cast; linarith)⟩
  generalize marks ρ x = y at *
  have mono : Monotone fun v => L ((exp v).toNNReal • y) / exp v := fun v v' le => by
    have := L.smul_le (t := (exp v / exp v').toNNReal) (by simpa [div_le_one (exp_pos _)]) ((exp v').toNNReal • y)
    rw [smul_smul, ← toNNReal_mul (by positivity), div_mul_cancel₀ _ (exp_pos _).ne',
      coe_toNNReal _ (by positivity)] at this
    exact (div_le_iff₀ (exp_pos _)).2 (this.trans_eq (by ring))
  refine (degGE_sections_of_monotone t curve.isCurve curve.hasCurve.conductorLE
    (by linarith [NumberField.logRootDiscr_nonneg F]) (by norm_num) mem ht hl le_rfl (by norm_num)
    L.isEnergy.pos.le mono le).mono ?_
  have main : (exp (u + 1 / 2) - exp u) * (-4 * 𝔼 κ, (y κ).mean +
      sheetConductor (NumberField.logRootDiscr F + 4 - 𝔡 * size ϖ) (1 / 2) / 2 * 𝔼 κ, ‖y κ‖ ^ 2) ≤ b * (8 + 2 * H) := by
    refine mul_le_mul_of_nonneg (by linarith [(le_log_iff_exp_le hb).1 le, exp_pos u]) ?_ (by simp) (by linarith)
    have : 0 ≤ 𝔼 κ, ‖y κ‖ ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
    have : 𝔼 κ, ‖y κ‖ ^ 2 ≤ 2 ^ 2 := Finset.expect_le Finset.univ_nonempty fun κ _ => norm_sq_le_of_mem (mem κ)
    nlinarith [(expect_mean_mem mem).1]
  rw [exp_log hb, sectionsHeight, ← mul_comm_div (size ϖ)]
  nlinarith

theorem areMarks_of_isTruncatedTateFamilyNoise {Ω ι : Type} [Finite Ω] [AddCommGroup Ω] [Fintype ι] {ξ : ι → Ω}
    {act : Gal(F/ℚ) →* Equiv.Perm Ω} {R : Gal(F/ℚ) → Ω ≃+ Ω} {w : ℕ} {C n D x : ℝ} {I : Set ℝ} {y : ℝ → Point G Ω}
    (noise : TruncatedTateFiltrationsNoise.IsTruncatedTateFamilyNoise P ξ w C n D I y) (cost : ∀ μ ∈ I, L.FiltrationFunctionalLECost μ (TruncatedTateFiltrationsNoise.sheetMarks act (y μ)) (C * D * μ))
    (sub : Icc 1 (exp (4 * x)) ⊆ I) (hC : 0 < C) (hx : 0 < x) (le : x ≤ D)
    (primes : weight (window x (exp x)) ∈ Icc (x / 2) (2 * x)) (unramified : ∀ p ∈ Primes.ramified F, p < exp x)
    (coprime : ∀ q ∈ window x (exp x), 3 < q ∧ q.Coprime (Nat.card Ω))
    (additive : ∀ g a a', act g (a + a') = act g a + act g a') (comm : ∀ g κ a, R g (act κ a) = act κ (R g a))
    (same : ∀ g i, act g⁻¹ (ξ i) = R g (ξ i)) :
    AreMarks V act t S (fun q g => (Tate.scale Ω (q ^ w)).trans (R g).toEquiv) (C + 5) H x D y := by
  have hD := hx.trans_le le
  have CD := mul_pos hC hD
  have square : 10 * (C * D) ≤ ((C + 5) * √D) ^ 2 := by
    rw [mul_pow, sq_sqrt hD.le]; nlinarith [mul_pos hC CD]
  have pos {a : ℝ≥0} (h : (C + 5) * √D ≤ a) : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) h
  refine ⟨le, unramified, additive, fun q hq g κ => Equiv.ext fun a => ?_,
    fun μ hμ => (noise.norm_le μ (sub hμ)).trans (by gcongr; simp), fun μ hμ a ha => ?_, fun μ hμ a ha => ?_,
    fun μ hμ => (noise.shear μ (sub hμ)).trans (by simp), fun σ hσ X hX => ?_⟩
  · have bij := Nat.Coprime.nsmul_right_bijective (((coprime q hq).2.pow_left w).symm)
    change R g (Tate.scale Ω _ (act κ a)) = act κ (R g (Tate.scale Ω _ a))
    rw [Tate.scale_apply bij, Tate.scale_apply bij, ← comm]
    exact congrArg _ (map_nsmul (AddEquiv.mk' _ (additive κ)) _ a).symm
  · grw [dist_comm, noise.tails μ (sub hμ) a (pos ha)]
    exact div_le_div_of_nonneg_right (by linarith) a.2
  · have a₀ := pos ha
    have μ₀ := one_pos.trans_le hμ.1
    have small : (a⁻¹ : ℝ≥0) * (C * D * μ) ≤ a * μ := by
      grw [ha] at square
      rw [NNReal.coe_inv, inv_mul_le_iff₀ a₀]
      nlinarith [mul_pos CD μ₀]
    refine hasBoundedSectionHeights_of_htLE_for_cost curve hl hH discr (by positivity) (((noise.htLE μ (sub hμ)).smul _).mono small) ?_
    have := (Energy.FiltrationFunctionalLECost.smul (t := a⁻¹) (μ := a * μ) (by
      rw [NNReal.coe_inv, inv_mul_cancel_left₀ a₀.ne']; exact cost μ (sub hμ)) (inv_pos.2 a₀) (by positivity)).mono
      (by positivity) le_rfl small
    convert this using 2 with κ
    rw [Pi.smul_apply, TruncatedTateFiltrationsNoise.sheetMarks, Point.filt_relabel_perm, map_inv]
    exact (G.perm _).filt_smul ..
  have mem : X ∈ Icc 1 (exp (4 * x)) := ⟨(one_le_exp (by positivity)).trans hX.1, hX.2⟩
  have X₀ := one_pos.trans_le mem.1
  have σ₀ := hσ.1
  have w₀ := (half_pos hx).trans_le primes.1
  have good (q) (hq : q ∈ window x (exp x)) : q.Prime ∧ q ∉ Primes.ramified F :=
    ⟨(mem_window.1 hq).1, fun h => (unramified q h).not_ge (mem_window.1 hq).2.1⟩
  have untwist (β : G.points.Pairing) (g) (q : ℕ) (z : Point G Ω) : β.dis ((y X).relabel (act g)⁻¹)
      (z.relabel ((Tate.scale Ω q).trans (R g).toEquiv)) = β.dis (y X) (Tate.times q z) := by
    rw [← β.dis_relabel_relabel (R g).toEquiv (y X), ← map_inv]
    exact congrArg₂ _ (noise.natural X (.mk' _ (additive g⁻¹)) (R g) (same g)) (G.points.relabel_relabel ..).symm
  simp only [untwist]
  grw [← square]
  refine ((meanDefectLE_iff (V := V) (ε := 5 * (C * D) * (σ * x + σ⁻¹) / weight (window x (exp x))) good
    (mul_pos σ₀ X₀) (fun _ _ => y X) fun q _ => Tate.times (q ^ w) (y (X / q))).1 ?_).trans_eq (by field_simp; ring)
  rw [MeanDefectLE, Finset.sum_congr rfl fun q hq => sum_defect_places (good q hq).2 (by positivity) _ _]
  refine (noise.congruent X (sub mem) σ σ₀ _ fun q hq =>
    ⟨(good q hq).1, (coprime q hq).1, (coprime q hq).2, sub (div_mem_of_mem_window hX hq)⟩).trans ?_
  have few : ∑ q ∈ window x (exp x), (q : ℝ)⁻¹ ≤ 2 := by nlinarith [mul_sum_inv_le_weight x, primes.2]
  refine le_trans (b := C * X * (5 * D * (σ ^ 2 * x + 1))) ?_ (le_of_eq (by field_simp))
  grw [few, primes.2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (σ * √D) 1) hx.le
  rw [mul_pow, sq_sqrt hD.le] at this
  linarith [show 0 < D * σ ^ 2 * x by positivity]

end

theorem exists_moving : ∃ c > (0 : ℝ), ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Type) [Fintype ι] {k : ℕ}, 0 < k →
    ∀ (C₁ C₂ C₃ : ℝ), ∀ a > (1 : ℝ), ∀ ε > (0 : ℝ), ∃ C ≥ (5 : ℝ), ∀ᶠ x : ℝ in atTop,
    ∀ {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} [Registers G] {F : Type} [Field F] [NumberField F]
      [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)} {Q} {E W : Bundle Λ}
      {t : Tensor E G.toBundle W} {S} {Δ 𝔡 : ℝ} {L : Energy G Gal(F/ℚ) (P ℓ) Δ} {loss} {w : ℕ},
      IsGaloisCurve V Q (exp (5 * x)) t S → (∀ p ∈ Primes.ramified F, p < exp x) → IsLoss t S 4 (P ℓ) 𝔡 L →
      NumberField.logRootDiscr F ≤ 𝔡 * log ℓ + C₃ → Tate.HasTate (G := G) P ℓ loss ι w C₁ →
    ∀ {Ω : Type} [Finite Ω] [AddCommGroup Ω] {act : Gal(F/ℚ) →* Equiv.Perm Ω} {i j : ℕ} (R : Gal(F/ℚ) → Ω ≃+ Ω)
      (ξ : ι → Ω), TruncatedTateFiltrationsNoise.Compares (fun μ c => {z | L.FiltrationFunctionalLECost μ z c}) act loss w (ℓ ^ j) k C₂ → 0 < j →
      j ≤ exp (5 * x) → Nat.card Ω = ℓ ^ i → i * log ℓ ≤ exp (5 * x) →
      (∀ g a a', act g (a + a') = act g a + act g a') → (∀ g κ a, R g (act κ a) = act κ (R g a)) →
      (∀ g i, act g⁻¹ (ξ i) = R g (ξ i)) →
    ∃ (τ : ℕ → Gal(F/ℚ) → Equiv.Perm Ω) (d : ℝ) (Θ : ℝ → (V.model G).Point Ω),
      (∀ q ∈ window x (exp x), ∀ g ω, τ q g ω = q ^ w • R g ω) ∧
      IsMoving (V.model G) (fun q v => τ q v.1) C (x ^ (-c)) d x (x ^ a) Θ ∧ ∀ μ ∈ Icc 1 (exp (4 * x)),
        IsFibreOver (V.model G) (fun _ v => act v.1) (seeds ξ (exp (x ^ a))) (C * x) (ε * √(x ^ a)) (Θ μ) := by
  obtain ⟨c, hc, family⟩ := exists_family
  refine ⟨c, hc, fun ℓ hℓ ι _ k hk C₁ C₂ C₃ a ha ε hε => ?_⟩
  obtain ⟨C, hC, noises⟩ := TruncatedTateFiltrationsNoise.exists_truncatedTateFamily ℓ ι hk C₁ C₂
  obtain ⟨C', le, family⟩ := family (C + 5) (by linarith) (max 5 (sheetConductor (C₃ + 4) (1 / 2))) (by simp) ε hε
  refine ⟨C', by linarith, ?_⟩
  have long (A : ℝ) : ∀ᶠ x : ℝ in atTop, A * x ≤ x ^ a := by
    filter_upwards [(tendsto_rpow_atTop (sub_pos.2 ha)).eventually_ge_atTop A, eventually_gt_atTop 0] with x le pos
    rwa [rpow_sub_one pos.ne', le_div_iff₀ pos] at le
  filter_upwards [family, eventually_ge_atTop C, eventually_weight_mem, long 5, long ((C / ε) ^ 2 * 5),
    tendsto_exp_atTop.eventually_gt_atTop ((ℓ + 3 : ℕ) : ℝ),
    (isLittleO_rpow_exp_pos_mul_atTop a (show (0 : ℝ) < 5 by simp)).eventuallyLE] with x family ge primes h₁ h₂ h₃ h₄
  intro Λ P G _ F _ _ _ V Q E W t S Δ 𝔡 L loss w curve unramified hl discr tate Ω _ _ act i j R ξ compares j₀ hj card hi
    additive comm same
  have hx := hC.trans_le ge
  obtain ⟨y, noise, cost⟩ := noises (n := 5 * x) tate compares ⟨i, card⟩ (by linarith) h₁
    ((le_abs_self _).trans (by simpa using h₄)) j₀ hj (by simpa [card] using hi) one_pos ξ
  have sub : Icc 1 (exp (4 * x)) ⊆ Icc 1 (exp (5 * x) * 1) :=
    Icc_subset_Icc_right (by rw [mul_one, exp_le_exp]; linarith)
  have coprime (q) (hq : q ∈ window x (exp x)) : 3 < q ∧ q.Coprime (Nat.card Ω) := by
    have := Nat.cast_lt.1 (h₃.trans_le (mem_window.1 hq).2.1)
    exact ⟨by omega, card ▸ ((Nat.coprime_primes (mem_window.1 hq).1 hℓ.out).2 (by omega)).pow_right _⟩
  obtain ⟨d, Θ, moving, fibre⟩ := family curve (exp_le_exp.2 (by nlinarith))
    (areMarks_of_isTruncatedTateFamilyNoise curve hl (le_max_left _ _) (le_max_of_le_right (by
      simp only [sheetConductor, P.size_eq hℓ.out]; linarith)) noise cost sub hC hx (by linarith) primes unramified
      coprime additive comm same)
  refine ⟨fun q g => (Tate.scale Ω (q ^ w)).trans (R g).toEquiv, d, Θ, fun q hq g ω => ?_, moving, fun μ hμ => ?_⟩
  · rw [← map_nsmul]
    exact congrArg (R g) (Tate.scale_apply (Nat.Coprime.nsmul_right_bijective ((coprime q hq).2.pow_left w).symm) ω)
  · obtain ⟨ν, small, fibre⟩ := fibre μ hμ
    refine ⟨y μ, μ, ν, one_pos.trans_le hμ.1, small, fun hW f c near =>
      (noise.contains μ (sub hμ) hW f c near).trans (add_le_add ?_ le_rfl), fibre⟩
    grw [← h₂, mul_assoc, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    exact le_of_eq (by field_simp)

end FontaineMazurTheory.DeRham.Moving
