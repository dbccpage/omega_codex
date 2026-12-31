import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition.CoreDimension

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  [IsImaginaryQuadratic k]

open Cut in
variable (k n) in
theorem exists_cutting (hn : 1 ≤ n) : ∃ C : ℕ, 1 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → ∀ ℓ : ℕ → ℝ, Monotone ℓ → 0 < ℓ 0 → ℓ n ≤ 1 →
    ∀ (ε : ℝ) (Φ : G k n → ℂ), 0 ≤ ε → Measurable Φ → (∃ A, ∀ g ∈ real k n, ‖Φ g‖ ≤ A) →
    (∀ γ : GL (Fin n) ℚ, lastVec ℚ n ᵥ* γ.1 = lastVec ℚ n → ∀ g, Φ (rationalGL₂ k γ * g) = Φ g) →
    Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) Φ →
    (∀ g ∈ real k n, Φ g ≠ 0 → g ∈ box k n X) →
    (∀ g ∈ real k n, lastVec k n ∈ shortSpan (C * ℓ n) g → ‖Φ g‖ ≤ ε) →
    (∀ (r m : ℕ) (e : r + (m + 1) = n), 1 ≤ r → ∀ h ∈ real k r, shortSpan (C * ℓ (r - 1)) h = ⊤ →
      ∀ x : Matrix _ _ (Adele k), (∀ i j, x i j ∈ realAdeles k) →
      ‖∫ g in long k (m + 1) (ℓ r), Φ (block e h x g) * (absDet g ^ (-(r / 2) : ℝ) : ℝ) ∂mirabolicQuotMeasure k (m + 1)‖ ≤ ε) →
    ‖∫ g in (long k n (ℓ 0))ᶜ, Φ g ∂mirabolicQuotMeasure k n‖ ≤ X ^ C * ε := by
  obtain ⟨A, hA⟩ := ((Finset.range n).eventually_all.2 fun r _ => eventually_tight k r).exists
  obtain ⟨B, B1, hB⟩ := exists_core_short k n
  obtain ⟨V, hV⟩ := exists_volume_box k n hn
  obtain ⟨c, c0, same⟩ := exists_sameOn k n
  have e {r} (hr : r ∈ Finset.Ico 1 n) : r + (n - r - 1 + 1) = n := by have := Finset.mem_Ico.1 hr; omega
  choose! f hf H using fun r hr => exists_piece_le k (r := r) (e hr) A.cast_nonneg
  obtain ⟨C₀, hC₀⟩ : Moderate fun X => X ^ V + (c : ℝ)⁻¹ * ∑ r ∈ Finset.Ico 1 n, f r X := .add (.pow _ .id) (.mul (.const _) (.sum hf))
  obtain ⟨C, C1, hC, CA, CB⟩ : ∃ C, 1 ≤ C ∧ C₀ ≤ C ∧ A ≤ C ∧ ⌈B⌉₊ ≤ C := ⟨1 + C₀ + A + ⌈B⌉₊, by omega⟩
  refine ⟨C, C1, fun X hX ℓ hℓ ℓ0 ℓ1 ε Φ hε hΦ ⟨M, hM⟩ inv right hbox near le => ?_⟩
  have pos (i) : 0 ≤ ℓ i := ℓ0.le.trans (hℓ i.zero_le)
  have left : LeftInv (RationalMirabolic k n) Φ := fun a ha => by obtain ⟨a, h, rfl⟩ := mem_rationalMirabolic.1 ha; exact inv a h
  have major (M : ℝ) : Integrable ((box k n X).indicator fun _ => M) (mirabolicQuotMeasure k n) :=
    (integrable_indicator_iff (measurableSet_box X)).2 (integrableOn_const (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV X hX)))
  have below {M : ℝ} {g} (hg : g ∈ real k n) (h : ‖Φ g‖ ≤ M) : ‖Φ g‖ ≤ (box k n X).indicator (fun _ => M) g := by
    by_cases hb : g ∈ box k n X
    · simpa [hb]
    · simpa [hb] using hbox g hg
  have int : Integrable Φ (mirabolicQuotMeasure k n) := (major M).mono' hΦ.aestronglyMeasurable (ae_real.mono fun g hg => below hg (hM g hg))
  have part (T) := int.indicator (measurableSet_core_mem hℓ T)
  rw [← integral_indicator (measurableSet_long _).compl]
  simp only [indicator_compl_long hn hℓ]
  rw [integral_add (part _) (integrable_finsetSum _ fun r _ => part _), integral_finsetSum _ fun r _ => part _]
  grw [← pow_le_pow_right₀ (by linarith) hC, ← hC₀ X hX, ← le_abs_self, add_mul, Finset.mul_sum, Finset.sum_mul]
  refine norm_add_le_of_le ?_ (norm_sum_le_of_le _ fun r hr => ?_)
  · refine (norm_integral_le_of_norm_le (major ε) (ae_real.mono fun g hg => ?_)).trans ?_
    · by_cases h : lastVec ℚ n ∈ core ℓ g
      · rw [Set.indicator_of_mem (by exact h)]
        refine below hg (near g hg (shortSpan_mono (ρ := B * ℓ (finrank ℚ (core ℓ g) - 1)) ?_ g ?_))
        · exact mul_le_mul (Nat.ceil_le.1 CB) (hℓ ((Nat.sub_le _ _).trans (by simpa using (core ℓ g).finrank_le))) (pos _) C.cast_nonneg
        · convert hB ℓ hℓ ℓ0.le g _ h using 2 with i
          unfold lastVec; split_ifs <;> simp
      · rw [Set.indicator_of_notMem (by exact h), norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hε) _
    · rw [integral_indicator_const _ (measurableSet_box X)]
      exact mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity) (hV X hX)) hε
  · obtain ⟨r1, rn⟩ := Finset.mem_Ico.1 hr
    have tight := hA r (Finset.mem_range.2 rn) ℓ hℓ ℓ0.le
    have := H r hr X hX ε hε ℓ hℓ
      (fun h top => top_unique ((tight h top).ge.trans (shortSpan_mono (mul_le_of_le_one_right A.cast_nonneg ((hℓ (by omega)).trans ℓ1)) h)))
      Φ hΦ ((same.integrable hΦ left).2 int.smul_measure_nnreal) left right hbox fun h hh top =>
        le r _ (e hr) r1 h hh (top_unique ((tight h top).ge.trans (shortSpan_mono (by gcongr; exact pos _) h)))
    rw [same.integral (hΦ.indicator (measurableSet_core_mem hℓ _)), integral_smul_nnreal_measure, NNReal.smul_def, norm_smul,
      NNReal.norm_eq] at this
    · rwa [mul_assoc, le_inv_mul_iff₀ (by exact c0)]
    · intro a ha g
      obtain ⟨a, h, rfl⟩ := mem_rationalMirabolic.1 ha
      have : core ℓ (rationalGL₂ k a * g) ∈ avoiding n r ↔ core ℓ g ∈ avoiding n r := by
        rw [core_rationalGL_mul, ← move]
        simp only [avoiding, Set.mem_ofPred_eq, mem_move, h, finrank_move]
      classical simp only [Set.indicator_apply, Set.mem_ofPred_eq, this, inv a h]

end AutomorphicGLn.Family.GeometricSide₂
