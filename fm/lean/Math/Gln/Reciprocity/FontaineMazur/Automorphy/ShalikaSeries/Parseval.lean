import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Basic
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.WhittakerCoefficient

noncomputable section

open MeasureTheory Set Function Matrix
open scoped ComplexConjugate Classical
open LocalHarmonicAnalysis.FlathNumberField (φK)

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {F W : G K n → ℂ}

namespace Series

def rowSum (k : ℕ) (W : G K n → ℂ) (g : G K n) : ℂ :=
  ∑' γ : GL (Fin n) K ⧸ unipotent n K, if γ.out ∈ rowGroup K n k then conj (W (rat K γ.out⁻¹ * g)) else 0

theorem rowSum_rat (hW : IsWhittaker W) (k : ℕ) (δ : GL (Fin n) K) (g : G K n) : rowSum k W (rat K δ * g) =
    ∑' γ : GL (Fin n) K ⧸ unipotent n K, if δ * γ.out ∈ rowGroup K n k then conj (W (rat K γ.out⁻¹ * g)) else 0 := by
  rw [rowSum, ← (MulAction.toPerm δ).tsum_eq]
  refine tsum_congr fun γ => ?_
  obtain ⟨ν, e⟩ := QuotientGroup.mk_out_eq_mul (unipotent n K) (δ * γ.out)
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, hW.fixedBy.out, e]
  exact if_congr (mul_mem_cancel_right (unipotent_le_rowGroup ν.2)) (by simp [mul_assoc]) rfl

theorem fixedBy_rowSum (hW : IsWhittaker W) (k : ℕ) : FixedBy (unipotent n K) (rowSum k W) := fun δ h g =>
  (rowSum_rat hW k δ g).trans (tsum_congr fun _ => if_congr (mul_mem_cancel_left (unipotent_le_rowGroup h)) rfl rfl)

theorem rowSum_zero (hW : IsWhittaker W) (g : G K n) : rowSum 0 W g = conj (W g) := by
  have mem (γ : GL (Fin n) K ⧸ unipotent n K) : γ.out ∈ rowGroup K n 0 ↔ γ = (1 : GL (Fin n) K) := by
    conv_rhs => rw [← γ.out_eq', QuotientGroup.eq]
    simp [rowGroup_zero]
  simp only [rowSum, mem, tsum_ite_eq, hW.fixedBy.out]; simp

theorem isLocallyBounded_rowSum (hW : IsCompactWhittaker W) (k : ℕ) : IsLocallyBounded (rowSum k W) := by
  have term (γ : GL (Fin n) K ⧸ unipotent n K) :
      IsLocallyBounded fun g => if γ.out ∈ rowGroup K n k then conj (W (rat K γ.out⁻¹ * g)) else 0 := by
    split_ifs
    exacts [hW.2.star.comp (by fun_prop), .of_continuous continuous_const]
  refine ⟨.tsum fun γ => (term γ).1, fun A hA => ?_⟩
  obtain ⟨s, hs⟩ := hW.exists_finset hA
  choose M hM using fun γ => (term γ).2 A hA
  refine ⟨∑ γ ∈ s, M γ, fun g hg => ?_⟩
  rw [rowSum, tsum_eq_sum fun γ out => by rw [hs g hg γ out]; simp]
  exact norm_sum_le_of_le s fun γ _ => hM γ g hg

private theorem twist (h : IsLocallyBounded F) (g : G K n) : IsLocallyBounded fun u => F (u * g) * psi K (superSum u.val) :=
  (h.comp (by fun_prop)).mul (.of_continuous (continuous_psi.comp continuous_superSum_val))

theorem columnCoefficient_rowSum (hW : IsCompactWhittaker W) {l k : Fin n} (h : k.val = l.val + 1) (g : G K n) :
    columnCoefficient k (rowSum k W) g = rowSum l W g := by
  obtain ⟨C, hC, ae⟩ := (isTorus_vector K n).exists_isCompact
  obtain ⟨s, hs⟩ := hW.exists_finset ((hC.image (f := fun c => column k c * g) (by fun_prop)).insert g)
  have sum (j y) (hy : y ∈ insert g ((fun c => column k c * g) '' C)) :
      rowSum j W y = ∑ γ ∈ s with γ.out ∈ rowGroup K n j, conj (W (rat K γ.out⁻¹ * y)) := by
    rw [Finset.sum_filter]; exact tsum_eq_sum fun γ out => by rw [hs y hy γ out]; simp
  calc _ = ∑ γ ∈ s with γ.out ∈ rowGroup K n k, columnCoefficient k (fun g => conj (W (rat K γ.out⁻¹ * g))) g := by
        refine Eq.trans (integral_congr_ae (ae.mono fun c hc => ?_)) (integral_finsetSum _ fun γ _ =>
          (twist (hW.2.star.comp (continuous_const_mul _)) g).integrable ⟨C, hC, ae⟩ (continuous_column k))
        simp only [sum k _ (.inr ⟨c, hc, rfl⟩), Finset.sum_mul]
    _ = _ := by
        rw [sum l g (.inl rfl), Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun γ _ => ?_
        by_cases mem : γ.out ∈ rowGroup K n k
        · simp only [mem, if_true, columnCoefficient_term hW.1 h (inv_mem mem), inv_mem_iff]
        · rw [if_neg mem, if_neg fun m => mem (rowGroup_mono (by omega) m)]

theorem whittaker_rowSum (hW : IsCompactWhittaker W) (g : G K n) : whittaker (rowSum (n - 1) W) g = conj (W g) := by
  have tail (l : ℕ) (h : l ≤ n - 1) : tailCoefficient (l + 1) (rowSum (n - 1) W) = rowSum l W := by
    induction h using Nat.decreasingInduction with
    | self => exact tailCoefficient_of_ge (by omega) _
    | of_succ l lt ih =>
      ext g
      rw [tailCoefficient_eq ⟨l + 1, by omega⟩ ((twist (isLocallyBounded_rowSum hW _) g).integrable
        (isTorus_matrix K n).exists_isCompact (continuous_columns _)), ih]
      exact columnCoefficient_rowSum hW (l := ⟨l, by omega⟩) rfl g
  rw [← tailCoefficient_of_le_one le_rfl, tail 0 (Nat.zero_le _), rowSum_zero hW.1]

theorem integral_norm_sq (hW : IsCompactWhittaker W) (h : G K n) :
    Integrable (fun y => ‖series W ((h⁻¹).val *ᵥ y) h‖ ^ 2) (vectorMeasure K n) ∧
    (∫ y, ‖series W ((h⁻¹).val *ᵥ y) h‖ ^ 2 ∂vectorMeasure K n : ℝ) =
      cosetSum (unipotent n K) (fun g => W g * rowSum (n - 1) W g) h := by
  obtain ⟨s, hs⟩ := hW.exists_finset (isCompact_singleton (x := h))
  replace hs := hs h rfl
  have sum (y) : series W ((h⁻¹).val *ᵥ y) h =
      ∑ γ ∈ s, W (rat K γ.out⁻¹ * h) * psi K ((fun i => φK K (lastRow γ.out⁻¹ i)) ⬝ᵥ y) := by
    simp only [series, lastRow_rat_dotProduct]; exact tsum_eq_sum fun γ out => by rw [hs γ out, zero_mul]
  have T := isTorus_vector K n
  refine ⟨T.integrable (by simp only [sum]; fun_prop), ?_⟩
  rw [cosetSum, tsum_eq_sum fun γ out => by rw [hs γ out, zero_mul], ← integral_complex_ofReal]
  simp only [Complex.ofReal_pow, ← Complex.mul_conj', sum, map_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun γ _ => T.integrable (by fun_prop)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [integral_finsetSum _ fun γ _ => T.integrable (by fun_prop), rowSum_rat hW.1,
    tsum_eq_sum fun γ out => by rw [hs γ out]; simp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  have mem : γ.out⁻¹ * δ.out ∈ rowGroup K n (n - 1) ↔ lastRow γ.out⁻¹ - lastRow δ.out⁻¹ = 0 := by
    rw [← lastRow_eq_iff, ← inv_mul_cancel δ.out, lastRow_mul, lastRow_mul, sub_eq_zero]
    exact (vecMul_injective_of_isUnit δ.out.isUnit).eq_iff
  have wave (ξ η : Fin n → K) (y) : psi K ((fun i => φK K (ξ i)) ⬝ᵥ y) * conj (psi K ((fun i => φK K (η i)) ⬝ᵥ y)) =
      psi K ((fun i => φK K ((ξ - η) i)) ⬝ᵥ y) := by
    rw [← psi_neg, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_dotProduct]
    simp only [Pi.sub_def, map_sub]
  simp only [map_mul, mul_mul_mul_comm (W _), wave, integral_const_mul, integral_psi_dotProduct, mem, mul_ite, mul_one, mul_zero]

end Series

open Series in
theorem IsCompactWhittaker.parseval (hW : IsCompactWhittaker W) :
    ∫⁻ h, ∫⁻ y, ‖series W ((h⁻¹).val *ᵥ y) h‖ₑ ^ 2 ∂vectorMeasure K n ∂quotientMeasure ⊤ =
      ∫⁻ g, ‖W g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) := by
  have fixed := fixedBy_rowSum hW.1 (n - 1)
  have bounded := isLocallyBounded_rowSum hW (n - 1)
  have m := (hW.2.mul bounded).1
  have int := hW.integrable_mul fixed bounded
  have int' : Integrable (fun h => cosetSum (unipotent n K) (fun g => W g * rowSum (n - 1) W g) h) (quotientMeasure ⊤) :=
    ⟨(Measurable.tsum fun _ => m.comp (measurable_const_mul _)).aestronglyMeasurable,
      (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt
        ((((hW.1.fixedBy.mul fixed).comp enorm).lintegral_cosetSum m.enorm).trans_lt int.2)⟩
  have e := ((hW.1.fixedBy.mul fixed).integral_cosetSum m int).trans (hW.integral_mul fixed bounded)
  simp only [← (integral_norm_sq hW _).2, whittaker_rowSum hW, Complex.mul_conj', ← Complex.ofReal_pow,
    integral_complex_ofReal, Complex.ofReal_inj] at e int'
  have square (z : ℂ) : ‖z‖ₑ ^ 2 = .ofReal (‖z‖ ^ 2) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [square]
  rw [← ofReal_integral_eq_lintegral_ofReal hW.integrable_norm_sq (.of_forall fun _ => sq_nonneg _), ← e,
    ofReal_integral_eq_lintegral_ofReal (by exact int'.re) (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
  exact lintegral_congr fun h =>
    (ofReal_integral_eq_lintegral_ofReal (integral_norm_sq hW h).1 (.of_forall fun _ => sq_nonneg _)).symm

end FontaineMazurTheory.Automorphy
