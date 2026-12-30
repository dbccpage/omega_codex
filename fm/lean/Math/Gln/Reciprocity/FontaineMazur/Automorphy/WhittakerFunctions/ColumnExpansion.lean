import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.Frequencies
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Oscillation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.WhittakerCoefficients

noncomputable section

open NumberField MeasureTheory Matrix Filter
open LocalHarmonicAnalysis.FlathNumberField (φK jG tG)
open LocalHarmonicAnalysis.Four (IndexBelow row)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (sc ch qV)
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Forms

variable {K : Type} [Field K] [NumberField K] {ι : Type} {n N m : ℕ} {φ F : G K n → ℂ} {b c : Fin n}

def columns (k : ℕ) (φ : G K n → ℂ) (g : G K n) : ℂ := RankinSelbergTheory.PartialWhittakerCoefficient (psi K)⁻¹ k (fun x => φ (jG x)) (tG g)

def IsVisible (N : ι → ℕ) (F : ι → G K n → ℂ) : Prop :=
  ∃ (M : ι → ℕ) (R : ι → ℝ) (y : ι → G K n), (IsPoly N fun i => M i) ∧ IsPoly N R ∧
    ∀ i, 0 < M i ∧ y i ∈ ball K n (M i) ∧ 1 ≤ R i * ‖F i (y i)‖

private theorem ps : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter (psi K)⁻¹ := RankinSelbergTheory.C2.ps_inv LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK

private theorem tG_jG_mul (x : AutomorphicRepresentationsGL.GA K (Fin n)) (g : G K n) : tG (jG x * g) = x * tG g :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by simp only [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])

private theorem rat_eq (γ : GL (Fin n) K) : rat K γ = jG (LocalHarmonicAnalysis.StrongMultiplicityOne₂.rG γ).1 := Units.ext rfl

private theorem oscillation_columns (h : HasOscillation N m 1 φ) (cu : RankinSelbergTheory.Cu fun x => φ (jG x)) (k : ℕ) : HasOscillation N m 1 (columns k φ) := by
  have := (qV (F := K) (n := n) k).prob
  refine (HasOscillation.integral (M := fun _ => 1) (.of_forall fun u => ?_) (integrable_const 1) fun g => ?_).mono (by
    rw [integral_const, probReal_univ, one_smul])
  · exact ((h.left (jG u.1.1)).const_mul (conj ((psi K)⁻¹ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)))).congr
      (fun g => by simp only [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, mul_comm]) (by rw [Complex.norm_conj, ps.nrm, mul_one])
  · exact ((cu.cont.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const)).mul
      (ps.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val)).star).aestronglyMeasurable

theorem _root_.FontaineMazurTheory.Automorphy.HasOscillation.norm_le_of_character {M : ℝ} (h : HasOscillation N m M F) {s y : G K n} {z : ℂ}
    (eq : ∀ g, F (s * g) = z * F g) (hu : y⁻¹ * s * y ∈ near K n N) :
    ‖z - 1‖ ^ m * ‖F y‖ ≤ (N * displacement (y⁻¹ * s * y)) ^ m * M := by
  induction m generalizing M F with
  | zero => simpa using h y
  | succ m ih =>
    have := ih (h.2 _ hu) fun g => by rw [mul_assoc s, eq, eq, mul_sub]
    rw [show y * (y⁻¹ * s * y) = s * y by group, eq, ← sub_one_mul, norm_mul] at this
    rwa [pow_succ, pow_succ, mul_assoc, mul_assoc (_ ^ m)]

private theorem column_entry (x : IndexBelow c → Adele K) {P : Adele K → Prop} (zero : P 0) (h : ∀ k, P (x k)) (i j : Fin n) :
    P (((jG (sc b c x).1).val - 1) i j) := by
  simp only [sc, LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.uA, LocalHarmonicAnalysis.CuspFormDecay.unipotentOfMatrix_val, add_sub_cancel_left, LocalHarmonicAnalysis.CuspFormDecay.mk_apply, of_apply]
  split_ifs
  exacts [h _, zero, zero]

private theorem hasLevel_column {x : IndexBelow c → Adele K} (h : ∀ v k, ‖at_ v (x k)‖ ≤ ‖(N : v.adicCompletion K)‖) :
    HasLevel N (jG (sc b c x).1) := by
  have one : sc b c (0 : IndexBelow c → Adele K) = 1 := mul_eq_left.1 ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.sc_add 0 0).symm.trans (by rw [add_zero]))
  have inv : (jG (sc b c x).1)⁻¹ = jG (sc b c (-x)).1 := inv_eq_of_mul_eq_one_right <| by
    rw [← map_mul, ← Subgroup.coe_mul, ← LocalHarmonicAnalysis.StrongMultiplicityOne₂.sc_add, add_neg_cancel, one, Subgroup.coe_one, map_one]
  exact ⟨fun v => column_entry x (P := (‖at_ v ·‖ ≤ _)) (by simp) (h v), inv ▸ .of_sub_one (N := N) fun v =>
    (finNorm_le_iff (norm_nonneg _)).2 (column_entry (-x) (P := (‖at_ v ·‖ ≤ _)) (by simp) (by simpa using h v))⟩

private theorem exists_row (hbc : (c : ℕ) = b + 1) {ξ : IndexBelow c → K} (h : ξ ≠ 0) :
    ∃ γ ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n c K, row b c γ = ξ ∧ ∀ p q, Height.mulHeight₁ (γ.val p q) ≤ ∑ k, Height.mulHeight₁ (ξ k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  let x (j : Fin n) := if h : (j : ℕ) < c then ξ ⟨j, h⟩ else 0
  let M := ((1 : Matrix _ _ K).updateRow i.1 x).submatrix (Equiv.swap i.1 b) id
  have d : M.det ≠ 0 := by
    rw [det_permute, ← cramer_transpose_apply, transpose_one, cramer_one]
    exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) ((dif_pos i.2).trans_ne hi)
  have le (k) := Finset.single_le_sum (f := fun k => Height.mulHeight₁ (ξ k)) (fun _ _ => by positivity) (Finset.mem_univ k)
  refine ⟨.mkOfDetNeZero M d, fun p q hp _ => ?_, funext fun j => ?_, fun p q => ?_⟩
  · have h1 : p ≠ i.1 := by have := i.2; omega
    simp [M, Equiv.swap_apply_of_ne_of_ne h1 (by omega : p ≠ b), h1, one_apply, eq_comm]
  · simp [LocalHarmonicAnalysis.Four.row, M, x, Fin.lt_def.2 j.2]
  · change Height.mulHeight₁ (M p q) ≤ _
    simp only [M, submatrix_apply, updateRow_apply, one_apply, x]
    split_ifs
    · exact le _
    all_goals simpa using (Height.one_le_mulHeight₁ _).trans (le i)

section

variable (cu : RankinSelbergTheory.Cu fun x => φ (jG x)) (hbc : (c : ℕ) = b + 1)
include cu hbc

private theorem fourierCoeff_row_eq_columns {γ} (hγ : γ ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n c K) (y : G K n) :
    RankinSelbergTheory.C2.cf (psi K)⁻¹ (fun x => φ (jG x)) b c (tG y) (row b c γ) = columns c φ (rat K γ * y) := by
  rw [columns, rat_eq, tG_jG_mul, RankinSelbergTheory.C2.fourierCoeff_row_eq_partialWhittakerCoefficient ps (RankinSelbergTheory.C2.pa_of_au cu.1) hbc hγ]

private theorem fourierCoeff_column_zero (y : G K n) : RankinSelbergTheory.C2.cf (psi K)⁻¹ (fun x => φ (jG x)) b c (tG y) 0 = 0 :=
  RankinSelbergTheory.C2.fourierCoeff_zero_of_isMirabolicCuspidal ps (RankinSelbergTheory.C2.pa_of_au cu.1) (RankinSelbergTheory.C2.mirabolicCuspidal_of_cusp ps cu) hbc _

private theorem columns_mul {γ} (hγ : γ ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n c K) (x : IndexBelow c → Adele K) (g : G K n) :
    columns c φ (rat K γ * (jG (sc b c x).1 * g)) = ch (psi K)⁻¹ (row b c γ) x * columns c φ (rat K γ * g) := by
  have h := RankinSelbergTheory.C2.W_V ps (RankinSelbergTheory.C2.pa_of_au cu.1) ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.inR_rat hγ).conj (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sc_mem hbc x)) ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.rG γ).1 * tG g)
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_conj hbc hγ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sc_mem hbc x), LocalHarmonicAnalysis.StrongMultiplicityOne₂.superdiagonalSum_eq_entry hbc (LocalHarmonicAnalysis.StrongMultiplicityOne₂.columnSection_mem_adelicUnipotentRadicalGL x), sub_self, zero_add,
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.columnCoord_columnSection hbc] at h
  simpa only [columns, rat_eq, tG_jG_mul, ch, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left] using h

private theorem decays (h : HasOscillation N m 1 φ) {M : ℕ} {y : G K n} (hy : y ∈ ball K n M) (hN : 0 < N) (hM : 0 < M) :
    Decays (N * M ^ 2 * n) m (RankinSelbergTheory.C2.cf (psi K)⁻¹ (fun x => φ (jG x)) b c (tG y)) := by
  refine ⟨by have := b.pos; positivity, fun ξ => ?_, fun ξ k x fin inf => ?_⟩ <;> rcases eq_or_ne ξ 0 with rfl | ne
  · simp [fourierCoeff_column_zero cu hbc]
  · obtain ⟨γ, hγ, rfl⟩ := LocalHarmonicAnalysis.Four.row_surj hbc ne
    exact fourierCoeff_row_eq_columns cu hbc hγ y ▸ (oscillation_columns h cu c).norm_le _
  · rw [fourierCoeff_column_zero cu hbc, norm_zero, mul_zero]; positivity
  obtain ⟨γ, hγ, rfl⟩ := LocalHarmonicAnalysis.Four.row_surj hbc ne
  let x' : IndexBelow c → Adele K := Pi.single k (-x)
  have level : HasLevel (N * M ^ 2 * n) (jG (sc b c x').1) := hasLevel_column fun v j => by
    simp only [x', Pi.single_apply]
    split_ifs
    · rw [map_neg, norm_neg]; exact fin v
    · rw [map_zero, norm_zero]; positivity
  have disp : displacement (jG (sc b c x').1) ≤ n * ‖x.1‖ := archNorm_le_mul (norm_nonneg _) <|
    column_entry x' (P := (‖·.1‖ ≤ _)) (by simp) fun j => by simp only [x', Pi.single_apply]; split_ifs <;> simp
  have le : N * displacement (y⁻¹ * jG (sc b c x').1 * y) ≤ (N * M ^ 2 * n : ℕ) * ‖x.1‖ := by
    grw [displacement_conj_le hy, disp]; push_cast; linarith
  have key := ((oscillation_columns h cu c).left (rat K γ)).norm_le_of_character (columns_mul cu hbc hγ x')
    ⟨(level.of_dvd (dvd_mul_right ..)).conj hy.1.1 hy.2.1, le.trans inf⟩
  rw [show ch (psi K)⁻¹ (row b c γ) x' = psi K (φK K (row b c γ k) * x) by
    simp [ch, x', Pi.single_apply], mul_one] at key
  exact fourierCoeff_row_eq_columns cu hbc hγ y ▸ key.trans (pow_le_pow_left₀ (HasOscillation.step_nonneg ..) le m)

end

variable (K) in
private theorem visible_step (hbc : (c : ℕ) = b + 1) : ∃ m, ∀ {ι : Type} {N : ι → ℕ} {φ : ι → G K n → ℂ},
    (∀ i, 0 < N i) → (∀ i, RankinSelbergTheory.Cu fun x => φ i (jG x)) → (∀ i, HasOscillation (N i) m 1 (φ i)) →
    (IsVisible N fun i => columns (c + 1) (φ i)) → IsVisible N fun i => columns c (φ i) := by
  obtain ⟨m, hm⟩ := exists_large_coefficient K (IndexBelow c)
  refine ⟨m, fun {ι N φ} pos cu osc ⟨M, R, y, pM, pR, h⟩ => ?_⟩
  obtain ⟨ξ, R', pξ, pR', big⟩ := hm (by simpa using (IsPoly.self.mul (pM.pow 2)).mul (.const n)) pR
    (fun i => decays (cu i) hbc (osc i) (h i).2.1 (pos i) (h i).1) (fun i => fourierCoeff_column_zero (cu i) hbc _) fun i sum => by
      have := RankinSelbergTheory.C2.inversion ps (qV c) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isRationalAdditiveSurjection_columnCoord hbc) (RankinSelbergTheory.C2.periodic_whittakerCoefficientTranslate ps (RankinSelbergTheory.C2.pa_of_au (cu i).1) hbc (tG (y i))) sum
      rw [RankinSelbergTheory.C2.whittakerCoefficientTranslate_zero] at this
      exact (h i).2.2.trans_eq (congrArg (R i * ‖·‖) this.tsum_eq.symm)
  choose γ mem eq le using fun i => exists_row hbc (ξ := ξ i) fun e => by
    have := big i
    rw [e, fourierCoeff_column_zero (cu i) hbc] at this
    norm_num at this
  obtain ⟨M', pM', hM'⟩ := exists_rat_mem_ball (γ := γ) fun p q => (IsPoly.sum .univ fun k => mem_small.1 (pξ k)).of_le
    fun i => (abs_of_pos (Height.mulHeight₁_pos _)).trans_le (le i p q)
  refine ⟨_, R', _, pM'.natMul pM, pR', fun i => ⟨mul_pos (hM' i).1 (h i).1, mul_mem_ball (hM' i).2 (h i).2.1, ?_⟩⟩
  simpa only [← eq i, fourierCoeff_row_eq_columns (cu i) hbc (mem i)] using big i

variable (K) in
theorem exists_visible_columns (hn : 0 < n) : ∃ m, ∀ {ι : Type} {N : ι → ℕ} {φ : ι → G K n → ℂ},
    (∀ i, 0 < N i) → (∀ i, RankinSelbergTheory.Cu fun x => φ i (jG x)) → (∀ i, HasOscillation (N i) m 1 (φ i)) →
    IsVisible N φ → IsVisible N fun i => columns 1 (φ i) := by
  refine Nat.decreasingInduction' (P := fun k => ∃ m, ∀ {ι : Type} {N : ι → ℕ} {φ : ι → G K n → ℂ},
    (∀ i, 0 < N i) → (∀ i, RankinSelbergTheory.Cu fun x => φ i (jG x)) → (∀ i, HasOscillation (N i) m 1 (φ i)) →
    IsVisible N φ → IsVisible N fun i => columns k (φ i)) (fun k lt one ⟨m, ih⟩ => ?_) hn ⟨0, fun _ _ _ h => ?_⟩
  · obtain ⟨m', step⟩ := visible_step K (b := ⟨k - 1, by omega⟩) (c := ⟨k, lt⟩) (Nat.sub_add_cancel one).symm
    exact ⟨m + m', fun pos cu osc h => step pos cu (fun i => (osc i).of_le (by omega))
      (ih pos cu (fun i => (osc i).of_le (by omega)) h)⟩
  · simpa only [IsVisible, columns, RankinSelbergTheory.C2.W_top, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self] using h

end FontaineMazurTheory.Automorphy.Forms
