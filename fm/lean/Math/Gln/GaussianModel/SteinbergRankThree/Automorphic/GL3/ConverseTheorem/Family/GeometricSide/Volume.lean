import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LatticeShortVectors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  [IsImaginaryQuadratic k]

theorem SupportVolume.isQuot_mirabolicQuotMeasure : IsQuot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (real k n) (mirabolicQuotMeasure k n) :=
  (unimodular_of_le_global (inf_le_left.trans inf_le_left)).isQuot (unimodular_real k n).toIsClosedSub fun _ h => h.1.2

theorem ae_real : ∀ᵐ g ∂mirabolicQuotMeasure k n, g ∈ real k n := SupportVolume.isQuot_mirabolicQuotMeasure.ae_mem

instance : SFinite (mirabolicQuotMeasure k n) := SupportVolume.isQuot_mirabolicQuotMeasure.sfinite

omit [IsImaginaryQuadratic k] in
theorem measurableSet_box (X : ℝ) : MeasurableSet (box k n X) := by
  have := countable_field k
  have mem (x : Fin n → k) : Measurable fun g : G k n => x ∈ shortVecs X g := .forall fun j =>
    measurableSet_setOfPred.1 ((isCompact_box X).isClosed.preimage
      ((continuous_apply j).comp (continuous_const.matrix_vecMul Units.continuous_val))).measurableSet
  have top (g : G k n) : shortSpan X g = ⊤ ↔
      ∃ s : Finset (Fin n → k), Submodule.span k (s : Set (Fin n → k)) = ⊤ ∧ ∀ x ∈ s, x ∈ shortVecs X g := by
    refine ⟨fun h => ?_, fun ⟨s, h, sub⟩ => top_le_iff.1 (h.ge.trans (Submodule.span_mono sub))⟩
    obtain ⟨s, sub, -, e, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn k (shortVecs X g)
    exact ⟨s, e.trans h, sub⟩
  simp only [box, top]
  exact measurableSet_setOfPred.2 ((mem _).and (.and (.exists fun s => measurable_const.and (.forall fun x =>
    measurable_const.imp (mem x))) (measurableSet_setOfPred.1 (isClosed_le continuous_const continuous_absDet).measurableSet)))

namespace SupportVolume

omit [NumberField k] [IsImaginaryQuadratic k] in
theorem lastVec_vecMul (M : Matrix (Fin (m + 1)) (Fin (m + 1)) k) : lastVec k (m + 1) ᵥ* M = M (Fin.last m) := by
  rw [show lastVec k (m + 1) = Pi.single (Fin.last _) 1 by ext i; simp [lastVec, Pi.single_apply, Fin.ext_iff]]
  exact single_one_vecMul _ _

theorem mul_mem_box {X : ℝ} (γ : GL (Fin (m + 1)) k) (g : G k (m + 1)) : ofGlobal γ * g ∈ box k (m + 1) X ↔
    γ (Fin.last m) ∈ shortVecs X g ∧ shortSpan X g = ⊤ ∧ X⁻¹ ≤ absDet g := by
  refine and_congr (forall_congr' fun j => ?_) (and_congr (shortSpan_global_mul_eq_top (ofGlobal_mem γ)) ?_)
  · rw [ofGlobal, vec_global_mul, lastVec_vecMul]
  · rw [absDet_mul, absDet_of_mem_global (ofGlobal_mem γ), one_mul]

theorem leftInv_box (X : ℝ) : LeftInv (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (· ∈ box k n X) := by
  intro γ h g
  have : vec (lastVec k n) (γ * g) = vec (lastVec k n) g := funext fun j => by
    simp only [vec, vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 + 1 = n
    · exact congrArg _ (mul_apply_of_mem_Mir h.2 g hi j)
    · simp [lastVec, hi]
  simp only [box, shortVecs, Set.mem_ofPred_eq, this, shortSpan_global_mul_eq_top h.1.1, absDet_mul,
    absDet_of_mem_global h.1.1, one_mul]

omit [IsImaginaryQuadratic k] in
theorem exists_transversal {Γ' Γ : Subgroup (G k n)} (le : Γ' ≤ Γ) : ∃ (ι : Type) (ρ : ι → G k n), IsTransversal Γ' Γ ρ := by
  refine ⟨Quotient (QuotientGroup.rightRel (Γ'.subgroupOf Γ)), fun c => c.out.1, le, fun c => c.out.2, fun γ h => ?_⟩
  have (c : Quotient (QuotientGroup.rightRel (Γ'.subgroupOf Γ))) : γ * c.out.1⁻¹ ∈ Γ' ↔ c = ⟦⟨γ, h⟩⟧ := by
    conv_rhs => rw [← c.out_eq, Quotient.eq, QuotientGroup.rightRel_apply]
    rfl
  simp only [this, existsUnique_eq]

end SupportVolume

variable (k n) in
theorem exists_volume_box (hn : 1 ≤ n) : ∃ C : ℕ, ∀ X : ℝ, 2 ≤ X → mirabolicQuotMeasure k n (box k n X) ≤ .ofReal (X ^ C) := by
  have cl := (unimodular_real k n).toIsClosedSub
  obtain ⟨ι, ρ, hρ⟩ := SupportVolume.exists_transversal (inf_le_left : global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n ≤ _)
  obtain ⟨c, -, same⟩ := SupportVolume.isQuot_mirabolicQuotMeasure.unique
    (isQuot_dquot (Γ := global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n) (inf_le_left.trans inf_le_left) cl fun _ h => h.1.2)
  obtain ⟨A, hA, vol⟩ := IsQuot.exists_measure_le (H := (real k n : Set (G k n)))
    (isQuot_dquot (Γ := global k n ⊓ real k n) inf_le_left cl fun _ h => h.2) (.inr rfl)
  obtain ⟨C, count⟩ := exists_count k n
  set B := (n.factorial + n) * 2
  refine ⟨⌈c * A⌉₊ + C + B, fun X hX => ?_⟩
  have h1 : 1 ≤ X := by linarith
  have nat (j : ℕ) : (j : ℝ) ≤ X ^ j := le_trans (mod_cast j.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hX j)
  set T := {g : G k n | Real.exp (-X ^ B) ≤ absDet g ∧ absDet g ≤ Real.exp (X ^ B)}
  have hT : MeasurableSet T := continuous_absDet.measurable measurableSet_Icc
  have sum (g : G k n) : ∑' i, (box k n X).indicator 1 (ρ i * g) ≤ T.indicator (fun _ => ENNReal.ofReal (X ^ C)) g := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    choose γ hγ using fun i => (hρ.mem i).1
    replace hγ (i) : ρ i = ofGlobal (γ i) := (hγ i).symm
    by_cases h : shortSpan X g = ⊤ ∧ X⁻¹ ≤ absDet g
    swap
    · simp [Set.indicator, hγ, SupportVolume.mul_mem_box, h]
    have exp : X ^ B ≤ Real.exp (X ^ B) := by linarith [Real.add_one_le_exp (X ^ B)]
    have : g ∈ T := by
      refine ⟨le_trans ?_ h.2, (absDet_le (t := 0) (by positivity) le_rfl h.1 (Nat.zero_le _)).trans (le_trans ?_ exp)⟩
      · rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) ((le_self_pow₀ h1 (by positivity)).trans exp)
      · rw [pow_zero, one_mul, Nat.sub_zero, pow_mul, pow_add X (Nat.factorial _)]
        gcongr
        exact nat _
    obtain ⟨fin, card⟩ := count X hX g h.1 h.2
    have inj : Function.Injective fun i => γ i (Fin.last m) := fun i j e => by
      refine (hρ.unique _ (hρ.mem i)).unique (by rw [mul_inv_cancel]; exact one_mem _)
        ⟨Subgroup.mul_mem _ (hρ.mem i) (Subgroup.inv_mem _ (hρ.mem j)), fun a b ha => ?_⟩
      obtain rfl : a = Fin.last m := Fin.ext (Nat.succ_injective ha)
      rw [← mul_inv_cancel (ρ j)]
      simp only [Units.val_mul, Matrix.mul_apply, hγ, ofGlobal_apply, show γ i (Fin.last m) = γ j (Fin.last m) from e]
    calc _ = ∑' i, (shortVecs X g).indicator (1 : (Fin (m + 1) → k) → ENNReal) (γ i (Fin.last m)) := tsum_congr fun i => by
          rw [hγ]
          classical simp only [Set.indicator_apply, SupportVolume.mul_mem_box, h, and_true, Pi.one_apply]
      _ ≤ ∑' x, (shortVecs X g).indicator 1 x := ENNReal.tsum_comp_le_tsum_of_injective inj _
      _ = .ofReal (shortVecs X g).ncard := by rw [← tsum_subtype]; simp [← fin.cast_ncard_eq]
      _ ≤ _ := by rw [Set.indicator_of_mem this]; exact ENNReal.ofReal_le_ofReal card
  have unfold := hρ.lintegral inf_le_left cl (fun _ h => h.2) (F := (box k n X).indicator 1)
    (measurable_one.indicator (measurableSet_box X)) fun γ h g => by
      classical simp only [Set.indicator_apply, SupportVolume.leftInv_box X γ h g, Pi.one_apply]
  rw [same _ (measurableSet_box X) (SupportVolume.leftInv_box X), Measure.coe_nnreal_smul_apply,
    ← lintegral_indicator_one (measurableSet_box X), ← unfold]
  calc _ ≤ (c : ENNReal) * (.ofReal (X ^ C) * .ofReal (A * X ^ B)) := by
        refine mul_le_mul' le_rfl ((lintegral_mono sum).trans ?_)
        rw [lintegral_indicator_const hT]
        exact mul_le_mul' le_rfl (vol _ (one_le_pow₀ h1))
    _ = .ofReal (c * A * X ^ C * X ^ B) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ _ := by
        rw [pow_add, pow_add]
        gcongr
        exact (Nat.le_ceil _).trans (nat _)

end AutomorphicGLn.Family.GeometricSide₂
