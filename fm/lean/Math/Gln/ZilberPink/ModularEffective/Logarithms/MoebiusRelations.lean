import Mathlib
import Gln.ZilberPink.ModularEffective.Defs
import Gln.ZilberPink.ModularEffective.Logarithms.Arcs
import Gln.ZilberPink.Modular.Reduction.Rationality
import Gln.ZilberPink.Modular.Reduction.Ultrapower
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.B

open Filter Topology MvPolynomial
open ZilberPinkModular.Z (AnalyticOnUnitIntervalAlgebra OpenUnitInterval)

noncomputable section

def tA (f : AnalyticOnUnitIntervalAlgebra) (s : OpenUnitInterval) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (f : OpenUnitInterval → ℂ) s / 12

def MoebiusArgument {n : ℕ} (z : Fin n → AnalyticOnUnitIntervalAlgebra) (o : Option (Fin n)) (s : OpenUnitInterval) : ℂ :=
  o.elim ((s : ℝ) : ℂ) fun b => tA (z b) s

theorem den_ne {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {w : ℂ} (hw : 0 < w.im) :
    (M 1 0 : ℂ) * w + M 1 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  rcases h1 with h1 | h1
  · rw [h1] at h
    simp at h
    rw [Matrix.det_fin_two, h, h1] at hM
    simp at hM
  · exact hw.ne' h1

theorem of_modRel {N : ℕ} {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (h : ZilberPinkModularCurves.ModRel N (ZilberPinkModular.modularJComplex a) (ZilberPinkModular.modularJComplex b)) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ZilberPinkModularCurves.MobiusRel M b a := by
  have hN := ZilberPinkModularCurves.J.MatrixRelationBasics.modRel_pos h
  obtain ⟨τ, τ', hτ', h1, h2⟩ := h
  obtain ⟨α, hα⟩ := ZilberPinkModularCurves.J.J3c_holds τ ⟨a, ha⟩ (h1.symm.trans (dif_pos ha))
  obtain ⟨β, hβ⟩ := ZilberPinkModularCurves.J.J3c_holds τ' ⟨b, hb⟩ (h2.symm.trans (dif_pos hb))
  have m1 : ZilberPinkModularCurves.MobiusRel ((β⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) b τ' := by
    have := ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_inv β τ'
    rwa [← hβ] at this
  have m2 : ZilberPinkModularCurves.MobiusRel (ZilberPinkModular.Z.T1Rat.flipM (ZilberPinkModularCurves.J.dg N)) τ' τ :=
    ZilberPinkModular.Z.T1Rat.mRel_flipM_symm (by rw [hτ']; exact ZilberPinkModularCurves.J.MatrixRelationBasics.matrixRel_diagonal_nat_mul N hN τ)
  have m3 : ZilberPinkModularCurves.MobiusRel (α : Matrix (Fin 2) (Fin 2) ℤ) τ a := by
    have := ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_smul α τ
    rwa [← hα] at this
  exact ⟨_, ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_comp (ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_comp m1 m2) m3⟩

theorem exists_matrix_mRel_along_arc {N : ℕ} (z w : AnalyticOnUnitIntervalAlgebra) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) (hw : ∀ s, 0 < ((w : OpenUnitInterval → ℂ) s).im)
    (h : ∀ s, ZilberPinkModularCurves.ModRel N (ZilberPinkModular.modularJComplex ((z : OpenUnitInterval → ℂ) s)) (ZilberPinkModular.modularJComplex ((w : OpenUnitInterval → ℂ) s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ s, ZilberPinkModularCurves.MobiusRel M ((w : OpenUnitInterval → ℂ) s) ((z : OpenUnitInterval → ℂ) s) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  obtain ⟨M, -, hM⟩ := ZilberPinkModular.Z.T1Rat.pigeon ZilberPinkModular.Z.T1Rat.univ_not_countable
    (Set.countable_univ (α := Matrix (Fin 2) (Fin 2) ℤ))
    (fun M => {s | ZilberPinkModularCurves.MobiusRel M ((w : OpenUnitInterval → ℂ) s) ((z : OpenUnitInterval → ℂ) s)}) (fun s _ => by
      obtain ⟨M, hM⟩ := of_modRel (hz s) (hw s) (h s)
      exact Set.mem_biUnion (Set.mem_univ M) hM)
  exact ⟨M, ZilberPinkModular.Z.T1Rat.matrixRel_of_uncountable ZilberPinkModular.Z.UltrafilterGermLemmas.R3b_holds w.2 z.2 M _ hM fun s hs => hs⟩

theorem rel_phi (hΦ : EffectiveModularPolynomials) {n : ℕ} (k : IntermediateField ℚ ℂ) (i a : Fin n) (N : ℕ) (hN : 0 < N) :
    ∃ G : MvPolynomial (Fin n) k, ∀ y : Fin n → ℂ, aeval y G = 0 ↔ ZilberPinkModularCurves.ModRel N (y i) (y a) := by
  obtain ⟨Φ, -, hΦ'⟩ := hΦ N hN
  refine ⟨rename ![i, a] (Φ.map (algebraMap ℚ k)), fun y => ?_⟩
  have e : y ∘ ![i, a] = ![y i, y a] := by funext j; fin_cases j <;> rfl
  rw [aeval_rename, MvPolynomial.aeval_map_algebraMap, e, hΦ']

theorem exists_arcs_const_moebius_relations (hΦ : EffectiveModularPolynomials) {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : Pos k x J T1 I) :
    ∃ z : Fin n → AnalyticOnUnitIntervalAlgebra, (∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) ∧
      (∀ i, (fun s => ZilberPinkModular.modularJComplex ((z i : OpenUnitInterval → ℂ) s)) ∈ AnalyticOnUnitIntervalAlgebra) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => ZilberPinkModular.modularJComplex ((z i : OpenUnitInterval → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i, (∃ c, ∀ s, (z i : OpenUnitInterval → ℂ) s = c) ↔ i ∈ J) ∧
      ∀ i, i ∉ J → ∃ (o : Option (Fin n)) (c0 c1 c2 c3 : ℂ), (∀ b, o = some b → b ∈ T1 \ I) ∧
        ∀ s, c2 * MoebiusArgument z o s + c3 ≠ 0 ∧ tA (z i) s * (c2 * MoebiusArgument z o s + c3) = c0 * MoebiusArgument z o s + c1 := by
  obtain ⟨z, him, hj, hrel, isAffineOpen_coverInter, hcst⟩ := exists_arcs_affine_const_iff_mem k x J T1 I hP
  refine ⟨z, him, hj, hrel, hcst, fun i hi => ?_⟩
  obtain ⟨a, haT, N, hN⟩ := hP.existsModularRelation i hi
  obtain ⟨G, hG⟩ := rel_phi hΦ k i a N (ZilberPinkModularCurves.J.MatrixRelationBasics.modRel_pos hN)
  obtain ⟨M, hM⟩ := exists_matrix_mRel_along_arc (z i) (z a) (him i) (him a) fun s => (hG _).1 ((hrel G).2 ((hG x).2 hN) s)
  have hd : ∀ s, (M 1 0 : ℂ) * (z a : OpenUnitInterval → ℂ) s + M 1 1 ≠ 0 := fun s => den_ne (hM s).1 (him a s)
  by_cases haI : a ∈ I
  · obtain ⟨u, v, huv⟩ := isAffineOpen_coverInter a haI
    refine ⟨none, 2 * Real.pi * Complex.I / 12 * M 0 0 * v, 2 * Real.pi * Complex.I / 12 * (M 0 0 * u + M 0 1),
      M 1 0 * v, M 1 0 * u + M 1 1, fun b hb => absurd hb (by simp), fun s => ?_⟩
    have e : (M 1 0 : ℂ) * v * MoebiusArgument z none s + (M 1 0 * u + M 1 1) = M 1 0 * (z a : OpenUnitInterval → ℂ) s + M 1 1 := by
      rw [huv]; simp only [MoebiusArgument, Option.elim_none]; ring
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [MoebiusArgument, Option.elim_none, tA]
    rw [huv] at h2 ⊢
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2
  · have hκ : (2 * (Real.pi : ℂ) * Complex.I / 12) ≠ 0 := by simp [Real.pi_ne_zero]
    refine ⟨some a, M 0 0, 2 * Real.pi * Complex.I / 12 * M 0 1, M 1 0 / (2 * Real.pi * Complex.I / 12), M 1 1,
      fun b hb => by cases hb; exact Finset.mem_sdiff.2 ⟨haT, haI⟩, fun s => ?_⟩
    have e : (M 1 0 : ℂ) / (2 * Real.pi * Complex.I / 12) * MoebiusArgument z (some a) s + M 1 1 =
        M 1 0 * (z a : OpenUnitInterval → ℂ) s + M 1 1 := by
      simp only [MoebiusArgument, Option.elim_some, tA]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (z a : OpenUnitInterval → ℂ) s / 12 =
        2 * Real.pi * Complex.I / 12 * (z a : OpenUnitInterval → ℂ) s by ring, ← mul_assoc, div_mul_cancel₀ _ hκ]
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [MoebiusArgument, Option.elim_some, tA]
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2

end

end ModularEffective.B
