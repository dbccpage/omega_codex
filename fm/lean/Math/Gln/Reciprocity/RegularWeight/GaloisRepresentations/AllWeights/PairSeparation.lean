import Mathlib
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Vieta
section
noncomputable section
namespace WeightedShifting
namespace NilpotentApproximation

section gen
variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]

def approxColonSubmodule (V : Submodule A N) (c d : A) : Submodule A N where
  carrier := {x | ∃ v ∈ V, ∃ u, c • x = v + d • u}
  zero_mem' := ⟨0, V.zero_mem, 0, by simp⟩
  add_mem' := by
    rintro x x' ⟨v, hv, u, hu⟩ ⟨v', hv', u', hu'⟩
    refine ⟨v + v', V.add_mem hv hv', u + u', ?_⟩
    rw [smul_add, hu, hu', smul_add]
    abel
  smul_mem' := by
    rintro e x ⟨v, hv, u, hu⟩
    refine ⟨e • v, V.smul_mem e hv, e • u, ?_⟩
    rw [smul_comm c e x, hu, smul_add, smul_comm e d u]

theorem iter (V : Submodule A N) (c q : A) (hS : ∀ x, x ∈ approxColonSubmodule V c (q * c)) :
    ∀ (k : ℕ) (x : N), ∃ v ∈ V, ∃ u, c • x = v + q ^ k • (c • u) := by
  intro k
  induction k with
  | zero => exact fun x => ⟨0, V.zero_mem, x, by simp⟩
  | succ k ih =>
    intro x
    obtain ⟨v, hv, u, hu⟩ := ih x
    obtain ⟨v₁, hv₁, u₁, hu₁⟩ := hS u
    refine ⟨v + q ^ k • v₁, V.add_mem hv (V.smul_mem _ hv₁), u₁, ?_⟩
    rw [hu, hu₁, smul_add, mul_smul, ← mul_smul (q ^ k) q, ← pow_succ, add_assoc]

theorem of_nil (V : Submodule A N) (c q : A) (K : ℕ) (hq : q ^ K = 0) (hS : ∀ x, x ∈ approxColonSubmodule V c (q * c)) (x : N) :
    c • x ∈ V := by
  obtain ⟨v, hv, u, hu⟩ := iter V c q hS K x
  rw [hu, hq, zero_smul, add_zero]
  exact hv

end gen

section mat
variable {A : Type} [CommRing A] {m : ℕ}

theorem all_of_units (W : Submodule A (Matrix (Fin m) (Fin m) A × Matrix (Fin m) (Fin m) A))
    (h1 : ∀ r s, ((Matrix.single r s 1 : Matrix (Fin m) (Fin m) A), (0 : Matrix (Fin m) (Fin m) A)) ∈ W)
    (h2 : ∀ r s, ((0 : Matrix (Fin m) (Fin m) A), (Matrix.single r s 1 : Matrix (Fin m) (Fin m) A)) ∈ W)
    (x : Matrix (Fin m) (Fin m) A × Matrix (Fin m) (Fin m) A) : x ∈ W := by
  have e : x = (∑ r, ∑ s, x.1 r s • ((Matrix.single r s 1 : Matrix (Fin m) (Fin m) A), (0 : Matrix (Fin m) (Fin m) A))) +
      ∑ r, ∑ s, x.2 r s • ((0 : Matrix (Fin m) (Fin m) A), (Matrix.single r s 1 : Matrix (Fin m) (Fin m) A)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero, Matrix.smul_single,
        smul_eq_mul, mul_one]
      exact Matrix.matrix_eq_sum_single x.1
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add, Matrix.smul_single,
        smul_eq_mul, mul_one]
      exact Matrix.matrix_eq_sum_single x.2
  rw [e]
  exact W.add_mem (W.sum_mem fun r _ => W.sum_mem fun s _ => W.smul_mem _ (h1 r s))
    (W.sum_mem fun r _ => W.sum_mem fun s _ => W.smul_mem _ (h2 r s))

end mat
end NilpotentApproximation
end WeightedShifting
end
end
section
open Polynomial
namespace WeightedShifting
namespace BlockPowerVanishing
variable {K : Type} [Field K] {N : ℕ}

theorem pow_split (Φ : Matrix (Fin N) (Fin N) K) (R : Fin N → Prop)
    (hΦ : ∀ i j, (R i ↔ ¬ R j) → Φ i j = 0) (n : ℕ) : ∀ i j, (R i ↔ ¬ R j) → (Φ ^ n) i j = 0 := by
  induction n with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl; tauto
  | succ n ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (R i ↔ R k)
    · rw [hΦ k j (by tauto), mul_zero]
    · rw [ih i k (by tauto), zero_mul]

theorem pow_sub (Φ : Matrix (Fin N) (Fin N) K) (R : Fin N → Prop) [DecidablePred R]
    (hΦ : ∀ i j, (R i ↔ ¬ R j) → Φ i j = 0) (n : ℕ) :
    ∀ i j : {i // R i}, (Φ ^ n) i j = ((Φ.submatrix Subtype.val Subtype.val) ^ n) i j := by
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j
    · subst h; simp
    · rw [pow_zero, pow_zero, Matrix.one_apply_ne h, Matrix.one_apply_ne fun e => h (Subtype.ext e)]
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype R]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {k // ¬ R k}))
      (fun k _ => by rw [pow_split Φ R hΦ n i k (iff_of_true i.2 k.2), zero_mul]), add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih i k]; rfl

theorem aeval_split (Φ : Matrix (Fin N) (Fin N) K) (R : Fin N → Prop)
    (hΦ : ∀ i j, (R i ↔ ¬ R j) → Φ i j = 0) (Q : K[X]) : ∀ i j, (R i ↔ ¬ R j) → (aeval Φ Q) i j = 0 := by
  intro i j h
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [Matrix.smul_apply, pow_split Φ R hΦ n i j h, smul_zero]

theorem aeval_sub (Φ : Matrix (Fin N) (Fin N) K) (R : Fin N → Prop) [DecidablePred R]
    (hΦ : ∀ i j, (R i ↔ ¬ R j) → Φ i j = 0) (Q : K[X]) :
    ∀ i j : {i // R i}, (aeval Φ Q) i j = (aeval (Φ.submatrix Subtype.val Subtype.val) Q) i j := by
  intro i j
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, pow_sub Φ R hΦ n i j]

theorem sub_zero_of_dvd (Φ : Matrix (Fin N) (Fin N) K) (R : Fin N → Prop) [DecidablePred R]
    (hT : Φ.BlockTriangular id) (Q : K[X]) (hQ : (∏ i : {i // R i}, (X - C (Φ i i))) ∣ Q) :
    aeval (Φ.submatrix Subtype.val Subtype.val : Matrix {i // R i} {i // R i} K) Q = 0 := by
  obtain ⟨Q', rfl⟩ := hQ
  have hU : (Φ.submatrix Subtype.val Subtype.val : Matrix {i // R i} {i // R i} K).IsUpperTriangular :=
    fun i j h => hT (show j.val < i.val from h)
  have hc := Matrix.charpoly_of_isUpperTriangular _ hU
  simp only [Matrix.submatrix_apply] at hc
  rw [map_mul, ← hc, Matrix.aeval_self_charpoly, zero_mul]

theorem row_zero (Φ : Matrix (Fin N) (Fin N) K) (R : Fin N → Prop) [DecidablePred R]
    (hΦ : ∀ i j, (R i ↔ ¬ R j) → Φ i j = 0) (hT : Φ.BlockTriangular id) (Q : K[X])
    (hQ : (∏ i : {i // R i}, (X - C (Φ i i))) ∣ Q) (i j : Fin N) (hi : R i) :
    (aeval Φ Q) i j = 0 ∧ (aeval Φ Q) j i = 0 := by
  by_cases hj : R j
  · have h0 := sub_zero_of_dvd Φ R hT Q hQ
    constructor
    · rw [show (aeval Φ Q) i j = (aeval Φ Q) (⟨i, hi⟩ : {i // R i}) (⟨j, hj⟩ : {i // R i}) from rfl,
        aeval_sub Φ R hΦ Q, h0]; rfl
    · rw [show (aeval Φ Q) j i = (aeval Φ Q) (⟨j, hj⟩ : {i // R i}) (⟨i, hi⟩ : {i // R i}) from rfl,
        aeval_sub Φ R hΦ Q, h0]; rfl
  · exact ⟨aeval_split Φ R hΦ Q i j (iff_of_true hi hj), aeval_split Φ R hΦ Q j i (iff_of_false hj (not_not.2 hi))⟩

theorem blk_kill (Φ : Matrix (Fin N) (Fin N) K) (R : Fin N → Prop) [DecidablePred R]
    (hΦ : ∀ i j, (R i ↔ ¬ R j) → Φ i j = 0) (hT : Φ.BlockTriangular id) (D : Fin N → K) (hD : ∀ i, ¬ R i → D i = 1)
    (Q : K[X]) (hQ : (∏ i : {i // R i}, (X - C (Φ i i))) ∣ Q) :
    (Matrix.diagonal D - 1) * aeval Φ Q = 0 ∧ aeval Φ Q * (Matrix.diagonal D - 1) = 0 := by
  have e : Matrix.diagonal D - 1 = Matrix.diagonal fun i => D i - 1 := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [e]
  constructor
  · ext i j
    rw [Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases hi : R i
    · rw [(row_zero Φ R hΦ hT Q hQ i j hi).1, mul_zero]
    · rw [hD i hi, sub_self, zero_mul]
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.zero_apply]
    by_cases hj : R j
    · rw [(row_zero Φ R hΦ hT Q hQ j i hj).2, zero_mul]
    · rw [hD j hj, sub_self, mul_zero]

end BlockPowerVanishing
end WeightedShifting
end
section
open Polynomial
open AutomorphyLiftingStatement (Ql Ol)
noncomputable section
namespace WeightedShifting
namespace CharpolyEvaluationScaling
variable {l : ℕ} [Fact l.Prime]

theorem norm_coe_padicIntegers_le_one (r : Ol l) : ‖(r : Ql l)‖ ≤ 1 := by
  have := r.2
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe] at this
  exact this

theorem norm_unit (u : (Ol l)ˣ) : ‖((u : Ol l) : Ql l)‖ = 1 := by
  have h1 := norm_coe_padicIntegers_le_one (u : Ol l)
  have h2 := norm_coe_padicIntegers_le_one ((u⁻¹ : (Ol l)ˣ) : Ol l)
  have h3 : ((u : Ol l) : Ql l) * (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  refine le_antisymm h1 ?_
  nlinarith [norm_nonneg ((u : Ol l) : Ql l), norm_nonneg (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)]

theorem norm_root_le {p : (Ql l)[X]} (hp : p.Monic) (hc : ∀ k, ‖p.coeff k‖ ≤ 1) {α : Ql l}
    (hα : p.IsRoot α) : ‖α‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have hz : p.eval α = 0 := hα
  have hn : 0 < p.natDegree := by
    rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hp h0] at hz; simp at hz
    · exact h0
  have he : p.eval α = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * α ^ k := eval_eq_sum_range α
  rw [Finset.sum_range_succ, hp.coeff_natDegree, one_mul, hz] at he
  have h0 : ∑ k ∈ Finset.range p.natDegree, p.coeff k * α ^ k = - α ^ p.natDegree := by
    linear_combination -he
  have hb : ‖∑ k ∈ Finset.range p.natDegree, p.coeff k * α ^ k‖ ≤ ‖α‖ ^ (p.natDegree - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro k hk
    rw [norm_mul, norm_pow]
    have : ‖α‖ ^ k ≤ ‖α‖ ^ (p.natDegree - 1) :=
      pow_le_pow_right₀ h.le (by simp at hk; omega)
    calc ‖p.coeff k‖ * ‖α‖ ^ k ≤ 1 * ‖α‖ ^ (p.natDegree - 1) :=
          mul_le_mul (hc k) this (by positivity) zero_le_one
      _ = _ := one_mul _
  rw [h0, norm_neg, norm_pow] at hb
  have : ‖α‖ ^ (p.natDegree - 1) < ‖α‖ ^ p.natDegree := pow_lt_pow_right₀ h (by omega)
  linarith

theorem coeff_le {m : ℕ} (M : Matrix (Fin m) (Fin m) (Ol l)) (k : ℕ) :
    ‖(M.map (algebraMap (Ol l) (Ql l))).charpoly.coeff k‖ ≤ 1 := by
  rw [Matrix.charpoly_map, coeff_map]; exact norm_coe_padicIntegers_le_one _

theorem scalar_eq {m : ℕ} (a : Ql l) : Matrix.scalar (Fin m) a = a • (1 : Matrix (Fin m) (Fin m) (Ql l)) := by
  rw [Matrix.smul_one_eq_diagonal]; rfl

theorem eval_inv {m : ℕ} (X Z : Matrix (Fin m) (Fin m) (Ql l)) (hZX : Z * X = 1) (t α : Ql l) (hα : α ≠ 0) :
    (t • Z).charpoly.eval (t * α⁻¹) = (t * α⁻¹) ^ m * Z.det * ((-1) ^ m * X.charpoly.eval α) := by
  have key : Matrix.scalar (Fin m) (t * α⁻¹) - t • Z =
      (t * α⁻¹) • (Z * (X - Matrix.scalar (Fin m) α)) := by
    rw [scalar_eq, scalar_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hZX, smul_sub, smul_smul,
      mul_assoc, inv_mul_cancel₀ hα, mul_one]
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, key, Matrix.det_smul, Matrix.det_mul, ← neg_sub,
    Matrix.det_neg, Fintype.card_fin]
  ring

theorem eval_smul {m : ℕ} (N : Matrix (Fin m) (Fin m) (Ql l)) (t α : Ql l) (ht : t ≠ 0) :
    (t • N).charpoly.eval α = t ^ m * N.charpoly.eval (t⁻¹ * α) := by
  have key : Matrix.scalar (Fin m) α - t • N = t • (Matrix.scalar (Fin m) (t⁻¹ * α) - N) := by
    rw [scalar_eq, scalar_eq, smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, key, Matrix.det_smul, Fintype.card_fin]

end CharpolyEvaluationScaling
end WeightedShifting
end
end
section
open Polynomial
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace DiscriminantNorm
open CharpolyEvaluationScaling
variable {l : ℕ} [Fact l.Prime]

def dN (f : (Ql l)[X]) : ℝ :=
  (f.roots.map fun α => ((f.roots.erase α).map fun β => ‖α - β‖).prod).prod

theorem norm_prod (s : Multiset (Ql l)) : ‖s.prod‖ = (s.map norm).prod :=
  map_multiset_prod (normHom : Ql l →*₀ ℝ) s

theorem discr_nrm {f : (Ql l)[X]} (hf : f.Monic) (hd : 0 < f.natDegree) : ‖f.discr‖ = dN f := by
  have h := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.1 hd)
  have hs : f.Splits := IsAlgClosed.splits f
  rw [resultant_eq_prod_eval _ _ _ (natDegree_derivative_le f) hs, hf.leadingCoeff, one_pow, one_mul] at h
  have h2 : ‖f.discr‖ = ‖(f.roots.map f.derivative.eval).prod‖ := by rw [h]; simp
  rw [h2, norm_prod, Multiset.map_map, dN]
  refine congrArg _ (Multiset.map_congr rfl fun α hα => ?_)
  simp only [Function.comp_apply]
  rw [hs.eval_root_derivative hf hα, norm_prod, Multiset.map_map]; rfl

theorem nodup_of {f : (Ql l)[X]} (h : dN f ≠ 0) : f.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra hc
  rw [not_le] at hc
  apply h
  have ha : a ∈ f.roots := Multiset.count_pos.1 (by omega)
  have ha' : a ∈ f.roots.erase a := by
    rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
  apply Multiset.prod_eq_zero
  refine Multiset.mem_map.2 ⟨a, ha, ?_⟩
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.2 ⟨a, ha', by simp⟩

theorem disc_inv {m : ℕ} (hm : 0 < m) (X Z : Matrix (Fin m) (Fin m) (Ql l)) (hZX : Z * X = 1)
    (hr : ∀ α ∈ X.charpoly.roots, ‖α‖ = 1) (t : Ql l) (ht : ‖t‖ = 1) (hd : X.charpoly.discr ≠ 0) :
    ‖(t • Z).charpoly.discr‖ = ‖X.charpoly.discr‖ := by
  have hdeg : ∀ M : Matrix (Fin m) (Fin m) (Ql l), M.charpoly.natDegree = m := fun M => by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hd' : dN X.charpoly ≠ 0 := by
    rw [← discr_nrm (Matrix.charpoly_monic _) (by rw [hdeg]; exact hm)]; exact norm_ne_zero_iff.2 hd
  rw [discr_nrm (Matrix.charpoly_monic _) (by rw [hdeg]; exact hm),
    discr_nrm (Matrix.charpoly_monic _) (by rw [hdeg]; exact hm)]
  have hnd := nodup_of hd'
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hz : ∀ α ∈ X.charpoly.roots, α ≠ 0 := fun α hα h0 => by
    have := hr α hα; rw [h0, norm_zero] at this; exact zero_ne_one this
  let f : Ql l → Ql l := fun α => t * α⁻¹
  have hfi : Function.Injective f := fun a b hab => by
    have : t * a⁻¹ = t * b⁻¹ := hab
    exact inv_injective (mul_left_cancel₀ ht0 this)
  have hroots : (t • Z).charpoly.roots = X.charpoly.roots.map f := by
    have hs : X.charpoly.Splits := IsAlgClosed.splits _
    have hcard : Multiset.card (X.charpoly.roots.map f) = m := by
      rw [Multiset.card_map, ← hs.natDegree_eq_card_roots, hdeg]
    have hle : X.charpoly.roots.map f ≤ (t • Z).charpoly.roots := by
      rw [Multiset.le_iff_subset (hnd.map hfi)]
      intro b hb
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hb
      have h0 : X.charpoly.eval α = 0 := (mem_roots (Matrix.charpoly_monic X).ne_zero).1 hα
      rw [mem_roots (Matrix.charpoly_monic _).ne_zero]
      show (t • Z).charpoly.eval (t * α⁻¹) = 0
      rw [eval_inv X Z hZX t α (hz α hα), h0]; ring
    exact (Multiset.eq_of_le_of_card_le hle (by rw [hcard]; exact (card_roots' _).trans (hdeg _).le)).symm
  rw [dN, dN, hroots, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun α hα => ?_)
  simp only [Function.comp_apply]
  rw [← Multiset.map_erase f hfi, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun β hβ => ?_)
  simp only [Function.comp_apply]
  have hβ' : β ∈ X.charpoly.roots := Multiset.mem_of_mem_erase hβ
  have a0 := hz α hα
  have b0 := hz β hβ'
  have e : f α - f β = t * (β - α) * (α⁻¹ * β⁻¹) := by
    show t * α⁻¹ - t * β⁻¹ = _
    field_simp
  rw [e, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hr α hα, hr β hβ', ht, ← norm_neg (β - α), neg_sub]
  simp

end DiscriminantNorm
end WeightedShifting
end
end
section
open Polynomial
open AutomorphyLiftingStatement (Ql Ol)
open CharactersWithLocalConditions (G)
noncomputable section
namespace WeightedShifting
namespace CharpolyRootScaling
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem gen_coeff (ρ : AutomorphyLiftingStatement.Rep m (Ol l)) (g : G) (k : ℕ) : ‖(AutomorphyLiftingStatement.gen ρ g).val.charpoly.coeff k‖ ≤ 1 :=
  CharpolyEvaluationScaling.coeff_le (ρ g).val k

theorem gen_inv_coeff (ρ : AutomorphyLiftingStatement.Rep m (Ol l)) (g : G) (k : ℕ) : ‖((AutomorphyLiftingStatement.gen ρ g)⁻¹).val.charpoly.coeff k‖ ≤ 1 := by
  rw [AutomorphyLiftingStatement.gen, ← map_inv]; exact CharpolyEvaluationScaling.coeff_le ((ρ g)⁻¹).val k

theorem root_ne {X Z : Matrix (Fin m) (Fin m) (Ql l)} (hZX : Z * X = 1) {α : Ql l} (hα : X.charpoly.IsRoot α) :
    α ≠ 0 := by
  rintro rfl
  have h := hα
  rw [IsRoot.def, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg] at h
  have hd : Z.det * X.det = 1 := by rw [← Matrix.det_mul, hZX, Matrix.det_one]
  have : X.det = 0 := by
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 (pow_ne_zero _ (by norm_num))
    · exact h1
  rw [this, mul_zero] at hd; exact zero_ne_one hd

theorem root_inv {X Z : Matrix (Fin m) (Fin m) (Ql l)} (hZX : Z * X = 1) {α : Ql l} (hα : X.charpoly.IsRoot α) :
    Z.charpoly.IsRoot α⁻¹ := by
  have h := CharpolyEvaluationScaling.eval_inv X Z hZX 1 α (root_ne hZX hα)
  rw [one_smul, one_mul] at h
  rw [IsRoot.def, h, hα.eq_zero, mul_zero, mul_zero]

theorem root_unit {X Z : Matrix (Fin m) (Fin m) (Ql l)} (hZX : Z * X = 1) (hX : ∀ k, ‖X.charpoly.coeff k‖ ≤ 1)
    (hZ : ∀ k, ‖Z.charpoly.coeff k‖ ≤ 1) {α : Ql l} (hα : X.charpoly.IsRoot α) : ‖α‖ = 1 := by
  have h1 := CharpolyEvaluationScaling.norm_root_le (Matrix.charpoly_monic X) hX hα
  have h2 := CharpolyEvaluationScaling.norm_root_le (Matrix.charpoly_monic Z) hZ (root_inv hZX hα)
  rw [norm_inv] at h2
  have h0 : 0 < ‖α‖ := norm_pos_iff.2 (root_ne hZX hα)
  have : 1 ≤ ‖α‖ := by
    by_contra hc; rw [not_le] at hc
    have : 1 < ‖α‖⁻¹ := (one_lt_inv₀ h0).2 hc
    linarith
  exact le_antisymm h1 this

theorem root_smul (N : Matrix (Fin m) (Fin m) (Ql l)) {θ β : Ql l} (hθ : θ ≠ 0) (hβ : (θ • N).charpoly.IsRoot β) :
    N.charpoly.IsRoot (θ⁻¹ * β) := by
  have h := CharpolyEvaluationScaling.eval_smul N θ β hθ
  rw [hβ.eq_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ hθ)

theorem gen_root (ρ : AutomorphyLiftingStatement.Rep m (Ol l)) (g : G) {α : Ql l} (hα : (AutomorphyLiftingStatement.gen ρ g).val.charpoly.IsRoot α) : ‖α‖ = 1 :=
  root_unit (Units.inv_mul (AutomorphyLiftingStatement.gen ρ g)) (gen_coeff ρ g) (gen_inv_coeff ρ g) hα

end CharpolyRootScaling
end WeightedShifting
end
end
section
open Polynomial
open AutomorphyLiftingStatement (Ql Ol)
noncomputable section
namespace WeightedShifting
namespace UltrametricNearOne
variable {l : ℕ} [Fact l.Prime]

theorem ultra_le (x y : Ql l) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem near_one {x y : Ql l} (hy : ‖y‖ = 1) (hxy : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖x‖ ≤ 1 := by
    have := ultra_le (x - y) y
    rw [sub_add_cancel] at this
    exact this.trans (max_le hxy.le hy.le)
  have h2 : 1 ≤ ‖x‖ := by
    have := ultra_le (y - x) x
    rw [sub_add_cancel, hy, ← norm_neg, neg_sub] at this
    rcases le_max_iff.1 this with h | h
    · linarith
    · exact h
  exact le_antisymm h1 h2

theorem pow_near {x : Ql l} (hx : ‖x‖ = 1) (h : ‖x - 1‖ < 1) (k : ℕ) : ‖x ^ k - 1‖ < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ^ (k + 1) - 1 = x ^ k * (x - 1) + (x ^ k - 1) := by ring
    rw [e]
    refine (ultra_le _ _).trans_lt (max_lt ?_ ih)
    rw [norm_mul, norm_pow, hx, one_pow, one_mul]; exact h

theorem inv_near {x : Ql l} (hx : ‖x‖ = 1) (h : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ < 1 := by
  have h0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx
  have e : x⁻¹ - 1 = -(x⁻¹ * (x - 1)) := by field_simp; ring
  rw [e, norm_neg, norm_mul, norm_inv, hx, inv_one, one_mul]; exact h

theorem core_one {t α₀ α β β' θ₁ θ₂ s : Ql l} (hα₀ : α₀ = θ₁ * α) (hβ : β * (θ₂ * β') = s)
    (hθ₂ : ‖θ₂‖ = 1) (hβ' : ‖β'‖ = 1) (hs : ‖s - 1‖ < 1) (ht : ‖t - α₀‖ < 1)
    (hsep : ‖α * β' * (θ₁ * θ₂) - 1‖ = 1) : ‖t - β‖ = 1 := by
  have e : (t - β) * (θ₂ * β') = (α * β' * (θ₁ * θ₂) - 1) + ((t - α₀) * (θ₂ * β') + (1 - s)) := by
    rw [sub_mul, hβ, hα₀]; ring
  have hn : ‖(t - β) * (θ₂ * β')‖ = ‖t - β‖ := by rw [norm_mul, norm_mul, hθ₂, hβ', one_mul, mul_one]
  rw [← hn, e]
  apply near_one hsep
  rw [add_sub_cancel_left]
  refine (ultra_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul, norm_mul, hθ₂, hβ', mul_one, mul_one]; exact ht
  · rw [← norm_neg, neg_sub]; exact hs

theorem core_two {u t α₀ α β β' θ₁ θ₂ : Ql l} (hut : u * t = 1) (hα₀ : α₀ = θ₁ * α) (hβ : β = θ₂ * β')
    (hu : ‖u‖ = 1) (hβn : ‖β‖ ≤ 1) (ht : ‖t - α₀‖ < 1)
    (hsep : ‖α * β' * (θ₁ * θ₂) - 1‖ = 1) : ‖u - β‖ = 1 := by
  have e : u - β = -u * ((α * β' * (θ₁ * θ₂) - 1) + (t - α₀) * β) := by
    have : u - β = u * (1 - t * β) := by rw [mul_sub, mul_one, ← mul_assoc, hut, one_mul]
    rw [this, hα₀, hβ]; ring
  rw [e, norm_mul, norm_neg, hu, one_mul]
  apply near_one hsep
  rw [add_sub_cancel_left, norm_mul]
  calc ‖t - α₀‖ * ‖β‖ ≤ ‖t - α₀‖ * 1 := mul_le_mul_of_nonneg_left hβn (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact ht

end UltrametricNearOne
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace CharpolySmul
variable {R : Type} [CommRing R] {m : ℕ}

theorem charmatrix_smul (u : Rˣ) (M : Matrix (Fin m) (Fin m) R) :
    Matrix.charmatrix ((u : R) • M) =
      (C (u : R)) • ((compRingHom (C ((u⁻¹ : Rˣ) : R) * X)).mapMatrix (Matrix.charmatrix M)) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst h
    simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, coe_compRingHom_apply,
      sub_comp, X_comp, C_comp, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, ← C_mul, u.mul_inv, C_1, one_mul, C_mul]
  · simp [Matrix.charmatrix_apply_ne _ _ _ h]

theorem charpoly_smul (u : Rˣ) (M : Matrix (Fin m) (Fin m) R) :
    ((u : R) • M).charpoly = C ((u : R) ^ m) * M.charpoly.comp (C ((u⁻¹ : Rˣ) : R) * X) := by
  rw [Matrix.charpoly, charmatrix_smul, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, C_pow]
  rfl

theorem comp_scale_inj (u : Rˣ) {P Q : R[X]} (h : P.comp (C ((u⁻¹ : Rˣ) : R) * X) = Q.comp (C ((u⁻¹ : Rˣ) : R) * X)) :
    P = Q := by
  have k : (C ((u⁻¹ : Rˣ) : R) * X).comp (C (u : R) * X) = X := by
    simp [mul_comp, ← mul_assoc, ← C_mul]
  have := congrArg (fun f => f.comp (C (u : R) * X)) h
  simpa [comp_assoc, k] using this

theorem charpoly_of_smul (u : Rˣ) (M : Matrix (Fin m) (Fin m) R) (P : R[X])
    (h : ((u : R) • M).charpoly = C ((u : R) ^ m) * P.comp (C ((u⁻¹ : Rˣ) : R) * X)) : M.charpoly = P := by
  rw [charpoly_smul] at h
  have hu : IsUnit (C ((u : R) ^ m)) := (u.isUnit.pow m).map C
  exact comp_scale_inj u (hu.mul_left_cancel h)
theorem prod_scale (u : Rˣ) (t : Fin m → R) :
    ∏ s, (X - C ((u : R) * t s)) = C ((u : R) ^ m) * (∏ s, (X - C (t s))).comp (C ((u⁻¹ : Rˣ) : R) * X) := by
  rw [← coe_compRingHom_apply, map_prod]
  have hm : C ((u : R) ^ m) = ∏ _s : Fin m, C (u : R) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, C_pow]
  rw [hm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [coe_compRingHom_apply, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, u.mul_inv, C_1, one_mul, C_mul]

theorem sum_scale (u : Rˣ) (c d : Fin (m + 1) → R) (hcd : ∀ k, c k = (u : R) ^ (k : ℕ) * d k) :
    ∑ k : Fin (m + 1), C ((-1) ^ (k : ℕ) * c k) * X ^ (m - k) =
      C ((u : R) ^ m) * (∑ k : Fin (m + 1), C ((-1) ^ (k : ℕ) * d k) * X ^ (m - k)).comp (C ((u⁻¹ : Rˣ) : R) * X) := by
  rw [← coe_compRingHom_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.2
  have e : (u : R) ^ m * ((u⁻¹ : Rˣ) : R) ^ (m - k) = (u : R) ^ (k : ℕ) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    have e2 : u ^ m = u ^ (k : ℕ) * u ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [e2, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
  rw [coe_compRingHom_apply, mul_comp, C_comp, X_pow_comp, mul_pow, hcd, ← e]
  simp only [C_mul, C_pow]
  ring
end CharpolySmul
end WeightedShifting
end
end
section
namespace WeightedShifting
namespace PadicValuationBound

theorem padicVal_lt_self (l k : ℕ) [hl : Fact l.Prime] (hk : 0 < k) : padicValNat l k < k := by
  have h1 : l ^ padicValNat l k ∣ k := pow_padicValNat_dvd
  have h2 : l ^ padicValNat l k ≤ k := Nat.le_of_dvd hk h1
  have h3 : 2 ^ padicValNat l k ≤ l ^ padicValNat l k := Nat.pow_le_pow_left hl.out.two_le _
  have h4 := Nat.lt_two_pow_self (n := padicValNat l k)
  omega

theorem val_bound (l q k : ℕ) [hl : Fact l.Prime] (hq : 1 < q) (hlq : ¬ l ∣ q) (hdiv : l ∣ q - 1) (hk : 0 < k) :
    padicValNat l (q ^ (2 * k) - 1) ≤ padicValNat l (q ^ 2 - 1) + padicValNat l k := by
  rcases hl.out.eq_two_or_odd' with h2 | hodd
  · subst h2
    have hA := padicValNat.pow_two_sub_one hq hlq (n := 2 * k) (by omega) (by simp)
    have hB := padicValNat.pow_two_sub_one hq hlq (n := 2) (by omega) (by decide)
    have hC : padicValNat 2 (2 * k) = padicValNat 2 2 + padicValNat 2 k := padicValNat.mul (by omega) (by omega)
    omega
  · have hq2 : 1 < q ^ 2 := Nat.one_lt_pow (by omega) hq
    have hd : l ∣ q ^ 2 - 1 := by
      have : q ^ 2 - 1 = (q - 1) * (q + 1) := by
        rcases q with _ | q
        · omega
        · simp; ring_nf; omega
      rw [this]; exact Dvd.dvd.mul_right hdiv _
    have hnd : ¬ l ∣ q ^ 2 := fun h => hlq (hl.out.dvd_of_dvd_pow h)
    have := padicValNat.pow_sub_pow hodd hq2 hd hnd (n := k) (by omega)
    rw [one_pow, ← pow_mul] at this
    omega

theorem not_dvd (l q c m k : ℕ) [hl : Fact l.Prime] (hdiv : ¬ l ∣ q → l ∣ q - 1)
    (hc : ¬ l ^ (c + 1) ∣ q ^ 2 - 1) (hk : 0 < k) (hkm : k ≤ m) : ¬ l ^ (c + m + 1) ∣ q ^ (2 * k) - 1 := by
  have hq : 1 < q := by
    by_contra h
    apply hc
    interval_cases q <;> simp
  intro hD
  by_cases hlq : l ∣ q
  · have h1 : l ∣ q ^ (2 * k) := Dvd.dvd.pow hlq (by omega)
    have h2 : l ∣ q ^ (2 * k) - 1 := (dvd_pow_self l (by omega : c + m + 1 ≠ 0)).trans hD
    have hpos : 1 ≤ q ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    have h3 : l ∣ q ^ (2 * k) - (q ^ (2 * k) - 1) := Nat.dvd_sub h1 h2
    rw [Nat.sub_sub_self hpos] at h3
    exact hl.out.one_lt.ne' (Nat.dvd_one.mp h3)
  · have hne1 : q ^ (2 * k) - 1 ≠ 0 := by
      have : 1 < q ^ (2 * k) := Nat.one_lt_pow (by omega) hq
      omega
    have hne2 : q ^ 2 - 1 ≠ 0 := by
      have : 1 < q ^ 2 := Nat.one_lt_pow (by omega) hq
      omega
    have hv1 := (padicValNat_dvd_iff_le hne1).mp hD
    have hv2 : ¬ c + 1 ≤ padicValNat l (q ^ 2 - 1) := fun h => hc ((padicValNat_dvd_iff_le hne2).mpr h)
    have hv3 := val_bound l q k hq hlq (hdiv hlq) hk
    have hv4 := padicVal_lt_self l k hk
    omega

end PadicValuationBound
end WeightedShifting
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace UniversalResultantMap
variable {R : Type} [CommRing R]
def hp (N : ℕ) (q : R) (t : ℕ → R) : R[X] :=
  ∑ j ∈ Finset.range (N + 1), monomial (N - j) ((-1) ^ j * q ^ (j * (j - 1) / 2) * t j)
def gN (N : ℕ) (q : R) (t : ℕ → R) : R :=
  (∏ i ∈ Finset.Icc 1 N, (q ^ i - 1)) * resultant (hp N q t) ((hp N q t).comp (C q * X)) N N
def sU (m : ℕ) (qU : Rˣ) (j : ℤ) (P Mn : ℕ → R) (i : ℕ) : R :=
  ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), if a + b = i then
    (qU : R) ^ (a * (m - b)) * ((((qU ^ (j * (a : ℤ))) : Rˣ) : R) * P a) * ((((qU ^ (-(j * (b : ℤ)))) : Rˣ) : R) * Mn b) else 0
def rs (m : ℕ) (qU : Rˣ) (j : ℤ) (P Mn : ℕ → R) : R :=
  resultant (hp m (qU : R) P) ((hp m (qU : R) Mn).comp (C (((qU ^ ((m : ℤ) + 2 * j)) : Rˣ) : R) * X)) m m
def fJ {d : ℕ} (m : ℕ) (cc : Fin d → Fin d) (lR : R) (qU : Rˣ) (P Mn : Fin d → ℕ → R) (j : ℤ) : R :=
  (lR * ∏ k, gN (2 * m) (qU : R) (sU m qU j (P k) (Mn (cc k)))) * ∏ k, rs m qU j (P k) (Mn (cc k))
def Phi {d : ℕ} (m : ℕ) (cc : Fin d → Fin d) (Js : Finset ℤ) (lR : R) (qU : Rˣ) (P Mn : Fin d → ℕ → R) : R :=
  ∏ j ∈ Js, (fJ m cc lR qU P Mn j * fJ m cc lR qU P Mn j)
variable {S : Type} [CommRing S] (f : R →+* S)
theorem unit_map (qU : Rˣ) (n : ℤ) : f ((qU ^ n : Rˣ) : R) = (((Units.map f.toMonoidHom qU) ^ n : Sˣ) : S) := by
  rw [← map_zpow]; rfl
theorem hp_map (N : ℕ) (q : R) (t : ℕ → R) : (hp N q t).map f = hp N (f q) (f ∘ t) := by
  simp [hp, Polynomial.map_sum, Polynomial.map_monomial]
theorem map_gN_eq_gN_comp (N : ℕ) (q : R) (t : ℕ → R) : f (gN N q t) = gN N (f q) (f ∘ t) := by
  have e2 : (C q * X).map f = C (f q) * X := by simp
  rw [gN, gN, map_mul, ← resultant_map_map, hp_map, Polynomial.map_comp, hp_map, e2, map_prod]
  simp
theorem map_sU_eq_sU_comp (m : ℕ) (qU : Rˣ) (j : ℤ) (P Mn : ℕ → R) (i : ℕ) :
    f (sU m qU j P Mn i) = sU m (Units.map f.toMonoidHom qU) j (f ∘ P) (f ∘ Mn) i := by
  simp only [sU, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [map_mul, map_pow, unit_map, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Function.comp_apply]
  · simp
theorem map_universalResultant (m : ℕ) (qU : Rˣ) (j : ℤ) (P Mn : ℕ → R) :
    f (rs m qU j P Mn) = rs m (Units.map f.toMonoidHom qU) j (f ∘ P) (f ∘ Mn) := by
  have e2 : (C ((((qU ^ ((m : ℤ) + 2 * j)) : Rˣ) : R)) * X).map f =
      C (((((Units.map f.toMonoidHom qU) ^ ((m : ℤ) + 2 * j)) : Sˣ) : S)) * X := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, unit_map]
  rw [rs, rs, ← resultant_map_map, hp_map, Polynomial.map_comp, hp_map, e2]
  rfl
theorem Phi_map {d : ℕ} (m : ℕ) (cc : Fin d → Fin d) (Js : Finset ℤ) (lR : R) (qU : Rˣ) (P Mn : Fin d → ℕ → R) :
    f (Phi m cc Js lR qU P Mn) = Phi m cc Js (f lR) (Units.map f.toMonoidHom qU) (fun k => f ∘ P k) (fun k => f ∘ Mn k) := by
  have h1 : ∀ j, f (fJ m cc lR qU P Mn j) = fJ m cc (f lR) (Units.map f.toMonoidHom qU) (fun k => f ∘ P k) (fun k => f ∘ Mn k) j := by
    intro j
    have hs : ∀ k, (f ∘ sU m qU j (P k) (Mn (cc k))) = sU m (Units.map f.toMonoidHom qU) j (f ∘ P k) (f ∘ Mn (cc k)) :=
      fun k => funext fun i => map_sU_eq_sU_comp f m qU j (P k) (Mn (cc k)) i
    simp only [fJ, map_mul, map_prod, map_gN_eq_gN_comp, map_universalResultant, hs]
    rfl
  simp only [Phi, map_prod, map_mul, h1]
end UniversalResultantMap
end WeightedShifting
end
end
section
open MvPolynomial
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IntegralResultantLift
variable (dL m : ℕ)
abbrev OptionIndexPolynomialRing : Type := MvPolynomial (Option (Fin dL × Fin m)) ℤ
variable {dL m}
def top (hm : 0 < m) (k : Fin dL) : OptionIndexPolynomialRing dL m := X (some (k, ⟨m - 1, by omega⟩))
def TopVariableSubmonoid (hm : 0 < m) : Submonoid (OptionIndexPolynomialRing dL m) := Submonoid.closure (insert (X none) (Set.range (top hm)))
abbrev TopVariableLocalization (hm : 0 < m) : Type := Localization (TopVariableSubmonoid (dL := dL) hm)
def PositiveHeckeValue {T : Type} [CommRing T] (v : Fin dL × Fin m → T) (k : Fin dL) (i : ℕ) : T :=
  if h0 : i = 0 then 1 else if h : i ≤ m then v (k, ⟨i - 1, by omega⟩) else 0
def NegativeHeckeValue {T : Type} [CommRing T] (v : Fin dL × Fin m → T) (k : Fin dL) (b : ℕ) : T :=
  if b = 0 then 1 else if b ≤ m then PositiveHeckeValue v k (m - b) * Ring.inverse (PositiveHeckeValue v k m) else 0
theorem map_ring_inverse {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {x : A} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  have e : f (u : A) = ((Units.map f.toMonoidHom u : Bˣ) : B) := rfl
  rw [e, Ring.inverse_unit]; rfl
theorem map_positiveHeckeValue {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (v : Fin dL × Fin m → T) (k : Fin dL) (i : ℕ) :
    f (PositiveHeckeValue v k i) = PositiveHeckeValue (f ∘ v) k i := by
  unfold PositiveHeckeValue; split_ifs <;> simp
theorem map_negativeHeckeValue {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (v : Fin dL × Fin m → T)
    (hv : ∀ k, IsUnit (PositiveHeckeValue v k m)) (k : Fin dL) (b : ℕ) : f (NegativeHeckeValue v k b) = NegativeHeckeValue (f ∘ v) k b := by
  unfold NegativeHeckeValue; split_ifs
  · simp
  · rw [map_mul, map_ring_inverse f (hv k), map_positiveHeckeValue, map_positiveHeckeValue]
  · simp
variable (hm : 0 < m)
def vU (z : Fin dL × Fin m) : TopVariableLocalization (dL := dL) hm := algebraMap (OptionIndexPolynomialRing dL m) _ (X (some z))
def localizationVariableUnit : (TopVariableLocalization (dL := dL) hm)ˣ :=
  (IsLocalization.map_units (M := TopVariableSubmonoid (dL := dL) hm) (TopVariableLocalization (dL := dL) hm) (⟨X none, Submonoid.subset_closure (Set.mem_insert _ _)⟩ : TopVariableSubmonoid (dL := dL) hm)).unit
theorem pg_top_eq_algebraMap (k : Fin dL) : PositiveHeckeValue (vU hm) k m = algebraMap (OptionIndexPolynomialRing dL m) _ (top hm k) := by
  unfold PositiveHeckeValue vU top; rw [dif_neg (by omega), dif_pos le_rfl]
theorem isUnit_pg_top (k : Fin dL) : IsUnit (PositiveHeckeValue (vU hm) k m) := by
  rw [pg_top_eq_algebraMap]
  exact IsLocalization.map_units (M := TopVariableSubmonoid (dL := dL) hm) (TopVariableLocalization (dL := dL) hm) (⟨top hm k, Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨k, rfl⟩)⟩ : TopVariableSubmonoid (dL := dL) hm)
def Φu (cc : Fin dL → Fin dL) (J : Finset ℤ) (l : ℕ) : TopVariableLocalization (dL := dL) hm :=
  UniversalResultantMap.Phi m cc J (l : TopVariableLocalization (dL := dL) hm) (localizationVariableUnit hm) (PositiveHeckeValue (vU hm)) (NegativeHeckeValue (vU hm))
theorem lift_Phi {T : Type} [CommRing T] (f : OptionIndexPolynomialRing dL m →+* T) (h0 : IsUnit (f (X none))) (h1 : ∀ k, IsUnit (f (top hm k)))
    (cc : Fin dL → Fin dL) (J : Finset ℤ) (l : ℕ) :
    ∃ (g : TopVariableLocalization (dL := dL) hm →+* T) (qT : Tˣ), (∀ x, g (algebraMap _ _ x) = f x) ∧ (qT : T) = f (X none) ∧ (∀ y ∈ TopVariableSubmonoid (dL := dL) hm, IsUnit (f y)) ∧
      g (Φu hm cc J l) = UniversalResultantMap.Phi m cc J (l : T) qT (PositiveHeckeValue fun z => f (X (some z))) (NegativeHeckeValue fun z => f (X (some z))) := by
  have hM : TopVariableSubmonoid (dL := dL) hm ≤ (IsUnit.submonoid T).comap f.toMonoidHom := by
    refine Submonoid.closure_le.2 (Set.insert_subset_iff.2 ⟨h0, Set.range_subset_iff.2 h1⟩)
  let g : TopVariableLocalization (dL := dL) hm →+* T := IsLocalization.lift (M := TopVariableSubmonoid (dL := dL) hm) (g := f) fun y => hM y.2
  have hg : ∀ x, g (algebraMap _ _ x) = f x := fun x => IsLocalization.lift_eq _ x
  refine ⟨g, Units.map g.toMonoidHom (localizationVariableUnit hm), hg, ?_, fun y hy => hM hy, ?_⟩
  · show g (algebraMap _ _ (X none)) = _
    exact hg _
  · have hv : g ∘ vU hm = fun z => f (X (some z)) := funext fun z => hg _
    rw [Φu, UniversalResultantMap.Phi_map, map_natCast]
    congr 1
    · funext k; funext i; exact (map_positiveHeckeValue g _ k i).trans (by rw [hv])
    · funext k; funext i; exact (map_negativeHeckeValue g _ (isUnit_pg_top hm) k i).trans (by rw [hv])
end IntegralResultantLift
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace ElementarySymmetricVieta
def es {ι K : Type} [Fintype ι] [CommRing K] (r : ι → K) (a : ℕ) : K :=
  ∑ T ∈ Finset.univ.powersetCard a, ∏ s ∈ T, r s

theorem tri_succ (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right]
  ring

theorem tri (x y : ℕ) : (x + y) * (x + y - 1) / 2 = x * (x - 1) / 2 + y * (y - 1) / 2 + x * y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← add_assoc, tri_succ, ih, tri_succ]
    ring

theorem esymm_family_const_mul {ι K : Type} [Fintype ι] [CommRing K] (c : K) (r : ι → K) (a : ℕ) :
    es (fun s => c * r s) a = c ^ a * es r a := by
  unfold es
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hT).2]

theorem esymm_family_zero {ι K : Type} [Fintype ι] [CommRing K] (r : ι → K) : es r 0 = 1 := by
  simp [es]

theorem es_card_eq_prod {ι K : Type} [Fintype ι] [CommRing K] (r : ι → K) :
    es r (Fintype.card ι) = ∏ s, r s := by
  rw [es, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton]

theorem esymm_family_card_sub {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (r : ι → K) (hr : ∀ s, r s ≠ 0) (b : ℕ)
    (hb : b ≤ Fintype.card ι) : es r (Fintype.card ι - b) = (∏ s, r s) * es (fun s => (r s)⁻¹) b := by
  unfold es
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun T => Tᶜ) (fun T => Tᶜ) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_powersetCard] at hT ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, hT.2]⟩
  · intro T hT
    simp only [Finset.mem_powersetCard] at hT ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, hT.2]; omega
  · intro T _; simp
  · intro T _; simp
  · intro T _
    rw [← Finset.prod_compl_mul_prod T r, Finset.prod_inv_distrib]
    have h0 : ∏ s ∈ T, r s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hr s
    field_simp

theorem vieta {ι K : Type} [Fintype ι] [CommRing K] (r : ι → K) :
    ∏ s, (X - C (r s)) = ∑ a ∈ Finset.range (Fintype.card ι + 1),
      monomial (Fintype.card ι - a) ((-1) ^ a * es r a) := by
  have h := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map r)
  rw [Multiset.map_map, Multiset.card_map] at h
  rw [Finset.prod_eq_multiset_prod, show (fun s => X - C (r s)) = (fun t => X - C t) ∘ r from rfl, h]
  simp only [Finset.card_val, Finset.card_univ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, Finset.esymm_map_val]
  simp [es]

end ElementarySymmetricVieta
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace EsymmExponentIdentity
open ElementarySymmetricVieta

theorem exp_id (c b : ℕ) (hb : 1 ≤ b) :
    b * (b - 1) / 2 + (c * (c - 1) / 2 + b * (b - 1) / 2 + c * b) = c * (c - 1) / 2 + (c + b - 1) * b := by
  have h2 : b * (b - 1) / 2 * 2 = b * (b - 1) := Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
  rw [show c + (d + 1) - 1 = c + d by omega]
  simp only [Nat.add_sub_cancel] at h2 ⊢
  nlinarith [h2]

theorem pow_mul_eq_es_inv {m : ℕ} {K : Type} [Field K] (q : K) (hq : q ≠ 0) (α : Fin m → K) (hα : ∀ s, α s ≠ 0)
    (P Mn : ℕ → K) (hP : ∀ a, a ≤ m → q ^ (a * (a - 1) / 2) * P a = es α a) (hM0 : Mn 0 = 1)
    (hM : ∀ b, 1 ≤ b → b ≤ m → Mn b = P (m - b) * (P m)⁻¹) :
    ∀ b, b ≤ m → q ^ (b * (b - 1) / 2) * Mn b = es (fun s => q ^ (m - 1) * (α s)⁻¹) b := by
  intro b hb
  rcases Nat.eq_zero_or_pos b with rfl | h1
  · simp [hM0, esymm_family_zero]
  rw [esymm_family_const_mul, hM b h1 hb]
  have hc : es α m = ∏ s, α s := by simpa using es_card_eq_prod α
  have hk := esymm_family_card_sub α hα b (by simpa using hb)
  simp only [Fintype.card_fin] at hk
  have e1 := hP (m - b) (Nat.sub_le _ _)
  have e2 := hP m le_rfl
  have h0 : ∏ s, α s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hα s
  obtain ⟨c, rfl⟩ : ∃ c, m = c + b := ⟨m - b, by omega⟩
  rw [Nat.add_sub_cancel] at e1 hk
  rw [Nat.add_sub_cancel]
  rw [tri] at e2
  have key : q ^ (b * (b - 1) / 2) * q ^ (c * (c - 1) / 2 + b * (b - 1) / 2 + c * b) =
      q ^ (c * (c - 1) / 2) * (q ^ (c + b - 1)) ^ b := by
    rw [← pow_add, ← pow_mul, ← pow_add, exp_id c b h1]
  have hPc : P c = es α c * (q ^ (c * (c - 1) / 2))⁻¹ := by
    rw [← e1]; field_simp
  have hPm : P (c + b) = es α (c + b) * (q ^ (c * (c - 1) / 2 + b * (b - 1) / 2 + c * b))⁻¹ := by
    rw [← e2]; field_simp
  rw [hPc, hPm, hk, hc]
  generalize es (fun s => (α s)⁻¹) b = E
  field_simp
  linear_combination E * key

end EsymmExponentIdentity
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace ResultantProductNonzero
open ElementarySymmetricVieta

theorem hp_eq {ι K : Type} [Fintype ι] [CommRing K] (q : K) (t : ℕ → K) (r : ι → K)
    (h : ∀ i, i ≤ Fintype.card ι → q ^ (i * (i - 1) / 2) * t i = es r i) :
    UniversalResultantMap.hp (Fintype.card ι) q t = ∏ s, (X - C (r s)) := by
  rw [vieta, UniversalResultantMap.hp]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [mul_assoc, h a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]

theorem natDegree_prod_X_sub_C_eq_card {ι K : Type} [Fintype ι] [CommRing K] [Nontrivial K] (r : ι → K) :
    (∏ s, (X - C (r s))).natDegree = Fintype.card ι := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

theorem res_prod {ι K : Type} [Fintype ι] [Field K] (r : ι → K) (G : K[X])
    (hG : G.natDegree ≤ Fintype.card ι) :
    resultant (∏ s, (X - C (r s))) G (Fintype.card ι) (Fintype.card ι) = ∏ s, G.eval (r s) := by
  have h1 := resultant_prod_left Finset.univ (fun s => X - C (r s)) G (Fintype.card ι) (by simp) hG
  rw [natDegree_prod_X_sub_C_eq_card] at h1
  rw [h1]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left (hg := hG)]

theorem res_ne {ι K : Type} [Fintype ι] [Field K] (r r' : ι → K) (c : K) (h : ∀ x y, c * r x ≠ r' y) :
    resultant (∏ s, (X - C (r s))) ((∏ s, (X - C (r' s))).comp (C c * X)) (Fintype.card ι) (Fintype.card ι) ≠ 0 := by
  have hd : ((∏ s, (X - C (r' s))).comp (C c * X)).natDegree ≤ Fintype.card ι := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_prod_X_sub_C_eq_card]
    have : (C c * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    calc Fintype.card ι * (C c * X).natDegree ≤ Fintype.card ι * 1 := Nat.mul_le_mul_left _ this
      _ = Fintype.card ι := mul_one _
  rw [res_prod _ _ hd]
  refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
  rw [eval_comp, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun y _ => ?_
  simp only [eval_sub, eval_X, eval_C, eval_mul]
  exact sub_ne_zero.mpr (h x y)

end ResultantProductNonzero
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace SatakeHeckePolynomial
open ElementarySymmetricVieta

theorem universalSatakeUnitary_eq_sum {K : Type} [Field K] (m : ℕ) (qU : Kˣ) (j : ℤ) (P Mn : ℕ → K) (i : ℕ) :
    UniversalResultantMap.sU m qU j P Mn i = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), if a + b = i then
      (qU : K) ^ (a * (m - b)) * (((qU : K) ^ j) ^ a * P a) * ((((qU : K) ^ j) ^ b)⁻¹ * Mn b) else 0 := by
  simp only [UniversalResultantMap.sU, zpow_neg, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val]

theorem term {m : ℕ} {K : Type} [Field K] (q u : K) (α γ : Fin m → K) (P Mn : ℕ → K) (a b : ℕ) (hb : b ≤ m)
    (hPa : q ^ (a * (a - 1) / 2) * P a = es α a) (hMb : q ^ (b * (b - 1) / 2) * Mn b = es γ b) :
    q ^ ((a + b) * (a + b - 1) / 2) * (q ^ (a * (m - b)) * (u ^ a * P a) * ((u ^ b)⁻¹ * Mn b)) =
      es (fun s => q ^ m * u * α s) a * es (fun s => u⁻¹ * γ s) b := by
  rw [esymm_family_const_mul, esymm_family_const_mul, ← hPa, ← hMb, tri]
  obtain ⟨c, rfl⟩ : ∃ c, m = b + c := ⟨m - b, by omega⟩
  rw [Nat.add_sub_cancel_left]
  ring

theorem hp2 {m : ℕ} {K : Type} [Field K] (qU : Kˣ) (j : ℤ) (α γ : Fin m → K) (P Mn : ℕ → K)
    (hP : ∀ a, a ≤ m → (qU : K) ^ (a * (a - 1) / 2) * P a = es α a)
    (hM : ∀ b, b ≤ m → (qU : K) ^ (b * (b - 1) / 2) * Mn b = es γ b) :
    UniversalResultantMap.hp (2 * m) (qU : K) (UniversalResultantMap.sU m qU j P Mn) =
      (∏ s, (X - C ((qU : K) ^ m * (qU : K) ^ j * α s))) * ∏ s, (X - C (((qU : K) ^ j)⁻¹ * γ s)) := by
  rw [vieta (fun s => (qU : K) ^ m * (qU : K) ^ j * α s), vieta (fun s => ((qU : K) ^ j)⁻¹ * γ s),
    Fintype.card_fin, Finset.sum_mul_sum, UniversalResultantMap.hp]
  have step : ∀ i, monomial (2 * m - i) ((-1) ^ i * (qU : K) ^ (i * (i - 1) / 2) * UniversalResultantMap.sU m qU j P Mn i) =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), if a + b = i then
        monomial (2 * m - (a + b)) ((-1) ^ (a + b) *
          (es (fun s => (qU : K) ^ m * (qU : K) ^ j * α s) a * es (fun s => ((qU : K) ^ j)⁻¹ * γ s) b)) else 0 := by
    intro i
    rw [universalSatakeUnitary_eq_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    split_ifs with h
    · subst h
      have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb' : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [mul_assoc, term _ _ α γ P Mn a b hb' (hP a ha') (hM b hb')]
    · simp
  rw [Finset.sum_congr rfl fun i _ => step i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_ite_eq, if_pos (by simp only [Finset.mem_range] at ha hb ⊢; omega), monomial_mul_monomial]
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  rw [show m - a + (m - b) = 2 * m - (a + b) by omega, pow_add]
  ring_nf

end SatakeHeckePolynomial
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace GenericResultantNonzero
open ElementarySymmetricVieta

theorem z0 {K : Type} [Field K] (q : K) (j : ℤ) : q ^ (-2 * j) = ((q ^ j) ^ 2)⁻¹ := by
  rw [← zpow_natCast (q ^ j) 2, ← zpow_mul, ← zpow_neg]; congr 1; push_cast; ring

theorem z1 {K : Type} [Field K] (q : K) (hq : q ≠ 0) (j : ℤ) : q ^ (-2 * j - 1) = ((q ^ j) ^ 2 * q)⁻¹ := by
  rw [← zpow_natCast (q ^ j) 2, ← zpow_mul, ← zpow_add_one₀ hq, ← zpow_neg]; congr 1; push_cast; ring

theorem z2 {K : Type} [Field K] (q : K) (hq : q ≠ 0) (j : ℤ) : q ^ (-2 * j - 2) = ((q ^ j) ^ 2 * q ^ 2)⁻¹ := by
  rw [← zpow_natCast (q ^ j) 2, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq, ← zpow_neg]; congr 1; push_cast; ring

theorem zc {K : Type} [Field K] (q : K) (hq : q ≠ 0) (m : ℕ) (hm : 0 < m) (j : ℤ) :
    q ^ ((m : ℤ) + 2 * j) = q * q ^ (m - 1) * (q ^ j) ^ 2 := by
  rw [zpow_add₀ hq, zpow_natCast, ← pow_succ', show m - 1 + 1 = m by omega]
  congr 1
  rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring

theorem qm {K : Type} [Field K] (q : K) (m : ℕ) (hm : 0 < m) : q ^ m = q * q ^ (m - 1) := by
  rw [← pow_succ', show m - 1 + 1 = m by omega]

theorem universalGenericElement_ne_zero {m : ℕ} {K : Type} [Field K] (hm : 0 < m) (qU : Kˣ) (j : ℤ) (α α' : Fin m → K) (P Mn : ℕ → K)
    (hα : ∀ s, α s ≠ 0) (hα' : ∀ s, α' s ≠ 0) (hqi : ∀ i, 1 ≤ i → i ≤ 2 * m → (qU : K) ^ i ≠ 1)
    (hP : ∀ a, a ≤ m → (qU : K) ^ (a * (a - 1) / 2) * P a = es α a)
    (hM : ∀ b, b ≤ m → (qU : K) ^ (b * (b - 1) / 2) * Mn b = es (fun s => (qU : K) ^ (m - 1) * (α' s)⁻¹) b)
    (h1 : ∀ s s', α s ≠ qU * α s') (h1' : ∀ s s', α' s ≠ qU * α' s')
    (h0 : ∀ s s', α s * α' s' ≠ (qU : K) ^ (-2 * j)) (h2 : ∀ s s', α s * α' s' ≠ (qU : K) ^ (-2 * j - 2)) :
    UniversalResultantMap.gN (2 * m) (qU : K) (UniversalResultantMap.sU m qU j P Mn) ≠ 0 := by
  have hq : (qU : K) ≠ 0 := qU.ne_zero
  have hu : (qU : K) ^ j ≠ 0 := zpow_ne_zero _ hq
  have he : (qU : K) ^ (m - 1) ≠ 0 := pow_ne_zero _ hq
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by simp [two_mul]
  have hres := ResultantProductNonzero.res_ne
    (Sum.elim (fun s => (qU : K) ^ m * (qU : K) ^ j * α s) (fun s => ((qU : K) ^ j)⁻¹ * ((qU : K) ^ (m - 1) * (α' s)⁻¹)))
    (Sum.elim (fun s => (qU : K) ^ m * (qU : K) ^ j * α s) (fun s => ((qU : K) ^ j)⁻¹ * ((qU : K) ^ (m - 1) * (α' s)⁻¹)))
    (qU : K) ?_
  · rw [Fintype.prod_sum_type, hcard] at hres
    simp only [Sum.elim_inl, Sum.elim_inr] at hres
    unfold UniversalResultantMap.gN
    rw [SatakeHeckePolynomial.hp2 qU j α _ P Mn hP hM]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr ?_) hres
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    exact hqi i hi1 hi2
  intro x y
  rcases x with s | s <;> rcases y with t | t <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> intro h <;>
    (try rw [qm _ m hm] at h) <;> have := hα s <;> have := hα t <;> have := hα' s <;> have := hα' t
  · apply h1 t s
    linear_combination (norm := (field_simp; ring)) (-((qU : K) * (qU : K) ^ (m - 1) * (qU : K) ^ j)⁻¹) * h
  · apply h2 s t
    rw [z2 _ hq]
    linear_combination (norm := (field_simp; ring))
      (α' t * ((qU : K) ^ (m - 1) * (qU : K) ^ j * (qU : K) ^ 2)⁻¹) * h
  · apply h0 t s
    rw [z0]
    linear_combination (norm := (field_simp; ring))
      (-(α' s) * ((qU : K) ^ j * (qU : K) * (qU : K) ^ (m - 1))⁻¹) * h
  · apply h1' s t
    linear_combination (norm := (field_simp; ring))
      (-((qU : K) ^ j * α' s * α' t) * ((qU : K) ^ (m - 1))⁻¹) * h

theorem universalResultant_ne_zero₂ {m : ℕ} {K : Type} [Field K] (hm : 0 < m) (qU : Kˣ) (j : ℤ) (α α' : Fin m → K) (P Mn : ℕ → K)
    (hα : ∀ s, α s ≠ 0) (hα' : ∀ s, α' s ≠ 0)
    (hP : ∀ a, a ≤ m → (qU : K) ^ (a * (a - 1) / 2) * P a = es α a)
    (hM : ∀ b, b ≤ m → (qU : K) ^ (b * (b - 1) / 2) * Mn b = es (fun s => (qU : K) ^ (m - 1) * (α' s)⁻¹) b)
    (h1 : ∀ s s', α s * α' s' ≠ (qU : K) ^ (-2 * j - 1)) :
    UniversalResultantMap.rs m qU j P Mn ≠ 0 := by
  have hq : (qU : K) ≠ 0 := qU.ne_zero
  have hu : (qU : K) ^ j ≠ 0 := zpow_ne_zero _ hq
  have he : (qU : K) ^ (m - 1) ≠ 0 := pow_ne_zero _ hq
  have hpP := ResultantProductNonzero.hp_eq (ι := Fin m) (qU : K) P α (fun i hi => hP i (by simpa using hi))
  have hpM := ResultantProductNonzero.hp_eq (ι := Fin m) (qU : K) Mn (fun s => (qU : K) ^ (m - 1) * (α' s)⁻¹)
    (fun i hi => hM i (by simpa using hi))
  rw [Fintype.card_fin] at hpP hpM
  have hres := ResultantProductNonzero.res_ne α (fun s => (qU : K) ^ (m - 1) * (α' s)⁻¹)
    ((qU : K) * (qU : K) ^ (m - 1) * ((qU : K) ^ j) ^ 2) ?_
  · rw [Fintype.card_fin] at hres
    unfold UniversalResultantMap.rs
    rw [hpP, hpM, Units.val_zpow_eq_zpow_val, zc _ hq m hm]
    exact hres
  intro s t h
  have := hα s
  have := hα' t
  apply h1 s t
  rw [z1 _ hq]
  linear_combination (norm := (field_simp; ring))
    (α' t * ((qU : K) ^ (m - 1) * ((qU : K) ^ j) ^ 2 * (qU : K))⁻¹) * h

end GenericResultantNonzero
end WeightedShifting
end
end
