import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.TaylorTraceConstruction
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
noncomputable section
namespace IntegralDuality
namespace UltrafilterClassHom
open WeightedShifting

def clsHom (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] : (ℕ → Ol p) →+* UltraproductAlgebraicClosure p U :=
  (algebraMap (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) (UltraproductAlgebraicClosure p U)).comp
    ((algebraMap ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U) (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U))).comp (Ideal.Quotient.mk (ultrafilterNullIdeal p U)))

theorem clsHom_apply (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (f : ℕ → Ol p) :
    clsHom p U f = ultraproductClass U f := rfl

theorem cls_zero_iff (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (f : ℕ → Ol p) :
    ultraproductClass U f = 0 ↔ f ∈ ultrafilterNullIdeal p U := by
  unfold ultraproductClass
  rw [map_eq_zero_iff _ (algebraMap (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) (UltraproductAlgebraicClosure p U)).injective,
    IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

end UltrafilterClassHom

open WeightedShifting UltrafilterClassHom in
theorem losUniformVanishing_of_ultraO (h : WeightedShifting.UltraO) : WeightedShifting.LosUniformVanishing := by
  intro p _ U _ hU
  obtain ⟨hS, -, hZ⟩ := h p U hU
  have hnull : ∀ f : ℕ → Ol p, ultraproductClass U f = 0 ↔ f ∈ ultrafilterNullSequences p U := by
    intro f
    rw [cls_zero_iff, ← hS]
    rfl
  refine ⟨⟨clsHom p U, clsHom_apply p U⟩, hnull, ?_, ?_⟩
  · refine charZero_of_inj_zero fun n hn => ?_
    have h1 : ultraproductClass U (fun _ => ((n : ℤ) : Ol p)) = 0 := by
      rw [← clsHom_apply]
      have : (fun _ : ℕ => ((n : ℤ) : Ol p)) = ((n : ℕ) : ℕ → Ol p) := by
        funext k; simp
      rw [this, map_natCast]
      exact hn
    rw [cls_zero_iff] at h1
    exact_mod_cast hZ n h1
  · intro X f hX hγ K
    by_contra hK
    rw [← Ultrafilter.eventually_not] at hK
    have hc : ∀ n, ∃ x : X n, ¬ (∀ x, ‖((f n x : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K) →
        ¬ ‖((f n x : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
      intro n
      by_cases hn : ∀ x, ‖((f n x : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K
      · exact ⟨Classical.choice (hX n), fun h' => absurd hn h'⟩
      · obtain ⟨x, hx⟩ := not_forall.mp hn
        exact ⟨x, fun _ => hx⟩
    choose γ hγ' using hc
    have h0 := (hnull _).1 (hγ γ) K
    obtain ⟨n, h1, h2⟩ := (h0.and hK).exists
    exact hγ' n h2 h1

end IntegralDuality
end
end
section
open Matrix
noncomputable section
namespace IntegralDuality
namespace TraceGramReproducing

variable {K Γ : Type} [Field K] [Group Γ]

theorem card_le_of_det {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (P : Matrix ι κ K) (Q : Matrix κ ι K)
    (h : (P * Q).det ≠ 0) : Fintype.card ι ≤ Fintype.card κ := by
  have hu : IsUnit (P * Q) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  rw [← Matrix.rank_of_isUnit _ hu]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

def lft {ι : Type} {a : ℕ} (A : Γ →* Matrix (Fin a) (Fin a) K) (w : ι → Γ) : Matrix ι (Fin a × Fin a) K :=
  Matrix.of fun l ij => A (w l) ij.1 ij.2

def rgt {ι : Type} {a : ℕ} (A : Γ →* Matrix (Fin a) (Fin a) K) (w : ι → Γ) : Matrix (Fin a × Fin a) ι K :=
  Matrix.of fun ij k => A (w k) ij.2 ij.1

theorem lft_mul_rgt_eq_trace_matrix {ι ι' : Type} {a : ℕ} (A : Γ →* Matrix (Fin a) (Fin a) K) (v : ι → Γ) (u : ι' → Γ) :
    lft A v * rgt A u = Matrix.of fun l k => (A (v l * u k)).trace := by
  ext l k
  simp [lft, rgt, Matrix.mul_apply, Matrix.trace, Fintype.sum_prod_type]

theorem gram_sum {ι ι' : Type} {a b : ℕ} (A : Γ →* Matrix (Fin a) (Fin a) K) (B : Γ →* Matrix (Fin b) (Fin b) K)
    (v : ι → Γ) (u : ι' → Γ) :
    Matrix.fromCols (lft A v) (lft B v) * Matrix.fromRows (rgt A u) (rgt B u) =
      Matrix.of fun l k => (A (v l * u k)).trace + (B (v l * u k)).trace := by
  rw [Matrix.fromCols_mul_fromRows, lft_mul_rgt_eq_trace_matrix, lft_mul_rgt_eq_trace_matrix]
  ext l k
  simp

theorem trace_reproducing_formula {m : ℕ} (u v : Fin m × Fin m → Γ) (A : Γ →* Matrix (Fin m) (Fin m) K)
    (hG : (Matrix.of fun l k => (A (v l * u k)).trace).det ≠ 0) (x : Γ) :
    (A x).trace = ∑ k, ∑ l, (A (x * u k)).trace * (Matrix.of fun l k => (A (v l * u k)).trace)⁻¹ k l *
      (A (v l)).trace := by
  rw [← lft_mul_rgt_eq_trace_matrix A v u] at hG ⊢
  set L := lft A v
  set R := rgt A u
  rw [Matrix.det_mul] at hG
  have hL : IsUnit L.det := isUnit_iff_ne_zero.2 (left_ne_zero_of_mul hG)
  have hR : IsUnit R.det := isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hG)
  let w : Fin m × Fin m → K := fun ij => A x ij.1 ij.2
  let e : Fin m × Fin m → K := fun ij => if ij.1 = ij.2 then 1 else 0
  have f1 : ∀ k, (A (x * u k)).trace = (w ᵥ* R) k := by
    intro k
    simp [w, R, rgt, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.trace, Fintype.sum_prod_type]
  have f2 : ∀ l, (A (v l)).trace = (L *ᵥ e) l := by
    intro l
    simp [e, L, lft, Matrix.mulVec, dotProduct, Matrix.trace, Fintype.sum_prod_type]
  have f3 : (A x).trace = w ⬝ᵥ e := by
    simp [w, e, dotProduct, Matrix.trace, Fintype.sum_prod_type]
  have hsum : ∑ k, ∑ l, (A (x * u k)).trace * (L * R)⁻¹ k l * (A (v l)).trace =
      (w ᵥ* R) ⬝ᵥ ((L * R)⁻¹ *ᵥ (L *ᵥ e)) := by
    simp only [f1, f2, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum, f3, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ L⁻¹,
    Matrix.nonsing_inv_mul _ hL, Matrix.one_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hR, Matrix.one_mulVec]

end TraceGramReproducing

open TraceGramReproducing in
theorem gramDim : WeightedShifting.GramDim := by
  intro K Γ _ _ m u v
  refine ⟨?_, ?_, fun A hG x => trace_reproducing_formula u v A hG x, ?_⟩
  · intro a b A B hG
    rw [← gram_sum A B v u] at hG
    have := card_le_of_det _ _ hG
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    simpa [sq] using this
  · intro a A hG
    rw [← lft_mul_rgt_eq_trace_matrix A v u] at hG
    have := card_le_of_det _ _ hG
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    exact Nat.mul_self_le_mul_self_iff.mp this
  · intro A x y
    by_contra hG
    rw [← lft_mul_rgt_eq_trace_matrix A x y] at hG
    have := card_le_of_det _ _ hG
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    rw [sq] at this
    omega

end IntegralDuality
end
end
section
namespace IntegralDuality

theorem losUniformVanishing_holds : WeightedShifting.LosUniformVanishing := losUniformVanishing_of_ultraO WeightedShifting.ultraO_holds

end IntegralDuality

end
