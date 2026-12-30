import Gln.GaussianModel.SteinbergRankThree.Picard.ClassTypes
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.LinearAnalysis

namespace SteinbergRankThree.Picard
open Descent Hodge Minors MeasureTheory Finset

variable [Datum] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {v : 𝔾 → 𝓗} {S : Smoothing} {A : Base 𝔾}

variable (A) in
def HasCycles : Prop := ∀ (r) (y z : Fin r → A.SurfaceClass), 0 < r → (∀ i, A.IsTrue (y i) ∧ A.IsTrue (z i)) →
  ∃ c ≠ 0, ∃ χ, IsCycle χ ∧ HasNumbers χ fun i j u => c * (y i ⬝ A.act (G.toGt u) (z j))

theorem Smoothing.IsEigen.isEigenfunction (e : S.IsEigen v) {y} (t : A.IsTrue y) (h : A.OfType v y) (c : ℝ) (z) :
    IsEigenfunction S.ψ S.value fun u => c * (y ⬝ A.act (G.toGt u) z) := by
  obtain ⟨T, k, -⟩ := Representation.exists_extension h
  have move (g : 𝔾) (z) : y ⬝ A.act g z = z ⬝ T (v g⁻¹) := by rw [k, ← A.dot_act g z, ← A.act_mul, inv_mul_cancel, A.act_one, dot_comm]
  have cont : Continuous fun u : G => v (G.toGt u) := e.continuous.comp G.isOpenEmbedding_toGt.continuous
  refine ⟨?_, ?_, fun u => ?_⟩
  · simp only [move]; exact continuous_const.mul (continuous_const.hodgeDot (T.continuous.comp (cont.comp continuous_inv)))
  · obtain ⟨C, -, l⟩ := A.v.tower.timelike_H.exists_norm_le
    refine ⟨|c| * (‖z‖ * √(C * -(y ⬝ y))), fun u => ?_⟩
    grw [move, abs_mul, abs_dot_le, k]
    gcongr
    exact Real.le_sqrt_of_sq_le ((l _).trans_eq (by erw [(t.act _).prim, A.dot_act]; simp))
  let f := c • form (A.act (G.toGt u) z) ∘L T
  have value (w : G) : c * (y ⬝ A.act (G.toGt (u * w⁻¹)) z) = f (v (G.toGt w)) := by
    erw [map_mul, A.act_mul, move, map_inv, inv_inv]; rfl
  have := f.integral_comp_comm (μ := volume) ((S.continuous.smul cont).integrable_of_hasCompactSupport S.compact.smul_right)
  erw [e.eq, map_smul, ← value 1] at this
  rw [← integral_inv_eq_self]; simpa only [S.symm, value, Pi.smul_apply', map_smul, smul_eq_mul, inv_one, mul_one] using this

theorem exists_dual {r : ℕ} {V : Submodule ℝ A.SurfaceClass} (t : ∀ y ∈ V, A.IsTrue y) (l : r ≤ Module.rank ℝ V) :
    ∃ y z : Fin r → V, ∀ i j, (y i).1 ⬝ (z j).1 = if j = i then 1 else 0 := by
  obtain ⟨y, ind⟩ := Module.le_rank_iff.1 l
  let f := V.subtype ∘ₗ Fintype.linearCombination ℝ y
  let B : LinearMap.BilinForm ℝ (Fin r → ℝ) := (form (E := A.SurfaceClass)).toLinearMap₁₂.compl₁₂ f f
  obtain ⟨C, -, l⟩ := A.v.tower.timelike_H.exists_norm_le
  have zero (x) (e : f x ⬝ f x = 0) : x = 0 := (map_eq_zero_iff f (V.subtype_injective.comp ind.fintypeLinearCombination_injective)).1 <| by
    have := l (f x); erw [e, (t (f x) (SetLike.coe_mem _)).prim] at this; simpa using this
  have n : B.Nondegenerate := ⟨fun x h => zero x (h x), fun x h => zero x (h x)⟩
  exact ⟨fun i => Fintype.linearCombination ℝ y (B.dualBasis n (Pi.basisFun ..) i), fun i => Fintype.linearCombination ℝ y (Pi.basisFun ℝ _ i),
    B.apply_dualBasis_left n _⟩

theorem Smoothing.IsEigen.exists_bound (e : S.IsEigen v) : ∃ r : ℕ, ∀ A : Base 𝔾, HasCycles A → Module.rank ℝ ↥(A.trueClasses ⊓ A.ofType v) ≤ r := by
  obtain ⟨r, pos, c, n, h⟩ := exists_relation S.continuous S.compact S.symm S.ne_zero
  obtain ⟨π, n⟩ := Function.ne_iff.1 n
  refine ⟨r, fun A cycles => le_of_not_ge fun l => ?_⟩
  obtain ⟨y, z, d⟩ := exists_dual (V := A.trueClasses ⊓ A.ofType v) (fun _ m => m.1) l
  obtain ⟨t, p, χ, a, b⟩ := cycles r (y ·) (z <| π.symm ·) pos fun _ => ⟨(y _).2.1, (z _).2.1⟩
  have := h χ _ a b fun i _ => e.isEigenfunction (y i).2.1 (y i).2.2 ..
  have one (z) : A.act (G.toGt 1) z = z := A.act_one z
  simp only [one, d, prod_mul_distrib, Fintype.prod_boole, π.symm_apply_eq, ← Equiv.ext_iff] at this
  exact n (by simpa [p] using this)

end SteinbergRankThree.Picard
