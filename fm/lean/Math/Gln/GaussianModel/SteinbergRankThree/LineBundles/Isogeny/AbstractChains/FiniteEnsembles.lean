import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.Mixing
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Filter Topology Cls Chains Function
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {S : Chains ι}

omit [Fintype ι] in
theorem Ensemble.dense (e : κ ↪ ι) :
    DenseRange fun x : {d : ℕ // 0 < d} × {R : Matrix ι κ ℤ // Injective R.mulVec} => (x.1 : ℝ)⁻¹ • x.2.1.map ((↑) : ℤ → ℝ) := by
  classical
  refine .of_closure (Dense.mono (s₁ := {R : Matrix ι κ ℝ | (R.submatrix e id).det ≠ 0}) (fun R h => ?_) fun R => ?_)
  · let Z (d : ℕ) : Matrix ι κ ℤ := R.map fun x => ⌊x * d⌋
    have T : Tendsto (fun d : ℕ => (d : ℝ)⁻¹ • (Z d).map ((↑) : ℤ → ℝ)) atTop (𝓝 R) := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_sub_nhds_zero_iff.1
        (squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun d p => ?_) tendsto_inv_atTop_nhds_zero_nat)
      rw [show ((d : ℝ)⁻¹ • (Z d).map ((↑) : ℤ → ℝ)) i j - R i j = -((d : ℝ)⁻¹ * Int.fract (R i j * d)) by
        rw [Int.fract]; simp only [Z, Matrix.smul_apply, map_apply, smul_eq_mul]; field_simp; ring]
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le
    refine mem_closure_of_tendsto T ?_
    filter_upwards [eventually_gt_atTop 0, (((continuous_id.matrix_submatrix e id).matrix_det.tendsto R).comp T).eventually_ne h] with d p n
    have n : ((Z d).submatrix e id).det ≠ 0 := fun z => n <| by
      show ((d : ℝ)⁻¹ • ((Z d).submatrix e id).map ((↑) : ℤ → ℝ)).det = 0
      rw [det_smul, ← Int.cast_det, z]; simp
    exact ⟨(⟨d, p⟩, ⟨Z d, fun u v k => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero n (by
      rw [mulVec_sub, sub_eq_zero]; exact funext fun i => congrFun k (e i)))⟩), rfl⟩
  refine mem_closure_of_tendsto (f := fun t : ℝ => t • (1 : Matrix ι ι ℝ).submatrix id e + R) (b := 𝓝[≠] 0)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [nhdsNE_le_cofinite _ (Polynomial.finite_setOfPred_isRoot (-R.submatrix e id).charpoly_monic.ne_zero).compl_mem_cofinite] with t n z
  refine n ((eval_charpoly ..).trans (.trans (congrArg det ?_) z))
  ext i j; simp [one_apply, diagonal_apply]

def Ensemble.state (E : Ensemble S κ) : State S κ := E.law.toMean (fun x => (x.1, (E.d : ℝ)⁻¹ • x.2.map (↑))) S.one_le_size

theorem State.exists_ensemble (μ : State S κ) (e : κ ↪ ι) {J : Type} (s : Finset J) {φ : J → S.Chain × Matrix ι κ ℝ → ℝ}
    (h : ∀ j, Tame S.size (φ j) ∧ ∀ c, Continuous fun R => φ j (c, R)) {ε : ℝ} (p : 0 < ε) :
    ∃ E : Ensemble S κ, ∀ j ∈ s, ‖E.state.val (φ j) - μ.val (φ j)‖ ≤ ε := by
  classical
  obtain ⟨P, k⟩ := μ.exists_law (φ := fun j : s => φ j) (fun j => (h j).1)
    (fun x : S.Chain × {d : ℕ // 0 < d} × {R : Matrix ι κ ℤ // Injective R.mulVec} => (x.1, (x.2.1 : ℝ)⁻¹ • x.2.2.1.map (↑)))
    (fun x => map_mem_closure (f := fun R (j : s) => φ j (x.1, R)) (continuous_pi fun j => (h j).2 x.1) (Ensemble.dense e x.2)
      (Set.forall_mem_range.2 fun y => ⟨(x.1, y), rfl⟩)) p
  let d i : ℕ := ∏ j ∈ {i}ᶜ, (P.val j).2.1
  have n i : 0 < d i := Finset.prod_pos fun j _ => (P.val j).2.1.2
  refine ⟨⟨⟨P.Ω, P.w, fun i => ((P.val i).1, (d i : ℤ) • (P.val i).2.2.1), P.nonneg, P.total⟩, ∏ j, (P.val j).2.1,
    Finset.prod_pos fun j _ => (P.val j).2.1.2, fun i u v k => (P.val i).2.2.2 ?_⟩, fun j m => le_trans (le_of_eq ?_) (k ⟨j, m⟩).le⟩
  · simp only [smul_mulVec] at k
    exact smul_right_injective _ (Nat.cast_ne_zero.2 (n i).ne') k
  rw [dist_eq_norm]
  congr 2
  refine Finset.sum_congr rfl fun i _ => congrArg (fun R => P.w i * φ j ((P.val i).1, R)) ?_
  have := n i
  ext a b
  simp only [show ∏ j, ((P.val j).2.1 : ℕ) = _ * d i from Fintype.prod_eq_mul_prod_compl i _, Matrix.smul_apply, map_apply, smul_eq_mul]
  push_cast
  field_simp
