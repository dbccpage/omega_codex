import Gln.GaussianModel.Ramanujan.Automorphic.Generic.EdgeRelation
import Gln.GaussianModel.Ramanujan.Automorphic.Generic.WhittakerCoefficient
import Gln.GaussianModel.Ramanujan.Automorphic.FundamentalDomain

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Lat Automorphic.Tate
open scoped Classical
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {φ W : GA n E → ℂ} {α : Fin n → ℂ}

theorem exists_away (v : Place E) (g : GA n E) : ∃ x h, comp v x = 1 ∧ x * matrixAt v h = g := ⟨g * (matrixAt v (comp v g))⁻¹, comp v g, by simp⟩

theorem exists_latFun_ne (u : IsUnramified v φ) (ne : φ ≠ 0) : ∃ g A, comp v g = 1 ∧ latFun v φ A g ≠ 0 := by
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨g, h, e, rfl⟩ := exists_away v g
  exact ⟨g, _, e, (latFun_smul_std u h g).trans_ne ne⟩

theorem edgeVector_apply (a A B g) : edgeVector (latFun v φ) a A B g = ∑ x ∈ (Finset.range n).sigma fun j => {C ∈ up j B | C.scale 1 ≤ A},
    edgeCoeff (residues (v.adicCompletionIntegers E)) n a x.1 * φ (g * matrixAt v x.2.rep) := by
  simp only [edgeVector, edgeSum, Finset.sum_sigma, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, latFun]

theorem edge_relation (c : IsCuspForm φ) (u : IsUnramified v φ) (h : IsEigen α (latFun v φ)) {i k} (ne : α i ≠ 0)
    (e : α k = residues (v.adicCompletionIntegers E) * α i) {A B} (m : B ∈ up 1 A) (g) : edgeVector (latFun v φ) (α i) A B g = 0 := by
  obtain ⟨g, x, away, rfl⟩ := exists_away v g
  obtain ⟨D⟩ : Nonempty (Domain n E) := inferInstance
  obtain ⟨C, b⟩ := c.bounded
  let f (A : LatAt n v) : BoundedContinuousFunction D.set ℂ := .ofNormedAddCommGroup (D.form v φ g A)
    (c.continuous.comp (((Matrix.SpecialLinearGroup.continuous_toGL.comp continuous_subtype_val).mul_const g).mul_const _)) C fun _ => b _
  have hf (A ω) : f A ω = latFun v φ A (ω.1.toGL * g) := rfl
  have eigen : IsEigen α f := fun j A => by ext ω; simpa [hf] using congrFun (h j A) (ω.1.toGL * g)
  let l := (BoundedContinuousFunction.toLp (E := ℂ) 2 D.measure ℂ).toLinearMap
  have zero : l (edgeVector f (α i) (x • A) (x • B)) = 0 := by
    refine .trans (by simp only [edgeVector, edgeSum, map_sum, map_smul])
      (edgeVector_eq_zero (eigen.map l) (fun γ A B => ?_) ne e ((smul_mem_up (g := x)).2 m))
    simp only [l, ContinuousLinearMap.coe_coe, BoundedContinuousFunction.inner_toLp]
    rw [← (D.measurePreserving (slAt v γ)).integral_comp (measurableEmbedding_const_smul _)]
    simp only [f, BoundedContinuousFunction.coe_ofNormedAddCommGroup, D.form_smul c u away]
  refine .trans ?_ (D.eq_zero_of_ae (φ := edgeVector (latFun v φ) (α i) (x • A) (x • B)) (g := g) ?_ ?_ ?_)
  · simp only [edgeVector, edgeSum, Finset.sum_apply, Pi.smul_apply, ← latFun_smul u]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_equiv (MulAction.toPerm x) (by simp [← smul_scale]) fun _ _ => rfl)
  · rw [funext (edgeVector_apply _ _ _)]
    exact continuous_finsetSum _ fun _ _ => (c.continuous.comp (continuous_mul_const _)).const_mul _
  · simp only [edgeVector_apply, mul_assoc, c.left, implies_true]
  · filter_upwards [(BoundedContinuousFunction.coeFn_toLp 2 D.measure ℂ _).symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 zero)] with ω h
    simpa [edgeVector, edgeSum, hf] using h

theorem matrixAt_column (k : Fin n) (x) : matrixAt v (column k x) = column k fun i => adeleAt v (x i) := by
  ext i j
  simp only [matrixAt_apply, column, unipotent_apply, add_sub_cancel_left, apply_ite (adeleAt v), map_zero]

theorem isGeneric (c : IsCuspForm φ) (u : IsUnramified v φ) (h : IsEigen α (latFun v φ)) : IsGeneric (residues (v.adicCompletionIntegers E)) α := by
  intro k i e
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 i.pos
  obtain ⟨W, s⟩ := exists_whittaker c
  have u' : IsUnramified v W := fun k m g => by
    simpa [add_neg_eq_zero] using s.right .univ ![1, -1] ![matrixAt v k, 1] (by simp [u k m]) g
  obtain ⟨g, A, away, ne⟩ := exists_latFun_ne u' s.ne_zero
  obtain ⟨A, B, m, ne, z⟩ := exists_extreme (w := (latFun v W · g)) (Function.ne_iff.2 ⟨A, ne⟩) fun k => by
    obtain ⟨a, ne, p⟩ := s.columns k.castSucc k.succ (Nat.zero_le _) rfl
    obtain ⟨t, ht⟩ := exists_psi_adeleAt_ne v
    refine ⟨fun t => psi (algebraMap E _ a * adeleAt v t), Function.ne_iff.2 ⟨(algebraMap E _ a)⁻¹ * t, ?_⟩, fun x A => ?_⟩
    · refine (congrArg psi (Automorphic.mul_adeleAt ..)).trans_ne ?_
      rwa [ev_algebraMap, mul_inv_cancel_left₀ ((map_ne_zero _).2 ne)]
    · rw [latFun_smul u', commute_matrixAt away, latFun, mul_assoc, matrixAt_column, p]; rfl
  have := edge_relation c u h (h.ne_zero (fun z => c.ne_zero ((latFun_std u).symm.trans (congrFun z _))) i) e m
  simp only [edgeVector_apply] at this
  have := s.right _ _ _ this g
  rw [Finset.sum_sigma, Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun C p => ?_] at this
  · exact ne (by simpa [Finset.sum_filter, (mem_up.1 m).2.1, latFun] using this)
  · rw [Finset.mem_filter, mem_up] at p
    exact mul_eq_zero_of_right _ (z C p.2 (by omega))

end RamanujanBound.Cusp
