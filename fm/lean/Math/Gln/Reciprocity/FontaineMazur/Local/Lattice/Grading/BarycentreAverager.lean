import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.SubgroupBarycentres

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces Finset FontaineMazurTheory.Registers
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice.Grading

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V Ω A : Type} [Fintype V] [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]
  {s : ℝ≥0} {d : V → Λ} {P : Points}

theorem htLE_info {α : Type} (Z : Ω → α) : HtLE (Point.filt (G.points.info Z)) 0 := by
  have whole (A : Type) [Finite A] [Nonempty A] : HtLE (Point.filt (G.points.whole A)) 0 := htLE_point _
  have zero (A : Type) [Finite A] [Nonempty A] : HtLE (Point.filt (0 : Point G A)) 0 := by
    simpa [EuclideanCone.zero_smul] using (whole A).smul 0
  by_cases h : IsUniform Z
  · obtain ⟨n, e, -, -, eq⟩ := G.points.exists_info_eq h
    have : HtLE (Point.filt (G.points.sum (G.points.whole (Set.range Z)) (0 : Point G (Fin (n + 1))))) 0 := by
      simpa [Point.filt_sum] using (tensorAt G _).htLE_sum (whole (Set.range Z)) (zero (Fin (n + 1)))
    rw [eq]; exact this.filt (G.perm _)
  · rw [G.points.info_of_not_isUniform h]; exact zero _

theorem Const.htLE {x : G.points.Point Ω} (h : Const (P := G.points) x) : HtLE (Point.filt x) 0 := by
  cases h with
  | info Z => exact htLE_info Z
  | noise Z => exact ((htLE_info Z).coneAdd (show HtLE (Point.filt (G.points.neg Ω)) 0 from htLE_point _)).mono (by simp)

theorem exists_barycentreData (G : Ground Λ) [Registers G] (Ω : Type) [Finite Ω] [Nonempty Ω] (h : Depth.Apart univ d) (pos : 0 < totalSize d) (s : ℝ≥0) :
    ∃ m : BarycentreData G.points V Ω s, (∀ k, (m.w k : ℝ) = s * share d k) ∧ ∀ z, m.bar z = bary h fun k => s • z k := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, c = (totalSize d)⁻¹.toNNReal := ⟨_, rfl⟩
  have c_eq : (c : ℝ) = (totalSize d)⁻¹ := by rw [hc, Real.coe_toNNReal _ (by positivity)]
  have one : c * ∑ k, size (d k) = 1 := c_eq ▸ inv_mul_cancel₀ pos.ne'
  obtain ⟨w, hw⟩ : ∃ w : V → ℝ≥0, ∀ k, (w k : ℝ) = c * (size (d k) * s) :=
    ⟨fun k => c * ((size (d k)).toNNReal * s), fun k => by simp [size_nonneg (h.nonneg k (mem_univ _))]⟩
  have sum (f : V → ℝ) : ∑ k, w k * f k = c * ∑ k, size (d k) * (s * f k) := by simp only [hw, mul_sum, mul_assoc]
  refine ⟨⟨w, ?_, fun z => c • Point.gradient h fun k => s • z k, fun z => ?_, fun z z' => ?_, fun hu z => ?_, fun {z u} hz hu => ?_⟩,
    fun k => by simp only [hw, share, c_eq]; ring, fun _ => by subst hc; rfl⟩
  · simp only [hw, ← mul_sum, ← sum_mul]; rw [← mul_assoc, one, one_mul]
  · rw [sum, EuclideanCone.norm_smul]; gcongr
    exact (norm_barycentre_le h _).trans_eq (by simp [EuclideanCone.norm_smul])
  · rw [sum, dist_smul_smul]; gcongr
    exact (dist_barycentre_le h _ _).trans_eq (by simp [dist_smul_smul])
  · rw [sum, EuclideanCone.inner_smul_right]; gcongr
    have := sum_inner_le_inner_barycentre h (fun k => Point.filt (s • z k)) hu.htLE
    rw [← Point.filt_gradient h] at this
    simpa only [Point.inner_filt, EuclideanCone.inner_smul_right, add_zero] using this
  · have a := (isBarycentre_barycentre h fun k => Point.filt (s • (z k ∔ u))).le_inner (isBarycentre_barycentre h fun k => Point.filt (s • z k)).htLE
    simp only [← Point.filt_gradient h, Point.inner_filt, Point.norm_filt] at a
    simp only [EuclideanCone.norm_smul, EuclideanCone.inner_smul_left, EuclideanCone.inner_smul_right]
    generalize (Point.gradient h fun k => s • z k) = η, (Point.gradient h fun k => s • (z k ∔ u)) = ξ at *
    have b := sum_le_sum fun k hk => le_pairing_coneAdd_of_htLE_zero (h.nonneg k hk)
      (((hz k).htLE.smul s).mono (by simp)) ((hu.htLE.smul s).mono (by simp)) η.filt
    simp only [Point.filt_smul, Point.filt_coneAdd, smul_coneAdd, sum_add_distrib, ← sum_mul, EuclideanCone.inner_smul_right, Point.inner_filt] at a b
    have : ‖η‖ ^ 2 + (∑ k, size (d k)) * (s * ⟪η, u⟫) ≤ ⟪η, ξ⟫ := by linarith
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg (c : ℝ)), congrArg (· * (c * s * ⟪η, u⟫)) one]

@[simps] def BarycentreData.comap (m : BarycentreData P V A s) (e : Ω ≃ A) : BarycentreData P V Ω s where
  w := m.w
  total := m.total
  bar z := P.relabel e.symm (m.bar fun k => P.relabel e (z k))
  norm_le z := by simpa using m.norm_le fun k => P.relabel e (z k)
  dist_le z z' := by simpa using m.dist_le (fun k => P.relabel e (z k)) fun k => P.relabel e (z' k)
  test hu z := by
    rw [← P.inner_relabel e, P.relabel_relabel_symm]
    simpa only [P.inner_relabel] using m.test (hu.relabel e) fun k => P.relabel e (z k)
  add hz hu := by
    rw [P.inner_relabel, ← P.inner_relabel e, P.relabel_relabel_symm, P.norm_relabel]
    simpa only [P.relabel_coneAdd] using m.add (fun k => (hz k).relabel e) (hu.relabel e)

end FontaineMazurTheory.Local.Lattice.Grading
