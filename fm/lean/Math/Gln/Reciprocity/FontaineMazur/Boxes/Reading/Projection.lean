import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Defs

open Function CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Traces.Points

variable (P : Points) {A A' D D' α β : Type} [Finite A] [Nonempty A] [Finite A'] [Nonempty A'] [Finite D]
  [Nonempty D] [Finite D'] [Nonempty D'] {Z : A × D → α}

theorem inner_le_inner_proj (y : P.Point A) (x : P.Point (A × D)) : ⟪P.sum y 0, x⟫ ≤ ⟪y, P.proj x⟫ := by
  rw [EuclideanCone.inner_comm, EuclideanCone.inner_comm y]
  exact (P.isConeEmbedding_inl A D).inner_le_inner_nearest x y

theorem inner_sum_proj (x : P.Point (A × D)) : ⟪P.sum (P.proj x) 0, x⟫ = ‖P.proj x‖ ^ 2 :=
  (EuclideanCone.inner_comm ..).trans ((P.isConeEmbedding_inl A D).inner_apply_nearest x)

theorem dist_proj_le (x y : P.Point (A × D)) : dist (P.proj x) (P.proj y) ≤ dist x y :=
  (P.isConeEmbedding_inl A D).dist_nearest_le x y

theorem norm_proj_le (x : P.Point (A × D)) : ‖P.proj x‖ ≤ ‖x‖ := (P.isConeEmbedding_inl A D).norm_nearest_le x

@[simp] theorem proj_sum_eq_left (x : P.Point A) (y : P.Point D) : P.proj (P.sum x y) = x :=
  (((P.isConeEmbedding_inl A D).isGradientOn_nearest _).unique
    ⟨trivial, fun z _ => by simp, by simp [EuclideanCone.inner_self]⟩).symm

theorem proj_relabel_prodCongr (e : A ≃ A') (e' : D ≃ D') (x : P.Point (A × D)) :
    P.proj (P.relabel (e.prodCongr e') x) = P.relabel e (P.proj x) :=
  (P.isConeEmbedding_inl A D).nearest_map x (P.isConeEmbedding_inl A' D') (P.isConeEmbedding_relabel _).isometry
    (P.relabel_surjective e) fun y => by rw [P.relabel_prodCongr, relabel_zero]

theorem relabel_proj_info (e : A ≃ A') (Z : A × D → α) :
    P.relabel e (P.proj (P.info Z)) = P.proj (P.info fun x => Z (e.symm x.1, x.2)) := by
  rw [← P.proj_relabel_prodCongr e (.refl D), relabel_info]; rfl

theorem proj_info_comp_equiv (e : D' ≃ D) (Z : A × D → α) :
    P.proj (P.info fun x => Z (x.1, e x.2)) = P.proj (P.info Z) := by
  rw [← P.relabel_refl (P.proj (P.info Z)), ← P.proj_relabel_prodCongr _ e.symm, relabel_info]; rfl

theorem dist_proj_coneAdd_le {x : P.Point (A × D)} {y : P.Point A} (h : 0 ≤ ⟪P.sum y 0, x⟫) :
    dist (P.proj (x ∔ P.sum y 0)) (P.proj x ∔ y) ≤ √(2 * ⟪y, P.proj x⟫) := by
  refine Real.le_sqrt_of_sq_le ((dist_coneAdd_sq_le_of_dist_le ?_).trans ?_)
  · grw [dist_proj_le, dist_comm, dist_self_coneAdd, norm_sum_zero]
  · have := (inner_add_inner_le ..).trans (P.inner_le_inner_proj y (x ∔ P.sum y 0))
    rw [EuclideanCone.inner_self, norm_sum_zero] at this
    linarith

variable [P.Descends]

theorem sum_proj_info {W : A' × D' → β} (hZ : IsUniform Z) (hW : IsUniform W) :
    P.sum (P.proj (P.info Z)) (P.proj (P.info W)) =
      P.proj (P.info fun x : (A × A') × D × D' => (Z (x.1.1, x.2.1), W (x.1.2, x.2.2))) := by
  rw [← Descends.proj_sum, ← P.info_prodMap hZ hW, relabel_info]; rfl

theorem sum_proj_info_zero (Z : A × D → α) :
    P.sum (P.proj (P.info Z)) 0 = P.proj (P.info fun x : (A × A') × D => Z (x.1.1, x.2)) := by
  rw [← P.proj_sum_eq_left (0 : P.Point A') (0 : P.Point Unit), ← Descends.proj_sum, sum_zero, ← info_comp_fst,
    relabel_info, ← P.proj_info_comp_equiv (Equiv.prodPUnit.{0, 0} D)]
  rfl

theorem proj_info_pair_snd (hZ : IsUniform Z) :
    P.proj (P.info fun x : A × D × D' => (Z (x.1, x.2.1), x.2.2)) = P.proj (P.info Z) := by
  have := P.sum_proj_info hZ (isUniform_snd (A := Unit) (B := D'))
  rw [info_snd, proj_sum_eq_left] at this
  exact (P.isConeEmbedding_inl A Unit).isometry.injective ((P.sum_proj_info_zero _).trans this.symm)

theorem proj_info_comp_perm (σ : A → Equiv.Perm D) (Z : A × D → α) :
    P.proj (P.info fun x => Z (x.1, σ x.1 x.2)) = P.proj (P.info Z) := by
  have same (V : A × D → α) : ⟪P.sum (P.proj (P.info V)) 0, P.info fun x => Z (x.1, σ x.1 x.2)⟫ =
      ⟪P.sum (P.proj (P.info V)) 0, P.info Z⟫ := by
    rw [← P.inner_relabel (Equiv.prodCongrRight σ).symm _ (P.info Z), sum_proj_info_zero, relabel_proj_info,
      relabel_info]
    rfl
  have h := P.inner_le_inner_proj (P.proj (P.info Z)) (P.info fun x => Z (x.1, σ x.1 x.2))
  have h' := P.inner_le_inner_proj (P.proj (P.info fun x => Z (x.1, σ x.1 x.2))) (P.info Z)
  rw [same, inner_sum_proj, EuclideanCone.inner_comm] at h
  rw [← same, inner_sum_proj] at h'
  exact eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by linarith)

end FontaineMazurTheory.Traces.Points
