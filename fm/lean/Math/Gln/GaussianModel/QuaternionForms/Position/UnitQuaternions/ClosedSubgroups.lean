import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.CircleAndHopfMap
import Gln.GaussianModel.Foundations.CompactLieGroups.SubgroupChains
import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.Subgroups

namespace QuaternionForms.Spin
open Quaternion Set GaussianFoundations.Lie
open GaussianFoundations.Lie.S3 (I J)
variable {H : Subgroup S3}

theorem exists_circle_le (cl : IsClosed (H : Set S3)) (c : IsPreconnected (H : Set S3)) (ne : H ≠ ⊥) : ∃ g, circle ≤ conjBy g H := by
  obtain ⟨q, m, h⟩ : ∃ q ∈ H, q.1.re ∉ cosines := by
    by_contra! h
    exact ne <| H.eq_bot_iff_forall.2 fun q m => S3.re_eq_one.1 <| cosines_subsingleton (c.image _ (S3.re_cont continuous_id).continuousOn)
      (image_subset_iff.2 h) ⟨q, m, rfl⟩ ⟨1, H.one_mem, rfl⟩
  have e : (Circle.exp q.1.re.arccos).1.re = q.1.re := by
    have := abs_le.1 (abs_re_le q); simpa [Complex.exp_ofReal_mul_I_re] using Real.cos_arccos this.1 this.2
  obtain ⟨g, k⟩ := S3.conj_of_re (a := q) (b := ofCircle (.exp q.1.re.arccos)) e.symm
  refine ⟨g, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact circle_mem (B := (conjBy g H).comap ofCircle) (isClosed_conjBy.preimage continuous_ofCircle) (z := .exp q.1.re.arccos) ⟨q, m, k⟩ (by rwa [e]) w

theorem exists_component (cl : IsClosed (H : Set S3)) (_ : Infinite H) :
    ∃ K ≤ H, IsClosed (K : Set S3) ∧ IsPreconnected (K : Set S3) ∧ K ≠ ⊥ ∧ ∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 cl.isCompact
  refine ⟨(Subgroup.connectedComponentOfOne H).map H.subtype, Subgroup.map_subtype_le _,
    (isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed,
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn, fun e => ?_, ?_⟩
  · have o := isOpen_component (G := H)
    rw [(Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).1 e] at o
    have := discreteTopology_of_isOpen_singleton_one o
    exact (finite_of_compact_of_discrete (X := H)).false
  · rintro h m _ ⟨k, n, rfl⟩
    have := (IsTopologicalGroup.continuous_conj (⟨h, m⟩ : H)).mapsTo_connectedComponent 1 n
    rw [mul_one, mul_inv_cancel] at this
    exact ⟨_, this, rfl⟩

theorem classification (H : Subgroup S3) [cl : IsClosed (H : Set S3)] :
    Finite H ∨ (∃ g, H = conjBy g circle) ∨ (∃ g, H = conjBy g pin) ∨ H = ⊤ := by
  refine (finite_or_infinite H).imp_right fun i => ?_
  obtain ⟨K, l, k, c, ne, n⟩ := exists_component cl i
  obtain rfl | ab := S3.eq_top_or_commute k (c.image _ continuous_rot.continuousOn)
  · exact .inr (.inr (top_unique l))
  obtain ⟨g, s⟩ := exists_circle_le k c ne
  have lo : circle ≤ conjBy g H := s.trans (Subgroup.map_mono l)
  have hi : conjBy g H ≤ pin := fun h m => by
    have i := mem_conjBy.1 (s I_mem)
    rw [mem_pin_iff_conj, mem_circle', mul_inv_eq_iff_eq_mul]
    simpa [mul_assoc] using congr(g * $((ab _ (n _ (mem_conjBy.1 m) _ i) _ i).eq) * g⁻¹)
  by_cases h : conjBy g H ≤ circle
  · exact .inl ⟨g⁻¹, by simp [lo.antisymm h]⟩
  obtain ⟨q, m, h⟩ := SetLike.not_le_iff_exists.1 h
  have j := (Subgroup.mul_mem_cancel_right _ m).1 (lo ((mem_pin_iff_or.1 (hi m)).resolve_left h))
  have : pin ≤ conjBy g H := fun p m => (mem_pin_iff_or.1 m).elim (lo ·) fun m => (Subgroup.mul_mem_cancel_left _ j).1 (lo m)
  exact .inr (.inl ⟨g⁻¹, by simp [this.antisymm hi]⟩)

end QuaternionForms.Spin
