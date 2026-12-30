import Gln.Reciprocity.FontaineMazur.Ground.Bundle

open MetricLattice

namespace FontaineMazurTheory.Scales

variable {Λ : DepthSpace} {E : Bundle Λ} {S T : E.Sub}

theorem deg_add_deg_le (hS : S.FinDeg) (hT : T.FinDeg) : S.deg + T.deg ≤ (S ⊔ T).deg + (S ⊓ T).deg := by
  have red (X : E.Sub) : X.red 0 = E.o := by
    rw [Bundle.Sub.red, neg_zero, zero_vadd, X.cut_eq le_rfl le_rfl le_rfl]; simp
  simpa [contact, lengthMod, red, relVal] using liouville hS hT (le_refl (0 : Λ))

theorem exists_deg_le_add_dist (S : E.Sub) {ε : ℝ} (pos : 0 < ε) :
    ∃ t ≥ (0 : ℝ), ∀ X : E.Sub, X.FinDeg → X.deg ≤ S.deg + t * dist X S + ε := by
  obtain ⟨C, hC⟩ := E.exists_deg_le
  obtain ⟨r, r_pos, near⟩ := Metric.isOpen_iff.1 (E.isClosed_degGE (S.deg + ε)).isOpen_compl S
    fun h => by linarith [h.le]
  refine ⟨|C - S.deg| / r, by positivity, fun X hX => ?_⟩
  obtain lt | le := lt_or_ge (dist X S) r
  · have : 0 ≤ |C - S.deg| / r * dist X S := by positivity
    linarith [lt_of_not_ge fun h => near lt ⟨hX, h⟩]
  · have : |C - S.deg| / r * r ≤ |C - S.deg| / r * dist X S := by gcongr
    rw [div_mul_cancel₀ _ r_pos.ne'] at this
    linarith [hC X hX, le_abs_self (C - S.deg)]

theorem dist_bot_eq (S : E.Sub) : dist S ⊥ = val S := by simp [MetricLattice.dist_eq]

theorem dist_top_eq (S : E.Sub) : dist S ⊤ = E.dim - val S := by simp [MetricLattice.dist_eq]

end FontaineMazurTheory.Scales
