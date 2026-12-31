import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.PetridisApplications

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Petridis Sys

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {T Z M X R E K : Sys Ω} {ε ρ u v c L Λ : ℝ}

theorem preHull_mul_le_size (r : k.Rich) (x : k X.source) (o : R.Over k ⊤) (s : E.IsSub k R) (l : 0 ≤ Λ) (le : Λ ≤ c) :
    (R * X).raw k Λ ≤ (E * X).raw k Λ + (X.size + X.rank) * (R.raw k (2 * c) - E.raw k c) := by
  have h : Tame k X 0 X.size 1 := fun M Y m y Λ l => by
    rw [one_mul] at y ⊢
    rw [Sys.rank_mul_hull (source_mem_mul m.source x) l, Sys.rank_mul_hull (source_mem_mul y.source x) l]
    linarith [(y.mul_right x).unnormalizedHull_le_add l, size_mul M X, size_mul Y X]
  simpa using rawHull_mul_le₂ h r (Over.one (F := ⊤)).source x o.source o (by simpa using IsSub.refl o.source) s (X.rank_nonneg.trans X.rank_le_size) l le

theorem raw_pad_mul_le_raw_subsystem (r : k.Rich) (ot : T.Over k ⊤) (o : Z.Over k ⊤) (m : M.Over k ⊤) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) (r0 : 0 < ρ)
    (u0 : 0 < u) (v0 : 0 < v) (big : 2 ≤ (ε ^ 2) ^ 2 * L) (full : (1 - ε ^ 2) * u ≤ T.hull k u)
    (few' : (T * Z).hull k (2 * (L * (ρ * u))) ≤ (1 + ε ^ 2) * (ρ * u)) (lo : (1 - ε ^ 2) * (ρ * v) ≤ (M * Z).hull k (ρ * v))
    (hi : (T * M).hull k (2 * v) ≤ (T * M).hull k v + (ε ^ 2) ^ 2 * v) (n : X.Over k ⊤) (s : K.IsSub k (T * X)) (p : 0 ≤ Λ) (le : Λ ≤ L * (ρ * u)) :
    (T * X * Z).raw k Λ ≤ (K * Z).raw k Λ + Z.rank * (T.rank * ε * (Λ * X.rank + 20 * ρ * u * X.size) + (1 + ε) * ρ * ((T * X).size - K.size)) := by
  have l : 0 < L := pos_of_mul_pos_right (a := (ε ^ 2) ^ 2) (by linarith) (by positivity)
  have few := (hull_mono (by positivity) (le_mul_of_one_le_left (by positivity) one_le_two)).trans few'
  have e2 : ε ^ 2 ≤ ε / 2 := by nlinarith
  have t0 := ot.pos
  have o0 := o.pos
  obtain ⟨A, B, z, z0, x, b, h, h', c₁, c₂, c₃⟩ := exists_tame' (c := L * (ρ * u)) r ot o (by positivity) ((1 - 2 * ε ^ 2) * ρ * Z.rank) ((1 + ε) * ρ * Z.rank)
  obtain ⟨ζ, ζ0, rfl⟩ : ∃ ζ ≥ 0, z = ζ * T.rank * Z.rank := ⟨z / (T.rank * Z.rank), by positivity, by field_simp⟩
  rw [(ot.mul o).raw_eq_rank_mul_hull, rank_mul] at c₁ c₃
  have z1 : L * ζ ≤ 1 + ε ^ 2 := le_of_mul_le_mul_right (a := ρ * u * T.rank * Z.rank) (by linear_combination T.rank * Z.rank * few + c₁) (by positivity)
  have z2 : ζ ≤ (ε ^ 2) ^ 2 := by
    have : L * ζ ≤ 2 := by linarith
    linear_combination ζ / 2 * big + (ε ^ 2) ^ 2 / 2 * this
  have z3 : ζ ≤ ε := z2.trans (by rw [← pow_mul]; exact pow_le_of_le_one e0.le (by linarith) (by simp))
  have a := h.rank_le (P := 1) r x ot o m (by positivity) (by linarith) r0 v0 le_rfl (by rwa [one_mul]) (by rwa [one_mul]) (by rwa [mul_one])
  have q : (1 - 3 * ε ^ 2) * u * T.rank ≤ T.size - A.size := by linear_combination x.cost_raw_le_size_sub_add_mul_rank u0.le + T.rank * full - ot.raw_eq_rank_mul_hull u + u * a
  have c : (1 - 2 * ε ^ 2) * (T.size - A.size) + (ε + 2 * ε ^ 2) * (T.size - B.size) ≤ (1 + ε ^ 2) * u * T.rank :=
    le_of_mul_le_mul_right (a := ρ * Z.rank) (by linear_combination c₃ + T.rank * Z.rank * few) (by positivity)
  have e3 : 0 ≤ 1 - 2 * ε ^ 2 := by linarith
  have q' : T.size - B.size ≤ 6 * ε * u * T.rank := le_of_mul_le_mul_right
    (by linear_combination c + (1 - 2 * ε ^ 2) * q + 2 * ε ^ 2 * b.size_le + 6 * ε ^ 3 * u * T.rank * e0.le) e0
  have lack : (T * Z).raw k (2 * (L * (ρ * u))) - (B * Z).raw k (L * (ρ * u)) ≤ 10 * ε * ρ * u * T.rank * Z.rank := by
    rw [(ot.mul o).raw_eq_rank_mul_hull, rank_mul]
    linear_combination T.rank * Z.rank * few' + c₂ + ρ * Z.rank * ((1 - 2 * ε ^ 2) * (q + q') + u * T.rank * (6 * e2 + (1 + 12 * ε ^ 2 + 6 * ε ^ 3) * e0))
  have f := preHull_mul_le_size r n.source (ot.mul o) (b.mul_right o.source) p le
  obtain ⟨Y, y, y', gap⟩ := exists_inf (b.mul_right n.source) s
  have := n.pos
  have := n.pos.trans_le X.rank_le_size
  simp only [mul_right_comm _ Z X] at f
  linear_combination f + (X.size + X.rank) * lack + raw_mul_le_of_isSub h' b.source o.source n y p + (y'.mul_right o.source).raw_le_raw p +
    Z.rank * ((1 + ε) * ρ * gap + T.rank * (Λ * X.rank * z3 + 10 * ε * ρ * u * X.rank_le_size))

end SteinbergRankThree.Hodge.Pads
