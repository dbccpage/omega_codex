import Gln.GaussianModel.MaassForms.Variety.StableHull.Petridis
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace Maass.Petridis
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sys

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {T V M X Y K N : Sys Ω} {t ζ η ε ρ u v P L Λ : ℝ}

theorem exists_inf (x : X.IsSub k T) (h : K.IsSub k T) : ∃ Y : Sys Ω, Y.IsSub k X ∧ Y.IsSub k K ∧ X.size - Y.size ≤ T.size - K.size := by
  obtain ⟨C, N, A, c, l, rfl, rfl⟩ := x
  obtain ⟨D, d, l', rfl⟩ := isSub_sys_iff.1 h
  refine ⟨sys (C ⊓ D) A, isSub_sys (k.inf c d) inf_le_left A, isSub_sys (k.inf c d) inf_le_right A, ?_⟩
  simp only [size_sys]
  linarith [rk_sup_add_inf C D, rk_mono (sup_le l l')]

variable [Complete Ω]

theorem Tame.le {z : ℝ} (h : Tame k V (z * V.rank) (t * V.rank) X) (r : k.Rich) (x : k X.source) (o : V.Over k ⊤) (m : M.Over k ⊤)
    (y : Y.IsSub k (X * M)) (l : 0 ≤ Λ) :
    X.rank * M.rank * (M * V).hull k Λ ≤ Y.rank * (Y * V).hull k Λ + Λ * z * M.rank + t * ((X * M).size - Y.size) := by
  have a := h M Y m y Λ l
  have b := unnormalizedHull_le_mul r (m.mul o).source x l
  rw [mul_comm _ X, ← mul_assoc, ← Sys.rank_mul_hull (m.mul o).source l,
    ← Sys.rank_mul_hull (source_mem_mul (source_mem_mul x m.source) o.source) l] at b
  simp only [rank_mul] at a b
  exact le_of_mul_le_mul_right (by linear_combination a + b) o.pos

theorem Tame.rank_le (h : Tame k V (ζ * T.rank * V.rank) ((1 - 2 * η) * ρ * V.rank) X) (r : k.Rich) (x : X.IsSub k T) (ot : T.Over k ⊤)
    (o : V.Over k ⊤) (m : M.Over k ⊤) (e0 : 0 < η) (e1 : η ≤ 1 / 4) (r0 : 0 < ρ) (v0 : 0 < v) (p : 1 ≤ P) (z : P * ζ ≤ η ^ 2)
    (lo : (1 - η) * (ρ * v) ≤ (M * V).hull k (P * (ρ * v))) (hi : (T * M).hull k (2 * P * v) ≤ (T * M).hull k v + η ^ 2 * v) :
    X.rank ≤ 2 * η * T.rank := by
  have s := x.mul_right m.source
  have l : 0 ≤ P * (ρ * v) := by positivity
  obtain ⟨Y, y, e, -⟩ := exists_minimiser s.source (Λ := 2 * P * v) (by positivity)
  have a := h.le r x.source o m y l
  have b := s.unnormalisedHull_sub_le (ot.mul m).source v0.le (Λ' := 2 * P * v) (by nlinarith)
  have c := raw_le_mul_rank s.source v0.le
  have d := hull_le (source_mem_mul y.source o.source) l
  rw [(ot.mul m).raw_eq_rank_mul_hull, (ot.mul m).raw_eq_rank_mul_hull, e] at b
  simp only [rank_mul] at b c
  have := X.rank_nonneg
  have := Y.rank_nonneg
  have := m.pos
  have := ot.pos
  have e2 : 0 ≤ 1 - 2 * η := by linarith
  have f : (X * M).size - Y.size + 2 * P * v * Y.rank ≤ v * M.rank * (X.rank + η ^ 2 * T.rank) := by
    linear_combination b + c + T.rank * M.rank * hi
  refine le_of_mul_le_mul_right ?_ (show 0 < η * ρ * v * M.rank by positivity)
  linear_combination a + X.rank * M.rank * lo + Y.rank * d + (1 - 2 * η) * ρ * f + ρ * v * T.rank * M.rank * z +
    4 * P * ρ * v * Y.rank * e1 + 2 * η ^ 2 * ρ * v * M.rank * T.rank * e0.le

theorem exists_large_tame (r : k.Rich) (ot : T.Over k ⊤) (o : V.Over k ⊤) (m : M.Over k ⊤) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) (r0 : 0 < ρ)
    (u0 : 0 < u) (v0 : 0 < v) (p : 1 ≤ P) (big : 2 * P ≤ (ε ^ 2) ^ 2 * L) (full : (1 - ε ^ 2) * u ≤ T.hull k u)
    (few : (T * V).hull k (L * (ρ * u)) ≤ (1 + ε ^ 2) * (ρ * u)) (lo : (1 - ε ^ 2) * (ρ * v) ≤ (M * V).hull k (P * (ρ * v)))
    (hi : (T * M).hull k (2 * P * v) ≤ (T * M).hull k v + (ε ^ 2) ^ 2 * v) :
    ∃ (X : Sys Ω) (ζ : ℝ), X.IsSub k T ∧ ζ ≤ ε ∧ (1 - 7 * ε) * T.rank ≤ X.rank ∧ Tame k V (ζ * T.rank * V.rank) ((1 + ε) * ρ * V.rank) X := by
  have l : 0 < L := pos_of_mul_pos_right (a := (ε ^ 2) ^ 2) (by linarith) (by positivity)
  have e2 : ε ^ 2 ≤ ε / 2 := by nlinarith
  have t0 := ot.pos
  have o0 := o.pos
  obtain ⟨J, j, e, -⟩ := exists_minimiser (ot.mul o).source (Λ := L * (ρ * u)) (by positivity)
  obtain ⟨X, X', x, x', h, h', c⟩ := exists_tame r ot o j ((1 - 2 * ε ^ 2) * ρ * V.rank) ((1 + ε) * ρ * V.rank)
  obtain ⟨ζ, z0, z⟩ : ∃ ζ ≥ 0, J.rank = ζ * T.rank * V.rank :=
    ⟨J.rank / (T.rank * V.rank), div_nonneg J.rank_nonneg (by positivity), by field_simp⟩
  rw [(ot.mul o).raw_eq_rank_mul_hull, rank_mul] at e
  rw [z] at e h h'
  have z1 : L * ζ ≤ 1 + ε ^ 2 := le_of_mul_le_mul_right (a := ρ * u * T.rank * V.rank)
    (by linear_combination T.rank * V.rank * few - e + j.size_le) (by positivity)
  have z2 : P * ζ ≤ (ε ^ 2) ^ 2 := by
    have : L * ζ ≤ 2 := by linarith
    linear_combination ζ / 2 * big + (ε ^ 2) ^ 2 / 2 * this
  have a := h.rank_le r x ot o m (by positivity) (by linarith) r0 v0 p z2 lo hi
  have cost {X : Sys Ω} (x : X.IsSub k T) : (1 - ε ^ 2) * u * T.rank ≤ T.size - X.size + u * X.rank := by
    linear_combination x.cost_raw_le_size_sub_add_mul_rank u0.le + T.rank * full - ot.raw_eq_rank_mul_hull u
  have q : (1 - 3 * ε ^ 2) * u * T.rank ≤ T.size - X.size := by linear_combination cost x + u * a
  have c' : (1 - 2 * ε ^ 2) * (T.size - X.size) + (ε + 2 * ε ^ 2) * (T.size - X'.size) ≤ (1 + ε ^ 2) * u * T.rank :=
    le_of_mul_le_mul_right (a := ρ * V.rank)
      (by linear_combination c + T.rank * V.rank * few - e + L * ρ * u * T.rank * V.rank * z0) (by positivity)
  have e3 : 0 ≤ 1 - 2 * ε ^ 2 := by linarith
  have q' : T.size - X'.size ≤ 6 * ε * u * T.rank := le_of_mul_le_mul_right
    (by linear_combination c' + (1 - 2 * ε ^ 2) * q + 2 * ε ^ 2 * x'.size_le + 6 * ε ^ 3 * u * T.rank * e0.le) e0
  refine ⟨X', ζ, x', ?_, le_of_mul_le_mul_right ?_ u0, h'⟩
  · exact ((le_mul_of_one_le_left z0 p).trans z2).trans (by rw [← pow_mul]; exact pow_le_of_le_one e0.le (by linarith) (by simp))
  · linear_combination cost x' + q' + u * T.rank * (e2 + e0.le / 2)

theorem Tame.hull_le (h : Tame k V (ζ * T.rank * V.rank) (t * V.rank) X) (r : k.Rich) (x : X.IsSub k T) (ot : T.Over k ⊤) (o : V.Over k ⊤)
    (t0 : 0 ≤ t) (e0 : 0 ≤ η) (large : (1 - η) * T.rank ≤ X.rank) (n : N.Over k ⊤) (s : K.IsSub k (T * N)) (l : 0 ≤ Λ) :
    (N * V).hull k Λ ≤ K.rank / (T * N).rank * (K * V).hull k Λ + (η + ζ) * Λ + t * (((T * N).size - K.size) / (T * N).rank) := by
  obtain ⟨Y, y, y', c⟩ := exists_inf (x.mul_right n.source) s
  have a := h.le r x.source o n y l
  have b := (y'.mul_right o.source).raw_le_raw l
  rw [← Sys.rank_mul_hull (source_mem_mul y.source o.source) l, ← Sys.rank_mul_hull (source_mem_mul s.source o.source) l] at b
  simp only [rank_mul] at b ⊢
  have b : Y.rank * (Y * V).hull k Λ ≤ K.rank * (K * V).hull k Λ := le_of_mul_le_mul_right (by linear_combination b) o.pos
  have := ot.pos
  have := n.pos
  have := hull_nonneg (X := N * V) (k := k) l
  field_simp
  linear_combination a + b + t * c + N.rank * (N * V).hull k Λ * large + η * T.rank * N.rank * (n.mul o).hull_le l

end Maass.Petridis
