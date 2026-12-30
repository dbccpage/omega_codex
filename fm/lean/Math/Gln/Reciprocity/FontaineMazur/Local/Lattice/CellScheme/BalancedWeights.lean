import Gln.Reciprocity.FontaineMazur.Local.Lattice.CellScheme.Tiling
import Gln.Reciprocity.FontaineMazur.Local.Lattice.CellScheme.Chebotarev

noncomputable section

open Real MeasureTheory Set

namespace FontaineMazurTheory.Local.Lattice.Scheme

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {ι : Type} [Fintype ι] [Nonempty ι]

open Classical in
theorem isBalanced_of_sums {V σ : Type} [Fintype V] [Fintype σ] [Nonempty σ] {d : V → Λ} {cls : V → σ} {c θ : ℝ} (pos : 0 < c)
    (half : θ ≤ 1 / 2) (h : ∀ j, |c * (∑ k with cls k = j, size (d k)) - 1| ≤ θ) :
    |c / Fintype.card σ * totalSize d - 1| ≤ θ ∧ IsBalanced d cls (4 * θ) := by
  have s : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  have mean : |c / Fintype.card σ * totalSize d - 1| ≤ θ := by
    have := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show ∑ j, ∑ k with cls k = j, size (d k) = totalSize d by
      simp only [Finset.sum_filter]; rw [Finset.sum_comm]; simp [totalSize]] at this
    rw [div_mul_eq_mul_div, div_sub_one s.ne', abs_div, abs_of_pos s, div_le_iff₀' s]
    simpa [totalSize] using this
  obtain ⟨lo, hi⟩ := abs_le.1 mean
  have m : 0 < c / Fintype.card σ * totalSize d := by linarith
  have t : 0 < totalSize d := pos_of_mul_pos_right m (by positivity)
  refine ⟨mean, t, fun j => ?_⟩
  have e : Fintype.card σ * (∑ k with cls k = j, share d k) =
      c * (∑ k with cls k = j, size (d k)) / (c / Fintype.card σ * totalSize d) := by
    simp only [share, ← Finset.sum_div]; field_simp
  obtain ⟨lo', hi'⟩ := abs_le.1 (h j)
  rw [e, div_sub_one m.ne', abs_div, abs_of_pos m, div_le_iff₀ m, abs_le]
  constructor <;> nlinarith

theorem exists_balanced (T : Tower K Ω G) (Q : Classes K ι) {N : Level Ω} (coarse : ∀ k, k ∈ Q.coarse ↔ T.gal k ∈ N)
    (distinct : ∀ j l, (Q.base j)⁻¹ * Q.base l ∈ Q.coarse → j = l) :
    ∃ t ≥ (0 : ℝ), ∃ a : ℝ, ∀ {g M} (τ : Tiling Q g M) {b θ : ℝ} {x y : Pt K}, y.u + b < x.u → 0 < θ → θ ≤ 1 / 2 →
      y.u + a - 20 * log θ ≤ x.u → |exp t * totalSize (τ.probe T.toSites b x y).depth / x.freq - 1| ≤ θ ∧
        IsBalanced (τ.probe T.toSites b x y).depth τ.cls (4 * θ) := by
  obtain ⟨c, pos, u₀, bound⟩ := chebotarev T N
  have ker k : k ∈ Q.coarse ↔ N.res (T.gal k) = 1 := by rw [coarse, N.res_eq_one]
  have s : (0 : ℝ) < Fintype.card (ι × ι) := Nat.cast_pos.2 Fintype.card_pos
  have le : (Fintype.card (ι × ι) : ℝ) ≤ Fintype.card Gal(N.Fixed/ℚ) :=
    Nat.cast_le.2 (Fintype.card_le_of_injective (fun j => N.res (T.gal (Q.base j))) fun j l e =>
      distinct j l (by simp only [ker, map_mul, map_inv]; exact inv_mul_eq_one.2 e))
  generalize (Fintype.card Gal(N.Fixed/ℚ) : ℝ) = n at *
  have hn := s.trans_le le
  refine ⟨log (n / Fintype.card (ι × ι)), log_nonneg ((one_le_div s).2 le), max u₀ (20 * log (n * c)), ?_⟩
  intro g M τ b θ x y far hθ half large
  rw [exp_log (by positivity), mul_div_right_comm, div_right_comm]
  refine isBalanced_of_sums (by positivity) half fun j => ?_
  have key := bound (x.u - y.u) (by linarith [le_max_left u₀ (20 * log (n * c)), log_nonpos hθ.le (by linarith)])
    (N.res (T.gal (x.sheet * Q.base j * y.sheet⁻¹)))
  have small : c * exp (-(x.u - y.u) / 20) ≤ θ / n := by
    rw [← le_div_iff₀' pos, div_div, ← le_log_iff_exp_le (by positivity), log_div hθ.ne' (by positivity)]
    linarith [le_max_right u₀ (20 * log (n * c))]
  simp only [τ.depth_eq _ _ far, size_smul, T.chart.size_eq (τ.weight_regular _ x y _).2, ← Finset.mul_sum]
  rw [← integral_finset_sum _ fun k _ => (τ.weight_regular _ x y k).2,
    show ∀ w, n / x.freq * (x.freq * w) - 1 = n * (w - n⁻¹) from fun w => by field_simp, abs_mul, abs_of_pos hn, ← le_div_iff₀' hn]
  refine le_of_eq_of_le (congrArg (fun f => |integral volume f - n⁻¹|) (funext fun v => ?_)) (key.trans small)
  have iff : log (T.prime v) ∈ Icc (x.u - y.u) (x.u - y.u + 1) ∧
      N.res (T.gal (T.sheet v)) = N.res (T.gal (x.sheet * Q.base j * y.sheet⁻¹)) ↔
      ∃ k, τ.cell (y⁻¹ * ((T.frob v)⁻¹ * x)) = some k ∧ τ.cls k = j := by
    rw [τ.mem_iff, ker, show (Q.base j)⁻¹ * (y⁻¹ * ((T.frob v)⁻¹ * x))⁻¹.sheet = (x.sheet * Q.base j)⁻¹ * (T.sheet v * y.sheet) by
      simp [Sites.frob, mul_assoc]]
    refine and_congr ?_ ?_
    · simp [strip, Sites.frob]; grind
    · simp only [map_mul, map_inv]
      rw [inv_mul_eq_one, eq_mul_inv_iff_mul_eq, eq_comm]
  classical
  simp only [Tiling.weight, ← Finset.sum_div, iff]
  congr 1
  cases τ.cell _ <;> simp

end FontaineMazurTheory.Local.Lattice.Scheme
