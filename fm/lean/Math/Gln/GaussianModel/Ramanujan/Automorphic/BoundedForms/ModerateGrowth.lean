import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.ConvolutionGrowth
import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.Statement
import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Reduction

noncomputable section
namespace RamanujanBound.Cusp.Bounded
open NumberField MeasureTheory Measure GaussianFoundations.Ideles RamanujanBound.Statement Matrix Topology Filter Function Real
open scoped Pointwise Classical
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {φ : GA n E → ℂ} {α : Fin n → ℂ} {s : ℝ} {C : Set (GA n E)}

theorem exists_cuspForm (G : Grows s φ) (ne : φ ≠ 0) (c : Continuous φ) (left : ∀ γ g, φ (global γ * g) = φ g) (z : IsCuspidal φ)
    (h : HasSatake v φ α) : ∃ ψ : GA n E → ℂ, IsCuspForm ψ ∧ HasSatake v ψ α := by
  obtain ⟨m, l⟩ := exists_nat_gt (s * n)
  induction m using Nat.strong_induction_on generalizing s φ with | _ m ih
  by_cases o : s ≤ 0 ∨ n ≤ 1
  · obtain ⟨C, cpt, red⟩ := reduction n E
    obtain ⟨A, a⟩ := G C cpt
    refine ⟨φ, ⟨ne, c, ⟨|A|, fun g => ?_⟩, left, z⟩, h⟩
    obtain ⟨γ, t, anti, c, m, rfl⟩ := red g
    have : s * spread t ≤ 0 := o.elim (mul_nonpos_of_nonpos_of_nonneg · spread_nonneg) fun l => by
      rw [← spread_nonneg.antisymm (spread_le le_rfl fun i j => by simp [show i = j by omega]), mul_zero]
    rw [mul_assoc, left]
    exact (a t anti c m).trans ((mul_le_mul (le_abs_self A) (exp_le_one_iff.2 this) (exp_nonneg _) (abs_nonneg A)).trans_eq (mul_one _))
  push Not at o
  have pos : (0 : ℝ) < n := mod_cast o.2.pos
  obtain _ | m := m
  · exact ((mul_pos o.1 pos).not_gt (by simpa using l)).elim
  obtain ⟨g, e⟩ := ne_iff.1 ne
  obtain ⟨V, nhd, near⟩ := exists_conv_near c g (half_pos (norm_pos_iff.2 e))
  obtain ⟨f, b, lip⟩ := exists_lip (inter_mem nhd (eventually_away v))
  refine ih m m.lt_succ_self (G.conv o.2 c left z b.1 lip) (fun zero => ?_) (b.continuous_conv c.locallyIntegrable)
    (fun γ g => by simp only [conv, mul_assoc, left]) (b.isCuspidal c left z) (b.hasSatake c.locallyIntegrable (fun g e => (b.mem g e).2) h) ?_
  · have := near f ⟨b.1, b.2, b.3, fun g e => (b.mem g e).1⟩
    rw [zero, Pi.zero_apply, zero_sub, norm_neg] at this
    exact this.not_gt (half_lt_self (norm_pos_iff.2 e))
  · rwa [sub_mul, inv_mul_cancel₀ pos.ne', sub_lt_iff_lt_add, ← Nat.cast_succ]

theorem entry_bound (cpt : IsCompact C) : ∃ B, ∀ t u γ, ∀ c ∈ C, global γ = torus E t * c * (torus E u)⁻¹ → ∀ i j, γ i j ≠ 0 → u j ≤ t i + B := by
  obtain ⟨M, ne, B, p, h⟩ := exists_scale (isCompact_iUnion fun p : Fin n × Fin n => cpt.image (Units.continuous_val.matrix_elem p.1 p.2)) one_ne_zero
  refine ⟨log (B * M), fun t u γ c m e i j z => not_lt.1 fun l => mul_ne_zero z (Nat.cast_ne_zero.2 ne) ?_⟩
  have k := h (c i j) (Set.mem_iUnion.2 ⟨(i, j), c, m, rfl⟩) _ _ (dilate_mul_mem (natCast_mem_small M) (t i - u j))
  have : algebraMap E _ (γ i j * M) = c i j * (dilate E (t i - u j) * M) := by
    rw [map_mul, map_natCast, ← GeneralLinearGroup.map_apply, e]
    simp only [← torus_neg, Units.val_mul, coe_torus, mul_diagonal, diagonal_mul, sub_eq_add_neg, dilate_add, Pi.neg_apply]; ring
  rw [small_one, ← this] at k
  refine eq_zero_of_mem_cube k ?_
  rw [← mul_assoc, ← exp_log (show 0 < B * M by positivity), ← exp_add, exp_lt_one_iff]; linarith

theorem spread_bound (cpt : IsCompact C) : ∃ B, ∀ t u γ, ∀ c ∈ C, global γ = torus E t * c * (torus E u)⁻¹ → spread u ≤ spread t + B := by
  obtain ⟨A, a⟩ := entry_bound cpt
  obtain ⟨B, b⟩ := entry_bound cpt.inv
  refine ⟨|A + B|, fun t u γ c m e => spread_le (add_nonneg spread_nonneg (abs_nonneg _)) fun i j => ?_⟩
  obtain ⟨k, p⟩ := not_forall.1 (mt (det_eq_zero_of_column_eq_zero i) γ.det_ne_zero)
  obtain ⟨l, q⟩ := not_forall.1 (mt (det_eq_zero_of_row_eq_zero j) γ⁻¹.det_ne_zero)
  linarith [a t u γ c m e k i p, b u t γ⁻¹ c⁻¹ (Set.inv_mem_inv.2 m) (by rw [map_inv, e]; group) j l q, le_abs_self (A + B),
    le_of_abs_le (abs_le_spread t k l)]

theorem exists_grows (left : ∀ γ g, φ (global γ * g) = φ g)
    (h : ∀ C, IsCompact C → ∃ (A : ℝ) (N : ℕ), ∀ t, ∀ c ∈ C, ‖φ (torus E t * c)‖ ≤ A * exp (N * spread t)) : ∃ s, Grows s φ := by
  obtain ⟨D, d, red⟩ := reduction n E
  obtain ⟨A, N, a⟩ := h D d
  refine ⟨N, fun C cpt => ?_⟩
  obtain ⟨B, b⟩ := spread_bound (cpt.mul d.inv)
  refine ⟨|A| * exp (N * B), fun t _ c m => ?_⟩
  obtain ⟨γ, u, -, d, o, e⟩ := red (torus E t * c)
  have := b t u γ _ (Set.mul_mem_mul m (Set.inv_mem_inv.2 o)) (by rw [← mul_assoc, e]; group)
  rw [e, mul_assoc, left, mul_assoc, ← exp_add, ← mul_add, add_comm]
  exact (a u d o).trans (by gcongr; exact le_abs_self A)

theorem grows_of_moderate (h : HasModerateGrowth φ) (left : ∀ γ g, φ (global γ * g) = φ g) (z : HasCentralCharacter φ) : ∃ s, Grows s φ := by
  refine exists_grows left fun C cpt => ?_
  let pr : Adele E →+* IsDedekindDomain.FiniteAdeleRing (𝓞 E) E := RingHom.snd _ _
  obtain ⟨A, N, a⟩ := h _ (cpt.image (Continuous.generalLinearGroup_map (f := pr) continuous_snd))
  obtain ⟨R, p, l⟩ := ((cpt.union cpt.inv).image (continuous_pi fun p : Fin n × Fin n =>
    continuous_arch.comp (Units.continuous_val.matrix_elem p.1 p.2))).isBounded.subset_closedBall_lt 1 0
  refine ⟨A * R ^ N, N, fun t c m => ?_⟩
  obtain ⟨ω, z⟩ := z
  obtain ⟨x, u, le, e⟩ := exists_shift E t
  rw [e, mul_assoc, z, norm_mul, Circle.norm_coe, one_mul, mul_assoc, exp_nat_mul, ← mul_pow]
  have key {c} (m : c ∈ C ∪ C⁻¹) (w i j) {r} (le : r ≤ spread t) : ‖((dilate E r).1 * c i j).1 w‖ ≤ R * exp (spread t) := by
    rw [← normAtPlace_arch, mul_comm, map_mul arch]
    refine (normAtPlace_le ..).trans (norm_mul_le_of_le ((norm_le_pi_norm _ (i, j)).trans (mem_closedBall_zero_iff.1 (l ⟨c, m, rfl⟩))) ?_)
    rwa [arch_dilate, norm_algebraMap', norm_eq_abs, abs_exp, exp_le_exp]
  refine a _ ⟨c, m, Units.ext (Matrix.ext fun i j => ?_)⟩ _ (one_le_mul_of_one_le_of_one_le p.le (one_le_exp spread_nonneg)) fun w i j => ?_
  · have (v : Place E) : ev v (c i j) = ev v ((torus E u * c) i j) := by simp [coe_torus]
    exact Subtype.ext (funext this)
  · simp only [_root_.mul_inv_rev, ← torus_neg, Units.val_mul, coe_torus, mul_diagonal, diagonal_mul, mul_comm (c⁻¹.1 i j)]
    exact ⟨key (.inl m) w i j (le_of_abs_le ((norm_le_pi_norm u i).trans le)),
      key (.inr (Set.inv_mem_inv.2 m)) w i j ((neg_le_abs _).trans ((norm_le_pi_norm u j).trans le))⟩

end RamanujanBound.Cusp.Bounded
