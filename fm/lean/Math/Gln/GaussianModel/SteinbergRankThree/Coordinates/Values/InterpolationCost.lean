import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Pattern
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PrescribedJets

namespace SteinbergRankThree.Coordinates
open Filter Topology Maass
variable [Datum]

theorem Values.exists_gap : ∃ r > (0 : ℝ), ∀ a b : D, addr a ∈ Addr.small 1 1 → addr b ∈ Addr.small 1 1 → a ≠ b → ∃ j, r ≤ ‖matL a j - matL b j‖ := by
  have c : IsCompact (Addr.small 1 1) := Addr.isCompact_small
  have k (d : D) : ∀ᶠ r in 𝓝 (0 : ℝ), d ≠ 0 → ∃ j, r ≤ ‖matL d j‖ := eventually_imp_distrib_left.2 fun n =>
    let ⟨j, h⟩ := Function.ne_iff.1 ((map_ne_zero matL).2 n)
    (eventually_le_nhds (norm_pos_iff.2 h)).mono fun _ l => ⟨j, l⟩
  obtain ⟨r, p, l, h⟩ := ((eventually_le_nhds one_pos).and
    ((finite_sites ((c.prod c).image continuous_sub) 0).eventually_all.2 fun d _ => k d)).exists_gt
  refine ⟨r, p, fun a b x y n => ?_⟩
  by_contra! s
  obtain ⟨j, h⟩ := h (a - b) ⟨fun j => by rw [mem_rowBall_iff_norm_le, map_sub, pow_zero]; exact (s j).le.trans l, (_, _), ⟨x, y⟩, by simp⟩ (sub_ne_zero.2 n)
  rw [map_sub] at h; exact h.not_gt (s j)

@[irreducible] noncomputable def jetCostInterpolationConst (B : ℝ) : ℝ := 2 * (exists_interpolate B Values.exists_gap.choose_spec.1).choose

theorem jetCostInterpolationConst_pos (B : ℝ) : 0 < jetCostInterpolationConst B := by
  unfold jetCostInterpolationConst; linarith [(exists_interpolate B Values.exists_gap.choose_spec.1).choose_spec.1]

theorem IsBoundedThickness.exists_max {β} (h : IsBoundedThickness β) : ∃ v, 0 < β v ∧ ∀ u, β u ≤ β v := by
  obtain ⟨v, l⟩ := (h.continuous.max continuous_const).exists_forall_ge_of_hasCompactSupport h.hasCompactSupport
  have := h.pos; have := l 0
  exact ⟨v, by grind, fun u => by have := l u; grind⟩

open Classical in
theorem Values.exists_dual {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {z : Fin 3 → F} {B η : ℝ}
    (hz : HasBoundedDistortion z B) (p : 0 < η) {σ : Scale} (m : σ → ℕ) : ∀ᶠ i in σ.𝒰, ∃ e : D × (Fin 3 →₀ ℕ) → Pol F, ∀ t,
      e t ∈ below F (jetCostInterpolationConst B * η * unitDeg m i) ∧ size z (m i) 1 (e t) ≤ Real.exp (jetCostInterpolationConst B * η * σ.N i) ∧
      ∀ β, IsBoundedThickness β → (∀ u, β u ≤ η) → ∀ q ∈ jetsOf (m i) (σ.N i) β, (shifted (site z (matL q.1)) (e t)).coeff q.2 = if q = t then 1 else 0 := by
  obtain ⟨c, h⟩ := (exists_interpolate B exists_gap.choose_spec.1).choose_spec
  have e := jetCostInterpolationConst.eq_def B
  generalize (exists_interpolate B exists_gap.choose_spec.1).choose = C at c h e
  filter_upwards [(σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 1] with i big
  obtain ⟨L, k⟩ := h F z hz (m i) ⌈η * σ.N i⌉₊ (fun a : {a : D // matL a ∈ matricesWithRowsInSubgroup (m i) ∧ addr a ∈ Addr.small 1 1} => matL a.1) (·.2.1)
    fun a b n => exists_gap.choose_spec.2 _ _ a.2.2 b.2.2 (Subtype.coe_ne_coe.2 n)
  have l : C * ⌈η * σ.N i⌉₊ ≤ jetCostInterpolationConst B * η * σ.N i := by rw [e]; nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans big)]
  refine ⟨fun t => L fun q => if (q.1.1, q.2) = t then 1 else 0, fun t => ⟨below_mono ?_ (k _).1, ?_, fun β b u q ⟨x, y⟩ => ?_⟩⟩
  · grw [l]; simp [unitDeg, mul_assoc]
  · exact ((k _).2.2 1 zero_le_one fun _ _ _ => by split <;> simp).trans (by simpa)
  exact (k _).2.1 ⟨q.1, x, b.small _ (pos_of_mul_pos_left (y.trans_le' (Nat.cast_nonneg _)) (Nat.cast_nonneg _))⟩ q.2
    (Nat.lt_ceil.2 (y.trans_le (by grw [u])))

end SteinbergRankThree.Coordinates
