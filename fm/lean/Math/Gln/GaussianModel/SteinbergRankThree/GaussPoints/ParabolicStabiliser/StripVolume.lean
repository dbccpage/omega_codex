import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.OrdinaryReductions
import Gln.GaussianModel.SteinbergRankThree.Frames.HaarMeasure
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile

namespace SteinbergRankThree.Gauss.Parabolic
open Filter Topology MeasureTheory Maass
open scoped Pointwise

variable [Datum] {p : ℕ} [Fact p.Prime] (s : Split ℚ_[p]) {V : Set G}

theorem eventually_strip (v : V ∈ 𝓝 1) : ∀ᶠ a : (ℚ_[p] × ℚ_[p]) × G in 𝓝 (0, 1), ∀ j : ℕ,
    unip s (((p : ℚ_[p]) ^ 3) ^ j * a.1.1 - s.slAt a.2 1 0 / s.slAt a.2 0 0) (((p : ℚ_[p]) ^ 3) ^ j * a.1.2 - s.slAt a.2 2 0 / s.slAt a.2 0 0) * a.2 ∈
      strip s V j := by
  let l : Filter (((ℚ_[p] × ℚ_[p]) × G) × ℕ) := 𝓝 (0, 1) ×ˢ ⊤
  have t : Tendsto Prod.fst l (𝓝 (0, 1)) := tendsto_fst
  have entry (i k) : Tendsto (fun a => s.slAt a.1.2 i k) l (𝓝 ((1 : M3 ℚ_[p]) i k)) := by
    simpa only [map_one] using! ((continuous_entry (s := s) i k).tendsto _).comp t.snd_nhds
  have small {f : _ → ℚ_[p]} (h : Tendsto f l (𝓝 0)) : Tendsto (fun a => ((p : ℚ_[p]) ^ 3) ^ a.2 * f a) l (𝓝 0) :=
    squeeze_zero_norm (fun a => (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (by
      rw [← pow_mul, norm_pow]; exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le))) (tendsto_zero_iff_norm_tendsto_zero.1 h)
  have ratio (i) (n : i ≠ 0) : Tendsto (fun a => s.slAt a.1.2 i 0 / s.slAt a.1.2 0 0) l (𝓝 0) := by
    simpa only [Matrix.one_apply_ne n, zero_div] using! (entry i 0).div (entry 0 0) (by simp)
  have w := (((continuous_unip (s := s) continuous_fst continuous_snd).tendsto _).comp
    (((small t.fst_nhds.fst_nhds).sub (ratio 1 (by decide))).prodMk_nhds ((small t.fst_nhds.snd_nhds).sub (ratio 2 (by decide))))).mul t.snd_nhds
  simp only [Function.comp, sub_self, unip_zero, one_mul] at w
  obtain ⟨m, -, u, -, e⟩ := tendsto_conj (s := s) (j := fun a => a.2) w fun i k z => by
    have mul (x y g i k) : s.slAt (unip s x y * g) i k = ![0, x, y] i * s.slAt g 0 k + s.slAt g i k := by
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, val_unip]; generalize s.slAt g = M
      fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [mul]
    have n := prime_ne (p := p)
    have corner := (entry 0 0).eventually_ne (b₂ := 0) (by simp)
    obtain ⟨e, rfl, d⟩ | ⟨e, rfl, rfl | rfl⟩ : wt i k = 1 ∧ i = 0 ∧ 0 ≠ k ∨ wt i k = -1 ∧ k = 0 ∧ (i = 1 ∨ i = 2) := by revert i k; decide
    · simpa [e] using small (Matrix.one_apply_ne (α := ℚ_[p]) d ▸ entry 0 k)
    · refine (zero_mul (M₀ := ℚ_[p]) _ ▸ t.fst_nhds.fst_nhds.mul (entry 0 0)).congr' (corner.mono fun a => ?_)
      dsimp only; generalize s.slAt a.1.2 = M; intro h; simp [e]; field_simp; ring
    · refine (zero_mul (M₀ := ℚ_[p]) _ ▸ t.fst_nhds.snd_nhds.mul (entry 0 0)).congr' (corner.mono fun a => ?_)
      dsimp only; generalize s.slAt a.1.2 = M; intro h; simp [e]; field_simp; ring
  exact mem_prod_top.1 ((w.eventually_mem v).and (u.eventually_mem (e (one_mem _) ▸ v)))

theorem exists_cover (v : V ∈ 𝓝 1) :
    ∃ e, ∀ᶠ g in 𝓝 1, ∀ j, ∃ x : Fin (p ^ (3 * j + e)) × Fin (p ^ (3 * j + e)), (unip s x.1.1 x.2.1)⁻¹ * g ∈ strip s V j := by
  have near := eventually_strip s v
  rw [nhds_prod_eq, eventually_prod_iff] at near
  obtain ⟨A, a, B, b, h⟩ := near
  simp only [Prod.forall] at h
  obtain ⟨r, pos, ball⟩ := Metric.mem_nhds_iff.1 a
  obtain ⟨e, lt⟩ := PadicInt.exists_pow_neg_lt p pos
  have digits (i) (n : i ≠ 0) : ∀ᶠ g in 𝓝 (1 : G), ∀ j, ∃ (x : Fin (p ^ (3 * j + e))) (z : ℚ_[p]), ‖z‖ < r ∧
      -(x.1 : ℚ_[p]) = ((p : ℚ_[p]) ^ 3) ^ j * z - s.slAt g i 0 / s.slAt g 0 0 := by
    filter_upwards [(((continuous_entry (s := s) i 0).tendsto 1).div ((continuous_entry (s := s) 0 0).tendsto 1) (by simp)).norm.eventually_le_const
      (u := 1) (by simp [n])] with g l j
    obtain ⟨t, val⟩ : ∃ t : ℤ_[p], s.slAt g i 0 / s.slAt g 0 0 = t := ⟨⟨_, l⟩, rfl⟩
    obtain ⟨z, h⟩ := Ideal.mem_span_singleton.1 (t.appr_spec (3 * j + e))
    refine ⟨⟨_, t.appr_lt _⟩, (p : ℚ_[p]) ^ e * z, ?_, ?_⟩
    · rw [norm_mul, Padic.norm_p_pow]; exact (mul_le_of_le_one_right (by positivity) z.2).trans_lt lt
    · have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) h
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at this
      rw [val]; linear_combination this
  refine ⟨e, ?_⟩
  filter_upwards [b, digits 1 (by decide), digits 2 (by decide)] with g m x y j
  obtain ⟨x, z, a, b⟩ := x j
  obtain ⟨y, w, c, d⟩ := y j
  have := h z w (ball (mem_ball_zero_iff.2 (by rw [Prod.norm_mk]; exact max_lt a c))) m j
  exact ⟨(x, y), by dsimp only; rwa [unip_inv, b, d]⟩

omit [Datum] in
theorem le_area_of_cover {H : HaarGroup} {I : Type} [Fintype I] (g : I → H) {χ : Profile H} {C : Set H} {c : ℝ} (pos : 0 < c)
    (h : ∀ u ∈ C, ∃ i, c ≤ χ (g i * u)) : c ^ 2 * volume.real C ≤ Fintype.card I * χ.area := by
  have int : Integrable fun u => χ u ^ 2 :=
    Divisor.integrable_sq χ
  have fin := (int.measure_ge_lt_top (pow_pos pos 2)).ne
  have : C ⊆ ⋃ i, (g i * ·) ⁻¹' {u | c ^ 2 ≤ χ u ^ 2} := fun u m => Set.mem_iUnion.2 ((h u m).imp fun _ l => pow_le_pow_left₀ pos.le l 2)
  have le := (measure_mono (μ := volume) this).trans (measure_iUnion_fintype_le ..)
  simp only [measure_preimage_mul, Finset.sum_const, nsmul_eq_mul] at le
  grw [measureReal_def, ENNReal.toReal_mono (by finiteness) le, Divisor.area,
    ← mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) int (c ^ 2)]
  simp [measureReal_def, mul_left_comm]

theorem exists_le_area {ψ : Profile 𝔾} (pos : 0 < ψ 1) : ∃ m > 0, ∀ (j : ℕ) (χ : Profile 𝔾),
    (∀ u, (p : ℝ) ^ (3 * j) * min (ψ (G.toGt u)) (ψ (G.toGt (slopeAt s ^ j * u * (slopeAt s ^ j)⁻¹))) ≤ χ (G.toGt u)) → m ≤ χ.area := by
  obtain ⟨e, cover⟩ := exists_cover s (V := {u | ψ 1 / 2 ≤ ψ (G.toGt u)})
    (((ψ.continuous.tendsto _).comp (G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _))).eventually_const_le (half_lt_self pos))
  obtain ⟨C, nbd, sub, cpt⟩ := local_compact_nhds (G.isOpenEmbedding_toGt.isOpenMap.image_mem_nhds cover)
  have big : 0 < volume.real C := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ nbd).ne' cpt.measure_ne_top
  have q : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨_, mul_pos (pow_pos (div_pos (half_pos pos) (pow_pos q e)) 2) big, fun j χ h => ?_⟩
  have := le_area_of_cover (H := 𝔾) (χ := χ) (C := C) (fun x : Fin (p ^ (3 * j + e)) × Fin (p ^ (3 * j + e)) => G.toGt (unip s x.1.1 x.2.1)⁻¹)
    (mul_pos (pow_pos q (3 * j)) (half_pos pos)) fun _ m => by
      obtain ⟨g, k, rfl⟩ := sub m
      obtain ⟨x, a, b⟩ := k j
      exact ⟨x, (mul_le_mul_of_nonneg_left (le_min a b) (pow_pos q _).le).trans ((h _).trans_eq (congrArg χ (map_mul G.toGt ..)))⟩
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ this) (by simp [pow_pos q])
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  rw [← mul_assoc]; congr 1; field_simp; ring

end SteinbergRankThree.Gauss.Parabolic
