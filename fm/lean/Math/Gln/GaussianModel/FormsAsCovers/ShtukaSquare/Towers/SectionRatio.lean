import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Automorphisms
import Gln.GaussianModel.AllRanks.Variety.Cover.Sequence

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F J σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} [NeZero d] {X : Tower K F late σ d} {t : σ → ℚ} {ε : ℝ}
namespace Tower

variable (X) in
def IsRatio (t : σ → ℝ) (ε : ℝ) (a : F) : Prop := ∃ s ∈ X.𝒜 t, ∃ q ∈ X.𝒜 t, IsUnit s ∧ ‖ev (UltraPower.diag late a) * od s - q‖ ≤ ε

theorem Terms.mk_mem {s : ℕ → F} (h : X.Terms late 0 fun n => {s n}) : UltraPower.mk late s ∈ X.𝒜 0 :=
  X.mem_of_rat fun t p => X.mk_im_le fun ε q => by simpa only [zero_add, approx_rat] using h p q

theorem sample_mem (p : Pos t) {c} (m : c ∈ X.scalars t) {s : ℕ → F} (h : ∀ᶠ n in late, ∃ g : 𝔖, s n ∈ span Kᵐᵒᵖ ((g • ·) '' X.pad t n ∪ {c})) : UltraPower.mk late s ∈ X.𝒜 (real t) :=
  X.mem_of_rat fun e z => X.mk_im_le fun ε q => (h.and (X.mul p z q)).mono fun n ⟨⟨g, h⟩, k⟩ => (k.and (X.smul z m)).mono fun i ⟨k, l⟩ => by
    simp only [approx_add, approx_rat]
    refine (excess_le_of_span (tens_subset_span (singleton_subset_iff.2 h) subset_span) subset_span).trans ?_
    rw [union_tens]; refine (excess_union ..).trans ?_
    rwa [excess_tens_copy, excess_eq_zero (S := tens {c} _), add_zero]
    refine tens_subset.2 ?_
    rintro b rfl s j; exact subset_span ⟨_, l ⟨s, j, rfl⟩, by rw [map_mul, (X.scalar m).odd_eq_self, (X.scalar m).ev_eq]⟩

theorem exists_precision [Serves K F] (z : 0 < ε) : ∃ θ > 0, ∀ {t w a}, Pos t → 0 < w → w ≤ X.v * monomial d t →
    (∀ᶠ i in late, excess K (X.κ i * w) (tens {a} (X.pad t i)) (od '' X.pad t i) < θ) → X.IsRatio (real t) ε a := by
  have z := div_pos z three_pos
  obtain ⟨m, lm⟩ := exists_nat_one_div_lt z
  obtain ⟨θ, θ0, lθ⟩ := exists_pos_mul_lt z (m + 1 + 1)
  refine ⟨θ, θ0, fun {t w a} p w0 lw k => ?_⟩
  obtain ⟨c, mem⟩ := X.nonempty p
  have C := X.scalar mem
  obtain ⟨b, B, inv⟩ := C.exists_inv
  rw [(B.commute c).eq] at inv
  have : ∀ᶠ i in late, ∃ s : F × F, ((∃ g : 𝔖, s.1 ∈ span Kᵐᵒᵖ ((g • ·) '' X.pad t i ∪ {c})) ∧ ∃ g : 𝔖, s.2 ∈ span Kᵐᵒᵖ ((g • ·) '' X.pad t i ∪ {c})) ∧ IsUnit s.1 ∧
      ‖ev a * od s.1 - s.2‖ ≤ ε := by
    filter_upwards [k, stable_lower (X.stable p) w0 lw (sub_lt_self 1 z)] with i k full
    have f := (X.finite t i).image (b * ·)
    obtain ⟨s, j, u, g, y, ny, h⟩ := exists_unit_denominator (K := K) (θ := θ) (finite_singleton a) f f (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) w0)
      (by rwa [B.tens_right, B.odd_image_mul, B.excess_eq]) m.succ_pos
    obtain ⟨q, x, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (h _ rfl)
    rw [← B.excess_eq, image_empty] at full
    replace j := Submodule.apply_mem_span_image_of_mem_span (lmul K c) j
    replace x := Submodule.apply_mem_span_image_of_mem_span (lmul K c) x
    simp only [image_union, image_image, image_one, lmul_apply, smul_mul', B.fixed, ← mul_assoc, inv, one_mul, mul_one] at j x
    refine ⟨(c * s, c * q), ⟨⟨1, by simpa only [one_smul]⟩, g, Submodule.span_mono subset_union_left x⟩, C.1.mul u, ?_⟩
    rw [map_mul, C.odd_eq_self, ← (C.commute _).left_comm, ← e, mul_add, add_sub_cancel_left, ← mul_assoc]
    rw [one_div] at lm; push_cast at ny; linarith [rank_mul_le_mid c y w]
  obtain ⟨s, k⟩ := this.choice
  refine ⟨_, sample_mem p mem (k.mono fun _ h => h.1.1), _, sample_mem p mem (k.mono fun _ h => h.1.2),
    isUnit_iff_rank.2 (tendsto_nhds_unique (UltraPower.tendsto_rank late _) (tendsto_nhds_of_eventually_eq (k.mono fun _ h => isUnit_iff_rank.1 h.2.1))), ?_⟩
  rw [show UltraPower.diag late a = .mk late fun _ => a from rfl, ev_mk, oddEmbedding_mk, ← map_mul, ← map_sub]
  exact le_of_tendsto (UltraPower.tendsto_rank late _) (k.mono fun _ h => h.2.2)

theorem Terms.isRatio [Serves K F] {l : Filter J} {a : J → F} (h : X.Terms l 0 fun n => {a n}) (p : Pos t) (z : 0 < ε) : ∀ᶠ n in l, X.IsRatio (real t) ε (a n) := by
  obtain ⟨θ, θ0, k⟩ := exists_precision (X := X) z
  have w0 := lt_min (mul_pos X.v_pos (p.monomial d)) one_pos
  refine (h p (half_pos (mul_pos w0 θ0))).mono fun n h => k p w0 (min_le_left ..) (h.mono fun i h => ?_)
  refine lt_of_mul_lt_mul_left ((mul_excess_le w0 (min_le_right ..) _).trans_lt ?_) w0.le
  rw [zero_add] at h; rw [one_mul, mul_one]; linarith [mul_pos w0 θ0]

omit [NeZero d] in
theorem IsRatio.map {γ : F →ₒ F} {t t' a} (h : ∀ s ∈ X.𝒜 t, UltraPower.map late γ s ∈ X.𝒜 t') : X.IsRatio t ε a → X.IsRatio t' ε (γ a)
  | ⟨s, i, q, j, u, l⟩ => ⟨_, h s i, _, h q j, u.map _, by
    rw [← UltraPower.map_diag, ← map_ev (UltraPower.map late γ), ← map_oddEmbedding (UltraPower.map late γ), ← map_mul, ← map_sub]; exact (norm_hom (UltraPower.map late γ).toRingHom _).trans_le l⟩

end Tower
end FormsAsCovers.Blur.True
