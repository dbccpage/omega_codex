import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.Descent
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.RatioField
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SymmetricSubsequence

namespace FormsAsCovers.Blur.True.Tower
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F J σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} {U : Ultrafilter J} {X₀ : Tower K F U σ d} {X : Tower K F late σ d} {a t : σ → ℚ} {ε : ℝ}

theorem Above.exists_tower_above_excess_le (h : X₀.Above X) (count : ∀ a, (X₀.scalars a).Countable) {N} (k : ∀ᶠ i in U, excess K (X₀.κ i) (tens N (X₀.pad t i)) (od '' X₀.pad (a + t) i) ≤ ε) :
    ∃ Y : Tower K F late σ d, Y.Above X ∧ Y.v = X₀.v ∧ ∀ᶠ i in late, excess K (Y.κ i) (tens N (Y.pad t i)) (od '' Y.pad (a + t) i) ≤ ε := by
  let P (b : (σ → ℚ) × (σ → ℚ) × ℕ × ℚ) (i) := excess K (X₀.κ i) (tens (X.pad b.1 b.2.2.1) (X₀.pad b.2.1 i)) (od '' X₀.pad (b.1 + b.2.1) i) ≤ b.2.2.2
  obtain ⟨Y, f, pad, κ, v, scalars, -, rel⟩ := X₀.exists_sequence count (α := Empty) (γ := Empty.elim) (c := Empty.elim) (h := Empty.rec) (p := Empty.rec) Empty.rec
    fun b => .of_forall fun _ => k.and ((eventually_imp_distrib_left (q := P b)).2 id)
  simp only [eventually_const] at rel
  refine ⟨Y, ⟨fun {a} p t ε q z => ?_, scalars ▸ h.scalars⟩, v, (rel 0).mono fun i h => by simpa only [pad, κ, comp_apply] using h.1⟩
  obtain ⟨η, z, l⟩ := exists_pos_rat_lt z
  exact (h.terms p q (Rat.cast_pos.2 z)).mono fun n h => (rel (a, t, n, η)).mono fun i k => by simpa only [pad, κ, comp_apply] using le_trans (k.2 h) l.le

variable (X) in
def IsQuot (a e : σ → ℝ) (ε : ℝ) (s : UltraPower F late) : Prop := ∃ τ ∈ X.𝒜 e, ∃ β ∈ X.𝒜 (a + e), IsUnit τ ∧ ‖s * τ - β‖ ≤ ε

omit [Fintype σ] in
theorem real_add_real (a t : σ → ℚ) : real a + real t = real (a + t) := by ext; simp [real]

variable [Serves K F] [NeZero d]

theorem od_mem_graded_piece {s a} (m : s ∈ X.𝒜 a) : od s ∈ X.𝒜 a := let ⟨g, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.odd s; mem_of_eq_of_mem e (smul_mem_𝒜 g m)

theorem exists_quot (p' : Pos a) (p : Pos t) (z : 0 < ε) {v : ℝ} (v0 : 0 < v) : ∃ θ > 0, ∀ (X : Tower K F late σ d) s, X.v = v →
    (∀ᶠ i in late, excess K (X.κ i) (tens {s} (X.pad t i)) (od '' X.pad (a + t) i) ≤ θ) → X.IsQuot (real a) (real t) ε (ev (UltraPower.diag late s)) := by
  have z := div_pos z three_pos
  obtain ⟨m, lm⟩ := exists_nat_one_div_lt z
  obtain ⟨θ, θ0, lθ⟩ := exists_pos_mul_lt z (m + 1 + 1)
  obtain ⟨w, w0, lw, w1⟩ : ∃ w > 0, w ≤ v * monomial d t ∧ w ≤ 1 := ⟨_, lt_min (mul_pos v0 (p.monomial d)) one_pos, min_le_left .., min_le_right ..⟩
  refine ⟨_, half_pos (mul_pos w0 θ0), fun X r e k => ?_⟩
  subst e
  obtain ⟨c, mem⟩ := X.nonempty p
  obtain ⟨c', mem'⟩ := X.nonempty (p'.add p)
  have C := X.scalar mem
  obtain ⟨b, B, inv⟩ := C.exists_inv
  rw [(B.commute c).eq] at inv
  have : ∀ᶠ i in late, ∃ s : F × F, ((∃ g : 𝔖, s.1 ∈ span Kᵐᵒᵖ ((g • ·) '' X.pad t i ∪ {c})) ∧ ∃ g : 𝔖, s.2 ∈ span Kᵐᵒᵖ ((g • ·) '' X.pad (a + t) i ∪ {c'})) ∧ IsUnit s.1 ∧
      ‖ev r * od s.1 - s.2‖ ≤ ε := by
    filter_upwards [k, stable_lower (X.stable p) w0 lw (sub_lt_self 1 z)] with i k full
    obtain ⟨s, j, u, g, y, ny, h⟩ := exists_unit_denominator (K := K) (θ := θ) (finite_singleton r) ((X.finite t i).image (b * ·)) ((X.finite (a + t) i).image (b * ·))
      (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) w0) (by
        rw [B.tens_right, B.odd_image_mul, B.excess_eq]
        refine lt_of_mul_lt_mul_left ((mul_excess_le w0 w1 _).trans_lt ?_) w0.le
        rw [one_mul, mul_one]; linarith [mul_pos w0 θ0]) m.succ_pos
    obtain ⟨q, x, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (h _ rfl)
    rw [← B.excess_eq, image_empty] at full
    replace j := Submodule.apply_mem_span_image_of_mem_span (lmul K c) j
    replace x := Submodule.apply_mem_span_image_of_mem_span (lmul K c) x
    simp only [image_union, image_image, image_one, lmul_apply, smul_mul', B.fixed, ← mul_assoc, inv, one_mul, mul_one] at j x
    refine ⟨(c * s, c * q), ⟨⟨1, by simpa only [one_smul]⟩, g, Submodule.span_mono subset_union_left x⟩, C.1.mul u, ?_⟩
    rw [map_mul, C.odd_eq_self, ← (C.commute _).left_comm, ← e, mul_add, add_sub_cancel_left, ← mul_assoc]
    rw [one_div] at lm; push_cast at ny; linarith [rank_mul_le_mid c y w]
  obtain ⟨s, k⟩ := this.choice
  refine ⟨_, od_mem_graded_piece (sample_mem p mem (k.mono fun _ h => h.1.1)), _, real_add_real a t ▸ sample_mem (p'.add p) mem' (k.mono fun _ h => h.1.2),
    (isUnit_iff_rank.2 (tendsto_nhds_unique (UltraPower.tendsto_rank late _) (tendsto_nhds_of_eventually_eq (k.mono fun _ h => isUnit_iff_rank.1 h.2.1)))).map od, ?_⟩
  rw [show UltraPower.diag late r = .mk late fun _ => r from rfl, ev_mk, oddEmbedding_mk, ← map_mul, ← map_sub]
  exact le_of_tendsto (UltraPower.tendsto_rank late _) (k.mono fun _ h => h.2.2)

omit [Serves K F] in
theorem Rk_quot {s τ a e} (m : τ ∈ X.𝒜 e) (u : IsUnit τ) (k : s * τ ∈ X.𝒜 (a + e)) (t) : Rk (X.im s t) (X.Γ (a + t)) ≤ .ofReal (X.len t - X.len (t - e)) :=
  (Rk.anti_right (by simpa only [add_add_sub_cancel] using X.mem_𝒜.1 k (t - e))).trans (X.Rk_unit m u s t)

omit [Serves K F] in
theorem IsQuot.eventually {e s} (h : X.IsQuot (real a) e ε (ev (UltraPower.diag late s))) (p : 0 < ε) (thin : X.len (real t) - X.len (real t - e) ≤ ε) :
    ∀ᶠ i in late, excess K (X.κ i) (tens {s} (X.pad t i)) (od '' X.pad (a + t) i) ≤ 5 * ε := by
  obtain ⟨_, m, q, j, ⟨τ, rfl⟩, l⟩ := h
  obtain ⟨r, eq⟩ := UltraPower.mk_surjective late (q * τ⁻¹.1)
  have near : ∀ᶠ n in late, ‖ev s - r n‖ ≤ 2 * ε := (UltraPower.tendsto_rank late ((fun _ => ev s) - r)).eventually_le_const <| by
    rw [← rank_mul_unit τ.isUnit, map_sub, eq, sub_mul, Units.inv_mul_cancel_right, ← ev_mk]; exact l.trans_lt (by linarith)
  have : Rk (X.image (fun _ : Unit => .mk late r) fun _ => real t) (X.image (fun _ : Unit => .mk late 1) fun _ => real (a + t)) ≤ .ofReal ε := by
    rw [image_unit, image_unit, map_one, im_one, eq, ← real_add_real]
    exact (Rk_quot m τ.isUnit (by rwa [Units.inv_mul_cancel_right]) _).trans (ENNReal.ofReal_le_ofReal thin)
  obtain ⟨n, near, h⟩ := (near.and ((X.Rk_le_iff p.le).1 this _ p)).exists
  refine h.mono fun i h => ?_
  simp only [row, iUnion_const, approx_rat, Pi.one_apply, singleton_one, one_tens] at h
  obtain ⟨g, e : ev s = _⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even s
  rw [← excess_tens_copy g, image_singleton, ← e]
  refine (excess_triangle ..).trans ((add_le_add (excess_le_norm (y := ev (ev s - r n)) (tens_subset.2 ?_)) (h.excess (by positivity))).trans ?_)
  · rintro _ rfl x m
    exact Submodule.mem_sup.2 ⟨_, subset_span (mul_mem_tens rfl m), _, ⟨od x, rfl⟩, by rw [map_sub]; noncomm_ring⟩
  obtain ⟨g, e : ev _ = _⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even (ev s - r n)
  rw [e, rank_smul]; linarith

variable (X) in
def IsRational (s : F) : Prop := ∀ ε > 0, ∃ t, X.IsRatio t ε s

theorem Above.descend [Nonempty σ] (h : X₀.Above X) (v : X₀.v = X.v) (count : ∀ a, (X₀.scalars a).Countable) (p : Pos a) (t) (z : 0 < ε) : ∃ e, Pos e ∧ ∃ θ > 0,
    ∀ c ∈ X.scalars a, ∀ s, X.IsRational s → (∀ᶠ i in U, excess K (X₀.κ i) (tens {c * s} (X₀.pad e i)) (od '' X₀.pad (a + e) i) ≤ θ) →
      ∀ᶠ i in late, excess K (X.κ i) (tens {c * s} (X.pad t i)) (od '' X.pad (a + t) i) ≤ ε := by
  obtain ⟨e, e0, thin⟩ := X.exists_thin (ε := ε / 5) (real t) (by positivity)
  obtain ⟨e₀, p₀, δ, δ0, down⟩ := X.descent (e := real e) (ε := ε / 15) (real a) (fun j => Rat.cast_pos.2 (e0 j)) (by positivity)
  obtain ⟨θ, θ0, quot⟩ := exists_quot (K := K) (F := F) (d := d) p p₀ (half_pos δ0) X.v_pos
  refine ⟨e₀, p₀, θ, θ0, fun c mc s ratio k => ?_⟩
  obtain ⟨Y, above, v', k⟩ := h.exists_tower_above_excess_le count k
  obtain ⟨τ, mτ, β, mβ, unit, near⟩ := quot Y _ (v'.trans v) k
  obtain ⟨b, r, mr, q, mq, u, l⟩ := ratio (min (δ / 2) (ε / 15)) (by positivity)
  have C := isScalar_mk (c := fun _ => c) (.of_forall fun _ => X.scalar mc)
  replace mq := X.mul_mem mq (X.scalar_mem (c := fun _ => c) (a := real a) (.of_forall fun n => (approx_rat a n).symm ▸ mc))
  replace l : ‖od r * ev (UltraPower.diag late (c * s)) - q * UltraPower.mk late fun _ => c‖ ≤ min (δ / 2) (ε / 15) := by
    rwa [← (commute_evenEmbedding_oddEmbedding ..).eq, map_mul, map_mul, show UltraPower.diag late c = .mk late fun _ => c from rfl, C.ev_eq, ← (C.commute q).eq, mul_assoc, ← mul_sub, rank_unit_mul C.1]
  rw [← mul_div_cancel₀ ε (b := 5) (by simp)]
  refine IsQuot.eventually ?_ (by positivity) thin
  generalize ev (UltraPower.diag late (c * s)) = s at l near
  generalize (q * UltraPower.mk late fun _ => c) = q at l mq
  have diff (τ β) : |‖s * τ - β‖ - ‖q * τ - od r * β‖| ≤ min (δ / 2) (ε / 15) := by
    rw [← rank_unit_mul (u.map od) (s * τ - β)]
    exact (abs_norm_sub_norm_le ..).trans (le_of_eq_of_le (congrArg _ (by noncomm_ring)) ((rank_mul_le_left _ τ).trans l))
  obtain ⟨τ, mτ, β, mβ, rank, near⟩ := down Y above (v'.trans v) b q mq _ (od_mem_graded_piece mr) τ mτ β mβ unit (by linarith [abs_le.1 (le_min_iff.1 (diff τ β)).1])
  obtain ⟨x, m⟩ := X.nonempty e0
  have D := isScalar_mk (c := fun _ => x) (.of_forall fun _ => X.scalar m)
  replace m := X.scalar_mem (c := fun _ => x) (a := real e) (.of_forall fun n => (approx_rat e n).symm ▸ m)
  obtain ⟨x, eq⟩ := D.1
  obtain ⟨γ, small, u⟩ := exists_isUnit_add (UltraPower K late) (x⁻¹.1 * τ)
  refine ⟨τ + x * emb _ _ γ, add_mem mτ (by simpa only [add_zero, eq] using X.mul_mem m (X.const_mem γ)), β, mβ, by simpa only [mul_add, Units.mul_inv_cancel_left] using x.isUnit.mul u, ?_⟩
  grw [mul_add, add_sub_right_comm, norm_add_le, rank_mul_le_right, rank_mul_le_right, OpHom.rank_map]
  linarith [abs_le.1 (le_min_iff.1 (diff τ β)).2, show ‖x⁻¹.1 * τ‖ = ‖τ‖ by rw [rank_unit_mul x⁻¹.isUnit]]

theorem Widens.exists_narrow [Nonempty σ] {P} (h : X.Widens P) (count : ∀ a, (X.scalars a).Countable) (p : Pos a) (t) (z : 0 < ε) : ∃ δ > 0, ∀ N, P δ N → ∀ C ⊆ X.scalars a, C.Finite →
    ∀ c ∈ X.scalars a, ∀ s, X.IsRational s → ∀ g : 𝔖, c * g • s ∈ span Kᵐᵒᵖ (C * N) → ∀ᶠ i in late, excess K (X.κ i) (tens {c * s} (X.pad t i)) (od '' X.pad (a + t) i) ≤ ε := by
  obtain ⟨J, U, X₀, above, v, eq, h⟩ := h
  obtain ⟨e, q, θ, z, down⟩ := above.descend v (eq ▸ count) p t z
  obtain ⟨δ, z, h⟩ := h a e θ p q z
  refine ⟨δ, z, fun N n C sub fin c mc s r g m => down c mc s r ((h N n C sub fin).mono fun i => le_trans ?_)⟩
  rw [← excess_tens_copy g]
  exact excess_le_of_span (tens_subset_span (by simpa only [image_singleton, smul_mul', (X.scalar mc).fixed, singleton_subset_iff] using! m) subset_span) subset_span

end FormsAsCovers.Blur.True.Tower
