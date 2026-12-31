import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.Ratios
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ApproximateInclusions

noncomputable section
namespace FormsAsCovers.Blur.True.Tower
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F J ι σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} {X : Tower K F late σ d} {a w : σ → ℚ} {ε : ℝ} {l : Filter J}

theorem Terms.mono {N N' : J → Set F} (h : X.Terms l a N) (sub : ∀ n, N' n ⊆ span Kᵐᵒᵖ (N n)) : X.Terms l a N' := fun _ _ p q =>
  (h p q).mono fun n h => h.mono fun _ => (excess_le_of_span (tens_subset_span (sub n) subset_span) subset_span).trans

theorem Terms.union {N N' : J → Set F} (h : X.Terms l a N) (k : X.Terms l a N') : X.Terms l a fun n => N n ∪ N' n := fun t ε p q =>
  ((h p (half_pos q)).and (k p (half_pos q))).mono fun n h => (h.1.and h.2).mono fun i h => by
    rw [union_tens]; exact (excess_union ..).trans (by linarith [h.1, h.2])

theorem terms_range [Finite ι] {z : ι → J → F} (h : ∀ j, X.Terms l a fun n => {z j n}) : X.Terms l a fun n => range (z · n) := by
  simp only [← image_univ]
  refine (toFinite univ).induction_on _ (motive := fun S _ => X.Terms l a fun n => (z · n) '' S)
    (fun _ _ _ q => .of_forall fun _ => .of_forall fun _ => (excess_eq_zero (by simp)).trans_le q.le) fun {j _} _ _ k => ?_
  simpa only [image_insert_eq, singleton_union] using (h j).union k

variable [Serves K F]

theorem exists_common {c} (mem : c ∈ X.scalars w) (p : Pos w) (z : 0 < ε) : ∃ θ > 0, ∀ᶠ i in late, ∀ N B : Set F, N.Finite → B.Finite →
    excess K (X.κ i) (tens N (X.pad w i)) (od '' B) ≤ θ → ∃ s ∈ span Kᵐᵒᵖ (X.pad w i ∪ {c}), IsUnit s ∧ ∃ (g : 𝔖) (y : F), ‖y‖ ≤ ε ∧
      ∀ z ∈ N, ∃ q ∈ span Kᵐᵒᵖ ((g • ·) '' B), y ∣ ev z * od s - q := by
  have z := div_pos z three_pos
  obtain ⟨m, lm⟩ := exists_nat_one_div_lt z
  obtain ⟨θ, θ0, lθ⟩ := exists_pos_mul_lt z (m + 1 + 1)
  have w0 := lt_min (mul_pos X.v_pos (p.monomial d)) one_pos
  have C := X.scalar mem
  obtain ⟨b, S, inv⟩ := C.exists_inv
  rw [(S.commute c).eq] at inv
  refine ⟨_, half_pos (mul_pos w0 θ0), (stable_lower (X.stable p) w0 (min_le_left ..) (sub_lt_self 1 z)).mono fun i full N B fN fB k => ?_⟩
  obtain ⟨s, j, u, g, y, ny, h⟩ := exists_unit_denominator (K := K) (θ := θ) fN ((X.finite w i).image (b * ·)) (fB.image (b * ·))
    (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) w0) (by
      rw [S.tens_right, S.odd_image_mul, S.excess_eq]
      refine lt_of_mul_lt_mul_left ((mul_excess_le w0 (min_le_right ..) _).trans_lt ?_) w0.le
      rw [one_mul, mul_one]; linarith [mul_pos w0 θ0]) m.succ_pos
  rw [← S.excess_eq, image_empty] at full
  replace j := Submodule.apply_mem_span_image_of_mem_span (lmul K c) j
  simp only [image_union, image_image, image_one, lmul_apply, ← mul_assoc, inv, one_mul, mul_one, image_id'] at j
  refine ⟨c * s, j, C.1.mul u, g, c * y, by rw [one_div] at lm; push_cast at ny; linarith [rank_mul_le_right c y], fun z mz => ?_⟩
  obtain ⟨q, x, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (h z mz)
  replace x := Submodule.apply_mem_span_image_of_mem_span (lmul K c) x
  simp only [image_image, lmul_apply, smul_mul', S.fixed, ← mul_assoc, inv, one_mul] at x
  exact ⟨c * q, x, w, by rw [map_mul, C.odd_eq_self, ← (C.commute _).left_comm, ← e, mul_add, add_sub_cancel_left, ← mul_assoc]⟩

omit [Consts K F] [Serves K F] in
theorem isUnit_mk {s : ℕ → F} (h : ∀ᶠ n in late, IsUnit (s n)) : IsUnit (UltraPower.mk late s) :=
  isUnit_iff_rank.2 (tendsto_nhds_unique (UltraPower.tendsto_rank late _) (tendsto_nhds_of_eventually_eq (h.mono fun _ => isUnit_iff_rank.1)))

variable [NeZero d]

theorem Terms.exact {N : J → Set F} (h : X.Terms l a N) (fin : ∀ n, (N n).Finite) (p : Pos w) (pa : Pos (a + w)) (z : 0 < ε) : ∀ᶠ n in l, ∃ s ∈ X.𝒜 (real w),
    IsUnit s ∧ ∃ y : UltraPower F late, ‖y‖ ≤ ε ∧ ∀ z ∈ N n, ∃ q ∈ X.𝒜 (real (a + w)), y ∣ ev (UltraPower.diag late z) * od s - q := by
  obtain ⟨c, mem⟩ := X.nonempty p
  obtain ⟨c', mem'⟩ := X.nonempty pa
  obtain ⟨θ, θ0, k⟩ := exists_common mem p z
  refine (h p θ0).mono fun n h => ?_
  have all := k.and h
  choose! s m u g y ny q mq v e using fun i (h : i ∈ {i | (∀ N B : Set F, N.Finite → B.Finite → excess K (X.κ i) (tens N (X.pad w i)) (od '' B) ≤ θ →
    ∃ s ∈ span Kᵐᵒᵖ (X.pad w i ∪ {c}), IsUnit s ∧ ∃ (g : 𝔖) (y : F), ‖y‖ ≤ ε ∧ ∀ z ∈ N, ∃ q ∈ span Kᵐᵒᵖ ((g • ·) '' B), y ∣ ev z * od s - q) ∧
      excess K (X.κ i) (tens (N n) (X.pad w i)) (od '' X.pad (a + w) i) ≤ θ}) => h.1 _ _ (fin n) (X.finite ..) h.2
  refine ⟨.mk late s, sample_mem p mem (all.mono fun i h => ⟨1, by simpa only [one_smul, image_id'] using m i h⟩), isUnit_mk (all.mono u), .mk late y,
    le_of_tendsto (UltraPower.tendsto_rank late _) (all.mono ny), fun z mz => ⟨.mk late (q · z),
      sample_mem pa mem' (all.mono fun i h => ⟨g i, Submodule.span_mono subset_union_left (mq i h z mz)⟩), .mk late (v · z), ?_⟩⟩
  rw [show UltraPower.diag late z = .mk late fun _ => z from rfl, ev_mk, oddEmbedding_mk, ← map_mul, ← map_sub, ← map_mul]
  exact mk_congr (all.mono fun i h => e i h z mz)

omit [Serves K F] in
theorem terms_of_mem {z : ℕ → F} (h : UltraPower.mk late z ∈ X.𝒜 (real a)) : X.Terms late a fun n => {z n} := fun t ε _ p => by
  have := (X.Rk_le_iff (s := fun _ : Unit => z) (s' := fun (_ : Unit) _ => 1) (t := fun _ => real t) (t' := fun _ => real (a + t)) le_rfl).1 (by
    rw [X.image_unit, X.image_unit, ← Pi.one_def, map_one, X.im_one, ← real_add_real, Rk.eq_zero (X.mem_𝒜.1 h _)]; exact bot_le) _ (half_pos p)
  refine this.mono fun n h => h.mono fun i h => ?_
  simp only [row, approx_rat, iUnion_const, zero_add, tens_single (1 : F), map_one, one_mul, image_id'] at h
  exact (h.excess (half_pos p).le).trans (add_halves ε).le

end FormsAsCovers.Blur.True.Tower
