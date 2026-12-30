import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Hall
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Tower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Uniqueness

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {K F σ ι : Type} [OpField K] [OpField F] [Consts K F] {A B N : Set F} {μ r ε : ℝ}

theorem tens_mul (s : F) (A B : Set F) : tens ((s * ·) '' A) B = (ev s * ·) '' tens A B := by simp only [tens_eq, image_image2, image2_image_left, map_mul, mul_assoc]

theorem excess_move_tens (J) (f : A.Finite) (B T : Set F) : excess K μ (tens (move J '' A) B) (od '' T) = excess K μ (tens A B) (od '' T) := by
  obtain ⟨g, e⟩ := exists_move_on J f.countable; rw [image_congr e, excess_tens_copy]

variable [Serves K F]

theorem excess_le_mul (z : F) (A : Set F) : excess K μ A ∅ ≤ 1 - ‖z‖ + excess K μ ((z * ·) '' A) ∅ := by
  obtain ⟨c, l, u⟩ := exists_isUnit_add K z
  have := excess_lmul (K := K) (Λ := μ) u.unit⁻¹.1 (((z + emb K F c) * ·) '' A) ∅
  simp only [image_image, ← mul_assoc, IsUnit.val_inv_mul, one_mul, image_id', image_empty] at this
  refine this.trans ((excess_triangle _ ((z * ·) '' A) _).trans (add_le_add ((excess_le_norm (y := emb K F c) ?_).trans (by simpa)) le_rfl))
  rintro _ ⟨s, m, rfl⟩
  exact mem_of_eq_of_mem (add_mul ..) (Submodule.add_mem_sup (subset_span (mem_image_of_mem (z * ·) m)) (dvd_mul_right _ s))

theorem exists_samples (n : N.Finite) (a : A.Finite) {Λ θ : ℝ} (l : 0 < Λ) (p : 0 < θ) {k m : ℕ} (q : 0 < m) (h : Close K θ (k * (Λ * θ)) (tens N A) ∅) :
    ∃ τ : Fin k → F, (∀ j, τ j ∈ span Kᵐᵒᵖ N) ∧ ∀ μ B C, excess K μ (tens N B) ∅ ≤ 1 - excess K Λ A ∅ + ((m + 1) * (3 * θ) + (m : ℝ)⁻¹) +
      k * excess K μ (tens A B) (od '' C) + excess K μ (⋃ j, tens {τ j} C) ∅ := by
  obtain ⟨-, y, ny, h⟩ := h
  rw [Submodule.span_empty, bot_sup_eq, ENNReal.ofReal_mul k.cast_nonneg, ENNReal.ofReal_natCast] at h
  obtain ⟨τ, mem, good⟩ := exists_greedy (N := ev '' N) (A := od '' A) ENNReal.ofReal_ne_top h
  obtain ⟨σ, -, big, g, w, nw, key⟩ := exists_denominator_of_samples (θ := 3 * θ) (n.image ev) (a.image od) ((finite_range τ).mul (a.image od))
    (by simp [evenEmbedding_apart_oddEmbedding]) l p.le (by linarith) good q
  rw [← image_empty od, excess_image_oddEmbedding a finite_empty] at big
  obtain ⟨γ, e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even n.countable
  refine ⟨(γ⁻¹ • τ ·), fun j => ?_, fun μ B C => ?_⟩
  · have := copy_mem_span γ⁻¹ (mem j)
    rw [image_congr (f := ev) e] at this; simpa [-image_smul, image_image] using this
  have copy (g : 𝔖) (A B : Set F) : excess K μ (tens ((g • ·) '' A) B) ∅ = excess K μ (tens A B) ∅ := by rw [← image_empty od, excess_tens_copy]
  have x₁ := excess_le_mul (K := K) (μ := μ) (ev σ) (tens ((g • ·) '' (ev '' N)) B)
  rw [copy, ← tens_mul, norm_hom] at x₁; nth_rw 1 [image_congr (f := ev) e, copy] at x₁
  have x₂ : excess K μ (tens ((σ * ·) '' ((g • ·) '' (ev '' N))) B) (tens ((g • ·) '' (range τ * od '' A)) B) ≤ ‖ev w‖ := excess_le_norm <| span_le.1 <| by
    rw [← times_span, ← times_span]
    refine (times_mono (span_le.2 ?_)).trans ((times_sup ..).trans_le (sup_le_sup_left (times_ideal dvd_rfl) _))
    rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩; exact mem_of_eq_of_mem (key s m).1.commute.eq.symm (key s m).2
  have x₃ : excess K μ (tens (range τ * od '' A) B) (tens (range τ) C) ≤ k * excess K μ (tens A B) (od '' C) := by
    rw [← iUnion_singleton_eq_range, iUnion_mul, tens_eq _ B, image2_iUnion_left]
    refine (excess_iUnion ..).trans ((Finset.sum_le_card_nsmul _ _ (excess K μ (tens A B) (od '' C)) fun j _ => ?_).trans (by simp))
    rw [← tens_eq, singleton_mul, tens_mul, ← excess_move_tens GaussianFoundations.TestsBoundedBy.odd a]
    exact (excess_mono le_rfl le_rfl (by rintro _ ⟨_, m, rfl⟩; exact mul_mem_mul ⟨_, mem_iUnion_of_mem j rfl, rfl⟩ m)).trans (excess_lmul ..)
  have x₄ := (excess_triangle (K := K) (Λ := μ) _ _ ∅).trans (add_le_add x₂ ((copy ..).trans_le ((excess_triangle ..).trans (add_le_add x₃ (copy γ⁻¹ ..).ge))))
  rw [show tens ((γ⁻¹ • ·) '' range τ) C = ⋃ j, tens {γ⁻¹ • τ j} C by
    simp only [← range_comp, ← iUnion_singleton_eq_range, tens_eq, image2_iUnion_left, image_iUnion, image_singleton], norm_hom] at x₄
  linarith

variable [Fintype σ] [Nonempty σ] [Fintype ι] {d : ℕ} [NeZero d] (X : Tower K F late σ d) {a : σ → ℚ}

theorem eventually_samples (z : Pos a) (p : 0 < ε) : ∃ (k : ℕ) (δ : ℚ), 0 < δ ∧ δ ≤ ε ∧ ∀ᶠ n in late, ∀ Z ≤ span Kᵐᵒᵖ (od '' X.pad a n), ∃ τ : Fin k → F, (∀ j, τ j ∈ Z) ∧
    ∀ᶠ i in late, 1 - rk (span Kᵐᵒᵖ (od '' X.pad a n)) Z / X.κ n / (X.v * monomial d a) - ε ≤ excess K (X.κ i * (X.v * monomial d a)) (X.row τ (fun _ => const σ δ) i) ∅ := by
  have v0 := X.v_pos; have m0 := z.monomial d
  have stable := isStable_odd_image (X.stable z) (X.finite _)
  have pv : 0 < X.v * monomial d a := by positivity
  generalize X.v * monomial d a = v at stable pv
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (6 + 2 / v)
  obtain ⟨δ, pδ, lδ⟩ := exists_pos_rat_lt (half_pos p)
  have zδ : Pos (const σ δ) := fun _ => pδ
  have m1 := zδ.monomial d; have m2 := (z.add zδ).monomial d
  obtain ⟨m, lm⟩ := exists_nat_one_div_lt q
  obtain ⟨θ, pθ, lθ⟩ := exists_pos_mul_lt q (((m + 1 : ℕ) + 1) * 3)
  obtain ⟨k, lk⟩ := Archimedean.arch (X.v * monomial d (a + const σ δ) + θ) (show 0 < X.v * monomial d (const σ δ) * θ by positivity)
  obtain ⟨ζ, pζ, lζ⟩ := exists_pos_mul_lt q (k * (1 / v + 1))
  obtain ⟨B, meter⟩ := X.above_self.exists_meter
  obtain ⟨e, controls, pe, le⟩ := ((X.above_self.controls meter a q).and (Ioo_mem_nhdsGT pδ)).exists
  refine ⟨k, δ + e, by positivity, by push_cast; linarith [Rat.cast_lt (K := ℝ) |>.2 le], ?_⟩
  filter_upwards [controls, X.mul z zδ (show 0 < θ / 4 by positivity)] with n controls mul Z sub
  have κ (i) : (0 : ℝ) < X.κ i := Nat.cast_pos.2 (X.κ_pos i)
  have fin := (X.finite a n).image od
  obtain ⟨_, in', ⟨N, rfl⟩, near⟩ := Rk.exists_fg_near (X := Z) (Y := ⊥) (ne_top fin sub) (ENNReal.ofReal_pos.2 (mul_pos (κ n) q)).ne'
  obtain ⟨i₁, mul, up, lo, mul'⟩ := (mul.and <| (stable_close (isStable_odd_image (X.stable (z.add zδ)) (X.finite _)) (by positivity) (half_pos pθ)).and <|
    (stable_lower (X.stable zδ) (by positivity) le_rfl (sub_lt_self 1 q)).and (X.mul (t := const σ e) zδ (fun _ => pe) (half_pos pζ))).exists
  rw [← excess_move_tens GaussianFoundations.TestsBoundedBy.odd (X.finite a n)] at mul
  obtain ⟨τ, mem, key⟩ := exists_samples (K := K) (k := k) N.finite_toSet (X.finite (const σ δ) i₁) (mul_pos (κ i₁) (mul_pos v0 m1)) pθ m.succ_pos <|
    ((Close.of_excess (ε := θ / 2) (κ i₁).le (((excess_le_of_span (tens_subset_span (span_le.1 (in'.trans sub)) subset_span) subset_span).trans mul).trans_lt
      (by linarith))).trans up).weaken (by simp) (by rw [nsmul_eq_mul] at lk; linarith [mul_le_mul_of_nonneg_left lk (κ i₁).le])
  refine ⟨τ, fun j => in' (mem j), ?_⟩
  filter_upwards [controls, mul', stable_lower stable pv le_rfl (sub_lt_self 1 q)] with i ⟨w, nw, c⟩ mul' full
  replace key := key (X.κ i * v) (X.pad (const σ e) i) (X.pad (const σ δ + const σ e) i)
  replace mul' := Close.excess_le (Close.of_excess (κ i).le (mul'.trans_lt (half_lt_self pζ))) (mul_pos (κ i) pv)
  replace c := c _ (in'.trans sub)
  replace c := Close.excess_le (K := K) (A := od '' X.pad a i) (B := tens N (B e i)) ⟨(rk_nonneg ..).trans c, w, nw, by
    rw [← times_span]; exact (ENNReal.le_ofReal_iff_toReal_le (ne_top ((X.finite ..).image _) le_rfl) ((rk_nonneg ..).trans c)).2 c⟩ (mul_pos (κ i) pv)
  rw [mul_div_mul_left _ _ (κ i).ne'] at mul' c
  have same : excess K (X.κ i * v) (tens N (B e i)) ∅ = excess K (X.κ i * v) (tens N (X.pad (const σ e) i)) ∅ := by
    obtain ⟨g, eq⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd ((meter.finite e i).union (X.finite (const σ e) i)).countable
    have back {A : Set F} (h : ∀ s ∈ A, od s = g • s) : tens N A = (g • ·) '' ((g⁻¹ • ·) '' (ev '' N) * A) := by
      rw [tens, image_congr h]; simp only [← image2_mul, image_image2, image2_image_left, image2_image_right, smul_mul', smul_inv_smul]
    rw [back fun s m => eq s (.inl m), back fun s m => eq s (.inr m), ← image_empty (g • ·), excess_copy, excess_copy, meter.eq pe]
  have more : rk (span Kᵐᵒᵖ (od '' X.pad a n)) (span Kᵐᵒᵖ N) / X.κ n ≤ rk (span Kᵐᵒᵖ (od '' X.pad a n)) Z / X.κ n + η := by
    rw [div_add' _ _ _ (κ n).ne', mul_comm]; rw [sup_bot_eq] at near
    exact div_le_div_of_nonneg_right ((ENNReal.toReal_le_add (Rk.triangle ..) (ne_top fin le_rfl) (ne_top fin sub)).trans
      (add_le_add le_rfl (ENNReal.toReal_lt_of_lt_ofReal near).le)) (κ n).le
  grw [div_self v0.ne', one_mul, more] at c
  grw [excess_triangle, c, same, key, mul'] at full
  change _ ≤ excess K _ (⋃ j, tens {τ j} (X.pad (const σ δ + const σ e) i)) ∅
  push_cast at full lθ
  linear_combination full + lo + lm + lθ + lζ + small

local notation "R" => UltraPower F late

omit [Serves K F] [Nonempty σ] [NeZero d] in
theorem isSample_mk {s : ℕ → F} (h : ∀ᶠ n in late, ∃ t i, s n ∈ span Kᵐᵒᵖ (od '' X.pad t i)) : X.IsSample (.mk late s) := by
  classical
  refine ⟨fun n => if ∃ t i, s n ∈ span Kᵐᵒᵖ (od '' X.pad t i) then s n else 0, UltraPower.mk_congr late (h.mono fun _ m => ite_eq_left m), fun n => ?_⟩
  dsimp only; split_ifs with m
  · obtain ⟨t, i, m⟩ := m
    obtain ⟨γ, e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (X.finite t i).countable
    rw [image_congr (f := od) e] at m
    exact ⟨t, i, γ⁻¹, by simpa [-image_smul, image_image] using copy_mem_span γ⁻¹ m⟩
  · exact ⟨0, 0, 1, by simp⟩

theorem exists_flat {g : ι → R} {D : ι → σ → ℝ} {x : R} (z : Pos a) (pr : 0 ≤ r) (l : Rk (X.im x (real a)) (X.image g D) ≤ .ofReal r) (p : 0 < ε) :
    ∃ (k : ℕ) (δ : ℚ) (τ : Fin k → R), 0 < δ ∧ δ ≤ ε ∧ (∀ l, (τ l ∈ X.𝒜 (real a) ∧ X.IsSample (τ l)) ∧
      ∃ c : ι → R, (∀ j, c j ∈ X.𝒜 (D j) ∧ X.IsSample (c j)) ∧ ev x * τ l = ∑ j, ev (g j) * c j) ∧
      .ofReal ((1 - ε) * X.len (real a) - r) ≤ Rk (X.image τ fun _ => real (const σ δ)) ⊥ := by
  classical
  obtain ⟨g, rfl⟩ := Model.exists_terms g; obtain ⟨x, rfl⟩ := UltraPower.mk_surjective late x
  rw [← X.image_unit, X.Rk_le_iff pr] at l
  obtain ⟨k, δ, pδ, lδ, samples⟩ := eventually_samples X z (half_pos p)
  have pv := mul_pos X.v_pos (z.monomial d)
  let D' : Option ι → σ → ℝ := (Option.elim · (real a) D)
  let P (η : ℝ) (n) (b : Fin k → Option ι → F) := (∀ l, ‖ev (x n) * b l none - ∑ j, ev (g j n) * b l j‖ ≤ η) ∧
    ∀ᶠ i in late, 1 - r / (X.v * monomial d a) - ε ≤ excess K (X.κ i * (X.v * monomial d a)) (X.row (b · none) (fun _ => const σ δ) i) ∅
  let Q (η : ℝ) (n) (b : Fin k → Option ι → F) (t : {t : σ → ℚ // Pos t}) :=
    ∀ l j, ∀ᶠ i in late, excess K (X.κ i) (tens {b l j} (X.pad t i)) (od '' X.pad (approx (D' j) n + t) i) ≤ η
  have step {η} (q : 0 < η) (T : Finset {t : σ → ℚ // Pos t}) : ∀ᶠ n in late, ∃ b, (P η n b ∧ ∀ t ∈ T, Q η n b t) ∧
      ∀ l j, ∃ t i, b l j ∈ span Kᵐᵒᵖ (od '' X.pad t i) := by
    refine (l _ (lt_min q (mul_pos (half_pos p) pv))).mono fun n l => ?_
    have mul (t : {t : σ → ℚ // Pos t}) (a) : ∀ᶠ m in late, ∀ᶠ i in late, excess K (X.κ i) (tens (X.pad a m) (X.pad t i)) (od '' X.pad (a + t) i) ≤ η :=
      by_cases (X.mul · t.2 q) fun h => by simp [X.empty h, excess_eq_zero, q.le]
    obtain ⟨m, ⟨pos, y, ny, l⟩, samples, mul⟩ := (l.and (samples.and (T.eventually_all.2 fun t _ => eventually_all.2 fun j => mul t (approx (D' j) n)))).exists
    have sp (s : F) (A) : span Kᵐᵒᵖ (tens {s} A) = (span Kᵐᵒᵖ (od '' A)).map (lmul K (ev s)) := by simp [tens_eq, Submodule.map_span, image_image]
    rw [Tower.row.eq_1 (ι := Unit), iUnion_const, sp, Rk.map_left, ← Rk.self_inf, approx_rat] at l
    obtain ⟨τ, mem, big⟩ := samples (_ ⊓ (span Kᵐᵒᵖ (X.row (g · n) (fun j => approx (D j) n) m) ⊔ ideal K y).comap (lmul K (ev (x n)))) inf_le_left
    have this (l) : ∃ b : ι → F, (∀ j, b j ∈ span Kᵐᵒᵖ (od '' X.pad (approx (D j) n) m)) ∧ ‖ev (x n) * τ l - ∑ j, ev (g j n) * b j‖ ≤ η := by
      obtain ⟨u, h, _, ⟨c, rfl⟩, e : _ = ev (x n) * τ l⟩ := Submodule.mem_sup.1 (mem l).2
      simp only [Tower.row, Submodule.span_iUnion, sp] at h
      obtain ⟨f, mf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 h
      choose b h k using mf
      rw [Finsupp.sum_fintype _ _ fun _ => rfl, ← Finset.sum_congr rfl fun j _ => k j] at e
      exact ⟨b, h, e ▸ (congrArg norm (add_sub_cancel_left ..)).trans_le ((rank_mul_le_left ..).trans (ny.trans (min_le_left ..)))⟩
    choose b mb small using this
    refine ⟨fun l => (Option.elim · (τ l) (b l)), ⟨⟨small, big.mono fun _ => le_trans ?_⟩, fun t h l j => (mul t h j).mono fun i => le_trans ?_⟩,
      fun l => Option.forall.2 ⟨⟨_, _, (mem l).1⟩, fun j => ⟨_, _, mb l j⟩⟩⟩
    · grw [rk, ENNReal.toReal_le_of_le_ofReal pos l, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (X.κ_pos m).ne'), min_le_right, add_div, mul_div_cancel_right₀ _ pv.ne']; linarith
    · rw [← excess_move_tens GaussianFoundations.TestsBoundedBy.odd (X.finite _ m)]
      refine excess_le_of_span (tens_subset_span (singleton_subset_iff.2 ?_) subset_span) subset_span
      cases j; exacts [(approx_rat a n).symm ▸ (mem l).1, mb l _]
  have : Nonempty {t : σ → ℚ // Pos t} := ⟨a, z⟩
  obtain ⟨t, onto⟩ := exists_surjective_nat {t : σ → ℚ // Pos t}
  let W (n N : ℕ) (b) := (P (1 / (N + 1)) n b ∧ ∀ u ∈ (Finset.range N).image t, Q (1 / (N + 1)) n b u) ∧ ∀ l j, ∃ t i, b l j ∈ span Kᵐᵒᵖ (od '' X.pad t i)
  choose! b good using fun n (h : ∃ b, W n (n.findGreatest fun N => ∃ b, W n N b) b) => h
  have all (N) : ∀ᶠ n in late, ∃ M ≥ N, W n M (b n) := ((step (Nat.one_div_pos_of_nat (n := N)) _).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop N))).mono
    fun n h => ⟨_, Nat.le_findGreatest h.2 h.1, good n (Nat.findGreatest_spec (P := fun N => ∃ b, W n N b) h.2 h.1)⟩
  refine ⟨k, δ, fun l => .mk late (b · l none), pδ, by linarith, fun l => ?_, ?_⟩
  · have mem (j) : UltraPower.mk late (b · l j) ∈ X.𝒜 (D' j) := X.mem_of_rat fun u z => X.mk_im_le fun η q => by
      obtain ⟨N, lt⟩ := exists_nat_one_div_lt q; obtain ⟨N', e⟩ := onto ⟨u, z⟩
      refine (all (N + N' + 1)).mono fun n ⟨M, le, h⟩ => (h.1.2 ⟨u, z⟩ (Finset.mem_image.2 ⟨N', Finset.mem_range.2 (by omega), e⟩) l j).mono fun i h => ?_
      simpa only [approx_add, approx_rat] using h.trans (lt.le.trans' (by gcongr; omega))
    have sample (j) := isSample_mk X ((all 0).mono fun n h => h.choose_spec.2.2 l j)
    refine ⟨⟨mem none, sample _⟩, _, fun j => ⟨mem j, sample _⟩, ?_⟩
    simp only [ev_mk, Pads.sum_mk]
    rw [← map_mul, UltraPower.mk_eq_mk, Metric.nhds_basis_closedBall.tendsto_right_iff]
    intro η q; obtain ⟨N, lt⟩ := exists_nat_one_div_lt q
    exact (all N).mono fun n ⟨M, le, h⟩ => by simpa using (h.1.1.1 l).trans ((Nat.one_div_le_one_div le).trans lt.le)
  · refine le_trans (le_of_eq (congrArg _ ?_)) (le_Rk_image X (c := 1 - r / (X.v * monomial d a) - ε) pv fun η q => (all 0).mono ?_)
    · rw [X.len_real z, sub_right_comm, sub_mul (1 - ε), div_mul_cancel₀ _ pv.ne']
    · rintro n ⟨_, _, h⟩; exact h.1.1.2.mono fun i h => by simpa only [approx_rat] using (sub_le_self _ q.le).trans h

end FormsAsCovers.Blur.Diagonal
