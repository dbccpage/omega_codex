import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.ApproximateSpanSample
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionLimits

set_option maxHeartbeats 1000000

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

theorem exists_choices {α β : Type} [Countable α] [Nonempty α] [Nonempty β] {P : ℝ → α → ℕ → β → Prop} (mono : ∀ ε δ a n x, ε ≤ δ → P ε a n x → P δ a n x)
    (h : ∀ ε > 0, ∀ S : Set α, S.Finite → ∀ᶠ n in late, ∃ x, ∀ a ∈ S, P ε a n x) : ∃ x : ℕ → β, ∀ ε > 0, ∀ a, ∀ᶠ n in late, P ε a n (x n) := by
  classical
  obtain ⟨f, onto⟩ := exists_surjective_nat α
  let Q (n k : ℕ) (x) := ∀ a ∈ f '' Iic k, P (1 / (k + 1)) a n x
  refine ⟨fun n => Classical.epsilon (Q n (Nat.findGreatest (∃ x, Q n · x) n)), fun ε p => onto.forall.2 fun j => ?_⟩
  obtain ⟨k, l, le⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).and (eventually_ge_atTop j)).exists
  filter_upwards [h _ (Nat.one_div_pos_of_nat (n := k)) _ ((finite_Iic k).image f), Nat.hyperfilter_le_atTop (eventually_ge_atTop k)] with n a (b : k ≤ n)
  have := Nat.le_findGreatest (P := (∃ x, Q n · x)) b a
  exact mono _ _ _ _ _ (le_trans (by gcongr) l) (Classical.epsilon_spec (Nat.findGreatest_spec (P := (∃ x, Q n · x)) b a) _ ⟨j, le.trans this, rfl⟩)

variable {K F ι σ : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Fintype σ] [Nonempty σ] [Fintype ι] {r ε : ℝ} {d : ℕ} [NeZero d] {t e : σ → ℚ}

omit [Serves K F] in
theorem excess_scalars_le {A B : Set F} {C : Finset F} {μ} (p : 0 < μ) (f : A.Finite) (h : ∀ c ∈ C, IsScalar c) :
    excess K μ ((C : Set F) * A) ∅ ≤ C.card * (rk (span Kᵐᵒᵖ (od '' A)) (span Kᵐᵒᵖ B) / μ) + excess K μ ((C : Set F) * B) ∅ := by
  rw [← excess_image_oddEmbedding (C.finite_toSet.mul f) finite_empty, image_empty, image_mul, image_congr (g := id) fun c k => (h c k).odd_eq_self, image_id]
  refine (excess_triangle _ ((C : Set F) * B) _).trans (add_le_add_left ?_ _)
  nth_rw 1 [← iUnion_mul_left_image]
  refine (excess_biUnion C ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun c k => ?_).trans (nsmul_eq_mul ..).le)
  refine (excess_mono le_rfl subset_rfl (image_subset_image2_right k)).trans ((excess_lmul c _ B).trans ((excess_le (y := 0) (div_nonneg (rk_nonneg ..) p.le) ?_).trans (add_eq_left.2 norm_zero).le))
  rw [mul_div_cancel₀ _ p.ne', rk, ENNReal.ofReal_toReal (ne_top (f.image od) le_rfl)]; exact Rk.anti_right le_sup_left

namespace Tower
variable (X : Tower K F late σ d)

theorem samples (z : Pos t) (e0 : Pos e) (p : 0 < ε) : ∃ N : ℕ, ∀ δ > 0, ∀ᶠ n in late, ∀ Z ≤ span Kᵐᵒᵖ (od '' X.pad t n), ∃ u : Fin (N + 1) → F, (∀ j, u j ∈ Z) ∧
    ∀ᶠ i in late, Close K δ (X.κ i * (X.v * monomial d (t + e) - X.v * monomial d t + rk (span Kᵐᵒᵖ (od '' X.pad t n)) Z / X.κ n + ε)) (od '' X.pad (t + e) i)
      (X.row u (fun _ => e) i) := by
  have v := X.v_pos
  obtain ⟨c, ⟨c0, c1⟩, near⟩ : ∃ c ∈ Ioo (0 : ℝ) 1, (1 - c) * (X.v * monomial d t) < ε :=
    (Eventually.and (Ioo_mem_nhdsLT one_pos) (nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 1 0 (by simp)).eventually_lt_const p))).exists
  obtain ⟨T, ρ, T0, ρ0, big, ρe⟩ : ∃ T ρ, Pos T ∧ 0 < ρ ∧ ρ < 1 ∧ ρ * monomial d T = c * monomial d (T + t) := by
    obtain ⟨T, T0, big⟩ : ∃ T : ℚ, 0 < T ∧ c * (1 + 1 / T) ^ (d * Fintype.card σ) < 1 := ((eventually_gt_atTop 0).and <|
      ((((tendsto_const_nhds.div_atTop (tendsto_ratCast_atTop_iff.2 tendsto_id)).const_add 1).pow _).const_mul c).eventually_lt_const (by simpa)).exists
    refine ⟨T • t, _, fun j => mul_pos T0 (z j), by positivity, big, ?_⟩
    rw [show T • t + t = (T + 1) • t by module, monomial_smul, monomial_smul, mul_assoc, ← mul_assoc (_ ^ _), ← mul_pow]; congr 3; push_cast; field_simp
  have m0 := z.monomial d; have m1 := T0.monomial d; have m2 := (T0.add z).monomial d; have m3 := (z.add e0).monomial d
  obtain ⟨η, q, small⟩ : ∃ η > 0, X.v * monomial d t + 4 * η - c * (X.v * monomial d t) * (1 - 2 * η) + X.v * monomial d T * (10 * (3 * η) / (1 - ρ)) < ε :=
    ((Continuous.tendsto' (by fun_prop) 0 _ (by ring)).eventually_lt_const near).exists_gt
  obtain ⟨C, sub, fin, lo⟩ := X.generate (u := X.v * monomial d T) T0 e0 (by positivity) <| mul_lt_mul_of_pos_left
    (Finset.prod_lt_prod_of_nonempty₀ (fun j _ => pow_pos (Rat.cast_pos.2 (T0 j)) d) (fun j _ => pow_lt_pow_left₀ (Rat.cast_lt.2 (lt_add_of_pos_right _ (e0 j)))
      (Rat.cast_pos.2 (T0 j)).le (NeZero.ne d)) Finset.univ_nonempty) v
  lift C to Finset F using fin
  obtain ⟨N, many⟩ := exists_nat_ge (C.card * (X.v * monomial d (t + e) + 2 * η + 1) / (X.v * monomial d T * η))
  refine ⟨N, fun δ pδ => ?_⟩
  obtain ⟨η', q', l₁, l₂⟩ : ∃ η' > 0, η' ≤ η ∧ η' ≤ δ / 2 := ⟨_, lt_min q (half_pos pδ), min_le_left .., min_le_right ..⟩
  have s := isStable_odd_image (X.stable (T0.add z)) (X.finite _)
  have V0 : 0 < X.v * monomial d (T + t) := by positivity
  have κ0 (i) : (0 : ℝ) < X.κ i := Nat.cast_pos.2 (X.κ_pos i)
  filter_upwards [X.mul z e0 (half_pos q'), C.eventually_all.2 fun c i => X.smul z (sub i), stable_close s V0.le (lt_min q (mul_pos V0 q)),
    stable_lower s V0 le_rfl (c := 1 - 3 * η) (by linarith), stable_lower (isStable_odd_image (X.stable z) (X.finite _)) (by positivity) le_rfl (sub_lt_self 1 q)]
    with n le inc ⟨pos, y, ny, hi⟩ lo' full Z l
  replace ny := ny.trans (min_le_left ..)
  have a := (X.finite t n).image od; have κ1 := κ0 n
  have f (i) := ((X.finite (t + e) i).image od).union (finite_tens a (X.finite e i))
  obtain ⟨g, eq⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (X.finite t n).countable
  obtain ⟨w, all⟩ : ∃ w : ℕ → F, ∀ᶠ i in late, ‖w i‖ ≤ η' + η' ∧
      rk (span Kᵐᵒᵖ (od '' X.pad (t + e) i ∪ tens (od '' X.pad t n) (X.pad e i))) (ideal K (w i)) ≤ X.κ i * (X.v * monomial d (t + e) + 2 * η) := by
    refine Eventually.choice (r := fun i (w : F) => ‖w‖ ≤ η' + η' ∧ rk _ (ideal K w) ≤ _) ?_
    filter_upwards [le, stable_close (isStable_odd_image (X.stable (z.add e0)) (X.finite _)) (by positivity) q'] with i le up
    rw [← excess_tens_copy g, ← image_congr (f := od) eq] at le
    obtain ⟨pos, u, nu, all⟩ := (Close.of_excess (κ0 i).le (le.trans_lt (half_lt_self q'))).union.trans up
    rw [Submodule.span_empty, bot_sup_eq] at all
    exact ⟨u, nu, (ENNReal.toReal_le_of_le_ofReal pos all).trans (by nlinarith [κ0 i])⟩
  obtain ⟨_, inside, ⟨S, rfl⟩, dense⟩ := Rk.exists_fg_near (ne_top (Y := ⊥) a l) (ε := .ofReal (X.κ n * η)) (by positivity)
  have under (i) : times (X.pad e i) (span Kᵐᵒᵖ S) ≤ span Kᵐᵒᵖ (od '' X.pad (t + e) i ∪ _) := (times_le (inside.trans l)).trans (Submodule.span_mono subset_union_right)
  obtain ⟨u, mem, hall⟩ := exists_best_row (K := K) (X.finite e) κ0 S N q (all.mono fun i h => (rk_mono (f i) le_rfl (under i) le_rfl).trans h.2)
  refine ⟨u, fun j => inside (mem j), ?_⟩
  filter_upwards [hall, all, lo (1 - η) (by linarith)] with i ⟨B, w', fB, nw', large, hall⟩ ⟨nw, all⟩ lo₁
  have κ2 := κ0 i
  obtain ⟨W, uw, yw, nW⟩ := exists_ideal_sup K w' (ev y)
  rw [norm_hom] at nW; rw [Submodule.span_empty, bot_sup_eq] at hi
  have few : C.card * (rk (span Kᵐᵒᵖ (od '' X.pad e i)) (span Kᵐᵒᵖ B) / (X.κ i * (X.v * monomial d T))) ≤ η := by
    rw [div_le_iff₀ (by positivity)] at many
    grw [large]; field_simp; nlinarith [mul_pos (mul_pos v m1) q]
  have main := petridis (e := 3 * η) (μ := X.κ i * (X.v * monomial d T)) a fB C.finite_toSet ((X.finite (T + t) n).image od) (fun c i => X.scalar (sub i)) (nonempty_of lo)
    (mul_subset_iff.2 fun c i => forall_mem_image.2 fun s j => ⟨c * s, inc c i ⟨s, j, rfl⟩, by rw [map_mul, (X.scalar (sub i)).odd_eq_self]⟩) (by positivity) (mul_pos κ1 V0)
    ⟨ρ0, big⟩ (by positivity) (by linarith [lo₁.trans (excess_scalars_le (B := B) (by positivity) (X.finite e i) fun c i => X.scalar (sub i))]) lo'
    ((ENNReal.toReal_le_of_le_ofReal pos hi).trans <| by grw [min_le_right]; linarith [mul_pos (mul_pos κ1 V0) q]) (by linarith) (w := W) (by linarith)
    (yw (dvd_refl (ev y))) (inside.trans l)
  rw [show ρ * (X.κ i * (X.v * monomial d T)) / (X.κ n * (X.v * monomial d (T + t))) = c * (X.κ i / X.κ n) by rw [div_eq_iff (by positivity)]; field_simp; linarith] at main
  replace hall := (rk_mono (finite_tens a fB) (times_le (inside.trans l)) le_rfl uw).trans hall
  rw [rk_add (f i) le_rfl (Z := reach (ev ∘ u) (span Kᵐᵒᵖ (od '' X.pad e i))) (iSup_le fun j => (times_le_of (mem j) _).trans (under i))] at all
  replace all := (add_le_add le_rfl (rk_mono (f i) le_rfl (Submodule.span_mono subset_union_left) le_rfl)).trans all
  have low : X.κ n * (X.v * monomial d t) * (1 - 2 * η) ≤ rk (span Kᵐᵒᵖ S) (ideal K y) + (rk (span Kᵐᵒᵖ (od '' X.pad t n)) Z + X.κ n * η) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) <| (le_rk a (by positivity) y).trans <| (rk_add a le_rfl (inside.trans l) _).trans_le <|
      add_le_add le_rfl <| (ENNReal.toReal_le_add (Rk.triangle _ Z _) (ne_top a le_rfl) (ne_top a l)).trans <|
        add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal (by positivity) ((Rk.anti_right (by simp)).trans dense.le))
  have k0 : (0 : ℝ) ≤ X.κ i / X.κ n := by positivity
  replace low := mul_le_mul_of_nonneg_left low (mul_nonneg c0.le k0)
  have cancel : (X.κ i / X.κ n * X.κ n : ℝ) = X.κ i := div_mul_cancel₀ _ κ1.ne'
  have row : span Kᵐᵒᵖ (X.row u (fun _ => e) i) = reach (ev ∘ u) (span Kᵐᵒᵖ (od '' X.pad e i)) := by
    simp [Tower.row, reach, Submodule.span_iUnion, Submodule.map_span, tens_eq, image_image]
  refine Close.weaken (δ := ‖w i‖) ⟨rk_nonneg .., w i, le_rfl, (ENNReal.ofReal_toReal (ne_top ((X.finite ..).image od) le_rfl)).ge⟩ (by linarith) ?_
  rw [row]
  linear_combination all + main + hall + low + mul_le_mul_of_nonneg_left small.le κ2.le + mul_le_mul_of_nonneg_right c1.le (mul_pos κ2 q).le +
    mul_le_mul_of_nonneg_right c1.le (mul_nonneg k0 (rk_nonneg (span Kᵐᵒᵖ (od '' X.pad t n)) Z)) + c * (η - X.v * monomial d t * (1 - 2 * η)) * cancel

omit [Nonempty σ] [NeZero d] in
theorem eventually_term (a) (z : Pos t) (p : 0 < ε) : ∀ᶠ n in late, ∀ b ∈ span Kᵐᵒᵖ (od '' X.pad a n),
    ∀ᶠ i in late, excess K (X.κ i) (tens {b} (X.pad t i)) (od '' X.pad (a + t) i) ≤ ε := by
  have : ∀ᶠ n in late, ∀ᶠ i in late, excess K (X.κ i) (tens (X.pad a n) (X.pad t i)) (od '' X.pad (a + t) i) ≤ ε :=
    by_cases (X.mul · z p) fun h => by simp [X.empty h, excess_eq_zero, p.le]
  refine this.mono fun n h b m => h.mono fun i => le_trans ?_
  obtain ⟨g, eq⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (X.finite a n).countable
  conv_rhs => rw [← excess_tens_copy g, ← image_congr (f := od) eq]
  exact excess_le_of_span (tens_subset_span (by simpa using m) subset_span) subset_span

theorem exists_solutions {s : UltraPower F late} {g : ι → UltraPower F late} {a : ι → σ → ℝ} (z : Pos t) (e0 : Pos e) (pr : 0 ≤ r)
    (h : Rk (X.im s (real t)) (X.image g a) ≤ .ofReal r) (p : 0 < ε) : ∃ (N : ℕ) (b : Fin N → UltraPower F late) (b' : Fin N → ι → UltraPower F late),
      (∀ k, b k ∈ X.𝒜 (real t) ∧ (∀ j, b' k j ∈ X.𝒜 (a j)) ∧ ev s * b k = ∑ j, ev (g j) * b' k j) ∧
        Rk (X.Γ (real (t + e))) (X.image b fun _ => real e) ≤ .ofReal (X.len (real (t + e)) - X.len (real t) + r + ε) := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  obtain ⟨g, rfl⟩ := Model.exists_terms g
  rw [← X.image_unit, X.Rk_le_iff pr] at h
  obtain ⟨N, samples⟩ := X.samples z e0 p
  have : Nonempty {t : σ → ℚ // Pos t} := ⟨t, z⟩
  let Term (δ : ℝ) (t a : σ → ℚ) (b : F) := ∀ᶠ i in late, excess K (X.κ i) (tens {b} (X.pad t i)) (od '' X.pad (a + t) i) ≤ δ
  obtain ⟨x, good⟩ := exists_choices (P := fun δ (t' : {t : σ → ℚ // Pos t}) n (x : (Fin (N + 1) → F) × (Fin (N + 1) → ι → F)) =>
      (∀ k, Term δ t' t (x.1 k) ∧ (∀ j, Term δ t' (approx (a j) n) (x.2 k j)) ∧ ‖ev (s n) * x.1 k - ∑ j, ev (g j n) * x.2 k j‖ ≤ δ) ∧
        ∀ᶠ i in late, Close K δ (X.κ i * (X.len (real (t + e)) - X.len (real t) + r + ε + δ)) (od '' X.pad (t + e) i) (X.row x.1 (fun _ => e) i))
    (fun _ _ _ _ _ l h => ⟨fun k => ⟨(h.1 k).1.mono fun _ => l.trans', fun j => ((h.1 k).2.1 j).mono fun _ => l.trans', (h.1 k).2.2.trans l⟩,
      h.2.mono fun _ c => c.weaken l (by gcongr)⟩) fun δ q S fin => (h δ q).mono fun n close => by
    obtain ⟨l, ⟨pos, y, ny, close⟩, samples, term⟩ := (close.and ((samples δ q).and (fin.eventually_all.2 fun t' _ =>
      (X.eventually_term t t'.2 q).and (eventually_all.2 fun j => X.eventually_term (approx (a j) n) t'.2 q)))).exists
    have sp (s : F) (A) : span Kᵐᵒᵖ (tens {s} A) = (span Kᵐᵒᵖ (od '' A)).map (lmul K (ev s)) := by simp [Submodule.map_span, tens_eq, image_image]
    simp only [row, Submodule.span_iUnion, sp, iSup_const, approx_rat] at close
    rw [Rk.map_left, ← Rk.self_inf] at close
    obtain ⟨u, mem, c⟩ := samples (_ ⊓ ((⨆ j, (span Kᵐᵒᵖ (od '' X.pad (approx (a j) n) l)).map (lmul K (ev (g j n)))) ⊔ ideal K y).comap (lmul K (ev (s n)))) inf_le_left
    have this (k) : ∃ b : ι → F, (∀ j, b j ∈ span Kᵐᵒᵖ (od '' X.pad (approx (a j) n) l)) ∧ ‖ev (s n) * u k - ∑ j, ev (g j n) * b j‖ ≤ δ := by
      obtain ⟨v, m, _, ⟨c, rfl⟩, e : _ = ev (s n) * u k⟩ := Submodule.mem_sup.1 (mem k).2
      obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (fun j => (span Kᵐᵒᵖ (od '' X.pad (approx (a j) n) l)).map (lmul K (ev (g j n)))) v).1
        (by simpa only [Finset.mem_univ, iSup_true] using m)
      choose b m eq using fun j => (μ j).2
      simp only [lmul_apply] at eq
      exact ⟨b, m, by simpa only [← e, eq, add_sub_cancel_left] using (rank_mul_le_left y c).trans ny⟩
    choose b mb eq using this
    refine ⟨(u, b), fun t' m => ⟨fun k => ⟨(term t' m).1 _ (mem k).1, fun j => (term t' m).2 j _ (mb k j), eq k⟩, c.mono fun i c => c.weaken le_rfl ?_⟩⟩
    rw [X.len_real z, X.len_real (z.add e0)]
    refine mul_le_mul_of_nonneg_left ?_ (by simp)
    linarith [show rk _ _ / X.κ l ≤ r + δ from (div_le_iff₀' (Nat.cast_pos.2 (X.κ_pos l))).2 (ENNReal.toReal_le_of_le_ofReal pos close)]
  have evmk (s : ℕ → F) : ev (UltraPower.mk late s) = .mk late fun n => ev (s n) :=
    (map_move _ (UltraPower.mk late) (fun _ _ => (UltraPower.smul_mk ..).symm) s).symm.trans (congrArg _ (funext fun n => map_move _ (fun s : ℕ → F => s n) (fun _ _ => rfl) s))
  refine ⟨N + 1, fun k => .mk late fun n => (x n).1 k, fun k j => .mk late fun n => (x n).2 k j, fun k =>
    ⟨X.mem_of_rat fun t' z => X.mk_im_le fun δ q => (good δ q ⟨t', z⟩).mono fun n h => by simpa using (h.1 k).1,
      fun j => X.mem_of_rat fun t' z => X.mk_im_le fun δ q => (good δ q ⟨t', z⟩).mono fun n h => by simpa using (h.1 k).2.1 j, ?_⟩, ?_⟩
  · simp only [evmk, ← map_mul, ← map_sum, UltraPower.mk_eq_mk]
    exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ q => (good δ q ⟨t, z⟩).mono fun n h => by simpa using (h.1 k).2.2
  have mono : X.len (real t) ≤ X.len (real (t + e)) := by have := X.v_pos; unfold len; gcongr with j; simpa [real] using (e0 j).le
  rw [← X.im_one, ← X.image_unit, ← map_one (UltraPower.mk late), X.Rk_le_iff (by linarith)]
  exact fun δ q => (good δ q ⟨t, z⟩).mono fun n h => h.2.mono fun i h => by simpa [row, tens_eq, iUnion_const] using h

end Tower
end FormsAsCovers.Blur.True
