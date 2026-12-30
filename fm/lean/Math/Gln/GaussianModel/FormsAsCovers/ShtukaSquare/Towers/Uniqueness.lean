import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Defs

noncomputable section
namespace FormsAsCovers.Blur.True.Tower
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F J J' ι σ : Type} [Fintype σ] [OpField K] [OpField F] [Consts K F] {U : Ultrafilter J} {U' : Ultrafilter J'} {δ r ε : ℝ} {d : ℕ} {X : Tower K F U σ d} {X' : Tower K F U' σ d} {t : σ → ℚ}

variable (X) in
def row (s : ι → F) (t : ι → σ → ℚ) (i : J) : Set F := ⋃ j, tens {s j} (X.pad (t j) i)
theorem finite_row [Finite ι] (s : ι → F) (t i) : (X.row s t i).Finite := finite_iUnion fun _ => finite_tens (finite_singleton _) (X.finite ..)

variable (X X') in
structure IsMeter (B : ℚ → J → Set F) : Prop where
  finite (e i) : (B e i).Finite
  le (t : σ → ℚ) {ε : ℝ} : 0 < ε → ∀ᶠ e in 𝓝[>] 0, ∀ᶠ n in U', ∀ᶠ i in U, excess K (X.κ i) (tens (od '' X'.pad t n) (B e i)) (od '' X.pad t i) < ε
  eq {e} : 0 < e → ∀ C μ i, excess K μ (C * B e i) ∅ = excess K μ (C * X.pad (const σ e) i) ∅

theorem Above.exists_meter (h : X.Above X') : ∃ B, X.IsMeter X' B := by
  choose! θ mem using fun (e : ℚ) (p : 0 < e) => X.nonempty (a := const σ e) fun _ => p
  choose! b scalar inv using fun e p => (X.scalar (mem e p)).exists_inv
  refine ⟨fun e i => (b e * ·) '' X.pad (const σ e) i, fun _ _ => (X.finite ..).image _, fun t ε p => ?_, fun {e} p C μ i => ?_⟩
  · obtain z | z := em' (Pos t)
    · simp [X'.empty z, excess_eq_zero, p]
    have c : Continuous fun e : ℚ => X.v * monomial d (const σ e + t) - X.v * monomial d t := by
      have := Rat.continuous_coe_real; simp only [monomial, Pi.add_apply, const_apply]; fun_prop
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds ((c.tendsto' 0 0 (by simp)).eventually_lt_const (div_pos p three_pos))] with e (q : 0 < e) l
    have onto := eventually_excess_of_dimLe (S := X.pad (const σ e + t)) (T := fun i => (θ e * ·) '' X.pad t i) X.κ_pos
      (fun Λ p => (X.stable z Λ p).congr fun i => by rw [← (X.scalar (mem e q)).excess_eq, image_empty]) (fun Λ p ε k =>
        (((X.stable (.add (a := const σ e) (fun _ => q) z)).dimLe Λ p ε k).and (X.smul z (mem e q))).mono fun i h => by simpa only [union_eq_right.2 h.2] using h.1) l
    refine (h.terms z (t := const σ e) (fun _ => q) (div_pos p three_pos)).mono fun n k => (k.and onto).mono fun i ⟨k, onto⟩ => ?_
    obtain ⟨g, eq⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (X'.finite t n).countable
    have s := X.scalar (mem e q)
    rw [image_congr (f := od) eq, excess_tens_copy, ← s.excess_eq, ← s.tens_right, ← s.odd_image_mul, image_image]
    simp only [← mul_assoc, (s.commute (b e)).eq, inv e q, one_mul, image_id']
    rw [← excess_image_oddEmbedding (X.finite ..) ((X.finite ..).image _), add_comm] at onto
    exact (excess_triangle ..).trans_lt ((add_le_add k onto).trans_lt (by linarith))
  · rw [← (scalar e p).excess_eq (C * X.pad (const σ e) i), image_empty]; congr 1
    simp only [← image2_mul, image_image2, image2_image_right, ((scalar e p).commute _).left_comm]

variable [Serves K F] [NeZero d] [Nonempty σ]
theorem Above.controls (h : X.Above X') {B} (m : X.IsMeter X' B) (t : σ → ℚ) (p : 0 < ε) : ∀ᶠ e in 𝓝[>] 0, ∀ᶠ n in U', ∀ᶠ i in U, ∃ w : F, ‖w‖ ≤ ε ∧
    ∀ Z ≤ span Kᵐᵒᵖ (od '' X'.pad t n), rk (span Kᵐᵒᵖ (od '' X.pad t i)) (times (B e i) Z ⊔ ideal K w) ≤
      X.κ i * (X.v / X'.v * (rk (span Kᵐᵒᵖ (od '' X'.pad t n)) Z / X'.κ n) + ε) := by
  have v := X.v_pos; have v' := X'.v_pos
  obtain z | z := em' (Pos t)
  · refine .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => ⟨0, by simpa using p.le, fun Z _ => ?_⟩
    simp only [X.empty z, rk, image_empty, Submodule.span_empty, Rk.bot_left, ENNReal.toReal_zero]; positivity
  obtain ⟨c, ⟨c0, c1⟩, near⟩ : ∃ c ∈ Ioo (0 : ℝ) 1, (1 - c) * (X.v * monomial d t) < ε :=
    (Eventually.and (Ioo_mem_nhdsLT one_pos) (nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 1 0 (by simp)).eventually_lt_const p))).exists
  obtain ⟨T, ρ, T0, ρ0, big, ρe⟩ : ∃ T ρ, Pos T ∧ 0 < ρ ∧ ρ < 1 ∧ ρ * monomial d T = c * monomial d (T + t) := by
    obtain ⟨T, T0, big⟩ : ∃ T : ℚ, 0 < T ∧ c * (1 + 1 / T) ^ (d * Fintype.card σ) < 1 := ((eventually_gt_atTop 0).and <|
      ((((tendsto_const_nhds.div_atTop (tendsto_ratCast_atTop_iff.2 tendsto_id)).const_add 1).pow _).const_mul c).eventually_lt_const (by simpa)).exists
    refine ⟨T • t, _, fun j => mul_pos T0 (z j), by positivity, big, ?_⟩
    rw [show T • t + t = (T + 1) • t by module, monomial_smul, monomial_smul, mul_assoc, ← mul_assoc (_ ^ _), ← mul_pow]; congr 3; push_cast; field_simp
  have m0 := z.monomial d; have m1 := T0.monomial d; have m2 := (T0.add z).monomial d
  obtain ⟨η, q, lt, small⟩ : ∃ η > 0, 3 * η < ε ∧ X.v * monomial d t + 2 * η - c * (X.v * monomial d t) * (1 - 2 * η) + X.v * monomial d T * (10 * (3 * η) / (1 - ρ)) < ε :=
    (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Ioi 0) (((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const p).and
      ((Continuous.tendsto' (by fun_prop) 0 _ (by ring)).eventually_lt_const near)))).exists
  filter_upwards [eventually_mem_nhdsWithin, m.le t q] with e (e0 : 0 < e) le
  obtain ⟨C, sub, fin, lo⟩ := X.generate (u := X.v * monomial d T) (t := const σ e) T0 (fun _ => e0) (by positivity) <| mul_lt_mul_of_pos_left
    (Finset.prod_lt_prod_of_nonempty₀ (fun j _ => pow_pos (Rat.cast_pos.2 (T0 j)) d) (fun j _ => pow_lt_pow_left₀ (Rat.cast_lt.2 (lt_add_of_pos_right _ e0))
      (Rat.cast_pos.2 (T0 j)).le (NeZero.ne d)) Finset.univ_nonempty) v
  have s := isStable_odd_image (X'.stable (T0.add z)) (X'.finite _)
  have V0 : 0 < X'.v * monomial d (T + t) := by positivity
  filter_upwards [le, fin.eventually_all.2 fun c i => X'.smul z (h.scalars T0 (sub i)), stable_close s V0.le (lt_min q (mul_pos V0 q)),
    stable_lower s V0 le_rfl (c := 1 - 3 * η) (by linarith), stable_lower (isStable_odd_image (X'.stable z) (X'.finite _)) (by positivity) le_rfl (sub_lt_self 1 q)]
    with n le inc ⟨pos, y, ny, hi⟩ lo' full
  replace ny := ny.trans (min_le_left ..)
  filter_upwards [le, lo (1 - 3 * η) (by linarith), stable_close (isStable_odd_image (X.stable z) (X.finite _)) (by positivity) q] with i le lo₁ up
  have κ0 : (0 : ℝ) < X.κ i := Nat.cast_pos.2 (X.κ_pos i)
  have κ1 : (0 : ℝ) < X'.κ n := Nat.cast_pos.2 (X'.κ_pos n)
  obtain ⟨pos', u, nu, all⟩ := (Close.of_excess κ0.le le).union.trans up
  obtain ⟨w, uw, yw, nw⟩ := exists_ideal_sup K u (ev y)
  replace nw : ‖w‖ ≤ 3 * η := by rw [norm_hom] at nw; linarith
  refine ⟨w, by linarith, fun Z l => ?_⟩
  rw [Submodule.span_empty, bot_sup_eq] at hi all
  have a := (X'.finite t n).image od
  have f := ((X.finite t i).image od).union (finite_tens a (m.finite e i))
  have main := petridis a (m.finite e i) fin ((X'.finite (T + t) n).image od) (fun c i => X.scalar (sub i)) (nonempty_of lo)
    (mul_subset_iff.2 fun c i => forall_mem_image.2 fun s j => ⟨c * s, inc c i ⟨s, j, rfl⟩, by rw [map_mul, (X.scalar (sub i)).odd_eq_self]⟩) (by positivity) (mul_pos κ1 V0)
    ⟨ρ0, big⟩ (by positivity) (lo₁.trans_eq (m.eq e0 ..).symm) lo' ((ENNReal.toReal_le_of_le_ofReal pos hi).trans <| by
      grw [min_le_right]; linarith [mul_pos (mul_pos κ1 V0) q]) (by linarith) nw (yw (dvd_refl (ev y))) l
  rw [show ρ * (X.κ i * (X.v * monomial d T)) / (X'.κ n * (X'.v * monomial d (T + t))) = c * (X.κ i * (X.v / X'.v) / X'.κ n) by
    rw [div_eq_iff (by positivity)]; field_simp; linarith] at main
  replace all : rk _ _ ≤ _ := ENNReal.toReal_le_of_le_ofReal pos' ((Rk.anti_right uw).trans all)
  rw [rk_add f le_rfl ((times_le l).trans (Submodule.span_mono subset_union_right))] at all
  have low : X'.κ n * (X'.v * monomial d t) * (1 - 2 * η) ≤ rk Z (ideal K y) + rk (span Kᵐᵒᵖ (od '' X'.pad t n)) Z :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) <|
      (le_rk a (by positivity) y).trans ((rk_add a le_rfl l _).trans_le (add_le_add le_rfl (rk_mono a le_rfl le_rfl le_sup_left)))
  refine (rk_mono f le_rfl (Submodule.span_mono subset_union_left) le_rfl).trans ?_
  have k0 : 0 ≤ X.κ i * (X.v / X'.v) / X'.κ n := by positivity
  replace low := mul_le_mul_of_nonneg_left low (mul_nonneg c0.le k0)
  rw [show c * (X.κ i * (X.v / X'.v) / X'.κ n) * (X'.κ n * (X'.v * monomial d t) * (1 - 2 * η)) = X.κ i * (c * (X.v * monomial d t) * (1 - 2 * η)) by field_simp] at low
  linear_combination all + main + low + mul_le_mul_of_nonneg_left small.le κ0.le + mul_le_mul_of_nonneg_right c1.le (mul_nonneg k0 (rk_nonneg (span Kᵐᵒᵖ (od '' X'.pad t n)) Z))

theorem Above.close [Fintype ι] (h : X.Above X') {s : F} {g : ι → F} {a : ι → σ → ℚ} (z : 0 ≤ r) (l : ∀ᶠ n in U', Close K δ (X'.κ n * r) (tens {s} (X'.pad t n)) (X'.row g a n))
    (p : 0 < ε) : ∀ᶠ i in U, Close K (δ + ε) (X.κ i * (X.v / X'.v * r + ε)) (tens {s} (X.pad t i)) (X.row g a i) := by
  have v := X.v_pos; have v' := X'.v_pos
  obtain ⟨B, m⟩ := h.exists_meter
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (half_pos p) (Fintype.card ι)
  obtain ⟨e, c, le⟩ := ((h.controls m t (half_pos p)).and (eventually_all.2 fun j => m.le (a j) q)).exists
  obtain ⟨n, ⟨-, y, ny, l⟩, c, le⟩ := (l.and (c.and (eventually_all.2 le))).exists
  filter_upwards [c, eventually_all.2 le] with i ⟨w, nw, c⟩ le
  have κ1 : (0 : ℝ) < X'.κ n := Nat.cast_pos.2 (X'.κ_pos n)
  have single (s : F) (A) : tens {s} A = (ev s * ·) '' (od '' A) := by simp [tens_eq, image_image]
  have one : Close K (δ + ε / 2) (X.κ i * (X.v / X'.v * r + ε / 2)) (tens {ev s} (X.pad t i)) (tens (X'.row g a n) (B e i)) := by
    obtain ⟨u, yu, wu, nu⟩ := exists_ideal_sup K (ev y) (ev (ev s) * w)
    have sp (s : F) (A) : span Kᵐᵒᵖ (tens {s} A) = (span Kᵐᵒᵖ (od '' A)).map (lmul K (ev s)) := by rw [single, Submodule.map_span]; rfl
    refine ⟨by positivity, u, by rw [norm_hom] at nu; linarith [rank_mul_le_right (ev (ev s)) w], ?_⟩
    rw [sp, Rk.map_left] at l ⊢
    rw [← Rk.self_inf] at l
    have f := (X.finite t i).image od
    rw [ENNReal.le_ofReal_iff_toReal_le (ne_top f le_rfl) (by positivity)]
    replace l : rk _ _ / X'.κ n ≤ r := (div_le_iff₀' κ1).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) l)
    refine le_trans (rk_mono f le_rfl le_rfl (sup_le ?_ fun x k => Submodule.mem_sup_right (wu (mul_dvd_mul_left _ k))))
      ((c (_ ⊓ (span Kᵐᵒᵖ (X'.row g a n) ⊔ ideal K y).comap (lmul K (ev s))) inf_le_left).trans (by gcongr))
    rw [← Submodule.map_le_iff_le_comap, ← times_map]
    exact (times_mono (Submodule.map_le_iff_le_comap.2 inf_le_right)).trans ((times_sup ..).trans_le (sup_le_sup (times_span ..).le ((times_ideal dvd_rfl).trans yu)))
  have two : excess K (X.κ i) (tens (X'.row g a n) (B e i)) (X.row (ev <| g ·) a i) < ε / 2 := by
    rw [row, tens_eq _ (B e i), image2_iUnion_left]
    refine (excess_iUnion ..).trans_lt ((Finset.sum_le_card_nsmul _ _ η fun j _ => ?_).trans_lt (by simpa using small))
    refine (excess_mono le_rfl (subset_of_eq ?_) (subset_iUnion_of_subset j (single ..).ge)).trans ((excess_lmul (ev (ev (g j))) ..).trans (le j).le)
    rw [single]; simp only [tens_eq, image_image2, image2_image_left, map_mul, mul_assoc]
  obtain ⟨γ, eq⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even ((countable_range g).insert s)
  have back {s : F} (e : ev s = γ • s) (A) : (GaussianFoundations.TestsBoundedBy.spare γ⁻¹ • ·) '' tens {ev s} A = tens {s} A := by
    have a (γ : 𝔖) (s : F) : GaussianFoundations.TestsBoundedBy.spare γ • ev s = ev (γ • s) := (move_smul _ (by simp) s).symm
    have b (γ : 𝔖) (s : F) : GaussianFoundations.TestsBoundedBy.spare γ • od s = od s := smul_move (by simp) s
    rw [e]; simp only [single, image_image, smul_mul', a, b, inv_smul_smul]
  have := (one.trans (.of_excess (by simp) two)).copy (GaussianFoundations.TestsBoundedBy.spare γ⁻¹)
  simp only [row, image_iUnion, back (eq s (.inl rfl)), fun j => back (eq (g j) (.inr ⟨j, rfl⟩))] at this
  exact this.weaken (by linarith) (by linarith)

end FormsAsCovers.Blur.True.Tower
