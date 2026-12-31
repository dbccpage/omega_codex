import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.ApproximateSpanSample

set_option maxHeartbeats 800000

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {η ε : ℝ}

theorem exists_hall_row {A Z : Set F} (fA : A.Finite) (fZ : Z.Finite) (w : F) (N : ℕ) (p : 0 < η) : ∃ u : Fin (N + 1) → F, (∀ j, u j ∈ span Kᵐᵒᵖ Z) ∧
    ∃ X ≤ span Kᵐᵒᵖ A, ∃ w' : F, ‖w'‖ ≤ ‖w‖ ∧ (N + 1) * rk (span Kᵐᵒᵖ A) X + rk (times Z X) (ideal K w') ≤ rk (span Kᵐᵒᵖ (tens A (range u))) (ideal K w) + η := by
  have := fZ.fintype
  have f := finite_tens fA fZ
  let V := span Kᵐᵒᵖ (ev '' A); let T := span Kᵐᵒᵖ (tens A Z); let ℓ (Y : Submodule Kᵐᵒᵖ F) := rk Y (ideal K w)
  have sub {Z : Set F} {z} (h : z ∈ span Kᵐᵒᵖ Z) : V.map (lmul K (od z)) ≤ span Kᵐᵒᵖ (tens A Z) := by
    rw [Submodule.map_span, image_image, span_le]
    exact image_subset_iff.2 fun a m => tens_subset_span subset_span (singleton_subset_iff.2 h) (by rw [tens_eq]; exact ⟨a, m, z, rfl, commute_evenEmbedding_oddEmbedding a z⟩)
  let Row := {u : Fin (N + 1) → F // ∀ j, u j ∈ span Kᵐᵒᵖ Z}; let Rel := {S : Submodule Kᵐᵒᵖ F // S.FG ∧ S ≤ T}
  have : Nonempty Row := ⟨0, by simp⟩
  let S₀ : Rel := ⟨⊥, Submodule.fg_bot, bot_le⟩
  have : Nonempty Rel := ⟨S₀⟩
  have le (u : Row) : reach (od ∘ u.1) V ≤ T := iSup_le fun j => by rw [comp_apply]; exact sub (u.2 j)
  have add {S Y} (a : S ≤ T) (b : Y ≤ T) : ℓ (S ⊔ Y) = ℓ S + rk Y (S ⊔ ideal K w) := by
    simp only [ℓ, rk]; rw [Rk.sup_left, ENNReal.toReal_add (ne_top f a) (ne_top f b)]
  have most {Y} (h : Y ≤ T) : ℓ Y ≤ ℓ T := rk_mono f le_rfl h le_rfl
  let φ (S : Rel) := ⨆ u : Row, ℓ (S.1 ⊔ reach (od ∘ u.1) V)
  have best (S : Rel) (u : Row) : ℓ (S.1 ⊔ reach (od ∘ u.1) V) ≤ φ S :=
    le_ciSup (f := fun u : Row => ℓ (S.1 ⊔ reach (od ∘ u.1) V)) ⟨_, forall_mem_range.2 fun u => most (sup_le S.2.2 (le u))⟩ u
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (2 * Fintype.card Z + 3)
  have pT : 0 ≤ ℓ T := rk_nonneg ..
  obtain ⟨Λ, pΛ, large⟩ : ∃ Λ > 0, Λ * δ = ℓ T + δ := ⟨(ℓ T + δ) / δ, by positivity, div_mul_cancel₀ _ q.ne'⟩
  obtain ⟨S, max⟩ : ∃ S : Rel, ∀ S' : Rel, ℓ S' - Λ * φ S' < ℓ S - Λ * φ S + δ := by
    obtain ⟨S, h⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ S : Rel, ℓ S - Λ * φ S) q)
    exact ⟨S, fun S' => (le_ciSup (f := fun S : Rel => ℓ S - Λ * φ S) ⟨ℓ T, forall_mem_range.2 fun S =>
      (sub_le_self _ (mul_nonneg pΛ.le (Real.iSup_nonneg fun _ => rk_nonneg ..))).trans (most S.2.2)⟩ S').trans_lt (sub_lt_iff_lt_add.1 h)⟩
  obtain ⟨u, near⟩ := exists_lt_of_lt_ciSup (sub_lt_self (φ S) (div_pos q pΛ))
  obtain ⟨l, few⟩ := exists_column (fun j => V.map (lmul K (od (u.1 j)))) (S.1 ⊔ ideal K w)
  rw [Rk.map_left, ← Rk.self_inf] at few
  obtain ⟨_, ker, ⟨B, rfl⟩, dense⟩ := Rk.exists_fg_near (ne_top (Y := ⊥) (fA.image ev) inf_le_left (X := V ⊓ ((⨆ j ∈ Iio l, V.map (lmul K (od (u.1 j)))) ⊔
    (S.1 ⊔ ideal K w)).comap (lmul K (od (u.1 l))))) (ε := .ofReal (δ / (N + 1))) (by positivity)
  have inV : span Kᵐᵒᵖ B ≤ V := ker.trans inf_le_left
  obtain ⟨W, c, lies⟩ := exists_lies fun b : B => b.1
  obtain ⟨g, off⟩ := Hall.exists_smul_off (fun z : Z => z.1) (c.preimage TestsBoundedBy.odd.injective)
  obtain ⟨y, all⟩ := countable_iff_exists_subset_range.1 (fZ.image (g • ·)).countable
  obtain ⟨θ, unit, -, swap⟩ := Serves.out (K := K) g⁻¹ ∅ y countable_empty (by simp)
  replace swap (z) (m : z ∈ Z) : z * emb K F θ = emb K F θ * g • z := by obtain ⟨k, e⟩ := all ⟨z, m, rfl⟩; simpa [e] using (swap k).symm
  have each (z : Z) : Rk ((span Kᵐᵒᵖ B).map (lmul K (od (z.1 * emb K F θ)))) (S.1 ⊔ ideal K w) ≤ .ofReal (2 * δ) := by
    have mz : z.1 * emb K F θ ∈ span Kᵐᵒᵖ Z := Submodule.smul_mem _ (op θ) (subset_span z.2)
    have under := (Submodule.map_mono inV).trans (sub mz)
    let S' : Rel := ⟨_, S.2.1.sup ((Submodule.fg_span B.finite_toSet).map _), sup_le S.2.2 under⟩
    suffices φ S' ≤ φ S + δ / Λ by
      have a := max S'; have b := mul_le_mul_of_nonneg_left this pΛ.le
      rw [add S.2.2 under] at a; rw [mul_add, mul_div_cancel₀ _ pΛ.ne'] at b
      exact (ENNReal.le_ofReal_iff_toReal_le (ne_top f under) (by positivity)).2 (show rk _ _ ≤ _ by linarith)
    refine ciSup_le fun v => ?_
    obtain ⟨G, gen⟩ := S.2.1
    obtain ⟨W', c', lies'⟩ := exists_lies (w, od ∘ u.1, od ∘ v.1, od (z.1 * emb K F θ), fun s : G => s.1)
    obtain ⟨E, _, units, -, d, onT⟩ := Hall.exists_units (R := K) (ι := Fin 2) (c'.preimage TestsBoundedBy.odd.injective)
    have comm {s : F} (h : Lies W' s) (a b) : Commute s (od (emb K F (E a b))) := (h.apart (lies_move _ ((OpHom.lies_iff _).2 (onT a b))) (disjoint_image_right.2 d)).comm
    simp only [lies_prod] at lies'
    have keep {Y : Set F} (a b) (h : ∀ s ∈ Y, Commute s (od (emb K F (E a b)))) : span Kᵐᵒᵖ Y ≤ (span Kᵐᵒᵖ Y).comap (lmul K (od (emb K F (E a b)))) := span_le.2 fun s m => by
      rw [SetLike.mem_coe, Submodule.mem_comap, lmul_apply, ← (h s m).eq]
      exact mem_of_eq_of_mem (congrArg (s * ·) (map_move _ (emb K F) (by simp) _).symm) ((span Kᵐᵒᵖ Y).smul_mem (op (od (E a b))) (subset_span m))
    let U : Row := ⟨fun j => v.1 j * emb K F (E 0 0) + u.1 j * emb K F (E 1 1) + if j = l then z.1 * emb K F θ * emb K F (E 0 1) else 0, fun j =>
      add_mem (add_mem (Submodule.smul_mem _ (op (E 0 0)) (v.2 j)) (Submodule.smul_mem _ (op (E 1 1)) (u.2 j))) (ite_mem.2 ⟨fun _ => Submodule.smul_mem _ (op (E 0 1)) mz, fun _ => zero_mem _⟩)⟩
    have key := Rk_triangular (V := V) (J := S.1 ⊔ ideal K w) (u := od ∘ u.1) (u' := od ∘ v.1) (U := od ∘ U.1) (E := fun a b => od (emb K F (E a b)))
      (units.map (od.comp (emb K F).toRingHom)) (fun a b => keep a b (forall_mem_image.2 fun _ _ => commute_evenEmbedding_oddEmbedding ..))
      (fun a b => sup_le (c := (S.1 ⊔ ideal K w).comap (lmul K (od (emb K F (E a b))))) (gen ▸ (keep a b fun s m => comm (lies'.2.2.2.2.apply ⟨s, m⟩) a b).trans
        (Submodule.comap_mono le_sup_left)) fun _ ⟨t, e⟩ => Submodule.mem_sup_right ⟨od (emb K F (E a b)) * t, by rw [lmul_apply, e, ← (comm lies'.1 a b).left_comm]⟩)
      (fun j => comm (lies'.2.1.apply j)) (fun j => comm (lies'.2.2.1.apply j)) (comm lies'.2.2.2.1) l self_notMem_Iio fun j => by
        simp only [U, comp_apply, map_add, map_mul, apply_ite od, map_zero]
    simp only [comp_apply] at key
    replace key := (add_le_add le_rfl (Rk.mono_left (sup_le_sup_left (Submodule.map_mono ker) _))).trans key
    replace key := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ne_top f (le U))) key
    rw [ENNReal.toReal_add (ne_top f (le u)) (ne_top f (sup_le (le v) under)), ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← rk, ← rk, ← rk] at key
    rw [sup_right_comm, sup_assoc, add S.2.2 (sup_le (le v) under)]
    linarith [best S U, add S.2.2 (le U), add S.2.2 (le u)]
  obtain ⟨θ', inv⟩ := ((unit.map (emb K F)).map od).exists_left_inv
  have pos : 0 ≤ Fintype.card Z * (2 * δ) + ℓ S := add_nonneg (by positivity) (rk_nonneg ..)
  have close : Close K ‖w‖ (Fintype.card Z * (2 * δ) + ℓ S) (image2 (fun b z : F => od (g • z) * b) (B : Set F) Z) ∅ := by
    refine ⟨pos, θ' * w, rank_mul_le_right .., (Rk.mono ?_ ?_).trans ((Rk.map_le (lmul K θ') (reach (fun z : Z => od (z.1 * emb K F θ)) (span Kᵐᵒᵖ B)) (ideal K w)).trans ?_)⟩
    · exact span_le.2 (image2_subset_iff.2 fun b k z m => ⟨_, mul_mem_reach (subset_span k) _ ⟨z, m⟩, by simp only [swap z m, map_mul, lmul_apply, ← mul_assoc, inv, one_mul]⟩)
    · exact le_sup_of_le_right (Submodule.map_le_iff_le_comap.2 fun _ => mul_dvd_mul_left _)
    rw [ENNReal.ofReal_add (by positivity) (rk_nonneg ..), rk, ENNReal.ofReal_toReal (ne_top f S.2.2), ← Rk.sup_self S.1]
    refine (Rk.triangle ..).trans (add_le_add_left ((Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun z _ => each z).trans ?_)) _)
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]; rfl
  obtain ⟨γ, eq⟩ := exists_move_on TestsBoundedBy.even fA.countable
  obtain ⟨γ₁, eq₁⟩ := exists_move_on TestsBoundedBy.odd fZ.countable
  obtain ⟨γ₂, eq₂⟩ := exists_move_on TestsBoundedBy.even (B.finite_toSet.image (γ⁻¹ • ·)).countable
  have e₁ (z : Z) : (γ₁ * g⁻¹) • g • z.1 = od z.1 := by rw [mul_smul, inv_smul_smul]; exact (eq₁ z z.2).symm
  have e₂ (b : B) : (γ₂ * γ⁻¹) • b.1 = ev (γ⁻¹ • b.1) := (mul_smul ..).trans (eq₂ _ ⟨b, b.2, rfl⟩).symm
  obtain ⟨γ₃, eq₃⟩ := exists_move_on TestsBoundedBy.odd (fZ.image (g • ·)).countable
  replace e₁ (z : Z) : (γ₁ * g⁻¹ * γ₃⁻¹) • od (g • z.1) = od z.1 := by rw [show od (g • z.1) = _ from eq₃ _ ⟨z, z.2, rfl⟩, mul_smul, inv_smul_smul, e₁]
  obtain ⟨k, a, b⟩ := Apart.exists_glue (x := fun z : Z => od (g • z.1)) (y := fun b : B => b.1) (g := γ₁ * g⁻¹ * γ₃⁻¹) (h := γ₂ * γ⁻¹)
    ((lies_pi.2 fun z => lies_move TestsBoundedBy.odd (off.apply z)).apart lies (disjoint_image_left.2 disjoint_compl_left))
    (Lies.apart (lies_pi.2 fun z => by rw [Pi.smul_apply, e₁]; exact (lies_move _ (Nominal.lies _)).mono (image_subset_range ..))
      (lies_pi.2 fun b => by rw [Pi.smul_apply, e₂]; exact (lies_move _ (Nominal.lies _)).mono (image_subset_range ..)) disjoint_halves.symm)
  obtain ⟨-, w', n, final⟩ := close.copy k
  obtain ⟨u₀, good⟩ := exists_lt_of_lt_ciSup (sub_lt_self (φ S₀) q)
  have back : (γ⁻¹ • ·) '' (ev '' A) = A := by rw [image_congr (f := ev) eq, image_image]; simp only [inv_smul_smul, image_id']
  refine ⟨u₀.1, u₀.2, span Kᵐᵒᵖ ((γ⁻¹ • ·) '' (B : Set F)), span_le.2 (image_subset_iff.2 fun s m => back ▸ copy_mem_span γ⁻¹ (inV (subset_span m))), w', n, ?_⟩
  have h₁ : rk (times Z (span Kᵐᵒᵖ ((γ⁻¹ • ·) '' (B : Set F)))) (ideal K w') ≤ _ := ENNReal.toReal_le_of_le_ofReal pos <| le_trans (Rk.mono (by
    rw [times_span, tens_eq, image_image2, image2_image_left]
    refine Submodule.span_mono (image2_congr fun s n z m => ?_).le
    rw [smul_mul', (commute_evenEmbedding_oddEmbedding ..).eq]; exact (congrArg₂ (· * ·) ((congrFun a ⟨z, m⟩).trans (e₁ _)) ((congrFun b ⟨s, n⟩).trans (e₂ _))).symm) (by simp)) final
  have h₂ : (N + 1) * rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ ((γ⁻¹ • ·) '' (B : Set F))) ≤ rk (reach (od ∘ u.1) V) (S.1 ⊔ ideal K w) + δ := by
    have : Rk (span Kᵐᵒᵖ ((γ⁻¹ • ·) '' (ev '' A))) (span Kᵐᵒᵖ ((γ⁻¹ • ·) '' (B : Set F))) ≤ Rk V (span Kᵐᵒᵖ B) :=
      Rk_image_le (MulSemiringAction.toRingHom 𝔖 K γ⁻¹) (DistribSMul.toAddMonoidHom F γ⁻¹) (by simp) _ fun _ => copy_mem_span γ⁻¹
    rw [back] at this
    replace few := ENNReal.toReal_mono (ne_top f (le u)) few
    rw [ENNReal.toReal_mul, ← Nat.cast_succ, ENNReal.toReal_natCast, Nat.cast_succ, ← le_div_iff₀' (by positivity)] at few
    rw [← le_div_iff₀' (by positivity), add_div]
    exact le_trans (ENNReal.toReal_le_add (this.trans (Rk.triangle _ (V ⊓ _) _)) (ne_top (fA.image ev) le_rfl) (ne_top (fA.image ev) inf_le_left))
      (add_le_add few (ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa only [sup_bot_eq] using dense.le)))
  have h₃ : φ S < φ S₀ + δ := lt_of_mul_lt_mul_left (by linarith [max S₀, most S.2.2, show 0 ≤ ℓ S₀ from rk_nonneg ..]) pΛ.le
  have h₄ : ℓ (S₀.1 ⊔ reach (od ∘ u₀.1) V) ≤ rk (span Kᵐᵒᵖ (tens A (range u₀.1))) (ideal K w) :=
    rk_mono (finite_tens fA (finite_range u₀.1)) le_rfl (sup_le bot_le (iSup_le fun j => by rw [comp_apply]; exact sub (subset_span ⟨j, rfl⟩))) le_rfl
  linarith [best S u, add S.2.2 (le u)]

namespace Tower
variable {J J' σ : Type} [Fintype σ] [Nonempty σ] {U : Ultrafilter J} {U' : Ultrafilter J'} {d : ℕ} [NeZero d] {X : Tower K F U σ d} {X' : Tower K F U' σ d} {t : σ → ℚ}

theorem Above.exists_iso (h : X.Above X') {B} (m : X.IsMeter X' B) (z : Pos t) (p : 0 < ε) : ∀ᶠ e in 𝓝[>] 0, ∀ᶠ n in U', ∀ᶠ i in U,
    ∃ u : Fin (⌊X.κ i * (X.v / X'.v) / X'.κ n⌋₊ + 1) → F, (∀ j, u j ∈ span Kᵐᵒᵖ (B e i)) ∧ Close K ε (X.κ i * ε) (od '' X.pad t i) (tens (od '' X'.pad t n) (range u)) := by
  have v := X.v_pos; have v' := X'.v_pos
  obtain ⟨c, ⟨c0, c1⟩, near⟩ : ∃ c ∈ Ioo (0 : ℝ) 1, (1 - c) * (X.v * monomial d t) < ε :=
    (Eventually.and (Ioo_mem_nhdsLT one_pos) (nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 1 0 (by simp)).eventually_lt_const p))).exists
  obtain ⟨T, ρ, T0, ρ0, big, ρe⟩ : ∃ T ρ, Pos T ∧ 0 < ρ ∧ ρ < 1 ∧ ρ * monomial d T = c * monomial d (T + t) := by
    obtain ⟨T, T0, big⟩ : ∃ T : ℚ, 0 < T ∧ c * (1 + 1 / T) ^ (d * Fintype.card σ) < 1 := ((eventually_gt_atTop 0).and <|
      ((((tendsto_const_nhds.div_atTop (tendsto_ratCast_atTop_iff.2 tendsto_id)).const_add 1).pow _).const_mul c).eventually_lt_const (by simpa)).exists
    refine ⟨T • t, _, fun j => mul_pos T0 (z j), by positivity, big, ?_⟩
    rw [show T • t + t = (T + 1) • t by module, monomial_smul, monomial_smul, mul_assoc, ← mul_assoc (_ ^ _), ← mul_pow]; congr 3; push_cast; field_simp
  have m0 := z.monomial d; have m1 := T0.monomial d; have m2 := (T0.add z).monomial d
  obtain ⟨η, q, lt, small⟩ : ∃ η > 0, 3 * η < ε ∧ X.v * monomial d t + 3 * η - c * (X.v * monomial d t) * (1 - 2 * η) + X.v * monomial d T * (10 * (3 * η) / (1 - ρ)) < ε :=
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
  obtain ⟨row, mem, Z, l, w', nw', hall⟩ := exists_hall_row (K := K) ((X'.finite t n).image od) (m.finite e i) u ⌊X.κ i * (X.v / X'.v) / X'.κ n⌋₊ (mul_pos κ0 q)
  obtain ⟨w, uw, yw, nw⟩ := exists_ideal_sup K w' (ev y)
  replace nw : ‖w‖ ≤ 3 * η := by rw [norm_hom] at nw; linarith
  refine ⟨row, mem, by positivity, u, by linarith, (ENNReal.le_ofReal_iff_toReal_le (ne_top ((X.finite t i).image od) le_rfl) (by positivity)).2 ?_⟩
  rw [Submodule.span_empty, bot_sup_eq] at hi all
  have a := (X'.finite t n).image od
  have f := ((X.finite t i).image od).union (finite_tens a (m.finite e i))
  have main := petridis a (m.finite e i) fin ((X'.finite (T + t) n).image od) (fun c i => X.scalar (sub i)) (nonempty_of lo)
    (mul_subset_iff.2 fun c i => forall_mem_image.2 fun s j => ⟨c * s, inc c i ⟨s, j, rfl⟩, by rw [map_mul, (X.scalar (sub i)).odd_eq_self]⟩) (by positivity) (mul_pos κ1 V0)
    ⟨ρ0, big⟩ (by positivity) (lo₁.trans_eq (m.eq e0 ..).symm) lo' ((ENNReal.toReal_le_of_le_ofReal pos hi).trans <| by
      grw [min_le_right]; linarith [mul_pos (mul_pos κ1 V0) q]) (by linarith) nw (yw (dvd_refl (ev y))) l
  rw [show ρ * (X.κ i * (X.v * monomial d T)) / (X'.κ n * (X'.v * monomial d (T + t))) = c * (X.κ i * (X.v / X'.v) / X'.κ n) by
    rw [div_eq_iff (by positivity)]; field_simp; linarith] at main
  replace all : rk _ _ ≤ _ := ENNReal.toReal_le_of_le_ofReal pos' all
  rw [rk_add f le_rfl ((span_le.2 (tens_subset_span subset_span (range_subset_iff.2 mem))).trans (Submodule.span_mono subset_union_right))] at all
  replace hall := (add_le_add (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (rk_nonneg ..)) (rk_mono (finite_tens a (m.finite e i)) (times_le l) le_rfl uw)).trans hall
  have low : X'.κ n * (X'.v * monomial d t) * (1 - 2 * η) ≤ rk Z (ideal K y) + rk (span Kᵐᵒᵖ (od '' X'.pad t n)) Z :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) <|
      (le_rk a (by positivity) y).trans ((rk_add a le_rfl l _).trans_le (add_le_add le_rfl (rk_mono a le_rfl le_rfl le_sup_left)))
  refine (rk_mono f le_rfl (Submodule.span_mono subset_union_left) le_rfl).trans ?_
  have k0 : 0 ≤ X.κ i * (X.v / X'.v) / X'.κ n := by positivity
  replace low := mul_le_mul_of_nonneg_left low (mul_nonneg c0.le k0)
  rw [show c * (X.κ i * (X.v / X'.v) / X'.κ n) * (X'.κ n * (X'.v * monomial d t) * (1 - 2 * η)) = X.κ i * (c * (X.v * monomial d t) * (1 - 2 * η)) by field_simp] at low
  linear_combination all + hall + main + low + mul_le_mul_of_nonneg_left small.le κ0.le + mul_le_mul_of_nonneg_right c1.le (mul_nonneg k0 (rk_nonneg (span Kᵐᵒᵖ (od '' X'.pad t n)) Z))

end Tower
end FormsAsCovers.Blur.True
