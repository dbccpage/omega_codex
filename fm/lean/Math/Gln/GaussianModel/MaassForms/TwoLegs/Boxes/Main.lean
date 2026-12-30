import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Counts

noncomputable section
namespace Maass.Legs.Box
open GaussianFoundations Filter Topology Finset MeasureTheory NumberField NumberField.mixedEmbedding Metric
open GaussianFoundations.Ideles hiding Class fine
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {ε : ℝ} (P : Pattern L (mixedSpace F)) {z : Adele F}

theorem exists_clear (z : Adele F) (e : 0 < ε) : ∃ P' : Pattern L (mixedSpace F), (∀ y, P' y = ⊤ ∨ P' y = P y) ∧ (∀ᶠ y in 𝓝 (arch z), P' y = ⊤) ∧
    ∀ᶠ x in Ideles.fine F, Differ (P.line x z) (P'.line x z) (ε / inorm x) := by
  have t := tendsto_measure_cthickening_of_isCompact (μ := volume) (isCompact_singleton (x := arch z))
  rw [measure_singleton] at t
  obtain ⟨δ, ⟨l, l'⟩, d : 0 < δ⟩ := ((((((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).div_const (covol F)).eventually_lt_const (u := ε)
    (by simpa)).and (t.eventually_lt_const (frequently_ae_iff.1 P.pos).bot_lt)).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  simp only [Function.comp, cthickening_singleton _ d.le] at l l'
  have c := isCompact_cylinder (isCompact_closedBall (arch z) δ)
  refine ⟨⟨fun y => if dist y (arch z) ≤ δ then ⊤ else P y, Set.finite_range_ite Set.finite_range_const P.finite, fun y => ?_,
    P.bounded.subset fun y h k => h (by simp [k]), ?_, fun h => l'.not_ge (measure_mono_ae (h.mono fun y h n => ?_))⟩, fun _ => ite_eq_or_eq ..,
    mem_of_superset (closedBall_mem_nhds _ d) fun y h => ite_eq_left h, ?_⟩
  · split; exacts [Class.top _, P.neutral _]
  · filter_upwards [P.steady, compl_mem_ae_iff.2 (Measure.addHaar_sphere volume (arch z) δ)] with y h n
    have t := ((continuous_id (X := mixedSpace F)).dist (continuous_const (y := arch z))).tendsto y
    obtain k | k := lt_or_gt_of_ne n
    · filter_upwards [t.eventually_le_const k] with y' k' using (ite_eq_left k').trans (ite_eq_left k.le).symm
    · filter_upwards [t.eventually_const_lt k, h] with y' k' h using (ite_eq_right k'.not_ge).trans (h.trans (ite_eq_right k.not_ge).symm)
  · exact by_contra fun k => h ((ite_eq_right k).trans_ne n)
  refine (sites_lt c ((volume_cylinder measurableSet_closedBall).trans_lt l)).mono fun x h => ⟨(finite_sites c x z).toFinset, ?_, fun a n =>
    ite_congr rfl (fun i => (ite_eq_right fun k => n ((Set.Finite.mem_toFinset _).2 ⟨k, i⟩)).symm) fun _ => rfl⟩
  rw [le_div_iff₀' (inorm_pos x), ← Set.ncard_eq_toFinset_card _ (finite_sites c x z)]; exact (h z).le

theorem mark_of_clear (c : ∀ᶠ y in 𝓝 (arch z), P y = ⊤) : P.mark z = ⊤ := ite_eq_right_iff.2 fun _ => c.self_of_nhds

theorem exp_pos_mk (x : Idele F) : Real.exp (pos (x : Cl F)) = (inorm x)⁻¹ := by rw [inorm_eq_exp, Real.exp_neg, inv_inv]

variable [ExactLines] [HasBlocks] (𝓦 : Wide τ F L) (u : Dial L) (o : ∀ y, On u.sitesᶜ (P y))

section
include o

theorem exists_near_clear (m : P.mark z = ⊤) (e : 0 < ε) : ∃ P' : Pattern L (mixedSpace F), (∀ y, On u.sitesᶜ (P' y)) ∧ (∀ᶠ y in 𝓝 (arch z), P' y = ⊤) ∧
    ∀ᶠ x : Idele F in Ideles.fine F, ∀ s > 0, dist (P.box 𝓦.toMatrices u z x s) (value 𝓦.toMatrices u (P'.line x z) s 0) ≤ ε := by
  obtain ⟨δ, d, h⟩ := P.value_near (ExactLines.out 𝓦) u o e
  obtain ⟨P', k, c, D⟩ := exists_clear P z d
  have o' (y) : On u.sitesᶜ (P' y) := by obtain k | k := k y <;> rw [k]; exacts [Class.top _, o y]
  refine ⟨P', o', c, (h.and D).mono fun x h s p => ?_⟩
  rw [P.box_mk (ExactLines.out 𝓦) u m p]
  exact h.1 z _ h.2 (fun _ => P'.class_mark o' _) m (by simpa using mark_of_clear P' c) s p

variable (c : ∀ᶠ y in 𝓝 (arch z), P y = ⊤)
include c

theorem exists_reads (e : 0 < ε) : ∃ (t : Idele F) (W : Set (Adele F)), (∀ w, P.mark w ≠ ⊤ → t.1 * w ∈ cube F 1) ∧ ∃ κ > 0, ∀ᶠ x in Ideles.fine F,
    (∃ R, Reads u (P.line x z) (points t x z) R κ ∧ ∀ a ∈ R, site x z a ∈ W) ∧
      ∀ z' ∈ W, ∀ s > 0, dist (value 𝓦.toMatrices u (P.line x z) s 0) (value 𝓦.toMatrices u (P.line x z') s 0) ≤ ε := by
  obtain ⟨t, T, T'⟩ := exists_shrink P z
  obtain ⟨δ₁, d₁, near⟩ := P.near_address (ExactLines.out 𝓦) u o e
  obtain ⟨δ₂, d₂, clear⟩ := nhds_basis_closedBall.eventually_iff.1 c
  obtain ⟨δ, d, l₁, l₂, l⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ 1 := ⟨δ₁ ⊓ δ₂ ⊓ 1, by positivity, by simp⟩
  have m {z'} (h : z' - z ∈ cube F δ) : P.mark z' = ⊤ :=
    ite_eq_right_iff.2 fun _ => clear (by simpa only [mem_closedBall_iff_norm, map_sub] using h.1.trans l₂)
  have v : 0 < volume.real (interior (cube F δ)) := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (interior_mem_nhds.2 (cube_mem_nhds d))).ne'
    (measure_ne_top_of_subset interior_subset isCompact_cube.measure_ne_top)
  obtain ⟨κ, k, lt⟩ := exists_pos_mul_lt (lt_min v P.mass_pos) (2 * size t 1)
  rw [lt_min_iff] at lt
  refine ⟨t, {z' | z' - z ∈ cube F δ}, T, κ, k, ?_⟩
  filter_upwards [near, lt_sites isCompact_cube subset_rfl lt.1, (P.tendsto_card_support tendsto_id fun _ => z).eventually_const_le lt.2,
    (tendsto_points t tendsto_id fun _ => z).eventually_le_const (lt_two_mul_self (size_pos t 1))] with x near a b n
  have f := finite_sites (isCompact_cube (r := δ)) x 0
  have i {a} (h : a ∈ f.toFinset) : site x z a - z ∈ cube F δ := by simpa [site] using h
  have le {N : ℝ} (h : 2 * size t 1 * κ ≤ inorm x * N) : κ * #(points t x z) ≤ N :=
    le_of_mul_le_mul_left (by dsimp only [id] at n; linear_combination h + κ * n) (inorm_pos x)
  exact ⟨⟨f.toFinset, ⟨fun _ => P.class_mark o _, support_subset P T x z, fun a h => mem_points.2 (by simpa using T' _ (cube_mono l (i h))),
    ⟨0, by simpa using mem_of_mem_nhds (cube_mem_nhds (K := F) d)⟩, fun a h => m (i h), le b, le (Set.ncard_eq_toFinset_card _ f ▸ (a 0).le)⟩, fun _ => i⟩,
    fun z' h => near z z' (mark_of_clear P c) (m h) (small_one (K := F) ▸ cube_mono l₁ h)⟩

theorem eventually_exists_near_value_ht_le (e : 0 < ε) : ∃ C, ∀ᶠ x in Ideles.fine F, ∀ s > 0,
    ∃ B, Bdl B ∧ dist B (value 𝓦.toMatrices u (P.line x z) s 0) ≤ ε + ε ∧ ht B ≤ C * (s * (inorm x)⁻¹) := by
  obtain ⟨t, W, -, κ, k, reads⟩ := exists_reads P 𝓦 u o c e
  obtain ⟨C, cheap⟩ := exists_bdl_near_value_ht_le_mul 𝓦 u k e
  refine ⟨C * GaussianFoundations.Theta.radiusSize F / inorm t, ?_⟩
  filter_upwards [reads, isRadius_points t] with x ⟨⟨R, reads, w⟩, near⟩ r s p
  obtain ⟨a, m, B, b, d, l⟩ := cheap reads (r z) (div_pos (GaussianFoundations.Theta.radiusSize_pos F) (inorm_pos _)).le p
  rw [← value_affine (ExactLines.out 𝓦) u p (reads.eq_top a m) one_ne_zero (X' := P.line x (site x z a)) (by simp)] at d
  exact ⟨B, b, (dist_triangle_right ..).trans (add_le_add d (near _ (w a m) s p)), l.trans_eq (by rw [map_mul]; ring)⟩

theorem congruent_of_clear [Scales] (two : Module.finrank ℚ F = 2) (e : 0 < ε) : ∃ h > 0, ∃ S ∈ (cofinite : Filter (Place F)), ∀ᶠ x in Ideles.fine F,
    ∀ s > 0, ∀ p ∈ S, ∀ j : ℕ, distAt ((h * (s * (inorm x)⁻¹) * Real.log (pnorm p)) • 𝓦.div (some p))
      (value 𝓦.toMatrices u (P.line (x * primeIdele p ^ j) z) s 0) (value 𝓦.toMatrices u (P.line x z) s 0) ≤ 3 * ε := by
  have H := ExactLines.out 𝓦
  obtain ⟨t, W, T, κ, k, reads⟩ := exists_reads P 𝓦 u o c e
  obtain ⟨h, h0, congr⟩ := exists_congruent 𝓦 u two k e
  obtain ⟨S, big, fits⟩ := bubbling_points t h0
  obtain ⟨G, g, same⟩ := eventually_prod_self_iff'.1 (profile_uniform 𝓦 P T h0)
  have share := eventually_comap.1 (Metric.tendsto_nhds.1 (tendsto_share P t (tendsto_comap (f := Prod.fst)) Prod.snd) _ (half_pos h0))
  have h1 := div_pos (mul_pos h0 (GaussianFoundations.Theta.density_pos F)) (inorm_pos t)
  refine ⟨_, h1, S, big, ?_⟩
  filter_upwards [reads, fits, g, share, eventually_prime (reads.and ((isRadius_points t).and (share.and g)))] with x ⟨_, near⟩ fits g share k s s0 p i j
  obtain ⟨⟨⟨R, reads, w⟩, near'⟩, r, share', g'⟩ := k p j
  obtain ⟨unit, fits⟩ := fits p i
  obtain ⟨a, m, l⟩ := congr reads (r z) (fits j z) s0 fun a m => by
    have b := keep_points P unit m
    rw [card_close m, ← card_affine one_ne_zero b]
    refine ⟨(dist_triangle_right ..).trans ((add_le_add (share (x, _) rfl).le (share' (_, z) rfl).le).trans (add_halves h).le), fun θ n => ?_⟩
    rw [profile, ← count_affine H one_pos one_ne_zero b]
    exact same _ g _ g' θ n _ z
  rw [← value_affine H u s0 (keep_eq_top (reads.eq_top a m)) one_ne_zero (keep_points P unit (reads.subset m)),
    ← value_affine H u s0 (reads.eq_top a m) one_ne_zero (X' := P.line (x * primeIdele p ^ j) (site (x * primeIdele p ^ j) z a)) (by simp),
    show h * s * (GaussianFoundations.Theta.density F / inorm (t * x)) = h * GaussianFoundations.Theta.density F / inorm t * (s * (inorm x)⁻¹) by rw [map_mul]; ring] at l
  have := (le_abs_self _).trans <| (abs_distAt_sub_le (posDiv 𝓦 p (mul_pos h1 (mul_pos s0 (inv_pos.2 (inorm_pos x))))) ..).trans
    (add_le_add (near' _ (w a m) s s0) (near _ (w a m) s s0))
  linarith

omit c in
theorem isBox [Scales] (two : Module.finrank ℚ F = 2) (m : P.mark z = ⊤) : IsBox (fun p => 𝓦.div (some p)) (P.box 𝓦.toMatrices u z) := by
  have H := ExactLines.out 𝓦
  refine ⟨P.box_on H u o m, P.box_level H u m, fun _ => P.near_class H u o m, fun ε e => ?_, fun ε e => ?_⟩ <;>
    have d : 0 < ε / 5 := (by positivity) <;> obtain ⟨P', o', c, near⟩ := exists_near_clear P 𝓦 u o m d
  · refine (eventually_exists_near_value_ht_le P' 𝓦 u o' c d).imp fun C h => eventually_class.2 <| (h.and near).mono fun x h s p =>
      (h.1 s p).imp fun B b => ⟨b.1, ?_, exp_pos_mk x ▸ b.2.2⟩
    exact (dist_triangle_right ..).trans ((add_le_add b.2.1 (h.2 s p)).trans (by linarith))
  obtain ⟨h, h0, S, big, congr⟩ := congruent_of_clear P' 𝓦 u o' c two d
  refine ⟨h, h0, S, big, eventually_class.2 ?_⟩
  filter_upwards [congr, near, eventually_prime near] with x congr near near' s s0 p i j
  have := (le_abs_self _).trans <| (abs_distAt_sub_le (posDiv 𝓦 p (mul_pos h0 (mul_pos s0 (inv_pos.2 (inorm_pos x))))) ..).trans
    (add_le_add (near' p j s s0) (near s s0))
  rw [exp_pos_mk, primeClass, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul]
  linarith [congr s s0 p i j]

end

instance boxes [Scales] : Boxes where
  isBox 𝓦 u P _ two o := isBox P 𝓦 u o two
  near 𝓦 u P o _ e := (P.near_address (ExactLines.out 𝓦) u o e).imp fun _ h => ⟨h.1, eventually_class.2 <| h.2.mono fun x h z z' m m' n s p => by
    rw [P.box_mk (ExactLines.out 𝓦) u m p, P.box_mk (ExactLines.out 𝓦) u m' p]; exact h z z' m m' n s p⟩

end Maass.Legs.Box
