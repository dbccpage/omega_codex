import Gln.GaussianModel.SteinbergRankThree.Line.Box.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Flow.CountInvariance
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Main

noncomputable section
namespace SteinbergRankThree.Line.Box
open GaussianFoundations Maass Maass.Legs Maass.Legs.Box Filter Topology Finset MeasureTheory NumberField NumberField.mixedEmbedding Metric
open GaussianFoundations.Ideles hiding Class fine
open scoped Classical BigOperators

instance : Scales := ⟨fun 𝓦 X _ D => Flowing.count_mul (ExactLines.out 𝓦) X D⟩

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {κ ε : ℝ} (P : Legs.Pattern L (mixedSpace F)) {z : Adele F} (𝓦 : Wide τ F L) (u : Dial L)

theorem count_sub_le {𝓑 : Blocks F L} {Y Y' : 𝓑.Line} {X X' s m} {h : ℝ} (M : Match 𝓦 X s m Y) (M' : Match 𝓦 X' s m Y')
    (n : Y.pts.Nonempty) (n' : Y'.pts.Nonempty) (a : |Y'.share - Y.share| ≤ h)
    (b : ∀ t ∈ Set.Icc 0 1, profile 𝓦.toMatrices X' #Y'.pts t ≤ profile 𝓦.toMatrices X #Y.pts t + h) : Y'.count m 1 - Y.count m 1 ≤ 2 * h := by
  simp only [M.count_eq n fun D => Scales.out 𝓦 X D M.s_pos, M'.count_eq n' fun D => Scales.out 𝓦 X' D M.s_pos, ← expect_sub_distrib]
  refine expect_le (nonempty_range_iff.2 M.m_pos.ne') fun α i => expect_le nonempty_range_add_one fun l j => ?_
  have le {a : ℕ} (h : a ≤ m) : (a / m : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast h) m.cast_nonneg
  have c : |max (α / m - l / m * Y'.share) 0 - max (α / m - l / m * Y.share) 0| ≤ h := by
    grw [abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), le (mem_range_succ_iff.1 j), one_mul, abs_sub_comm, a]
  have := b (max (α / m - l / m * Y.share) 0) ⟨le_max_right .., max_le
    ((sub_le_self _ (by unfold Blocks.Line.share; positivity)).trans (le (mem_range.1 i).le)) zero_le_one⟩
  linarith [abs_le.1 ((abs_profile_sub (ExactLines.out 𝓦) (X := X') (#Y'.pts).cast_nonneg).trans c)]

theorem exists_congruent (k : 0 < κ) (e : 0 < ε) : ∃ h > 0, ∀ {X : Marked F L} {A R ρ r p θ n s},
    Reads u X A R κ → IsRadius A ρ r → Bubbling A ρ p θ n h → 0 < s →
    (∀ a ∈ A, |(#(keep X (Close p θ a)).support / #(A.filter (Close p θ a)) - #X.support / #A : ℝ)| ≤ h ∧
      ∀ t ∈ Set.Icc 0 1, profile 𝓦.toMatrices (keep X (Close p θ a)) #(A.filter (Close p θ a)) t ≤ profile 𝓦.toMatrices X #A t + h) →
    ∃ a ∈ R, distAt ((h * s * n * Real.log (pnorm p)) • 𝓦.div (some p))
      (value 𝓦.toMatrices u X s a) (value 𝓦.toMatrices u (keep X (Close p θ a)) s a) ≤ ε := by
  obtain ⟨C, c, H⟩ : ∃ C > 0, ∀ 𝓑 : Blocks F L, 𝓑.Bubbles C := ⟨_, by positivity, fun 𝓑 => 𝓑.bubbles⟩
  obtain ⟨m, m0, small⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat ((C * (C + 4) / κ + 26) / κ)).eventually_le_const e)).exists
  obtain ⟨h, h0, hm⟩ : ∃ h > 0, m * h = (m : ℝ)⁻¹ := ⟨(m : ℝ)⁻¹ / m, by positivity, by field⟩
  have h1 : h ≤ (m : ℝ)⁻¹ := hm ▸ le_mul_of_one_le_left h0.le (mod_cast m0)
  refine ⟨h, h0, @fun X A R ρ r p θ n s reads radius b s0 same => ?_⟩
  obtain ⟨𝓑, Y, rfl, M⟩ := exists_match 𝓦 reads.support_subset s0 m0
  simp only [← pts_bubble] at same
  have ne := reads.nonempty.mono reads.subset
  have pos : 0 < κ * m := by positivity
  have share (a) (i : a ∈ Y.pts) : |(Y.bubble p θ a).share - Y.share| ≤ h := by
    rw [M.share_eq ne, (M.bubble p θ a).share_eq (b.nonempty i), sub_sub_sub_cancel_left, abs_sub_comm]; exact (same a i).1
  have drop : Y.drop m 1 p θ ≤ 2 * h := sub_le_iff_le_add.2 <| expect_le ne fun a i => sub_le_iff_le_add.1 <|
    count_sub_le 𝓦 M (M.bubble p θ a) ne (b.nonempty i) (share a i) (same a i).2
  have v := posDiv 𝓦 p (mul_pos (mul_pos h0 s0) b.n_pos)
  have sum := (H 𝓑).congruent Y (g := m) (k := 1) radius (b.line (by omega)) le_rfl fun a i => (share a i).trans h1
  rw [M.size.div_eq, smul_smul, mul_one, show h * (m * (1 : ℕ)) * n * Real.log (pnorm p) * (s / m) = h * s * n * Real.log (pnorm p) by simp [field]] at sum
  generalize (h * s * n * Real.log (pnorm p)) • 𝓦.div (some p) = V at *
  obtain ⟨a, i, -, mean⟩ := reads.exists_le M.mark k (c := C * (C + 4) / m) (fun _ => expect_nonneg fun _ _ => distAt_nonneg v ..) (by positivity)
    (sum.trans (by linear_combination C * #Y.pts * (h1 + (m : ℝ) * drop + (C + 2) * hm)))
  have j := reads.subset i
  have t := reads.eq_top a i
  have := ne.card_pos; have := (b.nonempty j).card_pos
  obtain ⟨n, hi, lo, l⟩ := reads.exists_cells m
  have : NeZero n := .of_pos (Nat.cast_pos.1 (pos.trans_le lo))
  have big : 2 ≤ 2 / (κ * m) * n := by grw [← lo, div_mul_cancel₀ _ pos.ne']
  have l' : |(#(keep X (Close p θ a)).support / #(Y.bubble p θ a).pts * m - n : ℝ)| ≤ 2 := by
    grw [abs_sub_le _ _ _, l, ← sub_mul, abs_mul, (same a j).1, Nat.abs_cast, mul_comm, hm, m.cast_inv_le_one, one_add_one_eq_two]
  refine ⟨a, i, le_trans ?_ small⟩
  grw [distAt_value_le u (ExactLines.out 𝓦) s0 (one_le_two.trans big) t reads.off (by positivity)
    (abs_mass_sub s0 (by positivity) (by positivity) (l.trans (one_le_two.trans big))) (keep_eq_top t) (class_keep reads.off) (by positivity)
    (abs_mass_sub s0 (by positivity) (by positivity) (l'.trans big)) v, mean_range_le (c := C * (C + 4) / κ + 10) (fun _ => distAt_nonneg v ..) pos lo hi]
  · exact le_of_eq (by field)
  rw [expect_eq_sum_div_card, card_range, div_right_comm, div_le_div_iff_of_pos_right (by positivity)] at mean
  have := (sum_le_sum fun _ _ => (abs_sub_le_iff.1 (abs_distAt_sub_le v ..)).2).trans <|
    sum_add_distrib.trans_le (add_le_add (M.sum_dist ne t) ((M.bubble p θ a).sum_dist (b.nonempty j) (keep_eq_top t)))
  rw [sum_sub_distrib] at this; linarith

variable (o : ∀ y, On u.sitesᶜ (P y))
include o

theorem congruent_of_clear (c : ∀ᶠ y in 𝓝 (arch z), P y = ⊤) (e : 0 < ε) : ∃ h > 0, ∃ S ∈ (cofinite : Filter (Place F)), ∀ᶠ x in Ideles.fine F,
    ∀ s > 0, ∀ p ∈ S, ∀ j : ℕ, distAt ((h * (s * (inorm x)⁻¹) * Real.log (pnorm p)) • 𝓦.div (some p))
      (value 𝓦.toMatrices u (P.line (x * primeIdele p ^ j) z) s 0) (value 𝓦.toMatrices u (P.line x z) s 0) ≤ 3 * ε := by
  have H := ExactLines.out 𝓦
  obtain ⟨t, W, T, κ, k, reads⟩ := exists_reads P 𝓦 u o c e
  obtain ⟨h, h0, congr⟩ := exists_congruent 𝓦 u k e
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

theorem isBox (m : P.mark z = ⊤) : IsBox (fun p => 𝓦.div (some p)) (P.box 𝓦.toMatrices u z) := by
  have H := ExactLines.out 𝓦
  refine ⟨P.box_on H u o m, P.box_level H u m, fun _ => P.near_class H u o m, fun ε e => ?_, fun ε e => ?_⟩ <;>
    have d : 0 < ε / 5 := (by positivity) <;> obtain ⟨P', o', c, near⟩ := exists_near_clear P 𝓦 u o m d
  · refine (eventually_exists_near_value_ht_le P' 𝓦 u o' c d).imp fun C h => eventually_class.2 <| (h.and near).mono fun x h s p =>
      (h.1 s p).imp fun B b => ⟨b.1, ?_, exp_pos_mk x ▸ b.2.2⟩
    exact (dist_triangle_right ..).trans ((add_le_add b.2.1 (h.2 s p)).trans (by linarith))
  obtain ⟨h, h0, S, big, congr⟩ := congruent_of_clear P' 𝓦 u o' c d
  refine ⟨h, h0, S, big, eventually_class.2 ?_⟩
  filter_upwards [congr, near, eventually_prime near] with x congr near near' s s0 p i j
  have := (le_abs_self _).trans <| (abs_distAt_sub_le (posDiv 𝓦 p (mul_pos h0 (mul_pos s0 (inv_pos.2 (inorm_pos x))))) ..).trans
    (add_le_add (near' p j s s0) (near s s0))
  rw [exp_pos_mk, primeClass, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul]
  linarith [congr s s0 p i j]

omit o in
instance boxes : Boxes := ⟨fun 𝓦 u P _ => isBox P 𝓦 u, Legs.Boxes.near⟩

end SteinbergRankThree.Line.Box
