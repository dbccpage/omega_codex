import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.StableHulls
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.Volumes.Evenness
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Projection
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity

namespace SteinbergRankThree.Descent.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology RankTwoForms.Nagata

variable {G : HaarGroup} {B : Base G} {K : RankTwoForms.Ground} (σ : Same B.V K) {u : ℕ → ℕ} (t : Tendsto u (hyperfilter ℕ) atTop) {X Y : ℕ → Sys B.Ω}
  {Λ w : ℝ} [Agrees σ]

theorem hull_scale_eq (k : ℕ → ℕ) (x : (family B.V t).Over X) (l : 0 ≤ Λ) :
    ((family B.V t).scale k).hull X (2 * Λ) = 2 * ((fam K u).scale k).hull (fun n => image σ (X n)) Λ := by
  have t' : Tendsto (fun n => max (u n) 1 * max (k n) 1) 𝒩 atTop :=
    tendsto_atTop_mono (fun n => (le_max_left ..).trans (Nat.le_mul_of_pos_right _ (by positivity))) t
  have e (n) : 1 ≤ max (u n : ℝ) 1 * max (k n : ℝ) 1 := one_le_mul_of_one_le_of_one_le (le_max_right ..) (le_max_right ..)
  rw [show (family B.V t).scale k = family B.V t' by unfold Family.scale family; congr 1; simp [e],
    show (fam K u).scale k = fam K fun n => max (u n) 1 * max (k n) 1 by simp [Varieties.scale, e]]
  exact hull_eq σ t' x l

theorem vol_eq (x : (family B.V t).Over X) (r : (fam K u).Rational fun n => image σ (X n)) :
    (family B.V t).vol X = 2 * (fam K u).vol ((fam K u).cls fun n => image σ (X n)) := by
  have y := rational_of_image σ t x r
  obtain ⟨k, ⟨p, v⟩, h⟩ := (y.slow_pure.and (Varieties.hull_slow r)).exists
  rw [← Varieties.volume_eq_vol (.cls _)]
  generalize (fam K u).volume _ = c at h
  obtain ⟨Λ, l, a, b⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop c).and (eventually_ge_atTop ((family B.V t).vol X)))).exists
  have e := hull_scale_eq σ t k (x.pows k) l
  have same : ((fam K u).scale k).hull (fun n => image σ (X n ^ k n)) Λ = ((fam K u).scale k).hull (fun n => image σ (X n) ^ k n) Λ :=
    iInf_congr fun _ => ((fam K u).scale k).lim_congr (Eventually.mono x fun n x => by simp only [image_pow σ x])
  rwa [p.hull_eq (by positivity), v, same, h Λ l, min_eq_left a, min_eq_left (by linarith)] at e

theorem inter_eq (x : (family B.V t).Over X) (y : (family B.V t).Over Y) (r : (fam K u).Rational fun n => image σ (X n))
    (s : (fam K u).Rational fun n => image σ (Y n)) :
    (family B.V t).inter X Y = (fam K u).dot ((fam K u).cls fun n => image σ (X n)) ((fam K u).cls fun n => image σ (Y n)) := by
  have e : ∀ᶠ n in (fam K u).𝒰, ((fun n => image σ (X n)) * fun n => image σ (Y n)) n = image σ ((X * Y) n) :=
    (Eventually.and x y).mono fun n h => (image_mul σ h.1 h.2).symm
  have h := Family.vol_mul (rational_of_image σ t x r) (rational_of_image σ t y s)
  rw [vol_eq σ t x r, vol_eq σ t y s, vol_eq σ t (x.mul y) ((r.mul s).congr e), ← Varieties.cls_congr e, Varieties.cls_mul r s] at h
  simp only [Varieties.vol_eq_dot, map_add, LinearMap.add_apply] at h
  linarith [Varieties.dot_comm ((fam K u).cls fun n => image σ (X n)) ((fam K u).cls fun n => image σ (Y n))]

theorem proj_eq {α : K.S.SystemClass₂} (x : (family B.V t).Over X) (r : (fam K u).Rational fun n => image σ (X n)) (h : ∀ Y, K.S.Fixed Y →
    (fam K u).inter (((fam K u).cls fun n => Y ^ u n) * (fam K u).cls fun n => image σ (X n)) = RankTwoForms.Surf.dot (K.S.cls Y) α) :
    σ.cl ((family B.V t).proj X) = α := by
  obtain ⟨a, rfl⟩ := σ.cl.surjective α
  refine congrArg _ (Family.proj_eq (rational_of_image σ t x r) fun Y y => ?_)
  have f := (σ.fixed y.over).2 y
  have e : ∀ᶠ n in (fam K u).𝒰, image σ Y ^ u n = image σ ((family B.V t).line Y n) :=
    (t.eventually_ge_atTop 1).mono fun n l => by simp [Family.line, image_pow σ y.over, l]
  have c := f.converges_pow (t := 1) t (tendsto_const_nhds.congr' ((t.eventually_gt_atTop 0).mono fun _ _ => (div_self (by positivity)).symm))
  rw [inter_eq σ t (Family.rational_line _ y).over x (c.2.rational.congr e) r, ← Varieties.cls_congr e, Varieties.dot_apply, h _ f,
    ← σ.cl_cls y, σ.dot_cl]

theorem pads_width (z : 0 < w) {c : ℝ} (l : w < c) : ∀ᶠ p in B.V.pads w, B.V.Width p.1 c :=
  Surface.Var.eventually_pads.2 fun T m e => by
    filter_upwards [B.v.tower.thin_fits m, (B.v.tower.tendsto_width w).eventually_le_const l] with α f h
    exact B.V.width_mono f.width (e ▸ h)

theorem vol_le_of_width {𝓕 : Family B.V} (x : ∀ᶠ n in 𝓕.𝒰, B.V.Width (X n) (w * 𝓕.unit n)) : 𝓕.vol X ≤ w ^ 2 := by
  obtain ⟨C, c⟩ := B.V.exists_norm_cls_le
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨n, h, k⟩ := (x.and (Family.vol_le_cls (.of_width x) (x.mono fun n h => ⟨.of_width h, (c _ _ h).trans (mul_assoc ..).ge⟩) e)).exists
  exact sub_le_iff_le_add.1 (le_of_mul_le_mul_right (k.trans ((B.v.tower.volume_le h).trans (mul_pow ..).le)) (𝓕.sq_unit_pos n))

theorem vol_pad_le (𝓕 : Family B.V) (z : 0 < w) : ∀ᶠ p in 𝓕.pads (w * 𝓕.unit ·), (𝓕.vol fun n => (p n).1) ≤ w ^ 2 := by
  filter_upwards [𝓕.pads_of_eventually (.of_forall fun n => pads_width (B := B) (mul_pos z (𝓕.unit_pos n)) (lt_add_one _))] with p h
  refine Degree.le_of_small (fun δ => (w + δ) ^ 2) fun δ d => vol_le_of_width ?_
  filter_upwards [h, (𝓕.large.const_mul_atTop d).eventually_ge_atTop 1] with n h l using B.V.width_mono h (by linarith)

theorem le_hull_pad (𝓕 : Family B.V) (z : 0 < w) : ∀ᶠ p in 𝓕.pads (w * 𝓕.unit ·), w ^ 2 ≤ 𝓕.hull (fun n => (p n).1) (w ^ 2) := by
  have key (i n : ℕ) : ∀ᶠ p in B.V.pads (w * 𝓕.unit n), ∀ᶠ q in B.V.pads (1 / (i + 1) * 𝓕.unit n),
      w ^ 2 - 1 / (i + 1) ≤ 𝓕.term (fun _ => p.1) (w ^ 2) (n, q) := by
    have u := 𝓕.unit_pos n
    have : (B.v.polarised _ B.v.tower.small).pads 1 |>.NeBot := Polarised.pads_neBot _ one_pos
    obtain ⟨_, h⟩ := (B.v.isAdditive B.v.tower.small (1 / (i + 1) * 𝓕.unit n) (by positivity) (w * 𝓕.unit n) (by positivity) 1 one_pos 1 0
      (𝓕.unit n ^ 2 * w ^ 2) (by positivity) (𝓕.unit n ^ 2 * (1 / (i + 1))) (by positivity)).exists
    refine h.mono fun p h => h.mono fun q h => ?_
    rw [pow_zero, pow_one, mul_one, ← mul_assoc, min_eq_right (by rw [← mul_pow, mul_comm]; gcongr; simp; positivity)] at h
    rw [Family.term, ← div_div, le_div_iff₀' (by positivity), mul_sub]
    exact sub_le_comm.1 (abs_sub_le_iff.1 h).2
  filter_upwards [eventually_countable_forall.2 fun i => 𝓕.pads_of_eventually (.of_forall (key i)),
    𝓕.pads_over fun n => mul_pos z (𝓕.unit_pos n)] with p h o
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa using le_of_tendsto_of_tendsto' (lim.const_sub (w ^ 2)) ((Family.tendsto_hullAt o.1.sourced (sq_nonneg w)).comp
    (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall fun i => Set.mem_Ioi.2 (by positivity)⟩)) fun i =>
      Family.le_hullAt_of_eventually o.1.sourced (by positivity) (sq_nonneg w) (h i)

theorem pads_width_two (𝓕 : Family B.V) (z : 0 < w) : ∀ᶠ p in 𝓕.pads (w * 𝓕.unit ·), ∀ᶠ n in 𝓕.𝒰, B.V.Width (p n).1 (2 * w * 𝓕.unit n) :=
  𝓕.pads_of_eventually (P := fun n p => B.V.Width p.1 (2 * w * 𝓕.unit n)) <| .of_forall fun n =>
    have h := mul_pos z (𝓕.unit_pos n); pads_width h (by linarith)

theorem full_pad (z : 0 < w) : ∀ᶠ p in (family B.V t).pads (w * (family B.V t).unit ·), Full (fam K u) fun n => image σ (p n).1 := by
  filter_upwards [pads_width_two (family B.V t) z, vol_pad_le (family B.V t) z, le_hull_pad (family B.V t) z] with p h v l
  have r := rational_image σ t h
  have o := (Family.Rational.of_width (𝓕 := family B.V t) h).over
  have e := hull_eq σ t o (Λ := w ^ 2 / 2) (by positivity)
  rw [mul_div_cancel₀ _ two_ne_zero] at e
  exact (full_of_hull (v := w ^ 2 / 2) r (by positivity) (by linarith [vol_eq σ t o r]) (by linarith)).1

omit [Agrees σ] in
theorem exists_deg_le (w : ℝ) : ∃ D, ∀ X : ℕ → Sys B.Ω, (∀ᶠ n in 𝒩, B.V.Width (X n) (w * (family B.V t).unit n)) →
    ∀ i, (fam K u).deg (fun n => image σ (X n)) i ≤ D := by
  obtain ⟨C, c⟩ := B.V.exists_norm_cls_le
  refine ⟨‖σ.cl.toContinuousLinearMap‖ * (C * w), fun X h i => Varieties.deg_le_of_tilt fun Λ => ?_⟩
  refine Varieties.Over.tilt_le (h.mono fun n h => over_image σ (B.V.width_over h)) Λ.cast_nonneg (h.mono fun n h => ?_)
  have f : K.S.V.family.Rational fun _ => image σ (X n) := (σ.fixed (B.V.width_over h)).2 (.of_width h)
  have a := f.over.tilt_le_of_nat (f.tilt_le i) ((fam K u).mul_unit_nonneg_for_price Λ.cast_nonneg n)
  have b := (le_abs_self _).trans ((norm_le_pi_norm _ i).trans ((norm_fst_le _).trans (σ.cl.toContinuousLinearMap.le_opNorm_of_le (c _ _ h))))
  rw [RankTwoForms.Change.tilt_family, ← Varieties.degree_cls f] at a
  rw [ContinuousLinearEquiv.coe_coe, σ.cl_cls (.of_width h)] at b
  exact a.trans (b.trans (by simp [mul_assoc]))

theorem bounded_pad (z : 0 < w) (x : (family B.V t).Over X) (f : Full (fam K u) fun n => image σ (X n)) :
    ∃ C > 0, ∀ᶠ p in (family B.V t).pads (w * (family B.V t).unit ·), (family B.V t).BoundedBy (fun n => (p n).1 * X n) C := by
  obtain ⟨D, d⟩ := exists_deg_le σ t (2 * w)
  obtain ⟨C, c, big⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (∏ i, (D + (fam K u).deg (fun n => image σ (X n)) i)))).exists
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [pads_width_two (family B.V t) z, full_pad σ t z] with p h g Λ l
  have o := (Family.Rational.of_width (𝓕 := family B.V t) h).over
  have e := (even_of_full g).mul (even_of_full f)
  have same {Λ} (l : 0 ≤ Λ) : (family B.V t).hull (fun n => (p n).1 * X n) (2 * Λ) =
      2 * (fam K u).hull ((fun n => image σ (p n).1) * fun n => image σ (X n)) Λ := (hull_eq σ t (o.mul x) l).trans <| congrArg _ <|
    iInf_congr fun _ => (fam K u).lim_congr ((Eventually.and o x).mono fun n h => by simp only [Pi.mul_apply, image_mul σ h.1 h.2])
  replace big := (Finset.prod_le_prod₀ (fun i _ => add_nonneg (Varieties.deg_nonneg _ i) (Varieties.deg_nonneg _ i))
    fun i _ => add_le_add_left (d _ h i) _).trans big
  have dim {Λ} (l : C ≤ Λ) := (Varieties.Incl.refl e.over).hull_eq e.over e (big.trans l)
  refine (Family.hull_mono (X := fun n => (p n).1 * X n) (o.mul x) l (Λ' := 2 * (C + Λ)) (by linarith)).trans ?_
  rw [same c.le, same (by positivity), dim le_rfl, dim (by linarith)]

end SteinbergRankThree.Descent.Pads
