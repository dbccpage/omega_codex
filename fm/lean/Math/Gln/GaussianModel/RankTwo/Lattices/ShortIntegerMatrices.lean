import Gln.GaussianModel.RankTwo.Lattices.RandomPoints

namespace RankTwoForms.Lattices
open Filter MeasureTheory
open scoped MatrixGroups

theorem exists_reduced : ∃ C > 0, ∀ (B : G) (A : ℝ), (∀ v, 1 ≤ markAt (mark B) v) → (∀ v, markAt (mark B) v ≤ A) →
    ∃ k : FldInt, size (B * slide (toAdele k)) ≤ C * A :=
  ⟨6 * angleSize, mul_pos (by simp) angleSize_pos, fun B A o l => ⟨-Adele.floor (angle B), (size_le_of_box ((o Classical.ofNonempty).trans (l _)) le_rfl
    ⟨⟨mark_ne_zero _, by simpa⟩, by simpa [angle_mul_slide, sub_eq_add_neg] using Adele.sub_floor_mem (angle B)⟩ (by simpa)).trans_eq (mul_one _)⟩⟩

theorem Spread.size_of_slope {g k : G} {C m : ℝ} (o : 1 ≤ C) (p : 0 < m) (z : k 0 1 = 0) (a : size g ≤ C * m ∧ ∀ v, m ≤ ‖(g 1 1).1 v‖)
    (b : size (g * k) ≤ C * m ∧ ∀ v, m ≤ ‖((g * k) 1 1).1 v‖) : size k ≤ C + 0 + (C + C * C + C) := by
  have s {g : G} (l : size g ≤ C * m) i j v := (Adele.norm_apply_le _ v).trans ((abs_le_size g i j).trans l)
  have d {x y w : Adele} {D} (o : 1 ≤ D) (l : ∀ v, m ≤ ‖y.1 v‖) (u : ∀ v, ‖w.1 v‖ ≤ D * m) (e : x * y = w) : ‖x‖ ≤ D :=
    (Adele.norm_le_iff o).2 fun v => le_of_mul_le_mul_right (by grw [← u v, l v, ← norm_mul, ← e]; rfl) p
  have x : ‖k 0 0‖ ≤ C := d o b.2 (s a.1 1 1) (by rw [mul_entry]; linear_combination g 1 1 * det_eq k + (k 0 0 * g 1 0 + g 1 1 * k 1 0) * z)
  refine (size_eq k).trans_le (add_le_add (add_le_add x (by simp [z])) (add_le_add ?_ (d o a.2 (s b.1 1 1) (by rw [mul_entry, z]; ring))))
  exact d (w := (g * k) 1 0 - g 1 0 * k 0 0) (by nlinarith) a.2 (fun v => (norm_sub_le_of_le (s b.1 1 0 v)
    (norm_mul_le_of_le (s a.1 1 0 v) ((Adele.norm_apply_le _ v).trans x))).trans_eq (by ring)) (by rw [mul_entry]; ring)

theorem Spread.exists_matrices : ∃ c > 0, ∃ C ≥ 1, ∀ᶠ m : ℝ in atTop, ∃ S : Finset IntMat, c * m ^ (2 * fldDeg) ≤ S.card ∧
    ∀ γ ∈ S, γ ∈ IntMat.even ∧ size (ofInt γ) ≤ C * m ∧ ∀ v, m ≤ ‖(ofInt γ 1 1).1 v‖ := by
  obtain ⟨D, e, o⟩ : ∃ D, 8 + 6 * angleSize * 1 = D ∧ 1 ≤ D := ⟨_, rfl, by linarith [angleSize_pos]⟩
  have k := isCompact_move (2 * D)⁻¹
  have n := nhds_one_basis.mem_of_mem (by positivity : 0 < (2 * D)⁻¹)
  set V := {g | move g ≤ (2 * D)⁻¹}
  have v : 0 < volume.real V := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n).ne' k.measure_ne_top
  have a : 0 < volume.real (((↑) : G → G ⧸ Γm 1) '' V) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (QuotientGroup.isOpenMap_coe.image_mem_nhds n)).ne' (by simp)
  have := ballVol_pos
  refine ⟨volume.real (((↑) : G → G ⧸ Γm 1) '' V) / 2 * ballVol * 2 ^ (2 * fldDeg) / volume.real V, by positivity, 6 * D, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_id.const_mul_atTop two_pos).eventually (eventually_box one_ne_zero (half_pos a))] with m l r
  have f : {γ | γ ∈ IntMat.even ∧ size (ofInt γ) ≤ 6 * D * m ∧ ∀ v, m ≤ ‖(ofInt γ 1 1).1 v‖}.Finite := (finite_size_le 1 (6 * D * m)).subset fun _ h => by simpa using h.2.1
  refine ⟨f.toFinset, ?_, fun _ => f.mem_toFinset.1⟩
  rw [id] at r
  replace r := neg_le_of_abs_le ((r _ 1 le_rfl (norm_centre (by positivity)).le).set (k.image QuotientGroup.continuous_mk).measurableSet)
  have b : volume.real (box (fun _ => Adele.inf (algebraMap ℝ _ (2 * (2 * m)))) (2 * m) 1 ∩ (↑) ⁻¹' (((↑) : G → G ⧸ Γm 1) '' V)) ≤ f.toFinset.card * volume.real V := by
    refine (ENNReal.toReal_mono (b := f.toFinset.card * volume V) (ENNReal.mul_ne_top (by simp) k.measure_ne_top) ((measure_mono ?_).trans
      ((measure_biUnion_finset_le f.toFinset fun γ => (· * (ofInt γ)⁻¹) ⁻¹' V).trans_eq (by simp)))).trans_eq (by simp [Measure.real])
    rintro g ⟨i, u, (j : move u ≤ _), x⟩
    obtain ⟨γ, ev, x⟩ := QuotientGroup.eq.1 x
    rw [eq_inv_mul_iff_mul_eq] at x
    refine Set.mem_biUnion (x := γ) (f.mem_toFinset.2 ?_) (by rwa [Set.mem_preimage, ← x, mul_inv_cancel_right])
    have s := e ▸ size_le_of_centred (by linarith) le_rfl i
    have := size_pos g
    rw [Set.mem_ofPred_eq, eq_inv_mul_of_mul_eq x]
    refine ⟨(mem_gamma.1 ev).1, by grw [size_mul_le, size_inv, size_le_move u, j, inv_le_one_of_one_le₀ (by linarith), s]; linarith, fun v => ?_⟩
    have y : nrm ((u⁻¹.1 - 1) * g.1) ≤ m := (nrm_mul_le ..).trans (show move u⁻¹ * size g ≤ m by grw [move_inv, j, s]; exact le_of_eq (by field))
    rw [sub_mul, one_mul] at y
    replace y : ‖((u⁻¹ * g) 1 1).1 v - (g 1 1).1 v‖ ≤ m := (Adele.norm_apply_le _ v).trans ((abs_le_nrm _ 1 1).trans y)
    linarith only [neg_le_of_abs_le ((abs_norm_sub_norm_le ..).trans y), (mark_mem_of_box i 1 v).1]
  grw [measureReal_def (boxLaw ..), ProbabilityTheory.cond_apply measurableSet_box, ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real, b,
    real_box (by positivity) zero_le_one, mul_pow, one_pow] at r
  field_simp at r ⊢; linarith only [r]

theorem exists_slopes : ∃ c > 0, ∃ C > 0, ∀ᶠ m : ℝ in atTop, ∃ S : Finset IntMat, c * m ^ (2 * fldDeg) ≤ S.card ∧
    Set.InjOn (fun γ : IntMat => (γ 0 1 / γ 1 1 : Fld)) S ∧ ∀ γ ∈ S, size (ofInt γ) ≤ C * m ∧ (∀ v, m ≤ ‖toArch (γ 1 1) v‖) ∧ γ ∈ IntMat.even := by
  classical
  obtain ⟨c, p, C, o, h⟩ := Spread.exists_matrices
  have f := finite_size_le 1 (C + 0 + (C + C * C + C))
  refine ⟨c / (f.toFinset.card + 1), by positivity, C, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with m ⟨S, l, H⟩ z
  have h γ k := (H γ k).2
  have ap {γ} (k : γ ∈ S) (i j) : ofInt γ i j = γ i j := by simp [ofInt_apply, IntMat.leg, (H γ k).1]
  let φ (γ : IntMat) : Fld := γ 0 1 / γ 1 1
  obtain ⟨T, s, i, e⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := φ) S (S.image φ) (by simp [Set.SurjOn])
  refine ⟨T, ?_, i, fun γ k => by simpa [ap (s k), (H γ (s k)).1] using h γ (s k)⟩
  have n {γ} (k : γ ∈ S) : (γ 1 1 : Fld) ≠ 0 := fun e => z.not_ge (by simpa [ap k, e] using (h γ k).2 Classical.ofNonempty)
  have := S.card_le_mul_card_image (f := φ) (f.toFinset.card + 1) <| Finset.forall_mem_image.2 fun γ a => Nat.le_succ_of_le <|
    Finset.card_le_card_of_injOn (γ⁻¹ * ·) (fun δ b => f.mem_toFinset.2 <| by
      obtain ⟨b, e⟩ := Finset.mem_filter.1 b
      have : δ 0 1 * γ 1 1 = γ 0 1 * δ 1 1 := NumberField.RingOfIntegers.ext ((div_eq_div_iff (n b) (n a)).1 e)
      rw [Set.mem_ofPred_eq, one_mul]
      exact Spread.size_of_slope o z (by apply_fun toAdele at this; simp [Matrix.mul_apply, Matrix.adjugate_fin_two, ap a, ap b] at this ⊢; grind) (h γ a)
        (by rw [← map_mul, mul_inv_cancel_left]; exact h δ b)) (mul_right_injective _).injOn
  grw [div_mul_eq_mul_div, div_le_iff₀' (by positivity), l, this, ← e, Finset.card_image_le]; simp

end RankTwoForms.Lattices
