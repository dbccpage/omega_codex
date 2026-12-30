import Gln.GaussianModel.RankTwo.Lattices.SpectralGap

noncomputable section
namespace RankTwoForms.Lattices
open NumberField Finset Matrix
set_option maxRecDepth 4000
variable {q : ℝ} {k : ℕ} {g : G}

theorem Spread.le_of_two {a d u w s t : ℂ} {M : ℝ} (o : 9 ≤ q) (A : ‖a‖ ≤ q ^ 101) (D : ‖d‖ ∈ Set.Icc (q ^ 99) (q ^ 101)) (l : ‖s‖ ≤ 1)
    (f : 1 ≤ q ^ 22 * ‖s - t‖) (x : ‖a * u + d * (w + s * u)‖ ≤ M) (y : ‖a * u + d * (w + t * u)‖ ≤ M) : q ^ 70 * max ‖u‖ ‖w‖ ≤ M := by
  have q1 : 1 ≤ q := by linarith
  have M0 := (norm_nonneg _).trans x
  have U : q ^ 76 * ‖u‖ ≤ M := by
    have := norm_sub_le_of_le x y
    grw [show a * u + d * (w + s * u) - _ = d * (s - t) * u by ring, norm_mul, norm_mul, ← D.1] at this
    linarith [mul_le_mul_of_nonneg_left f (show 0 ≤ q ^ 77 * ‖u‖ by positivity), mul_le_mul_of_nonneg_left o (show 0 ≤ q ^ 76 * ‖u‖ by positivity)]
  have := norm_sub_le_of_le x (norm_add_le (a * u) (d * s * u))
  rw [show a * u + d * (w + s * u) - _ = d * w by ring] at this
  simp only [norm_mul] at this
  have W : q ^ 99 * ‖w‖ ≤ q ^ 25 * M + 2 * q ^ 25 * (q ^ 76 * ‖u‖) := by
    grw [D.1, this, A, l, D.2, ← le_mul_of_one_le_left M0 (one_le_pow₀ q1)]; linarith
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le (le_trans (by gcongr; simp) U) (le_of_mul_le_mul_left ?_ (by positivity : 0 < q ^ 29))
  grw [U] at W
  linarith [mul_le_mul_of_nonneg_left (show 3 ≤ q ^ 4 by grw [← o]; norm_num) (show 0 ≤ q ^ 25 * M by positivity)]

theorem Spread.norm_step (o : 0 < q) (j : Fin k) : ‖((j / k / q : ℝ) : ℂ)‖ ≤ q⁻¹ := by
  grw [Complex.norm_of_nonneg (by positivity), div_le_one_of_le₀ (a := (j : ℝ)) (by simp) (by simp), one_div]

theorem Spread.sum_le {a d u w : ℂ} {f : Fin k → ℝ} {L τ : ℝ} (T : τ ∈ Set.Icc 20⁻¹ 10⁻¹) (o : 9 ≤ q) (K : (k : ℝ) ∈ Set.Icc (q ^ 20) (q ^ 21)) (A : ‖a‖ ≤ q ^ 101)
    (D : ‖d‖ ∈ Set.Icc (q ^ 99) (q ^ 101)) (p : 0 < L) (e : max ‖u‖ ‖w‖ = L) (x : ∀ j : Fin k, ‖a * u + d * (w + (j / k / q : ℝ) * u)‖ ≤ f j)
    (y : ∀ j, L ≤ q ^ 110 * f j) : ∑ j, f j ^ (-τ) ≤ k / q * L ^ (-τ) := by
  have q0 : 0 < q := by linarith
  have k0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) K.1
  have r {j} (c e : ℤ) (z : c * τ ≤ e) (l : L ≤ q ^ c * f j) : f j ^ (-τ) ≤ q ^ e * L ^ (-τ) := by
    grw [Real.rpow_le_rpow_of_nonpos (by positivity) ((div_le_iff₀' (by positivity)).2 l) (by linarith [T.1]), Real.div_rpow p.le (by positivity),
      ← Real.rpow_intCast_mul q0.le, mul_neg, Real.rpow_neg q0.le, div_inv_eq_mul, mul_comm, ← Real.rpow_intCast]
    gcongr; linarith
  have c : #{j | f j < q ^ 70 * L} ≤ 1 := card_le_one.2 fun i I j J => by
    by_contra n
    refine (max_lt (mem_filter.1 I).2 (mem_filter.1 J).2).not_ge (e ▸ le_of_two o A D ((norm_step q0 i).trans (inv_le_one_of_one_le₀ (by linarith))) ?_
      (le_max_of_le_left (x i)) (le_max_of_le_right (x j)))
    have d : (1 : ℝ) ≤ |(i - j : ℝ)| := by exact_mod_cast Int.one_le_abs (z := i.1 - j.1) (by omega)
    grw [← Complex.ofReal_sub, ← sub_div, ← sub_div, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos q0, abs_of_pos k0, ← d, K.2]
    exact le_of_eq (by field)
  calc
    _ ≤ ∑ j, ((q ^ 3)⁻¹ + q ^ 11 * if f j < q ^ 70 * L then 1 else 0) * L ^ (-τ) := sum_le_sum fun j _ => by
      split_ifs with h
      · grw [r 110 11 (by push_cast; linarith [T.2]) (y j), zpow_ofNat, ← le_add_of_nonneg_left (by positivity), mul_one]
      · exact (r (-70) (-3) (by push_cast; linarith [T.1]) (by grw [← not_lt.1 h]; exact le_of_eq (by field))).trans (by simp [zpow_ofNat])
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_boole]; gcongr
      have : q ^ 11 ≤ k / q ^ 3 := by grw [le_div_iff₀ (by positivity), ← K.1, ← pow_add]; exact pow_le_pow_right₀ (by linarith) (by simp)
      grw [c, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one]
      field_simp; grw [← o]; norm_num

def nudge (q : ℝ) (j : InfinitePlace Fld → Fin k) : Adele := Adele.inf (.ofReal fun v => j v / k / q)
theorem norm_nudge (o : 0 < q) (j : _ → Fin k) : ‖nudge q j‖ ≤ q⁻¹ :=
  (Adele.norm_inf _).trans_le (ArchOf.norm_le_iff.2 fun _ => Spread.norm_step o _)
def perturbedMatrix (q : ℝ) (k : ℕ) (g : G) (j : InfinitePlace Fld → Fin k) : G := upper (nudge q j) * g * lower (nudge q j)

open Classical in
theorem Spread.expands {h : (InfinitePlace Fld → Fin k) → G} (o : 9 ≤ q) (K : (k : ℝ) ∈ Set.Icc (q ^ 20) (q ^ 21)) (s : ∀ j, size (h j) ≤ q ^ 110)
    (l : ∀ j v, atPlace v (h j) = atPlace v (h fun _ => j v))
    (x : ∀ r v, ∃ a d u w : ℂ, ‖a‖ ≤ q ^ 101 ∧ ‖d‖ ∈ Set.Icc (q ^ 99) (q ^ 101) ∧ max ‖u‖ ‖w‖ = markAt (mark r) v ∧
      ∀ j, ‖a * u + d * (w + (j v / k / q : ℝ) * u)‖ ≤ markAt (mark (h j * r)) v) : Expands h (Fintype.card (InfinitePlace Fld → Fin k) / q) := fun r => by
  have e y : markLen y ^ (-fldDeg / 20 : ℝ) = ∏ v, markAt y v ^ (-(v.mult / 20 : ℝ)) := by
    have : (0 : ℝ) < fldDeg := mod_cast fldDeg_pos
    rw [markLen, ← Real.rpow_mul (prod_nonneg fun _ _ => pow_nonneg (markAt_nonneg ..) _), ← Real.finsetProd_rpow _ _ fun _ _ => pow_nonneg (markAt_nonneg ..) _]
    refine prod_congr rfl fun v _ => ?_
    rw [← Real.rpow_natCast_mul (markAt_nonneg ..)]; congr 1; field_simp
  have m j v : markAt (mark (h j * r)) v = markAt (mark (h (fun _ => j v) * r)) v :=
    congrArg (fun g => max ‖g.1 0 1‖ ‖g.1 1 1‖) (show atPlace v (h j * r) = atPlace v (h (fun _ => j v) * r) by rw [map_mul, l, map_mul])
  calc
    _ = ∏ v, ∑ i : Fin k, markAt (mark (h (fun _ => i) * r)) v ^ (-(v.mult / 20 : ℝ)) := by
      rw [Fintype.prod_sum]; exact sum_congr rfl fun j _ => by simp only [e, m j]
    _ ≤ ∏ v, k / q * markAt (mark r) v ^ (-(v.mult / 20 : ℝ)) := by
      gcongr with v
      · exact fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (markAt_nonneg ..) _
      obtain ⟨a, d, u, w, A, D, e, x⟩ := x r v
      refine sum_le (by unfold InfinitePlace.mult; split_ifs <;> norm_num) o K A D ((unimodular_iff.1 (mark_ne_zero r)).1 v) e (fun i => x fun _ => i) fun i => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (s fun _ => i) (markAt_nonneg ..))
      grw [← size_inv, ← markAt_mulVec_le, ← mark_mul, inv_mul_cancel_left]
    _ ≤ _ := by
      rw [prod_mul_distrib, ← e, prod_const, div_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_univ]
      gcongr
      exacts [Real.rpow_nonneg (markLen_nonneg _) _, le_self_pow₀ (by linarith) Fintype.card_ne_zero]

open Classical in
theorem expands_perturbedMatrix (o : 9 ≤ q) (K : (k : ℝ) ∈ Set.Icc (q ^ 20) (q ^ 21)) (s : size g ≤ q ^ 101) (d : ∀ v, q ^ 99 ≤ ‖(g 1 1).1 v‖) :
    Expands (perturbedMatrix q k g) (Fintype.card (InfinitePlace Fld → Fin k) / q) ∧ Expands (perturbedMatrix q k g)⁻¹ (Fintype.card (InfinitePlace Fld → Fin k) / q) := by
  have b i j v : ‖(g i j).1 v‖ ≤ q ^ 101 := (Adele.norm_apply_le ..).trans ((abs_le_size ..).trans s)
  have t j : size (perturbedMatrix q k g j) ≤ q ^ 110 := by
    have := size_pos g
    have n := (norm_nudge (q := q) (by linarith) j).trans (inv_le_one_of_one_le₀ (by linarith))
    have : size (perturbedMatrix q k g j) ≤ 9 * size g := by grw [perturbedMatrix, size_mul_le, size_lower, size_mul_le, size_upper, n]; nlinarith
    grw [this, s, o, ← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by simp)
  have l j v : atPlace v (perturbedMatrix q k g j) = atPlace v (perturbedMatrix q k g fun _ => j v) := by
    apply ext_entries <;> simp only [atPlace_apply, perturbedMatrix, mul_entry] <;> simp [nudge]
  refine ⟨Spread.expands o K t l fun r v => ?_, Spread.expands o K (fun j => (size_inv _).trans_le (t j)) (fun j v => ?_) fun r v => ?_⟩
  · exact ⟨_, _, (r 0 1).1 v, (r 1 1).1 v, b 1 0 v, ⟨d v, b 1 1 v⟩, rfl, fun j =>
      le_max_of_le_right (congrArg norm (by simp only [mark, perturbedMatrix, mul_entry]; simp [nudge]; ring)).le⟩
  · simp only [Pi.inv_apply, map_inv, l j]
  · exact ⟨_, _, -(r 1 1).1 v, (r 0 1).1 v, b 0 1 v, ⟨d v, b 1 1 v⟩, by rw [norm_neg, max_comm]; rfl, fun j =>
      le_max_of_le_left (congrArg norm (by simp only [mark, Pi.inv_apply, perturbedMatrix, mul_entry, inv_entries]; simp [nudge]; ring)).le⟩

end RankTwoForms.Lattices
