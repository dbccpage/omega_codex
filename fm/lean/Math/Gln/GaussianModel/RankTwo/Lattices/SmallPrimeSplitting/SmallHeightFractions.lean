import Gln.GaussianModel.RankTwo.Lattices.SmallPrimeSplitting.PerturbedFractions
import Gln.GaussianModel.RankTwo.Lattices.ShortIntegerMatrices

noncomputable section
namespace RankTwoForms.Lattices.Small
open Finset Function Filter Metric MeasureTheory

theorem card_multiples (p : SplitPrime) {S : Finset FldInt} {K : ℝ} (k : 0 ≤ K) (h : ∀ a ∈ S, a ≠ 0 ∧ p.residue a = 0 ∧ ‖toAdele a‖ ≤ K) :
    #S * p.1 ≤ (3 * K) ^ fldDeg := by
  obtain rfl | ⟨b, m⟩ := S.eq_empty_or_nonempty
  · simp; positivity
  obtain ⟨r, z, e⟩ : ∃ r > (0 : ℝ), (2 * r) ^ fldDeg = p.1 :=
    ⟨fldRoot p.1 ^ 2 / 2, by positivity, by rw [mul_div_cancel₀ _ two_ne_zero, ← pow_mul, fldRoot_pow (mod_cast p.2.pos)]⟩
  have low {a} (n : a ≠ 0) (d : p.residue a = 0) : 2 * r ≤ ‖toAdele a‖ := le_of_pow_le_pow_left₀ fldDeg_pos.ne' (norm_nonneg _) <| by
    grw [e, ← intNorm_le, Nat.cast_le, ← p.absNorm_ideal]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa)) (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 d))
  have v (x : Arch) {t : ℝ} (p : 0 < t) : volume.real (ball x t) = t ^ fldDeg * volume.real (ball (0 : Arch) 1) := by
    rw [Measure.real, Measure.addHaar_ball_of_pos _ _ p, ENNReal.toReal_ofReal_mul _ _ (by positivity), Module.finrank_eq_card_basis archBasis, Fintype.card_fin]; rfl
  have l := (low (h b m).1 (h b m).2.1).trans (h b m).2.2
  have := measureReal_mono (μ := volume) (s₁ := ⋃ a ∈ S, ball (toArch a) r) (s₂ := ball 0 (3 * K / 2)) (Set.iUnion₂_subset fun a m =>
    ball_subset_ball' (by rw [dist_zero_right, ← norm_toAdele]; linarith [(h a m).2.2])) measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset (fun a i b j n => ball_disjoint_ball (by
      simpa [norm_toAdele, dist_eq_norm, two_mul, -toAdele_fst] using (low (sub_ne_zero.2 n) (by simp [h a i, h b j])).trans_eq (norm_toAdele _)))
    (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne), v 0 (t := 3 * K / 2) (by linarith)] at this
  simp only [v _ z, sum_const, nsmul_eq_mul, ← mul_assoc] at this
  grw [← e, mul_pow 2, mul_left_comm, le_of_mul_le_mul_right this (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne), ← mul_pow,
    mul_div_cancel₀ _ two_ne_zero]

theorem dvd_lcmUpto {a : FldInt} {P : ℕ} (p : 0 < P) (n : a ≠ 0) (l : ‖toAdele a‖ ≤ fldRoot P ^ 2) : a ∣ P.lcmUpto :=
  (show a ∣ (intNorm a : FldInt) from Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)).trans <|
  Nat.cast_dvd_cast <| dvd_lcm (f := id) <| mem_Icc.2 ⟨Nat.pos_of_ne_zero (by simpa), by
    rify; grw [intNorm_le, l, ← pow_mul, fldRoot_pow (mod_cast p)]⟩

theorem exists_fractions : ∃ A > (0 : ℝ), ∀ᶠ P : ℕ in atTop, ∃ (n : ℕ) (x y : Fin n → FldInt), Apart x y P.lcmUpto ∧
    (∀ i, ‖toAdele (y i)‖ + ‖toAdele (x i)‖ ≤ fldRoot P) ∧ n ≤ P ∧ P ≤ A * n ∧ ∀ p : SplitPrime, #{i | p.residue (y i) = 0} * p.1 ≤ A * P := by
  classical
  obtain ⟨c, c0, C, C0, h⟩ := exists_slopes
  obtain ⟨D, D0, ball⟩ := Adele.card_ball_le
  have q : 0 < (2 * C) ^ (2 * fldDeg) / c := by positivity
  have w : 0 < D * 3 ^ fldDeg := by positivity
  refine ⟨1 + (2 * C) ^ (2 * fldDeg) / c + D * 3 ^ fldDeg, by positivity, ?_⟩
  filter_upwards [((tendsto_fldRoot.comp tendsto_natCast_atTop_atTop).atTop_div_const (mul_pos two_pos C0)).eventually h, eventually_gt_atTop 0]
    with P ⟨S, many, inj, h⟩ p
  have o := one_le_fldRoot (r := P) (mod_cast p)
  have e := fldRoot_pow (r := P) (mod_cast p)
  have d {a} := dvd_lcmUpto (a := a) p
  simp only [comp_apply] at many h
  generalize fldRoot P = K at *
  obtain ⟨v⟩ := Embedding.nonempty_of_card_le (α := Fin (min #S P)) (β := S) (by simp)
  have b i j k : ‖toAdele ((v i).1 j k)‖ ≤ K / 2 := le_trans
    (by simpa [ofInt_apply, IntMat.leg, (h _ (v i).2).2.2] using abs_le_size (ofInt (v i)) j k) ((h _ (v i).2).1.trans_eq (by field_simp))
  have n i : (v i).1 1 1 ≠ 0 := fun z => ((h _ (v i).2).2.1 (Classical.arbitrary _)).not_gt (by rw [z]; simp only [map_zero, ArchOf.zero_apply, norm_zero]; positivity)
  have u {i j} (e : (v j).1 1 1 * (v i).1 0 1 = (v j).1 0 1 * (v i).1 1 1) : j = i := v.injective <| Subtype.ext <| inj (v j).2 (v i).2 <|
    (div_eq_div_iff (by simpa using n j) (by simpa using n i)).2 (by simpa [mul_comm] using congrArg (algebraMap _ Fld) e.symm)
  refine ⟨_, fun i => (v i).1 0 1, fun i => (v i).1 1 1, ⟨P.lcmUpto_pos, fun i => d (n i) (by grw [b]; nlinarith), fun k => d (sub_ne_zero.2 (mt u k)) ?_⟩,
    fun i => by grw [b, b]; simp, min_le_right .., ?_, fun p => ?_⟩
  · grw [map_sub, map_mul, map_mul, norm_sub_le, norm_mul_le, norm_mul_le, b, b, b, b]; nlinarith
  · rw [div_pow, e, mul_div, div_le_iff₀ (by positivity), ← le_div_iff₀' c0, mul_div_assoc] at many
    obtain k | k := min_choice #S P <;> rw [k] <;> nlinarith [(#S).cast_nonneg (α := ℝ), P.cast_nonneg (α := ℝ)]
  · set T : Finset _ := {i | p.residue ((v i).1 1 1) = 0}
    have x := card_multiples p (S := T.image fun i => (v i).1 1 1) (K := K) (by positivity)
      (forall_mem_image.2 fun i m => ⟨n i, (mem_filter.1 m).2, by grw [b]; linarith⟩)
    have y := card_le_card_of_injOn (s := T) (t := (Adele.finite_ball 0 K).toFinset ×ˢ T.image fun i => (v i).1 1 1) (fun i => ((v i).1 0 1, (v i).1 1 1))
      (fun i m => mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 (mem_closedBall_zero_iff.2 (by grw [b]; linarith)), mem_image_of_mem _ m⟩)
      fun i _ j _ e => u (by rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2, mul_comm])
    grw [y, card_product, Nat.cast_mul, mul_assoc, x, ← Set.ncard_eq_toFinset_card _ (Adele.finite_ball 0 K), ball 0 K o, ← q, ← e]
    ring_nf; simp; positivity

theorem exists_residue {Q : ℕ} (p : 0 < Q) (z) : ∃ a, Ideal.Quotient.mk (.span {(Q : FldInt)}) a = z ∧ ‖toAdele a‖ ≤ Adele.cellSize * Q :=
  let ⟨j, e⟩ := (Adele.digit_bijective p).2 z; ⟨_, e, Adele.norm_digit_le j⟩

theorem norm_emb_le (σ : Fld →+* ℂ) (a : FldInt) : ‖σ.comp (algebraMap _ _) a‖ ≤ ‖toAdele a‖ :=
  (norm_toArch_apply a (.mk σ)).ge.trans (Adele.norm_apply_le a _)

end RankTwoForms.Lattices.Small
