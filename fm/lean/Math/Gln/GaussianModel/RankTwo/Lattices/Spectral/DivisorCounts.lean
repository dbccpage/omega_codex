import Gln.GaussianModel.RankTwo.Lattices.Adele

noncomputable section
namespace RankTwoForms.Lattices.Spectral
open Finset NumberField UniqueFactorizationMonoid

theorem card_ideals_le : ∃ C : ℕ, ∀ I : Ideal FldInt, I ≠ ⊥ → Nat.card (Ideal (FldInt ⧸ I)) ^ 4 ≤ C * I.absNorm := by
  classical
  let B := (Ideal.finite_setOfPred_absNorm_le (S := FldInt) 16).toFinset
  refine ⟨256 ^ #B, fun I h => ?_⟩
  have k {p : ℕ} (h : 2 ≤ p) (a : ℕ) : (a + 1) ^ 4 ≤ (if p ≤ 16 then 256 else 1) * p ^ a := by
    split_ifs with l
    · calc (a + 1) ^ 4 ≤ (4 * 2 ^ (a / 4)) ^ 4 := by have := Nat.lt_two_pow_self (n := a / 4); gcongr; omega
        _ = 256 * 2 ^ (a / 4 * 4) := by ring
        _ ≤ _ := by gcongr <;> omega
    · calc (a + 1) ^ 4 ≤ (2 ^ a) ^ 4 := by gcongr; exact Nat.lt_two_pow_self
        _ ≤ _ := by rw [pow_right_comm, one_mul]; gcongr; omega
  have l (J : Ideal (FldInt ⧸ I)) : I ≤ J.comap (Ideal.Quotient.mk I) := I.mk_ker.ge.trans (Ideal.ker_le_comap _)
  have n J := ne_bot_of_le_ne_bot h (l J)
  grw [Nat.card_le_card_of_injective (β := Iic (normalizedFactors I))
    (fun J => ⟨_, mem_Iic.2 ((dvd_iff_normalizedFactors_le_normalizedFactors (n J) h).1 (Ideal.dvd_iff_le.2 (l J)))⟩) fun J K e =>
      Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
        (associated_iff_eq.1 ((associated_iff_normalizedFactors_eq_normalizedFactors (n J) (n K)).2 (congrArg Subtype.val e)))]
  rw [Nat.card_eq_finsetCard, Multiset.card_Iic, ← prod_pow]
  refine (prod_le_prod fun (p : Ideal FldInt) m => k (p := p.absNorm) ?_ _).trans ?_
  · have P := prime_of_normalized_factor p (Multiset.mem_toFinset.1 m)
    exact (Nat.two_le_iff _).2 ⟨mt Ideal.absNorm_eq_zero_iff.1 P.1, fun e => P.2.1 (Ideal.isUnit_iff.2 (Ideal.absNorm_eq_one_iff.1 e))⟩
  rw [prod_mul_distrib, ← prod_filter, prod_const, ← prod_multiset_map_count, ← map_multiset_prod, associated_iff_eq.1 (prod_normalizedFactors h)]
  gcongr
  exact fun p m => by simpa [B] using (mem_filter.1 m).2

variable {t : InfinitePlace Fld → ℝ}

theorem card_box_le : ∃ C > 0, ∀ t : InfinitePlace Fld → ℝ, (∀ v, 0 < t v) → ∀ S : Finset FldInt, (∀ c ∈ S, c ≠ 0 ∧ ∀ v, ‖toArch c v‖ ^ v.mult ≤ t v) → #S ≤ C * ∏ v, t v := by
  obtain ⟨C, c, b⟩ := Adele.card_ball_le
  have o := Leg.one_le_maxSkew
  refine ⟨C * Leg.maxSkew ^ fldDeg, by positivity, fun t p S h => ?_⟩
  let x : Arch := .ofReal fun v => t v ^ (v.mult : ℝ)⁻¹
  have e v : ‖x v‖ ^ v.mult = t v := by
    rw [ArchOf.ofReal_apply, Complex.norm_of_nonneg (Real.rpow_nonneg (p v).le _), Real.rpow_inv_natCast_pow (p v).le v.mult_ne_zero]
  simp only [← e, ← archNorm_apply, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) InfinitePlace.mult_ne_zero] at h ⊢
  obtain rfl | ⟨a, m⟩ := S.eq_empty_or_nonempty
  · have := archNorm_nonneg x; rw [card_empty, Nat.cast_zero]; positivity
  have n : 1 ≤ archNorm x := (Nat.one_le_cast_iff_ne_zero.2 (mt intNorm_eq_zero.1 (h a m).1)).trans
    ((archNorm_int a).ge.trans (by simp only [archNorm_apply]; gcongr; exact (h a m).2 _))
  have r := one_le_mul_of_one_le_of_one_le o (one_le_pow₀ (n := 2) (one_le_fldRoot n))
  obtain ⟨k, l⟩ := exists_balanced_arch (x := x) fun v => Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (p v) _).ne'
  obtain ⟨u, f⟩ := Leg.exists_unit k
  grw [← Set.ncard_coe_finset, Set.ncard_le_ncard_of_injOn (u.1 * ·) (fun a m => ?_) (by simp [Set.InjOn]) (Adele.finite_ball 0 (Leg.maxSkew * fldRoot (archNorm x) ^ 2)),
    b _ _ r, mul_pow, ← pow_mul, fldRoot_pow (by linarith), mul_assoc]
  refine mem_closedBall_zero_iff.2 ((Adele.norm_le_iff r).2 fun v => le_trans ?_ (l v).2)
  simp only [f, map_mul, Prod.fst_mul, ArchOf.mul_apply, norm_mul]
  gcongr; exact (h a m).2 v

theorem sum_box_le : ∃ C > 0, ∀ t : InfinitePlace Fld → ℝ, (∀ v, 0 < t v) → ∀ S : Finset FldInt, (∀ c ∈ S, c ≠ 0 ∧ ∀ v, ‖toArch c v‖ ^ v.mult ≤ t v) →
    ∑ c ∈ S, (intNorm c : ℝ) ^ (-1 / 20 : ℝ) ≤ C * ((∏ v, t v) * (∏ v, t v) ^ (-1 / 20 : ℝ)) := by
  classical
  obtain ⟨C, c, b⟩ := card_box_le
  obtain ⟨q, z, o, Q⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ 2⁻¹ * 2⁻¹ ^ (-1 / 20 : ℝ) = q :=
    ⟨2⁻¹ ^ (1 + -1 / 20 : ℝ), by positivity, Real.rpow_lt_one (by simp) (by norm_num) (by norm_num), (Real.rpow_one_add' (by simp) (by norm_num)).symm⟩
  have := sub_pos.2 o
  refine ⟨C * (∏ _v : InfinitePlace Fld, 2⁻¹ ^ (-1 / 20 : ℝ)) * ∏ _v : InfinitePlace Fld, (1 - q)⁻¹, by positivity, fun t p S h => ?_⟩
  choose! j l u using fun a (m : a ∈ S) (v : InfinitePlace Fld) => exists_nat_pow_near_of_lt_one (x := ‖toArch a v‖ ^ v.mult / t v) (y := 2⁻¹)
    (div_pos (pow_pos (by simpa [InfinitePlace.pos_iff] using (h a m).1) _) (p v)) ((div_le_one (p v)).2 ((h a m).2 v)) (by simp) (by norm_num)
  have X : 0 < ∏ v, t v := prod_pos fun v _ => p v
  have k (i : _ → ℕ) : ∑ a ∈ S with j a = i, (intNorm a : ℝ) ^ (-1 / 20 : ℝ) ≤ (C * ∏ v, 2⁻¹ ^ i v * t v) * (∏ v, 2⁻¹ ^ (i v + 1) * t v) ^ (-1 / 20 : ℝ) := by
    have y : 0 < ∏ v, 2⁻¹ ^ (i v + 1) * t v := prod_pos fun v _ => mul_pos (by positivity) (p v)
    grw [← b _ (fun v => mul_pos (by positivity) (p v)) {a ∈ S | j a = i} fun a m => ?_, ← nsmul_eq_mul]
    · refine sum_le_card_nsmul _ _ _ fun a m => Real.rpow_le_rpow_of_nonpos y ?_ (by norm_num)
      obtain ⟨n, rfl⟩ := mem_filter.1 m
      rw [← archNorm_int, archNorm_apply]; gcongr with v
      exacts [fun v _ => mul_nonneg (by positivity) (p v).le, (le_div_iff₀ (p v)).1 (l a n v).le]
    · obtain ⟨n, rfl⟩ := mem_filter.1 m
      exact ⟨(h a n).1, fun v => (div_le_iff₀ (p v)).1 (u a n v)⟩
  rw [← sum_fiberwise_of_maps_to (g := j) (t := Fintype.piFinset fun v => S.image (j · v)) fun a m => Fintype.mem_piFinset.2 fun v => mem_image_of_mem _ m]
  calc _ ≤ ∑ i ∈ Fintype.piFinset fun v => S.image (j · v), C * (∏ _v : InfinitePlace Fld, 2⁻¹ ^ (-1 / 20 : ℝ)) * (∏ v, q ^ i v) * ((∏ v, t v) * (∏ v, t v) ^ (-1 / 20 : ℝ)) := by
        refine sum_le_sum fun i _ => (k i).trans_eq ?_
        rw [← Real.finsetProd_rpow _ _ fun v _ => mul_nonneg (by positivity) (p v).le, ← Real.finsetProd_rpow _ _ fun v _ => (p v).le]
        simp only [mul_assoc, ← prod_mul_distrib]; congr! 2 with v
        rw [Real.mul_rpow (by positivity) (p v).le, ← Real.rpow_pow_comm (by simp), ← Q]; ring
    _ ≤ _ := by
        rw [← sum_mul, ← mul_sum, ← prod_univ_sum _ fun _ i => q ^ i]; gcongr
        exact sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_of_lt_one z.le o)

end RankTwoForms.Lattices.Spectral
