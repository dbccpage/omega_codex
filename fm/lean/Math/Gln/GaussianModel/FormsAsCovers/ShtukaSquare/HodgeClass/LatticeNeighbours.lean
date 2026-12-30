import Gln.GaussianModel.AllRanks.TestFunctions.LocalComponents

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Finset Matrix Function
variable {q : ℕ} [prime : Fact q.Prime] {κ : Type} [Fintype κ] [DecidableEq κ] {a : ℚ_[q]} {w y : κ → ℚ_[q]}

theorem q_pos : (0 : ℝ) < q := mod_cast prime.out.pos

theorem norm_lt_one_iff : ‖a‖ < 1 ↔ q * ‖a‖ ≤ 1 := by
  simpa [← le_div_iff₀' (q_pos (q := q))] using Padic.norm_lt_pow_iff_norm_le_pow_sub_one a 0

theorem pi_lt_one_iff : ‖y‖ < 1 ↔ q * ‖y‖ ≤ 1 := by
  simp only [pi_norm_lt_iff one_pos, norm_lt_one_iff, ← le_div_iff₀' (q_pos (q := q)), pi_norm_le_iff_of_nonneg (one_div_pos.2 (q_pos (q := q))).le]

theorem exists_digit (h : ‖a‖ ≤ 1) : ∃ t : Fin q, ‖a - t.1‖ < 1 :=
  have ⟨t, l, m⟩ := PadicInt.exists_mem_range (⟨a, h⟩ : ℤ_[q])
  ⟨⟨t, l⟩, PadicInt.mem_nonunits.1 m⟩

theorem ultra_sub {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem digit_eq {s t : Fin q} (h : ‖(s.1 : ℚ_[q]) - t.1‖ < 1) : s = t :=
  Fin.ext ((Nat.modEq_iff_dvd.2 (Padic.norm_intCast_lt_one_iff.1 (by simpa using h))).eq_of_lt_of_lt t.2 s.2).symm

theorem norm_dot_le (w y : κ → ℚ_[q]) : ‖w ⬝ᵥ y‖ ≤ ‖w‖ * ‖y‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => norm_mul_le_of_le (norm_le_pi_norm w i) (norm_le_pi_norm y i)

def digits (r : κ → Fin q) : κ → ℚ_[q] := fun i => (r i).1

theorem norm_digits (r : κ → Fin q) : ‖digits r‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => IsUltrametricDist.norm_natCast_le_one ..

theorem card_affine (l : 1 ≤ ‖a‖ ∨ 1 ≤ ‖w‖) : q * #{r : κ → Fin q | ‖a + digits r ⬝ᵥ w‖ < 1} ≤ q ^ Fintype.card κ := by
  by_cases! k : ∀ j, ‖w j‖ < 1
  · have k := (pi_norm_lt_iff one_pos).2 k
    rw [filter_false_of_mem fun r _ b => (l.resolve_right k.not_ge).not_gt ?_]; · simp
    simpa using (ultra_sub _ _).trans_lt (max_lt b ((norm_dot_le _ w).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (norm_digits r) (norm_nonneg _) k)))
  obtain ⟨j, k⟩ := k
  have := card_le_card_of_injOn (s := (univ : Finset (Fin q)) ×ˢ univ.filter fun r : κ → Fin q => ‖a + digits r ⬝ᵥ w‖ < 1) (t := univ) (fun p => update p.2 j p.1) (by simp [Set.MapsTo]) ?_
  · simpa using this
  rintro ⟨s, r⟩ m ⟨t, r'⟩ m' e
  simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq] at m m'
  have o {i} (z : i ≠ j) : r i = r' i := by simpa [z] using congrFun e i
  refine Prod.ext (by simpa using congrFun e j) (funext fun i => (eq_or_ne i j).elim (fun z => z ▸ digit_eq ?_) o)
  have := (ultra_sub _ _).trans_lt (max_lt m.2.2 m'.2.2)
  rw [add_sub_add_left_eq_sub, ← sub_dotProduct, dotProduct, Fintype.sum_eq_single j fun i z => by simp [digits, o z], norm_mul] at this
  exact (le_mul_of_one_le_right (norm_nonneg _) k).trans_lt this

variable (o : κ)

def ray (s : κ → Fin q) : κ → ℚ_[q] := update (digits s) o 1

def wall (s r : κ → Fin q) : κ → ℚ_[q] := digits r - Pi.single o (digits r ⬝ᵥ ray o s)

@[simp] theorem ray_self (s : κ → Fin q) : ray o s o = 1 := update_self ..

theorem norm_ray (s : κ → Fin q) : ‖ray o s‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) (by simpa using norm_le_pi_norm (ray o s) o)
  by_cases e : i = o <;> simp [ray, e, digits, IsUltrametricDist.norm_natCast_le_one]

theorem norm_wall (s r : κ → Fin q) : ‖wall o s r‖ ≤ 1 :=
  (ultra_sub _ _).trans (max_le (norm_digits r) (by grw [Pi.norm_single, norm_dot_le, norm_ray, mul_one, norm_digits]))

theorem wall_dot (s r : κ → Fin q) (y) : wall o s r ⬝ᵥ y = digits r ⬝ᵥ (y - y o • ray o s) := by simp [wall, mul_comm]

@[simp] theorem wall_ray (s r : κ → Fin q) : wall o s r ⬝ᵥ ray o s = 0 := by simp [wall_dot]

theorem card_ray (h : 1 ≤ ‖y‖) : q * #{s : κ → Fin q | ‖ray o s ⬝ᵥ y‖ < 1} ≤ q ^ Fintype.card κ := by
  have e (s : κ → Fin q) : ray o s ⬝ᵥ y = y o + digits s ⬝ᵥ update y o 0 := by
    rw [← sub_eq_iff_eq_add, dotProduct, dotProduct, ← sum_sub_distrib, Fintype.sum_eq_single o fun i z => by simp [ray, z]]; simp
  simp only [e]; refine card_affine ?_
  by_contra! k
  refine h.not_gt ((pi_norm_lt_iff one_pos).2 fun i => (eq_or_ne i o).elim (· ▸ k.1) fun z => ?_)
  simpa [z] using (norm_le_pi_norm _ i).trans_lt k.2

theorem norm_of_near {s : κ → Fin q} (h : ‖y - y o • ray o s‖ < ‖y‖) : ‖y‖ ≤ ‖y o‖ := by
  simpa [norm_smul, norm_ray, h.not_ge] using IsUltrametricDist.norm_add_le_max (y - y o • ray o s) (y o • ray o s)

theorem card_near (y : κ → ℚ_[q]) : #{s : κ → Fin q | ‖y - y o • ray o s‖ < ‖y‖} ≤ q := by
  refine (card_le_card_of_injOn (t := univ) (· o) (by simp [Set.MapsTo]) fun s a t b e => funext fun i => (eq_or_ne i o).elim (· ▸ e) fun z => digit_eq ?_).trans_eq (by simp)
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at a b
  have := (norm_le_pi_norm _ i).trans_lt (((ultra_sub _ _).trans_lt (max_lt b a)).trans_le (norm_of_near o a))
  rw [sub_sub_sub_cancel_left, ← smul_sub, Pi.smul_apply, norm_smul] at this
  simpa [ray, z, digits] using lt_of_mul_lt_mul_left (this.trans_eq (mul_one _).symm) (norm_nonneg _)

omit prime in
theorem card_pairs {α : Type} [Fintype α] (P : α × α → Prop) [DecidablePred P] : #{p | P p} = ∑ s, #{r | P (s, r)} := by
  simp only [card_filter, Fintype.sum_prod_type]

theorem card_wall (two : 2 ≤ Fintype.card κ) (h : 1 ≤ ‖y‖) : q * #{p : (κ → Fin q) × (κ → Fin q) | ‖wall o p.1 p.2 ⬝ᵥ y‖ < 1} ≤ 2 * (q ^ Fintype.card κ) ^ 2 := by
  have k (s) : q * #{r | ‖wall o s r ⬝ᵥ y‖ < 1} ≤ (if ‖y - y o • ray o s‖ < ‖y‖ then q * q ^ Fintype.card κ else 0) + q ^ Fintype.card κ := by
    split_ifs with b
    · grw [card_le_univ]; simp
    · simpa only [wall_dot, zero_add] using card_affine (a := 0) (.inr (h.trans (not_lt.1 b)))
  grw [card_pairs, mul_sum, sum_le_sum fun s _ => k s, sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, card_near, ← mul_assoc, ← sq,
    Nat.pow_le_pow_right prime.out.pos two]
  simp [sq, two_mul]

def shear (ℓ ξ : κ → ℚ_[q]) (h : ξ ⬝ᵥ ℓ = 0) : GL κ ℚ_[q] :=
  have z : vecMulVec ℓ ξ * vecMulVec ℓ ξ = 0 := by simp [vecMulVec_mul_vecMulVec, h]
  ⟨1 + (q : ℚ_[q])⁻¹ • vecMulVec ℓ ξ, 1 - (q : ℚ_[q])⁻¹ • vecMulVec ℓ ξ, by simp [mul_sub, add_mul, z], by simp [mul_add, sub_mul, z]⟩

variable {ℓ ξ : κ → ℚ_[q]} (h : ξ ⬝ᵥ ℓ = 0)

theorem val_shear : (shear ℓ ξ h).1 = 1 + (q : ℚ_[q])⁻¹ • vecMulVec ℓ ξ := rfl

theorem det_shear : (shear ℓ ξ h).1.det = 1 := by
  rw [val_shear, ← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp [h]

theorem shear_mulVec (y) : (shear ℓ ξ h).1 *ᵥ y = y + ((q : ℚ_[q])⁻¹ * (ξ ⬝ᵥ y)) • ℓ := by
  simp [val_shear, add_mulVec, smul_mulVec, vecMulVec_mulVec, smul_smul]

theorem kept (u : ‖ℓ‖ = 1) (a : ‖y‖ ≤ 1) (b : ‖(shear ℓ ξ h).1 *ᵥ y‖ ≤ 1) : ‖ξ ⬝ᵥ y‖ < 1 :=
  norm_lt_one_iff.2 (by simpa [shear_mulVec, norm_smul, u] using (ultra_sub _ _).trans (max_le b a))

theorem no_gain {η : κ → ℚ_[q]} (u : ‖ℓ‖ ≤ 1) (v : ‖η‖ ≤ 1) (l : 1 ≤ ‖ℓ ⬝ᵥ η‖) (z : η ⬝ᵥ y = 0) (b : ‖(shear ℓ ξ h).1 *ᵥ y‖ ≤ 1) : ‖y‖ ≤ 1 ∧ ‖ξ ⬝ᵥ y‖ < 1 := by
  have k := (norm_dot_le _ _).trans (mul_le_one₀ v (norm_nonneg _) b)
  rw [shear_mulVec, dotProduct_add, z, zero_add, dotProduct_smul, norm_smul, dotProduct_comm η] at k
  have k := (le_mul_of_one_le_right (norm_nonneg _) l).trans k
  exact ⟨by simpa [shear_mulVec] using (ultra_sub _ _).trans (max_le b ((norm_smul _ ℓ).trans_le (mul_le_one₀ k (norm_nonneg _) u))), norm_lt_one_iff.2 (by simpa using k)⟩

theorem of_new {s r : κ → Fin q} (a : 1 < ‖y‖) (b : ‖(shear _ _ (wall_ray o s r)).1 *ᵥ y‖ ≤ 1) :
    ‖y - y o • ray o s‖ < ‖y‖ ∧ ‖q * y o + digits r ⬝ᵥ (y - y o • ray o s)‖ < 1 ∧ ‖y‖ ≤ q := by
  have p := q_pos (q := q)
  have k := (norm_le_pi_norm _ o).trans b
  have l : ‖y - y o • ray o s‖ ≤ 1 := by
    simpa [shear_mulVec, add_smul] using (ultra_sub _ _).trans (max_le b ((norm_smul _ (ray o s)).trans_le (mul_le_one₀ k (norm_nonneg _) (norm_ray o s).le)))
  rw [shear_mulVec, Pi.add_apply, Pi.smul_apply, ray_self, smul_eq_mul, mul_one, wall_dot] at k
  have m : ‖q * y o + digits r ⬝ᵥ (y - y o • ray o s)‖ < 1 := by
    rw [← mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 prime.out.ne_zero) (digits r ⬝ᵥ _), ← mul_add, norm_lt_one_iff, norm_mul, Padic.norm_p, mul_inv_cancel_left₀ p.ne']; exact k
  refine ⟨l.trans_lt a, m, (norm_of_near o (l.trans_lt a)).trans ?_⟩
  have := (ultra_sub _ _).trans (max_le m.le ((norm_dot_le _ _).trans (mul_le_one₀ (norm_digits r) (norm_nonneg _) l)))
  rwa [add_sub_cancel_right, norm_mul, Padic.norm_p, inv_mul_le_one₀ p] at this

theorem card_new (a : 1 < ‖y‖) : #{p : (κ → Fin q) × (κ → Fin q) | ‖(shear _ _ (wall_ray o p.1 p.2)).1 *ᵥ y‖ ≤ 1} ≤ q ^ Fintype.card κ := by
  have k (s) : q * #{r | ‖(shear _ _ (wall_ray o s r)).1 *ᵥ y‖ ≤ 1} ≤ if ‖y - y o • ray o s‖ < ‖y‖ then q ^ Fintype.card κ else 0 := by
    split_ifs with b
    · refine le_trans ?_ (card_affine (a := (q : ℚ_[q]) * y o) (w := y - y o • ray o s) (.inl ?_))
      · gcongr 3 with r; exact fun k => (of_new o a k).2.1
      rw [← not_lt, norm_lt_one_iff]; simpa [prime.out.ne_zero] using a.trans_le (norm_of_near o b)
    · rw [filter_false_of_mem fun r _ k => b (of_new o a k).1]; rfl
  refine Nat.le_of_mul_le_mul_left ?_ prime.out.pos
  grw [card_pairs, mul_sum, sum_le_sum fun s _ => k s, ← sum_filter, sum_const, smul_eq_mul, card_near]

end FormsAsCovers.Blur.Hodge
