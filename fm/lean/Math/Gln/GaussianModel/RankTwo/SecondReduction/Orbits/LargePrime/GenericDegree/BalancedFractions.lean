import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.SplitPrime
import Gln.GaussianModel.RankTwo.Lattices.RandomPoints

noncomputable section
namespace RankTwoForms.Integers.Orbits.Sharp
open Lattices Finset NumberField Filter Metric
open scoped Classical MatrixGroups

def intBall (R : ℝ) (x : Adele := 0) : Finset FldInt := (Adele.finite_ball x R).toFinset

theorem mem_intBall' {R x} {a : FldInt} : a ∈ intBall R x ↔ ‖a - x‖ ≤ R := (Set.Finite.mem_toFinset _).trans mem_closedBall_iff_norm
theorem mem_intBall {R a} : a ∈ intBall R ↔ ∀ v, ‖toArch a v‖ ≤ R := by rw [mem_intBall', sub_zero, norm_toAdele, ArchOf.norm_le_iff]

theorem card_intBall_le : ∃ C > 0, ∀ x, ∀ R ≥ (1 : ℝ), #(intBall R x) ≤ C * R ^ fldDeg := by
  simpa only [intBall, ← Set.ncard_eq_toFinset_card] using Adele.card_ball_le

attribute [irreducible] intBall

theorem le_card_intBall {R : ℝ} (o : 1 ≤ R) (x) : R ^ fldDeg ≤ #(intBall (3 * Adele.cellSize * R) x) := by
  have := card_le_card_of_injOn (s := univ) (t := intBall (3 * Adele.cellSize * R) x) (fun j : _ → Fin ⌈R⌉₊ => Adele.digit j + Adele.floor x) (fun j _ => mem_intBall'.2 (by
    have := Adele.cellSize_pos
    rw [map_add, ← sub_sub_eq_add_sub]; grw [norm_sub_le, Adele.norm_digit_le, Adele.norm_sub_floor, Nat.ceil_le_two_mul (by linarith)]; nlinarith))
    fun _ _ _ _ e => (Adele.digit_bijective (Nat.ceil_pos.2 (by linarith))).1 (congrArg _ (add_right_cancel e))
  grw [← this]; simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; gcongr; exact Nat.le_ceil _

theorem card_small (v) (K : ℕ) {m : ℕ} (o : 0 < m) : #{b ∈ intBall (K * m) | ‖toArch (b : FldInt) v‖ ≤ m} * K ≤ #(intBall (4 * (K * m))) := by
  nth_rw 2 [← card_range K]
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => x.1 + (3 * x.2 * m : ℕ)) (fun x h => mem_intBall.2 fun u => ?_) fun x h y k e => ?_
  · simp only [mem_coe, mem_product, mem_filter, mem_intBall, mem_range] at h
    simp only [map_add, map_natCast, ArchOf.add_apply, ArchOf.natCast_apply]
    grw [norm_add_le, Complex.norm_natCast, h.1.1, h.2]; push_cast; linarith
  simp only [mem_coe, mem_product, mem_filter] at h k
  suffices x.2 = y.2 from Prod.ext (by simpa [this] using e) this
  have : toArch x.1 v - toArch y.1 v = (3 * (y.2 - x.2) * m : ℝ) := by
    have := congrArg (fun a : FldInt => toArch a v) e
    simp only [map_add, map_natCast, ArchOf.add_apply, ArchOf.natCast_apply] at this
    push_cast at this ⊢; linear_combination this
  have l := (norm_sub_le ..).trans (add_le_add h.1.2 k.1.2)
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le] at l
  have : (0 : ℝ) < m := mod_cast o
  exact le_antisymm (Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ).1 (by push_cast; nlinarith))) (Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ).1 (by push_cast; nlinarith)))

def vectors (K m : ℕ) : Finset (FldInt × FldInt) := {x ∈ intBall (K * m) ×ˢ intBall (K * m) | IsCoprime (auxMu * x.1) x.2 ∧ ∀ v, m < ‖toArch x.2 v‖}

theorem card_vectors : ∃ K > 0, ∃ c > (0 : ℝ), ∀ᶠ m : ℕ in atTop, c * m ^ (2 * fldDeg) ≤ #(vectors K m) := by
  obtain ⟨C, C0, ball⟩ := card_intBall_le
  have δ := le_density 1
  obtain ⟨K, K0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (C * C * 4 ^ fldDeg * Fintype.card (InfinitePlace Fld))).eventually_le_const
    (half_pos (half_pos δ)))).exists
  have t : Tendsto (fun m : ℕ => (K * m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  refine ⟨K, K0, density 1 / 4 * K ^ (2 * fldDeg), by positivity, ?_⟩
  filter_upwards [t.eventually (card_primitive 1 2 (half_pos δ)), t.eventually_ge_atTop 1, eventually_gt_atTop 0] with m h o m0
  replace h := (le_div_iff₀ (by positivity)).1 (le_sub_iff_add_le.1 (abs_le.1 (h 1 (by simp) 1 isCoprime_one_right)).1)
  have a : (primitive ∩ (residue 1 1 ∩ grid 1 0 (K * m))).ncard ≤
      #(vectors K m ∪ univ.biUnion fun v => intBall (K * m) ×ˢ {b ∈ intBall (K * m) | ‖toArch (b : FldInt) v‖ ≤ m}) := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun x => (x 0, x 1)) (fun x h => ?_) (piFinTwoEquiv fun _ => FldInt).injective.injOn
    have k (i) : x i ∈ intBall (K * m) := mem_intBall'.2 (by simpa [vec, -toAdele_fst] using (norm_le_pi_norm _ i).trans (mem_closedBall_zero_iff.1 h.2.2))
    simpa [vectors, k, show IsCoprime _ _ from h.1, -norm_toArch_apply] using em (∀ v, m < ‖toArch (x 1) v‖)
  replace a := Nat.cast_le (α := ℝ).2 (a.trans ((card_union_le ..).trans (add_le_add le_rfl card_biUnion_le)))
  push_cast [card_product] at a
  replace a := a.trans <| add_le_add le_rfl <| sum_le_card_nsmul _ _ _ fun v _ => mul_le_mul (ball 0 _ o)
    ((le_div_iff₀ (Nat.cast_pos.2 K0)).2 (le_trans (mod_cast card_small v K m0) (ball 0 (4 * (K * m)) (by linarith)))) (by positivity) (by positivity)
  rw [card_univ, nsmul_eq_mul] at a
  simp only [mul_pow] at a h
  linear_combination h + a + (K ^ (2 * fldDeg) * m ^ (2 * fldDeg) : ℝ) * big

theorem card_fibre {K m x} (h : x ∈ vectors K m) : #{y ∈ vectors K m | ∃ t : FldInt, t = (y.1 / y.2 - x.1 / x.2 : Fld)} ≤ #(intBall K ×ˢ intBall (K + K)) := by
  refine card_le_card_of_surjOn (fun u => (u.1 * (x.1 + u.2 * x.2), u.1 * x.2)) fun y k => ?_
  obtain ⟨k, t, e⟩ := mem_filter.1 k
  simp only [vectors, mem_filter, mem_product] at h k
  have n {b : FldInt} (h : ∀ v, m < ‖toArch b v‖) : (b : Fld) ≠ 0 := fun z => (h (Classical.arbitrary _)).not_ge (by simp [z])
  have l {a b : FldInt} (k : a ∈ intBall (K * m)) (h : ∀ v, m < ‖toArch b v‖) (v) : ‖toArch (a / b) v‖ ≤ K := by
    rw [norm_toArch_apply, map_div₀, ← norm_toArch_apply, ← norm_toArch_apply]
    exact div_le_of_le_mul₀ (norm_nonneg _) K.cast_nonneg ((mem_intBall.1 k v).trans (by grw [h v]))
  have a := n h.2.2
  have b := n k.2.2
  have c : y.2 * (x.1 + t * x.2) = x.2 * y.1 := RingOfIntegers.coe_injective (by simp only [map_mul, map_add, e]; field)
  obtain ⟨u, d⟩ := (h.2.1.of_mul_left_right.add_mul_right_left t).symm.dvd_of_dvd_mul_right ⟨_, c⟩
  refine ⟨(u, t), mk_mem_product (mem_intBall.2 fun v => ?_) (mem_intBall.2 fun v => ?_), Prod.ext ?_ (by simp [d, mul_comm])⟩
  · simpa only [d, map_mul, mul_div_cancel_left₀ _ a] using l k.1.2 h.2.2 v
  · rw [e, map_sub]; exact norm_sub_le_of_le (l k.1.1 k.2.2 v) (l h.1.1 h.2.2 v)
  · exact mul_left_cancel₀ (a := x.2) (by simpa using a) (by rw [← c, d]; ring)

theorem exists_fractions : ∃ C ≥ 1, ∀ᶠ A : ℝ in atTop, ∃ T : Finset Frac, (#T : ℝ) ∈ Set.Icc A (2 * A) ∧ (∀ z ∈ T, ‖toArch z.den‖ ≤ C * fldRoot A ∧ ‖toArch z.val‖ ≤ C) ∧
    ∀ y ∈ T, ∀ z ∈ T, ∀ t : FldInt, t = y.val - z.val → y = z := by
  obtain ⟨K, K0, c, c0, many⟩ := card_vectors
  obtain ⟨E, E1, big⟩ := ((eventually_ge_atTop 1).and (((tendsto_pow_atTop (mul_pos two_pos fldDeg_pos).ne').const_mul_atTop c0).eventually_gt_atTop
    #(intBall K ×ˢ intBall (K + K)))).exists
  have K1 : (1 : ℝ) ≤ K := mod_cast K0
  refine ⟨K * (2 * E), by nlinarith, ?_⟩
  filter_upwards [(tendsto_nat_ceil_atTop.comp (tendsto_fldRoot.const_mul_atTop (one_pos.trans_le E1))).eventually many, eventually_ge_atTop 1] with A many A1
  have r := one_le_mul_of_one_le_of_one_le E1 (one_le_fldRoot A1)
  have m₁ := Nat.le_ceil (E * fldRoot A)
  have m₂ := Nat.ceil_le_two_mul (a := E * fldRoot A) (by linarith)
  dsimp only [Function.comp] at many
  generalize ⌈E * fldRoot A⌉₊ = m at *
  let f (x : FldInt × FldInt) : Fld ⧸ (1 : Submodule FldInt Fld) := Submodule.Quotient.mk (x.1 / x.2)
  have eq {x y} : f y = f x ↔ ∃ t : FldInt, t = (y.1 / y.2 - x.1 / x.2 : Fld) := (Submodule.Quotient.eq _).trans Submodule.mem_one
  have few := card_le_mul_card_image (f := f) (vectors K m) #(intBall K ×ˢ intBall (K + K)) (forall_mem_image.2 fun x h => by simpa only [eq] using card_fibre h)
  obtain ⟨U, sub, card⟩ := exists_subset_card_eq (s := (vectors K m).image f) (n := ⌈A⌉₊) <| Nat.ceil_le.2 <| le_of_not_gt fun l => by
    grw [← m₁, few, Nat.cast_mul, l.le, mul_pow, fldRoot_pow (by linarith)] at many
    nlinarith
  choose x mem e using fun u : U => mem_image.1 (sub u.2)
  have this (u) : ∃ z : Frac, z.val = (x u).1 / (x u).2 ∧ ‖toArch z.den‖ ≤ K * (2 * E) * fldRoot A ∧ ‖toArch z.val‖ ≤ K * (2 * E) := by
    have h := mem u
    simp only [vectors, mem_filter, mem_product, mem_intBall] at h
    refine ⟨⟨_, _, _, div_mul_cancel₀ _ fun z => (h.2.2 (Classical.arbitrary _)).not_ge (by simp [z]), h.2.1, fun v => r.trans (m₁.trans (h.2.2 v).le)⟩, rfl,
      ArchOf.norm_le_iff.2 fun v => (h.1.2 v).trans (by grw [m₂]; linarith), ArchOf.norm_le_iff.2 fun v => le_trans (b := (K : ℝ)) ?_ (by nlinarith)⟩
    dsimp only
    rw [norm_toArch_apply, map_div₀, ← norm_toArch_apply, ← norm_toArch_apply]
    exact div_le_of_le_mul₀ (norm_nonneg _) K.cast_nonneg ((h.1.1 v).trans (by grw [(h.2.2 v).le]))
  choose z val size using this
  have inj {u v} (t : FldInt) (h : t = (z u).val - (z v).val) : u = v := Subtype.ext (by rw [← e, ← e]; exact eq.2 ⟨t, by rwa [val, val] at h⟩)
  refine ⟨univ.image z, ?_, forall_mem_image.2 fun u _ => size u, forall_mem_image.2 fun _ _ => forall_mem_image.2 fun _ _ t h => congrArg z (inj t h)⟩
  rw [card_image_of_injective _ fun _ _ e => inj 0 (by simp [e]), card_univ, Fintype.card_coe, card]
  exact ⟨Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩

end RankTwoForms.Integers.Orbits.Sharp
