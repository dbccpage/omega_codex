import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.TestCharts

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations Filter Topology MeasureTheory

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} (al : 𝒞.IsAlgebraic) (ch : 𝒞.Charts Unit) (𝒲 : 𝒞.Windows good)
include al ch 𝒲

theorem card_near_periods : ∃ δ > 0, ∃ L : ℕ, ∀ P y, good P y → ∀ (n) (w : Fin n → Addr), (∀ i j, i ≠ j → w j - w i ∈ Addr.finite ∧
    (∀ v ∈ Addr.lattice 1, w j - w i + v ∉ 𝒞.collapsed P y) ∧ ∀ k : ℤ, 𝒞.drift P 𝒞.ruler y ((w i - w j) * (dil ^ k).1.1) ≤ δ) → n ≤ L := by
  obtain ⟨δ, d, C, c, r, p, l, dig⟩ := apart_digit_drift al ch 𝒲
  obtain ⟨B, q, bez⟩ := ch.bezout_apart
  obtain ⟨α, z, pack⟩ := exists_packing
  have vol := volume_levelCell_pos one_ne_zero p
  refine ⟨δ, d, ⌊B * (2 * C + 2) ^ 3 / (α * volume.real (levelCell 1 r))⌋₊, fun P y o n w h => Nat.le_floor ?_⟩
  choose κ k using fun i : {i : Fin n × Fin n // i.1 ≠ i.2} => apart_coset al ch 𝒲 o (h _ _ i.2).1 (h _ _ i.2).2.1 r
  obtain ⟨a, k, a₀⟩ := ((eventually_all.2 k).and (eventually_le_atBot 0)).exists
  obtain ⟨b, b₁, b₂⟩ : ∃ b : ℤ, 1 ≤ dilRatio ^ b ∧ ∑ i, κ i ≤ dilRatio ^ b :=
    have ⟨b, e⟩ := pow_unbounded_of_one_lt (max 1 (∑ i, κ i)) one_lt_dilRatio; ⟨b, by simpa using e.le⟩
  obtain ⟨m, u, -, sh, big⟩ := pack a b
  have A := (Charts.Apart.sum (Finset.Icc a b) fun i e => (dig P y o i).mono (dilSet_levelCell_mono (Finset.mem_Icc.1 e).1) le_rfl fun _ _ => id).or
    (.sum .univ fun i _ => k i)
  have le := bez (A.mono (κ' := (2 * C + 2) * dilRatio ^ b - 1) le_rfl (by rw [← Finset.mul_sum]; nlinarith [sum_dilRatio_le a b]) fun _ _ => id)
    ((dilSet_levelCell_mono a₀).trans (by simpa using levelCell_subset_unitCell l)) (isOpen_dilSet _ (isOpen_levelCell one_ne_zero))
    (fun (i : Fin n × Fin m) _ => w i.1 + re (u i.2)) 0 (by
      rintro ⟨i, s⟩ ⟨j, t⟩ ne -
      obtain rfl | e := eq_or_ne t s
      · exact .inr ⟨⟨(i, j), by simpa using ne⟩, by simp, by simp⟩
      obtain ⟨k, m, v⟩ := sh t s e
      refine .inl ⟨k, m, _, v, ?_⟩
      rw [re_dilRe, ← add_mul, map_sub, show re (u t) - re (u s) + _ = w i - w j by dsimp only; abel]
      obtain rfl | e := eq_or_ne i j
      · simpa [𝒲.drift_period o (𝒞.zero_mem_periods _)] using d.le
      · exact (h i j e).2.2 k)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, pow_one, mul_one, add_sub_cancel, Nat.cast_mul, mul_pow] at le
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le b₁) 3)
  linarith [mul_le_mul_of_nonneg_left (big (levelCell 1 r)) n.cast_nonneg]

theorem fewPeriods : 𝒞.FewPeriods good := by
  obtain ⟨δ, d, L, h⟩ := card_near_periods al ch 𝒲
  refine ⟨δ, d, L.factorial, L.factorial_ne_zero, fun P y o T f t v m => ?_⟩
  by_contra! n
  refine L.not_succ_le_self (h P y o _ (fun i : Fin (L + 1) => (i.1 : ℤ) • v) fun i j e => ?_)
  simp only [← sub_smul]
  refine ⟨f (zsmul_mem m _), fun u l c => ?_, fun k => ?_⟩
  · obtain ⟨q, e⟩ : (j.1 - i.1 : ℤ) ∣ L.factorial := Int.dvd_natCast.2 (Nat.dvd_factorial (by omega) (by omega))
    refine n _ (𝒲.mul_mem_collapsed o q c) ?_
    rw [← zsmul_eq_mul, ← natCast_zsmul, e, mul_comm, mul_smul, smul_add, sub_add_cancel_left]
    exact neg_mem (zsmul_mem l q)
  · rw [← dil_mul_comm, val_dil_zpow, ← Units.val_zpow_eq_zpow_val]
    exact (t _ ((t _ (zsmul_mem m _)).2 k)).1

end SteinbergRankThree.Separation.Coords
