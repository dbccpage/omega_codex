import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.NormDistance

noncomputable section

namespace SteinbergRankThree.Lam.Twists

open Half Finset
open scoped NNReal

variable [Datum]

theorem exists_one_le_prod (b : ℕ) : ∃ M ≥ (1 : ℝ≥0), ∀ (x : Cl), ∀ H ≥ 1, (∀ c : ℕ, 1 ≤ H * ‖x - c‖₊) → 1 ≤ M * H * ∏ c ∈ range b, ‖x - c‖₊ := by
  induction b with
  | zero => exact ⟨1, le_rfl, fun _ _ h _ => by simpa⟩
  | succ b ih =>
    obtain ⟨M, M1, ih⟩ := ih
    have o (c : ℕ) : ‖(b - c : Cl)‖₊ ≤ 1 := by simpa using IsUltrametricDist.nnnorm_intCast_le_one Cl (b - c)
    let ε := ∏ c ∈ range b, ‖(b - c : Cl)‖₊
    have p : 0 < ε := prod_pos fun c m => nnnorm_pos.2 (sub_ne_zero.2 (Nat.cast_injective.ne (mem_range.1 m).ne'))
    refine ⟨M / ε, (one_le_div p).2 ((prod_le_one fun c _ => o c).trans M1), fun x H H1 h => ?_⟩
    rw [prod_range_succ]
    obtain l | l := le_or_gt ε ‖x - b‖₊
    · grw [← l]; exact (ih x H H1 h).trans_eq (by field_simp)
    · have : ε ≤ ∏ c ∈ range b, ‖x - c‖₊ := prod_le_prod fun c m => by
        have k : ε ≤ ‖(b - c : Cl)‖₊ := by
          simpa using prod_le_prod_of_subset_of_le_one (f := fun c : ℕ => ‖(b - c : Cl)‖₊) (singleton_subset_iff.2 m) fun c _ _ => o c
        have := IsUltrametricDist.nnnorm_add_le_max (-(x - b)) (x - c)
        rw [nnnorm_neg, show -(x - b) + (x - c) = b - c by ring] at this
        exact (le_max_iff.1 this).resolve_left (l.trans_le k).not_ge
      calc 1 ≤ 1 / ε * H * (ε * ‖x - b‖₊) := (h b).trans_eq (by field_simp)
        _ ≤ _ := by gcongr ?_ / ε * H * (?_ * _)

theorem exists_pow_le_prod (b : ℕ) : ∃ M : ℝ≥0, ∀ (x : Cl), ∀ H ≥ 1, (∀ c : ℕ, 1 ≤ H * ‖x - c‖₊) → (1 ⊔ ‖x‖₊) ^ b ≤ M * H * ∏ c ∈ range b, ‖x - c‖₊ := by
  refine (exists_one_le_prod b).imp fun M ⟨M1, h⟩ x H H1 k => ?_
  obtain l | l := le_or_gt ‖x‖₊ 1
  · simpa [l] using h x H H1 k
  have e (c : ℕ) : ‖x - c‖₊ = ‖x‖₊ := by
    have l : ‖(-c : Cl)‖₊ < ‖x‖₊ := by rw [nnnorm_neg]; exact (IsUltrametricDist.nnnorm_natCast_le_one Cl c).trans_lt l
    rw [sub_eq_add_neg, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm l.ne', max_eq_left l.le]
  grw [← M1.le, ← H1.le]; simp [e, l.le]

theorem exists_denominator (b : ℕ) : ∃ θ : Hs → Cl, IsFn ⊥ θ ∧ IsInv ⊥ θ ∧ ∃ M, ∀ z, (1 ⊔ ‖coord z‖₊) ^ b ≤ M * height z ^ 2 * ‖θ z‖₊ := by
  obtain ⟨M, h⟩ := exists_pow_le_prod b
  let a (i : Fin 2) (c : ℕ) : Fin 3 → ℚ_[ℓ] := Pi.single i.castSucc 1 - c • Pi.single 2 1
  have e (z : Hs) (i c) : z.form (a i c) = coord z i - c := by rw [map_sub, map_nsmul]; simp [Hs.coord_eq]
  refine ⟨fun z => ∏ i, ∏ c ∈ range b, z.form (a i c), by is_fn, by is_fn, M ^ 2, fun z => ?_⟩
  have k (i) := h (coord z i) (height z) (one_le_height z) fun c => by
    grw [← e, ← z.le_height_mul_form, ← nnnorm_le_pi_nnnorm (a i c) i.castSucc]; fin_cases i <;> simp [a]
  have : 1 ⊔ ‖coord z‖₊ ≤ ∏ i, (1 ⊔ ‖coord z i‖₊) := sup_le (one_le_prod fun _ _ => le_sup_left) <| pi_nnnorm_le_iff.2 fun i =>
    le_sup_right.trans (single_le_prod (f := fun i => 1 ⊔ ‖coord z i‖₊) (fun _ _ => le_sup_left) (mem_univ i))
  grw [this, ← prod_pow, prod_le_prod fun i _ => k i]
  simp only [e, nnnorm_prod, Fin.prod_univ_two, nnnorm_mul]; exact le_of_eq (by ring)

end SteinbergRankThree.Lam.Twists
