import Gln.Motives.AbelianVarieties.Shtukas.Theta.LowerBound.ConditionCount
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta.LowerProof
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Finset

variable {W : HeightedPlaceSystem} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem unit_pos {s : ℝ} (h : 0 < s) : 0 < unit ℓ ι n s := by
  have := hℓ.out.pos
  have : 0 < Fintype.card (Tors ℓ ι n) := Fintype.card_pos
  unfold unit; positivity

theorem sum_cls (hn : n ≠ 0) (s : ℝ) (f : (ι → ZMod ℓ) → ℝ) : s * ∑ a : Tors ℓ ι n, f (cls a) = unit ℓ ι n s * ∑ c, f c := by
  let r := ZMod.castHom (dvd_pow_self ℓ hn) (ZMod ℓ)
  have e (a : Tors ℓ ι n) (k) : cls a k = r (a k) := ZMod.natCast_val _
  have shift (c : ι → ZMod ℓ) : ∑ a : Tors ℓ ι n, f (cls a + c) = ∑ a : Tors ℓ ι n, f (cls a) :=
    Fintype.sum_equiv (.addRight fun k => ((c k).val : ZMod (ℓ ^ n))) _ _ fun a => congrArg f <| funext fun k => by
      simp only [Pi.add_apply, e, Equiv.coe_addRight, map_add, map_natCast, ZMod.natCast_zmod_val]
  have all (a : ι → ZMod ℓ) : ∑ c, f (a + c) = ∑ c, f c := Equiv.sum_comp (.addLeft a) f
  have h := sum_comm (s := univ) (t := univ) (f := fun c (a : Tors ℓ ι n) => f (cls a + c))
  simp only [shift, all, sum_const, card_univ, nsmul_eq_mul] at h
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow] at h
  have := hℓ.out.pos
  rw [unit, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc s (Fintype.card _ : ℝ), ← h]; ring

variable {V : Type} [AddCommGroup V] [Finite V] (K : Counts W (Tors ℓ ι n) (V × (ι → V))) {G : Germs (Tors ℓ ι n)}
  {q : ℕ} {s Δ : ℝ} {ω : W.Place}

theorem grid_property_holds (hD : 0 < G.D) (hq : 0 < q) (hs : 0 < s) : (grid G q s).HasPositiveParameters := by
  have := unit_pos (ℓ := ℓ) (ι := ι) (n := n) hs
  constructor <;> simp only [grid] <;> positivity

theorem conditions (hn : n ≠ 0) (hD : 0 < G.D) (hq : 0 < q) (hs : 0 < s) (hΔ : 0 < Δ) (m : Cosets ℓ ι) {θ : ℝ} (η : ℝ)
    (hθ : 0 ≤ (Fintype.card ι + 1) * q + θ) (S : ℕ → W.L V) (P P' : W.L (V × (ι → V))) :
    K.loc ω Δ G (grid G q s) (fun a _ => .var (W.map (γ V a) P')) ≤
      K.loc ω Δ G (grid G q s) (fun a j => .var (cond W m q θ η S P a j)) + unit ℓ ι n s *
        ((ℓ ^ Fintype.card ι * (2 * (Fintype.card ι + 1) * q ^ 2 * dist P P') + (q * ((Fintype.card ι + 1) * q + θ) + 1) * GaussianFoundations.rk P +
          (Fintype.card ι + 1) * ∑ j ∈ range (2 * q ^ 2), GaussianFoundations.exc P (W.inl _ (S j))) / q) := by
  have hq' : (0 : ℝ) < q := by positivity
  refine (K.loc_le _ _ hΔ (grid_property_holds hD hq hs)).trans (add_le_add le_rfl ?_)
  set x : ℝ := q * ((Fintype.card ι + 1) * q + θ)
  set B := ∑ j ∈ range (2 * q ^ 2), GaussianFoundations.exc P (W.inl _ (S j))
  have lP : 0 ≤ GaussianFoundations.rk P := GaussianFoundations.rk_nonneg P
  let t (j : ℕ) : ℝ := if j ∈ range (2 * q ^ 2) then GaussianFoundations.exc P (W.inl _ (S j)) else 0
  have t0 (j) : 0 ≤ t j := by simp only [t]; split_ifs; exacts [GaussianFoundations.exc_nonneg .., le_rfl]
  have one (a : Tors ℓ ι n) (j : ℕ) : share W ω Δ (.var (W.map (γ V a) P')) -
      share W ω Δ ((Formula.var (W.map (γ V a) P')).inf (.var (cond W m q θ η S P a j))) ≤
      dist P P' + ((if cls a = 0 then GaussianFoundations.rk P else 0) * (if (j : ℝ) < x then 1 else 0) +
        (∑ k, if cls a = m.a k then 1 else 0) * t j) := by
    refine ((GaussianFoundations.excess_eq_rank_sub_rank_inf₂ _ _).ge.trans (((W.red ω Δ).grade _).exc_map_map_le (W.map (γ V a) P') (cond W m q θ η S P a j))).trans ?_
    refine ((W.embed_map (γ V a)).toIsSpec.exc_map_map_le P' _).trans ?_
    refine (GaussianFoundations.excess_triangle₄ _ P _).trans (add_le_add (by rw [dist_comm]; exact GaussianFoundations.excess_le_dist₂ ..) ?_)
    have nn : 0 ≤ (∑ k, if cls a = m.a k then (1 : ℝ) else 0) * t j := mul_nonneg (by positivity) (t0 j)
    by_cases h : cls a = 0
    · simp only [eq_true h, ite_true, div_lt_iff₀' hq']
      split_ifs
      · rw [GaussianFoundations.excess_of_ge₂ bot_le, GaussianFoundations.rk_bot]; linarith
      · rw [GaussianFoundations.excess_self₃]; linarith
      · rw [FiniteCoverTheory.Flags.exc_eq_zero_of_le le_top]; linarith
    · simp only [h, ite_false, zero_mul, zero_add]
      split_ifs with k
      · obtain ⟨⟨k, e⟩, lt⟩ := k
        refine le_trans (by simp [t, lt]) (le_mul_of_one_le_left (t0 j) (le_trans ?_
          (single_le_sum (f := fun k => if cls a = m.a k then (1 : ℝ) else 0) (fun _ _ => by positivity) (mem_univ k))))
        simp [e]
      · rwa [FiniteCoverTheory.Flags.exc_eq_zero_of_le le_top]
  let f (c : ι → ZMod ℓ) : ℝ := 2 * (Fintype.card ι + 1) * q ^ 2 * dist P P' +
    ((if c = 0 then GaussianFoundations.rk P else 0) * (x + 1) + (∑ k, if c = m.a k then 1 else 0) * B)
  have two (a : Tors ℓ ι n) := (sum_le_sum (s := range (grid G q s).m) fun j _ => one a j).trans (show _ ≤ f (cls a) by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    refine add_le_add (by simp [grid]) (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (le_of_eq ?_))
    · exact (sum_lt_le _ _).trans_eq (by rw [max_eq_left (mul_nonneg hq'.le hθ)])
    · simp only [t]
      rw [sum_ite_mem, inter_eq_right.2 (range_subset_range.2 (by simp only [grid]; gcongr; omega))])
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => two a) (grid_property_holds hD hq hs).2.le).trans_eq ?_
  change s / q * _ = _
  rw [div_mul_eq_mul_div, sum_cls hn, mul_div_assoc]
  congr 2
  simp only [f, sum_add_distrib, ← sum_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  simp; ring

theorem peaks {C c r : ℝ} {d} (hq : 0 < q) (hs : 0 < s) (hC : 1 ≤ C) (hc : 1 ≤ c) (hω : W.char ω = 0) {U : ℝ} (hU : 0 < U)
    (hΔ : U * c * s ≤ Δ) (lo : Fintype.card (Tors ℓ ι n) ≤ G.D) (hi : G.D ≤ C * Fintype.card (Tors ℓ ι n))
    (h : G.Peaks (W.pri ω) d C c)
    (hr : (Δ + c * (2 * (Fintype.card ι + 1) * q * s)) * c * (2 * q * C ^ 2 * ℓ ^ Fintype.card ι) * s⁻¹ < r)
    {P' P'' : W.L (V × (ι → V))} (le : ∀ a a', d a a' ≤ r → W.map (γ V a') P'' ≤ W.map (γ V a) P') :
    unit ℓ ι n s * (2 * (Fintype.card ι + 1) * q * (GaussianFoundations.rk P'' - 100 * √(2 * (Fintype.card ι + 1) * q / U)) - 1 / q) ≤
      K.loc ω Δ G (grid G q s) (fun a _ => .var (W.map (γ V a) P')) := by
  have A : 0 < Fintype.card (Tors ℓ ι n) := Fintype.card_pos
  have hD := A.trans_le lo
  have u := unit_pos (ℓ := ℓ) (ι := ι) (n := n) hs
  have := hℓ.out.pos
  have Δ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have r0 : 0 < r := lt_trans (by positivity) hr
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have k := K.peaks (g := grid G q s) (ε := unit ℓ ι n s / (2 * C * q * G.D)) (q := GaussianFoundations.rk P'') (r := r)
    (fun a _ => W.map (γ V a) P') (fun a => W.map (γ V a) P'') Δ0 (grid_property_holds hD hq hs) hC hc hω h (by positivity) ?_ ?_
    (fun a => ((W.embed_map (γ V a)).rk_eq P'').ge) ((FiniteCoverTheory.Flags.rk_monotone le_top).trans (W.len_top _).le) fun a a' _ => le a a'
  · refine le_trans ?_ k
    have us : unit ℓ ι n s ≤ s * G.D := (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast this))).trans (by gcongr)
    have b : c * (grid G q s).κ / Δ ≤ 2 * (Fintype.card ι + 1) * q / U := calc
      _ ≤ c * (2 * (Fintype.card ι + 1) * q * (s * G.D) / G.D) / (U * c * s) := by simp only [grid]; gcongr
      _ = _ := by field_simp
    calc _ = G.D * ((grid G q s).κ * (GaussianFoundations.rk P'' - 100 * √(2 * (Fintype.card ι + 1) * q / U)) -
            2 * C * (unit ℓ ι n s / (2 * C * q * G.D))) := by simp only [grid]; field_simp
      _ ≤ _ := by have := (grid_property_holds hD hq hs).1; gcongr G.D * (_ * (_ - 100 * √?_) - _)
  · calc _ = 1 * 1 * 1 * unit ℓ ι n s / G.D / q := by field_simp
      _ ≤ 2 * (Fintype.card ι + 1) * q * unit ℓ ι n s / G.D / 1 := by gcongr <;> simp
      _ = _ := div_one _
  · calc _ = unit ℓ ι n s / (2 * C * q * (C * Fintype.card (Tors ℓ ι n))) *
            ((Δ + c * (2 * (Fintype.card ι + 1) * q * s)) * c * (2 * q * C ^ 2 * ℓ ^ Fintype.card ι) * s⁻¹) / c := by
          simp only [grid, unit]; push_cast; field_simp
      _ < unit ℓ ι n s / (2 * C * q * (C * Fintype.card (Tors ℓ ι n))) * r / c := by gcongr
      _ ≤ _ := by gcongr

end ShtukaTheory.Theta.LowerProof
