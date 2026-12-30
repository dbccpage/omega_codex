import Gln.Motives.AbelianVarieties.Shtukas.Theta.LowerBound.OneIndex
import Gln.Motives.AbelianVarieties.Shtukas.Theta.LowerBound.ShortShears
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Finset Filter Topology LowerProof

theorem LowerProof.size_le {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} {y : ∀ i, W.Flag (Ω i)} (h : I.Tame y) :
    ∃ K : ℝ, ∀ᶠ i in I.𝒰, ‖y i‖ ^ 2 / √(I.U i) ^ 2 ≤ K := by
  obtain ⟨b, hb, h⟩ := h 1 one_pos
  refine ⟨(1 + b) ^ 2, h.mono fun i hi => ?_⟩
  have u := Index.sqrt_pos (I := I) i
  have pos := mul_pos hb u
  set t := b * √(I.U i)
  set x := clip (y i) (-t) t
  have lo : GaussianFoundations.Flag.const (-t) ≤ x := le_sup_right
  have up : x ≤ GaussianFoundations.Flag.const t := sup_le inf_le_right (FiniteCoverTheory.Flags.anchor_mono (by linarith))
  have k := dist_sq_sort (GaussianFoundations.Flag.const t) x (GaussianFoundations.Flag.const (-t)) x
  rw [inf_eq_right.2 up, inf_eq_left.2 lo, sup_eq_left.2 up, sup_eq_right.2 lo, dist_comm x] at k
  simp only [FiniteCoverTheory.Flags.const_eq_shift, dist_sq_shift] at k
  simp only [dist_comm (0 : W.Flag (Ω i)), dist_sq_shift, GaussianFoundations.Flag.mean_shift, GaussianFoundations.Flag.mean_zero, dist_self, W.rate_eq] at k
  have : dist x 0 ≤ t := le_of_sq_le_sq (by nlinarith) pos.le
  rw [← div_pow, FiniteCoverTheory.Flags.norm_eq_dist]
  refine pow_le_pow_left₀ (div_nonneg dist_nonneg u.le) ((div_le_iff₀ u).2 ((dist_triangle _ x 0).trans ?_)) 2
  linarith

instance lower (W : HeightedPlaceSystem) [h : Steps W] : Lower W where
  le {I ℓ _} ι _ _ Y θ η ε C _ hε hC := by
    obtain ⟨K, hK⟩ := r₀_le (Y.σ ι) θ
    obtain ⟨M, hM⟩ := size_le Y.box.tame
    filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (-θ),
      tendsto_natCast_atTop_atTop.eventually_gt_atTop ((2 + K + (Fintype.card ι + 1) * (1 + M)) / ε)]
      with q hq hθ big T ω Δ c B hs hΔ ok
    have q0 : (0 : ℝ) < q := by positivity
    have hc : I.Negligible c := (hΔ.mul hs.inv₀.sizeLE).of_le <| ok.mono fun i k => by
      have := T.s_pos i
      have c0 := one_pos.trans_le k.2.1
      rw [abs_of_pos c0, le_mul_inv_iff₀ this]
      exact le_trans (by gcongr; exact le_mul_of_one_le_left c0.le (I.one_le i)) k.2.2.1
    let ρ i := (Δ i + c i * (2 * (Fintype.card ι + 1) * q * T.s i)) * c i * (2 * q * C ^ 2 * ℓ ^ Fintype.card ι) * (T.s i)⁻¹
    have hρ : I.Negligible ρ :=
      ((Index.Negligible.mul (hΔ.add (hc.mul (hs.sizeLE.const_mul _))) hc).mul (.const _)).mul hs.inv₀.sizeLE
    have hr : I.Negligible fun i => (⌊|ρ i|⌋₊ + 1 : ℕ) := (hρ.abs.add (.const 1)).of_le <| .of_forall fun i => by
      rw [Nat.abs_cast]; push_cast; linarith [Nat.floor_le (abs_nonneg (ρ i))]
    obtain ⟨x, z, hx, hz, le⟩ := exists_pair Y B hr
    have law := h.law_betti Y B
    set Z := Y.plus fun i => bettiFlag W.toSpaces (B i) (Y.y i)
    let N : ℝ := Fintype.card ι + 1
    have lim := (((((h.same law hx).1.tendsto θ).sub (law.tendsto θ)).sub
      ((Index.tendsto_div (I := I) (2 * N * q)).sqrt.const_mul 100)).sub
      (((h.same law hz).2 θ).const_mul ((ℓ : ℝ) ^ Fintype.card ι))).const_mul (2 * N * q ^ 2) |>.add
      (tendsto_finsetSum (range (q ^ 2)) fun j _ => law.tendsto (θ + (j + 1) / q))
    rw [div_lt_iff₀ hε] at big
    filter_upwards [ok, hM, h.large Y (.const 2), lim.eventually_const_lt (u := q * (r₀ (Y.σ ι) θ - ε) + 2 + N * (1 + M))
      (by rw [Real.sqrt_zero]; linarith [hK q hq])] with i ⟨ch, c1, dep, hi, pk⟩ sz lg lt
    have hn : Y.n i ≠ 0 := fun e => by rw [e] at lg; norm_num at lg
    have s0 := T.s_pos i
    have U0 := Index.U_pos (I := I) i
    have u := unit_pos (ℓ := ℓ) (ι := ι) (n := Y.n i) s0
    have a := LowerProof.peaks (T.K i) (P' := step W z θ i) (P'' := step W x θ i) (r := (⌊|ρ i|⌋₊ + 1 : ℕ)) hq s0 hC c1 ch U0 dep
      (T.card_le i) hi pk (by push_cast; exact (le_abs_self _).trans_lt (Nat.lt_floor_add_one _)) fun a a' d => by
        have := GaussianFoundations.Flag.le_def.1 (le i a a' d) (θ * √(I.U i))
        rwa [W.cut_move, W.cut_move] at this
    have b := conditions (T.K i) (G := T.G i) (ω := ω i) (Δ := Δ i) (θ := θ) hn (Fintype.card_pos.trans_le (T.card_le i)) hq s0
      (lt_of_lt_of_le (by positivity) dep) (T.m i) η (by linarith [mul_nonneg (Fintype.card ι).cast_nonneg q0.le])
      (Y.steps q i) (step W Z θ i) (step W z θ i)
    have d : N * ∑ j ∈ range (2 * q ^ 2), GaussianFoundations.exc (step W Z θ i) (W.inl _ (Y.steps q i j)) +
        ∑ j ∈ range (q ^ 2), GaussianFoundations.rk (step W Z (θ + (j + 1) / q) i) ≤
        q * (N * q - θ) * GaussianFoundations.rk (step W Z θ i) + N * (1 + ‖Y.y i‖ ^ 2 / √(I.U i) ^ 2) := by
      have := count_le W (y := Y.y i) (z := bettiFlag W.toSpaces (B i) (Y.y i))
        (by rw [bettiFlag, law_move, power, law_move]; exact fair_law_powFin W _ _) (Fintype.card ι).cast_nonneg
        (Real.sqrt_pos.2 U0) hq θ (2 * q ^ 2) (q ^ 2)
      simp only [W.cut_oplus_zero] at this
      exact this
    have l1 : GaussianFoundations.rk (step W Z θ i) ≤ 1 := (FiniteCoverTheory.Flags.rk_monotone le_top).trans (W.len_top _).le
    rw [Coeff.Setup.sol, le_div_iff₀' u]
    refine le_trans ?_ (sub_le_iff_le_add.2 (a.trans b))
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ u.le
    rw [sub_sub, ← add_div, le_sub_comm, div_le_iff₀ q0]
    have := mul_le_mul_of_nonneg_left sz (show 0 ≤ N by positivity)
    simp only [N] at this d lt
    linarith

end ShtukaTheory.Theta
