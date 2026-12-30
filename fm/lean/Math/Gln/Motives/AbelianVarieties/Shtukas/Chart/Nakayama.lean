import Gln.Motives.AbelianVarieties.Shtukas.Chart.NakayamaDefs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.NakayamaGroups
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic
import Gln.Motives.AbelianVarieties.Flags
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Chart
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology MeasureTheory

theorem exists_forms {R P M κ X : Type} [CommRing R] [Adic R] [Fintype κ]
    [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] [AddCommGroup X] {n t e : ℕ} (ht : t ≤ n)
    {φ : κ → P →ₗ[R] M} {D : AddSubgroup X} {p : X →+ Res R P n}
    (rank : Module.finrank R P = Fintype.card κ * Module.finrank R M)
    (onto : ∀ y : κ → M, ∃ x, ∀ j, φ j x = (Adic.L R : R) ^ e • y j) (bij : Set.BijOn p D (Res.down R P n t).ker) :
    ∃ A : Forms R X (Res R M n) κ, A.D = D ∧ A.m = n ∧
      (∀ j c, A.form j c = (Res.map n (φ j + (Adic.L R : R) • ∑ l, c l • φ l)).comp p) ∧
      Nat.card A.D ≤ Adic.L R ^ (e * Module.finrank R P) * Nat.card (A.E 0) ^ Fintype.card κ := by
  refine ⟨⟨D, fun j => (Res.map n (φ j)).comp p, Adic.L R, fun i => mults R _ (t + e + i), n,
    fun _ _ le => mults_antitone (by omega), ?_, ?_, fun y hy => ?_⟩, rfl, rfl, fun j c => ?_, ?_⟩
  · rintro i _ ⟨y, rfl⟩
    exact ⟨y, by simp [← add_assoc, pow_succ', mul_smul]⟩
  · refine eq_bot_iff.2 ((mults_antitone (Nat.le_add_left n _)).trans ?_)
    rintro _ ⟨y, rfl⟩
    exact Res.pow_smul_eq_zero y
  · choose z hz using fun j => Res.mk_surjective.exists.1 ((mem_mults R _).1 (hy j))
    obtain ⟨x, hx⟩ := onto z
    obtain ⟨w, hw, v⟩ := bij.surjOn ((Res.down_eq_zero ht).2 ⟨Res.mk R n x, rfl⟩)
    refine ⟨w, hw, fun j => ?_⟩
    rw [AddMonoidHom.comp_apply, v, map_nsmul, Res.map_mk, hx, ← hz, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, add_zero,
      pow_add, mul_smul]
    rfl
  · ext x
    obtain ⟨w, hw⟩ := Res.mk_surjective (p x)
    simp only [Forms.form_apply, AddMonoidHom.comp_apply, ← hw, Res.map_mk]
    simp only [Res.mk, ← Submodule.mkQ_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_add,
      map_smul, map_sum]
  · have a : Nat.card D = _ := (Nat.card_congr bij.equiv).trans (Res.card_ker_down R P ht)
    have b : Adic.L R ^ ((n - (t + e)) * Module.finrank R M) ≤ Nat.card (mults R (Res R M n) (t + e)) := by
      rcases le_total (t + e) n with h | h
      · rw [← Res.card_ker_down R M h]
        refine (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)).le
        simp only [AddMonoidHom.mem_ker, Res.down_eq_zero h, mem_mults, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      · rw [Nat.sub_eq_zero_of_le h, zero_mul]; exact Nat.card_pos
    refine a.trans_le (le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)))
    rw [← pow_mul, ← pow_add, mul_assoc, mul_comm _ (Fintype.card κ), ← rank, ← add_mul]
    exact Nat.pow_le_pow_right (Adic.one_lt (R := R)).le (Nat.mul_le_mul_right _ (by omega))

theorem pair_close {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {x y z : GaussianFoundations.Flag L} {a b : ℝ} (d : dist x y ≤ a) (s : ‖z‖ ≤ b) :
    |GaussianFoundations.Flag.pair x z - GaussianFoundations.Flag.pair y z| ≤ a * b :=
  (abs_pair_sub_left x y z).trans (mul_le_mul d s (GaussianFoundations.Flag.norm_nonneg z) (dist_nonneg.trans d))

variable [HeightAverageLaws] {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem rise_le {M z : ∀ i, W.Flag (Ω i)} {μ : I → Measure W.Place} {Δ H : I → ℝ} {k : ℕ} {b C B ε : ℝ} (hk : 4 ≤ k)
    (load : W.Load μ Δ fun i => H i * I.U i ^ k) (hC : 0 < C) (hε : 0 < ε)
    (hM : ∀ᶠ i in I.𝒰, (M i ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i)))) ∧ W.height (M i) ≤ .ofReal (H i * √(I.U i)) ∧
      ‖M i‖ ≤ C * √(I.U i))
    (hz : ∀ᶠ i in I.𝒰, ‖z i‖ ≤ B * √(I.U i) ^ 3 ∧
      ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid (Ω i)), IsChart q ∧ z i ∈ Set.range (W.chart q)) :
    ∀ᶠ ω in I.nearly μ, ∀ c > 0, ∀ᶠ i in I.𝒰,
      GaussianFoundations.Flag.pair ((W.red (ω i) (c * Δ i)).flag (M i)) ((W.red (ω i) (c * Δ i)).flag (z i)) - GaussianFoundations.Flag.pair (M i) (z i) ≤ 3 * ε * I.U i := by
  let y (i) := clip (z i) (-√(I.U i) ^ 5) (√(I.U i) ^ 5)
  let f (i) (ω) := GaussianFoundations.Flag.pair ((W.red ω (Δ i / I.U i)).flag (M i)) ((W.red ω (Δ i / I.U i)).flag (y i)) - GaussianFoundations.Flag.pair (M i) (y i)
  have mean : ∀ᶠ i in I.𝒰, ∫⁻ ω, .ofReal (f i ω / I.U i) ∂μ i ≤ .ofReal (2 / I.U i) := by
    filter_upwards [load, hM, hz] with i ⟨pos, le⟩ ⟨cap, ht, _⟩ ⟨_, ι, _, q, h, c, e⟩
    have U := I.U_pos i
    have hH : 0 < H i := pos_of_mul_pos_left pos (by positivity)
    have zero : W.height (y i) = 0 := le_zero_iff.1 ((W.height_clip_le₂ _ _ _).trans (e ▸ W.height_chart c h).le)
    have l := W.liouville_pair (z := y i) cap (clip_mem_Icc_const _ (neg_le_self (by positivity))) (measurable_const (a := Δ i / I.U i))
    rw [zero, mul_zero, add_zero] at l
    rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 pos).ne' ENNReal.ofReal_ne_top]
    calc _ ≤ .ofReal (Δ i) * ∫⁻ ω, .ofReal (f i ω / I.U i) := by
          simpa only [lintegral_smul_measure, smul_eq_mul] using
            lintegral_mono' le (le_refl fun ω => ENNReal.ofReal (f i ω / I.U i))
      _ ≤ ∫⁻ ω, .ofReal (Δ i / I.U i * f i ω) := by
          rcases le_total (Δ i) 0 with d | d
          · simp [ENNReal.ofReal_of_nonpos d]
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono fun ω => by rw [← ENNReal.ofReal_mul d]; exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      _ ≤ .ofReal (√(I.U i) ^ 5 - -√(I.U i) ^ 5) * .ofReal (H i * √(I.U i)) := l.trans (by gcongr)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul pos.le]
          refine ENNReal.ofReal_le_ofReal (le_trans (b := H i * I.U i ^ 4 * (2 / I.U i)) (le_of_eq ?_) ?_)
          · trans 2 * H i * (√(I.U i) ^ 2) ^ 3
            · ring
            · rw [I.sq_sqrt]; field_simp
          · have := pow_le_pow_right₀ (I.one_le i) hk
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hH.le) (by positivity)
  have markov := Index.nearly_le_of_lintegral (μ := μ) (f := fun i ω => f i ω / I.U i)
    (fun i => (((W.measurable_pair _ _ measurable_const).sub_const _).div_const _).aemeasurable) <|
    Index.tendsto_ennreal_zero.2 fun δ hδ => by
      filter_upwards [mean, (I.tendsto.const_div_atTop 2).eventually_le_const hδ] with i a b
      exact a.trans (ENNReal.ofReal_le_ofReal b)
  have deep : ∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, 0 ≤ Δ i := Index.nearly_of_ae (p := fun i _ => 0 ≤ Δ i) <| by
    filter_upwards [load] with i ⟨pos, le⟩
    rcases le_total 0 (Δ i) with d | d
    · exact .of_forall fun _ => d
    have := le {_ω | ¬ 0 ≤ Δ i}
    simp only [ENNReal.ofReal_of_nonpos d, Measure.smul_apply, smul_eq_mul, zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at this
    exact this.resolve_left (ENNReal.ofReal_pos.2 pos).ne'
  filter_upwards [markov, deep] with ω markov deep c hc
  filter_upwards [markov ε hε, deep, hM, hz, I.eventually_ge c⁻¹, I.eventually_ge (1e6 * B ^ 8 / (ε / C) ^ 2)]
    with i le deep ⟨_, _, sM⟩ ⟨sz, ι, _, q, h, a, e⟩ big big'
  have U := I.U_pos i
  have u := I.sqrt_pos i
  have near : dist (z i) (y i) ≤ ε / C * √(I.U i) := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 <|
      (AbelianMotives.Flags.dist_clip_sq_le_of_gaussian₂ (e ▸ W.toSystem.displ_zero_chart h a) (by positivity)).trans ?_
    rw [Real.coe_toNNReal _ (sq_nonneg _), div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity), ← I.sq_sqrt] at big'
    have s0 := GaussianFoundations.Flag.norm_nonneg (z i)
    calc _ ≤ 1e6 * ((B * √(I.U i) ^ 3) ^ 2) ^ 4 := by gcongr
      _ = 1e6 * B ^ 8 * √(I.U i) ^ 24 := by ring
      _ ≤ √(I.U i) ^ 2 * (ε / C) ^ 2 * √(I.U i) ^ 30 :=
        mul_le_mul big' (pow_le_pow_right₀ (I.one_le_sqrt i) (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  have val : ε / C * √(I.U i) * (C * √(I.U i)) = ε * I.U i := by field_simp; exact I.sq_sqrt i
  set r := W.red (ω i) (Δ i / I.U i)
  have one := (abs_le.1 (pair_close near sM)).1
  have two := (abs_le.1 (pair_close ((r.dist_flag_le _ _).trans near) ((r.size_flag _).trans_le sM))).2
  simp only [val, GaussianFoundations.Flag.pair_comm _ (M i), GaussianFoundations.Flag.pair_comm _ (r.flag (M i))] at one two
  have anti := W.antitone_pair (ω i) (M i) (z i) (a := Δ i / I.U i) (b := c * Δ i) <| by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hc big) deep
  rw [div_le_iff₀ U] at le
  dsimp only [f] at anti le
  linarith

theorem exists_capped {Z : ∀ i, W.Flag (Ω i)} {H : I → ℝ} (tame : I.Tame Z) (light : W.Light Z H) {ε : ℝ} (hε : 0 < ε)
    (one : ε ≤ 1) : ∃ (b : ℝ) (M : ∀ i, W.Flag (Ω i)), ∀ᶠ i in I.𝒰, (M i ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i)))) ∧
      W.height (M i) ≤ .ofReal (H i * √(I.U i)) ∧ dist (Z i) (M i) ≤ ε * √(I.U i) := by
  obtain ⟨b, hb, t⟩ := tame _ (half_pos hε)
  obtain ⟨z, hz⟩ := Filter.skolem.1 (light _ (half_pos hε))
  refine ⟨b, fun i => clip (z i) (-(b * √(I.U i))) (b * √(I.U i)), ?_⟩
  filter_upwards [t, hz] with i t ⟨d, h⟩
  refine ⟨clip_mem_Icc_const _ (neg_le_self (by positivity)), (W.height_clip_le₂ _ _ _).trans (h.trans ?_), ?_⟩
  · rw [mul_assoc, ENNReal.ofReal_mul (half_pos hε).le]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith))
  · exact (dist_triangle _ _ _).trans ((add_le_add t ((dist_truncation_le _ _ _ _).trans d)).trans_eq (by ring))

set_option maxHeartbeats 800000 in
instance nakayama : Nakayama where
  out {W I R P M κ} _ _ _ _ _ _ _ _ _ _ _ {X Q} _ _ {n t Z H Δ k e} φ d p μ hn ht rank onto bij state light hk load kills := by
    have := state.finite
    obtain ⟨C, hC, bound⟩ : ∃ C > 0, ∀ᶠ i in I.𝒰, ‖(Z i : GaussianFoundations.Flag _)‖ ≤ (C - 1) * √(I.U i) ∧
        √(Real.log (Nat.card (X i))) ≤ C * √(I.U i) ∧ (n i : ℝ) + 2 ≤ C * I.U i := by
      obtain ⟨a, ha⟩ := state.normed
      obtain ⟨b, hb⟩ := state.sample
      obtain ⟨c, hc⟩ := hn
      refine ⟨max 1 (max (a + 1) (max (√(b + 1)) (c + 2))), by positivity, ?_⟩
      filter_upwards [ha, hb _ (lt_add_one b), hc] with i ha hb hc
      refine ⟨ha.trans (by gcongr; simp [le_sub_iff_add_le]), le_trans (b := √(b + 1) * √(I.U i)) ?_ (by gcongr; simp),
        le_trans (b := (c + 2) * I.U i) (by linarith [I.one_le i]) (mul_le_mul_of_nonneg_right (by simp) (I.U_nonneg i))⟩
      rw [← Real.sqrt_mul' _ (I.U_nonneg i)]
      exact Real.sqrt_le_sqrt ((Real.log_le_iff_le_exp (Nat.cast_pos.2 Nat.card_pos)).2 ((le_abs_self _).trans hb))
    have normed (B : ∀ i, AddSubgroup (X i)) : I.Normed fun i => W.quot (B i) :=
      ⟨C, bound.mono fun i h => (W.size_quot_le _).trans h.2.1⟩
    have whole (i) : ‖(W.whole (X i) (-1) : GaussianFoundations.Flag _)‖ ≤ √(Real.log (Nat.card (X i))) :=
      Real.le_sqrt_of_sq_le (by simp [W.toSystem.size_whole_sq])
    have lim {y : ∀ i, W.Flag (X i)} (h : I.Normed y) :
        Tendsto (fun i => GaussianFoundations.Flag.pair (Z i) (y i) / I.U i) I.𝒰 (𝓝 ((W.generic I).pairing Z y)) := by
      rw [show (W.generic I).pairing Z y = _ from Fibre.pairing_of_self (fun _ => W.exact) Z y]
      exact (state.normed.bounded_pair h).tendsto
    have dim : (W.generic I).rk Z (fun i => .id (X i)) = (W.generic I).pairing Z fun i => W.whole (X i) (-1) := by
      simp only [Fibre.rk, AddMonoidHom.ker_id, System.quot_bot]
      linarith [state.cancel]
    rw [dim, Fibre.rk, le_neg_iff_add_nonpos_left]
    set r := (Fintype.card κ : ℝ)
    set K := 4 * C + r * (5 + 4 * C + 2 * C ^ 3) with hK
    refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε : ℝ => K * ε)
      (((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε ⟨hε, one⟩
    refine le_of_tendsto ((lim (normed _)).add (lim ⟨C, bound.mono fun i h => (whole i).trans h.2.1⟩)) ?_
    obtain ⟨b, Y, hY⟩ := exists_capped state.tame light hε one
    have sY : ∀ᶠ i in I.𝒰, ‖Y i‖ ≤ C * √(I.U i) := by
      filter_upwards [hY, bound] with i ⟨_, _, d⟩ ⟨s, _⟩
      linarith [(abs_le.1 (abs_size_sub (Z i) (Y i))).1, mul_le_mul_of_nonneg_right one (I.sqrt_pos i).le]
    set η := √(Real.log (Adic.L R ^ (e * Module.finrank R P) : ℕ))
    let B (i j) (c : κ → R) := ((d i).prod ((Res.map (n i) (φ i j + (Adic.L R : R) • ∑ l, c l • φ i l)).comp (p i))).ker
    have each : ∀ᶠ i in I.𝒰, ∃ z : κ → W.Flag (X i), (∀ j, ‖z j‖ ≤ (ε⁻¹ + 1 + C) * C * √(I.U i) ^ 3 ∧
        ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid (X i)), IsChart q ∧ z j ∈ Set.range (W.chart q)) ∧
        ((∀ j, ∃ (T : System) (f : W.Hom T) (c : κ → R), GaussianFoundations.Flag.pair (f.flag (Y i)) (f.flag (z j)) - GaussianFoundations.Flag.pair (Y i) (z j) ≤ 3 * ε * I.U i ∧
          GaussianFoundations.Flag.pair (Z i) (W.quot (d i).ker) - GaussianFoundations.Flag.pair (f.flag (Z i)) (f.flag (W.quot (B i j c))) ≤ 2 * ε * I.U i) →
        GaussianFoundations.Flag.pair (Z i) (W.quot (d i).ker) + GaussianFoundations.Flag.pair (Z i) (W.whole (X i) (-1)) ≤ K * ε * I.U i) := by
      filter_upwards [onto, hY, sY, bound, (Real.tendsto_sqrt_atTop.comp I.tendsto).eventually_ge_atTop (η / ε)]
        with i onto ⟨_, _, near⟩ sY ⟨_, σ, len⟩ (big : _ ≤ √(I.U i))
      have U := I.U_pos i
      have sq := I.sq_sqrt i
      obtain ⟨A, hD, hm, form, card⟩ := exists_forms (ht i) rank onto (bij i)
      obtain ⟨z, ch, sz, main⟩ := A.main W.toSystem (Y i) (N := ⌈I.U i / ε⌉₊) (η := η) (by positivity) (by positivity) <| by
        rw [Real.sq_sqrt (Real.log_natCast_nonneg _), Real.exp_log (by have := Adic.one_lt (R := R); positivity)]
        exact_mod_cast card
      simp only [hD, hm, form, ← AddMonoidHom.ker_prod] at sz main
      refine ⟨z, fun j => ⟨(sz j).trans ?_, ch j⟩, fun h => ?_⟩
      · have := Nat.ceil_lt_add_one (div_pos U hε).le
        refine (mul_le_mul (b := (ε⁻¹ + 1 + C) * √(I.U i) ^ 2) ?_ σ (by positivity) (by positivity)).trans_eq (by ring)
        rw [sq]; linarith [I.one_le i, div_eq_inv_mul (I.U i) ε]
      have val : ε * √(I.U i) * (C * √(I.U i)) = ε * C * I.U i := by linear_combination ε * C * sq
      have a := abs_le.1 (pair_close near ((W.size_quot_le (d i).ker).trans σ))
      have b := (abs_le.1 (pair_close near ((whole i).trans σ))).2
      have c : ‖Y i‖ * η ≤ ε * C * I.U i :=
        (mul_le_mul sY ((div_le_iff₀' hε).1 big) (by positivity) (by positivity)).trans (by linarith)
      have e : ‖Y i‖ * ((n i + 1) * √(Real.log (Nat.card (X i)))) / ⌈I.U i / ε⌉₊ ≤ C ^ 3 * ε * I.U i := by
        have := Nat.le_ceil (I.U i / ε)
        have : (n i : ℝ) + 1 ≤ C * I.U i := by linarith
        calc _ ≤ C * √(I.U i) * (C * I.U i * (C * √(I.U i))) / (I.U i / ε) := by gcongr
          _ = _ := by field_simp; exact sq
      have := main ((5 + 2 * C) * ε * I.U i) fun j => by
        obtain ⟨T, f, c, x, y⟩ := h j
        have := (abs_le.1 (pair_close ((f.dist_flag_le _ _).trans near)
          ((f.size_flag _).trans_le ((W.size_quot_le (B i j c)).trans σ)))).2
        exact ⟨T, f, c, by dsimp only [B] at this y; linarith [a.1]⟩
      rw [mul_div_assoc] at this
      have hr : 0 ≤ r := Nat.cast_nonneg _
      rw [hK]
      linarith [mul_le_mul_of_nonneg_left c hr, mul_le_mul_of_nonneg_left e hr, a.2]
    obtain ⟨z, hz⟩ := Filter.skolem.1 each
    have place (j) : ∀ᶠ i in I.𝒰, ∃ (T : System) (f : W.Hom T) (c : κ → R),
        GaussianFoundations.Flag.pair (f.flag (Y i)) (f.flag (z i j)) - GaussianFoundations.Flag.pair (Y i) (z i j) ≤ 3 * ε * I.U i ∧
        GaussianFoundations.Flag.pair (Z i) (W.quot (d i).ker) - GaussianFoundations.Flag.pair (f.flag (Z i)) (f.flag (W.quot (B i j c))) ≤ 2 * ε * I.U i := by
      obtain ⟨ω, ⟨g, row, le⟩, rise⟩ := ((kills j).and_eventually (rise_le (M := Y) (z := fun i => z i j) hk (load j) hC hε
        ((hY.and sY).mono fun i h => ⟨h.1.1, h.1.2.1, h.2⟩) (hz.mono fun i h => h.1 j))).exists
      obtain ⟨c, spec, hc⟩ := (((W.fibre I ω Δ).pairing_spec state.normed
        (normed fun i => ((d i).prod ((Res.map (n i) (g i)).comp (p i))).ker) hε).and self_mem_nhdsWithin).exists
      have gen := (W.fibre I ω Δ).lim_le_pairing state.normed (normed fun i => (d i).ker)
      filter_upwards [row, spec, rise c hc, (state.normed.bounded_pair (normed fun i => (d i).ker)).tendsto.eventually_le_const
        (lt_add_of_pos_right _ hε)] with i ⟨a, row⟩ spec rise near
      refine ⟨_, _, a, rise, ?_⟩
      rw [← div_le_iff₀ (I.U_pos i), sub_div]
      have spec : -ε < GaussianFoundations.Flag.pair ((W.red (ω i) (c * Δ i)).flag (Z i)) ((W.red (ω i) (c * Δ i)).flag _) / _ - _ := (abs_lt.1 spec).1
      simp only [B, ← row]
      simp only [Fibre.rk] at le
      linarith
    filter_upwards [hz, eventually_all.2 place] with i h k
    rw [← add_div, div_le_iff₀ (I.U_pos i)]
    exact h.2 k

end ShtukaTheory.Chart
