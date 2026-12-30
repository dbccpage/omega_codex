import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Restriction.CrossingsAndSymmetries
import Gln.Motives.AbelianVarieties.Shtukas.Average.Flags
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Restrict
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Finset
open AbelianMotives (Z kappa logPrime QGroup)
open ShtukaTheory.Scaling (step tail prim Slot Indep gap_le_sum)

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p : Nat.Primes} {R : ℝ}

theorem dAt_mono {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : 𝒲.Place) {Δ Δ' : ℝ} (le : Δ ≤ Δ') (y z : 𝒲.Flag Ω) :
    SingleIndex.dAt ω Δ y z ≤ SingleIndex.dAt ω Δ' y z := by
  change dist₁ ((𝒲.red ω Δ).flag y) ((𝒲.red ω Δ).flag z) ≤ dist₁ ((𝒲.red ω Δ').flag y) ((𝒲.red ω Δ').flag z)
  simp only [System.Hom.flag_eq_map]
  exact Average.d1_le_d1 ((𝒲.red ω Δ').grade Ω) ((𝒲.red ω Δ).grade Ω) fun _ _ => 𝒲.antitone_meet ω _ _ le

theorem exists_stage {P : ∀ {N}, Stage X k p N → Prop} (h : AtLevels X k p P) : ∀ᶠ R : ℝ in atTop,
    ∀ {Ω : Type} {C : ℝ → X.Γ → 𝒲.Flag Ω} {ε H}, SingleIndex.Marks X R ε H C →
    ∃ (N : _) (S : Stage X k p N), S.HasLooms ∧ S.L.E ≤ R ^ 2 ∧ (∀ u, X.Simple N.toSubgroup (C u)) ∧ P S := by
  obtain ⟨c, h⟩ := h
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * c)] with R R1 Rc Ω C ε H m
  obtain ⟨N, s, le⟩ := m.simple
  obtain ⟨S, l, a, b⟩ := h ⟨⟨N, (s 0).isOpen⟩, (s 0).normal⟩ (s 0).unram
  exact ⟨_, S, l, a.trans (by change c * (1 + Real.log N.index) ≤ _; nlinarith [Real.log_natCast_nonneg N.index]), s, b⟩

theorem inv_small {c : ℝ} (h : 0 < c) : ∀ᶠ R : ℝ in atTop, R⁻¹ ≤ c := tendsto_inv_atTop_zero.eventually (ge_mem_nhds h)

theorem pow_small {a b c : ℕ} {x h s : ℝ} (R1 : 1 ≤ R) (hx : R ^ c ≤ x) (hh : (R ^ b)⁻¹ ≤ h) (s0 : 0 ≤ s) (le : a + b + 1 ≤ c) :
    s * R ^ a / x ≤ h * s * R⁻¹ :=
  calc _ ≤ s * R ^ a / R ^ (a + b + 1) := by gcongr; exact (pow_le_pow_right₀ R1 le).trans hx
    _ = (R ^ b)⁻¹ * s * R⁻¹ := by rw [pow_succ, pow_add]; field_simp
    _ ≤ _ := by gcongr

theorem exists_typical {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B₁ B₂ B₃ : Set α} {η : ℝ} {P : α → Prop} (h : 0 < η)
    (big : .ofReal η ≤ μ A) (h₁ : μ B₁ ≤ .ofReal (η / 4)) (h₂ : μ B₂ ≤ .ofReal (η / 4)) (h₃ : μ B₃ ≤ .ofReal (η / 4))
    (ae : ∀ᵐ x ∂μ, P x) : ∃ x ∈ A, x ∉ B₁ ∧ x ∉ B₂ ∧ x ∉ B₃ ∧ P x := by
  by_contra! n
  have := big.trans (measure_mono_ae (t := B₁ ∪ B₂ ∪ B₃) (ae.mono fun x p a => by
    have := n x a; change (x ∈ B₁ ∨ x ∈ B₂) ∨ x ∈ B₃; tauto))
  grw [measure_union_le, measure_union_le, h₁, h₂, h₃] at this
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] at this <;> linarith

theorem marks_mono {Ω : Type} {C : ℝ → X.Γ → 𝒲.Flag Ω} {ε ε' H : ℝ} (m : SingleIndex.Marks X R ε H C) (le : ε ≤ ε') :
    SingleIndex.Marks X R ε' H C := { m with close := fun u u' γ γ' σ a b => (m.close u u' γ γ' σ a b).trans le }

theorem inv_pow_le (R1 : 1 ≤ R) (n : ℕ) : (R ^ (n + 1))⁻¹ ≤ R⁻¹ := inv_anti₀ (by linarith) (le_self_pow₀ R1 (by omega))

variable (cells : HasCells X.G)
include cells

theorem periodic (sh : HorizontalSheaves X k) : ∀ᶠ K in atTop, ∀ (p) (c : 𝒲.Place → X.G), (AtLevels X k p fun S =>
    p ∈ S.Good ∧ ∀ᵐ x ∂S.law p, S.L.φ (S.g p x) = c (S.pl x) ∧ S.L.κ (S.g p x) = 𝒲.frob (S.pl x)) →
    SingleIndex.Periodic X K p c := by
  obtain ⟨K₁, sh⟩ := sh
  obtain ⟨K₂, grid⟩ := exists_grid X k cells K₁ 1
  filter_upwards [eventually_ge_atTop K₂] with K hK p c st η η0 U hU
  obtain ⟨ε, hε, large⟩ := exists_large X k p η0 hU
  have ε0 := hε.1
  obtain ⟨ε', pos, sh⟩ := sh p ε ⟨ε0, by linarith [hε.2]⟩
  refine ⟨ε', pos, ?_⟩
  filter_upwards [sh, grid p ε hε, exists_stage st, eventually_ge_atTop 5, inv_small (c := 1 / 4) (by simp)]
    with R sh grid st R5 R4 Ω _ _ C s marks s0 A hA big
  have R1 : 1 ≤ R := by linarith
  obtain ⟨N, S, looms, hE, simple, good, frob⟩ := st marks
  obtain ⟨M⟩ := looms Ω
  obtain ⟨Φ, B, sec⟩ := sh S M C hE marks simple
  obtain ⟨G, e, lo, -, -⟩ := grid S (Real.log s)
  obtain ⟨V, hV, near⟩ := large S s s0
  have h0 := G.h0
  have hΔ : 0 < G.h * Real.exp (Real.log s) := by positivity
  have thin := G.hP_le.trans G.a_le
  obtain ⟨x, mem, fill, -, -, cross, frob⟩ := exists_typical (B₂ := ∅) (B₃ := ∅) η0 (big.trans (law_preimage_pl S p hA).ge)
    (G.le_fill M sec.ht (by positivity)) (by simp) (by simp)
    ((G.cross_good M good ((inv_pow_le R1 _).trans R4) thin (by rw [e, pow_one]; gcongr) hΔ le_rfl).and frob)
  refine ⟨_, mem, fun j _ => ?_⟩
  have P := half_le p
  obtain ⟨z, m, h⟩ := G.agree M sec le_rfl (by positivity) (by dsimp only; positivity) (Set.subset_univ _) (cross j)
    (le_trans (by linarith) (not_not.1 fill _ le_rfl)) (G.poles_good M x good le_rfl thin hΔ) hV
  obtain ⟨ν, hν, eq, γ, hγ, l⟩ := near z m
  have := (h γ ((c (S.pl x), 𝒲.frob (S.pl x)) ^ j) l
    ⟨by simp [frob.1], by simp [frob.2]⟩).trans (min_le_left ..)
  simp only [Real.exp_add, Real.exp_nat_mul, logPrime_eq, Real.exp_log (Nat.cast_pos.2 p.2.pos), eq] at this
  rw [mul_comm (ν * s), ← mul_assoc, Real.exp_log s0] at this
  refine ⟨ν, hν, γ, hγ, (dAt_mono _ ?_ ..).trans this⟩
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (by gcongr) lo) s0.le

theorem locality (sh : GraphSheaves X k) :
    ∀ᶠ K in atTop, ∀ p, (AtLevels X k p fun S => p ∈ S.Good) → SingleIndex.Local X K p := by
  obtain ⟨K₁, sh⟩ := sh
  obtain ⟨K₂, grid⟩ := exists_grid X k cells K₁ 1
  filter_upwards [eventually_gt_atTop (K₁ + K₂)] with K hK p st η η0 U hU
  obtain ⟨ε, hε, large⟩ := exists_large X k p η0 hU
  have ε0 := hε.1
  obtain ⟨ε', pos, sh⟩ := sh p ε ⟨ε0, by linarith [hε.2]⟩
  refine ⟨ε', pos, fun κ κ0 => ?_⟩
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, δ ≤ ε * κ / 8 ∧ δ ≤ 1 / 2 := ⟨min _ _, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨δ * ε', by positivity, ?_⟩
  filter_upwards [sh, grid p ε hε, exists_stage st, eventually_ge_atTop 1, inv_small δ0, inv_small (c := ε / 4) (by positivity),
    eventually_ge_atTop (logPrime p)] with R sh grid st R1 Rδ Rε Rp Ω _ _ C x s Δ marks hx s0 hΔ A hA big
  have Rx := (le_self_pow₀ R1 (by omega)).trans hx.1
  have x0 : 0 < x := by linarith
  have Δ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ.1
  obtain ⟨N, S, looms, hE, simple, good⟩ := st marks
  obtain ⟨M⟩ := looms Ω
  obtain ⟨Φ, B, B', sec, sec', sym⟩ := sh S M C x s _ hE (marks_mono marks (by nlinarith)) simple (by positivity) ⟨Rx, hx.2⟩ s0
  obtain ⟨G, -, lo, -, -⟩ := grid S (Real.log s)
  obtain ⟨V, hV, near⟩ := large S s s0
  have h0 := G.h0
  have small : δ * ε' * Δ / ε' + s * R ^ K₁ / x ≤ 2 * δ * Δ := by
    have a : δ * ε' * Δ / ε' = δ * Δ := by field_simp
    have b : s * R ^ K₁ / x ≤ δ * Δ :=
      calc _ = R⁻¹ * (s * R ^ (K₁ + 1) / x) := by rw [pow_succ]; field_simp
        _ ≤ _ := by gcongr; exact le_trans (by gcongr; omega) hΔ.1
    linarith
  have deep : Δ ≤ ε * G.h / 4 * Real.exp (Real.log s) := by
    have := pow_small (a := 0) R1 (le_refl (R ^ K)) lo s0.le (by omega)
    rw [pow_zero, mul_one] at this
    rw [Real.exp_log s0]
    nlinarith [hΔ.2, mul_pos h0 s0]
  have le : _ ≤ Δ * ε * (κ / 4) := small.trans (by nlinarith)
  obtain ⟨e, me, int, sym⟩ := sym Δ Δ0
  obtain ⟨e₁, m₁, i₁, l₁⟩ := G.exists_loss M Δ0 B
  obtain ⟨e₂, m₂, i₂, l₂⟩ := G.exists_loss M Δ0 B'
  obtain ⟨y, mem, a, b, c, -⟩ := exists_typical κ0 (big.trans (law_preimage_pl S p hA).ge)
    (markov (me.const_mul Δ) (by positivity) int le) (markov (m₁.const_mul Δ) (by positivity) (i₁.trans sec.ht) le)
    (markov (m₂.const_mul Δ) (by positivity) (i₂.trans sec'.ht) le) (eventually_true _)
  simp only [Set.mem_ofPred_eq, not_lt, mul_le_mul_iff_right₀ Δ0] at a b c
  refine ⟨_, mem, fun γ fixed => ?_⟩
  obtain ⟨g, hg, fix, right, keep⟩ := M.sym γ
  obtain ⟨z, m, h⟩ := G.fixed M (x := y) sec sec' (by positivity) (small.trans (le_trans (by nlinarith) deep))
    (fun t h => ⟨h.1, by linarith [h.2, Rp, le_self_pow₀ R1 three_ne_zero]⟩) good Δ0 (deep.trans (by gcongr; norm_num))
    (by linarith [l₁ y]) (by linarith [l₂ y]) hg fix right (keep _ y Δ) (by linarith [sym y γ g hg fix right (keep _ y Δ) fixed]) hV
  obtain ⟨ν, hν, eq, γ, hγ, l⟩ := near z m
  exact ⟨ν, hν, γ, hγ, by simpa [eq, s0.ne'] using (h γ l).trans (min_le_left ..)⟩

theorem wild (sh : GraphSheaves X k) : ∀ᶠ K in atTop, ∀ p, ∀ ε₀ > 0, (∀ j : ℕ, 1 ≤ j → ∃ δ > (0 : ℝ),
    AtLevels X k p fun S => ∀ r ∈ Set.Ioc 0 δ, ∀ h ∈ Set.Ioc 0 δ,
    ENNReal.ofReal δ ≤ S.law p {x | ∃ c, ε₀ ≤ dist (S.L.φ c) 1 ∧ S.L.κ c = ↑(𝒲.frob (S.pl x) ^ j) ∧
      S.Meets x ⟨j * logPrime p, c⟩ r h (δ * (r / S.L.E) ^ k * h)}) → SingleIndex.Wild X K p := by
  obtain ⟨K₁, sh⟩ := sh
  obtain ⟨K₂, grid⟩ := exists_grid X k cells K₁ ((K₁ + 3) * k + (K₁ + 6) * k + 3)
  filter_upwards [eventually_gt_atTop (K₁ + K₂)] with K hK p ε₀ pos st
  refine ⟨ε₀, pos, fun j j1 η η0 U hU => ?_⟩
  obtain ⟨δ, δ0, st⟩ := st j j1
  obtain ⟨ε, hε, large⟩ := exists_large X k p η0 hU
  have ε0 := hε.1
  have P := half_le p
  obtain ⟨ε', pos, sh⟩ := sh p ε ⟨ε0, by linarith [hε.2]⟩
  refine ⟨min ε' (δ / 4), by positivity, ?_⟩
  filter_upwards [sh, grid p ε hε, exists_stage st, eventually_ge_atTop 1000, eventually_ge_atTop (p.val : ℝ),
    eventually_ge_atTop (j * logPrime p + logPrime p), inv_small δ0, inv_small (c := ε / 4) (by positivity),
    inv_small (c := ε * ε * δ / 8) (by positivity), inv_small (c := ε / (logPrime p + 2)) (by positivity)]
    with R sh grid st R5 Rp Rj Rδ Rε R8 RP Ω _ _ C x s marks hx hs A hA big
  have R1 : 1 ≤ R := by linarith
  have s0 : 0 < s := by linarith [hs.1]
  have Rx := (le_self_pow₀ R1 (by omega)).trans hx.1
  have x0 : 0 < x := by linarith
  obtain ⟨N, S, looms, hE, simple, meets⟩ := st marks
  have E0 := S.L.two_le
  obtain ⟨M⟩ := looms Ω
  obtain ⟨Φ, B, -, sec, -, -⟩ := sh S M C x s _ hE (marks_mono marks (min_le_left ..)) simple le_rfl ⟨Rx, hx.2⟩ s0
  rw [zero_div, zero_add] at sec
  obtain ⟨G, e₂, lo, hi, dj⟩ := grid S (Real.log s)
  obtain ⟨V, hV, near⟩ := large S s s0
  have h0 := G.h0
  have h₂0 := h0.trans_le G.h_le
  replace hi := hi.trans (inv_pow_le R1 1)
  have hR := G.h_le.trans hi
  have small := pow_small (a := K₁) R1 hx.1 lo s0.le (by omega)
  replace meets := meets (R ^ (K₁ + 1))⁻¹ ⟨by positivity, (inv_pow_le R1 _).trans Rδ⟩ G.h₂ ⟨h₂0, hi.trans Rδ⟩
  set Δ := δ * ((R ^ (K₁ + 1))⁻¹ / S.L.E) ^ k * G.h₂
  have deep : (R ^ (K₁ + 6)) ^ k * R * R * G.h ≤ Δ :=
    calc _ = R⁻¹ * ((R ^ (K₁ + 1))⁻¹ / R ^ 2) ^ k * G.h₂ := by
          rw [e₂, show (R ^ (K₁ + 1))⁻¹ / R ^ 2 = (R ^ (K₁ + 3))⁻¹ by ring, 
            show R ^ ((K₁ + 3) * k + (K₁ + 6) * k + 3) = (R ^ (K₁ + 3)) ^ k * (R ^ (K₁ + 6)) ^ k * R ^ 3 by ring, inv_pow]
          field_simp
      _ ≤ _ := by dsimp only [Δ]; gcongr
  clear_value Δ
  have Δ0 : 0 < Δ := lt_of_lt_of_le (by positivity) deep
  have hsΔ : G.h * s ≤ Δ :=
    calc _ = 1 * 1 * s * G.h := by ring
      _ ≤ _ := le_trans (by gcongr; exacts [one_le_pow₀ (one_le_pow₀ R1), hs.2]) deep
  have hΔ := (le_mul_of_one_le_right h0.le hs.1).trans hsΔ
  choose! e me int ae using fun t (ht : t ∈ range G.m) => M.poles (s := univ) (U := G.A) (h := G.h) (w := G.w (t + 1))
    (fun i _ => G.over_cell i) (fun i _ z hz y hy => ((mem_thick S).1 (G.small i y hy hz)).2.2) (fun i _ j _ => dj i j)
    ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ R1)⟩ ⟨h0, hR.trans (inv_le_one_of_one_le₀ R1)⟩
    (Set.Icc_subset_Icc_left ((le_div_iff₀ (by positivity)).1 (hR.trans RP)) (G.w_mem (mem_range.1 ht)))
  have poles := markov (b := Δ * ε) (δ := δ / 4) (Finset.measurable_sum _ me) (by positivity)
    ((lintegral_sum_le _ _ me).trans ((sum_le_card_nsmul _ _ _ int).trans ENNReal.ofReal_nsmul.ge)) <|
    calc _ = G.m * G.h * (s * G.h * (p * S.L.E * R ^ (K₁ + 3)) ^ k) := by
          rw [card_range, nsmul_eq_mul, Real.exp_log s0, div_inv_eq_mul]; ring
      _ ≤ 2 * (R * G.h * (R * R ^ 2 * R ^ (K₁ + 3)) ^ k) := by gcongr; exacts [G.mh, hs.2]
      _ = 2 * ((R ^ (K₁ + 6)) ^ k * R * R * G.h) * R⁻¹ := by
          rw [show R * R ^ 2 * R ^ (K₁ + 3) = R ^ (K₁ + 6) by ring]; field_simp
      _ ≤ 2 * Δ * (ε * 1 * δ / 8) := by gcongr; exact R8.trans (by gcongr; linarith [hε.2])
      _ = _ := by ring
  obtain ⟨y, ⟨c, far, col, meet⟩, mem, fill, pole, ae⟩ := exists_typical δ0 meets
    ((law_preimage_pl S p hA.compl).trans_le (big.trans (ENNReal.ofReal_le_ofReal (min_le_right ..))))
    (G.le_fill M sec.ht (small.trans (by rw [Real.exp_log s0]; linarith only [mul_le_mul_of_nonneg_left R8 (mul_pos h0 s0).le])))
    poles ((eventually_all_finset _).2 ae)
  have rr : (R ^ (K₁ + 2))⁻¹ ≤ (R ^ (K₁ + 1))⁻¹ / 1000 := by rw [pow_succ _ (K₁ + 1), mul_inv, div_eq_mul_inv]; gcongr
  obtain ⟨z, m, h⟩ := G.agree M (x := y) (Δ := Δ) (θ := ⟨j * logPrime p, c⟩) sec (by positivity)
    (small.trans (by rw [Real.exp_log s0]; linarith only [mul_le_mul_of_nonneg_left Rε (mul_pos h0 s0).le]))
    (by dsimp only; positivity) (Set.Icc_subset_Icc_right (by linarith only [Rj, le_self_pow₀ R1 three_ne_zero]))
    (fun z hz w hw => ((M.sp y Δ).mono (Grid.kf_thick M h₂0.le le_rfl (by gcongr; omega) _ w)).trans <|
      (M.meets y meet h₂0.le z ((Real.log_nonneg hs.1).trans hz.1) w (Set.Icc_subset_Icc_left
        (by linarith only [(le_div_iff₀ (by positivity)).1 (hi.trans RP), h₂0]) hw) _ ⟨h0, hΔ⟩).trans
      ((M.sp y Δ).mono (Grid.kf_thick M h0.le le_rfl rr z w)))
    (le_trans (by linarith only [ε0]) (not_not.1 fill Δ (by rwa [Real.exp_log s0])))
    (le_of_mul_le_mul_left (by
      simpa only [mul_sum, Grid.poles, mem_univ, Set.iUnion_true] using (sum_le_sum fun t ht => ae t ht Δ Δ0).trans (not_lt.1 pole)) Δ0) hV
  obtain ⟨ν, hν, eq, γ, hγ, l⟩ := near z m
  have := (h γ (S.L.φ c, 𝒲.frob (S.pl y) ^ j) l ⟨rfl, col⟩).trans (min_le_left ..)
  simp only [Real.exp_add, Real.exp_nat_mul, logPrime_eq, Real.exp_log (Nat.cast_pos.2 p.2.pos), eq] at this
  rw [mul_comm (ν * s), ← mul_assoc, mul_div_cancel_right₀ _ s0.ne', mul_div_cancel_right₀ _ s0.ne'] at this
  refine ⟨_, not_not.1 mem, _, far, ν, hν, γ, hγ, (dAt_mono _ (le_trans ?_ (lo.trans hΔ)) ..).trans this⟩
  rw [one_div]
  gcongr
  omega

theorem graphs (sh : GraphSheaves X k) {P : ∀ {N}, Stage X k p N → Prop} (st : AtLevels X k p P) :
    ∀ᶠ K in atTop, SingleIndex.Graphs X K := by
  obtain ⟨K₁, sh⟩ := sh
  obtain ⟨K₂, grid⟩ := exists_grid X k cells K₁ 1
  filter_upwards [eventually_gt_atTop (K₁ + K₂ + k)] with K hK η η0 U hU
  obtain ⟨ε, hε, large⟩ := exists_large X k p η0 hU
  have ε0 := hε.1
  obtain ⟨ε', pos, sh⟩ := sh p ε ⟨ε0, by linarith [hε.2]⟩
  refine ⟨ε', pos, ?_⟩
  filter_upwards [sh, grid p ε hε, exists_stage st, eventually_ge_atTop 5, eventually_ge_atTop (p.val : ℝ),
    eventually_ge_atTop (X.q₀ : ℝ), inv_small (c := ε / 4) (by positivity), inv_small (c := ε * ε / 8) (by positivity),
    inv_small (c := ε * η / 16) (by positivity)]
    with R sh grid st R5 Rp Rq Rε R8 Rη Ω _ _ C x x' s j marks hx hx' s0 _ jR A hA big
  have R1 : 1 ≤ R := by linarith
  have Rx := (le_self_pow₀ R1 (by omega)).trans hx.1
  have Rx' := (le_self_pow₀ R1 (by omega)).trans hx'.1
  have x0 : 0 < x := by linarith
  have x0' : 0 < x' := by linarith
  obtain ⟨N, S, looms, hE, simple, -⟩ := st marks
  have E0 := S.L.two_le
  obtain ⟨M⟩ := looms Ω
  obtain ⟨Φ, B, -, sec, -, -⟩ := sh S M C x s _ hE marks simple le_rfl ⟨Rx, hx.2⟩ s0
  rw [zero_div, zero_add] at sec
  obtain ⟨G, e₂, lo, hi, -⟩ := grid S (Real.log s)
  obtain ⟨V, hV, near⟩ := large S s s0
  have h0 := G.h0
  have Δ0 := mul_pos h0 s0
  have es := Real.exp_log s0
  have small := pow_small (a := K₁) R1 hx.1 lo s0.le (by omega)
  replace hi := G.h_le.trans hi
  obtain ⟨y, -, fill, -⟩ := exists_typical (A := Set.univ) (B₂ := ∅) (B₃ := ∅) one_pos (by simp)
    (G.le_fill M sec.ht (small.trans (by rw [es]; linarith only [mul_le_mul_of_nonneg_left R8 Δ0.le])))
    (by simp) (by simp) (eventually_true _)
  replace fill := (not_not.1 fill _ le_rfl).trans (sum_le_sum fun t _ => exc_sp_le M y ..)
  let e {q} (y : S.Pl q) := ∑ t ∈ range G.m, G.h * s * loss M (G.h * s) (B ⊓ M.fil (G.w (t + 1))) (G.whole M t) y
  have me (q) : Measurable (@e q) := Finset.measurable_sum _ fun _ _ => (measurable_loss ..).const_mul _
  let T : Finset Nat.Primes := (Galois.window ∅ x').subtype Nat.Prime
  have int : ∑ q ∈ T, ∫⁻ y, .ofReal (e y) ∂S.law q ≤ .ofReal (4 * s * R ^ (3 * k)) := by
    refine (sum_le_sum fun q _ => lintegral_sum_le (S.law q) (range G.m) fun t _ =>
      (measurable_loss M (G.h * s) (B ⊓ M.fil (G.w (t + 1))) (G.whole M t)).const_mul (G.h * s)).trans ?_
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (.ofReal (G.h * s * R ^ (3 * k) + s * G.h * R ^ (3 * k))) fun t ht =>
      (le_add_self.trans (M.det T _ _ Δ0)).trans ?_).trans ?_
    · rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add (le_trans (by simpa [M.ht_fil] using M.det ∅ B (M.fil (G.w (t + 1))) Δ0) (sec.ht.trans ?_))
        ((M.height ⟨h0, hi.trans (inv_le_one_of_one_le₀ (one_le_pow₀ R1))⟩
          (Set.Icc_subset_Icc_left (G.hP_le.trans G.a_le) (G.w_mem (mem_range.1 ht)))).trans ?_)
      · exact ENNReal.ofReal_le_ofReal (small.trans (by gcongr; exact (inv_le_one_of_one_le₀ R1).trans (one_le_pow₀ R1)))
      · rw [es, pow_mul, pow_succ' R 2]; gcongr
    · rw [← ENNReal.ofReal_nsmul, card_range, nsmul_eq_mul]
      exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right G.mh (by positivity : 0 ≤ s * R ^ (3 * k))])
  by_contra! bad
  have each (q) (hq : q ∈ T) : .ofReal (G.h * s * ε) * (.ofReal (Real.log q.val / q.val) * 𝒲.above q A) ≤
      .ofReal (2 * R / x') * ∫⁻ y, .ofReal (e y) ∂S.law q := by
    obtain ⟨-, -, l, u⟩ := Galois.mem_window.1 (mem_subtype.1 hq)
    have Q := half_le q
    have log : logPrime q ≤ 2 * R := (Real.log_le_iff_le_exp (by linarith)).2 <| u.trans <| by
      grw [hx'.2, ← Real.exp_add]; gcongr; linarith
    have pq : logPrime p ≤ logPrime q := Real.log_le_log (Nat.cast_pos.2 p.2.pos) (by linarith)
    have q₀ : X.q₀ ≤ q.val := mod_cast Rq.trans (Rx'.trans l)
    have thin : G.h * logPrime q ≤ ε :=
      calc _ ≤ (R ^ 2)⁻¹ * (2 * R) := by gcongr
        _ = 2 * R⁻¹ := by field_simp
        _ ≤ ε := by linarith only [Rε, ε0]
    rw [mul_left_comm, ← law_preimage_pl S q hA]
    refine mul_le_mul' (by gcongr; exact log) (le_trans (mul_le_mul' le_rfl (measure_mono_ae ?_))
      (mul_meas_ge_le_lintegral (me q).ennreal_ofReal (.ofReal (G.h * s * ε))))
    filter_upwards [G.cross_good M (S.good q q₀) ((inv_pow_le R1 _).trans (by linarith only [Rε, hε.2])) thin
      (by rw [e₂, pow_one]; gcongr) Δ0 (by rw [es]), S.frob q q₀] with y cross frob mem
    refine ENNReal.ofReal_le_ofReal (not_lt.1 fun lt => ?_)
    simp only [e, ← mul_sum, mul_lt_mul_iff_right₀ Δ0] at lt
    obtain ⟨z, m, h⟩ := G.agree M sec (by positivity)
      (small.trans (by rw [es]; linarith only [mul_le_mul_of_nonneg_left Rε Δ0.le])) (by dsimp only; positivity)
      (Set.Icc_subset_Icc_right (by
        have : j * logPrime q ≤ R * (2 * R) := by gcongr
        dsimp only
        nlinarith only [this, pq, log, R5, mul_le_mul_of_nonneg_right R5 (sq_nonneg R)])) (cross j)
      (by simp only [Grid.fill, exc_sp_eq_sub, sum_sub_distrib]; linarith only [lt, fill])
      (G.poles_good M y (S.good q q₀) pq thin Δ0) hV
    obtain ⟨ν, hν, eq, γ, hγ, l⟩ := near z m
    have := (h γ (X.lab (S.pl y) ^ j) l ⟨by simp [frob.1, Colours.lab],
      by simp [frob.2, Colours.lab]⟩).trans (min_le_left ..)
    simp only [Real.exp_add, Real.exp_nat_mul, logPrime_eq, Real.exp_log (Nat.cast_pos.2 q.2.pos), eq] at this
    rw [mul_comm (ν * s), ← mul_assoc, mul_div_cancel_right₀ _ s0.ne', mul_div_cancel_right₀ _ s0.ne'] at this
    refine (bad _ mem ν hν γ hγ).not_ge ?_
    rw [char_stagePlace, div_eq_inv_mul]
    exact (dAt_mono _ (mul_le_mul_of_nonneg_right (le_trans (by gcongr; omega) lo) s0.le) ..).trans this
  have total := sum_le_sum each
  rw [← mul_sum, ← mul_sum] at total
  rw [windowLaw_eq x' hA, ← sum_subtype_of_mem _ fun q h => (Galois.mem_window.1 h).1] at big
  replace total := (mul_le_mul' le_rfl big).trans (total.trans (mul_le_mul' le_rfl int))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    show 2 * R / x' * (4 * s * R ^ (3 * k)) = 8 * (s * R ^ (3 * k + 1) / x') by ring] at total
  linarith only [total, pow_small (a := 3 * k + 1) R1 hx'.1 lo s0.le (by omega), mul_le_mul_of_nonneg_left Rη Δ0.le,
    (by positivity : 0 < G.h * s * ε * η)]

theorem holds (I : GraphSheaves X k) (II : HorizontalSheaves X k) (st : HasStages X k) : ∃ K, SingleIndex.Holds X K := by
  obtain ⟨q, le, prime⟩ := Nat.exists_infinite_primes X.q₀
  have g : ∀ᶠ K in atTop, SingleIndex.Graphs X K := by
    obtain ⟨_, -, h⟩ | ⟨_, -, h⟩ := st ⟨q, prime⟩ fun h => (X.lt q h).not_ge le
    exacts [graphs cells I h, graphs cells I (h 1 le_rfl).choose_spec.2]
  obtain ⟨K, g, a, b, c⟩ := (g.and ((periodic cells II).and ((locality cells I).and (wild cells I)))).exists
  refine ⟨K, g, fun {p} prime n => ?_⟩
  obtain ⟨f, m, h⟩ | ⟨ε, pos, h⟩ := st ⟨p, prime⟩ n
  · exact .inr ⟨b ⟨p, prime⟩ (h.imp fun _ h N u => (h N u).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩), f, m, a ⟨p, prime⟩ f h⟩
  · exact .inl (c ⟨p, prime⟩ ε pos h)

end ShtukaTheory.Positive.Cover.Restrict
