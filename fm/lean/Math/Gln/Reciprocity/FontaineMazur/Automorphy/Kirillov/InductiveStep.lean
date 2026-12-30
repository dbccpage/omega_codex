import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.AdelicChain
import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.Disintegration
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Topology

noncomputable section

open NumberField Filter Topology MeasureTheory Set
open scoped Pointwise ENNReal

namespace FontaineMazurTheory.Automorphy.Kirillov

variable {K : Type} [Field K] [NumberField K] {n i m A M M' : ℕ} {ε : Adele K} {Γ : Subgroup (G K n)} {D : Set (G K n)}
  {l σ ν : Measure (G K n)} {F : G K n → ℂ} {C δ θ : ℝ}

theorem norm_le_of_means [IsProbabilityMeasure ν] (hM : 2 ≤ M) (hν : ∀ᵐ k ∂ν, k ∈ near K n M ∧ M * displacement k ≤ θ)
    (cont : Continuous F) (osc : HasOscillation M m C F) (small : ∀ x ∈ ball K n (2 ^ m), ‖∫ k, F (k * x) ∂ν‖ ≤ δ) :
    ‖F 1‖ ≤ (2 ^ m - 1) * δ + θ ^ m * C := by
  induction m generalizing F C δ with
  | zero => simpa using osc.norm_le 1
  | succ m ih =>
    have int (x) : Integrable (fun k => F (k * x)) ν :=
      .of_bound (cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable C (.of_forall fun _ => osc.norm_le _)
    have h1 : ‖∫ k, F (k * 1) - F 1 ∂ν‖ ≤ ((2 ^ m - 1) * (δ + δ) + θ ^ m * (θ * C)) * ν.real univ := by
      refine norm_integral_le_of_norm_le_const (hν.mono fun k hk => ?_)
      simpa only [one_mul, mul_one] using ih (F := fun g => F (g * k) - F g) (δ := δ + δ) (by fun_prop)
        ((osc.2 k hk.1).mono (mul_le_mul_of_nonneg_right hk.2 osc.nonneg)) fun x hx => by
          simp only [mul_assoc]
          rw [integral_sub (int _) (int _)]
          exact norm_sub_le_of_le (small _ (mul_mem_ball hx (near_subset_ball hM le_rfl hk.1)))
            (small _ (ball_pow_mono two_pos m.le_succ hx))
    rw [integral_sub (int 1) (integrable_const _), integral_const, probReal_univ, one_smul] at h1
    have h2 := norm_sub_le_of_le (small 1 (one_mem_ball (by positivity))) h1
    rw [sub_sub_cancel] at h2
    exact h2.trans_eq (by ring)

structure IsTest (M m : ℕ) (F : G K n → ℂ) : Prop where
  invariant : ∀ p ∈ unip K n, ∀ y, F (p * y) = F y
  osc : HasOscillation M m 1 F
  support : ∀ y, F y ≠ 0 → y ∈ tube (ball K n M)

theorem IsTest.eq_zero (hF : IsTest M m F) {x y : G K n} (hx : x ∈ ball K n M) (hy : y ∉ tube (ball K n (M ^ 2))) :
    F (y * x) = 0 :=
  of_not_not fun h => hy (mem_tube_of_mul (hF.support _ h) fun _ hz => sq M ▸ mul_mem_ball hz (inv_mem_ball hx))

theorem IsTest.norm_integral_le (hF : IsTest M m F) (hm : 0 < m) (hM : 2 ≤ M) (dvd : 2 * 2 ^ m ∣ M)
    [IsProbabilityMeasure ν] (hν : ∀ᵐ k ∂ν, k ∈ near K n (M ^ 2)) (vol : σ (tube (ball K n (M ^ 2))) ≤ A)
    (small : ∀ x ∈ ball K n M, ‖∫ k, ∫ p, F (p * k * x) ∂σ ∂ν‖ ≤ δ) :
    ‖∫ p, F p ∂σ‖ ≤ (2 ^ m - 1) * δ + A / M ^ m := by
  have pos : 0 < M := by omega
  have cont := hF.osc.continuous hm pos
  have : IsFiniteMeasure (σ.restrict (tube (ball K n (M ^ 2)))) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (by simp) vol)
  have eq {x} (hx : x ∈ ball K n M) : ∫ p in tube (ball K n (M ^ 2)), F (p * x) ∂σ = ∫ p, F (p * x) ∂σ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => hF.eq_zero hx
  have osc : HasOscillation M m A fun x => ∫ p in tube (ball K n (M ^ 2)), F (p * x) ∂σ :=
    (HasOscillation.integral (.of_forall hF.osc.left) (integrable_const _) fun x =>
      (cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable).mono
      (by simpa [Measure.real] using ENNReal.toReal_mono (by simp) vol)
  have sub : near K n (M ^ 2) ⊆ near K n M := near_anti (dvd_pow_self M two_ne_zero) (by positivity)
  have := norm_le_of_means (ν := ν) (θ := 1 / M) (δ := δ) hM (hν.mono fun k hk => ⟨sub hk, by
    have := hk.2; push_cast at this; rw [le_div_iff₀ (by positivity)]; linarith⟩) (osc.continuous hm pos) osc fun x hx =>
    le_of_eq_of_le (congrArg _ (integral_congr_ae (hν.mono fun k hk => by
      simpa only [mul_assoc] using eq (ball_mono dvd pos (mul_mem_ball (near_subset_ball hM le_rfl (sub hk)) hx)))))
      (small x (ball_mono (dvd_of_mul_left_dvd dvd) pos hx))
  rw [eq (one_mem_ball pos)] at this
  simpa [div_eq_inv_mul] using this

structure IsChainMeasure (D : Set (G K n)) (ε : Adele K) (i M A : ℕ) (l : Measure (G K n)) : Prop where
  haar : IsHaarOn (rowGroup n ε i) l
  upper : l.restrict D (tube (ball K n M)) ≤ A
  lower : 1 ≤ A * l.restrict D (tube (near K n M))

theorem IsChainMeasure.mono (h : IsChainMeasure D ε i M A l) (dvd : M' ∣ M) (pos : 0 < M) : IsChainMeasure D ε i M' A l :=
  ⟨h.haar, (measure_mono (tube_mono (ball_mono dvd pos))).trans h.upper,
    h.lower.trans (mul_le_mul' le_rfl (measure_mono (tube_mono (near_anti dvd pos))))⟩

theorem IsChainMeasure.exists_next {a : Fin n} (hl : IsChainMeasure D ε (a + 1) (M ^ 66) A l) (hD : IsDomain Γ D)
    (le : Γ ≤ unip K n) (hε : IsPart M ε) (hM : 3 ≤ M) (dvd : n ∣ M) {φ : (Fin n → Adele K) → ℝ} (meas : Measurable φ)
    (bound : ∀ x, φ x ∈ Icc 0 1) (support : ∀ x, φ x ≠ 0 → ∀ b, IsSmall (M ^ 6) (x b))
    (half : ∀ x, (∀ b, IsSmall (M ^ 66) (x b)) → 1 / 2 ≤ φ x) :
    ∃ l' ν : Measure (G K n), IsChainMeasure D ε a (M ^ 2) (2 * A) l' ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ k ∂ν, k ∈ near K n (M ^ 2)) ∧ ∀ f : G K n → ℂ, Measurable f → (∀ γ ∈ Γ, ∀ y, f (γ * y) = f y) →
        IntegrableOn f D l → ∫ y in D, φ (offset ε a y) * f y ∂l = ∫ k, ∫ p in D, f (p * k) ∂l' ∂ν := by
  have pos (c) : 0 < M ^ c := by positivity
  have two (c) : 2 ≤ M ^ (c + 1) := le_trans (by omega) (Nat.le_self_pow c.succ_ne_zero M)
  have anti {c d} (h : c ≤ d) : near K n (M ^ d) ⊆ near K n (M ^ c) := near_anti (pow_dvd_pow M h) (pos d)
  obtain ⟨l', ν, haar, prob, mem, vol, int⟩ := hl.haar.exists_fibre (Q := rowGroup n ε a) (φ := fun y => φ (offset ε a y))
    hD isClosed_rowGroup (le.trans rowGroup_one_le) (rowGroup_mono (Nat.le_succ _)) (near_mem_nhds (pos 5)) (isCompact_near (two 3))
    (mul_subset_iff.2 fun _ h _ h' => mul_mem_near h h' (pos 4) hM) (meas.comp continuous_offset.measurable)
    (fun _ => bound _) (fun q hq y hy => congrArg φ (offset_mul hq hy)) fun y hy h =>
      (hε.pow (c := 5) (by simp)).exists_mul_mem_near (two 4) hy fun b =>
        (support _ h b).mono (pow_succ' M 5 ▸ mul_dvd_mul_right dvd _) (pos 6)
  replace vol {s} (hs : IsCompact s) := vol _ (measurableSet_tube hs) fun γ hγ _ => unip_mul_mem_tube (le hγ)
  refine ⟨l', ν, ⟨haar, ?_, ?_⟩, prob, mem.mono fun _ h => anti (by norm_num) h, int⟩
  · calc _ = ∫⁻ _, l'.restrict D (tube (ball K n (M ^ 2))) ∂ν := by simp
      _ ≤ _ := lintegral_mono_ae <| mem.mono fun k hk => measure_mono (t := (· * k) ⁻¹' tube (ball K n (M ^ 66)))
        fun y hy => mul_mem_tube hy fun z hz => pow_add M 2 64 ▸ mul_mem_ball hz (near_subset_ball (two 3) (two 63) hk)
      _ = _ := (vol (isCompact_ball (pos 66))).symm
      _ ≤ _ := lintegral_mono fun y => ENNReal.ofReal_le_one.2 (bound _).2
      _ ≤ A := (setLIntegral_one _).trans_le hl.upper
      _ ≤ _ := Nat.cast_le.2 (by omega)
  rw [mul_comm 2, Nat.cast_mul, mul_assoc]
  refine hl.lower.trans (mul_le_mul' le_rfl ?_)
  calc _ ≤ ∫⁻ y in tube (near K n (M ^ 66)), 2 * .ofReal (φ (offset ε a y)) ∂l.restrict D := by
        rw [← setLIntegral_one]
        refine setLIntegral_mono_ae' (measurableSet_tube (isCompact_near (two 65))) (ae_restrict_of_ae (hl.haar.ae_mem.mono
          fun y hy h => ?_))
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ENNReal.one_le_ofReal]
        linarith [half _ (hε.isSmall_offset hy h)]
    _ ≤ 2 * ∫⁻ _, l'.restrict D (tube (near K n (M ^ 2))) ∂ν := by
        rw [lintegral_const_mul' _ _ (by simp), vol (isCompact_near (two 65))]
        exact mul_le_mul' le_rfl <| lintegral_mono_ae <| mem.mono fun k hk => measure_mono fun y hy =>
          mem_tube_of_mul hy fun z hz =>
            mul_mem_near (k := M) (anti (c := 3) (by norm_num) hz) (inv_mem_near (k := M) hk (pos 3) (by omega)) (pos 2) hM
    _ = _ := by simp

theorem eventually_step (hD : IsDomain Γ D) (le : Γ ≤ unip K n) (a : Fin n) (hm : 0 < m) : ∀ᶠ M : ℕ in divisible,
    ∀ ε A l, IsPart M ε → IsChainMeasure D ε (a + 1) (M ^ 66) A l → ∃ l', IsChainMeasure D ε a M (2 * A) l' ∧
      ∀ F δ, IsTest M m F → (∀ x ∈ ball K n M, ∀ u : Fin n → Adele K, (∀ b, IsBounded (M ^ 60) (u b)) →
        ‖∫ y in D, psi K (y.val a ⬝ᵥ front ε a u) * F (y * x) ∂l‖ ≤ δ) → ‖∫ y in D, F y ∂l'‖ ≤ M * (δ + A / M ^ m) := by
  filter_upwards [(tendsto_pow_divisible (c := 6) (by simp)).eventually (eventually_exists_peak K n), eventually_ge_nat 3,
    eventually_dvd a.pos, eventually_dvd (N₀ := 2 * 2 ^ m) (by positivity), eventually_ge (2 ^ m + 1),
    (tendsto_natCast_atTop_atTop.mono_left divisible_le_atTop).eventually
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).eventually_le_const one_pos)]
    with M ⟨φ, wave, bound, tail, half⟩ hM dn d2 big tiny ε A l hε hl
  have pos : 0 < M := by omega
  simp only [← pow_mul, Nat.reduceMul] at wave half
  have cφ : Continuous φ := Complex.continuous_re.comp (wave.continuous LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_cont)
  let S := {x : Fin n → Adele K | ∀ b, IsSmall (M ^ 6) (x b)}
  have meas : Measurable (S.indicator φ) := cφ.measurable.indicator <| by
    simp only [S, setOf_forall]; exact .iInter fun b => (isClosed_isSmall.preimage (continuous_apply b)).measurableSet
  have bound' (x) : S.indicator φ x ∈ Icc 0 1 := by by_cases h : x ∈ S <;> simp [h, bound x]
  obtain ⟨l', ν, hl', prob, mem, eq⟩ := hl.exists_next hD le hε hM dn meas bound' (fun x h => mem_of_indicator_ne_zero h)
    fun x h => (half x h).trans
      (indicator_of_mem (s := S) (fun b => (h b).mono (pow_dvd_pow M (by norm_num)) (by positivity)) φ).ge
  refine ⟨l', hl'.mono (dvd_pow_self M two_ne_zero) (by positivity), fun F δ hF small => ?_⟩
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (small 1 (one_mem_ball pos) 0 fun _ => .zero)
  refine (hF.norm_integral_le (δ := δ + A / M ^ m) hm (by omega) d2 mem hl'.upper fun x hx => ?_).trans ?_
  swap
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right big (by positivity))
    push_cast; rw [mul_div_assoc]; linarith
  have vol := (hl.mono (M' := M ^ 2) (pow_dvd_pow M (by norm_num)) (by positivity)).upper
  have fin := ne_top_of_le_ne_top (by simp) vol
  have cont : Continuous fun y => F (y * x) := (hF.osc.continuous hm pos).comp (by fun_prop)
  have int : IntegrableOn (fun y => F (y * x)) D l :=
    (Measure.integrableOn_of_bounded fin cont.aestronglyMeasurable
      (.of_forall fun _ => hF.osc.norm_le _)).integrable_of_forall_notMem_eq_zero fun _ => hF.eq_zero hx
  rw [← eq _ cont.measurable (fun γ hγ y => by rw [mul_assoc, hF.invariant γ (le hγ)]) int]
  obtain ⟨i1, main⟩ := wave.norm_integral_le (μ := l.restrict D) (x := offset ε a) (F := fun y => F (y * x)) (δ := δ)
    fun u hu => ⟨Integrable.bdd_mul int (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_cont.comp (continuous_offset.dotProduct continuous_const)).aestronglyMeasurable
      (.of_forall fun _ => (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm _).le), by
      simpa only [offset_dotProduct, sub_eq_neg_add, AddChar.map_add_eq_mul, mul_assoc, integral_const_mul, norm_mul,
        LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm, one_mul] using small x hx u hu⟩
  have i2 : Integrable (fun y => (S.indicator φ (offset ε a y) : ℝ) * F (y * x)) (l.restrict D) :=
    Integrable.bdd_mul (c := 1) int (meas.comp continuous_offset.measurable).complex_ofReal.aestronglyMeasurable
      (.of_forall fun y => (Complex.norm_of_nonneg (bound' _).1).trans_le (bound' _).2)
  refine (norm_le_insert _ _).trans (add_le_add main ?_)
  rw [← integral_sub i1 i2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tube (ball K n (M ^ 2)))
    fun y hy => by simp [hF.eq_zero hx hy], div_eq_inv_mul]
  refine (norm_setIntegral_le_of_norm_le_const_ae' fin.lt_top (ae_restrict_of_ae (hl.haar.ae_mem.mono fun y hy h => ?_))).trans
    (mul_le_mul_of_nonneg_left (by simpa [Measure.real] using ENNReal.toReal_mono (by simp) vol) (by positivity))
  by_cases hS : offset ε a y ∈ S
  · simp [hS]
  obtain ⟨b, hb⟩ := not_forall.1 hS
  have := tail _ b ((hε.isBounded_offset hy (by positivity) h b).mono
    (pow_succ' M 5 ▸ mul_dvd_mul (dvd_of_mul_right_dvd d2) (pow_dvd_pow M (by norm_num))) (by positivity)) hb
  grw [indicator_of_notMem hS, Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, hF.osc.norm_le, mul_one,
    Complex.norm_of_nonneg (bound _).1, this, ← Nat.le_self_pow (n := 6) (by simp) M]
  rwa [← one_div, le_div_iff₀' (by positivity)]

end FontaineMazurTheory.Automorphy.Kirillov
