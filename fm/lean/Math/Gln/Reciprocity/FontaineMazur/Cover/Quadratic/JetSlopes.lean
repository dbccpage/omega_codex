import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.Multiplication

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {E E' : Bundle Λ} {d d' u R C σ τ θ ε a : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {S' : (Pt K → ℝ) → E'.Sub} {A B D : Pt K → ℝ}

theorem Form.half_prod_add_self (Q : Form K) (hD : IsTest D) (hA : IsTest A) :
    Q.prod (D + A) (D + A) / 2 = Q.prod D D / 2 + (∫ x, Q D x * A x) + Q.prod A A / 2 := by
  have int : ∀ {A B}, IsTest A → IsTest B → Integrable fun x => Q A x * B x := fun hA hB => hB.integrable_mul (Q.continuous hA)
  simp only [Form.prod, Q.map_add hD hA, Pi.add_apply, add_mul, mul_add]
  rw [integral_add ((int hD hD).fun_add (int hA hD)) ((int hD hA).fun_add (int hA hA)), integral_add (int hD hD) (int hA hD),
    integral_add (int hD hA) (int hA hA), Q.symm hA hD]
  ring

theorem Form.thin_abs_prod_self_le (Q : Form K) (pos : 0 < ε) :
    ∀ᶠ Δ in thin K, IsTest Δ → ∀ x, |Q.prod (left x Δ) (left x Δ)| ≤ x.freq * (ε * deg Δ) := by
  refine eventually_thin.2 ⟨1, one_pos, fun χ _ hχ _ => ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (((continuous_mul_const |Q.prod χ χ|).tendsto' 0 0 (zero_mul _)).eventually_lt_const (mul_pos pos hχ))]
    with t (ht : 0 < t) (small : t * _ < _) test x
  have test' : IsTest χ := by simpa [ht.ne'] using test.smul t⁻¹
  have eq : Q.prod (left x (t • χ)) (left x (t • χ)) = x.freq * t * t * Q.prod χ χ := by
    rw [Form.prod, Form.prod, ← integral_mul_left_eq_self _ x, ← integral_const_mul]
    congr 1; ext y
    simp only [Q.map_left test, Q.map_smul test', left_apply, inv_mul_cancel_left, Pi.smul_apply, smul_eq_mul]
    ring
  rw [eq, abs_mul, abs_of_pos (by positivity), deg_smul]
  linear_combination x.freq * t * small.le

variable {Q : Form K}

theorem HasHeights.eventually_halfSquare_eq (h : HasHeights G V Q) (R : ℝ) : ∀ᶠ C in atTop, ∀ {E : Bundle Λ} {d}
    {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S → ∀ {u τ D}, IsSmall u R τ D → C * τ < d →
      halfSquare d S D = Q.prod D D / 2 := by
  obtain ⟨C₀, pos, h⟩ := h R
  filter_upwards [eventually_ge_atTop C₀] with C hC E d S hS u τ D hD lt
  have hτ := hD.normLE.nonneg
  obtain ⟨τ', a, b⟩ := exists_between ((lt_div_iff₀' pos).2 (by nlinarith : C₀ * τ < d))
  rw [halfSquare, mul_add, h hS (hτ.trans_lt a) (hD.mono le_rfl a.le) ((lt_div_iff₀' pos).1 b), sub_add_cancel]

theorem HasHeights.eventually_abs_sub_pairing_le (h : HasHeights G V Q) (R : ℝ) : ∀ᶠ C in atTop, ∀ {E : Bundle Λ} {d}
    {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S → ∀ {u τ D}, IsSmall u R τ D → C * τ < d → ∀ ε > 0,
      ∀ᶠ Δ in thin K, IsTest Δ → ∀ x : Pt K, |x.u - u| ≤ R → |probe d S D Δ x - Q D x| ≤ ε := by
  filter_upwards [h.eventually_halfSquare_eq (R + 1), eventually_gt_atTop 0] with C h pos E d S hS u τ D hD lt ε hε
  obtain ⟨τ', a, b⟩ := exists_between ((lt_div_iff₀' pos).2 lt)
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (exp (u + R))
  filter_upwards [hD.eventually_add_left a, Q.thin_abs_prod_self_le hη, thin_deg_pos,
    thin_abs_integral_sub_le (Q.continuous hD.toIsTest) (isCompact_near u R) (half_pos hε)] with Δ hΔ square dpos near test x hx
  have h₁ := square test x
  grw [show x.freq ≤ exp (u + R) from exp_le_exp.2 (by linarith [le_abs_self (x.u - u)]), ← mul_assoc, small.le] at h₁
  rw [probe, h hS (hΔ test x hx) ((lt_div_iff₀' pos).1 b), h hS (hD.mono (by linarith) le_rfl) lt,
    Q.half_prod_add_self hD.toIsTest (test.left x), div_sub' dpos.ne', abs_div, abs_of_pos dpos, div_le_iff₀ dpos]
  have h₂ := near x hx
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem HasHeights.exists_slopeTailLE (h : HasHeights G V Q) (bounded : HasBoundedSlopes G V) (R : ℝ) : ∃ C > 0,
    ∀ {u τ e θ a D}, IsSmall u R τ D → 3 * C * τ < e → 0 < θ → θ * (C * e * exp u) ≤ 1 →
    ∀ (i : ℕ) {E : Bundle Λ} {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V ((i + 1) * e) S →
    ∀ {σ A B}, σ < τ → IsSmall u R σ A → IsSmall u R σ B → A ≤ B → (∀ x, A x < B x → e * x.freq - Q D x ≤ a) →
      SlopeTailLE θ (S ((i + 1 : ℝ) • D + B)) (S ((i + 1 : ℝ) • D + A))
        (C * e * exp u + i * (a + 2 * θ * (C * e * exp u) ^ 2)) := by
  obtain ⟨C, ctl, shifts, half, probes⟩ := ((bounded.eventually_controls (R + 1)).and ((bounded.exists_shifts R).and
    ((h.eventually_halfSquare_eq R).and (h.eventually_abs_sub_pairing_le R)))).exists
  have pos := ctl.pos
  have ctl₀ := ctl.mono (R' := R) (by linarith)
  refine ⟨C, pos, fun {u τ e θ a D} hD small hθ hM i => ?_⟩
  have hCτ := mul_nonneg pos.le hD.normLE.nonneg
  have lt' : C * τ < e := by linarith
  have he : 0 < e := by linarith
  induction i with
  | zero =>
    intro E S hS σ A B lt hA hB le _
    simp only [Nat.cast_zero, zero_add, one_mul, one_smul, zero_mul, add_zero] at hS ⊢
    have fits : C * (τ + σ) < e := by nlinarith
    exact .of_slopesLE ((ctl₀.isControlled hS (hD.add hA) fits).jets (ctl₀.isControlled hS (hD.add hB) fits)
      hS.toIsPrecurve (by gcongr)).2.1 hθ
  | succ i ih =>
    intro E S hS σ A B lt hA hB le bound
    push_cast at hS ⊢
    have hN := hD.smul (by positivity : (0 : ℝ) ≤ i + 1)
    simp only [add_smul (i + 1 : ℝ) 1, one_smul, add_right_comm _ D]
    generalize (i + 1 : ℝ) • D = N at hN ih ⊢
    obtain ⟨σ', lt₁, lt₂⟩ := exists_between lt
    have room : C * ((i + 1) * τ + σ' + τ) < (i + 1) * e := by linear_combination (i : ℝ) * lt'.le + C * lt₂.le + small
    have fits₀ : C * ((i + 1) * τ + σ) < (i + 1) * e := by linear_combination room + C * lt₁.le + hCτ
    have fits : C * ((i + 1) * τ + σ + τ) < (i + 1 + 1) * e := by linarith
    obtain ⟨S', hS'⟩ := hS.exists_degree he
    obtain ⟨F, T, hT, mul⟩ := shifts (d₀ := (i + 1) * e) hS hS' (by positivity) (by ring)
    have hA' := hN.add hA
    have hB' := hN.add hB
    have hΨ := hB.sub hA le
    obtain ⟨-, fin, dim⟩ := (ctl₀.isControlled hS (hA'.add hD) fits).jets (ctl₀.isControlled hS (hB'.add hD) fits)
      hS.toIsPrecurve (by gcongr)
    rw [hA'.isBump.deg_add hD.isBump, hB'.isBump.deg_add hD.isBump, hN.isBump.deg_add hA.isBump, hN.isBump.deg_add hB.isBump] at dim
    set M := C * e * exp u
    have moments : ∀ᶠ Δ in thin K, IsTest Δ → ∀ x : Pt K, |x.u - u| ≤ R → A x < B x →
        SlopeMomentLE θ (S' (D + left x Δ)) (S' D) (a + θ * M ^ 2 + θ * M ^ 2) := by
      have slack : 0 < θ * M ^ 2 / 2 := by positivity
      obtain ⟨η, hη, small⟩ := exists_pos_mul_lt slack (e * exp (u + R))
      filter_upwards [ctl.eventually_jets hS' hD lt', probes hS' hD lt' _ slack, thin_deg_pos,
        tendsto_wt_div_deg_thin.eventually_lt_const (lt_add_of_pos_right 1 hη)] with Δ jets near dpos narrow test x hx mem
      obtain ⟨ge, le, e₁, e₂⟩ := jets test x hx
      refine .of_mean ge le hθ hM ?_
      rw [e₁, e₂]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linear_combination bound x mem + (abs_le.1 (near test x hx)).1 + e * x.freq * narrow.le + small.le +
        e * η * hΨ.livesNear.frequency_le_of_livesNear (sub_pos.2 mem).ne'
    refine ⟨fin.finLE, fun s => le_of_mul_le_mul_left (le_of_forall_pos_le_add fun ε hε => ?_) hS.pos⟩
    obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos hε) (deg (B - A))
    obtain ⟨v, mul⟩ := (mul hN hA hB hD le lt₁ (hA.normLE.nonneg.trans_lt lt) lt' room hθ
      (fun v L L' hL hL' ge mono le => ih (hT v) lt₂ hL hL' mono fun x hx => bound x (((ge x).trans_lt hx).trans_le (le x)))
      (a + θ * M ^ 2 + θ * M ^ 2) s _ (half_pos hε)).exists
    obtain ⟨Δ, ⟨test, -⟩, mul, moments, cont, near⟩ := (frequently_thin_isTestDivisor.and_eventually
      (mul.and (moments.and ((ctl.eventually_abs_probe_le hS' hD lt').and (probes hS' hD lt' η hη))))).exists
    specialize mul test (moments test)
    have cQ := Q.continuous hD.toIsTest
    have int := hΨ.livesNear.integral_mul_le_add (ε := η) hΨ.isBump (cont test).1 cQ.continuousOn
      fun x hx => by linarith [(abs_le.1 (near test x hx)).2]
    have split := integral_sub (hB'.integrable_mul cQ) (hA'.integrable_mul cQ)
    have e₁ := Q.half_prod_add_self hD.toIsTest hA'.toIsTest
    have e₂ := Q.half_prod_add_self hD.toIsTest hB'.toIsTest
    simp only [← mul_sub, Pi.add_apply, Pi.sub_apply, add_sub_add_left_eq_sub, add_comm D] at split int e₁ e₂
    rw [half hS (hA'.add hD) fits, half hS (hB'.add hD) fits, half (hT v) hA' fits₀, half (hT v) hB' fits₀,
      show M + i * (a + 2 * θ * M ^ 2) + (a + θ * M ^ 2 + θ * M ^ 2) = M + (i + 1) * (a + 2 * θ * M ^ 2) by ring] at mul
    rw [← mul_assoc, dim]
    linarith

theorem HasHeights.hasSlopes (h : HasHeights G V Q) (bounded : HasBoundedSlopes G V) : HasSlopes G V Q := fun R => by
  obtain ⟨C, pos, tails⟩ := h.exists_slopeTailLE bounded R
  refine ⟨6 * C, by positivity, fun {E d S} hS u τ a L D hτ hL hD lt bound => SlopeTailLE.slopesLE fun θ hθ => ?_⟩
  have near : ∀ᶠ q : ℝ in 𝓝 0, θ * (C * (q * d) * exp u) < 1 ∧
      C * (q * d) * exp u + (1 - q) * (a + 2 * θ * q * (C * d * exp u) ^ 2) < a + θ⁻¹ :=
    .and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))
  obtain ⟨n, h₁, h₂⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually near).exists
  have hq : (0 : ℝ) < 1 / (n + 1) := by positivity
  have one : (n + 1 : ℝ) * (1 / (n + 1)) = 1 := by field_simp
  generalize 1 / (n + 1 : ℝ) = q at h₁ h₂ hq one
  suffices ∀ k ≤ n, SlopeTailLE θ (S (L + ((k + 1 : ℕ) * q) • D)) (S (L + (k * q) • D)) (a + θ⁻¹) by
    simpa [one] using SlopeTailLE.of_antitone (A := fun k => S (L + (k * q) • D)) this
  intro k hk
  have mem : k * q ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by grw [hk]; linarith⟩
  have hD' := hD.smul_of_le_one mem.1 mem.2
  have := tails (e := q * d) (a := q * a) ((hL.add hD').smul hq.le) (by linear_combination q * lt) hθ h₁.le n
    (S := S) (by rwa [← mul_assoc, one, one_mul]) (by linear_combination q * hτ) (.zero (by positivity)) (hD.smul hq.le)
    (hD.smul hq.le).nonneg fun x hx => by
      rw [Q.map_smul (hL.add hD').toIsTest, Q.map_add hL.toIsTest hD'.toIsTest, Q.map_smul hD.toIsTest]
      linear_combination q * bound _ mem x (pos_of_mul_pos_right hx hq.le)
  rw [smul_smul, one, one_smul, add_zero] at this
  rw [Nat.cast_succ, add_one_mul, add_smul, ← add_assoc]
  exact this.mono hθ (by linear_combination h₂.le + (a + 2 * θ * q * (C * d * exp u) ^ 2) * one)

end FontaineMazurTheory.Cover
