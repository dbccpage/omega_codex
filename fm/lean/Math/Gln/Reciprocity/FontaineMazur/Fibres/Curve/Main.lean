import Gln.Reciprocity.FontaineMazur.Fibres.Curve.Jets
import Gln.Reciprocity.FontaineMazur.Fibres.Curve.Divisors

open Real Set Filter Topology

namespace FontaineMazurTheory.Fibres

theorem eventually_boundsPlateauConductor (C : ℝ) : ∀ᶠ C' : ℝ in atTop, ∀ {K : Type} [Fintype K] [Group K] [SheetGroup K]
    {Q : Cover.Form K} {γ θ Γ : ℝ}, HasConductor Q C γ → 2 ≤ γ → 0 < θ → C' * θ ≤ 1 → C' * (γ - log θ) ≤ Γ →
    BoundsPlateauConductor Q θ Γ := by
  obtain ⟨A, two_le, lip⟩ := exists_abs_plateauFunction_sub_le
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (2 * |C| * (2 + log A))]
    with C' eight large K _ _ _ Q γ θ Γ conductor two pos le hΓ
  have small : θ ≤ 1 / 8 := by nlinarith
  have logθ : log θ ≤ 0 := log_nonpos pos.le (by linarith)
  have logA : 0 ≤ log A := log_nonneg (by linarith)
  refine ⟨small, by nlinarith, fun {u r} hr x ne => ?_⟩
  have test := (isTest_plateauFunction pos u r).comp_add x.u
  have bound := conductor (A := A / θ ^ 2) test (fun v => ⟨plateauFunction_nonneg pos hr.1 u (v + x.u), plateauFunction_le_one ..⟩)
    (fun v hv => by_contra fun ne' => by
      have h₁ := abs_lt.1 (of_plateauFunction_ne_zero pos hr.1 ne)
      have h₂ := abs_lt.1 (of_plateauFunction_ne_zero pos hr.1 ne')
      have : r + θ ^ 2 ≤ 1 / 4 := by nlinarith [hr.2]
      cases le_abs.1 hv <;> linarith)
    (two_le.le.trans (le_div_self (by linarith) (by positivity) (by nlinarith)))
    fun v w => by simpa using lip θ pos u r (v + x.u) (w + x.u)
  have moved := Q.map_left (test_sheetIndicator₂ test 1) x 1
  have eq : Cover.left x (sheetIndicator₂ 1 fun v => plateauFunction θ u r (v + x.u)) = sheetIndicator₂ x.sheet (plateauFunction θ u r) := by
    ext y; by_cases e : x.sheet = y.sheet <;> simp [Cover.left, sheetIndicator₂, inv_mul_eq_one, e, Ne.symm]
  rw [eq, mul_one] at moved
  have : C * (γ + log (A / θ ^ 2)) ≤ Γ / 2 := by
    rw [log_div (by positivity) (by positivity), log_pow, Nat.cast_ofNat]
    calc _ ≤ |C| * ((2 + log A) * (γ - log θ)) := mul_le_mul (le_abs_self C) (by nlinarith) (by linarith) (abs_nonneg C)
      _ ≤ _ := by nlinarith
  rw [moved]
  nlinarith [x.frequency_pos₂]

theorem eventually_forall_mul_le_one {p : ℝ → Prop} (h : ∀ᶠ θ in 𝓝[>] 0, p θ) :
    ∀ᶠ C : ℝ in atTop, ∀ {θ}, 0 < θ → C * θ ≤ 1 → p θ := by
  obtain ⟨a, (pos : 0 < a), sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  filter_upwards [eventually_ge_atTop a⁻¹] with C hC θ hθ le
  exact sub ⟨hθ, (inv_mul_le_one₀ pos).1 (le.trans' (by gcongr))⟩

theorem hasJets_of_isCurve (C : ℝ) : ∃ C' : ℕ, ∀ {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] [SheetGroup K]
    {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law}
    {μ : Cover.FrobeniusLaw K} {U : Cover.Places P μ} {Q : Cover.Form K} {E : Bundle Λ} {S : (Pt K → ℝ) → E.Sub} {γ : ℝ},
    Cover.IsCurve U Q 1 S → (∀ p g, V p g = U.above p {g}) → HasConductor Q C γ → 2 ≤ γ → HasJets V E C' γ := by
  obtain ⟨c, posc, wide⟩ := exists_wide
  obtain ⟨C', eight, plateaux, divisors, large⟩ := ((eventually_ge_atTop 8).and (tendsto_natCast_atTop_atTop.eventually
    ((eventually_boundsPlateauConductor C).and ((eventually_forall_mul_le_one (eventually_exists_narrow.and wide)).and
      (eventually_ge_atTop c⁻¹))))).exists
  refine ⟨C', fun curve eq conductor two => ⟨fun {b θ Γ} hb pos le hΓ x => ?_, fun {b θ Γ} hb pos le hΓ x => ?_⟩⟩
  all_goals
    have B := plateaux conductor two pos le hΓ
    have h := scaled_of_isCurve curve eq hb
    have small := B.small
    have sq : θ ^ 2 ≤ θ := by nlinarith
  · obtain ⟨N, n, supp⟩ := (divisors pos le).1
    replace n : NearlyNull θ (exp x / θ ^ C') (translate x N) := (n.translate x).mono (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (exp_nonneg x) (by positivity) (pow_le_pow_of_le_one pos.le (by linarith) eight))
    refine ⟨h.jets n B, fun v hv => ?_⟩
    obtain ⟨u, ne, rfl⟩ := n.mem_cells.1 hv
    linarith [supp (u - x) ne, abs_sub_cellStart_le pos u, abs_sub_le (cellStart θ u) u x, abs_sub_comm (cellStart θ u) u]
  · obtain ⟨N, n, supp, low⟩ := (divisors pos le).2
    replace n := n.translate x
    refine ⟨h.jets n B, fun v hv => ?_, fun r hr => ?_⟩
    · obtain ⟨u, ne, rfl⟩ := n.mem_cells.1 hv
      grw [supp (u - x) ne, ← exp_add, exp_le_exp]
      linarith [lt_cellStart_add pos u]
    · have r0 : 0 < r := pos.trans_le hr.1
      calc r = c⁻¹ * (c * r) := by field_simp
        _ ≤ _ := mul_le_mul large (n.mul_le_sum_cells (x := x) posc (sq.trans hr.1) fun u hu =>
          low (u - x) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2, hr.2]⟩)) (by positivity) (by positivity)

end FontaineMazurTheory.Fibres
