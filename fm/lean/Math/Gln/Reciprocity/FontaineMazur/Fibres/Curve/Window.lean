import Gln.Reciprocity.FontaineMazur.Fibres.Curve.Main
import Gln.Reciprocity.FontaineMazur.Fibres.Curve.NearlyNullDivisor
import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Window
import Gln.Reciprocity.FontaineMazur.WeilPairing.StepFunctions

noncomputable section

open MeasureTheory Real Set Filter MetricLattice

namespace FontaineMazurTheory.Fibres

open Cover Bundle

def cellRow (ρ x : ℝ) (n : ℕ) : ℝ → ℝ := Weil.block (x - ρ / 2) (x + n * ρ - ρ / 2)

theorem cellRow_apply (ρ x : ℝ) (n : ℕ) (u : ℝ) :
    cellRow ρ x n u = if x - ρ / 2 < u ∧ u ≤ x + n * ρ - ρ / 2 then 1 else 0 := by
  simp only [cellRow, Weil.block, indicator_apply, mem_Ioc, Pi.one_apply]

theorem cellRow_nonneg (ρ x : ℝ) (n : ℕ) : 0 ≤ cellRow ρ x n := indicator_nonneg fun _ _ => zero_le_one

theorem regular_cellRow (ρ x : ℝ) (n : ℕ) : Weil.Regular (cellRow ρ x n) := Weil.Regular.block ..

theorem exists_cell_of_row {ρ x u : ℝ} {n : ℕ} (h : x - ρ / 2 < u) (h' : u ≤ x + n * ρ - ρ / 2) :
    ∃ k < n, |u - (x + k * ρ)| ≤ ρ / 2 := by
  induction n with
  | zero => push_cast at h'; linarith
  | succ n ih =>
    obtain le | lt := le_or_gt u (x + n * ρ - ρ / 2)
    · exact (ih le).imp fun k hk => ⟨hk.1.trans n.lt_succ_self, hk.2⟩
    · push_cast at h'; exact ⟨n, n.lt_succ_self, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem sum_le_wt_cellRow {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) (n : ℕ) :
    ρ * ∑ k ∈ Finset.range n, exp (x + k * ρ) ≤ Weil.wt (cellRow ρ x n) := by
  rw [cellRow, Weil.wt_block (by linarith [mul_nonneg n.cast_nonneg hρ])]
  induction n with
  | zero => simp
  | succ n ih =>
    have := mul_le_mul_of_nonneg_left (self_le_sinh_iff.2 (by positivity : 0 ≤ ρ / 2)) (exp_nonneg (x + n * ρ))
    rw [sinh_eq] at this
    rw [sub_eq_add_neg (x + n * ρ), exp_add (x + n * ρ)] at ih
    rw [Finset.sum_range_succ, show x + (n + 1 : ℕ) * ρ - ρ / 2 = x + n * ρ + ρ / 2 by push_cast; ring, exp_add (x + n * ρ)]
    linarith

section

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] [SheetGroup K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {Q : Form K} {E : Bundle Λ} {b : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {θ θ' Γ T s α x : ℝ} {N : ℝ → ℝ} {n : ℕ}

omit [Fintype K] in
theorem divisor_cellRow (hs : 0 ≤ s) (ρ x : ℝ) (n : ℕ) : IsDivisor (base (s • cellRow ρ x n) : Pt K → ℝ) :=
  divisor_base (smul_nonneg hs (cellRow_nonneg ρ x n)) ((regular_cellRow ρ x n).smul s).integrable

theorem Scaled.red_layer_le (h : Scaled V Q b S) (null : NearlyNull θ T N) (short : n * θ ^ 2 ≤ 1 / 2)
    (hs : s ∈ Icc (3 * θ) 1) {t σ c r : ℝ} {p : ℕ} (ht : t ∈ Icc 0 (1 - 6 * θ)) (hp : p.Prime) (hσ : 0 ≤ σ)
    (le : σ + θ ≤ 1) (hr : r ∈ Icc 0 θ) (mem : c + log p ∈ Icc (x + 3 * θ) (x + n * θ ^ 2 - 3 * θ)) (g κ : K) :
    (S (base (t • N) + sheetIndicator₂ κ (σ • plateauFunction θ c r)) ⊓ S (base (t • N) + base (s • cellRow (θ ^ 2) x n))).red
        (((s - 3 * θ) * (b * exp c)) • V p g) ≤
      (S (base (t • N) + sheetIndicator₂ κ ((σ + θ) • plateauFunction θ c r))).red (((s - 3 * θ) * (b * exp c)) • V p g) := by
  have pos := null.pos
  have gap := sub_nonneg.2 hs.1
  have sq : θ ^ 2 ≤ θ := by nlinarith
  have half : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast hp.two_le))
  have twist := null.divisor (K := K) ht.1
  have old := divisor_plateauFunction pos hσ hr.1 c κ
  have row := divisor_cellRow (K := K) (s := s) (by linarith) (θ ^ 2) x n
  have close {a : ℝ} {y : Pt K} (ne : sheetIndicator₂ κ (a • plateauFunction θ c r) y ≠ 0) : -(2 * θ) < y.u - c ∧ y.u - c < 2 * θ :=
    abs_lt.1 ((of_plateauFunction_ne_zero pos hr.1 (right_ne_zero_of_mul (of_sheetIndicator₂_ne_zero ne).2)).trans_le (by linarith [hr.2]))
  have apart : sheetIndicator₂ κ (σ • plateauFunction θ c r) ⊔ base (s • cellRow (θ ^ 2) x n) =
      sheetIndicator₂ κ (σ • plateauFunction θ c r) + base (s • cellRow (θ ^ 2) x n) := by
    ext y
    by_cases e : sheetIndicator₂ κ (σ • plateauFunction θ c r) y = 0
    · simpa [e] using row.1 y
    · have : ¬x - θ ^ 2 / 2 < y.u := by linarith [(close e).2, mem.2]
      simpa [base, cellRow_apply, this] using old.1 y
  have split : base (t • N) + sheetIndicator₂ κ ((σ + θ) • plateauFunction θ c r) =
      base (t • N) + sheetIndicator₂ κ (σ • plateauFunction θ c r) + sheetIndicator₂ κ (θ • plateauFunction θ c r) := by
    simp only [sheetIndicator₂_smul]; module
  rw [← h.map_sup (divisor_add twist old) (divisor_add twist row), ← add_sup, apart, ← add_assoc, split, mul_left_comm]
  refine h.fermat one_ne_zero (by positivity) (divisor_add twist old) row (divisor_plateauFunction pos pos.le hr.1 c κ)
    (split ▸ null.admissible ht ⟨by positivity, le⟩ hr c κ) fun y hy => ?_
  obtain ⟨l, r⟩ := close hy.ne'
  have one : cellRow (θ ^ 2) x n (log p + y.u) = 1 := by
    rw [cellRow_apply, if_pos ⟨by linarith [mem.1, sq_nonneg θ], by linarith [mem.2]⟩]
  have low : exp (-(2 * θ)) * exp c ≤ min y.freq (Pt.frob p g * y).freq := by
    simp only [← exp_add, Pt.freq, le_min_iff, exp_le_exp, Pt.mul_u, Pt.frob_u]
    constructor <;> linarith
  rw [zpow_one, sheetIndicator₂_of_eq (of_sheetIndicator₂_ne_zero hy.ne').1]
  grw [← low]
  simp only [base, Pi.smul_apply, smul_eq_mul, Pt.mul_u, Pt.frob_u, one]
  grw [plateauFunction_le_one, mul_div_mul_right _ _ (exp_ne_zero _), ← le_sub_iff_add_le', div_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp (-(2 * θ)), hs.2]

theorem Scaled.nonempty_window (h : Scaled V Q b S) (null : NearlyNull θ T N) (B : BoundsPlateauConductor Q θ Γ)
    (null' : NearlyNull θ' T N) (B' : BoundsPlateauConductor Q θ' Γ) (cube : θ' ^ 2 = θ ^ 3) (between : θ' ∈ Icc (θ ^ 2) θ)
    (short : n * θ ^ 2 ≤ 1 / 2) (hs : s ∈ Icc (3 * θ) 1) (hα : 0 ≤ α)
    (large : ∀ u ∈ Icc (x - θ ^ 2) (x + n * θ ^ 2), s ≤ α * N u) : Nonempty (Window (h.jets null B) x n s α) := by
  have pos := null.pos
  have hb := h.pos
  have s0 : 0 ≤ s := by linarith [hs.1]
  have r0 : 0 ≤ θ ^ 2 / 2 := by positivity
  have cell (u : ℝ) (κ : K) := divisor_plateauFunction null'.pos s0 r0 u κ
  have twist {t : ℝ} (ht : 0 ≤ t) := null.divisor (K := K) ht
  have below {c : ℝ} {f : ℝ → ℝ} (h0 : 0 ≤ f) (le : ∀ u, |u - c| ≤ θ ^ 2 → s ≤ f u) : s • plateauFunction θ' c (θ ^ 2 / 2) ≤ f := fun u => by
    by_cases e : plateauFunction θ' c (θ ^ 2 / 2) u = 0
    · simpa [e] using h0 u
    · exact (mul_le_of_le_one_right s0 (plateauFunction_le_one ..)).trans
        (le u ((of_plateauFunction_ne_zero null'.pos r0 e).le.trans (by nlinarith [B.small])))
  refine ⟨fun t k κ => S (base (t • N) + sheetIndicator₂ κ (s • plateauFunction θ' (x + k * θ ^ 2) (θ ^ 2 / 2))),
    fun t => S (base (t • N) + base (s • cellRow (θ ^ 2) x n)), fun ht k κ => ?_, fun {t} ht k hk κ => ?_,
    fun ht k κ => ?_, fun {t} ht => ?_, fun {t} ht k κ => ?_, fun {t} ht => ?_,
    fun ht hp hσ le hr _ => h.red_layer_le null short hs ⟨ht.1, by linarith [ht.2]⟩ hp hσ le hr⟩
  · exact h.anti (divisor_add (twist ht) (cell _ κ)) (divisor_add (twist ht) (divisor_plateauFunction pos s0 (sq_nonneg θ) _ κ))
      (add_le_add le_rfl (sheetIndicator₂_mono (below (smul_nonneg s0 (plateauFunction_nonneg pos (sq_nonneg θ) _))
        fun u hu => by simp [plateauFunction_eq_one pos hu]) κ))
  · refine h.anti (divisor_add (twist ht) (cell _ κ)) (twist (add_nonneg ht hα)) ?_
    have h0 := smul_nonneg hα null.nonneg
    have : (k + 1) * θ ^ 2 ≤ n * θ ^ 2 := by gcongr; exact mod_cast hk
    rw [add_smul]
    exact add_le_add (le_refl (base (t • N))) ((sheetIndicator₂_mono (below h0 fun u hu => large u
      ⟨by linarith [(abs_le.1 hu).1, mul_nonneg k.cast_nonneg (sq_nonneg θ)], by linarith [(abs_le.1 hu).2]⟩) κ).trans
        (sheetIndicator₂_le_base h0 κ))
  · refine (h.relVal_le (twist ht) (divisor_add (twist ht) (cell _ κ)) (le_add_of_nonneg_right (cell _ κ).1)).trans_eq ?_
    rw [degree_add (twist ht) (cell _ κ), degree_sheetIndicator₂, Weil.deg_smul, deg_plateauFunction null'.pos r0, cube]
    ring
  · refine h.inf_le _ (fun v : ℕ × K => divisor_add (twist ht) (cell (x + v.1 * θ ^ 2) v.2)) (twist ht)
      (divisor_add (twist ht) (divisor_cellRow s0 _ _ _)) fun y => ?_
    simp only [Pi.add_apply, base, Pi.smul_apply, cellRow_apply]
    split_ifs with mem
    · obtain ⟨k, hk, near⟩ := exists_cell_of_row mem.1 mem.2
      exact .inr ⟨(k, y.sheet), by simpa using hk, by simp [sheetIndicator₂, plateauFunction_eq_one null'.pos near]⟩
    · simp
  · have hΓ : 0 ≤ Γ := by linarith [B.large]
    refine (h.slopes_jet null' B' ⟨ht.1, by linarith [ht.2, between.2]⟩ ⟨s0, hs.2⟩ ⟨r0, by linarith [between.1]⟩ _ κ).mono ?_
    grw [Scaled.jets_weight, between.2]
  · have h₁ := (null.isTest.smul t).regular
    have h₂ := (regular_cellRow (θ ^ 2) x n).smul s
    refine (h.slopesLE_base (h₁.add h₂) (add_nonneg (smul_nonneg ht.1 null.nonneg) (smul_nonneg s0 (cellRow_nonneg _ _ _)))).mono ?_
    grw [Weil.wt_add h₁ h₂, Weil.wt_smul, Weil.wt_smul, Scaled.jets_weight, ← sum_le_wt_cellRow (sq_nonneg θ)]
    linarith [(by positivity : 0 ≤ θ * (b * s * θ ^ 2) * ∑ k ∈ Finset.range n, exp (x + k * θ ^ 2))]

end

theorem hasWindows_of_isCurve (C : ℝ) : ∃ C' ≥ 1, ∀ {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] [SheetGroup K]
    {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law}
    {μ : FrobeniusLaw K} {U : Cover.Places P μ} {Q : Form K} {E : Bundle Λ} {S : (Pt K → ℝ) → E.Sub} {γ : ℝ},
    IsCurve U Q 1 S → (∀ p g, V p g = U.above p {g}) → HasConductor Q C γ → 2 ≤ γ → HasWindows V E C' γ := by
  obtain ⟨A, two_le, plateaux⟩ := ((eventually_ge_atTop 2).and (eventually_boundsPlateauConductor C)).exists
  obtain ⟨C', large⟩ := exists_nat_ge (2 * A)
  have four : (4 : ℝ) ≤ C' := by linarith
  refine ⟨C', Nat.one_le_cast.1 (four.trans' (by norm_num)), ?_⟩
  intro Λ K _ _ _ P bad law V μ U Q E S γ curve eq conductor two b θ Γ s n hb pos long short hΓ hs x
  have θ_le : θ ≤ n * θ ^ 2 := (le_mul_of_one_le_left pos.le (by linarith)).trans long
  have hw := pos.trans_le θ_le
  have w_le : 4 * (n * θ ^ 2) ≤ 1 := short.trans' (by gcongr)
  have θ1 : θ ≤ 1 := by linarith
  have sq : θ ^ 2 ≤ θ := pow_le_of_le_one pos.le θ1 two_ne_zero
  have s0 : 0 ≤ s := by linarith [hs.1]
  have B {a : ℝ} (ha : a ∈ Icc (θ ^ 2) θ) : BoundsPlateauConductor Q a Γ := by
    have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha.1
    have := log_le_log (by positivity) ha.1
    rw [log_pow, Nat.cast_ofNat] at this
    refine plateaux conductor two a0 (short.trans' (mul_le_mul (by linarith) (ha.2.trans θ_le) a0.le (by positivity))) ?_
    calc _ ≤ A * (2 * (γ - log θ)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ Γ := by linarith [mul_le_mul_of_nonneg_right large (by linarith [log_nonpos pos.le θ1] : 0 ≤ γ - log θ)]
  have between : √(θ ^ 3) ∈ Icc (θ ^ 2) θ :=
    ⟨le_sqrt_of_sq_le (by rw [← pow_mul]; exact pow_le_pow_of_le_one pos.le θ1 (by norm_num)),
      (sqrt_le_left pos.le).2 (pow_le_pow_of_le_one pos.le θ1 (by norm_num))⟩
  obtain ⟨N, null, supp, low⟩ := exists_on_window hw (by linarith) (pow_pos pos 2) x
  have h := scaled_of_isCurve curve eq hb
  have first := null θ ⟨sq, θ_le⟩
  refine ⟨h.jets first (B ⟨sq, le_rfl⟩), fun v hv => ?_, h.nonempty_window first _ (null _ ⟨between.1, between.2.trans θ_le⟩)
    (B between) (sq_sqrt (by positivity)) between (by linarith) hs (by positivity) fun u hu => ?_⟩
  · obtain ⟨u, ne, rfl⟩ := first.mem_cells.1 hv
    linarith [supp u ne, lt_cellStart_add pos u]
  · have : 0 ≤ N u := first.nonneg u
    grw [← four]
    linarith [mul_le_mul_of_nonneg_left (low u ⟨by linarith [hu.1], hu.2⟩) s0]

end FontaineMazurTheory.Fibres
