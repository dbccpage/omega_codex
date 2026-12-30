import Gln.Reciprocity.FontaineMazur.Fibres.Curve.ScaledCurve
import Gln.Reciprocity.FontaineMazur.Fibres.Curve.BaseDivisorCells
import Gln.Reciprocity.FontaineMazur.Fibres.Jets

noncomputable section

open MeasureTheory Real Set MetricLattice

namespace FontaineMazurTheory.Fibres

open Cover Bundle

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] [SheetGroup K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {Q : Form K} {E : Bundle Λ} {b : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {θ Γ T t s u r : ℝ} {N : ℝ → ℝ}

variable (Q) in
structure BoundsPlateauConductor (θ Γ : ℝ) : Prop where
  small : θ ≤ 1 / 8
  large : 6 ≤ Γ
  le : ∀ {u r}, r ∈ Icc 0 θ → ∀ x : Pt K, plateauFunction θ u r x.u ≠ 0 → -(Γ / 2 * x.freq) ≤ Q (sheetIndicator₂ x.sheet (plateauFunction θ u r)) x

theorem testDivisor_plateauFunction (pos : 0 < θ) (hs : 0 ≤ s) (hr : 0 ≤ r) (u : ℝ) (κ : K) :
    IsTestDivisor (sheetIndicator₂ κ (s • plateauFunction θ u r)) :=
  ⟨test_sheetIndicator₂ ((isTest_plateauFunction pos u r).smul s) κ, sheetIndicator₂_zero κ ▸ sheetIndicator₂_mono (smul_nonneg hs (plateauFunction_nonneg pos hr u)) κ⟩

omit [Fintype K] in
theorem divisor_plateauFunction (pos : 0 < θ) (hs : 0 ≤ s) (hr : 0 ≤ r) (u : ℝ) (κ : K) :
    IsDivisor (sheetIndicator₂ κ (s • plateauFunction θ u r)) :=
  divisor_sheetIndicator₂ (smul_nonneg hs (plateauFunction_nonneg pos hr u)) ((isTest_plateauFunction pos u r).smul s).integrable κ

namespace NearlyNull

variable (n : NearlyNull θ T N)
include n

omit [Fintype K] in
theorem divisor (ht : 0 ≤ t) : IsDivisor (base (t • N) : Pt K → ℝ) :=
  divisor_base (smul_nonneg ht n.nonneg) (n.isTest.smul t).integrable

theorem testDivisor (ht : 0 ≤ t) : IsTestDivisor (base (t • N) : Pt K → ℝ) :=
  ⟨test_base (n.isTest.smul t), (n.divisor ht).1⟩

omit [Fintype K] [Group K] [SheetGroup K] in
theorem admissible (ht : t ∈ Icc 0 (1 - 6 * θ)) (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc 0 θ) (u : ℝ) (κ : K) :
    Admissible 1 (base (t • N) + sheetIndicator₂ κ (s • plateauFunction θ u r)) := by
  have h₁ := n.isTest.smul t
  have h₂ := (isTest_plateauFunction n.pos u r).smul s
  refine ⟨_, (h₁.add h₂).integrable,
    add_le_add (le_refl (base (t • N))) (sheetIndicator₂_le_base (smul_nonneg hs.1 (plateauFunction_nonneg n.pos hr.1 u)) κ), ?_⟩
  rw [Weil.deg_add h₁.regular h₂.regular, Weil.deg_smul, Weil.deg_smul, n.deg_eq, deg_plateauFunction n.pos hr.1]
  have := hr.1
  grw [hs.2]
  nlinarith [n.pos, ht.1, ht.2, hr.2]

omit [Fintype K] in
theorem frequency_sub_form_base_le (Q : Form K) (ht : t ∈ Icc (0 : ℝ) 1) (x : Pt K) :
    x.freq - Q (base (t • N)) x ≤ (1 - t + θ) * x.freq + T - t * Weil.wt N := by
  have := n.pos
  have := n.bound_nonneg
  have : t * Weil.zeroTerm N x.u ≤ θ * exp x.u + T :=
    (mul_le_mul_of_nonneg_left (n.zeroTerm_le _) ht.1).trans (mul_le_of_le_one_left (by positivity) ht.2)
  rw [Q.map_base (n.isTest.smul t), Weil.pairing_smul, n.isTest.pairing_eq, n.deg_eq, Pt.freq]
  linarith

end NearlyNull

namespace Scaled

variable (h : Scaled V Q b S) (n : NearlyNull θ T N)
include h n

theorem slopes_jet (B : BoundsPlateauConductor Q θ Γ) (ht : t ∈ Icc 0 (1 - 6 * θ)) (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc 0 θ) (u : ℝ) (κ : K) :
    SlopesLE Sub.deg (S (base (t • N) + sheetIndicator₂ κ (s • plateauFunction θ u r))) (S (base (t • N)))
      (b * ((1 - t + Γ * (s + θ)) * exp u + T) - t * (b * Weil.wt N)) := by
  rw [mul_left_comm t, ← mul_sub]
  refine h.slopesLE (n.testDivisor ht.1) (testDivisor_plateauFunction n.pos hs.1 hr.1 u κ) (n.admissible ht hs hr u κ)
    fun t' ht' x hx => ?_
  obtain ⟨rfl, ne⟩ := of_sheetIndicator₂_ne_zero hx.ne'
  replace ne : plateauFunction θ u r x.u ≠ 0 := right_ne_zero_of_mul ne
  have pos := n.pos
  have small := B.small
  have hΓ : 0 ≤ Γ := by linarith [B.large]
  have s0 := hs.1
  have t1 : 0 ≤ 1 - t := by linarith [ht.2]
  have near : x.freq ≤ (1 + 4 * θ) * exp u := by
    have h₁ := (abs_le.1 (abs_exp_sub_one_le (x := 2 * θ) (by rw [abs_of_pos (by positivity)]; linarith))).2
    rw [abs_of_pos (by positivity)] at h₁
    calc x.freq ≤ exp (2 * θ + u) := exp_le_exp.2 (by nlinarith [(abs_lt.1 (of_plateauFunction_ne_zero pos hr.1 ne)).2, hr.2])
      _ ≤ _ := by rw [exp_add]; gcongr; linarith
  have h₁ := n.frequency_sub_form_base_le Q ⟨ht.1, by linarith⟩ x
  have h₂ : t' * (s * -Q (sheetIndicator₂ x.sheet (plateauFunction θ u r)) x) ≤ s * (Γ / 2 * x.freq) := by
    have := ht'.1
    grw [neg_le.1 (B.le hr x ne), ht'.2, one_mul]
  have h₃ : (1 - t + θ + s * Γ / 2) * x.freq ≤ (1 - t + Γ * (s + θ)) * exp u := by
    grw [near, ← mul_assoc]
    gcongr ?_ * _
    nlinarith [mul_nonneg s0 hΓ, ht.1, B.large]
  rw [sheetIndicator₂_smul, Q.map_smul (test_sheetIndicator₂ (isTest_plateauFunction pos u r) _)]
  linarith

theorem red_jet_le {σ v r' : ℝ} {p : ℕ} {j : ℤ} (ht : t ∈ Icc 0 (1 - 6 * θ)) (hj : j ≠ 0) (hr : 0 ≤ r)
    (hr' : r' ≤ θ) (near : |u + j * log p - v| + r + θ ^ 2 ≤ r') (hs : 0 ≤ s) (le : s + θ ≤ σ) (hσ : σ ≤ 1)
    (g κ : K) :
    (S (base (t • N) + sheetIndicator₂ (g ^ j * κ) (σ • plateauFunction θ v r'))).red
        (((σ - s - θ) * (b * exp (min u (u + j * log p)))) • V p g) ≤
      (S (base (t • N) + sheetIndicator₂ κ (s • plateauFunction θ u r))).red (((σ - s - θ) * (b * exp (min u (u + j * log p)))) • V p g) := by
  have pos := n.pos
  have := abs_nonneg (u + j * log p - v)
  have := sq_nonneg θ
  have gap : 0 ≤ σ - s - θ := by linarith
  rw [mul_left_comm]
  refine h.fermat hj (by positivity) (n.divisor ht.1) (divisor_plateauFunction pos (by linarith) (by linarith) _ _)
    (divisor_plateauFunction pos hs hr _ _) (n.admissible ht ⟨hs, by linarith⟩ ⟨hr, by linarith⟩ _ _) fun x hx => ?_
  obtain ⟨rfl, ne⟩ := of_sheetIndicator₂_ne_zero hx.ne'
  have close := abs_lt.1 (of_plateauFunction_ne_zero pos hr (right_ne_zero_of_mul ne))
  have one : plateauFunction θ v r' (j * log p + x.u) = 1 := plateauFunction_eq_one pos (by
    rw [abs_le]; constructor <;> linarith [le_abs_self (u + j * log p - v), neg_abs_le (u + j * log p - v)])
  have low : exp (-θ) * exp (min u (u + j * log p)) ≤ min x.freq (Pt.frob p g ^ j * x).freq := by
    simp only [← exp_add, Pt.freq, le_min_iff, exp_le_exp, Pt.mul_u, Pt.zpow_u, Pt.frob_u]
    constructor <;> linarith [min_le_left u (u + j * log p), min_le_right u (u + j * log p)]
  rw [sheetIndicator₂_of_eq rfl, sheetIndicator₂_of_eq (by simp)]
  grw [← low]
  simp only [Pi.smul_apply, smul_eq_mul, Pt.mul_u, Pt.zpow_u, Pt.frob_u, one]
  grw [plateauFunction_le_one, mul_div_mul_right _ _ (exp_ne_zero _), ← le_sub_iff_add_le', div_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp (-θ)]

theorem jet_le_part (ht : 0 ≤ t) (v : ℝ) (κ : K) :
    S (base (t • N) + sheetIndicator₂ κ (θ • plateauFunction θ v (θ ^ 2))) ≤ S (base (t • N) + sheetIndicator₂ κ (θ ^ 2 • cellPart θ N v)) ∧
    relVal (S (base (t • N))) (S (base (t • N) + sheetIndicator₂ κ (θ ^ 2 • cellPart θ N v))) ≤
      θ ^ 2 * Weil.deg (cellPart θ N v) / Fintype.card K := by
  have part := divisor_sheetIndicator₂ (smul_nonneg (sq_nonneg θ) (n.cellPart_nonneg v)) ((n.integrable_cellPart v).smul (θ ^ 2)) κ
  have twist := n.divisor (K := K) ht
  constructor
  · refine h.anti (divisor_add twist part) (divisor_add twist (divisor_plateauFunction n.pos n.pos.le (sq_nonneg θ) v κ))
      (add_le_add le_rfl (sheetIndicator₂_mono (fun u => ?_) κ))
    simp only [Pi.smul_apply, smul_eq_mul, cellPart]
    split_ifs with e
    · rw [plateauFunction_eq_one n.pos (e ▸ abs_sub_cellStart_le n.pos u)]; nlinarith [n.mul_le u, n.pos]
    · rw [mul_zero]; exact mul_nonneg n.pos.le (plateauFunction_nonneg n.pos (sq_nonneg θ) v u)
  · grw [h.relVal_le twist (divisor_add twist part) (le_add_of_nonneg_right part.1), degree_add twist part,
      degree_sheetIndicator₂, Weil.deg_smul, add_sub_cancel_left]

theorem inf_parts_le (ht : 0 ≤ t) (cells : Finset ℝ) {Ψ : ℝ → ℝ} (h0 : 0 ≤ Ψ) (int : Integrable Ψ)
    (le : Ψ ≤ θ ^ 2 • N) (mem : ∀ u, Ψ u ≠ 0 → cellStart θ u ∈ cells) :
    S (base (t • N)) ⊓ (cells ×ˢ (.univ : Finset K)).inf
      (fun v => S (base (t • N) + sheetIndicator₂ v.2 (θ ^ 2 • cellPart θ N v.1))) ≤ S (base (t • N + Ψ)) := by
  have twist := n.divisor (K := K) ht
  refine h.inf_le _ (fun v : ℝ × K => divisor_add twist (divisor_sheetIndicator₂ (smul_nonneg (sq_nonneg θ) (n.cellPart_nonneg v.1))
    ((n.integrable_cellPart v.1).smul (θ ^ 2)) v.2)) twist (divisor_add twist (divisor_base h0 int)) fun x => ?_
  by_cases e : Ψ x.u = 0
  · left; simp [base, e]
  · exact .inr ⟨(cellStart θ x.u, x.sheet), by simpa using mem _ e, by simpa [base, sheetIndicator₂, cellPart] using le x.u⟩

@[simps] def jets (B : BoundsPlateauConductor Q θ Γ) : Jets V E b θ Γ T where
  twist t := S (base (t • N))
  jet t s u r κ := S (base (t • N) + sheetIndicator₂ κ (s • plateauFunction θ u r))
  weight := b * Weil.wt N
  cells := n.cells
  share v := Weil.deg (cellPart θ N v)
  share_nonneg v _ := integral_nonneg (n.cellPart_nonneg v)
  sum_share := n.sum_cells
  val_twist ht := by
    rw [h.val_eq (n.divisor ht.1), degree_base, Weil.deg_smul, n.deg_eq, mul_one, max_eq_left (sub_nonneg.2 ht.2)]
  twist_anti ht le := h.anti (n.divisor ht) (n.divisor (ht.trans le)) fun x =>
    mul_le_mul_of_nonneg_right le (n.nonneg x.u)
  jet_zero t u r κ := by simp
  jet_anti ht hr hs le u κ := h.anti (divisor_add (n.divisor ht) (divisor_plateauFunction n.pos hs hr u κ))
    (divisor_add (n.divisor ht) (divisor_plateauFunction n.pos (hs.trans le) hr u κ))
    (add_le_add le_rfl (sheetIndicator₂_mono (smul_le_smul_of_nonneg_right le (plateauFunction_nonneg n.pos hr u)) κ))
  relVal_jet ht hr hs le u κ := by
    have h₀ := n.divisor (K := K) ht
    have h₁ := divisor_plateauFunction n.pos hs hr u κ
    have h₂ := divisor_plateauFunction n.pos (hs.trans le) hr u κ
    refine (h.relVal_le (divisor_add h₀ h₁) (divisor_add h₀ h₂)
      (add_le_add le_rfl (sheetIndicator₂_mono (smul_le_smul_of_nonneg_right le (plateauFunction_nonneg n.pos hr u)) κ))).trans_eq ?_
    simp only [degree_add h₀ h₁, degree_add h₀ h₂, degree_sheetIndicator₂, Weil.deg_smul, deg_plateauFunction n.pos hr]
    ring
  jet_eq_inf {t s u r} ht hs hr avoid κ := by
    rw [zero_smul, show (base 0 : Pt K → ℝ) = 0 from rfl, zero_add]
    refine h.add_eq_inf (n.divisor ht) (divisor_plateauFunction n.pos hs hr.1 u κ) fun x => ?_
    by_contra! ne
    have h₁ := avoid _ (n.mem_cells.2 ⟨x.u, right_ne_zero_of_mul ne.1, rfl⟩)
    have h₂ := of_plateauFunction_ne_zero n.pos hr.1 (right_ne_zero_of_mul (of_sheetIndicator₂_ne_zero ne.2).2)
    have h₃ := abs_sub_cellStart_le n.pos x.u
    rw [abs_sub_comm] at h₃
    nlinarith [abs_sub_le (cellStart θ x.u) x.u u, hr.2, B.small, n.pos]
  exists_parts {t} ht := ⟨fun v κ => S (base (t • N) + sheetIndicator₂ κ (θ ^ 2 • cellPart θ N v)),
    fun v _ κ => h.jet_le_part n ht v κ, by
      rw [add_smul]
      exact h.inf_parts_le n ht n.cells (smul_nonneg (sq_nonneg θ) n.nonneg) (n.isTest.smul _).integrable le_rfl
        fun u ne => n.mem_cells.2 ⟨u, right_ne_zero_of_mul ne, rfl⟩⟩
  slopes_twist {t} ht := by
    simpa only [Weil.wt_smul, mul_left_comm b] using h.slopesLE_base (n.isTest.smul t).regular (smul_nonneg ht.1 n.nonneg)
  deg_twist {t} ht := by
    have t1 : t ≤ 1 := by linarith [ht.2, n.pos]
    have := h.le_deg_base (n.isTest.smul t).regular (smul_nonneg ht.1 n.nonneg) (by rwa [Weil.deg_smul, n.deg_eq, mul_one])
    rw [Weil.deg_smul, Weil.wt_smul, Weil.Q_smul, n.deg_eq] at this
    have le : t ^ 2 * Weil.Q N ≤ T := (mul_le_of_le_one_left (Weil.Q_nonneg N) (pow_le_one₀ ht.1 t1)).trans n.Q_le
    linarith [mul_le_mul_of_nonneg_left le h.pos.le]
  slopes_jet := h.slopes_jet n B
  red_le ht _ := h.red_jet_le n ht

end Scaled

end FontaineMazurTheory.Fibres
