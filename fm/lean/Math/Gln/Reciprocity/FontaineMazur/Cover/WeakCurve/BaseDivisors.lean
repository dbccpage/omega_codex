import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic
import Gln.Reciprocity.FontaineMazur.BaseCurve.SmoothDivisors
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.PositiveNullDivisor
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Completion

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D D' c : ℝ → ℝ} {a : ℝ}

open BaseCurve hiding IsDivisor Dominates

namespace IsPrecurve

variable (h : IsPrecurve V d S)
include h

theorem finDeg_base (hD : Weil.Regular D) (h0 : 0 ≤ D) : (S (base D)).FinDeg := by
  simpa only [dilate_dilate_inv h.pos] using
    h.isBaseCurve_dilate.finDeg (hD.dilate _) (dilate_nonneg (inv_pos.2 h.pos) h0)

theorem degGE_base (hD : Weil.Regular D) (h0 : 0 ≤ D) (le : Weil.deg D ≤ d) :
    (S (base D)).DegGE (-(exactHeight d D / d)) := by
  have inv := inv_pos.2 h.pos
  simpa [dilate_dilate_inv h.pos, h.dim_eq, exactHeight_dilate inv, inv_mul_eq_div] using
    h.isBaseCurve_dilate.degGE (hD.dilate _) (dilate_nonneg inv h0) (by simpa [h.dim_eq, inv_mul_le_iff₀ h.pos])

theorem deg_base (hD : Weil.IsSmooth D) (h0 : 0 ≤ D) (lt : Weil.deg D < d) :
    d * (S (base D)).deg = -exactHeight d D := by
  have inv := inv_pos.2 h.pos
  have := h.isBaseCurve_dilate.deg_smooth (hD.dilate _) (dilate_nonneg inv h0) (by simpa [h.dim_eq, inv_mul_lt_iff₀ h.pos])
  rw [dilate_dilate_inv h.pos] at this
  simp [this, h.dim_eq, exactHeight_dilate inv, h.pos.ne']

theorem slopesLE_base (hL : Weil.IsSmooth L) (hL0 : 0 ≤ L) (hD : Weil.IsSmooth D) (h0 : 0 ≤ D)
    (lt : Weil.deg (L + D) < d)
    (le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → d * exp u - (Weil.pairing L u + t * Weil.pairing D u) ≤ a) :
    SlopesLE Bundle.Sub.deg (S (base (L + D))) (S (base L)) a := by
  have inv := inv_pos.2 h.pos
  rw [← dilate_dilate_inv h.pos (D := L), ← dilate_dilate_inv h.pos (D := D), ← dilate_add]
  refine h.isBaseCurve_dilate.slopesLE_smooth (hL.dilate _) (dilate_nonneg inv hL0) (hD.dilate _) (dilate_nonneg inv h0)
    (by simpa [← dilate_add, h.dim_eq, inv_mul_lt_iff₀ h.pos]) fun t ht u hu => ?_
  rw [← dilate_smul, ← dilate_add, fibreSlope_dilate inv, fibreSlope, Weil.pairing_add hL (hD.smul t), h.dim_eq,
    Weil.pairing_smul, one_div, inv_inv]
  exact le t ht _ (by simpa [h.pos] using hu)

theorem slopesGE_base (hL : Weil.IsSmooth L) (hL0 : 0 ≤ L) (hD : Weil.IsSmooth D) (h0 : 0 ≤ D)
    (lt : Weil.deg (L + D) < d)
    (le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → a ≤ d * exp u - (Weil.pairing L u + t * Weil.pairing D u)) :
    SlopesGE Bundle.Sub.deg (S (base (L + D))) (S (base L)) a := by
  have inv := inv_pos.2 h.pos
  rw [← dilate_dilate_inv h.pos (D := L), ← dilate_dilate_inv h.pos (D := D), ← dilate_add]
  refine h.isBaseCurve_dilate.slopesGE_smooth (hL.dilate _) (dilate_nonneg inv hL0) (hD.dilate _) (dilate_nonneg inv h0)
    (by simpa [← dilate_add, h.dim_eq, inv_mul_lt_iff₀ h.pos]) fun t ht u hu => ?_
  rw [← dilate_smul, ← dilate_add, fibreSlope_dilate inv, fibreSlope, Weil.pairing_add hL (hD.smul t), h.dim_eq,
    Weil.pairing_smul, one_div, inv_inv]
  exact le t ht _ (by simpa [h.pos] using hu)

theorem slopesLE_bot_base (hD : Weil.Regular D) (h0 : 0 ≤ D) :
    SlopesLE Bundle.Sub.deg ⊥ (S (base D)) (-Weil.wt D) := by
  have inv := inv_pos.2 h.pos
  simpa only [dilate_dilate_inv h.pos, wt_dilate inv] using
    h.isBaseCurve_dilate.slopesLE_sections (hD.dilate _) (dilate_nonneg inv h0)

theorem deg_null (hc : Weil.IsNullDivisor c) : (S (base c)).deg = -Weil.wt c * val (S (base c)) := by
  rcases le_or_gt d (Weil.deg c) with le | lt
  · simp [h.base_eq_bot hc.integrable hc.nonneg le]
  refine mul_left_cancel₀ h.pos.ne' ?_
  rw [h.deg_base hc.smooth hc.nonneg lt, mul_left_comm, h.val_base hc.integrable hc.nonneg, exactHeight, hc.isNull.Q_eq,
    max_eq_left (sub_nonneg.2 lt.le)]
  ring

theorem slopesGE_null (hc : Weil.IsNullDivisor c) : SlopesGE Bundle.Sub.deg ⊥ (S (base c)) (-Weil.wt c) := (h.slopesLE_bot_base hc.regular hc.nonneg).slopesGE (by simp [h.deg_null hc])

theorem fermat_base {p : ℕ} {j : ℤ} {δ : ℝ} (hp : p.Prime) (hL : BaseCurve.IsDivisor L) (hD : BaseCurve.IsDivisor D)
    (hD' : BaseCurve.IsDivisor D') (hj : j ≠ 0) (hδ : 0 < δ) (dom : BaseCurve.Dominates (j * log p) δ D D') :
    (S (base (L + D))).red (δ • P p) ≤ (S (base (L + D'))).red (δ • P p) := h.isBaseCurveOf.fermat hp hL hD hD' hj hδ dom

theorem unramified_base {p : ℕ} {δ : ℝ} (hp : p.Prime) (hL : BaseCurve.IsDivisor L) (hD : BaseCurve.IsDivisor D)
    (hD' : BaseCurve.IsDivisor D') (hδ : 0 < δ) (apart : BaseCurve.Apart p D D') :
    contact (δ • P p) (S (base (L + D))) (S (base (L + D'))) = 0 := h.isBaseCurveOf.unramified hp hL hD hD' hδ apart

theorem slopesGE_of_le_null (hD : Weil.IsSmooth D) (h0 : 0 ≤ D) (hc : Weil.IsNullDivisor c) (le : D ≤ c)
    (lt : Weil.deg c < d) (wt : Weil.wt c ≤ a) (bound : ∀ u, Weil.pairing D u ≤ d * exp u + a) :
    SlopesGE Bundle.Sub.deg ⊥ (S (base D)) (-a) := by
  refine ((h.slopesGE_null hc).mono (neg_le_neg wt)).trans ?_
  rw [← add_sub_cancel D c]
  refine h.slopesGE_base hD h0 (hc.smooth.sub hD) (sub_nonneg.2 le) (by simpa) fun t ht u _ => ?_
  rw [Weil.pairing_sub hc.smooth hD, hc.isNull.pairing_eq hc.smooth]
  have t₀ := ht.1
  have t₁ := sub_nonneg.2 ht.2
  linear_combination (1 - t) * bound u + t * wt + t * exp u * lt.le

theorem slopes_top_base {a' b : ℝ} (hD : Weil.IsSmooth D) (h0 : 0 ≤ D) (lt : Weil.deg D < d)
    (bound : ∀ u, D u ≠ 0 → u ∈ Icc a a' ∧ |Weil.pairing D u| ≤ b) :
    SlopesGE Bundle.Sub.deg (S (base D)) ⊤ (d * exp a - b) ∧ SlopesLE Bundle.Sub.deg (S (base D)) ⊤ (d * exp a' + b) := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u →
      d * exp u - (Weil.pairing 0 u + t * Weil.pairing D u) ∈ Icc (d * exp a - b) (d * exp a' + b) := by
    intro t ht u hu
    obtain ⟨⟨l, r⟩, le⟩ := bound u hu.ne'
    have := abs_le.1 ((abs_mul t _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg ht.1).trans_le ht.2)).trans le))
    have := h.pos
    rw [Weil.pairing_zero]
    constructor <;> nlinarith [exp_le_exp.2 l, exp_le_exp.2 r]
  simpa [h.map_zero] using And.intro
    (h.slopesGE_base .zero le_rfl hD h0 (by simpa) fun t ht u hu => (key t ht u hu).1)
    (h.slopesLE_base .zero le_rfl hD h0 (by simpa) fun t ht u hu => (key t ht u hu).2)

end IsPrecurve

theorem exists_abs_pairing_translate_le (hD : Weil.IsSmooth D) :
    ∃ M > 0, ∀ v u, |Weil.pairing (translate v D) u| ≤ M * (exp u + exp v) := by
  obtain ⟨M, hM, bound⟩ := Weil.exists_abs_pairing_le
  obtain ⟨C, hC, le⟩ := hD.exists_le_bell 2
  refine ⟨M * C, by positivity, fun v u => ?_⟩
  rw [Weil.pairing_translate, abs_mul, abs_exp]
  grw [bound D (C • Weil.bell) hD (Weil.isNullDivisor_bell.regular.smul C) le]
  refine le_of_eq ?_
  simp [exp_sub]; field_simp

variable (V) in
theorem exists_slopesGE_base : ∃ C ≥ 1, ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsPrecurve V d S →
    ∀ {D c}, Weil.IsSmooth D → 0 ≤ D → Weil.IsNullDivisor c → (∀ k ≤ 2, ∀ u, |iteratedDeriv k D u| ≤ c u) →
    C * Weil.deg c < d → SlopesGE Bundle.Sub.deg ⊥ (S (base D)) (-(C * Weil.wt c)) := by
  obtain ⟨M, hM, bound⟩ := Weil.exists_abs_pairing_le
  refine ⟨M + 1, by linarith, fun {E d S} h D c hD h0 hc le lt => ?_⟩
  have a := Weil.deg_nonneg hc.nonneg
  have b := Weil.wt_nonneg hc.nonneg
  refine h.slopesGE_of_le_null hD h0 hc (fun u => le_of_abs_le (le 0 (by simp) u)) (by nlinarith) (by nlinarith) fun u => ?_
  linear_combination le_of_abs_le (bound D c hD hc.regular le u) + exp u * lt.le + exp u * a + b

variable (V) in
theorem exists_slopes_base_smul {a b : ℝ} (hD : Weil.IsTest D) (h0 : 0 ≤ D) (lives : ∀ u, D u ≠ 0 → u ∈ Icc a b) :
    ∃ C > 0, ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsPrecurve V d S → ∀ t ≥ 0, C * t < d → ∀ u,
      SlopesGE Bundle.Sub.deg ⊥ (S (base (t • translate u D))) (-(C * t * exp u)) ∧
      SlopesGE Bundle.Sub.deg (S (base (t • translate u D))) ⊤ ((d * exp a - C * t) * exp u) ∧
      SlopesLE Bundle.Sub.deg (S (base (t • translate u D))) ⊤ ((d * exp b + C * t) * exp u) := by
  obtain ⟨M, hM, bound⟩ := exists_abs_pairing_translate_le hD.isSmooth
  obtain ⟨c, hc, le, -⟩ := Weil.exists_nullDivisor_ge hD.continuous hD.hasCompactSupport h0 one_pos
  obtain ⟨C, h₁, h₂, h₃, h₄⟩ := ((eventually_ge_atTop M).and ((eventually_ge_atTop (M * (exp b + 1))).and
    ((eventually_ge_atTop (Weil.deg c)).and (eventually_ge_atTop (Weil.wt c))))).exists
  refine ⟨C, by linarith, fun {E d S} h t ht lt v => ?_⟩
  have smooth := (hD.isSmooth.translate v).smul t
  have nonneg : 0 ≤ t • translate v D := fun _ => mul_nonneg ht (h0 _)
  have deg := Weil.deg_mono hD.regular hc.regular le
  have top := h.slopes_top_base (a := a + v) (a' := b + v) (b := C * t * exp v) smooth nonneg (by simp; nlinarith)
    fun u hu => by
      obtain ⟨l, r⟩ := lives (u - v) (right_ne_zero_of_mul hu)
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      grw [Weil.pairing_smul, abs_mul, abs_of_nonneg ht, bound, show u ≤ b + v by linarith, exp_add, ← h₂]
      linarith
  refine ⟨h.slopesGE_of_le_null smooth nonneg ((hc.translate v).smul ht) (fun _ => mul_le_mul_of_nonneg_left (le _) ht)
    (by simp; nlinarith) ?_ fun u => ?_, top.1.mono (by rw [exp_add]; linarith), top.2.mono (by rw [exp_add]; linarith)⟩
  · grw [Weil.wt_smul, Weil.wt_translate, h₄]; linarith
  · grw [Weil.pairing_smul, le_of_abs_le (bound v u), h₁, ← lt]; linarith

variable (K) in
theorem exists_slopes_base (hD : Weil.IsTest D) (h0 : 0 ≤ D) (lt : Weil.deg D < d) :
    ∃ C > 0, ∀ {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K} {V : Places P law} {E : Bundle Λ}
      {S : (Pt K → ℝ) → E.Sub}, IsPrecurve V d S → ∀ u,
      SlopesGE Bundle.Sub.deg ⊥ (S (base (translate u D))) (-(C * exp u)) ∧
      SlopesLE Bundle.Sub.deg (S (base (translate u D))) ⊤ (C * exp u) := by
  obtain ⟨M, hM, bound⟩ := exists_abs_pairing_translate_le hD.isSmooth
  have room := sub_pos.2 lt
  obtain ⟨c, hc, le, deg⟩ := Weil.exists_nullDivisor_ge hD.continuous hD.hasCompactSupport h0 (half_pos room)
  obtain ⟨R, -, zero⟩ := hD.exists_eq_zero
  obtain ⟨B, hB⟩ : ∃ B, ∀ u, Weil.pairing D u ≤ d * exp u + B := by
    obtain ⟨Z, -, hZ⟩ := Weil.exists_abs_zeroTerm_le
    obtain ⟨I, hI⟩ : ∃ I, ∀ u, |Weil.zeroTerm D u| ≤ Z * exp (u / 2) * I := ⟨_, hZ D hD.isSmooth⟩
    obtain ⟨z, hz⟩ : ∃ z, Z * I = 2 * (d - Weil.deg D) * z := ⟨Z * I / (2 * (d - Weil.deg D)), by field_simp⟩
    refine ⟨Weil.wt D + (d - Weil.deg D) * z ^ 2, fun u => ?_⟩
    rw [hD.pairing_eq, show exp u = exp (u / 2) * exp (u / 2) by rw [← exp_add, add_halves]]
    linear_combination (abs_le.1 (hI u)).1 + exp (u / 2) * hz + mul_nonneg room.le (sq_nonneg (exp (u / 2) - z))
  obtain ⟨C, pos, h₁, h₂, h₃⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop B).and
    ((eventually_ge_atTop (Weil.wt c)).and (eventually_ge_atTop (d * exp R + M * (exp R + 1)))))).exists
  refine ⟨C, pos, fun h v => ⟨h.slopesGE_of_le_null (hD.isSmooth.translate v) (fun u => h0 (u - v)) (hc.translate v)
    (fun _ => le _) (by simp; linarith) (by grw [Weil.wt_translate, h₂, mul_comm]) fun u => ?_, ?_⟩⟩
  · grw [Weil.pairing_translate, hB, h₁, exp_sub]
    exact le_of_eq (by field_simp)
  refine (h.slopes_top_base (a := v - R) (a' := R + v) (b := M * (exp (R + v) + exp v)) (hD.isSmooth.translate v)
    (fun u => h0 (u - v)) (by simpa) fun u hu => ?_).2.mono (by grw [← h₃, exp_add]; linarith)
  obtain ⟨l, r⟩ := abs_lt.1 (not_le.1 (mt (zero (u - v)) hu))
  exact ⟨⟨by linarith, by linarith⟩, by grw [bound, show u ≤ R + v by linarith]⟩

end FontaineMazurTheory.Cover
