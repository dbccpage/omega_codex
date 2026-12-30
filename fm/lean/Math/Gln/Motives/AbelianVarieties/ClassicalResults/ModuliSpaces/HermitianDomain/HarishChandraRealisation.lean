import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaSeriesConvergence

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex
open SiegelFamily (sym siegel)

namespace Chart
variable {g : ℕ}

section
variable {R : Type} [Ring R] [Algebra ℝ R] {j j₀ v f : R}

theorem commute_cayley (h : j * j = -1) (hv : v * (j + j₀) = 1) (hv' : (j + j₀) * v = 1) :
    Commute (j * j₀) f ↔ Commute (v * (j - j₀)) f := by
  have e : 1 - j * j₀ = -(j * (j + j₀)) := by rw [mul_add, h]; abel
  have h1 : (1 - j * j₀) * (v * j) = 1 := by rw [e, neg_mul, mul_assoc, ← mul_assoc _ v, hv', one_mul, h, neg_neg]
  have h2 : (v * j) * (1 - j * j₀) = 1 := by rw [e, mul_neg, mul_assoc, ← mul_assoc j, h, neg_one_mul, mul_neg, hv, neg_neg]
  have h3 : v * (j - j₀) = (2 : ℝ) • (v * j) - 1 := by rw [← hv, two_smul, mul_add, mul_sub]; abel
  constructor
  · intro H
    rw [h3]
    exact ((Commute.units_inv_left (u := ⟨_, _, h1, h2⟩) ((Commute.one_left f).sub_left H)).smul_left _).sub_left (.one_left f)
  · intro H
    have h4 : v * j = (2 : ℝ)⁻¹ • (v * (j - j₀) + 1) := by rw [h3, sub_add_cancel, smul_smul]; simp
    have h5 : Commute (v * j) f := by rw [h4]; exact (H.add_left (.one_left f)).smul_left _
    have h6 : Commute (1 - j * j₀) f := Commute.units_inv_left (u := ⟨_, _, h2, h1⟩) h5
    simpa using (Commute.one_left f).sub_left h6

omit [Algebra ℝ R] in
theorem anticommute_cayley (h : j * j = -1) (h₀ : j₀ * j₀ = -1) (hv : v * (j + j₀) = 1) (hv' : (j + j₀) * v = 1) :
    j₀ * (v * (j - j₀)) = -(v * (j - j₀) * j₀) := by
  have e : j * (j + j₀) = (j + j₀) * j₀ := by rw [mul_add, add_mul, h, h₀, add_comm]
  have h1 : j₀ * v = v * j := by
    calc j₀ * v = v * ((j + j₀) * j₀) * v := by rw [← mul_assoc v, hv, one_mul]
      _ = v * j := by rw [← e, mul_assoc, mul_assoc, hv', mul_one]
  rw [← mul_assoc, h1, mul_assoc, mul_assoc, ← mul_neg, mul_sub, sub_mul, h, h₀, neg_sub]

theorem commute_mul {Z : R} (h : j₀ * Z = -(Z * j₀)) (h1 : Commute Z f) (h2 : Commute Z (j₀ * f - f * j₀)) :
    Commute (Z * j₀) f := by
  have e1 : Z * (j₀ * f - f * j₀) = Z * j₀ * f - f * (Z * j₀) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, h1.eq, mul_assoc f]
  have e2 : (j₀ * f - f * j₀) * Z = -(Z * j₀ * f - f * (Z * j₀)) := by
    rw [sub_mul, mul_assoc, ← h1.eq, ← mul_assoc, mul_assoc f, h, neg_mul, mul_neg]; abel
  have e3 : (2 : ℝ) • (Z * j₀ * f - f * (Z * j₀)) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 (e1.symm.trans (h2.eq.trans e2))
  exact sub_eq_zero.1 ((smul_eq_zero.1 e3).resolve_left two_ne_zero)
end

abbrev cm {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix

theorem commute_parts {n : Type} [Fintype n] [DecidableEq n] (a b f : Matrix n n ℝ) :
    Commute (cm a + I • cm b) (cm f) ↔ Commute a f ∧ Commute b f := by
  refine ⟨fun H => ?_, fun H => (H.1.map cm).add_left ((H.2.map cm).smul_left _)⟩
  have e := H.eq
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at e
  generalize_proofs at e
  constructor
  · ext i k
    have := congrArg re (congrFun (congrFun e i) k)
    generalize a * f = x, f * a = y, b * f = z, f * b = w at this ⊢
    simpa using this
  · ext i k
    have := congrArg im (congrFun (congrFun e i) k)
    generalize a * f = x, f * a = y, b * f = z, f * b = w at this ⊢
    simpa using this

def mat : sym g →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ := (sym g).subtype

theorem mat_apply (τ : sym g) (i k) : mat τ i k = τ.1 i k := rfl

theorem mat_injective : Function.Injective (mat (g := g)) := Subtype.val_injective

def bar (τ : sym g) : sym g := ⟨fun i k => (starRingEnd ℂ) (τ.1 i k), fun i k => congrArg _ (τ.2 i k)⟩

def inv (τ : sym g) : sym g := ⟨fun i k => (mat τ)⁻¹ i k, fun i k => by
  have h : (mat τ)ᵀ = mat τ := by ext i k; exact τ.2 k i
  have := transpose_nonsing_inv (mat τ)
  rw [h] at this
  exact congrFun (congrFun this k) i⟩

theorem mat_inv (τ : sym g) : mat (inv τ) = (mat τ)⁻¹ := rfl

theorem inv_inv {τ : sym g} (h : (mat τ).det ≠ 0) : inv (inv τ) = τ :=
  mat_injective (nonsing_inv_nonsing_inv _ h.isUnit)

theorem det_inv {τ : sym g} (h : (mat τ).det ≠ 0) : (mat (inv τ)).det ≠ 0 :=
  (isUnit_nonsing_inv_det _ h.isUnit).ne_zero

theorem analyticAt_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : E → Matrix (Fin g) (Fin g) ℂ} {x : E}
    (h : ∀ i k, AnalyticAt ℂ (fun y => M y i k) x) : AnalyticAt ℂ (fun y => (M y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem analyticAt_entry (τ : sym g) (i k) : AnalyticAt ℂ (fun y : sym g => mat y i k) τ :=
  (((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => Fin g → ℂ) i)).comp
    (sym g).subtypeL).analyticAt τ

theorem analyticAt_inv {τ : sym g} (h : (mat τ).det ≠ 0) : AnalyticAt ℂ inv τ := by
  obtain ⟨p, hp⟩ := (sym g).subtype.exists_leftInverse_of_injective (sym g).ker_subtype
  have e : inv = p.toContinuousLinearMap ∘ fun y : sym g => (inv y).1 := funext fun y => (LinearMap.congr_fun hp _).symm
  rw [e]
  refine (ContinuousLinearMap.analyticAt _ _).comp (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun k => ?_)
  have e' (y : sym g) : (inv y).1 i k = ((mat y).det)⁻¹ * ((mat y).updateRow k (Pi.single i 1)).det := by
    show (mat y)⁻¹ i k = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  simp only [e']
  refine ((analyticAt_det (analyticAt_entry τ)).inv h).mul (analyticAt_det fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, analyticAt_entry τ _ _]

def q (τ : sym g) (w : Fin g → ℂ) : ℝ := (star w ⬝ᵥ mat τ *ᵥ w).im

theorem q_eq (τ : sym g) (w : Fin g → ℂ) : q τ w =
    ∑ i, ∑ k, (w i).re * (τ.1 i k).im * (w k).re + ∑ i, ∑ k, (w i).im * (τ.1 i k).im * (w k).im := by
  have e : ∑ i, ∑ k, (w i).re * (τ.1 i k).re * (w k).im = ∑ i, ∑ k, (w i).im * (τ.1 i k).re * (w k).re := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [τ.2 k i]; ring
  have e' : q τ w = ∑ i, ∑ k, ((w i).re * (τ.1 i k).im * (w k).re + (w i).im * (τ.1 i k).im * (w k).im +
      ((w i).re * (τ.1 i k).re * (w k).im - (w i).im * (τ.1 i k).re * (w k).re)) := by
    simp only [q, dotProduct, mulVec, Finset.mul_sum, im_sum, mat_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp; ring
  simp only [e', Finset.sum_add_distrib, Finset.sum_sub_distrib, e, sub_self, add_zero]

theorem mem_iff_q {τ : sym g} : τ ∈ siegel g ↔ ∀ w, w ≠ 0 → 0 < q τ w := by
  constructor
  · intro h w hw
    have h' (a : Fin g → ℝ) : 0 ≤ ∑ i, ∑ k, a i * (τ.1 i k).im * a k := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exact (h a ha).le
    rw [q_eq]
    by_cases ha : (fun i => (w i).re) = 0
    · refine add_pos_of_nonneg_of_pos (h' fun i => (w i).re) (h (fun i => (w i).im) fun hb => hw ?_)
      ext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    · exact add_pos_of_pos_of_nonneg (h _ ha) (h' fun i => (w i).im)
  · intro h a ha
    have := h (fun i => a i) fun hb => ha (funext fun i => ofReal_eq_zero.1 (congrFun hb i))
    simpa [q_eq] using this

theorem q_nonneg {τ : sym g} (h : τ ∈ siegel g) (w) : 0 ≤ q τ w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [q]
  · exact (mem_iff_q.1 h w hw).le

theorem q_add (τ σ : sym g) (w) : q (τ + σ) w = q τ w + q σ w := by simp [q, add_mulVec]

theorem q_bar (τ : sym g) (w) : q (bar τ) w = -q τ w := by simp [q_eq, bar, add_comm]

theorem q_comb (τ : sym g) (a b : Fin g → ℂ) {s t : ℝ} (h : s + t = 1) :
    q τ ((s : ℂ) • a + (t : ℂ) • b) = s * q τ a + t * q τ b - s * t * q τ (a - b) := by
  obtain rfl : t = 1 - s := by linarith
  simp only [q_eq, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp; ring

theorem det_ne {τ : sym g} (h : τ ∈ siegel g) : (mat τ).det ≠ 0 := fun h0 => by
  obtain ⟨w, hw, e⟩ := exists_mulVec_eq_zero_iff.2 h0
  simpa [q, e] using mem_iff_q.1 h w hw

theorem det_sub {τ τ₀ : sym g} (h : τ ∈ siegel g) (h₀ : τ₀ ∈ siegel g) : (mat (τ - bar τ₀)).det ≠ 0 := by
  refine det_ne (mem_iff_q.2 fun w hw => ?_)
  have := q_add (τ - bar τ₀) (bar τ₀) w
  rw [sub_add_cancel, q_bar] at this
  linarith [mem_iff_q.1 h w hw, mem_iff_q.1 h₀ w hw]

def dom (τ₀ : sym g) : Set (sym g) := {l | (mat l).det ≠ 0 ∧ inv l + bar τ₀ ∈ siegel g}

theorem isOpen_dom (τ₀ : sym g) : IsOpen (dom τ₀) := by
  refine isOpen_iff_mem_nhds.2 fun l hl => Filter.inter_mem ((analyticAt_det (analyticAt_entry l)).continuousAt.eventually_ne hl.1) ?_
  exact ((analyticAt_inv hl.1).continuousAt.add continuousAt_const).preimage_mem_nhds (SiegelFamily.ThetaSeriesConvergence.isOpen_siegel.mem_nhds hl.2)

theorem mem_dom {τ₀ l : sym g} : l ∈ dom τ₀ ↔ ∀ v, v ≠ 0 → q τ₀ (mat l *ᵥ v) < (star (mat l *ᵥ v) ⬝ᵥ v).im := by
  have key (h : (mat l).det ≠ 0) (v) : q (inv l + bar τ₀) (mat l *ᵥ v) = (star (mat l *ᵥ v) ⬝ᵥ v).im - q τ₀ (mat l *ᵥ v) := by
    rw [q_add, q_bar, q, mat_inv, mulVec_mulVec, nonsing_inv_mul _ h.isUnit, one_mulVec, sub_eq_add_neg]
  constructor
  · rintro ⟨h, h'⟩ v hv
    rw [← sub_pos, ← key h]
    exact mem_iff_q.1 h' _ fun e => h (exists_mulVec_eq_zero_iff.1 ⟨v, hv, e⟩)
  · intro H
    have h : (mat l).det ≠ 0 := fun h0 => by
      obtain ⟨w, hw, e⟩ := exists_mulVec_eq_zero_iff.2 h0
      simpa [q, e] using H w hw
    refine ⟨h, mem_iff_q.2 fun w hw => ?_⟩
    have e : mat l *ᵥ (mat l)⁻¹ *ᵥ w = w := by rw [mulVec_mulVec, mul_nonsing_inv _ h.isUnit, one_mulVec]
    rw [← e, key h, sub_pos]
    exact H _ fun e' => hw (by rw [← e, e', mulVec_zero])

theorem convex_dom {τ₀ : sym g} (h₀ : τ₀ ∈ siegel g) {l l' : sym g} (hl : l ∈ dom τ₀) (hl' : l' ∈ dom τ₀) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) : (s : ℂ) • l + (t : ℂ) • l' ∈ dom τ₀ := by
  refine mem_dom.2 fun v hv => ?_
  have h1 := mem_dom.1 hl v hv
  have h2 := mem_dom.1 hl' v hv
  rw [map_add, map_smul, map_smul, add_mulVec, smul_mulVec, smul_mulVec, q_comb _ _ _ h]
  generalize mat l *ᵥ v = a, mat l' *ᵥ v = b at h1 h2 ⊢
  have e : (star ((s : ℂ) • a + (t : ℂ) • b) ⬝ᵥ v).im = s * (star a ⬝ᵥ v).im + t * (star b ⬝ᵥ v).im := by simp
  rw [e]
  linarith [mul_lt_mul_of_pos_left h1 hs, mul_lt_mul_of_pos_left h2 ht, mul_nonneg (mul_pos hs ht).le (q_nonneg h₀ (a - b))]

def PeriodMatrix₂ (τ : sym g) : Matrix (Fin g) (HomologyBasisIndex g) ℂ := fromCols (mat τ) 1

def PeriodKernelBasis (τ : sym g) : Matrix (HomologyBasisIndex g) (Fin g) ℂ := fromRows 1 (-mat τ)

theorem Pm_mul_Km_eq_sub (τ σ : sym g) : PeriodMatrix₂ τ * PeriodKernelBasis σ = mat (τ - σ) := by
  rw [PeriodMatrix₂, PeriodKernelBasis, fromCols_mul_fromRows, map_sub]; simp [sub_eq_add_neg]

theorem exists_cx_add_I_eq_mul {τ : sym g} (h : τ ∈ siegel g) : ∃ y : Matrix (Fin g) (Fin g) ℂ, y * mat (τ - bar τ) = (2 * I) • 1 ∧
    cm (cx τ) + I • 1 = PeriodKernelBasis (bar τ) * y * PeriodMatrix₂ τ := by
  set X : Matrix (Fin g) (Fin g) ℝ := .of fun i j => (τ.1 i j).re with hX
  set Y : Matrix (Fin g) (Fin g) ℝ := .of fun i j => (τ.1 i j).im with hY
  have hd : Y.det ≠ 0 := fun h0 => by
    obtain ⟨w, hw, e⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 : w ⬝ᵥ Y *ᵥ w = ∑ i, ∑ j, w i * (τ.1 i j).im * w j := by
      simp only [dotProduct, mulVec, Finset.mul_sum, hY, of_apply, mul_assoc]
    have := h w hw
    rw [← h1, e] at this
    simp at this
  have e1 : mat τ = cm X + I • cm Y := by
    ext i k; apply Complex.ext <;> simp [mat_apply, hX, hY]
  have e2 : mat (bar τ) = cm X - I • cm Y := by
    ext i k; apply Complex.ext <;> simp [mat_apply, hX, hY, bar]
  have e3 : cm Y⁻¹ * cm Y = 1 := by rw [← map_mul, nonsing_inv_mul _ hd.isUnit, map_one]
  have e4 : cm Y * cm Y⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ hd.isUnit, map_one]
  have e5 : cm (cx τ) = fromBlocks (cm (Y⁻¹ * X)) (cm Y⁻¹) (cm (-Y - X * Y⁻¹ * X)) (cm (-(X * Y⁻¹))) := by
    ext (i | i) (k | k) <;> rfl
  refine ⟨cm Y⁻¹, ?_, ?_⟩
  · rw [map_sub, e1, e2, add_sub_sub_cancel, ← add_smul, mul_smul_comm, e3, two_mul]
  · rw [e5, PeriodKernelBasis, PeriodMatrix₂, fromRows_mul, fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add, e1, e2]
    simp only [map_mul, map_neg, map_sub]
    generalize cm X = x, cm Y = y, cm Y⁻¹ = z at e3 e4
    have e6 : x * z * y = x := by rw [mul_assoc, e3, mul_one]
    congr 1
    · simp [mul_add, e3]
    · simp
    · simp only [neg_sub, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, e4, e6, one_mul, smul_zero, add_zero, smul_sub, smul_smul,
        I_mul_I, neg_smul, one_smul]
      abel
    · simp only [neg_sub, sub_mul, smul_mul_assoc, e4, mul_one]; abel

def proj (τ₀ τ : sym g) : Mx g ℂ := PeriodKernelBasis (bar τ₀) * mat (inv (τ - bar τ₀)) * PeriodMatrix₂ τ

theorem add_mul_proj {τ τ₀ : sym g} (h : τ ∈ siegel g) (h₀ : τ₀ ∈ siegel g) :
    (cm (cx τ) + cm (cx τ₀)) * proj τ₀ τ = cm (cx τ) + I • 1 := by
  obtain ⟨y, -, e⟩ := exists_cx_add_I_eq_mul h
  obtain ⟨y₀, f₀, e₀⟩ := exists_cx_add_I_eq_mul h₀
  have h1 : (cm (cx τ) + I • 1) * proj τ₀ τ = cm (cx τ) + I • 1 := by
    rw [e, proj, Matrix.mul_assoc _ (PeriodMatrix₂ τ), ← Matrix.mul_assoc (PeriodMatrix₂ τ), ← Matrix.mul_assoc (PeriodMatrix₂ τ), Pm_mul_Km_eq_sub, mat_inv,
      mul_nonsing_inv _ (det_sub h h₀).isUnit, Matrix.one_mul]
  have h2 : (cm (cx τ₀) + I • 1) * proj τ₀ τ = (2 * I) • proj τ₀ τ := by
    rw [e₀, proj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (PeriodMatrix₂ τ₀), Pm_mul_Km_eq_sub, Matrix.mul_assoc _ y₀, f₀,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
  rw [add_mul, smul_mul_assoc, one_mul] at h1 h2
  rw [two_mul, add_smul, add_left_inj] at h2
  rw [add_mul, h2, h1]

theorem proj_eq {τ τ₀ : sym g} (h : τ ∈ siegel g) (h₀ : τ₀ ∈ siegel g) :
    proj τ₀ τ = PeriodKernelBasis (bar τ₀) * fromCols (1 : Matrix (Fin g) (Fin g) ℂ) 0 + PeriodKernelBasis (bar τ₀) * mat (inv (τ - bar τ₀)) * PeriodMatrix₂ (bar τ₀) := by
  have e : PeriodMatrix₂ τ = fromCols (mat (τ - bar τ₀)) 0 + PeriodMatrix₂ (bar τ₀) := by
    ext i (k | k) <;> simp [PeriodMatrix₂]
  rw [proj, e, Matrix.mul_add, Matrix.mul_assoc _ _ (fromCols _ _), mul_fromCols, mat_inv,
    nonsing_inv_mul _ (det_sub h h₀).isUnit, Matrix.mul_zero]

def nil (τ₀ : sym g) : sym g →ₗ[ℂ] Mx g ℂ where
  toFun l := PeriodKernelBasis (bar τ₀) * mat l * PeriodMatrix₂ (bar τ₀)
  map_add' a b := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' a b := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem nil_eq {τ τ₀ : sym g} (h : τ ∈ siegel g) (h₀ : τ₀ ∈ siegel g) (s₀ : cx τ₀ * cx τ₀ = -1) {v : Mx g ℝ}
    (hv : v * (cx τ + cx τ₀) = 1) : (2 : ℂ) • nil τ₀ (inv (τ - bar τ₀) - inv (τ₀ - bar τ₀)) =
      cm (v * (cx τ - cx τ₀)) + I • cm (v * (cx τ - cx τ₀) * cx τ₀) := by
  have e : nil τ₀ (inv (τ - bar τ₀) - inv (τ₀ - bar τ₀)) = proj τ₀ τ - proj τ₀ τ₀ := by
    rw [map_sub, proj_eq h h₀, proj_eq h₀ h₀, add_sub_add_left_eq_sub]; rfl
  have h1 := add_mul_proj h h₀
  have h2 := add_mul_proj h₀ h₀
  have h3 := congrArg cm s₀
  have h4 := congrArg cm hv
  rw [e]
  simp only [map_mul, map_add, map_sub, map_neg, map_one] at h3 h4 ⊢
  generalize cm (cx τ) = j, cm (cx τ₀) = j₀, cm v = u, proj τ₀ τ = E, proj τ₀ τ₀ = E₀ at h1 h2 h3 h4
  have h5 : (2 : ℂ) • E₀ = 1 - I • j₀ := by
    have := congrArg (j₀ * ·) h2
    simp only [← mul_assoc, mul_add, h3, mul_smul_comm, mul_one, add_mul, neg_mul, one_mul] at this
    rw [two_smul, ← neg_inj, neg_add, this]; abel
  have h6 : (j + j₀) * ((2 : ℂ) • (E - E₀)) = (j - j₀) + I • ((j - j₀) * j₀) := by
    rw [smul_sub, h5, mul_sub, mul_smul_comm, h1, two_smul]
    simp only [mul_sub, sub_mul, add_mul, mul_smul_comm, mul_one, h3, smul_add, smul_sub, smul_neg]
    abel
  rw [← one_mul (_ • (E - E₀)), ← h4, mul_assoc, h6, mul_add, mul_smul_comm, mul_assoc]

def tangent (D : Datum g) : Submodule ℂ (sym g) where
  carrier := {l | ∀ f ∈ D.𝒜, Commute (nil D.τ₀ l) (cm (rat ℝ f))}
  add_mem' ha hb f hf := by rw [map_add]; exact (ha f hf).add_left (hb f hf)
  zero_mem' f _ := by rw [map_zero]; exact .zero_left _
  smul_mem' c _ h f hf := by rw [map_smul]; exact (h f hf).smul_left _

theorem mem_X (hC : SiegelSpaceComplexStructures) (D : Datum g) {τ : sym g} (h : τ ∈ siegel g) :
    τ ∈ D.X ↔ inv (τ - bar D.τ₀) - inv (D.τ₀ - bar D.τ₀) ∈ tangent D := by
  have p := ((hC g).1 τ h).2
  have p₀ := ((hC g).1 _ D.mem).2
  have hd : (cx τ + cx D.τ₀).det ≠ 0 := fun h0 => by
    obtain ⟨w, hw, e⟩ := exists_mulVec_eq_zero_iff.2 h0
    have := add_pos (p.pos w hw) (p₀.pos w hw)
    rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, e] at this
    simp at this
  have hv := nonsing_inv_mul _ hd.isUnit
  have hv' := mul_nonsing_inv _ hd.isUnit
  have e := nil_eq h D.mem p₀.sq hv
  constructor
  · rintro ⟨-, H⟩ f hf
    have H' (f) (hf : f ∈ D.𝒜) := (commute_cayley p.sq hv hv').1 (H f hf)
    have H'' (x) (hx : x ∈ Submodule.span ℝ (rat ℝ '' (D.𝒜 : Set (Mx g ℚ)))) : Commute ((cx τ + cx D.τ₀)⁻¹ * (cx τ - cx D.τ₀)) x := by
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨f, hf, rfl⟩ := hx; exact H' f hf
      | zero => exact .zero_right _
      | add x y _ _ a b => exact a.add_right b
      | smul c x _ a => exact a.smul_right c
    have := (commute_parts _ _ _).2 ⟨H' f hf, commute_mul (anticommute_cayley p.sq p₀.sq hv hv') (H' f hf) (H'' _ (D.lie f hf))⟩
    rw [← e] at this
    have := this.smul_left (2 : ℂ)⁻¹
    rwa [inv_smul_smul₀ two_ne_zero] at this
  · refine fun H => ⟨h, fun f hf => (commute_cayley p.sq hv hv').2 ?_⟩
    have := (H f hf).smul_left (2 : ℂ)
    rw [e] at this
    exact ((commute_parts _ _ _).1 this).1

end Chart

open Chart in
theorem stChart (hC : SiegelSpaceComplexStructures) : StChart := fun g D => by
  let b := (Module.finBasis ℂ (tangent D)).equivFun
  let ι := (tangent D).subtype ∘ₗ b.symm.toLinearMap
  obtain ⟨ρ, hρ⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.symm.injective))
  have hι (x) : AnalyticAt ℂ (fun x => ι x + inv (D.τ₀ - bar D.τ₀)) x := (ι.toContinuousLinearMap.analyticAt x).add analyticAt_const
  have left : Set.LeftInvOn (fun τ => ρ (inv (τ - bar D.τ₀) - inv (D.τ₀ - bar D.τ₀)))
      (fun x => inv (ι x + inv (D.τ₀ - bar D.τ₀)) + bar D.τ₀) {x | ι x + inv (D.τ₀ - bar D.τ₀) ∈ dom D.τ₀} := fun x hx => by
    show ρ _ = x
    rw [add_sub_cancel_right, Chart.inv_inv hx.1, add_sub_cancel_right]
    exact LinearMap.congr_fun hρ x
  refine ⟨⟨_, _, _, _, (isOpen_dom _).preimage (continuous_iff_continuousAt.2 fun x => (hι x).continuousAt), ?_, fun x hx => ?_,
    fun τ hτ => ?_, ⟨fun x hx => ?_, left.injOn, fun τ hτ => ?_⟩, left⟩⟩
  · refine convex_iff_forall_pos.2 fun x hx y hy s t hs ht h => ?_
    have := convex_dom D.mem hx hy hs ht h
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, ← ofReal_add, h, ofReal_one, one_smul, ← map_smul, ← map_smul, ← map_add,
      coe_smul, coe_smul] at this
    exact this
  · exact (AnalyticAt.comp (f := fun x => ι x + inv (D.τ₀ - bar D.τ₀)) (analyticAt_inv hx.1) (hι x)).add analyticAt_const
  · exact (ρ.toContinuousLinearMap.analyticAt _).comp ((AnalyticAt.comp (f := fun τ => τ - bar D.τ₀)
      (analyticAt_inv (det_sub hτ D.mem)) (analyticAt_id.sub analyticAt_const)).sub analyticAt_const)
  · refine (mem_X hC D hx.2).2 ?_
    rw [add_sub_cancel_right, Chart.inv_inv hx.1, add_sub_cancel_right]
    exact (b.symm x).2
  · have e : ι (b ⟨_, (mem_X hC D hτ.1).1 hτ⟩) + inv (D.τ₀ - bar D.τ₀) = inv (τ - bar D.τ₀) := by
      show (b.symm (b _)).1 + _ = _
      rw [b.symm_apply_apply, sub_add_cancel]
    have e' : inv (inv (τ - bar D.τ₀)) + bar D.τ₀ = τ := by rw [Chart.inv_inv (det_sub hτ.1 D.mem), sub_add_cancel]
    refine ⟨b ⟨_, (mem_X hC D hτ.1).1 hτ⟩, ?_, ?_⟩
    · show ι _ + _ ∈ dom _
      rw [e]
      exact ⟨det_inv (det_sub hτ.1 D.mem), e'.symm ▸ hτ.1⟩
    · show inv _ + _ = τ
      rw [e, e']

end AbelianMotives.ClassicalResults₂.HalfTwist₂
