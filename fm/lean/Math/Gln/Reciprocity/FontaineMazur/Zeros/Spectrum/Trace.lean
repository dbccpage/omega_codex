import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.Pairing
import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.IntegerMultiplicities
import Gln.Reciprocity.FontaineMazur.Zeros.Defs

noncomputable section

open MeasureTheory Complex Set
open scoped ContDiff ComplexConjugate

namespace FontaineMazurTheory.Zeros.Spectrum

open Cover (IsTest Form FrobeniusLaw conv reflect)

attribute [local fun_prop] contDiff_ofReal'

variable {K : Type} [Group K] [SheetGroup K] {Q : Form K} {law : FrobeniusLaw K} {e e' : K → ℂ} {D D' g h : ℝ → ℂ}

def damping (u : ℝ) : ℂ := Real.exp (-u / 2)

theorem contDiff_damping : ContDiff ℝ ∞ damping := by unfold damping; fun_prop

variable (Q) in
def complexTrace (e : K → ℂ) (D : ℝ → ℂ) : ℂ :=
  (∫ k, e k) * ((∫ u, D u) + ∫ u, Real.exp u * D u) - complexPairing Q e D

variable (Q) in
def spectral (e : K → ℂ) (g : ℝ → ℂ) : ℂ := complexTrace Q e (damping * g)

theorem hasOrderOne_spectral (h : SeesPrimes Q law) (he : IsSmoothInEntries e) : HasOrderOne (spectral Q e) :=
  ((((hasOrderOne_integral.plus (hasOrderOne_integral.comp_mul (w := fun u => Real.exp u) (by fun_prop))).const_mul (∫ k, e k)).plus
    ((hasOrderOne_complexPairing h he).const_mul (-1))).comp_mul contDiff_damping).congr fun _ => by
      simp [spectral, complexTrace, sub_eq_add_neg]

theorem isCentral_spectral (hg : IsComplexTest g) : IsCentral fun e => spectral Q e g := by
  have h₁ := isCentral_integral (K := K)
  have h₂ := isCentral_complexPairing Q (hg.mul_left contDiff_damping)
  refine ⟨fun he he' => ?_, fun he c => ?_, fun he a => ?_⟩ <;> simp only [spectral, complexTrace]
  · rw [h₁.add he he', h₂.add he he']
    ring
  · rw [h₁.smul he, h₂.smul he]
    ring
  · rw [h₁.conjugate he, h₂.conjugate he]

theorem integrable_reOuter (hD : IsComplexTest D) (he : Continuous e) : Integrable (reOuter D e) :=
  Pt.integrable_iff.2 (hD.integrable.mul_prod (integrable_sheet he)).re

theorem integral_reOuter (hD : IsComplexTest D) (he : Continuous e) : ∫ x, reOuter D e x = ((∫ u, D u) * ∫ k, e k).re := by
  rw [Pt.integral_eq_prod, ← integral_prod_mul]
  exact integral_re (hD.integrable.mul_prod (integrable_sheet he))

theorem re_complexTrace (hD : IsComplexTest D) (he : Continuous e) : (complexTrace Q e D).re = Q.trace (reOuter D e) := by
  rw [complexTrace, mul_comm, add_mul, sub_re, add_re, ← integral_reOuter hD he,
    ← integral_reOuter (D := fun u => Real.exp u * D u) (hD.mul_left (by fun_prop)) he]
  simp only [Form.trace, Cover.deg, Cover.wt, complexPairing, reOuter, mul_assoc, re_ofReal_mul, Pt.freq]

theorem conv_reOuter (hD : IsComplexTest D) (hD' : IsComplexTest D') (he : Continuous e) (y : Pt K) :
    conv (reOuter D e) (reOuter D' e) y =
      (reOuter (lineConv D D') (sheetConvolution e e) y + reOuter (lineConv D (star D')) (sheetConvolution e (star e)) y) / 2 := by
  have test {D'} (h : IsComplexTest D') : IsComplexTest fun u => D u * D' (y.u - u) :=
    ⟨hD.1.mul (h.1.comp (by fun_prop)), hD.2.mul_right⟩
  have continuous {e' : K → ℂ} (h : Continuous e') : Continuous fun k => e k * e' (k⁻¹ * y.sheet) := by fun_prop
  have star : Continuous (star e) := he.star
  rw [reOuter, reOuter, lineConv, lineConv, sheetConvolution, sheetConvolution, ← integral_reOuter (test hD') (continuous he),
    ← integral_reOuter (test hD'.star) (continuous star), ← integral_add (integrable_reOuter (test hD') (continuous he))
    (integrable_reOuter (test hD'.star) (continuous star)), ← integral_div, conv]
  congr with x
  simp [reOuter, neg_add_eq_sub]
  ring

def lift (e : K → ℂ) (g : ℝ → ℂ) : Pt K → ℝ := reOuter (damping * g) e

theorem conv_lift (he : IsProjector e) {c : ℂ} (hc : sheetConvolution e (star e) = c • e) (hg : IsComplexTest g) (hh : IsComplexTest h) :
    conv (lift e g) (lift e h) = lift e ((2⁻¹ : ℂ) • (lineConv g h + c • lineConv g (star h))) := by
  have mul (h) : lineConv (damping * g) (damping * h) = damping * lineConv g h := by
    ext u
    simp only [lineConv, Pi.mul_apply, ← integral_const_mul, mul_mul_mul_comm _ (g _), damping, ← ofReal_mul, ← Real.exp_add]
    congr with v
    ring_nf
  have real : star (damping * h) = damping * star h := by
    rw [star_mul']
    exact congrArg (· * _) (funext fun _ => conj_ofReal _)
  ext y
  rw [lift, lift, conv_reOuter (hg.mul_left contDiff_damping) (hh.mul_left contDiff_damping) he.smooth.continuous, real, mul, mul,
    he.idem, hc]
  simp only [lift, reOuter, ← add_re, ← div_ofNat_re, Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring_nf

theorem reflect_lift (he : IsProjector e) (g : ℝ → ℂ) : reflect (lift e g) = lift e (adj g) := by
  ext x
  simp only [reflect, lift, reOuter, Pi.mul_apply, damping, mul_assoc, re_ofReal_mul, Pt.inv_u, Pt.inv_sheet, he.inv, adj]
  rw [← mul_assoc, Pt.freq, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  · ring_nf
  · simp

theorem lineConv_smul (a b : ℂ) (g h : ℝ → ℂ) : lineConv (a • g) (b • h) = (a * b) • lineConv g h := by
  ext u
  simp only [lineConv, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm a, integral_const_mul]

theorem adj_smul (a : ℂ) (g : ℝ → ℂ) : adj (a • g) = conj a • adj g := funext fun _ => map_mul ..

theorem star_lineConv (g h : ℝ → ℂ) : star (lineConv g h) = lineConv (star g) (star h) := by
  ext u
  simp [lineConv, ← integral_conj]

theorem powerSum_eq {φ : (ℝ → ℂ) → Pt K → ℝ} {P : (ℝ → ℂ) → Prop} (star : reflect (φ g) = φ (adj g)) (hg : P g) (hg' : P (adj g))
    (mul : ∀ {g h}, P g → P h → P (lineConv g h) ∧ conv (φ g) (φ h) = φ (lineConv g h)) (l : ℕ) :
    Q.powerSum (φ g) l = Q.trace (φ (squarePower g l)) / 2 := by
  obtain ⟨hq, eq⟩ := mul hg hg'
  rw [Form.powerSum, squarePower, star, eq]
  generalize lineConv g (adj g) = q at hq
  suffices ∀ n, ∀ {h}, P h → (conv (φ q))^[n] (φ h) = φ ((lineConv q)^[n] h) by rw [this _ hq]
  intro n
  induction n with intro h hh
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, (mul hq hh).2, ih (mul hq hh).1]

variable (sees : SeesPrimes Q law) (symm : ∀ D, IsTest D → Q (reflect D) 1 = Q D 1)
  (theta : ∀ D, IsTest D → ∀ k, 0 ≤ Weil.elementary (Q.powerSum D) k)
include sees symm theta

theorem IsProjector.hasSpectrum (he : IsProjector e) : HasSpectrum (spectral Q e) := by
  have hT := hasOrderOne_spectral sees he.smooth
  have test {g} (hg : IsComplexTest g) : IsTest (lift e g) := isTest_reOuter (hg.mul_left contDiff_damping) he.smooth
  have trace {g} (hg : IsComplexTest g) (z : ℂ) : Q.trace (lift e (z • g)) = (z * spectral Q e g).re := by
    rw [← hT.smul hg]
    exact (re_complexTrace ((hg.smul z).mul_left contDiff_damping) he.smooth.continuous).symm
  have positive {c : ℂ} (hc : sheetConvolution e (star e) = c • e) {q} (hq : IsConvSquare q) : spectral Q e q = ‖spectral Q e q‖ := by
    obtain ⟨g, hg, rfl⟩ := hq
    have hq := hg.lineConv hg.adj
    have hr := hg.lineConv hg.adj.star
    refine Complex.eq_coe_norm_of_nonneg ⟨?_, ?_⟩
    · have first (z : ℂ) := theta _ (test (hg.smul z)) 1
      simp only [Weil.elementary_one, Form.powerSum, Nat.sub_self, Function.iterate_zero_apply, reflect_lift he, adj_smul,
        conv_lift he hc (hg.smul _) (hg.adj.smul _), star_smul, lineConv_smul, smul_smul, trace ((hq.smul _).add (hr.smul _)),
        hT.add (hq.smul _) (hr.smul _), hT.smul hq, hT.smul hr] at first
      have h₁ := first 1
      have h₂ := first I
      simp at h₁ h₂ ⊢
      linarith
    · have reflects {D} (hD : IsTest D) : Q.trace (reflect D) = Q.trace D := by
        rw [Form.trace, Form.trace, symm D hD, add_comm]
        congr 2 <;> refine (integral_inv_eq_self _ _).symm.trans (integral_congr_ae (.of_forall fun x => ?_)) <;>
          simp [reflect, x.frequency_pos₂.ne']
      have := reflects (test (hq.smul I))
      rw [reflect_lift he, adj_smul, adj_square, trace hq, trace hq] at this
      simp at this ⊢
      linarith
  obtain real | complex := he.real_or
  · have hc : sheetConvolution e (star e) = (1 : ℂ) • e := by rw [real, he.idem, one_smul]
    refine hT.hasSpectrum_of_real (positive hc) (fun {g} hg => eq_of_re_mul fun z => ?_) fun g hg eq k => ?_
    · rw [← conj_re (z * conj _), map_mul, conj_conj, ← trace hg, ← trace hg.star]
      congr 1 with x
      have : (e x.sheet).im = 0 := conj_eq_iff_im.1 (congrFun real _)
      simp [lift, reOuter, damping, this, -ofReal_exp]
    · refine (theta _ (test hg) k).trans_eq (Weil.elementary_congr (fun l => ?_) k)
      rw [powerSum_eq (P := fun g => IsComplexTest g ∧ star g = g) (reflect_lift he g) ⟨hg, eq⟩ ⟨hg.adj, congrArg adj eq⟩
        fun a b => ⟨⟨a.1.lineConv b.1, by rw [star_lineConv, a.2, b.2]⟩, by rw [conv_lift he hc a.1 b.1, b.2]; congr 1; module⟩]
      simpa using trace (hg.squarePower (l + 1)) 1
  · have hc : sheetConvolution e (star e) = (0 : ℂ) • e := by rw [complex, zero_smul]
    refine hT.hasSpectrum_of_complex (positive hc) fun g hg k => ?_
    refine (theta _ (test (hg.smul 2)) k).trans_eq (Weil.elementary_congr (fun l => ?_) k)
    rw [powerSum_eq (φ := fun g => lift e ((2 : ℂ) • g)) (P := IsComplexTest) (by rw [reflect_lift he, adj_smul, conj_ofNat]) hg hg.adj
      fun a b => ⟨a.lineConv b, by rw [conv_lift he hc (a.smul 2) (b.smul 2), lineConv_smul]; congr 1; module⟩, trace (hg.squarePower _)]
    simp

theorem hasSpectrum_character {n : Type} [Fintype n] [DecidableEq n] (U : K →* Matrix.unitaryGroup n ℂ) (hU : Continuous U) :
    (IsSmoothInEntries fun k => (U k).1.trace) ∧ (∃ m : ℕ, m = ∫ k, (U k).1.trace) ∧ HasSpectrum (spectral Q fun k => (U k).1.trace) := by
  obtain ⟨R, eq⟩ : ∃ R : K →* EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n, ∀ k, R k = Matrix.toEuclideanCLM (𝕜 := ℂ) (U k).1 :=
    ⟨⟨⟨_, by simp⟩, by simp⟩, fun _ => rfl⟩
  have hR : Continuous R := ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp
    hU.subtype_val).congr fun k => (eq k).symm
  obtain ⟨s, hs, sum⟩ := exists_projectors (W := ⊤) hR (fun k v w => by
    rw [eq, eq, map_inv, Matrix.UnitaryGroup.inv_val, map_star]
    exact ContinuousLinearMap.adjoint_inner_right ..) (by simp)
  have character : (fun k => (U k).1.trace) = coefficient R (⊤ : Submodule ℂ _).starProjection := by
    ext k
    rw [coefficient, Submodule.starProjection_top', mul_one, eq, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  rw [character]
  suffices (∃ m : ℕ, m = (s.map fun e => ∫ k, e k).sum) ∧ HasSpectrum fun g => (s.map fun e => spectral Q e g).sum from
    ⟨isSmoothInEntries_coefficient hR _, this.1.imp fun _ h => h.trans (sum _ isCentral_integral).symm,
      this.2.congr fun hg => sum _ (isCentral_spectral hg)⟩
  clear sum
  induction s with
  | nil => exact ⟨⟨0, by simp⟩, .zero⟩
  | cons e s ih =>
    rw [List.forall_mem_cons] at hs
    obtain ⟨m, hm⟩ := hs.1.exists_integral_eq
    obtain ⟨⟨m', hm'⟩, rest⟩ := ih hs.2
    exact ⟨⟨m + m', by simp [hm, hm']⟩, (hs.1.hasSpectrum sees symm theta).add rest⟩

end FontaineMazurTheory.Zeros.Spectrum
