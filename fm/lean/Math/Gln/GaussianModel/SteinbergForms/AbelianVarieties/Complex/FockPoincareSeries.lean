import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.HermitianForms
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.CauchyEntireFunctions

noncomputable section
namespace SteinbergForms.Abelian
open Matrix Module MeasureTheory
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] {H : Matrix ι ι ℂ} {L : Submodule ℤ (ι → ℂ)} {f g χ : (ι → ℂ) → ℂ}

variable (H L χ) in
def eigen : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ ∀ a ∈ L, shift H a f = χ a • f}
  zero_mem' := ⟨differentiable_const _, by simp⟩
  add_mem' f g := ⟨f.1.add g.1, fun a h => by rw [map_add, f.2 a h, g.2 a h, smul_add]⟩
  smul_mem' c _ f := ⟨f.1.const_smul c, fun a h => by rw [map_smul, f.2 a h, smul_comm]⟩

variable (H L χ) in
structure IsSemi : Prop where
  norm : ∀ a ∈ L, ‖χ a‖ = 1
  mul : ∀ a ∈ L, ∀ b ∈ L, χ a * χ b = cis (herm H b a).im * χ (a + b)

namespace FockSpace₂

theorem det_real [DecidableEq ι] (S : Matrix ι ι ℂ) : (S.toLin'.restrictScalars ℝ).det = Complex.normSq S.det := by
  rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply]

theorem integral_mulVec [DecidableEq ι] {S : Matrix ι ι ℂ} (n : S.det ≠ 0) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (ι → ℂ) → E} (c : Continuous g) :
    ∫ z, g (S *ᵥ z) = (Complex.normSq S.det)⁻¹ • ∫ z, g z := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f := S.toLin'.restrictScalars ℝ) (by simpa [det_real] using n)
  refine (integral_map (S.toLin'.restrictScalars ℝ).continuous_of_finiteDimensional.aemeasurable c.aestronglyMeasurable).symm.trans ?_
  rw [this, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), det_real, abs_inv, abs_of_nonneg (Complex.normSq_nonneg _)]

open scoped MatrixOrder in
theorem integral_weight_sq [DecidableEq ι] (p : H.PosDef) : ∫ z, weight H z ^ 2 = H.det.re⁻¹ := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have k := integral_mulVec (S := S) (right_ne_zero_of_mul (det_mul _ S ▸ p.det_pos.ne')) (g := fun z => ∏ i, Real.exp (-π * ‖z i‖ ^ 2)) (by fun_prop)
  rw [integral_fintype_prod_volume_eq_prod fun _ (z : ℂ) => Real.exp (-π * ‖z‖ ^ 2), GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos] at k
  convert k using 1
  · congr 1; ext z
    rw [show star S * S = Sᴴ * 1 * S by simp [star_eq_conjTranspose], weight, herm_conj_mul, ← Real.exp_sum, ← Real.exp_nat_mul, ← Finset.mul_sum]
    simp [herm, dotProduct, Complex.sq_norm, Complex.normSq_apply]; ring
  · simp [star_eq_conjTranspose, Complex.normSq_apply]

theorem integrable_weight (p : H.PosDef) : Integrable (weight H) := by
  classical
  have q := p.smul (inv_pos.2 (two_pos (α := ℝ)))
  convert Integrable.of_integral_ne_zero ((integral_weight_sq q).trans_ne (inv_ne_zero (Complex.pos_iff.1 q.det_pos).1.ne')) with z
  simp only [weight, ← Real.exp_nat_mul, real_herm, Complex.re_ofReal_mul]; ring_nf

open Polydisc in
theorem integral_mean [DecidableEq ι] (p : H.PosDef) (d : Differentiable ℂ f) {c} (b : ∀ z, ‖f z‖ * weight H z ≤ c) :
    ∫ z, f z * (weight H z ^ 2 : ℝ) = f 0 * (H.det.re⁻¹ : ℝ) := by
  have := d.continuous
  have k (t) : ∫ z, f (turn t • z) * (weight H z ^ 2 : ℝ) = ∫ z, f z * (weight H z ^ 2 : ℝ) := ?_
  have w (t z) : weight H (turn t • z) = weight H z := ?_
  · have s := integral_integral_swap (μ := volume) (ν := volume) (f := fun t z => f (turn t • z) * (weight H z ^ 2 : ℝ))
      (((integrable_const c).mul_prod (integrable_weight p)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun ⟨t, z⟩ => by
        simpa [sq, mul_assoc, w] using mul_le_mul_of_nonneg_right (b (turn t • z)) (weight_pos H z).le))
    have m (z : ι → ℂ) : ∫ t, f (turn t • z) = f 0 := by simpa using Polydisc.integral_mean (g := fun t => f (t • z)) (by fun_prop)
    simp only [k, integral_mul_const, m, integral_const_mul, integral_complex_ofReal, integral_weight_sq p] at s
    simpa using s
  all_goals have w (z) : weight H (turn t • z) = weight H z := by
              rw [weight, weight, herm_smul_right, herm_smul_left, ← mul_assoc, Complex.conj_mul']; simp
  · exact w z
  · simpa [smul_mulVec, w, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow] using
      integral_mulVec (S := turn t • (1 : Matrix ι ι ℂ)) (by simp) (g := fun z => f z * (weight H z ^ 2 : ℝ)) (by fun_prop)

variable (H) in
def pair (f g : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ := conj (f z * weight H z) * (g z * weight H z)

theorem continuous_pair (a : Differentiable ℂ f) (b : Differentiable ℂ g) : Continuous (pair H f g) := by
  have := a.continuous; have := b.continuous; unfold pair; fun_prop

theorem pair_shift (h : H.IsHermitian) (a z) : pair H (shift H a f) (shift H a g) z = pair H f g (z + a) := by
  simp only [pair, ← shift_apply_zero h, shift_add h, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [mul_mul_mul_comm, Complex.conj_mul']; simp

variable (H) in
def peak (y : ι → ℂ) : (ι → ℂ) → ℂ := shift H (-y) 1

theorem differentiable_peak (y) : Differentiable ℂ (peak H y) := differentiable_shift (differentiable_const 1) _

theorem norm_peak (h : H.IsHermitian) (y z) : ‖peak H y z‖ * weight H z = weight H (z - y) := by rw [peak, norm_shift h]; simp [sub_eq_add_neg]

theorem norm_pair_peak (h : H.IsHermitian) (y z) : ‖pair H (peak H y) f z‖ = weight H (z - y) * (‖f z‖ * weight H z) := by simp [pair, norm_peak h]

theorem integral_peak [DecidableEq ι] (p : H.PosDef) (d : Differentiable ℂ f) {c} (b : ∀ z, ‖f z‖ * weight H z ≤ c) (y) :
    ∫ z, pair H (peak H y) f z = f y * weight H y * (H.det.re⁻¹ : ℝ) := by
  rw [← integral_add_right_eq_self _ y, ← shift_apply_zero p.1, ← integral_mean p (differentiable_shift d y) fun z => (norm_shift p.1 ..).trans_le (b _)]
  congr 1; ext z
  rw [← pair_shift p.1, peak, shift_shift_neg p.1]; simp [pair, -shift_apply]; ring

variable (H L χ) in
def poincare (y z : ι → ℂ) : ℂ := ∑' a : L, (χ a)⁻¹ * shift H a (peak H y) z

theorem finrank_of_kernel {X Y : Type*} [AddCommGroup X] [Module ℂ X] (c : InnerProductSpace.Core ℂ X) [MeasurableSpace Y] {μ : Measure Y} (K : Y → X) {γ : ℝ} (p : 0 < γ)
    (i : Integrable (fun y => (c.inner (K y) (K y)).re) μ) (h : ∀ f, ∫ y, ‖c.inner (K y) f‖ ^ 2 ∂μ = γ * (c.inner f f).re) :
    γ * finrank ℂ X = ∫ y, (c.inner (K y) (K y)).re ∂μ := by
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  have e (f : X) : (c.inner f f).re = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
  simp only [e] at i h ⊢
  have k {n} {b : Fin n → X} (o : Orthonormal ℂ b) : ∫ y, ∑ j, ‖inner ℂ (b j) (K y)‖ ^ 2 ∂μ = γ * n := by
    have e (j) : ∫ y, ‖inner ℂ (b j) (K y)‖ ^ 2 ∂μ = γ := by simp only [norm_inner_symm (b j)]; exact (h (b j)).trans (by simp [o.1])
    rw [integral_finsetSum _ fun j _ => .of_integral_ne_zero ((e j).trans_ne p.ne')]; simp [e, mul_comm]
  have : FiniteDimensional ℂ X := Module.rank_lt_aleph0_iff.1 <| (rank_le (n := ⌊(∫ y, ‖K y‖ ^ 2 ∂μ) / γ⌋₊) fun s l => Nat.le_floor <| by
    let S := Submodule.span ℂ (s : Set X)
    have o := (stdOrthonormalBasis ℂ S).orthonormal.comp_linearIsometry S.subtypeₗᵢ
    rw [le_div_iff₀' p, ← finrank_span_finset_eq_card l, ← k o]
    exact integral_mono_of_nonneg (.of_forall fun _ => by positivity) i (.of_forall fun _ => o.sum_inner_products_le _)).trans_lt Cardinal.natCast_lt_aleph0
  simp only [← k (stdOrthonormalBasis ℂ X).orthonormal, OrthonormalBasis.sum_sq_norm_inner_right]

variable [DiscreteTopology L]

theorem summable_weight (p : H.PosDef) (r : ℝ) : ∃ c : L → ℝ, Summable c ∧ ∀ (a : L) z, ‖z‖ ≤ r → weight H (z + a) ≤ c a := by
  obtain ⟨c, q, l⟩ := exists_le_re_herm p
  refine ⟨fun a => Real.exp (1 / (π * c) + r) * Real.exp (-‖a‖), .mul_left _ ?_, fun a z b => ?_⟩
  · refine ((ZLattice.summable_norm_pow_inv L _ (Nat.lt_succ_self _)).mul_left ((finrank ℤ L + 1).factorial : ℝ)).of_norm_bounded_eventually ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with a n
    have := norm_pos_iff.2 n
    rw [Real.norm_of_nonneg (by positivity), Real.exp_neg, inv_pow, ← div_eq_mul_inv, ← inv_div]
    exact inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp _ this.le _)
  · simp only [weight, ← Real.exp_add, Real.exp_le_exp]
    have : ‖a‖ ≤ ‖z + a‖ + ‖z‖ := by simpa using norm_sub_le (z + a) z
    have : ‖z + a‖ - π / 2 * (c * ‖z + a‖ ^ 2) ≤ 1 / (π * c) := by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (π * c * ‖z + a‖ - 1)]
    nlinarith [l (z + a), Real.pi_pos]

theorem normal (p : H.PosDef) (s : IsSemi H L χ) (y) (r : ℝ) :
    ∃ c : L → ℝ, Summable c ∧ ∀ (a : L) z, ‖z‖ ≤ r → ‖(χ a)⁻¹ * shift H a (peak H y) z‖ ≤ c a := by
  obtain ⟨c, u, b⟩ := summable_weight (L := L) p (r + ‖y‖)
  obtain ⟨e, q, l⟩ := (isCompact_closedBall 0 r).exists_forall_le' continuous_weight.continuousOn fun z _ => weight_pos H z
  refine ⟨_, u.div_const e, fun a z n => ?_⟩
  rw [norm_mul, norm_inv, s.norm _ a.2, inv_one, one_mul, le_div_iff₀ q]
  refine (mul_le_mul_of_nonneg_left (l z (by simpa using n)) (norm_nonneg _)).trans ?_
  rw [norm_shift p.1, norm_peak p.1, add_sub_right_comm]
  exact b a _ (norm_sub_le_of_le n le_rfl)

theorem hasSum_poincare (p : H.PosDef) (s : IsSemi H L χ) (y z) : HasSum (fun a : L => (χ a)⁻¹ * shift H a (peak H y) z) (poincare H L χ y z) :=
  let ⟨_, u, b⟩ := normal p s y ‖z‖; (u.of_norm_bounded fun a => b a z le_rfl).hasSum

theorem poincare_mem (p : H.PosDef) (s : IsSemi H L χ) (y) : poincare H L χ y ∈ eigen H L χ := by
  refine ⟨differentiable_of_hasSum (fun a : L => (differentiable_shift (differentiable_peak y) a).const_mul _) (normal p s y) (hasSum_poincare p s y), fun b m => ?_⟩
  ext z
  refine ((hasSum_poincare p s y (z + b)).mul_left _).unique ?_
  convert ((Equiv.addLeft (⟨b, m⟩ : L)).hasSum_iff.2 (hasSum_poincare p s y z)).mul_left (χ b) using 1
  ext a
  have n {a} (m : a ∈ L) : χ a ≠ 0 := fun e => by simpa [e] using s.norm a m
  rw [mul_left_comm, ← shift_apply, shift_add p.1]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp, Equiv.coe_addLeft, Submodule.coe_add, ← mul_assoc]
  congr 1
  rw [eq_mul_inv_iff_mul_eq₀ (n (add_mem m a.2)), mul_assoc, ← s.mul b m a a.2, mul_comm (χ b), inv_mul_cancel_left₀ (n a.2)]

variable [IsZLattice ℝ L]

theorem exists_bound (h : H.IsHermitian) (n : ∀ a ∈ L, ‖χ a‖ = 1) (m : f ∈ eigen H L χ) : ∃ c, ∀ z, ‖f z‖ * weight H z ≤ c := by
  simpa [bddAbove_def] using (IsZLattice.isCompact_range_of_periodic L (fun z => ‖f z‖ * weight H z) (m.1.continuous.norm.mul continuous_weight)
    fun z a k => by rw [← norm_shift h, m.2 a k]; simp [n a k]).bddAbove

local instance instMeasurableVAddSubtypeForallComplexMemSubmoduleInt : MeasurableVAdd L (ι → ℂ) := inferInstanceAs (MeasurableVAdd L.toAddSubgroup _)
local instance instVAddInvariantMeasureSubtypeForallComplexMemSubmoduleIntVolume : VAddInvariantMeasure L (ι → ℂ) volume := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup _ _)

section
variable {D : Set (ι → ℂ)} (p : H.PosDef) (s : IsSemi H L χ) (d : IsAddFundamentalDomain L D) [IsFiniteMeasure (volume.restrict D)]
include p s d

theorem integral_pair_poincare [DecidableEq ι] (b : Bornology.IsBounded D) (m : f ∈ eigen H L χ) (y) :
    ∫ z in D, pair H (poincare H L χ y) f z = f y * weight H y * (H.det.re⁻¹ : ℝ) := by
  obtain ⟨c, l⟩ := exists_bound p.1 s.norm m
  obtain ⟨r, b⟩ := b.exists_norm_le
  obtain ⟨e, u, k⟩ := summable_weight (L := L) p (r + ‖y‖)
  have t : Continuous (pair H (peak H y) f) := continuous_pair (differentiable_peak y) m.1
  have n (z) : ‖pair H (peak H y) f z‖ ≤ weight H (z - y) * |c| := by
    rw [norm_pair_peak p.1]; exact mul_le_mul_of_nonneg_left ((l z).trans (le_abs_self c)) (weight_pos ..).le
  rw [← integral_peak p m.1 l, d.integral_eq_tsum'' _ ((((integrable_weight p).comp_sub_right y).mul_const _).mono' t.aestronglyMeasurable (.of_forall n))]
  refine (hasSum_integral_of_dominated_convergence (F := fun (a : L) z => pair H (peak H y) f (a + z)) (fun a _ => e a * |c|)
    (fun a => Continuous.aestronglyMeasurable (by fun_prop)) (fun a => ?_) (.of_forall fun _ => u.mul_right _) (integrable_const _) (.of_forall fun z => ?_)).tsum_eq.symm
  · filter_upwards [ae_restrict_mem₀ d.nullMeasurableSet] with z h
    refine (n _).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg c))
    rw [add_sub_assoc, add_comm]; exact k a _ (norm_sub_le_of_le (b z h) le_rfl)
  · convert (Complex.hasSum_conj'.2 ((hasSum_poincare p s y z).mul_right (weight H z : ℂ))).mul_right (f z * weight H z) using 1
    swap; rfl
    ext a
    rw [add_comm, ← pair_shift p.1, m.2 a a.2, Complex.inv_eq_conj (s.norm a a.2)]; simp [pair, -shift_apply]; ring

theorem trace : ∫ y in D, poincare H L χ y y * weight H y = volume.real D := by
  classical
  obtain ⟨c, u, k⟩ := summable_weight (L := L) p 0
  refine (hasSum_integral_of_dominated_convergence (F := fun (a : L) y => (χ a)⁻¹ * weight H a * cis (2 * (herm H a y).im)) (fun a _ => c a)
    (fun a => Continuous.aestronglyMeasurable (by fun_prop)) (fun a => .of_forall fun y => by simpa [s.norm a a.2] using k a 0)
    (.of_forall fun _ => u) (integrable_const _) (.of_forall fun y => ?_)).unique ?_
  · convert (hasSum_poincare p s y y).mul_right (weight H y : ℂ) using 1
    ext a
    rw [mul_assoc _ (shift H _ _ _), ← shift_apply_zero p.1, shift_comm p.1, peak, shift_shift_neg p.1, Pi.smul_apply, shift_apply_zero p.1]; simp; ring
  convert hasSum_ite_eq (0 : L) (volume.real D : ℂ) with a
  split_ifs with e
  · have n : χ 0 ≠ 0 := fun e => by simpa [e] using s.norm 0
    have : χ 0 = 1 := by simpa [n] using s.mul 0 L.zero_mem 0 L.zero_mem
    simp [e, this]
  have q := re_herm_pos p (x := a) (by simpa using e)
  let x := (-(2 * (herm H a a).re)⁻¹) • Complex.I • a.1
  have h : 2 * (herm H a x).im = 1 := by rw [herm_real_right, Complex.im_ofReal_mul, herm_smul_right]; simp; field_simp
  have t := (d.vadd_of_comm x).setIntegral_eq d (f := fun y => cis (2 * (herm H a y).im)) fun b y => by
    have k := (s.mul b b.2 a a.2).symm.trans ((mul_comm ..).trans (s.mul a a.2 b b.2))
    rw [add_comm, mul_left_inj' fun e => by simpa [e] using s.norm _ (add_mem a.2 b.2), im_herm_comm p.1 b, cis_neg_eq_inv] at k
    change cis (2 * (herm H a (b + y)).im) = _
    rw [herm_add_right, Complex.add_im, mul_add, cis_add, two_mul, cis_add]; nth_rw 1 [k]; simp
  rw [← Set.image_vadd, (measurePreserving_vadd x volume).setIntegral_image_emb (measurableEmbedding_const_vadd x)] at t
  simp only [vadd_eq_add, herm_add_right, Complex.add_im, mul_add, cis_add, h, cis_one_eq_neg_one, neg_one_mul, integral_neg, CharZero.neg_eq_self_iff] at t
  rw [integral_const_mul, t, mul_zero]

end

theorem finrank_eigen [DecidableEq ι] (p : H.PosDef) (s : IsSemi H L χ) : finrank ℂ (eigen H L χ) = ZLattice.covolume L * H.det.re := by
  obtain ⟨D, d, b⟩ : ∃ D, IsAddFundamentalDomain L D volume ∧ Bornology.IsBounded (α := ι → ℂ) D :=
    ⟨_, ZLattice.isAddFundamentalDomain (finBasis ℤ L) _, ZSpan.fundamentalDomain_isBounded _⟩
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 b.measure_lt_top.ne
  have q := (Complex.pos_iff.1 p.det_pos).1
  have i (f g : eigen H L χ) : IntegrableOn (pair H f g) D :=
    ((continuous_pair f.2.1 g.2.1).continuousOn.integrableOn_compact b.isCompact_closure).mono_set subset_closure
  have n (f : (ι → ℂ) → ℂ) : (∫ z in D, pair H f f z).re = ∫ z in D, ‖f z * weight H z‖ ^ 2 := by
    simp only [pair, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]
  let K (y) : eigen H L χ := ⟨_, poincare_mem p s y⟩
  let c : PreInnerProductSpace.Core ℂ (eigen H L χ) :=
    { inner f g := ∫ z in D, pair H f g z
      conj_inner_symm f g := by rw [← integral_conj]; simp [pair, mul_comm]
      re_inner_nonneg f := (integral_nonneg fun _ => by positivity).trans_eq (n f).symm
      add_left f g h := by rw [← integral_add (i f h) (i g h)]; simp [pair, add_mul]
      smul_left f g c := by rw [← integral_const_mul]; simp [pair, mul_assoc] }
  have r (y) (f : eigen H L χ) : c.inner (K y) f = _ := integral_pair_poincare p s d b f.2 y
  have v := ZLattice.covolume_eq_measure_fundamentalDomain L _ d
  have t := trace p s d
  have j := (Integrable.of_integral_ne_zero (t.trans_ne (by simpa [v] using (ZLattice.covolume_pos L volume).ne'))).mul_const ((H.det.re⁻¹ : ℝ) : ℂ)
  have k : _ = ∫ y in D, (c.inner (K y) (K y)).re := finrank_of_kernel ⟨c, fun f e => Subtype.ext <| funext fun y => by
      have := InnerProductSpace.Core.inner_mul_inner_self_le (c := c) (K y) f
      rw [e, map_zero, mul_zero, ← c.conj_inner_symm f (K y), Complex.norm_conj, ← sq, sq_nonpos_iff, r] at this
      simpa [q.ne'] using this⟩ K (γ := H.det.re⁻¹ ^ 2) (by positivity) (by simp only [r]; exact j.re) fun f => by
    change ∫ y in D, ‖c.inner (K y) f‖ ^ 2 = _ * (∫ z in D, pair H f f z).re
    rw [n, ← integral_const_mul]; congr 1; ext y; rw [r, norm_mul, mul_pow, mul_comm]; simp
  simp only [r] at k
  replace k := k.trans (integral_re j)
  rw [integral_mul_const, t, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re] at k
  rw [v]; field_simp at k; linarith

theorem det_gram [DecidableEq ι] (p : H.PosDef) {α : Type} [Fintype α] [DecidableEq α] (b : Basis α ℝ (ι → ℂ)) :
    (of fun i j => (herm H (b i) (b j)).im).det = (ZLattice.covolume (.span ℤ (Set.range b)) * H.det.re) ^ 2 := by
  let e := Pi.basis fun _ : ι => Complex.basisOneI
  let e' := e.reindex (e.indexEquiv b)
  have v : volume.real (ZSpan.fundamentalDomain e') = 1 := by
    have : ZSpan.fundamentalDomain e = Set.univ.pi fun _ => Complex.measurableEquivRealProd ⁻¹' Set.Ico 0 1 ×ˢ Set.Ico 0 1 := by
      ext z; simp [e, Sigma.forall, Fin.forall_fin_two]
    rw [ZSpan.fundamentalDomain_reindex, this, Measure.real, volume_pi_pi, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    simp [Measure.volume_eq_prod]
  have g : (imForm H).toMatrix e' = (((-Complex.I • H).toLin'.restrictScalars ℝ).toMatrix e' e')ᵀ := by
    have k (z j) : (herm H z (e j)).im = e.repr ((-Complex.I • H) *ᵥ z) j := by
      obtain ⟨j, k⟩ := j; fin_cases k <;> simp [e, herm, smul_mulVec, neg_mulVec]
    ext i j; rw [transpose_apply, LinearMap.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply, Basis.repr_reindex_apply, e.reindex_apply _ j]; exact k ..
  rw [show (of fun i j => (herm H (b i) (b j)).im) = (imForm H).toMatrix b by ext; simp, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e' b, g,
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain b _), ZSpan.measureReal_fundamentalDomain b _ e', v]
  simp only [det_mul, det_transpose, LinearMap.det_toMatrix, det_real, det_smul, map_mul, map_pow, ← Basis.det_apply]
  simp [mul_pow, Complex.normSq_apply, ← (Complex.pos_iff.1 p.det_pos).2]; ring

end FockSpace₂
end SteinbergForms.Abelian
