import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.SmoothCutoffs
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.RidgeFunctions

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Rules Motives
open Zeros (Energy Spectrum normSq flowTestFunctions)
open scoped ContDiff RealInnerProductSpace
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {A ψ : Z → ℝ}

def IsSmooth (ψ : Z → ℝ) : Prop := ∃ (σ : Zeros.URep Z) (f : ℝ × (σ.ι → σ.ι → ℂ) → ℝ), ContDiff ℝ ∞ f ∧ ∀ z, ψ z = f (Z.pos z, fun i j => σ.hom z i j)

theorem IsSmooth.continuous : IsSmooth ψ → Continuous ψ := fun ⟨σ, _, d, e⟩ =>
  (d.continuous.comp (Z.continuous_pos.prodMk σ.continuous)).congr fun z => (e z).symm

variable (𝓔) in
def Dual (k : Z → ℝ) : Prop := Continuous k ∧ ∀ B, 𝓔.Fin B → |∫ z, k z * B z| ≤ 1 + 𝓔.E B

variable (A) in
private inductive Tangent (q : (Z → ℝ) → ℝ) : Prop
  | intro (k) : Continuous k → ∫ z, k z * A z = q A → (∀ B, IsOpenProfile B → ∀ a : ℝ, 2 * a * ∫ z, k z * B z ≤ a ^ 2 * q A + q B) → Tangent q

theorem fin_of_dual (G : S.Gives 𝓔) (o : IsOpenProfile A) {r : ℝ} (h : ∀ k, Dual 𝓔 k → |∫ z, k z * A z| ≤ r) : 𝓔.Fin A ∧ 2 * 𝓔.E A ≤ r ^ 2 := by
  have sum {ι : Type} (s : Finset ι) {q : ι → (Z → ℝ) → ℝ} (h : ∀ i, Tangent A (q i)) : Tangent A (∑ i ∈ s, q i) := by
    refine s.sum_induction q (Tangent A) (fun _ _ ⟨k, c, e, l⟩ ⟨k', c', e', l'⟩ => ?_) ⟨0, continuous_const, by simp, by simp⟩ fun i _ => h i
    have add {B} (b : IsOpenProfile B) := integral_add (b.profile.integrable_mul c) (b.profile.integrable_mul c')
    exact ⟨_, c.add c', by simp [add_mul, add o, e, e'], fun B b a => by simp only [Pi.add_apply, add_mul, add b]; linarith [l B b a, l' B b a]⟩
  have one {m : ℝ} (n : 0 ≤ m) {e : Z → ℂ} (c : Continuous e) : Tangent A fun B => m * ‖∫ z, B z • e z‖ ^ 2 := by
    have eq {B} (b : IsOpenProfile B) (x : ℂ) : ∫ z, m * ⟪x, e z⟫ * B z = m * ⟪x, ∫ z, B z • e z⟫ := by
      rw [← integral_inner (by simpa using (toZeros b).isBdd.integrable_exp_mul 0 c), ← integral_const_mul]
      simp only [real_inner_smul_right, mul_assoc, mul_comm (B _)]
    refine ⟨fun z => m * ⟪∫ z, A z • e z, e z⟫, by fun_prop, by rw [eq o, real_inner_self_eq_norm_sq], fun B b a => ?_⟩
    have := (sq_nonneg _).trans_eq (norm_sub_sq_real (a • ∫ z, A z • e z) (∫ z, B z • e z))
    rw [real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
    rw [eq b]; linear_combination m * this
  have term (π : (Z → ℂ) × ℝ) : Tangent A fun B => S.m π.1 π.2 * normSq π.1 π.2 B := by
    by_cases z : S.m π.1 π.2 = 0; · exact ⟨0, continuous_const, by simp [z], by simp [z]⟩
    obtain ⟨σ, -, e⟩ := S.irr z
    obtain ⟨k, c, a, b⟩ := sum .univ fun i => sum .univ fun j => one (S.zero_le_m π.1 π.2)
      (e := fun z => Complex.exp ((1 / 2 + π.2 * Complex.I) * Z.pos z) * σ.hom z i j) (.mul (by fun_prop) (σ.continuous.matrix_elem i j))
    have eq {B} (b : IsOpenProfile B) := e ▸ σ.normSq_eq_sum π.2 (toZeros b).isBdd
    exact ⟨k, c, a.trans (by simp [eq o, σ.hat_apply, Finset.mul_sum, mul_assoc]), fun B p a => (b B p a).trans_eq (by simp [eq o, eq p, σ.hat_apply, Finset.mul_sum, mul_assoc])⟩
  have n {A} (o : IsOpenProfile A) (π : (Z → ℂ) × ℝ) : 0 ≤ S.m π.1 π.2 * normSq π.1 π.2 A := by obtain ⟨_, -, -, h⟩ := term π; simpa using h A o 0
  have le (s : Finset ((Z → ℂ) × ℝ)) : ∑ π ∈ s, S.m π.1 π.2 * normSq π.1 π.2 A ≤ r ^ 2 := by
    obtain ⟨k, c, e, l⟩ := sum s term
    simp only [Finset.sum_apply] at e l
    have p := Finset.sum_nonneg (s := s) fun π _ => n o π
    generalize ∑ π ∈ s, S.m π.1 π.2 * normSq π.1 π.2 A = T at *
    refine (Real.sqrt_le_iff.1 ((le_abs_self _).trans (le_of_eq_of_le ?_ (h (fun z => (√T)⁻¹ * k z) ⟨by fun_prop, fun B b => ?_⟩)))).2 <;>
      simp only [mul_assoc, integral_const_mul]
    · rw [e, inv_mul_eq_div, Real.div_sqrt]
    have o := isOpen_of_fin b
    have : (√T)⁻¹ ^ 2 * T ≤ 1 := by simpa [p] using inv_mul_le_one
    rw [abs_le]; constructor <;> linarith [l B o (√T)⁻¹, l B o (-(√T)⁻¹), sum_le_hasSum s (fun π _ => n o π) (G.hasSum b)]
  have f := G.fin (toZeros o) (summable_of_sum_le (n o) le)
  exact ⟨f, hasSum_le_of_sum_le (G.hasSum f) le⟩

theorem energy_sup_le {B W : Z → ℝ} (a : 𝓔.Fin A) (b : 𝓔.Fin B) (w : IsProfile W) (top : A ⊔ B ≤ W) : 𝓔.E (A ⊔ B) ≤ 𝓔.E A + 𝓔.E B + 2 * (mass W * comass W) := by
  obtain ⟨sup, inf, (sub : _ - mass _ * comass _ + (_ - mass _ * comass _) ≤ _ - mass _ * comass _ + (_ - mass _ * comass _))⟩ := 𝓔.lattice a b
  have mono {φ} (f : 𝓔.Fin φ) (l : φ ≤ W) := have a := (isOpen_of_fin f).profile
    And.intro (mul_nonneg (mass_nonneg a) (comass_nonneg a)) (mul_le_mul (mass_mono a w l) (comass_mono a w l) (comass_nonneg a) (mass_nonneg w))
  linarith [mono sup top, mono inf (inf_le_sup.trans top), mono a (le_sup_left.trans top), mono b (le_sup_right.trans top), 𝓔.nonneg inf]

theorem fin_indicator_comp_of_contDiff (G : S.Gives 𝓔) {a b : ℝ} (band : 𝓔.Fin (constIndicatorProfile 1 (Z.pos ⁻¹' Ioo a b))) {ι : Type} [Fintype ι] {u : Z → EuclideanSpace ℝ ι}
    (t : ∀ i, (u · i) ∈ flowTestFunctions Z) {f : EuclideanSpace ℝ ι → ℝ} (d : ContDiff ℝ ∞ f) (o : IsOpenProfile ((Z.pos ⁻¹' Ioo a b).indicator (f ∘ u))) :
    𝓔.Fin ((Z.pos ⁻¹' Ioo a b).indicator (f ∘ u)) := by
  set I := Z.pos ⁻¹' Ioo a b
  have cu : Continuous u := (PiLp.continuous_toLp ..).comp (continuous_pi fun i => flowTestFunctions.continuous (t i))
  have ku : HasCompactSupport u := .intro (isCompact_iUnion fun i => flowTestFunctions.compact (t i)) fun z m => by
    ext i; exact image_eq_zero_of_notMem_tsupport (f := (u · i)) fun h => m (mem_iUnion_of_mem i h)
  obtain ⟨R, p, le⟩ := (ku.isCompact_range cu).isBounded.exists_pos_norm_le
  rw [forall_mem_range] at le
  have eq (k g : Z → ℝ) : ∫ z, k z * I.indicator g z = ∫ z in I, g z * k z := by
    rw [← integral_indicator (Z.measurable_pos measurableSet_Ioo)]; simp only [indicator_mul_left, mul_comm (k _), I]
  have int {g : Z → ℝ} (c : Continuous g) : IntegrableOn g I := (c.continuousOn.integrableOn_compact (Z.isCompact_setOf_pos_mem_Icc a b)).mono_set (preimage_mono Ioo_subset_Icc_self)
  have up {k g} (h : Dual 𝓔 k) (f : 𝓔.Fin (I.indicator g)) := eq k g ▸ h.2 _ f
  let c := 1 + 𝓔.E (constIndicatorProfile 1 I)
  have one {k} (h : Dual 𝓔 k) : |∫ z in I, k z| ≤ c := by simpa only [one_mul] using! up h band
  have move {k g : Z → ℝ} {s r : ℝ} (h : Dual 𝓔 k) (cg : Continuous g) (l : |s| ≤ 2 * R) (m : |∫ z in I, (g z + s) * k z| ≤ r) : |∫ z in I, g z * k z| ≤ r + 2 * R * c := by
    have := h.1
    simp only [add_mul] at m; rw [integral_add (int (by fun_prop)) (int (by fun_prop)), integral_const_mul] at m
    grw [← m, ← one h, ← l, ← abs_mul, ← abs_sub, add_sub_cancel_right]
  have coord i : ∃ r, ∀ k, Dual 𝓔 k → |∫ z in I, u z i * k z| ≤ r := by
    obtain ⟨r, q, l⟩ := (((Z.isCompact_setOf_pos_mem_Icc a b).union ku).image Z.continuous_pos).isBounded.exists_pos_norm_le
    let β : ContDiffBump (0 : ℝ) := ⟨r, r + 1, q, lt_add_one r⟩
    have e {z} (m : z ∈ _) : β (Z.pos z) = 1 := β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (l _ (mem_image_of_mem _ m)))
    have m z := abs_le.1 ((PiLp.norm_apply_le (u z) i).trans (le z))
    have n z : 0 ≤ u z i + R * β (Z.pos z) := by
      by_cases j : z ∈ tsupport u
      exacts [by rw [e (.inr j)]; linarith [m z], by simpa [image_eq_zero_of_notMem_tsupport j, p] using β.nonneg]
    refine ⟨_, fun k h => move (s := R) h (flowTestFunctions.continuous (t i)) (by rw [abs_of_pos p]; linarith) (up h ?_)⟩
    convert (𝓔.lattice (G.of_test (add_mem (t i) ((flowTestFunctions Z).smul_mem R (flowTestFunctions.comp_pos β.contDiff β.hasCompactSupport))) n).1
      (𝓔.smul band (add_pos p p).le).1).2.1 using 1; ext z
    by_cases j : z ∈ I
    exacts [by simp [constIndicatorProfile, j, e (.inl ⟨j.1.le, j.2.le⟩), (m z).2], by simp [constIndicatorProfile, j, n]]
  choose r coord using coord
  have W := ((isOpen_of_fin band).smul (t := 2 * R) (by positivity)).profile
  let M := (∑ i, r i + 2 * R * c) ^ 2 + (2 * R) ^ 2 * 𝓔.E (constIndicatorProfile 1 I) + 2 * (mass ((2 * R) • constIndicatorProfile 1 I) * comass ((2 * R) • constIndicatorProfile 1 I))
  obtain ⟨C, H⟩ := exists_le_of_ridges (volume.restrict I) d cu.measurable p le (max c (1 + M + 2 * R * c))
  refine (fin_of_dual G o fun k h => (eq ..).symm ▸ H k (int h.1) (le_max_of_le_left (one h)) fun y l s m => le_max_of_le_right ?_).1
  have cv : Continuous fun z => ⟪y, u z⟫ := continuous_const.inner cu
  have v z := abs_le.1 ((abs_real_inner_le_norm y (u z)).trans ((mul_le_of_le_one_left (norm_nonneg _) l).trans (le z)))
  obtain ⟨A, e⟩ := fin_of_dual (A := I.indicator fun z => ⟪y, u z⟫ + R) (r := ∑ i, r i + 2 * R * c) G (isOpen_strip (cv.add_const R) (fun z => neg_le_iff_add_nonneg.1 (v z).1) a b)
      fun k h => by
    refine (eq ..).symm ▸ move (s := -R) h (cv.add_const R) (by rw [abs_neg, abs_of_pos p]; linarith) ?_
    simp only [add_neg_cancel_right, PiLp.inner_apply, Real.inner_apply, Finset.sum_mul, mul_assoc]
    grw [integral_finsetSum _ fun i _ => int (by have := h.1; fun_prop), Finset.abs_sum_le_sum_abs]
    gcongr with i
    rw [integral_const_mul, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ((PiLp.norm_apply_le y i).trans l)).trans (coord i k h)
  obtain ⟨B, e'⟩ := 𝓔.smul (t := s + R) band (by linarith [m.1])
  have same : (I.indicator fun z => ⟪y, u z⟫ + R) ⊔ (s + R) • constIndicatorProfile 1 I = I.indicator fun z => max (⟪y, u z⟫ - s) 0 + (s + R) :=
    funext fun z => by by_cases j : z ∈ I <;> simp [constIndicatorProfile, j, max_add, ← add_assoc]
  have top := energy_sup_le A B W fun z => by by_cases j : z ∈ I <;> simp [constIndicatorProfile, j, two_mul, m.2, (v z).2]
  have small : |s + R| ≤ 2 * R := abs_le.2 ⟨by linarith only [m.1, p], by linarith only [m.2]⟩
  refine move h ((cv.sub continuous_const).max continuous_const) small ((up h (same ▸ (𝓔.lattice A B).1)).trans ?_)
  have := mul_le_mul_of_nonneg_right (sq_le_sq.2 (small.trans (le_abs_self _))) (𝓔.nonneg band)
  rw [same] at top
  exact add_le_add_right (top.trans (by unfold M; linarith only [this, e, e', 𝓔.nonneg A])) 1

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {C : Motives.Curve D Z} (s : Spectral C)
include s

theorem Spectral.finite_strip (h : IsSmooth ψ) (n : 0 ≤ ψ) (a b : ℝ) : C.energy ((Z.pos ⁻¹' Ioo a b).indicator ψ) ≠ ⊤ := by
  obtain ⟨𝓔, S, G, e⟩ := s
  have o := isOpen_strip h.continuous n a b
  obtain ⟨σ, f, d, eq⟩ := h
  obtain ⟨r, q, l⟩ := (Metric.isBounded_Ioo a b).exists_pos_norm_le
  let β : ContDiffBump (0 : ℝ) := ⟨r, r + 1, q, lt_add_one r⟩
  let u z : EuclideanSpace ℝ (Option (σ.ι × σ.ι × Bool)) := .toLp 2 fun
    | none => β (Z.pos z) * Z.pos z
    | some (i, j, b) => β (Z.pos z) * (Matrix.single j i (if b then -Complex.I else 1) * σ.hom z).trace.re
  let g (x : EuclideanSpace ℝ (Option (σ.ι × σ.ι × Bool))) := f (x none, fun i j => x (some (i, j, false)) • 1 + x (some (i, j, true)) • Complex.I)
  have same : (Z.pos ⁻¹' Ioo a b).indicator ψ = (Z.pos ⁻¹' Ioo a b).indicator (g ∘ u) := indicator_congr fun z m => by
    simp [eq, g, u, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (l _ m)), Matrix.trace_single_mul]
  rw [e _ o, energy_ne_top, same]
  refine fin_indicator_comp_of_contDiff G (energy_ne_top.1 ((e _ (isOpen_strip continuous_const (fun _ => zero_le_one) a b)).symm.trans_ne (C.energy_band a b one_pos))) ?_
    (d.comp (by fun_prop)) (same ▸ o)
  rintro (_ | ⟨i, j, b⟩)
  exacts [flowTestFunctions.comp_pos (β.contDiff.mul contDiff_id) β.hasCompactSupport.mul_right, Submodule.subset_span ⟨β, σ, _, β.contDiff, β.hasCompactSupport, rfl⟩]

theorem Spectral.finite (h : IsSmooth ψ) (o : IsOpenProfile ψ) : C.energy ψ ≠ ⊤ := by
  obtain ⟨r, -, l⟩ := (o.compact.image Z.continuous_pos).isBounded.exists_pos_norm_lt
  exact (indicator_eq_self (s := Z.pos ⁻¹' Ioo (-r) r)).2 (fun z m => abs_lt.1 (l _ ⟨z, subset_tsupport ψ m, rfl⟩)) ▸ s.finite_strip h o.nonneg (-r) r

theorem Spectral.isTint (h : IsSmooth ψ) (n : 0 ≤ ψ) (e : ∀ z t, ψ (z * Z.real t) = ψ z) : C.IsFiniteEnergyCutoff ψ := ⟨h.continuous, n, e, s.finite_strip h n 0 1⟩

theorem Spectral.quadratic {χ φ α} (a : IsOpenProfile χ) (b : IsOpenProfile φ) (c : IsOpenProfile α) :
    C.energy (χ + φ + α) + C.energy χ + C.energy φ + C.energy α = C.energy (χ + φ) + C.energy (χ + α) + C.energy (φ + α) := by
  obtain ⟨𝓔, S, G, e⟩ := s
  have eq {A} (o : IsOpenProfile A) := e A o ▸ two_mul_energy G o
  rw [← ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top]
  simp only [mul_add, eq, a, b, c, IsOpenProfile.add, (a.add b).add c, ← ENNReal.tsum_add]
  refine tsum_congr fun ⟨k, t⟩ => ?_
  by_cases z : S.m k t = 0; · simp [z]
  have n {A} (o : IsOpenProfile A) := mul_nonneg (S.zero_le_m k t) (Zeros.Irr.normSq_nonneg (S.irr z) t (toZeros o).isBdd)
  simp (disch := repeat' first | apply add_nonneg | apply n | assumption | apply IsOpenProfile.add) only [← ENNReal.ofReal_add]
  obtain ⟨σ, -, rfl⟩ := S.irr z
  have sq {A} (o : IsOpenProfile A) := σ.normSq_eq_sum t (toZeros o).isBdd
  have add {A B} (o : IsOpenProfile A) (o' : IsOpenProfile B) s := σ.hat_add s (toZeros o).isBdd (toZeros o').isBdd
  simp only [sq, add, a, b, c, IsOpenProfile.add, (a.add b).add c, ← mul_add, ← Finset.sum_add_distrib, Matrix.add_apply, Complex.sq_norm, Complex.normSq_apply]
  congr! 4; simp; ring

end GaussianFoundations.SlidingFunctions.Curves
