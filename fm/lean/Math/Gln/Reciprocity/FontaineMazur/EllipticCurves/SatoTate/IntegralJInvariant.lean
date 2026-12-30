import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Statement
import Gln.ForMathlib.Modular.Hecke.Isogeny

noncomputable section

open WeierstrassCurve NumberField Polynomial LaurentSeries Modular
open scoped UpperHalfPlane MatrixGroups
open ZMod (stdAddChar)

namespace FontaineMazurTheory.Elliptic

namespace Multiplier

variable {m : ℕ} [NeZero m]

variable (m) in
def integralUnitLeadingExpansion : Submonoid (ℍ → ℂ) where
  carrier := {f | ∃ φ ∈ coeffSubring (integralClosure ℤ ℂ).toSubring, HasQExpansion m f φ ∧ ∃ u, _root_.IsIntegral ℤ u ∧ u * φ.leadingCoeff = 1}
  one_mem' := ⟨1, one_mem _, (1 : QSeriesFunction m).hasQExpansion, 1, isIntegral_one, by simp⟩
  mul_mem' := by
    rintro f g ⟨φ, hφ, hf, u, hu, eu⟩ ⟨ψ, hψ, hg, v, hv, ev⟩
    exact ⟨_, mul_mem hφ hψ, hf.mul hg, _, hu.mul hv, by rw [HahnSeries.leadingCoeff_mul, mul_mul_mul_comm, eu, ev, one_mul]⟩

theorem leadingCoeff_eq {φ : ℂ⸨X⸩} {n : ℤ} {c : ℂ} (h : StartsWith φ n c) (ne : c ≠ 0) : φ.leadingCoeff = c := by
  rw [HahnSeries.leadingCoeff_eq, h.order_eq ne, h.coeff_eq]

theorem isIntegral_stdAddChar (t : ZMod m) : _root_.IsIntegral ℤ (stdAddChar t) :=
  stdAddChar_eq_pow t ▸ ((isPrimitiveRoot_stdAddChar m).isIntegral (NeZero.pos m)).pow _

theorem exists_expansion {a d : ℕ} (hm : a * d = m) (b : ℤ) : ∃ (F : QSeriesFunction m) (t : ZMod m),
    (∀ τ, F τ = jInvariant (moebiusAct !![(a : ℤ), b; 0, d] τ)) ∧ F.series ∈ coeffSubring (integralClosure ℤ ℂ).toSubring ∧
      StartsWith F.series (-(a * a : ℕ)) (stdAddChar t) := by
  have : NeZero a := ⟨left_ne_zero_of_mul (hm ▸ NeZero.ne m)⟩
  let ψ : ℂ⸨X⸩ := ⟨fun n => (jFunction 1).series.coeff n * stdAddChar (n • (a * b : ZMod m)),
    (jFunction 1).series.isPWO_support.mono (Function.support_mul_subset_left _ _)⟩
  have sum : HasQExpansion m (fun τ => jInvariant (moebiusAct !![(a : ℤ), b; 0, d] τ)) (substXPow (a * a) ψ) := fun τ => by
    rw [hasSum_substXPow_iff, ← coe_jFunction 1]
    refine ((jFunction 1).hasQExpansion _).congr_fun fun n => ?_
    rw [qParam_moebiusAct_upperTriangular (e := a) (M := m) (NeZero.pos a) (by rw [one_mul, hm]), mul_zpow, ← AddChar.map_zsmul_eq_zpow, ← mul_assoc]
  have start : StartsWith ψ (-(1 : ℕ)) (stdAddChar (-((1 : ℕ) : ℤ) • (a * b : ZMod m))) :=
    ⟨fun n lt => mul_eq_zero_of_left ((startsWith_jFunction 1).eq_zero n lt) _, by simp only [ψ, (startsWith_jFunction 1).coeff_eq, one_mul]⟩
  exact ⟨sum.toQSeriesFunction, -(a * b), fun _ => rfl,
    substXPow_mem_coeffSubring _ fun n => mul_mem (levelOneMonomial_mem_coeffSubring _ n) (isIntegral_stdAddChar _),
    by simpa using start.substXPow (a * a)⟩

theorem sub_mem_integralUnitLeadingExpansion (no : ¬IsSquare m) {Z : MatInt} (mem : Z ∈ heckeReps m) :
    (fun τ => jInvariant τ - jInvariant (moebiusAct Z τ)) ∈ integralUnitLeadingExpansion m := by
  obtain ⟨a, b, d, hm, -, rfl⟩ := (mem_heckeReps (NeZero.pos m)).1 mem
  obtain ⟨F, t, eq, integral, lower, top⟩ := exists_expansion hm b
  obtain ⟨lower', top'⟩ := startsWith_jFunction m
  refine ⟨(jFunction m).series - F.series, sub_mem (levelOneMonomial_mem_coeffSubring _) integral,
    fun τ => by simpa [eq] using (jFunction m - F).hasQExpansion τ, ?_⟩
  rcases lt_or_gt_of_ne fun e : m = a * a => no ⟨a, e⟩ with lt | lt
  · have unit : -stdAddChar (-t) * -stdAddChar t = 1 := by simp [← AddChar.map_add_eq_mul]
    refine ⟨_, (isIntegral_stdAddChar (-t)).neg, ?_⟩
    rwa [leadingCoeff_eq (n := -(a * a : ℕ)) ⟨fun n hn => ?_, ?_⟩ (right_ne_zero_of_mul_eq_one unit)]
    · rw [HahnSeries.coeff_sub, top, lower' _ (by omega), zero_sub]
    · rw [HahnSeries.coeff_sub, lower n hn, lower' n (by omega), sub_self]
  · refine ⟨1, isIntegral_one, (one_mul _).trans (leadingCoeff_eq (n := -m) ⟨fun n hn => ?_, ?_⟩ one_ne_zero)⟩
    · rw [HahnSeries.coeff_sub, lower' n hn, lower n (by omega), sub_self]
    · rw [HahnSeries.coeff_sub, top', lower _ (by omega), sub_zero]

theorem isIntegral_of_zero {f : ℍ → ℂ} (mem : f ∈ integralUnitLeadingExpansion m) (invariant : ∀ (g : SL(2, ℤ)) τ, f (g • τ) = f τ) {τ : ℍ} (zero : f τ = 0) :
    _root_.IsIntegral ℤ (jInvariant τ) := by
  obtain ⟨φ, integral, sum, u, hu, unit⟩ := mem
  obtain ⟨a, pole⟩ := exists_poleOrderLE_of_finite m fun _ : Unit => φ
  obtain ⟨P, -, coefficients, eq⟩ := exists_eq_aeval_jFunction (f := sum.toQSeriesFunction) invariant (pole ()) fun n _ => integral n
  have top (P : ℂ[X]) : (P.aeval (jFunction m)).series.leadingCoeff = P.leadingCoeff := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    induction P.roots using Multiset.induction with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul, map_mul, HahnSeries.leadingCoeff_mul, ih, map_sub, aeval_X, aeval_C,
        leadingCoeff_eq (startsWith_jFunction_sub m z) one_ne_zero, one_mul]
  have monic : (C u * P).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by rwa [← top, ← eq])
  have root : (C u * P).eval (jInvariant τ) = 0 := by
    rw [Polynomial.eval_mul, ← coe_jFunction m, ← QSeriesFunction.aeval_apply _ P, ← eq]; exact mul_eq_zero_of_right _ zero
  exact .of_aeval_monic_of_isIntegral_coeff monic (fun e => by simp [monic.natDegree_eq_zero.1 e] at root) (root ▸ isIntegral_zero)
    fun n => coeff_C_mul P ▸ hu.mul (coefficients n)

omit [NeZero m] in
theorem isIntegral_of_fixed {Y : MatInt} {τ : ℍ} (fixed : moebiusAct Y τ = τ) (det : Y.det = m) (no : ¬IsSquare m) :
    _root_.IsIntegral ℤ (jInvariant τ) := by
  have : NeZero m := ⟨fun e => no (e ▸ .zero)⟩
  have pos := NeZero.pos m
  refine isIntegral_of_zero (prod_mem fun Z => sub_mem_integralUnitLeadingExpansion no (Z := Z)) (fun g τ => ?_) ?_
  · simp only [Finset.prod_apply, jInvariant_smul]
    simp only [← moebiusAct_coe g, ← moebiusAct_mul _ (isIsogeny_coe g τ).1]
    exact sum_heckeReps_mul pos (Φ := fun Z => Additive.ofMul (jInvariant τ - jInvariant (moebiusAct Z τ)))
      (fun γ Z e => by simp only [moebiusAct_coe_mul γ (X := Z) (by omega), jInvariant_smul]) g
  · obtain ⟨Z, mem, g, rfl⟩ := exists_eq_mul_heckeReps pos det
    rw [moebiusAct_coe_mul g (det_pos_of_mem_heckeReps mem)] at fixed
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero mem (by rw [← jInvariant_smul g (moebiusAct Z τ), fixed, sub_self])

theorem isIntegral_of_quadratic {τ : ℍ} {a b c : ℤ} (ne : a ≠ 0) (root : a * (τ : ℂ) ^ 2 + b * τ + c = 0) : _root_.IsIntegral ℤ (jInvariant τ) := by
  have fixed (k : ℤ) : moebiusAct !![k - b, -2 * c; 2 * a, k + b] τ = τ := by
    refine .trans (congrArg UpperHalfPlane.ofComplex (div_eq_of_eq_mul (fun e => ?_) ?_)) τ.ofComplex_apply
    · simpa [ne, τ.im_ne_zero] using congrArg Complex.im e
    · simp; linear_combination -2 * root
  have pos : 0 < 4 * a * c - b ^ 2 := by
    obtain ⟨re, im⟩ := Complex.ext_iff.1 root
    simp [sq] at re im
    have mean : 2 * a * τ.re + b = 0 := mul_left_cancel₀ τ.im_ne_zero (by linear_combination im)
    rify
    exact lt_of_lt_of_eq (b := (2 * a * τ.im) ^ 2) (by positivity) (by linear_combination (2 * a * τ.re + b) * mean - 4 * a * re)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le pos.le
  by_cases square : IsSquare n
  · refine isIntegral_of_fixed (m := n + 1) (fixed 1) (by rw [Matrix.det_fin_two_of]; push_cast; linear_combination hn) fun ⟨s, e⟩ => ?_
    obtain ⟨r, rfl⟩ := square
    exact Nat.not_exists_sq (m := r) (Nat.lt_succ_self _) (by rcases r with _ | r <;> [omega; nlinarith]) ⟨s, e.symm⟩
  · exact isIntegral_of_fixed (fixed 0) (by rw [Matrix.det_fin_two_of]; linear_combination hn) square

end Multiplier

theorem HasComplexMultiplier.isIntegral_j {W : WeierstrassCurve ℂ} [W.IsElliptic] {α : ℂ} (h : HasComplexMultiplier W α) : _root_.IsIntegral ℤ W.j := by
  obtain ⟨proper, L, g₂, g₃, keeps⟩ := h
  obtain ⟨τ, eq⟩ := jInvariant_surjective W.j
  obtain ⟨u, ne, four, six⟩ := exists_E₄_E₆_eq eq
  obtain ⟨L', periods, mem⟩ := W.exists_isPeriodPair τ ne four six
  rw [periods.lattice_eq ⟨g₂, g₃⟩] at mem
  have coordinates (z) (hz : z ∈ (periodPair τ).lattice) : ∃ a b : ℤ, a * 1 + b * (τ : ℂ) = α * z :=
    (periodPair τ).mem_lattice.1 ((mem _).1 (mul_left_comm α _ z ▸ keeps _ ((mem z).2 hz)))
  obtain ⟨a, b, one⟩ := coordinates 1 (periodPair τ).ω₁_mem_lattice
  obtain ⟨c, d, two⟩ := coordinates τ (periodPair τ).ω₂_mem_lattice
  exact eq ▸ Multiplier.isIntegral_of_quadratic (a := b) (b := a - d) (c := -c) (fun e => proper a (by simpa [e] using one.symm))
    (by push_cast; linear_combination τ * one - two)

theorem not_hasComplexMultiplier {K : Type} [Field K] {W : WeierstrassCurve (𝓞 K)} (ne : W.Δ ≠ 0) (h : ¬W.Δ ∣ W.c₄ ^ 3) (e : K →+* ℂ) (α : ℂ) :
    ¬HasComplexMultiplier ((W.baseChange K).map e) α := fun multiplier => by
  have : (W.baseChange K).IsElliptic := ⟨by simpa [WeierstrassCurve.baseChange]⟩
  have integral := multiplier.isIntegral_j
  rw [map_j] at integral
  refine h ⟨⟨_, (isIntegral_algHom_iff e.toIntAlgHom e.injective).1 integral⟩, RingOfIntegers.ext ?_⟩
  show algebraMap _ K (W.c₄ ^ 3) = algebraMap _ K W.Δ * (W.baseChange K).j
  rw [map_pow, ← map_c₄, ← map_Δ]
  exact ((W.baseChange K).Δ'.mul_inv_cancel_left _).symm

example {K : Type} [Field K] [NumberField K] (e : K →+* ℂ) (α : ℂ) :
    ¬HasComplexMultiplier (((⟨0, -1, 1, 0, 0⟩ : WeierstrassCurve (𝓞 K)).baseChange K).map e) α := by
  refine not_hasComplexMultiplier (by norm_num [Δ, b₂, b₄, b₆, b₈]) (fun ⟨x, eq⟩ => ?_) e α
  norm_num [Δ, c₄, b₂, b₄, b₆, b₈] at eq
  have unit : IsUnit (algebraMap ℤ (𝓞 K) 11) := .of_mul_eq_one (-3 * x - 1117) (by rw [map_ofNat]; linear_combination -3 * eq)
  exact absurd (Int.isUnit_iff.1 unit.of_map) (by decide)

theorem hasComplexMultiplier_I {W : WeierstrassCurve ℂ} [W.IsElliptic] (zero : W.c₆ = 0) : HasComplexMultiplier W .I := by
  obtain ⟨τ, eq⟩ := jInvariant_surjective W.j
  obtain ⟨u, ne, four, six⟩ := exists_E₄_E₆_eq eq
  obtain ⟨L, periods, -⟩ := W.exists_isPeriodPair τ ne four six
  obtain ⟨L', mem⟩ := L.exists_mul_mem_iff Complex.I_ne_zero
  have scale := PeriodPair.G_eq_div_of_mul_mem_iff Complex.I_ne_zero mem
  refine ⟨fun n e => by simpa using congrArg Complex.im e, L, periods.1, periods.2, fun ω h => (periods.lattice_eq ⟨?_, ?_⟩).ge ((mem ω).2 h)⟩
  · rw [PeriodPair.g₂, scale, Complex.I_pow_four, div_one]; exact periods.1
  · rw [PeriodPair.g₃, scale, ← mul_div_assoc, ← PeriodPair.g₃, periods.2, zero]; simp

end FontaineMazurTheory.Elliptic
