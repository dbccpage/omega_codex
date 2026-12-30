import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.Basic
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.PrimePowerMeasures
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.RegularFormLFunctions
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.InvariantMean
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Defs

noncomputable section

namespace SteinbergRankThree.Full.Input

open Complex Filter Topology MeasureTheory ComplexConjugate Automorphic Conductor AutomorphicGLn.Input GaussianFoundations.Zeros.LFun

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Motivic G) {d e p j : ℕ} {f χ : G → ℂ}

def term (f : G → ℂ) (p j : ℕ) : ℂ := W.terms f (j * Real.log p)

theorem norm_terms_le (h : IsChar d f) (ξ) : ‖W.terms f ξ‖ ≤ d := by simpa using W.norm_terms_le h.norm_le ξ

theorem agree (h : IsChar d f) : Agree (term W f) fun p j => f (W.frob p ^ j) := by simpa [Agree, term] using W.terms_eq h

theorem exists_fits (h : IsChar d f) : ∃ (m : ℕ) (x : ℝ), Fits (term W f) (-m) x ∧ (0 ∉ W.poles f → m = 0) ∧ |x - W.conductor f 10| ≤ d := by
  obtain ⟨Λ, c⟩ := W.completed h
  obtain ⟨ε, one, symm⟩ := c.symm
  obtain ⟨entire, two, δ, symm'⟩ := Local.poles_mem (W.poles f)
  set P := fun s : ℂ => ((W.poles f).map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod
  have root {s} (z : P s = 0) : ∃ τ ∈ W.poles f, s.im = τ ∧ s.re ≤ 1 := by
    obtain ⟨τ, m, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 z)
    exact ⟨τ, m, by obtain e | e := mul_eq_zero.1 e <;> simp [Complex.ext_iff, sub_eq_zero] at e <;> simp [e]⟩
  have b := norm_terms_le W h
  have D (s : ℂ) (l : 2 < s.re) : logDeriv (Λ / P) s = arch k1 (W.terms f) s - LSeries (LSeries.logMul (logCoeff (W.terms f))) s + W.scale f := by
    have e (s : ℂ) (l : 1 < s.re) : (Λ / P) s = exp (LSeries (logCoeff (W.terms f)) s + arch k0 (W.terms f) s + W.scale f * s) :=
      div_eq_of_eq_mul (fun z => (root z).elim fun _ h => l.not_ge h.2.2) ((c.eq s l).trans (mul_comm ..))
    replace l := one_lt_two.trans l
    rw [logDeriv_apply, ((((LSeries_hasDerivAt (abscissa_lt b l)).fun_add (hasDerivAt_archimedean_k0 (measurable_terms W.toWeil h) b (by linarith))).fun_add
      ((hasDerivAt_id' s).const_mul _)).cexp.congr_of_eventuallyEq (eventually_of_mem ((isOpen_re 1).mem_nhds l) e)).deriv, e s l]
    field_simp; ring
  have mer : Meromorphic (Λ / P) := fun s => (c.entire.analyticAt s).meromorphicAt.div (entire.analyticAt s).meromorphicAt
  have ne : δ ≠ 0 := left_ne_zero_of_mul (symm' 2 ▸ two)
  have fits := Expands.fits (t := term W f) ⟨skew_logDeriv (ε := ε / δ) mer (div_ne_zero (norm_ne_zero_iff.1 (by simp [one])) ne) <|
    .of_forall fun s => by simp only [Pi.div_apply, symm s, symm' s, map_div₀]; ring, _, _, _, _, _, c.measurable, b, b, fun _ _ _ _ => rfl, D⟩ mer
  obtain ⟨m, o⟩ := ENat.ne_top_iff_exists.1 <| AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 2) (y := 1) (fun s _ => entire.analyticAt s)
    isPreconnected_univ trivial trivial (by simp [analyticOrderAt_eq_zero.2 (.inr two)])
  rw [meromorphicOrderAt_div (c.entire.analyticAt 1).meromorphicAt (entire.analyticAt 1).meromorphicAt, (c.entire.analyticAt 1).meromorphicOrderAt_eq,
    (entire.analyticAt 1).meromorphicOrderAt_eq, ← o, analyticOrderAt_eq_zero.2 (.inr (mt (c.riemann 1) (by norm_num)))] at fits
  refine ⟨m, _, by simpa using fits, fun n => mod_cast o.trans (analyticOrderAt_eq_zero.2 (.inr fun z => n (by simpa using root z))), ?_⟩
  have := abs_le.1 ((abs_re_le_norm _).trans (Curve.norm_primes_le (s := 10) b (by norm_num)))
  rw [D 10 (by norm_num), LGroup.conductor, abs_le]
  norm_num at this ⊢
  constructor <;> linarith

theorem exists_scale_le (h : IsChar d f) (pos : 0 < e) (B : ℝ) :
    ∃ C, ∀ {χ}, IsChar e χ → B ≤ W.conductor (χ * star χ) 10 → |W.scale (f * χ)| ≤ (d + 1) * |W.conductor χ 10| + C := by
  obtain ⟨M, max⟩ := W.maximum
  obtain ⟨K, eq⟩ : ∃ K : _ → ℝ, ∀ g, W.conductor g (10 : ℝ) = K g := ⟨_, fun _ => rfl⟩
  have key (r : ℝ) : ∃ C, ∀ {χ}, IsChar e χ → B ≤ K (χ * star χ) → r * K (f * χ) - (r * d + 1) * K χ ≤ C := by
    let c : Fin 3 → ℝ := ![r * e, 1, -(r * d + 1) * e]
    obtain ⟨A, a⟩ := exists_eq' (a' := M * (∑ i, |c i| * (![d, e, 1] i : ℕ)) ^ 2 / 10)
    refine ⟨(A - B - e ^ 2 * (r ^ 2 * K (f * star f) + (r * d + 1) ^ 2 * K 1 - 2 * r * (r * d + 1) * K f)) / (2 * e), fun {χ} k le => ?_⟩
    have := max (Fin 3) ![d, e, 1] ![star f, χ, 1] c (by simp [Fin.forall_fin_succ, h.star, k, isChar_one]) (by simp [Fin.sum_univ_three, c]; ring) 10
      (by norm_num)
    have s {d χ} (k : IsChar d χ) : K (star χ) = K χ := by simp only [← eq, conductor_star W.toWeil k]
    unfold LGroup.conductor LGroup.terms at eq
    simp only [eq, a] at this
    simp [Fin.sum_univ_three, c, s h, s k, mul_comm _ f, show K (star f * star χ) = K (f * χ) by rw [← star_mul', s (h.mul k)]] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨A, a⟩ := key 1
  obtain ⟨C, c⟩ := key (-1)
  refine ⟨A ⊔ C + 36 * (d * e) * Real.log 10, fun {χ} k le => ?_⟩
  have v := abs_le.1 (abs_conductor_sub W.toWeil (h.mul k) (s := 10) (R := 10) (by norm_num) (by norm_num) (by simp))
  simp only [ofReal_ofNat] at eq
  simp only [eq, Module.finrank_self, Nat.cast_one, Nat.cast_mul, abs_le] at le v ⊢
  constructor <;> nlinarith [a k le, c k le, le_max_left A C, le_max_right A C, le_abs_self (K χ), neg_le_abs (K χ), d.cast_nonneg (α := ℝ)]

variable [OpensMeasurableSpace G]

instance instIsFiniteMeasureμ (ξ) : IsFiniteMeasure (W.μ ξ) := ⟨(W.mass ξ).trans_lt (by simp)⟩

theorem term_sub (h : IsChar d f) (k : IsChar e χ) : term W (f - χ) = term W f - term W χ := by
  obtain ⟨f, rfl⟩ := Local.exists_bounded h
  obtain ⟨χ, rfl⟩ := Local.exists_bounded k
  exact funext₂ fun _ _ => integral_sub (f.integrable _) (χ.integrable _)

theorem term_mul (k : IsChar e χ) (v : term W (χ * star χ) p j = term W χ p j * conj (term W χ p j)) (f) :
    term W (f * χ) p j = term W f p j * term W χ p j := by
  obtain ⟨χ, rfl⟩ := Local.exists_bounded k
  have mass : (W.μ (j * Real.log p)).real .univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using W.mass _)
  simp only [term, LGroup.terms] at v ⊢
  set μ := W.μ (j * Real.log p)
  set z := ∫ g, χ g ∂μ with e
  have i (f : BoundedContinuousFunction G ℂ) : Integrable f μ := f.integrable _
  have : ∫ g, (‖χ g - z‖ ^ 2 : ℂ) ∂μ = (μ.real .univ - 1) * ‖z‖ ^ 2 := by
    simp only [← mul_conj', map_sub, sub_mul, mul_sub]
    rw [integral_sub, integral_sub, integral_sub, show ∫ g, χ g * conj (χ g) ∂μ = _ from v, integral_const_mul, integral_conj, integral_mul_const, ← e]
    · simp
    exacts [(i χ).mul_const _, integrable_const _, i (χ * star χ), i (z • star χ), i (χ * star χ - z • star χ), ((i χ).mul_const _).sub (integrable_const _)]
  norm_cast at this
  replace := (integral_eq_zero_iff_of_nonneg (fun g => sq_nonneg ‖χ g - z‖) (((χ - .const _ z).normComp ^ 2).integrable μ)).1 <|
    le_antisymm (this.trans_le (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))) (by positivity)
  rw [← integral_mul_const]
  exact integral_congr_ae (this.mono fun g h => congrArg (f g * ·) (by simpa [sub_eq_zero] using h))

theorem not_isChar_sub_two {x} (h : IsChar d f) (simple : Fits (term W f) (-1) x) : ¬IsChar e (f - 2) := fun k => by
  obtain ⟨m, y, one, -⟩ := exists_fits W isChar_one
  have dvd d : ∀ {f n x}, IsChar d f → Fits (term W f) n x → (m : ℤ) ∣ n := by
    induction d with intro f n x h a
    | zero =>
      have e : f - f = f := by ext g; simpa [eq_comm] using h.norm_le g
      exact ⟨0, (a.unique (a.sub a) (by rw [← term_sub W h h, e]; simp [Agree])).1.trans (by simp)⟩
    | succ d ih =>
      obtain ⟨r, _, b, pole, -⟩ := exists_fits W h
      by_cases z : 0 ∈ W.poles f
      · simpa using ih (f := f - 1) (n := n - -m) (by simpa using! W.pole h z) (term_sub W h isChar_one ▸ a.sub one)
      · simp [(a.unique b (by simp [Agree])).1, pole z]
  obtain rfl : m = 1 := by simpa [Int.natCast_dvd] using dvd d h simple
  obtain ⟨r, _, b, -⟩ := exists_fits W k
  rw [← one_add_one_eq_two, ← sub_sub, term_sub W ((k.add isChar_one).of_eq rfl fun g => by simp; ring) isChar_one, term_sub W h isChar_one] at b
  have := (b.unique ((simple.sub one).sub one) (by simp [Agree])).1
  omega

end SteinbergRankThree.Full.Input
