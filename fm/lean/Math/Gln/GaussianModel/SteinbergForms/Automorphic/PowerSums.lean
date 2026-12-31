import Gln.GaussianModel.SteinbergForms.Automorphic.StrongMultiplicityOne
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.EulerFactors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.PeterWeyl

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Finset MeasureTheory ComplexConjugate Automorphic Automorphic.Local Automorphic.Curve LSeries
open GaussianFoundations.HeckeCharacters₂ (Power size powers mem_powers)
open GaussianFoundations.Zeros.LFun hiding abscissa_lt
open SteinbergRankThree.Analysis.Image (charSpan)
open ArithmeticFunction (vonMangoldt)
open Complex (I exp)

variable {F G : Type} [Field F] [NumberField F] {a : ℝ → ℂ} {d c : ℝ} {T : Multiset ℝ} {Λ : ℂ → ℂ} {b b' : Power F → ℂ}

theorem logMul_logCoeff (a) : logMul (logCoeff a) = fun n : ℕ => vonMangoldt n * a (Real.log n) := by
  ext (_ | _ | n); simp; simp
  rw [logMul, logCoeff, ← Complex.natCast_log, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ (Real.log_pos (by norm_cast; omega)).ne']

theorem terms_mem (le : ∀ ξ, ‖a ξ‖ ≤ d) : logMul (logCoeff a) ∈ mangoldt := logMul_logCoeff a ▸ mangoldt_mul mangoldt_self fun _ => le _

open Polynomial in
theorem exists_polar (T : Multiset ℝ) : ∃ P : ℂ[X], P ≠ 0 ∧ IsEntireOfOrderOne (P.eval ·) ∧ (∀ s, conj (P.eval (1 - conj s)) = P.eval s) ∧
    ∀ s, (T.map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod = P.eval s := by
  induction T using Multiset.induction with
  | empty => exact ⟨1, by simp, by simpa using! orderOne_one, by simp, by simp⟩
  | cons τ T ih =>
    obtain ⟨P, n, o, k, e⟩ := ih
    have i : IsEntireOfOrderOne id := ⟨differentiable_id, fun ε p => ⟨1, fun s => by
      grw [one_mul, ← Real.add_one_le_exp, id]
      obtain l | l := le_total ‖s‖ 1
      · exact le_add_of_nonneg_of_le (by positivity) l
      · linarith [Real.self_le_rpow_of_one_le l (le_add_of_nonneg_right p.le)]⟩⟩
    exact ⟨(X - C (τ * I)) * ((X - C (τ * I + 1)) * P), mul_ne_zero (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _) n),
      by simpa using orderOne_mul i (orderOne_mul i o (τ * I + 1)) (τ * I), fun s => by simp [k]; ring, by simp [← e, mul_assoc, sub_sub]⟩

theorem tendsto_arch (a) : Tendsto (fun t : ℝ => arch k2 a (2 + t * I)) atTop (𝓝 0) := by
  refine ((Real.tendsto_integral_exp_smul_cocompact ((Set.Ioi 0).indicator fun ξ => a ξ * k2 2 ξ)).comp
    ((tendsto_id.atTop_div_const Real.two_pi_pos).mono_right atTop_le_cocompact)).congr fun t => ?_
  simp only [Function.comp, ← Set.indicator_smul_apply (r := fun v => Real.fourierChar (-(v * (id t / (2 * Real.pi))))), integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp [k2, Circle.smul_def, Real.fourierChar_apply, add_mul, Complex.exp_add]; field_simp

theorem divided_completed (le : ∀ ξ, ‖a ξ‖ ≤ d) (h : Completed a c T Λ) : logMul (logCoeff a) ∈ divided ∧ Analysis.Continues (1 / 2) (logMul (logCoeff a)) := by
  obtain ⟨P, ne, o, symm, poly⟩ := exists_polar T
  have first (s : ℂ) (p : 0 < s.re) := (hasDerivAt_archimedean_k0 h.measurable le p).fun_add (hasDerivAt_const_mul (c : ℂ))
  have an := DifferentiableOn.analyticOnNhd (fun s p => (first s p).differentiableAt.differentiableWithinAt) (isOpen_re 0)
  have e (s : ℂ) (l : 1 < s.re) : Λ s = P.eval s * exp (LSeries (logCoeff a) s + (arch k0 a s + c * s)) := by rw [h.eq s l, poly, ← add_assoc]; rfl
  obtain ⟨ε, one, equation⟩ := h.symm
  refine ⟨mem_divided (ε := .log ε) (κ := 0) (terms_mem le) ⟨h.entire, h.growth⟩ o (fun z => ne (Polynomial.funext (by simpa using congrFun z))) an
    ((tendsto_arch a).congr fun t => ?_) e fun s => ?_, P, fun s => P.derivative.eval s + P.eval s * (deriv (fun s => arch k0 a s + c * s) s - deriv Λ s / Λ s), ne,
    fun s l => ?_, fun s l => ⟨summable_mangoldt (terms_mem le) l, ?_⟩⟩
  · exact (((hasDerivAt_archimedean_k1 h.measurable le (by simp)).add_const _).congr_of_eventuallyEq ((eventually_re (by simp)).mono fun s p => (first s p).deriv)).deriv.symm
  · rw [symm, zero_mul, add_zero, Complex.exp_log (norm_ne_zero_iff.1 (one.trans_ne one_ne_zero)), equation s]; ring
  · exact (analytic_eval _).add ((analytic_eval _).mul ((an s (one_half_pos.trans l)).deriv.sub ((h.entire.analyticAt s).deriv.div (h.entire.analyticAt s) (mt (h.riemann s) l.ne'))))
  have k := first s (one_pos.trans l)
  simp only [k.deriv, e s l, (((P.hasDerivAt s).fun_mul ((LSeries_hasDerivAt (GaussianFoundations.Zeros.LFun.abscissa_lt le l)).fun_add k).cexp).congr_of_eventuallyEq ((eventually_re l).mono e)).deriv]
  have : P.eval s ≠ 0 := left_ne_zero_of_mul (e s l ▸ mt (h.riemann s) (by linarith))
  field_simp; ring

theorem IsMirrored.divided (h : IsMirrored b) (le : ∀ x, ‖b x‖ ≤ d) : powerSum b ∈ divided := by
  obtain ⟨f, g, o, o', ne, ⟨σ, e⟩, ε, κ, equation⟩ := h
  obtain ⟨a, C, bound, k⟩ := exists_mangoldt (abs_nonneg d) fun x => (le x).trans (le_abs_self d)
  rw [← funext k, ← logMul_logCoeff]
  exact mem_divided (A := 0) (σ := σ ⊔ 1) (terms_mem bound) o o' ne (fun _ _ => analyticAt_const) (by simp)
    (fun s l => by simp [e s (max_lt_iff.1 l).1, (hasSum_powers le k (max_lt_iff.1 l).2).tsum_eq]) equation

theorem powerSum_sub (n) : powerSum (b - b') n = powerSum b n - powerSum b' n := by simp [powerSum, mul_sub]

theorem eventually_powers {P : Place F → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j, ∀ x ∈ powers F (p ^ j), P x.1 := by
  filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun v _ => eventually_gt_atTop (pnorm v).minFac] with p l prime j x m
  have k := Nat.minFac_prime (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm x.1).ne_one
  exact by_contra fun n => (l _ n).ne ((Nat.prime_dvd_prime_iff_eq k prime).1 (k.dvd_of_dvd_pow (((Nat.minFac_dvd (pnorm x.1)).pow x.2.ne_zero).trans (mem_powers.1 m).dvd)))

theorem eventually_primes (h : ∀ᶠ v in cofinite, (pnorm v).Prime → b (v, 1) = b' (v, 1)) : ∀ᶠ p : ℕ in atTop, p.Prime → powerSum b p = powerSum b' p := by
  refine (eventually_powers h).mono fun p e prime => sum_congr rfl fun ⟨v, k⟩ m => ?_
  have one : (pnorm v ^ (k : ℕ)).Prime := (congrArg _ (mem_powers.1 m)).mpr prime
  obtain rfl := PNat.coe_eq_one_iff.1 one.eq_one_of_pow
  exact congrArg _ (e prime 1 _ (by rwa [pow_one]) (by simpa using one))

variable [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Weil F G) {f w : G → ℂ}

def decaying : Submodule ℂ (Place F → ℂ) := .span ℂ
  {w | ∃ (k d : ℕ) (x : ℝ) (f : _), x < 0 ∧ IsChar d f ∧ w = fun v => (Real.log (pnorm v) ^ k * Real.exp (x * Real.log (pnorm v)) : ℝ) * f (W.Fr v)}

theorem exists_tame {w} (h : w ∈ decaying W) (ψ : Hecke F) :
    ∃ y ∈ tame ⊓ mangoldt, ∀ᶠ p : ℕ in atTop, p.Prime → y p = powerSum (fun x => w x.1 * values ψ x) p := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by simp [powerSum]⟩
  | add _ _ _ _ h k =>
    obtain ⟨⟨y, m, e⟩, z, n, k⟩ := And.intro h k
    exact ⟨y + z, add_mem m n, (e.and k).mono fun p e h => by simp [e.1 h, e.2 h, powerSum, add_mul, mul_add, sum_add_distrib]⟩
  | smul c _ _ h =>
    obtain ⟨y, m, e⟩ := h
    exact ⟨c • y, Submodule.smul_mem _ c m, e.mono fun p e h => by simp [e h, powerSum, mul_sum, mul_assoc, mul_left_comm c]⟩
  | mem w h =>
    obtain ⟨k, d, x, f, neg, h, rfl⟩ := h
    obtain ⟨χ, c, val⟩ := W.hecke ψ
    obtain ⟨Λ, comp⟩ := W.completed (h.mul c)
    have le := W.norm_terms_le (h.mul c).norm_le
    have cont (k : ℕ) : Analysis.Continues (1 / 2) fun n => Complex.log n ^ k * logMul (logCoeff (W.terms (f * χ))) n := by
      induction k with
      | zero => simpa only [pow_zero, one_mul] using (divided_completed le comp).2
      | succ k ih => simpa only [pow_succ', mul_assoc] using! ih.logMul (by norm_num)
    obtain ⟨C, bound⟩ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (-x) (by simpa)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).norm.bddAbove_range
    refine ⟨_, ⟨⟨_, add_lt_of_neg_right _ neg, ?_⟩, mangoldt_mul (y := fun n => (Real.log n ^ k * Real.exp (x * Real.log n) : ℝ)) (D := C) (terms_mem le)
      fun n => (Complex.norm_real _).trans_le (bound ⟨n, by simp⟩)⟩, ?_⟩
    · convert (cont k).shift neg.le using 2; simp; ring
    filter_upwards [large (W := W) (h.mul c) (g := fun x => f (W.Fr x.1 ^ (x.2 : ℕ)) * values ψ x) ((matches_values ⟨c, val⟩).mono fun v e k => congrArg (f _ * ·) (e k))] with p e prime
    rw [Pi.mul_apply, logMul_logCoeff, show (fun n : ℕ => _) p = _ by simpa only [pow_one] using e prime 1 one_pos, powerSum, sum_mul]
    refine sum_congr rfl fun z m => ?_
    obtain rfl := mem_powers.1 m
    simp only [size, Nat.Prime.eq_one_of_pow prime, pow_one, pnorm]; ring

variable [OpensMeasurableSpace G]

theorem exists_divided (h : f ∈ charSpan G) : ∃ U ∈ cofinite, ∀ ψ : Hecke F, ψ.Primitive →
    ∃ b : Power F → ℂ, powerSum b ∈ divided ∧ ∀ x, x.1 ∈ U → b x = f (W.Fr x.1 ^ (x.2 : ℕ)) * values ψ x := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨_, univ_mem, fun _ _ => ⟨0, by convert divided.zero_mem; ext; simp [powerSum], by simp⟩⟩
  | add _ _ _ _ h k =>
    obtain ⟨⟨U, m, h⟩, V, n, k⟩ := And.intro h k
    refine ⟨_, inter_mem m n, fun ψ p => ?_⟩
    obtain ⟨⟨b, m, h⟩, c, n, k⟩ := And.intro (h ψ p) (k ψ p)
    exact ⟨b + c, by convert add_mem m n; ext; simp [powerSum, mul_add, sum_add_distrib], fun x m => by simp [h x m.1, k x m.2, add_mul]⟩
  | smul c _ _ h =>
    refine h.imp fun U h => ⟨h.1, fun ψ p => ?_⟩
    obtain ⟨b, m, h⟩ := h.2 ψ p
    exact ⟨c • b, by convert divided.smul_mem c m; ext; simp [powerSum, mul_sum, mul_left_comm c], fun x m => by simp [h x m, mul_assoc]⟩
  | mem f h =>
    obtain ⟨d, h⟩ := h
    obtain ⟨b, -, e, -, good⟩ := SteinbergRankThree.Analysis.Covers.exists_traces W h
    refine ⟨_, good, fun ψ p => ?_⟩
    obtain ⟨χ, m⟩ := W.hecke ψ
    obtain ⟨Λ, comp⟩ := W.completed (h.mul m.1)
    refine ⟨b χ, ?_, fun x k => k m p x.2⟩
    rw [← funext (e m.1), ← logMul_logCoeff]
    exact (divided_completed (W.norm_terms_le (h.mul m.1).norm_le) comp).1

theorem IsStandard.powers_eq {n} {α : Place F → Fin n → ℂ} {S w} (h : IsStandard α S) (unit : ∀ v ∉ S, ∀ i, ‖α v i‖ = 1) (m : f ∈ charSpan G)
    (small : w ∈ decaying W) (e : ∀ᶠ v in cofinite, (pnorm v).Prime → ∑ i, α v i = f (W.Fr v) + w v) :
    ∀ᶠ v in cofinite, ∀ k > 0, ∑ i, α v i ^ k = f (W.Fr v ^ (k : ℕ)) := by
  classical
  obtain ⟨U, most, twist⟩ := exists_divided W m
  let D (x : Power F) := ∑ i, α x.1 i ^ (x.2 : ℕ) - f (W.Fr x.1 ^ (x.2 : ℕ))
  have key (θ : Hecke F) (top : θ.𝔪 = ⊤) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, powerSum (D * values θ) (p ^ j) = 0 := by
    filter_upwards [h.pair θ top, eventually_powers (S.eventually_cofinite_notMem.and most)] with p pair good prime j pos
    obtain ⟨ψ, ψ', prim, prim', ⟨c, ne, val⟩, mirror⟩ := pair prime j pos
    obtain ⟨⟨b, m, k⟩, b', m', k'⟩ := And.intro (twist ψ prim) (twist ψ' prim')
    obtain ⟨⟨y, t, l⟩, y', t', l'⟩ := And.intro (exists_tame W small ψ) (exists_tame W small ψ')
    obtain ⟨z, ⟨_, div⟩, eq⟩ : ∃ z : Power F → ℂ, powerSum z ∈ divided ∧ ∀ x, x.1 ∉ S ∧ x.1 ∈ U → z x = D x * (values ψ x - values ψ' x) := by
      refine ⟨_ - (b - b'), (congrArg (· ∈ divided) (funext fun n => (powerSum_sub n).trans (congrArg _ (powerSum_sub n)))).mpr
        (sub_mem (mirror.divided (d := n * (1 + 1)) fun x => ?_) (sub_mem m m')), fun x g => by simp [g.1, k x g.2, k' x g.2, D]; ring⟩
      have le (ψ : Hecke F) : ‖values ψ x‖ ≤ 1 := (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) (ψ.norm_le _))
      split_ifs with g
      · simp
      · exact norm_mul_le_of_le ((norm_sum_le ..).trans (by simp [unit _ g])) (norm_sub_le_of_le (le ψ) (le ψ'))
    refine (mul_eq_zero_iff_left ne).1 (.trans ?_ (congrFun (div.eq_zero (sub_mem t t') ?_) (p ^ j)))
    · exact (mul_sum ..).trans (sum_congr rfl fun x m => by rw [eq x (good prime j x m), val x m, Pi.mul_apply]; ring)
    have : ∀ᶠ p : ℕ in atTop, p.Prime → powerSum z p = powerSum ((fun x => w x.1 * values ψ x) - fun x => w x.1 * values ψ' x) p := eventually_primes <| by
      filter_upwards [S.eventually_cofinite_notMem.and most, e] with v g e one
      simp [eq (v, 1) g, D, e one, mul_sub]
    filter_upwards [this, l, l'] with q e l l' prime
    rw [e prime, powerSum_sub, ← l prime, ← l' prime]; rfl
  obtain ⟨T, chars, peak⟩ := exists_peaks W
  have (z) (m : z ∈ T) : ∀ᶠ v : Place F in cofinite, ∀ k, powerSum (D * z.2) (size (v, k)) = 0 :=
    have ⟨θ, top, _, e⟩ := chars z m; e ▸ eventually_size (P := (powerSum _ · = 0)) (key θ top)
  filter_upwards [T.eventually_all.2 this] with v zero k pos
  lift k to ℕ+ using pos
  obtain ⟨E, m, -, e⟩ := peak (v, k)
  have : powerSum (D * E.2) (size (v, k)) = 0 := by
    refine Submodule.span_induction (fun z m => zero z m k) ?_ ?_ ?_ m <;> simp +contextual [powerSum, mul_add, sum_add_distrib]
    intro c _ _ _ e; simp [mul_left_comm _ c, ← mul_sum, e]
  rw [powerSum, sum_eq_single_of_mem (v, k) (by simp) fun y m n => by simp [e y m, n], Pi.mul_apply, e _ (by simp)] at this
  simpa [D, sub_eq_zero] using (mul_eq_zero.1 this).resolve_left (Complex.ofReal_ne_zero.2 (Real.log_pos (one_lt_two.trans_le (two_le_pnorm v))).ne')

end SteinbergForms.Analysis
