import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.VerticalShifts
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.GammaFactors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.QuadraticInduction
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.RegularForms
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.LocalTermsDetermine

noncomputable section
namespace AutomorphicGLn.Input
open Complex ComplexConjugate Filter Topology Statement NumberField MeasureTheory GaussianFoundations.Zeros.LFun

variable {k : Type} [Field k] [NumberField k] {α : Place k → Multiset ℂ} {μ : Multiset ℂ} {f N : ℕ} {Λ : ℂ → ℂ}
  {t : ℕ → ℕ → ℂ} {d x : ℝ} {m : ℤ}

theorem gam_nonneg (h : ∀ m ∈ μ, 0 ≤ m.re) : 0 ≤ (gam μ 10).re := by
  obtain ⟨B, e⟩ : ∃ B, ∀ s : ℂ, 0 < s.re → logDeriv Gammaℝ (s + 0) = arch k1 (decay 0) s + B := logDeriv_gamma le_rfl
  have ten : 0 ≤ (logDeriv Gammaℝ 10).re := by
    have i := hasDerivAt_id' (10 : ℂ)
    have p := (i.fun_neg.div_const 2).const_cpow (c := Real.pi) (by simp)
    have n (m : ℕ) : (10 / 2 : ℂ) ≠ -m := fun h => by have := congr(($h).re); norm_num at this; linarith [m.cast_nonneg (α := ℝ)]
    rw [show Gammaℝ = _ from funext Gammaℝ_def, logDeriv_fun_mul (g := fun s => Gamma (s / 2)) _ (by simp) (Gamma_ne_zero n) p.differentiableAt
      ((differentiableAt_Gamma _ n).comp (f := (· / 2)) 10 (i.div_const 2).differentiableAt), (i.div_const 2).logDeriv_Gamma n, logDeriv_apply, p.deriv, mul_assoc,
      mul_div_cancel_left₀ _ (by simp), show (10 / 2 : ℂ) = (4 : ℕ) + 1 by norm_num, digamma_nat_add_one]
    have := (Real.log_le_log Real.pi_pos (Real.pi_le_four.trans (by norm_num))).trans_eq (Real.log_pow 2 2)
    norm_num [harmonic, Finset.sum_range_succ, log_re] at this ⊢
    linarith [Real.eulerMascheroniConstant_lt_two_thirds, Real.log_two_lt_d9]
  rw [gam, ← coe_reAddGroupHom, map_multiset_sum, Multiset.map_map]
  refine Multiset.sum_nonneg <| Multiset.forall_mem_map_iff.2 fun m mem => ten.trans ?_
  have p : 0 < (10 + m).re := by simp; linarith [h m mem]
  have q : 0 < (10 : ℂ).re := by simp
  simp only [add_zero, arch, decay, neg_zero, zero_mul, exp_zero, one_mul] at e
  simp only [Function.comp, coe_reAddGroupHom, e _ p, e _ q, add_re, add_le_add_iff_right]
  refine (integral_re (dom_k1.integrable q)).ge.trans (le_trans ?_ (integral_re (dom_k1.integrable p)).le)
  refine setIntegral_mono_on (dom_k1.integrable q).re (dom_k1.integrable p).re measurableSet_Ioi fun ξ (l : 0 < ξ) => ?_
  simp only [k1, RCLike.re_to_complex, show 1 - exp (-2 * ξ) = (1 - Real.exp (-2 * ξ) : ℝ) by simp, div_ofReal_re, sub_re]
  gcongr (_ - ?_) / _
  · simp [l.le]
  exact (re_le_norm _).trans (by simp [norm_exp, exp_re]; nlinarith [h m mem])

theorem exists_interpolation (h : ∀ p, p.Prime → ∀ j, ‖t p j‖ ≤ d) :
    ∃ c : ℝ → ℂ, (∀ ξ, ‖c ξ‖ ≤ d) ∧ ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → c (j * Real.log p) = t p j := by
  let b (q : ℕ) := if q.minFac.Prime then t q.minFac (Nat.log q.minFac q) else t 2 0
  refine ⟨fun ξ => b ⌊Real.exp ξ⌋₊, fun ξ => ?_, fun p hp j hj => ?_⟩
  · simp only [b]; split_ifs with e
    exacts [h _ e _, h 2 Nat.prime_two 0]
  · simp only [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 hp.pos), ← Nat.cast_pow, Nat.floor_natCast]
    simp only [b, hp.pow_minFac hj.ne', hp, ↓reduceIte, Nat.log_pow hp.one_lt]

theorem one_le_archConductor (T : Twist k N) : 1 ≤ T.archConductor ∧ ∀ a ∈ T.m, a.natAbs + 1 ≤ T.archConductor := by
  have l (a : ℤ) : (a.natAbs : ℝ) + 1 ≤ (2 + a.natAbs) ^ 2 := by nlinarith [a.natAbs.cast_nonneg (α := ℝ)]
  have one (m : Multiset ℤ) : 1 ≤ (m.map fun a => (2 + (a.natAbs : ℝ)) ^ 2).prod :=
    Multiset.one_le_prod_map fun a _ => le_trans (by simp) (l a)
  refine ⟨one _, fun a ha => ?_⟩
  rw [Twist.archConductor, ← Multiset.prod_map_erase ha]
  exact (l a).trans (le_mul_of_one_le_right (by positivity) (one _))

theorem conductor_pos (T : Twist k N) : 0 < T.f := T.standard.elim fun _ h => Nat.pos_of_mul_pos_left h.pos

theorem eventually_not_dvd (hf : 0 < f) : ∀ᶠ p : ℕ in atTop, ¬p ∣ f :=
  (eventually_gt_atTop f).mono fun _ => Nat.not_dvd_of_pos_of_lt hf

variable [IsImaginaryQuadratic k]

section
variable (h : IsCompleted α μ f Λ) (hα : ∀ n, ‖powerSums α n‖ ≤ d) (hμ : ∀ m ∈ μ, 0 ≤ m.re)
include h hα hμ

theorem logDeriv_completed : ∃ c : ℝ → ℂ, (∀ ξ, ‖c ξ‖ ≤ 2 * d) ∧
    (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → c (j * Real.log p) = induced (powerSums α) p j) ∧
    ∀ s : ℂ, 2 < s.re → Λ s ≠ 0 ∧
      logDeriv Λ s = (Real.log f / 2 : ℝ) + gam μ s - LSeries (LSeries.logMul (logCoeff c)) s := by
  obtain ⟨c, hc, ht⟩ := exists_interpolation fun _ => norm_induced_le hα
  refine ⟨c, hc, ht, fun s hs => ?_⟩
  have e (s : ℂ) (hs : 2 < s.re) :
      Λ s = exp ((Real.log f / 2 : ℝ) * s + LSeries (logCoeff c) s) * (μ.map fun m => Gammaℝ (s + m)).prod := by
    have : ∑' p : Nat.Primes, loc (induced (powerSums α) p) p s = LSeries (logCoeff c) s :=
      ((hasSum_loc hc (by linarith)).congr_fun fun p => tsum_congr fun j => by simp only [ht p p.2 j j.2]).tsum_eq
    rw [h.eq s hs, (euler_eq hα (s := s) (by linarith)).trans (congrArg exp this), cpow_def_of_ne_zero (Nat.cast_ne_zero.2 h.pos.ne'), exp_add]
    push_cast; ring_nf
  have ne : Λ s ≠ 0 := e s hs ▸ mul_ne_zero (exp_ne_zero _) (Multiset.prod_ne_zero fun z =>
    have ⟨m, hm, z⟩ := Multiset.mem_map.1 z; Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hμ m hm]) z)
  have := ((((hasDerivAt_id' s).const_mul _).fun_add (LSeries_hasDerivAt (abscissa_lt hc (by linarith)))).cexp.fun_mul
    (hasDerivAt_gammas hμ (by linarith))).congr_of_eventuallyEq (eventually_of_mem ((isOpen_re 2).mem_nhds hs) e)
  exact ⟨ne, by rw [logDeriv_apply, this.deriv, div_eq_iff ne, e s hs]; ring⟩

theorem expands_completed : Expands (logDeriv Λ) (induced (powerSums α)) := by
  obtain ⟨c, hc, ht, e⟩ := logDeriv_completed h hα hμ
  obtain ⟨a, _, B, am, ha, hB⟩ := gam_eq hμ
  obtain ⟨ε, hε⟩ := h.symm
  have ε0 : ε ≠ 0 := by
    obtain ⟨s, h1, h2⟩ := (Eventually.and (nhdsNE_le_codiscrete 3 hε)
      (nhdsWithin_le_nhds ((isOpen_re 2).mem_nhds (by norm_num)))).exists
    exact left_ne_zero_of_mul (h1.symm.trans_ne (e s h2).1)
  exact ⟨skew_logDeriv h.meromorphic ε0 hε, a, c, _, _, B + (Real.log f / 2 : ℝ), am, ha, hc, ht, fun s hs => by
    rw [(e s hs).2, show gam μ s = arch k1 a s + B from hB s (by linarith)]; ring⟩

theorem fits_completed : ∃ x, Fits (induced (powerSums α)) (meromorphicOrderAt Λ 1).untop₀ x ∧ |x - (Real.log f / 2 + (gam μ 10).re)| ≤ 2 * d := by
  obtain ⟨c, b, -, e⟩ := logDeriv_completed h hα hμ
  refine ⟨_, (expands_completed h hα hμ).fits h.meromorphic, ?_⟩
  grw [(e 10 (by norm_num)).2, sub_re, add_re, ofReal_re, sub_sub_cancel_left, abs_neg, abs_re_le_norm, Automorphic.Curve.norm_primes_le b (by norm_num)]
  norm_num; linarith [(norm_nonneg _).trans (b 0)]
end

theorem fits_tempered (h : IsTempered N f α Λ) :
    ∃ u x, Fits u (meromorphicOrderAt Λ 1).untop₀ x ∧ -2 * N ≤ x ∧ ∀ p, p.Prime → ¬p ∣ f → ∀ j, u p j = induced (powerSums α) p j := by
  obtain ⟨β, μ, f', h, hμ, hβ⟩ := h
  obtain ⟨x, h, le⟩ := fits_completed h (norm_powerSums_le (hβ · |>.1) (hβ · |>.2.1)) hμ
  exact ⟨_, x, h, by linarith [abs_le.1 le, gam_nonneg hμ, Real.log_natCast_nonneg f'], fun p hp hf =>
    induced_congr hp fun n e => by simp only [powerSums, (hβ n.1).2.2 (e ▸ hf)]⟩

variable (T : Twist k N)

omit [IsImaginaryQuadratic k] in
theorem norm_twist_le : ∀ n, ‖powerSums T.α n‖ ≤ N := norm_powerSums_le T.card_α fun v z h => (T.tempered v z h).1

omit [IsImaginaryQuadratic k] in
theorem shifts_le : ∀ z ∈ T.m.bind fun a => {(a.natAbs : ℂ), (a.natAbs : ℂ) + 1}, 0 ≤ z.re ∧ ‖z‖ ≤ T.archConductor := by
  intro z hz
  obtain ⟨a, ha, hz⟩ := Multiset.mem_bind.1 hz
  have := (one_le_archConductor T).2 a ha
  generalize a.natAbs = b at hz this
  obtain rfl | rfl : z = b ∨ z = (b + 1 : ℕ) := by simpa using hz
  all_goals exact ⟨by rw [natCast_re]; positivity, by rw [Complex.norm_natCast]; push_cast; linarith⟩

variable (k N) in
theorem fits_standard : ∃ K, ∀ (T : Twist k N) {t m x}, Fits t m x → Agree t (induced (powerSums T.α)) →
    |x| ≤ Real.log T.f + 4 * N * Real.log T.archConductor + K ∧ ∀ p, p.Prime → ∀ j, 0 < j → t p j = induced (powerSums T.α) p j := by
  obtain ⟨A, -, hA⟩ := norm_gam_le
  refine ⟨Real.log ((discr k).natAbs ^ N : ℕ) + 2 * N * (A + 2 * Real.log 8 + 1), fun T t m x h a => ?_⟩
  obtain ⟨Λ, c⟩ := T.standard
  obtain ⟨y, h', le⟩ := fits_completed c (norm_twist_le T) (shifts_le T · · |>.1)
  obtain ⟨-, rfl, e⟩ := h.unique h' a
  have one := (one_le_archConductor T).1
  have b := shifts_le T
  have card : ((T.m.bind fun a => {(a.natAbs : ℂ), (a.natAbs : ℂ) + 1}).card : ℝ) = N * 2 := by simp [T.card_m, mul_two]
  generalize T.m.bind _ = μ at le b card
  have := (abs_re_le_norm _).trans <| hA (μ.map (7 + ·)) 0 (8 * T.archConductor) (by linarith) (by simp; linarith) <|
    Multiset.forall_mem_map_iff.2 fun z m => ⟨by simp; linarith [b z m], (norm_add_le ..).trans (by simp; linarith [b z m])⟩
  rw [show gam (μ.map (7 + ·)) (3 + (0 : ℝ) * I) = gam μ 10 by norm_num [gam, ← add_assoc], μ.card_map, card, Real.log_mul (by simp) (by positivity)] at this
  rw [Nat.cast_mul, Real.log_mul (by simp [discr_ne_zero]) (Nat.cast_ne_zero.2 (conductor_pos T).ne')] at le
  refine ⟨abs_le.2 ⟨?_, ?_⟩, e⟩ <;> linarith [abs_le.1 this, abs_le.1 le, Real.log_natCast_nonneg T.f, Real.log_natCast_nonneg ((discr k).natAbs ^ N)]

theorem fits_square (h : Fits t m x) (a : Agree t fun p j => induced (powerSums T.α) p j * conj (induced (powerSums T.α) p j)) : -4 * N ^ 2 ≤ x ∧
    ∀ p, p.Prime → ¬p ∣ (discr k).natAbs → ¬p ∣ T.f → ∀ j, 0 < j → t p j = induced (powerSums T.α) p j * conj (induced (powerSums T.α) p j) := by
  obtain ⟨u, y, hu, ly, eu⟩ := fits_tempered T.dual.choose_spec.1
  obtain ⟨v, z, hv, lz, ev⟩ := fits_tempered T.square.choose_spec
  have key {p : ℕ} (hp : p.Prime) (hk : ¬p ∣ (discr k).natAbs) (hf : ¬p ∣ T.f) (j) :
      induced (powerSums T.α) p j * conj (induced (powerSums T.α) p j) = u p j + v p j := by
    rw [eu p hp hf, ev p hp hf, powerSums_tensor, powerSums_tensor, powerSums_conj]
    exact induced_mul_conj hp hk (fun v i => .trans (by simp only [powerSums, T.selfDual]) (congrFun powerSums_conj (v, i))) j
  obtain ⟨-, rfl, e⟩ := (h.sub hv).unique hu <| by
    filter_upwards [a, eventually_not_dvd (Int.natAbs_pos.2 (discr_ne_zero k)), eventually_not_dvd (conductor_pos T)]
      with p e hk hf hp j hj using sub_eq_of_eq_add ((e hp j hj).trans (key hp hk hf j))
  exact ⟨by push_cast at ly lz; linarith, fun p hp hk hf j hj => key hp hk hf j ▸ eq_add_of_sub_eq (e p hp j hj)⟩

theorem fits_dual (h : Fits t m x) (a : Agree t (induced (powerSums T.α * star (powerSums T.α)))) : m = -1 := by
  obtain ⟨Λ, c, pole⟩ := T.dual
  obtain ⟨u, _, hu, -, e⟩ := fits_tempered c
  exact (h.unique hu <| a.trans <| (eventually_not_dvd (conductor_pos T)).mono fun p hf hp j _ => by
    rw [e p hp hf, powerSums_tensor, powerSums_conj]).1.trans (by rw [pole]; rfl)

end AutomorphicGLn.Input
