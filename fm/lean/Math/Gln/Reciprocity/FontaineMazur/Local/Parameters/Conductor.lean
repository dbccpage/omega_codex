import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilKernel
import Gln.Reciprocity.FontaineMazur.Local.Conductor.Main
import Gln.Reciprocity.FontaineMazur.Local.TowerMembers

open MeasureTheory Real Set Filter Topology FontaineMazurTheory.Character FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Zeros
open ProbabilityTheory (IsMarkovKernel)

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace} {G : Ground Λ} {𝔔 : ∀ p, PrimeAbove Ω p}

namespace Pairing

theorem one_sub_re_pow_le {z : ℂ} (le : ‖z‖ ≤ 1) (n : ℕ) : 1 - (z ^ n).re ≤ n ^ 2 * (1 - z.re) := by
  have sq : ‖1 - z‖ ^ 2 ≤ 2 * (1 - z.re) := by
    have := pow_le_one₀ (n := 2) (norm_nonneg z) le
    rw [Complex.sq_norm, Complex.normSq_apply] at this ⊢
    simp; linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have lin : ‖1 - z ^ n‖ ≤ n * ‖1 - z‖ := by
      rw [← geom_sum_mul_neg]
      exact norm_mul_le_of_le ((norm_sum_le_of_le (n := 1) _ fun i _ => by simpa using pow_le_one₀ (norm_nonneg z) le).trans (by simp)) le_rfl
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_mul_le_of_le lin (le_refl ‖1 - z‖)))).1
    rw [show (1 - z ^ n) * (1 - z) = 1 - z ^ n - z + z ^ (n + 1) by ring] at this
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left sq n.cast_nonneg]

theorem integral_arch_le {g : ℝ → ℝ} {r x : ℝ} (r0 : 0 ≤ r) (x0 : 0 ≤ x) (bound : ∀ u, g u ∈ Icc 0 (2 * r))
    (small : ∀ᵐ u ∂archMeasure, g u ≤ r * x * u) : ∫ u, exp (-2 * u) * g u ∂archMeasure ≤ 3 / 2 * r * log (3 + x) := by
  have pos {u : ℝ} (h : 0 ≤ u) : 0 < 1 + (2 + x) * (1 - exp (-2 * u)) := by
    have : 0 ≤ 1 - exp (-2 * u) := by simpa
    positivity
  have der : ∀ u ∈ Ici 0, HasDerivAt (fun u => 3 / 2 * r * log (1 + (2 + x) * (1 - exp (-2 * u))))
      (exp (-2 * u) * (3 * r * (2 + x) / (1 + (2 + x) * (1 - exp (-2 * u))))) u := fun u h =>
    (((((((hasDerivAt_id' u).const_mul (-2)).exp.const_sub 1).const_mul (2 + x)).const_add 1).log (pos h).ne').const_mul _).congr_deriv (by ring)
  have lim := (((((tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (r := -2) (by norm_num))).const_sub 1).const_mul (2 + x)).const_add 1).log
    (by rw [sub_zero]; positivity)).const_mul (3 / 2 * r)
  have nonneg : ∀ u ∈ Ioi 0, 0 ≤ exp (-2 * u) * (3 * r * (2 + x) / (1 + (2 + x) * (1 - exp (-2 * u)))) := fun u h => by
    have := pos (le_of_lt h); positivity
  rw [integral_archMeasure]
  refine (integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun u h =>
    mul_nonneg (archDensity_pos h).le (mul_nonneg (exp_pos _).le (bound u).1)) (integrableOn_Ioi_deriv_of_nonneg' der nonneg lim)
      ((ae_restrict_iff' measurableSet_Ioi).2 ((ae_archMeasure_iff.1 small).mono fun u le (h : 0 < u) => ?_))).trans ?_
  · have a : archDensity u * g u ≤ r * (2 + x) := by
      linarith [mul_le_mul_of_nonneg_right (archDensity_le h) (bound u).1, (inv_mul_le_iff₀' h).2 (le h), (bound u).2]
    have b : archDensity u * (1 - exp (-2 * u)) = 1 := inv_mul_cancel₀ (inv_pos.1 (archDensity_pos h)).ne'
    refine (mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left ((le_div_iff₀ (pos h.le)).2 ?_) (exp_pos _).le)
    linear_combination a + g u * (2 + x) * b + (2 + x) * (bound u).2
  · rw [integral_Ioi_of_hasDerivAt_of_nonneg' der nonneg lim]; norm_num [← add_assoc]

variable {K : Type} [Group K] [SheetGroup K] {law : Cover.FrobeniusLaw K} {primes : PrimeDepths Λ} {V : Cover.Places primes law}
  {Q : Cover.Form K} {β : ℝ → ℝ} {ψ : K → ℂ}

theorem norm_le_rank {P : Parameter 𝔔} (h : P.Shows law ψ) (a : P.IsBounded (1 / 2)) (k : K) : ‖ψ k‖ ≤ P.rank := by
  obtain ⟨n, e, le⟩ := h.1.exists_degree
  obtain rfl := Nat.cast_injective (e.symm.trans (h.apply_one a))
  exact (le k).1

variable (curve : G.HasCurve V Q) (hβ : Weil.IsTest β) (β0 : 0 ≤ β 0)
include curve hβ β0

theorem exists_le_atOne {κ : ProbabilityTheory.Kernel ℝ K} [IsMarkovKernel κ] (dis : Disintegrates Q κ) :
    ∃ C, ∀ {P : Parameter 𝔔} {ψ N x}, P.Shows law ψ → P.IsBounded (1 / 2) → P.HasEquation N → 0 ≤ x →
      (∀ᵐ u ∂archMeasure, P.rank - (∫ k, ψ k ∂κ u).re ≤ P.rank * x * u) →
      -(β 0 * log N + P.rank * (C + 3 * β 0 * log (3 + x))) ≤ atOne Q (fun k => (ψ k).re) β := by
  refine ⟨2 * β 0 * (Phase.gammaTwo + ∫ u, exp (-2 * u) ∂primeMeasure) + ∫ u, ‖β u - peak 2 u • β 0‖ ∂weilMeasure,
    fun {P ψ N x} h a eq x0 small => ?_⟩
  obtain ⟨-, c, m, comp, form⟩ := exists_isCompletion curve dis h.1
  have le := norm_integral_kernel_le κ (norm_le_rank h a)
  have arch := integral_arch_le P.rank.cast_nonneg x0 (fun u => by
    have := abs_le.1 ((Complex.abs_re_le_norm _).trans (le u))
    constructor <;> linarith) small
  have bound {μ : Measure ℝ} {f : ℝ → ℂ} {g} (int : Integrable g μ) (e : ∀ u, ‖f u‖ = g u) :
      -((∫ u, g u ∂μ) * P.rank) ≤ (∫ u, f u * ∫ k, ψ k ∂κ u ∂μ).re :=
    (abs_le.1 ((Complex.abs_re_le_norm _).trans ((norm_integral_le_of_norm_le (int.mul_const _)
      (.of_forall fun u => norm_mul_le_of_le (e u).le (le u))).trans (integral_mul_const ..).le))).1
  have fin := bound (f := fun u => Complex.exp (-2 * u)) (integrable_prime one_lt_two) fun u => by simp [Complex.norm_exp]
  have rest := bound (f := fun u => (β u - peak 2 u * β 0 : ℝ)) (integrable_sub_peak (contDiff_infty.1 hβ.1 1) hβ.2).norm fun u => Complex.norm_real _
  rw [form β hβ, (Phase.isTerms_of_isCompletion a eq comp (h.agree curve dis)).2, dirichlet]
  linear_combination rest + 2 * β 0 * arch + 2 * β 0 * fin

theorem exists_le_powers {r M : ℕ} (pos : 0 < r) (one : ψ 1 = r)
    (h : ∀ n : ℕ, ∃ P : Parameter 𝔔, P.Shows law (ψ ^ n) ∧ P.IsBounded (1 / 2) ∧ ∃ N ≤ M ^ P.rank, P.HasEquation N) :
    ∃ C, ∀ n : ℕ, -(C * log (2 + n)) ≤ Q (fun x => β x.u * ((ψ x.sheet / r) ^ n).re) 1 := by
  obtain ⟨κ, _, dis⟩ := exists_kernel curve.choose_spec.seesPrimes
  obtain ⟨C, main⟩ := exists_le_atOne (𝔔 := 𝔔) curve hβ β0 dis
  choose P shows bounded N le eq using h
  have rank n : (P n).rank = r ^ n := Nat.cast_injective (R := ℂ) (by simp [← (shows n).apply_one (bounded n), one])
  have first : (P 1).Shows law ψ := by simpa using shows 1
  have norm k : ‖ψ k‖ ≤ r := by simpa [rank] using norm_le_rank first (bounded 1) k
  have terms := first.isTerms (bounded 1) (eq 1) curve dis
  obtain ⟨x, x0, size⟩ := (P 1).gamma.finite_toSet.isBounded.exists_pos_norm_le
  have near : ∀ᵐ u ∂archMeasure, r - (∫ k, ψ k ∂κ u).re ≤ r * (x * u) := by
    filter_upwards [terms.real, ae_arch_pos] with u e u0
    have card : (P 1).gamma.card = r := by simp [Phase.card_gamma, rank]
    have := (Complex.re_le_norm _).trans <| Phase.norm_sum_le (f := fun μ => 1 - Complex.exp (-μ * u)) card.le (mul_pos x0 u0).le fun μ m =>
      le_trans (by simpa using norm_cexp_sub_le (σ := 0) (s := 0) u0.le le_rfl (terms.re_nonneg (norm_integral_kernel_le κ norm) μ m))
        (mul_le_mul_of_nonneg_right (size μ m) u0.le)
    simpa [e, Parameter.realTerm, Multiset.sum_map_sub, card] using this
  have scale (n : ℕ) k : ((ψ k / r) ^ n).re = ((r : ℝ) ^ n)⁻¹ * ((ψ ^ n) k).re := by
    rw [div_pow, ← Nat.cast_pow, Complex.div_natCast_re]; simp [div_eq_inv_mul]
  have int (n : ℕ) u : Integrable (fun k => 1 - ((ψ k / r) ^ n).re) (κ u) := integrable_of_sheet (by have := first.continuous; fun_prop) _
  have mean (n : ℕ) u : (r : ℝ) ^ n - (∫ k, (ψ ^ n) k ∂κ u).re = r ^ n * ∫ k, 1 - ((ψ k / r) ^ n).re ∂κ u := by
    have i := integrable_of_sheet (shows n).continuous (κ u)
    simp only [scale, ← integral_const_mul, mul_one_sub, mul_inv_cancel_left₀ (show (r : ℝ) ^ n ≠ 0 by positivity)]
    exact ((integral_sub (integrable_const _) i.re).trans (by rw [integral_re i]; simp)).symm
  refine ⟨|β 0 * log M + C + 3 * β 0 * log (3 + x)| / log 2 + 6 * β 0, fun n => ?_⟩
  have := main (x := n ^ 2 * x) (shows n) (bounded n) (eq n) (by positivity) <| near.mono fun u near => by
    have a := integral_mono (int n u) ((int 1 u).const_mul (n ^ 2)) fun k => by
      simpa only [pow_one] using one_sub_re_pow_le (z := ψ k / r) (by simpa using div_le_one_of_le₀ (norm k) r.cast_nonneg) n
    have b := mean 1 u
    rw [pow_one, pow_one] at b
    rw [b, mul_le_mul_iff_right₀ (by positivity)] at near
    grw [rank, Nat.cast_pow, mean, a, integral_const_mul, near]
    exact le_of_eq (by ring)
  have cond : log (N n) ≤ (P n).rank * log M := (log_le_log (mod_cast (eq n).1) (mod_cast le n)).trans (log_pow (M : ℝ) _).le
  have arch : log (3 + n ^ 2 * x) ≤ log (3 + x) + 2 * log (2 + n) := by
    rw [two_mul, ← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (sub_nonneg.1 (by ring_nf; positivity))
  have const (a : ℝ) : a ≤ |a| / log 2 * log (2 + n) := by
    rw [div_mul_comm]
    exact (le_abs_self a).trans (le_mul_of_one_le_left (abs_nonneg a) ((one_le_div (by positivity)).2 (log_le_log two_pos (by simp))))
  simp only [scale]
  refine le_trans ((le_inv_mul_iff₀ (by positivity)).2 ?_)
    (atOne_smul Q ((exists_isCompletion curve dis (shows n).1).1.comp Complex.reCLM.contDiff) ((r : ℝ) ^ n)⁻¹ hβ).ge
  refine le_trans ?_ this
  rw [rank, Nat.cast_pow] at cond ⊢
  linear_combination β 0 * cond + 3 * β 0 * (r : ℝ) ^ n * arch + (r : ℝ) ^ n * const (β 0 * log M + C + 3 * β 0 * log (3 + x))

end Pairing

variable [IsAlgClosed Ω] {K : Type} [Group K] [TowerGroup K] {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {𝒮 : Set (Parameter 𝔔)}
  {T : Tower K Ω G}

theorem IsComplete.logConductor_of_characters (h : IsComplete σ 𝒮) {J : Type} [Finite J] {w : J → ℕ} {τ : J → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    {χ : J → K → ℂ} (char : ∀ j, T.HasCharacter σ (w j) (τ j) (χ j)) (faithful : ∀ k, (∀ j, χ j k = χ j 1) → T.rep k = 1) :
    T.LogConductor := by
  choose L level using fun j => (char j).exists_level
  obtain ⟨N, le⟩ := Finite.exists_ge L
  obtain ⟨K', _, _, law, pr, V, Q, cover, -, ker⟩ := T.jointCover N
  have triv j k (e : pr k = 1) : χ j k = χ j 1 := level j k (le j ((ker k).1 e).1) ((ker k).1 e).2
  choose bad ar using fun j => (char j).isArithmetic
  choose ψ shows eq using fun j => (char j).exists_shows h.1 (h.exists_belongs (ar j)).choose_spec cover (triv j)
  choose r U cont trace using fun j => (shows j).isTrace.exists_unitary (shows j).continuous
  obtain ⟨β, test, -⟩ := exists_shrinking 0
  obtain ⟨hβ, range, one⟩ := test 0
  refine T.logConductor_of_powers cover N (fun k a b => (ker k).2 ⟨a, b⟩) (fun j : {j // 0 < r j} => U j) (cont ·.1)
    (fun k _ all => faithful k fun j => ?_) hβ (fun u => (range u).1) (by simp [one.eq_of_nhds]) fun ⟨j, pos⟩ => ?_
  · have : U j (pr k) = 1 := Subtype.ext (Matrix.ext fun a _ => by rw [all ⟨j, a.pos⟩])
    rw [← eq, ← eq, trace, trace, this, map_one, map_one]
  obtain ⟨M, conductor⟩ := h.exists_conductor_le fun _ : Unit => ar j
  simp only [← trace, Fintype.card_fin]
  refine Pairing.exists_le_powers (𝔔 := 𝔔) (M := M) cover.hasCurve hβ (range 0).1 pos (by simp [trace]) fun n => ?_
  have power := Tower.hasCharacter_prod (fun _ => char j) (.replicate n ())
  obtain ⟨P, b⟩ := h.exists_belongs power.isArithmetic.choose_spec
  obtain ⟨ψ', s, e⟩ := power.exists_shows h.1 b cover fun k e => by simp [triv j k e]
  obtain rfl : ψ' = ψ j ^ n := funext (cover.surjective.forall.2 fun k => by simp [e, eq])
  exact ⟨P, s, h.isBounded b.mem, conductor _ P b⟩

theorem IsComplete.logConductor (h : IsComplete σ 𝒮) (M : T.Members σ) : T.LogConductor :=
  h.logConductor_of_characters (fun m => (M.realises m).hasCharacter_ind (M.arithmetic m)) fun k e => by
    have : (T.rep k).trace = (T.rep 1).trace := by simp only [M.trace_rep, e]
    rw [← T.rep.map_one, eq_comm, ← T.lieDist_eq_zero, T.lieDist_eq]
    simp [this, two_mul]

end FontaineMazurTheory.Local.Parameters
