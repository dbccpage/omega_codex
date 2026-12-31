import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.Terms
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SmallForms

noncomputable section
namespace AutomorphicGLn.Family.Orthogonal
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField Filter MvPolynomial Real

variable {k : Type} [Field k] [NumberField k] {p₀ K N r m : ℕ} {ψ : AddChar (Adele k) Circle} {θ D y y' : ℝ} {b : Poly k}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)}

theorem isTest_of_le {f : G k N → ℂ} (hf : IsTest p₀ ψ y f) (le : y ≤ y') : IsTest p₀ ψ y' f :=
  { hf with support := fun g hg => by
              obtain ⟨u, hu, t, κ, hκ, eq, int, det⟩ := hf.support hg
              exact ⟨u, hu, t, κ, hκ, eq, int, le_trans (by gcongr) det⟩ }

theorem two_mul_lt (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) : 2 * K < N := by
  have := Nat.le_self_pow three_ne_zero K; omega

theorem bigQ_pow_le_exp (hN : 0 < N) (hθ : 2 * K ^ 2 ≤ θ * N) (hD : 0 ≤ D) : bigQ K N D ^ K ≤ exp (θ * D) := by
  rw [bigQ, ← exp_nat_mul, exp_le_exp, ← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hN)]
  nlinarith

theorem bigQ_lt_below (hb : IsNarrow F K N θ D y b) (hK : K ≠ 0) (hN : 0 < N) (hθ : 2 * K ^ 2 ≤ θ * N) (hD : 0 ≤ D) :
    ∀ x ∈ b.vars, bigQ K N D < below x.1 := fun x hx =>
  ((le_self_pow₀ (one_le_exp (by positivity)) hK).trans (bigQ_pow_le_exp hN hθ hD)).trans_lt (hb.large x hx)

theorem degLE_of_narrow (hb : IsNarrow F K N θ D y b) : HasDegreeLE (y + 1 / 4) b :=
  fun a ha => by linarith [(abs_le.1 (hb.near a ha)).2]

theorem norm_eval_parts (hb : IsNarrow F K N θ D y b) (e : r + (m + 1) = N) (hr : 1 ≤ r) (hrK : r ≤ K) {a}
    (ha : monomialDegree a < y - r * D / 3) {τ : Multiset (F.Form × ℝ)} (rank : (τ.map fun x => F.rank x.1).sum = r)
    (small : ∀ x ∈ τ, F.conductor x.1 ≤ exp (θ * D) ∧ |x.2| ≤ r / 2) :
    ‖eval (τ.map fun x => shift (F.seq x.1) x.2).sum ((parts m b).coeff a)‖ ≤ exp (-D ^ 2) := by
  refine le_of_eq_of_le ?_ (hb.small (τ.map fun x => (x.1, x.2 - m / 2)) r (by simp [rank]) hrK ?_ a ha hr)
  · rw [parts, eval_coeff_coprod, ← Multiset.sum_map_mul_left, Multiset.map_map]
    refine congrArg (fun t : Multiset _ => ‖(Converse.translate t.sum b).coeff a‖)
      (Multiset.map_congr rfl fun σ _ => funext fun x => ?_)
    simp only [Pi.mul_apply, Function.comp, shift, factor_pow, Complex.ofReal_exp]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [Multiset.forall_mem_map_iff]
    refine fun x hx => ⟨(small x hx).1, ?_⟩
    have := abs_le.1 (small x hx).2
    rw [← e, abs_le]; push_cast
    constructor <;> linarith [m.cast_nonneg (α := ℝ), r.cast_nonneg (α := ℝ)]

variable [IsImaginaryQuadratic k] (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hψ : IsChar p₀ ψ) (hK : 2 ≤ K)
  (hN : 100 * K ^ 3 ≤ N) (hθ : 2 * K ^ 2 ≤ θ * N) (e : r + (m + 1) = N) (hr : 1 ≤ r) (hrK : r ≤ K)
include hF hV hψ hK hN hθ hr hrK

theorem act_parts_le (c : ℝ) : ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ (y : ℝ) (b : Poly k), IsNarrow F K N θ D y b →
    (∀ a, ‖b.coeff a‖ ≤ 1) → ∀ f : G k N → ℂ, IsTest p₀ ψ (y + 1) f → Tame d 1 f → ∀ a, monomialDegree a < y - r * D / 3 →
    ∀ z h g, exp (-(K * D)) ≤ absDet g →
      ‖act ((parts m b).coeff a) (fun h => sharp e f (frame e h z g)) h‖ ≤ exp (-c * D) := by
  obtain ⟨c₀, hc₀, count⟩ := exists_card_monomials_le k
  obtain ⟨d, hd⟩ := act_sharp_le hF hV hψ hK hN e hr hrK (c + (m + 3) * K + 1)
  refine ⟨d, ?_⟩
  filter_upwards [hd, eventually_ge_atTop c₀, eventually_ge_atTop 1, eventually_ge_atTop (d : ℝ)]
    with D hd D₀ D₁ Dd y b hb one f hf tame a ha z h g hg
  have K₂ : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hy : y + 1 ≤ K * D := by nlinarith [hb.le]
  have deg : HasDegreeLE (K * D) b := (degLE_of_narrow hb).mono (by linarith)
  have deg' := (degLE_parts (m := m) deg a).mono (sub_le_self _ (monomialDegree_nonneg a))
  set E := exp (2 * (K * D) + c₀ + (m + 1) * (K * D)) with hE
  have E₁ : 1 ≤ E := one_le_exp (by positivity)
  have nE : ‖((E⁻¹ : ℝ) : ℂ)‖ = E⁻¹ := by rw [Complex.norm_real, norm_of_nonneg (by positivity)]
  have ms : mass ((parts m b).coeff a) ≤ E := by
    refine (Finset.sum_le_card_nsmul _ _ (exp ((m + 1) * (K * D))) fun a' ha' => (norm_coeff_parts b a a').trans ?_).trans ?_
    · refine (mul_le_of_le_one_left (exp_pos _).le (one _)).trans ?_
      gcongr; exact deg _ (add_mem_support ha')
    · rw [nsmul_eq_mul, hE, exp_add]; gcongr; exact count _ _ deg'
  have := hd f (isTest_of_le hf hy) tame (((E⁻¹ : ℝ) : ℂ) • (parts m b).coeff a)
    (fun x hx => bigQ_lt_below hb (by omega) (by omega) hθ (by linarith) x (vars_parts (m := m) a (by
      rwa [smul_eq_C_mul, vars_C_mul _ (by exact_mod_cast (by positivity : E⁻¹ ≠ 0))] at hx)))
    (deg'.smul _) (by rw [mass_smul, nE]; exact inv_mul_le_one_of_le₀ ms (by positivity)) (fun τ rank small => by
      rw [smul_eval, norm_mul, nE]
      refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ E₁)).trans
        ((norm_eval_parts hb e hr hrK ha rank fun x hx =>
          ⟨(small x hx).1.trans (bigQ_pow_le_exp (by omega) hθ (by linarith)), (small x hx).2⟩).trans (exp_le_exp.2 (by nlinarith))))
    z g h hg
  rw [act_smul, Pi.smul_apply, norm_smul, nE, inv_mul_le_iff₀ (by positivity), hE, ← exp_add] at this
  exact this.trans (exp_le_exp.2 (by linarith))

theorem term_le (c : ℝ) : ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ (y : ℝ) (b : Poly k), IsNarrow F K N θ D y b →
    (∀ a, ‖b.coeff a‖ ≤ 1) → ∀ f : G k N → ℂ, IsTest p₀ ψ (y + 1) f → Tame d 1 f → ∀ z h,
    absDet h ≤ exp (-(9 / 10 * r * D)) → ∀ a ∈ (parts m b).support,
      Function.support (onShort e f z h ((parts m b).coeff a)) ⊆ quotSupp k (m + 1) (K * D - monomialDegree a) ∧
      ‖flickerIntegral₂ (act (normal (monomial a 1)) (onShort e f z h ((parts m b).coeff a)))‖ ≤ exp (-c * D) := by
  obtain ⟨C, low⟩ := low_term k e
  obtain ⟨d, hd⟩ := act_parts_le hF hV hψ hK hN hθ e hr hrK (c + C * K)
  have lt := two_mul_lt hK hN
  have K₂ : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have r₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have N₀ : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have big : Tendsto (bigQ K N) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop (by linarith)).atTop_div_const N₀)
  refine ⟨d, ?_⟩
  filter_upwards [hd, eventually_ge_atTop 4, eventually_ge_atTop (5 * ((m + 1).factorial * 2 ^ (m + 1) : ℝ) ^ 2 + 7),
    big.eventually_ge_atTop p₀, big.eventually_ge_atTop (discr k).natAbs] with D hd D₄ D₅ Qp Qd y b hb one f hf tame z h hh a ha
  have M₈ : 8 ≤ K * D := by nlinarith
  have rD : D ≤ r * D := by nlinarith
  have hy := hb.le
  have deg := degLE_parts (m := m) (degLE_of_narrow hb) a
  obtain ⟨a', ha', le⟩ := exists_le_of_mem_parts ha
  have ay := (monomialDegree_mono le).trans (degLE_of_narrow hb _ ha')
  have large (x) (hx : x ∈ a.support) := bigQ_lt_below hb (by omega) (by omega) hθ (by linarith) x
    ((mem_vars_iff_mem_support x).2 ⟨_, ha', Finsupp.support_mono le hx⟩)
  have sub : Function.support (onShort e f z h ((parts m b).coeff a)) ⊆ quotSupp k (m + 1) (K * D - monomialDegree a) :=
    fun g hg => quotSupp_subset (by linarith) (of_onShort_ne_zero e z hf deg hh hg).1
  refine ⟨sub, ?_⟩
  have cancel : N * (2 * K * D / N) = 2 * K * D := mul_div_cancel₀ _ N₀.ne'
  rcases lt_or_ge (monomialDegree a) (y - r * D / 3) with lo | hi
  · refine (low (K * D) (by linarith) _ (exp_pos _).le f z h _ a (by linarith) ?_ sub
      (hd y b hb one f hf tame a lo z h)).trans_eq (by rw [← exp_add]; congr 1; ring)
    exact (HasDegreeLE.monomial a 1).totalExponent_le (t := 2 * K * D / N) (by positivity) (by linarith)
      (fun x hx => (large x (by rwa [vars_monomial one_ne_zero] at hx)).le) a (by classical simp)
  · rw [high_term e z hψ hf deg hh (fun x hx => ⟨fun eq => ?_, fun dvd => ?_, ?_⟩) (by linarith), norm_zero]
    · positivity
    · exact Qp.not_gt (eq ▸ large x hx)
    · exact (Qd.trans_lt (large x hx)).not_ge
        (Nat.cast_le.2 (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero k)) (Int.natCast_dvd.1 dvd)))
    · have half : (N / 2 : ℝ) ≤ (m + 1 : ℕ) := by rw [div_le_iff₀ two_pos]; exact_mod_cast (by omega : N ≤ (m + 1) * 2)
      have lg : 2 * K * D / N ≤ log (below x.1) := (le_log_iff_exp_le ((exp_pos _).trans (large x hx))).2 (large x hx).le
      linarith [mul_le_mul half lg (by positivity) (Nat.cast_nonneg _)]

end AutomorphicGLn.Family.Orthogonal
