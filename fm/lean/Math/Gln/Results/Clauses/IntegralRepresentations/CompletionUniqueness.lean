import Gln.Results.Clauses.IntegralRepresentations.FunctionalEquationStatements
import Gln.Results.Clauses.IntegralRepresentations.Burnside
import Gln.Results.Clauses.IntegralRepresentations.Flags
import Gln.Results.Clauses.IntegralRepresentations.CompositionSeries
import Gln.Results.Clauses.IntegralRepresentations.PowerSums
import Gln.Results.Clauses.IntegralRepresentations.FrobeniusElements
import Gln.Results.Clauses.IntegralRepresentations.FinitePlaces
import Gln.Results.Clauses.IntegralRepresentations.CyclotomicCharacter
import Gln.Results.Clauses.IntegralRepresentations.JordanHolder
import Gln.Results.Clauses.IntegralRepresentations.ScalarDescent
import Gln.Results.Clauses.IntegralRepresentations.TransportOfStructure
import Gln.Results.Clauses.IntegralRepresentations.Towers
import Gln.Results.Clauses.IntegralRepresentations.InducedCharacter
import Gln.Results.Clauses.IntegralRepresentations.EulerProducts
import Gln.Results.Clauses.IntegralRepresentations.ConjugateConstituents
import Gln.Results.Clauses.IntegralRepresentations.NumberFieldPrimeSum
import Gln.Results.Clauses.IntegralRepresentations.PadicModel
import Gln.Results.Clauses.IntegralRepresentations.Purity
import Gln.Results.Clauses.IntegralRepresentations.RiemannHypothesis

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open Filter Topology
open scoped Classical ComplexConjugate

namespace CompletionUniqueness

def HasEquation (c : ℝ) (η : ℂ) (f : ℂ → ℂ) : Prop := ∀ᶠ s in codiscrete ℂ, f s = η * conj (f (c - conj s))

theorem tendsto_reflection (c s : ℂ) : Tendsto (fun z => c - conj z) (𝓝[≠] s) (𝓝[≠] (c - conj s)) :=
  ContinuousWithinAt.tendsto_nhdsWithin (f := fun z => c - conj z) (Continuous.continuousWithinAt (by fun_prop))
    fun _ hz h => hz ((starRingEnd ℂ).injective (sub_right_injective h))

theorem eq_of_codiscrete {f g : ℂ → ℂ} {s : ℂ} (h : ∀ᶠ z in codiscrete ℂ, f z = g z) (hf : ContinuousAt f s) (hg : ContinuousAt g s) :
    f s = g s :=
  tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s) (hf.mono_left nhdsWithin_le_nhds) (hg.mono_left nhdsWithin_le_nhds)
    (h.filter_mono (nhdsNE_le_codiscrete s))

theorem eventuallyEq_of_halfPlane {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) {a : ℝ} (h : ∀ s : ℂ, a < s.re → f s = g s)
    (s : ℂ) : f =ᶠ[𝓝[≠] s] g := by
  have h₁ : meromorphicOrderAt (f - g) (a + 1) = ⊤ := by
    refine meromorphicOrderAt_eq_top_iff.2 (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show a < ((a : ℂ) + 1).re by simp)] with z hz
    exact sub_eq_zero.2 (h z hz)
  have h₂ := (hf.sub hg).meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected (y := s) isPreconnected_univ trivial trivial h₁
  exact (meromorphicOrderAt_eq_top_iff.1 h₂).mono fun _ => sub_eq_zero.1

theorem HasEquation.congr {c a : ℝ} {η : ℂ} {f g : ℂ → ℂ} (h : HasEquation c η f) (hf : Meromorphic f) (hg : Meromorphic g)
    (hfg : ∀ s : ℂ, a < s.re → f s = g s) : HasEquation c η g := by
  have he := eventuallyEq_of_halfPlane hf hg hfg
  refine eventually_codiscrete_iff_forall_eventually_nhdsNE.2 fun s => ?_
  filter_upwards [Eventually.filter_mono (nhdsNE_le_codiscrete s) h, he s, (tendsto_reflection c s).eventually (he _)] with z h₁ h₂ h₃
  rw [← h₂, ← h₃, h₁]

theorem HasEquation.order_eq_zero {c : ℝ} {η : ℂ} {f : ℂ → ℂ} (h : HasEquation c η f) (hf : Meromorphic f)
    (hr : ∀ s : ℂ, c / 2 ≤ s.re → ContinuousAt f s ∧ f s ≠ 0) (s : ℂ) : meromorphicOrderAt f s = 0 := by
  have hη : η ≠ 0 := by
    rintro rfl
    obtain ⟨h₁, h₂⟩ := hr (c / 2) (by simp)
    exact h₂ (eq_of_codiscrete (g := fun _ => 0) (by simpa [HasEquation] using h) h₁ continuousAt_const)
  rw [← tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hf s)]
  rcases le_total (c / 2) s.re with hs | hs
  · exact ⟨_, (hr s hs).2, (hr s hs).1.mono_left nhdsWithin_le_nhds⟩
  · obtain ⟨h₁, h₂⟩ := hr (c - conj s) (by simp; linarith)
    refine ⟨η * conj (f (c - conj s)), mul_ne_zero hη (by simpa using h₂), ?_⟩
    refine Tendsto.congr' (EventuallyEq.symm (Eventually.filter_mono (nhdsNE_le_codiscrete s) h)) ?_
    exact ((h₁.mono_left nhdsWithin_le_nhds).comp (tendsto_reflection c s)).star.const_mul η

theorem differentiable_cpow {Q : ℝ} (hQ : 0 < Q) : Differentiable ℂ fun s : ℂ => (Q : ℂ) ^ s :=
  differentiable_id.const_cpow (.inl (by exact_mod_cast hQ.ne'))

theorem cpow_ne_zero {Q : ℝ} (hQ : 0 < Q) (s : ℂ) : (Q : ℂ) ^ s ≠ 0 := by simp [hQ.ne']

theorem meromorphic_of_entire {f : ℂ → ℂ} (h : Differentiable ℂ f) : Meromorphic f := fun s => (h.analyticAt s).meromorphicAt

theorem HasEquation.of_cpow {c q : ℝ} {η : ℂ} (hq : 0 < q) (h : HasEquation c η fun s => (q : ℂ) ^ s) : q = 1 ∧ η = 1 := by
  have hc := (differentiable_cpow hq).continuous
  have he (x : ℝ) : ((q ^ x : ℝ) : ℂ) = η * (q ^ (c - x) : ℝ) := by
    have := eq_of_codiscrete (s := x) h hc.continuousAt
      (continuous_const.mul (hc.comp (continuous_const.sub Complex.continuous_conj)).star).continuousAt
    simpa only [Complex.conj_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hq.le] using this
  obtain rfl : η = 1 := by
    have := he (c / 2)
    rw [sub_half] at this
    exact (mul_eq_right₀ (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hq _).ne')).1 this.symm
  refine ⟨by_contra fun h₁ => ?_, rfl⟩
  have := he (c / 2 + 1)
  rw [one_mul, Complex.ofReal_inj, Real.rpow_right_inj hq h₁] at this
  linarith

theorem meromorphic_prod {I : Type} (t : Multiset I) (f : I → ℂ → ℂ) (h : ∀ i, Meromorphic (f i)) :
    Meromorphic fun s => (t.map fun i => f i s).prod := by
  induction t using Multiset.induction with
  | empty => exact Meromorphic.const (1 : ℂ)
  | cons i t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h i).mul ih

theorem regular_prod {I : Type} (t : Multiset I) (f : I → ℂ → ℂ) {s : ℂ} (h : ∀ i ∈ t, ContinuousAt (f i) s ∧ f i s ≠ 0) :
    ContinuousAt (fun s => (t.map fun i => f i s).prod) s ∧ (t.map fun i => f i s).prod ≠ 0 :=
  ⟨tendsto_multiset_prod t fun i hi => (h i hi).1, Multiset.prod_ne_zero fun h₀ => by
    obtain ⟨i, hi, h₁⟩ := Multiset.mem_map.1 h₀
    exact (h i hi).2 h₁⟩

theorem differentiable_term (e : Nat.Primes × ℂ) : Differentiable ℂ fun s : ℂ => 1 - e.2 * (e.1 : ℂ) ^ (-s) :=
  ((differentiable_neg.const_cpow (.inl (by exact_mod_cast e.1.2.ne_zero))).const_mul _).const_sub _

theorem meromorphic_eval (R : FiniteProduct) : Meromorphic R.eval :=
  (meromorphic_prod R.num _ fun e => meromorphic_of_entire (differentiable_term e)).div
    (meromorphic_prod R.den _ fun e => meromorphic_of_entire (differentiable_term e))

theorem regular_eval {R : FiniteProduct} {a : ℝ} (h : ∀ e ∈ R.num + R.den, ‖e.2‖ < (e.1 : ℝ) ^ a) {s : ℂ} (hs : a ≤ s.re) :
    ContinuousAt R.eval s ∧ R.eval s ≠ 0 := by
  have key (e) (he : e ∈ R.num + R.den) : 1 - e.2 * (e.1 : ℂ) ^ (-s) ≠ 0 := by
    intro h₀
    rw [sub_eq_zero, Complex.cpow_neg, ← div_eq_mul_inv] at h₀
    have := h e he
    rw [eq_of_div_eq_one h₀.symm, Complex.norm_natCast_cpow_of_pos e.1.2.pos] at this
    exact this.not_ge (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast e.1.2.one_le) hs)
  have h₁ := regular_prod R.num _ fun e he => ⟨(differentiable_term e s).continuousAt, key e (Multiset.mem_add.2 (.inl he))⟩
  have h₂ := regular_prod R.den _ fun e he => ⟨(differentiable_term e s).continuousAt, key e (Multiset.mem_add.2 (.inr he))⟩
  exact ⟨h₁.1.div h₂.1 h₂.2, div_ne_zero h₁.2 h₂.2⟩

theorem differentiable_gamma_inv (a m : ℂ) : Differentiable ℂ fun s => (Complex.Gammaℝ (s - a + m))⁻¹ :=
  Complex.differentiable_Gammaℝ_inv.comp (f := fun s => s - a + m) (by fun_prop)

def extraFactor (w : ℕ) (μ : Multiset ℂ) (R : FiniteProduct) (s : ℂ) : ℂ :=
  (μ.map fun m => Complex.Gammaℝ (s - w / 2 + m)).prod * R.eval s

theorem meromorphic_extraFactor (w : ℕ) (μ : Multiset ℂ) (R : FiniteProduct) : Meromorphic (extraFactor w μ R) :=
  (meromorphic_prod μ (fun m s => Complex.Gammaℝ (s - w / 2 + m)) fun m s =>
    MeromorphicAt.inv_iff.1 (meromorphic_of_entire (differentiable_gamma_inv _ m) s)).mul (meromorphic_eval R)

theorem regular_extraFactor {w : ℕ} {μ : Multiset ℂ} {R : FiniteProduct} (hμ : ∀ m ∈ μ, -1 / 2 < m.re)
    (hR : ∀ e ∈ R.num + R.den, ‖e.2‖ < (e.1 : ℝ) ^ (((w : ℝ) + 1) / 2)) {s : ℂ} (hs : ((w : ℝ) + 1) / 2 ≤ s.re) :
    ContinuousAt (extraFactor w μ R) s ∧ extraFactor w μ R s ≠ 0 := by
  have h₁ := regular_prod (s := s) μ (fun m s => Complex.Gammaℝ (s - w / 2 + m)) fun m hm => by
    have h₀ : Complex.Gammaℝ (s - w / 2 + m) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hμ m hm])
    exact ⟨by simpa [Pi.inv_def] using (differentiable_gamma_inv (w / 2) m s).continuousAt.inv₀ (inv_ne_zero h₀), h₀⟩
  have h₂ := regular_eval hR hs
  exact ⟨h₁.1.mul h₂.1, mul_ne_zero h₁.2 h₂.2⟩

theorem eq_of_order_div (hdiv : St_divisors) {w : ℕ} {μ μ' : Multiset ℂ} {R R' : FiniteProduct}
    (h : ∀ s, meromorphicOrderAt (extraFactor w μ R / extraFactor w μ' R') s = 0) :
    μ = μ' ∧ ∀ᶠ s in codiscrete ℂ, R.eval s = R'.eval s := by
  have he (μ : Multiset ℂ) (R : FiniteProduct) :
      (fun s => ((μ.map (· - (w : ℂ) / 2)).map fun m => Complex.Gammaℝ (s + m)).prod * R.eval s) = extraFactor w μ R := by
    ext s
    simp only [extraFactor, Multiset.map_map, Function.comp_def, sub_add_eq_add_sub, add_sub_assoc]
  refine (hdiv (μ.map (· - (w : ℂ) / 2)) (μ'.map (· - (w : ℂ) / 2)) R R' fun s => ?_).imp_left
    fun h => Multiset.map_injective sub_left_injective h
  have := h s
  rw [meromorphicOrderAt_div (meromorphic_extraFactor _ _ _ s) (meromorphic_extraFactor _ _ _ s)] at this
  rw [he, he]
  refine (LinearOrderedAddCommGroupWithTop.sub_eq_zero fun h₀ => ?_).1 this
  simp [h₀] at this

theorem order_prod {r : ℕ} (ξ : Fin r → ℂ → ℂ) (h : ∀ i, ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖ξ i s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ)))
    (δ : ℝ) (hδ : δ > 0) : ∃ C : ℝ, ∀ s, ‖∏ i, ξ i s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ)) := by
  choose C hC using fun i => h i (δ / 2) (half_pos hδ)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x : ℝ, 0 ≤ x → r * x ^ (1 + δ / 2) ≤ B + x ^ (1 + δ) := by
    obtain ⟨y, hy, hy₀⟩ := (((tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop r).and (eventually_ge_atTop 0)).exists
    refine ⟨r * y ^ (1 + δ / 2), fun x hx => ?_⟩
    rcases le_total x y with hxy | hxy
    · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [show 1 + δ = δ / 2 + (1 + δ / 2) by ring, Real.rpow_add' (y := δ / 2) hx (by positivity)]
      exact mul_le_mul_of_nonneg_right (hy.trans (by gcongr)) (by positivity)
  refine ⟨|∏ i, C i| * Real.exp B, fun s => ?_⟩
  calc ‖∏ i, ξ i s‖ ≤ ∏ i, C i * Real.exp (‖s‖ ^ (1 + δ / 2)) := by rw [norm_prod]; gcongr with i; exact hC i s
    _ = (∏ i, C i) * Real.exp (r * ‖s‖ ^ (1 + δ / 2)) := by simp [Finset.prod_mul_distrib, Real.exp_nat_mul]
    _ ≤ |∏ i, C i| * Real.exp (B + ‖s‖ ^ (1 + δ)) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (hB _ (norm_nonneg s))) (by positivity) (abs_nonneg _)
    _ = _ := by rw [Real.exp_add, mul_assoc]

theorem prod_map_sum {I A : Type} (t : Finset I) (H : I → Multiset A) (f : A → ℂ) :
    ((∑ i ∈ t, H i).map f).prod = ∏ i ∈ t, ((H i).map f).prod := by
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.map_add, Multiset.prod_add, ih]

theorem prod_cpow {I : Type} (t : Finset I) (Q : I → ℝ) (hQ : ∀ i, 0 ≤ Q i) (s : ℂ) :
    ((∏ i ∈ t, Q i : ℝ) : ℂ) ^ s = ∏ i ∈ t, (Q i : ℂ) ^ s := by
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hQ i) (Finset.prod_nonneg fun j _ => hQ j), ih]

theorem isCompletion_prod {K : Type} [Field K] [NumberField K] {ℓ d r w : ℕ} [Fact ℓ.Prime] {U : Rep K ℓ d} {e m : Fin r → ℕ}
    {T : ∀ i, Rep K ℓ (e i)} {ι : PadicAlgCl ℓ →+* ℂ} {S : Set (Place K)} {D : Fin r → CompletionData} {ξ : Fin r → ℂ → ℂ}
    (h : ∀ i, IsCompletion (T i) ι S w (m i) (D i) (ξ i)) (hd : d = ∑ i, e i)
    (hU : ∀ v ∉ S, ∀ s, U.eulerFactor ι v s = ∏ i, (T i).eulerFactor ι v s) :
    IsCompletion U ι S w (∑ i, m i)
      ⟨∑ i, (D i).a, ∑ i, (D i).b, ∑ i, (D i).H, ∏ i, (D i).Q, ∏ i, (D i).η, ⟨∑ i, (D i).R.num, ∑ i, (D i).R.den⟩⟩
      fun s => ∏ i, ξ i s where
  odd hw := by
    dsimp only
    exact ⟨Finset.sum_eq_zero fun i _ => ((h i).odd hw).1, Finset.sum_eq_zero fun i _ => ((h i).odd hw).2⟩
  lt k hk := by
    dsimp only at hk
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hk
    exact (h i).lt k hi
  degree := by
    simp only [hd, Multiset.card_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, (h _).degree]
  Q_pos := Finset.prod_pos (s := .univ) fun i _ => (h i).Q_pos
  norm_η := by simp [(h _).norm_η]
  norm_R x hx := by
    simp only [← Finset.sum_add_distrib] at hx
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
    exact (h i).norm_R x hi
  product s hs := by
    choose L hL hξ using fun i => (h i).product s hs
    refine ⟨∏ i, L i, HasProd.congr_fun (hasProd_prod fun i _ => hL i) fun v => hU v v.2 s, ?_⟩
    simp only [hξ, CompletionData.gamma, FiniteProduct.eval, prod_map_sum, prod_cpow _ _ fun i => (h i).Q_pos.le,
      Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  entire := by
    have := fun i => (h i).entire
    fun_prop
  order := order_prod ξ fun i => (h i).order
  equation s := by
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (h i).equation s
  riemann s hs := by
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 hs
    exact (h i).riemann s hi

end CompletionUniqueness

open CompletionUniqueness

theorem unique (hdiv : St_divisors) : St_unique := by
  intro K _ _ ℓ d w _ U ι S Q μ η R Q' μ' η' R' hL h h'
  obtain ⟨Λ, hm, hΛ, he⟩ := h.out
  obtain ⟨Λ', hm', hΛ', he'⟩ := h'.out
  have hq : 0 < Q / Q' := div_pos h.Q_pos h'.Q_pos
  have hpow := meromorphic_of_entire (differentiable_cpow hq)
  have hmer := hpow.mul ((meromorphic_extraFactor w μ R).div (meromorphic_extraFactor w μ' R'))
  have h₁ : HasEquation (w + 1) (η / η') (Λ / Λ') := by
    filter_upwards [he, he'] with s hs hs'
    simp [hs, hs', mul_div_mul_comm]
  have h₂ := h₁.congr (a := w / 2 + 1) (meromorphicOn_univ.1 (hm.div hm')) hmer fun s hs => by
    obtain ⟨L, hp, hv⟩ := hΛ s hs
    obtain ⟨L', hp', hv'⟩ := hΛ' s hs
    obtain rfl : L = L' := HasProd.unique hp hp'
    simp only [Pi.mul_apply, Pi.div_apply, extraFactor]
    rw [hv, hv', mul_div_mul_right _ _ (hL s L hs hp), Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg h.Q_pos.le h'.Q_pos.le]
    ring
  have h₃ := h₂.order_eq_zero hmer fun s hs => by
    have k := regular_extraFactor h.re_shift h.norm_R hs
    have k' := regular_extraFactor h'.re_shift h'.norm_R hs
    exact ⟨(differentiable_cpow hq s).continuousAt.mul (k.1.div k'.1 k'.2), mul_ne_zero (cpow_ne_zero hq s) (div_ne_zero k.2 k'.2)⟩
  obtain ⟨rfl, hR⟩ := eq_of_order_div hdiv fun s =>
    (meromorphicOrderAt_mul_of_ne_zero ((differentiable_cpow hq).analyticAt s) (cpow_ne_zero hq s)).symm.trans (h₃ s)
  have hR' (s : ℂ) (hs : ((w : ℝ) + 1) / 2 ≤ s.re) : R.eval s = R'.eval s :=
    eq_of_codiscrete hR (regular_eval h.norm_R hs).1 (regular_eval h'.norm_R hs).1
  have h₄ := h₂.congr (a := (w + 1) / 2) hmer hpow fun s hs => by
    have : extraFactor w μ R s = extraFactor w μ R' s := by simp only [extraFactor, hR' s hs.le]
    rw [Pi.mul_apply, Pi.div_apply, this, div_self (regular_extraFactor h'.re_shift h'.norm_R hs.le).2, mul_one]
  obtain ⟨hQ, hη⟩ := h₄.of_cpow hq
  exact ⟨eq_of_div_eq_one hQ, rfl, eq_of_div_eq_one hη, hR'⟩

theorem completion (hnumberFieldArith : NumberFieldArithmeticProperties) (hcomp : St_completion_one) : St_completion := by
  have hsf := series_facts series flag_charpoly split_unique iso_charpoly subquotient charpoly_of_traces
  have hmod := model hnumberFieldArith entries restriction hsf places irred_map split_unique flag_charpoly series charpoly_of_traces
  have hone := one_constituent hmod hnumberFieldArith places frobenius «local» (cyclotomic_facts places) shift
  intro K _ _ ℓ n d w _ ρ U hρ hU c ι S hS
  have hc (i) := hU _ _ (LRiemann.factor_isConstituent c i)
  choose D ξ h using fun i => hcomp K ℓ n _ w ρ (c.factor i) ι S hρ (hc i).1 (hc i).2 hS.finite hS.good
  have hd : d = ∑ i, c.dim i := Nat.cast_injective (R := PadicAlgCl ℓ) (by simpa [Rep.mat] using ((hsf K ℓ).charpoly U c 1).2.1)
  have hm : c.count (w / 2) = ∑ i, if Even w ∧ ∀ σ, (c.factor i).mat σ = cyclotomic ℓ σ ^ (w / 2) • 1 then 1 else 0 := by
    rw [Rep.Series.count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => if_congr (iff_and_self.2 fun hi => ?_) rfl rfl
    exact even_iff_two_dvd.2 ⟨_, (hone K ℓ n _ w ρ (c.factor i) ι S hρ (hc i).1 (hc i).2 hS.finite hS.good).1 _ hi⟩
  rw [hm]
  exact ⟨_, _, isCompletion_prod h hd fun v hv => LRiemann.eulerFactor_series hsf frobenius «local» c ι (hS.unramified v hv)⟩

end MainClauses.IntegralRep
