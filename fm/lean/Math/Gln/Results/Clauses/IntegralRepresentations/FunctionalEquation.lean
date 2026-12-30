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
import Gln.Results.Clauses.IntegralRepresentations.PadicModel
import Gln.Results.Clauses.IntegralRepresentations.Purity
import Gln.Results.Clauses.IntegralRepresentations.RiemannHypothesis

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix
open scoped Classical ComplexConjugate

namespace CompletedFunctionalEquationProof

theorem differentiable_terms (t : Multiset (Nat.Primes × ℂ)) :
    Differentiable ℂ fun s : ℂ => (t.map fun e => 1 - e.2 * (e.1 : ℂ) ^ (-s)).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons e t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (((differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 e.1.2.ne_zero))).const_mul _).const_sub _).mul ih

theorem differentiableOn_eval {R : FiniteProduct} {c : ℝ} (h : ∀ e ∈ R.num + R.den, ‖e.2‖ ≤ (e.1 : ℝ) ^ c) :
    DifferentiableOn ℂ R.eval {s | c < s.re} := by
  refine (differentiable_terms _).differentiableOn.div (differentiable_terms _).differentiableOn fun s hs h0 => ?_
  obtain ⟨e, he, h1⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h0)
  have hp : (1 : ℝ) < (e.1 : ℕ) := by exact_mod_cast e.1.2.one_lt
  have h2 : ‖e.2 * (e.1 : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.cpow_neg, ← div_eq_mul_inv, norm_div, Complex.norm_natCast_cpow_of_pos e.1.2.pos,
      div_lt_one (Real.rpow_pos_of_pos (one_pos.trans hp) _)]
    exact (h e (Multiset.mem_add.2 (.inr he))).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hp hs)
  simp [← sub_eq_zero.1 h1] at h2

theorem meromorphic_of_differentiable {f : ℂ → ℂ} (h : Differentiable ℂ f) : Meromorphic f := fun s => (h.analyticAt s).meromorphicAt

theorem meromorphic_eval (R : FiniteProduct) : Meromorphic R.eval :=
  (meromorphic_of_differentiable (differentiable_terms _)).div (meromorphic_of_differentiable (differentiable_terms _))

theorem differentiable_gamma_inv (D : CompletionData) (w : ℕ) : Differentiable ℂ fun s => (D.gamma w s)⁻¹ := by
  simp only [CompletionData.gamma, mul_inv, ← inv_pow]
  refine (((Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.sub_const _)).pow _).mul
    ((Complex.differentiable_Gammaℝ_inv.comp ((differentiable_id.sub_const _).add_const _)).pow _)).mul ?_
  induction D.H using Multiset.induction_on with
  | empty => simp
  | cons h H ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv]
    exact (Complex.differentiable_Gammaℂ_inv.comp (differentiable_id.sub_const _)).mul ih

theorem meromorphic_gamma (D : CompletionData) (w : ℕ) : Meromorphic (D.gamma w) := by
  convert (meromorphic_of_differentiable (differentiable_gamma_inv D w)).inv
  ext s
  simp

theorem eqOn_of_halfPlane {f g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V) (hf : DifferentiableOn ℂ f V)
    (hg : DifferentiableOn ℂ g V) {c : ℝ} (hsub : ∀ s : ℂ, c < s.re → s ∈ V) (h : ∀ s : ℂ, c < s.re → f s = g s) : V.EqOn f g := by
  have h1 : c < (c + 1 : ℂ).re := by simp
  exact (hf.analyticOnNhd hV).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hV) hc (hsub _ h1)
    (eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1) h)

theorem conj_ofReal_cpow {x : ℝ} (hx : 0 ≤ x) (s : ℂ) : conj ((x : ℂ) ^ s) = (x : ℂ) ^ conj s := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hx]; exact Real.pi_ne_zero.symm), Complex.conj_ofReal]

theorem conj_natCast_cpow (q : ℕ) (s : ℂ) : conj ((q : ℂ) ^ s) = (q : ℂ) ^ conj s := by
  simpa using conj_ofReal_cpow q.cast_nonneg s

theorem conj_Gammaℝ (s : ℂ) : conj (Complex.Gammaℝ s) = Complex.Gammaℝ (conj s) := by
  simp only [Complex.Gammaℝ_def, map_mul, conj_ofReal_cpow Real.pi_nonneg, ← Complex.Gamma_conj, map_div₀, map_neg, map_ofNat]

theorem conj_Gammaℂ (s : ℂ) : conj (Complex.Gammaℂ s) = Complex.Gammaℂ (conj s) := by
  simp only [← Complex.Gammaℝ_mul_Gammaℝ_add_one, map_mul, conj_Gammaℝ, map_add, map_one]

def conjData (D : CompletionData) : CompletionData :=
  { D with η := conj D.η, R := ⟨D.R.num.map fun e => (e.1, conj e.2), D.R.den.map fun e => (e.1, conj e.2)⟩ }

theorem conj_gamma (D : CompletionData) (w : ℕ) (s : ℂ) : conj (D.gamma w s) = (conjData D).gamma w (conj s) := by
  simp [CompletionData.gamma, conjData, map_multiset_prod, conj_Gammaℝ, conj_Gammaℂ, map_ofNat]

theorem conj_eval (D : CompletionData) (s : ℂ) : conj (D.R.eval s) = (conjData D).R.eval (conj s) := by
  simp [FiniteProduct.eval, conjData, map_multiset_prod, conj_natCast_cpow]

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {d w m : ℕ} {U : Rep K ℓ d} {ι : PadicAlgCl ℓ →+* ℂ}
  {S : Set (Place K)} {D D' : CompletionData} {ξ ξ' : ℂ → ℂ}

theorem conj_eulerFactor {v : Place K} (h : ∃ P : ℤ[X], U.localPolynomial v = P.map (Int.castRingHom _)) (s : ℂ) :
    conj (U.eulerFactor ι v s) = U.eulerFactor ι v (conj s) := by
  obtain ⟨P, hP⟩ := h
  have h1 : ((U.localPolynomial v).map ι).roots.map conj = ((U.localPolynomial v).map ι).roots := by
    rw [← (IsAlgClosed.splits _).roots_map, hP]
    simp only [Polynomial.map_map]
    congr 2
    exact RingHom.ext_int _ _
  unfold Rep.eulerFactor
  conv_rhs => rw [← h1]
  simp [map_multiset_prod, conj_natCast_cpow]

theorem isCompletion_conj (h : IsCompletion U ι S w m D ξ) (hP : ∀ v ∉ S, ∃ P : ℤ[X], U.localPolynomial v = P.map (Int.castRingHom _)) :
    IsCompletion U ι S w m (conjData D) fun s => conj (ξ (conj s)) where
  odd := h.odd
  lt := h.lt
  degree := h.degree
  Q_pos := h.Q_pos
  norm_η := (Complex.norm_conj _).trans h.norm_η
  norm_R e he := by
    simp only [conjData, ← Multiset.map_add] at he
    obtain ⟨e, he', rfl⟩ := Multiset.mem_map.1 he
    exact (Complex.norm_conj _).trans_le (h.norm_R e he')
  product s hs := by
    obtain ⟨L, hL, hξ⟩ := h.product (conj s) hs
    refine ⟨conj L, (HasProd.map hL (starRingEnd ℂ) Complex.continuous_conj).congr_fun fun v => ?_, ?_⟩
    · simp [conj_eulerFactor (hP v v.2)]
    · simp only [hξ, map_mul, map_pow, map_sub, map_div₀, map_one, map_natCast, map_ofNat, conj_gamma, conj_eval,
        conj_ofReal_cpow h.Q_pos.le, Complex.conj_conj]
      rfl
  entire s := by simpa [Function.comp_def] using (h.entire (conj s)).conj_conj
  order δ hδ := (h.order δ hδ).imp fun C hC s => by simpa using hC (conj s)
  equation s := by
    rw [h.equation (conj s)]
    simp [conjData]
  riemann s hs := h.riemann (conj s) (by simpa using hs)

theorem completion_ne_zero (h : IsCompletion U ι S w m D ξ) {s : ℂ} (hs : (w : ℝ) / 2 + 1 < s.re) : ξ s ≠ 0 :=
  fun h0 => by linarith [h.riemann s h0]

theorem eulerProduct_ne_zero (h : IsCompletion U ι S w m D ξ) (s L : ℂ) (hs : (w : ℝ) / 2 + 1 < s.re)
    (hL : U.HasEulerProduct ι S s L) : L ≠ 0 := by
  rintro rfl
  obtain ⟨L, hL', hξ⟩ := h.product s hs
  exact completion_ne_zero h hs (by simp [hξ, HasProd.unique hL' hL])

theorem completion_unique (huniq : St_unique) (hweak : St_weak) (hinj : St_shifts_inj) (h : IsCompletion U ι S w m D ξ)
    (h' : IsCompletion U ι S w m D' ξ') : D'.a = D.a ∧ D'.b = D.b ∧ D'.H = D.H ∧ D'.Q = D.Q ∧ D'.η = D.η ∧
      (∀ s : ℂ, (w : ℝ) / 2 < s.re → D'.R.eval s = D.R.eval s) ∧ ξ' = ξ := by
  obtain ⟨hQ, hμ, hη, hR⟩ := huniq K ℓ d w U ι S _ _ _ _ _ _ _ _ (eulerProduct_ne_zero h) (hweak K ℓ d w m U ι S D' ξ' h')
    (hweak K ℓ d w m U ι S D ξ h)
  obtain ⟨ha, hb, hH⟩ := hinj D' D w h'.lt h.lt hμ
  refine ⟨ha, hb, hH, hQ, hη, fun s hs => ?_, funext fun s => ?_⟩
  · exact eqOn_of_halfPlane (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt _).isPreconnected
      (differentiableOn_eval h'.norm_R) (differentiableOn_eval h.norm_R) (c := (w + 1) / 2)
      (fun z hz => show (w : ℝ) / 2 < z.re by linarith) (fun z hz => hR z hz.le) hs
  · refine eqOn_of_halfPlane isOpen_univ isPreconnected_univ h'.entire.differentiableOn h.entire.differentiableOn (c := w / 2 + 1)
      (fun _ _ => trivial) (fun z hz => ?_) trivial
    obtain ⟨L, hL, hξ⟩ := h.product z hz
    obtain ⟨L', hL', hξ'⟩ := h'.product z hz
    simp only [hξ, hξ', CompletionData.gamma, ha, hb, hH, hQ, hR z (by linarith), HasProd.unique hL' hL]

theorem isUniqueCompletion (huniq : St_unique) (hweak : St_weak) (hinj : St_shifts_inj) (h : IsCompletion U ι S w m D ξ) :
    IsUniqueCompletion U ι S w m D ξ where
  completion := h
  unique _ _ := completion_unique huniq hweak hinj h
  unique_weak _ _ _ _ h' := huniq K ℓ d w U ι S _ _ _ _ _ _ _ _ (eulerProduct_ne_zero h) h' (hweak K ℓ d w m U ι S D ξ h)
  sign hP := by
    obtain ⟨-, -, -, -, hη, -, hξ⟩ := completion_unique huniq hweak hinj h (isCompletion_conj h hP)
    refine ⟨mul_self_eq_one_iff.1 ?_, fun s => ?_⟩
    · simpa [show conj D.η = D.η from hη, h.norm_η] using Complex.mul_conj' D.η
    · rw [h.equation s, ← congrFun hξ (w + 1 - s)]
      simp

theorem exists_meromorphic (h : IsCompletion U ι S w m D ξ) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re → U.HasEulerProduct ι S s (L s) := by
  refine ⟨fun s => ξ s / (((s - w / 2) * (s - w / 2 - 1)) ^ m * ((D.Q : ℂ) ^ s * D.gamma w s * D.R.eval s)), ?_, fun s hs => ?_⟩
  · have h1 : Meromorphic fun s : ℂ => ((s - w / 2) * (s - w / 2 - 1)) ^ m := meromorphic_of_differentiable (by fun_prop)
    have h2 : Meromorphic fun s : ℂ => (D.Q : ℂ) ^ s :=
      meromorphic_of_differentiable (differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 h.Q_pos.ne')))
    exact (meromorphic_of_differentiable h.entire).div (h1.mul ((h2.mul (meromorphic_gamma D w)).mul (meromorphic_eval D.R)))
  · obtain ⟨L, hL, hξ⟩ := h.product s hs
    rw [← mul_assoc] at hξ
    have h0 := left_ne_zero_of_mul (hξ.symm.trans_ne (completion_ne_zero h hs))
    simpa only [hξ, mul_div_cancel_left₀ _ h0] using hL

theorem weight_le (hser : St_series_facts) {c : U.Series} {w : Fin c.r → ℕ} (hw : IsPure c w) {θ : ℝ} (hθ : U.HasExponent θ)
    (i : Fin c.r) : (w i : ℝ) / 2 ≤ θ := by
  have hdvd : ((c.factor i).mat 1).charpoly ∣ (U.mat 1).charpoly := by
    rw [((hser K ℓ).charpoly U c 1).1]
    exact Finset.dvd_prod_of_mem (fun j => ((c.factor j).mat 1).charpoly) (Finset.mem_univ i)
  have hd : c.dim i ≤ d := by simpa using natDegree_le_of_dvd hdvd (charpoly_monic _).ne_zero
  refine le_trans ?_ ((hw.exponent ((c.irreducible i).1.trans_le hd)).2 hθ)
  gcongr
  exact Finset.le_sup (Finset.mem_univ i)

end CompletedFunctionalEquationProof

theorem functional_equation (hcomp : St_completion) (huniq : St_unique) (hweak : St_weak) (hinj : St_shifts_inj) :
    St_functional_equation := by
  intro K _ _ ℓ _ n d ρ U w hρ hU c ι S hS
  obtain ⟨D, ξ, h⟩ := hcomp K ℓ n d w ρ U hρ hU c ι S hS
  exact ⟨D, ξ, CompletedFunctionalEquationProof.isUniqueCompletion huniq hweak hinj h⟩

theorem continuation (hnumberFieldArith : NumberFieldArithmeticProperties) (hone : St_completion_one) : St_continuation := by
  have hser := series_facts series flag_charpoly split_unique iso_charpoly subquotient charpoly_of_traces
  have hmod := model hnumberFieldArith entries restriction hser places irred_map split_unique flag_charpoly series charpoly_of_traces
  have hpur := purity hnumberFieldArith hmod hser places frobenius embedding iso_charpoly int_root weight_part
  intro K _ _ ℓ _ n ρ θ hθ ι S hS
  obtain ⟨c⟩ := (hser K ℓ).series ρ
  obtain ⟨w, hw⟩ := hpur K ℓ n ρ ⟨θ, hθ⟩ c
  choose D ξ h using fun i =>
    hone K ℓ n _ (w i) ρ (c.factor i) ι S ⟨θ, hθ⟩ (LRiemann.factor_isConstituent c i) (hw.weight i) hS.finite hS.good
  choose L hmer hL using fun i => CompletedFunctionalEquationProof.exists_meromorphic (h i)
  refine ⟨fun s => ∏ i, L i s, fun s _ => MeromorphicAt.fun_prod fun i _ => hmer i s, fun s hs => ?_⟩
  exact (hasProd_prod fun i _ => hL i s (by linarith [CompletedFunctionalEquationProof.weight_le hser hw hθ i])).congr_fun fun v =>
    LRiemann.eulerFactor_series hser frobenius «local» c ι (hS.unramified v v.2) s

end MainClauses.IntegralRep
