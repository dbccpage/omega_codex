import Gln.Reciprocity.FontaineMazur.Local.Parameters.LocalTerms
import Gln.Reciprocity.FontaineMazur.Local.Parameters.FunctionalEquations
import Gln.ForMathlib.Analysis.Digamma.Gauss
import Gln.ForMathlib.NumberTheory.ExplicitFormula.Growth

noncomputable section

open MeasureTheory Complex Set Filter Topology FontaineMazurTheory.Automorphy.Completion
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Parameters.Phase

open Order Parameter Parameter.Factors

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {𝔔 : ∀ p, PrimeAbove Ω p} {P : Parameter 𝔔} {N m : ℕ} {s z : ℂ}
  {B t : ℝ → ℂ} {c : ℝ}

theorem card_gamma (P : Parameter 𝔔) : P.gamma.card = P.rank := by
  simp only [Parameter.gamma, Parameter.rank, Parameter.angles, Multiset.card_bind]
  exact congrArg _ (Multiset.map_congr rfl fun ⟨a, _⟩ _ => by cases a <;> rfl)

theorem lt_re_gamma {θ : ℝ} (a : P.IsBounded θ) : ∀ μ ∈ P.gamma, -θ < μ.re := by
  simp only [Parameter.gamma, Multiset.mem_bind, Multiset.mem_map]
  rintro _ ⟨⟨A, t⟩, m, ν, k, rfl⟩
  have : 0 ≤ ν.re := by
    rcases A with (_ | _) | n <;> simp [RealType.gamma] at k
    · simp [k]
    · simp [k]
    · rcases k with rfl | rfl <;> simp <;> positivity
  rw [add_re]; linarith [(abs_lt.1 (a.shift_real _ m)).1]

def gammaTwo : ℝ := (-Real.eulerMascheroniConstant - Real.log Real.pi) / 2

theorem integrable_gauss (hz : 0 < z.re) : Integrable (fun u : ℝ => exp (-2 * u) - exp (-z * u)) archMeasure :=
  ((integrable_arch one_pos (lt_min two_pos hz)).const_mul ‖2 - z‖).mono' (by fun_prop) <| ae_arch_pos.mono fun u pos => by
    rw [Real.rpow_one]; exact norm_cexp_sub_le pos.le (by simp) (min_le_right ..)

theorem hasDerivAt_gamma (hz : 0 < z.re) :
    HasDerivAt Gammaℝ (Gammaℝ z * (gammaTwo + ∫ u : ℝ, exp (-2 * u) - exp (-z * u) ∂archMeasure)) z := by
  have := integral_comp_mul_left_Ioi (fun u : ℝ => (exp (-u) - exp (-(z / 2) * u)) / (1 - exp (-u))) 0 two_pos
  have e : ∫ u : ℝ, exp (-2 * u) - exp (-z * u) ∂archMeasure = _ := (integral_archMeasure _).trans <|
    (integral_congr_ae (.of_forall fun u => by simp only [archDensity, real_smul]; push_cast; ring_nf)).trans this
  refine (Science.ExplicitFormula.hasDerivAt_Gammaℝ hz).congr_deriv ?_
  rw [Science.Digamma.digamma_eq_integral (by simpa), e, mul_zero, real_smul, gammaTwo]
  push_cast; ring

theorem hasDerivAt_gammas (Z : Multiset ℂ) (pos : ∀ μ ∈ Z, 0 < (s + μ).re) :
    Integrable (fun u : ℝ => Z.card * exp (-2 * u) - exp (-s * u) * (Z.map fun μ => exp (-μ * u)).sum) archMeasure ∧
    HasDerivAt (fun s => (Z.map fun μ => Gammaℝ (s + μ)).prod) ((Z.map fun μ => Gammaℝ (s + μ)).prod * (Z.card * gammaTwo +
      ∫ u : ℝ, Z.card * exp (-2 * u) - exp (-s * u) * (Z.map fun μ => exp (-μ * u)).sum ∂archMeasure)) s := by
  induction Z using Multiset.induction with
  | empty => simp [hasDerivAt_const]
  | cons μ Z ih =>
    obtain ⟨h, rest⟩ := Multiset.forall_mem_cons.1 pos
    obtain ⟨int, der⟩ := ih rest
    have e (u : ℝ) : (μ ::ₘ Z).card * exp (-2 * u) - exp (-s * u) * ((μ ::ₘ Z).map fun μ => exp (-μ * u)).sum =
        exp (-2 * u) - exp (-(s + μ) * u) + (Z.card * exp (-2 * u) - exp (-s * u) * (Z.map fun μ => exp (-μ * u)).sum) := by
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, neg_add, add_mul, exp_add]; push_cast; ring
    simp only [e]
    refine ⟨(integrable_gauss h).add int, ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, integral_add (integrable_gauss h) int]
    exact (((hasDerivAt_gamma h).comp_add_const s μ).fun_mul der).congr_deriv (by push_cast; ring)

theorem ae_prime {A : ℝ → Prop} (h : ∀ (p : Nat.Primes) j, A (point p j)) : ∀ᵐ u ∂primeMeasure, A u :=
  ae_primeMeasure_iff.2 fun n hn => by
    obtain ⟨p, _ | j, hp, pos, rfl⟩ := (isPrimePow_nat_iff n).1 hn
    exacts [absurd pos (lt_irrefl 0), h ⟨p, hp⟩ j]

theorem arch_countable {A : Set ℝ} (h : A.Countable) : ∀ᵐ u ∂archMeasure, u ∉ A :=
  ae_archMeasure_iff.2 ((h.ae_notMem volume).mono fun _ k _ => k)

theorem continuous_realTerm (P : Parameter 𝔔) : Continuous P.realTerm := continuous_multiset_sum _ fun _ _ => by fun_prop

variable (P) in
structure IsTerms (B : ℝ → ℂ) : Prop where
  finite : ∀ (p : Nat.Primes) j, B (point p j) = P.powerSum p (j + 1)
  real : B =ᵐ[archMeasure] P.realTerm

variable (P) in
theorem exists_isTerms : ∃ t, Measurable t ∧ IsTerms P t := by
  classical
  have count := countable_range fun x : Nat.Primes × ℕ => point x.1 x.2
  refine ⟨_, Measurable.piecewise count.measurableSet (measurable_atoms fun p j => if h : p.Prime then P.powerSum ⟨p, h⟩ j else 0)
    (continuous_realTerm P).measurable, fun p j => ?_, (arch_countable count).mono fun u h => piecewise_eq_of_notMem _ _ _ h⟩
  exact (piecewise_eq_of_mem _ _ _ (mem_range_self (f := fun x : Nat.Primes × ℕ => point x.1 x.2) (p, j))).trans
    ((atoms_point _ p.2 j).trans (dif_pos p.2))

def logDerivative (r : ℕ) (B : ℝ → ℂ) (s : ℂ) : ℂ :=
  r * gammaTwo + (∫ u : ℝ, r * exp (-2 * u) - exp (-s * u) * B u ∂archMeasure) - dirichlet B s

theorem integrable_dirichlet (meas : Measurable B) {C : ℝ} (le : ∀ u, ‖B u‖ ≤ C) (hs : 1 < s.re) :
    Integrable (fun u : ℝ => exp (-s * u) * B u) primeMeasure :=
  ((integrable_prime hs).mono' (by fun_prop) (.of_forall fun u => by simp [norm_exp])).mul_bdd meas.aestronglyMeasurable (.of_forall le)

theorem laplace_eq (r : ℕ) (h : ∀ z ∈ ({2, s} : Set ℂ), Integrable (fun u : ℝ => exp (-z * u) * B u) primeMeasure ∧
    Integrable (fun u : ℝ => r * exp (-2 * u) - exp (-z * u) * B u) archMeasure) :
    Automorphy.Completion.laplace B s = logDerivative r B s - logDerivative r B 2 := by
  obtain ⟨a, b⟩ := h 2 (.inl rfl)
  obtain ⟨a', b'⟩ := h s (.inr rfl)
  have e := integral_sub b' b
  have i := b'.sub b
  simp only [Pi.sub_def, sub_sub_sub_cancel_left] at e i
  simp only [Automorphy.Completion.laplace, sub_mul, placeMeasure, logDerivative, dirichlet]
  rw [integral_add_measure (by exact a.sub a') i, e, integral_sub a a']; ring

theorem IsTerms.hasDerivAt (h : IsTerms P t) (a : P.IsBounded (1 / 2)) (hs : 3 / 2 < s.re) :
    (Integrable (fun u : ℝ => exp (-s * u) * t u) primeMeasure ∧
      Integrable (fun u : ℝ => P.rank * exp (-2 * u) - exp (-s * u) * t u) archMeasure) ∧
    HasDerivAt P.completed (P.completed s * logDerivative P.rank t s) s := by
  obtain ⟨int, der⟩ := hasDerivAt_gammas (s := s) P.gamma fun μ m => by rw [add_re]; linarith [lt_re_gamma a μ m]
  rw [card_gamma] at int der
  have real : (fun u : ℝ => P.rank * exp (-2 * u) - exp (-s * u) * (P.gamma.map fun μ => exp (-μ * u)).sum) =ᵐ[archMeasure]
      fun u => P.rank * exp (-2 * u) - exp (-s * u) * t u := h.real.mono fun u e => by simp only [e, realTerm]
  generalize hθ : (1 / 2 : ℝ) = θ at a
  have le : SumsLE (shifted P θ) P.rank := norm_shifted_le a
  have one : 1 < (s - θ).re := by simp; linarith
  have fin : (fun u : ℝ => exp (-(s - θ) * u) * atoms (shifted P θ) u) =ᵐ[primeMeasure] fun u => exp (-s * u) * t u :=
    ae_prime fun p j => by
      have : shifted P θ p (j + 1) = P.powerSum p (j + 1) * _ := dif_pos p.2
      simp only [atoms_point _ p.2, h.finite, this]
      rw [cpow_eq, ← exp_nat_mul, mul_comm (P.powerSum ..), ← mul_assoc, ← exp_add, point_eq]
      congr 2; push_cast; ring
  have sums {z : ℂ} := integrable_dirichlet (s := z) (measurable_atoms _) le.norm_atoms
  have zero (z : ℂ) : (fun u : ℝ => (0 : ℕ) * exp (-2 * u) - exp (-z * u) * atoms (shifted P θ) u) =ᵐ[archMeasure] 0 :=
    (atoms_arch (shifted P θ)).mono fun u e => by simp [e]
  have lap := laplace_eq (s := s - θ) 0 fun z m => ⟨sums (by rcases m with rfl | rfl; exacts [by simp, one]), (integrable_zero ..).congr (zero z).symm⟩
  have eq : P.completed =ᶠ[𝓝 s] fun s => (P.gamma.map fun μ => Gammaℝ (s + μ)).prod * Character.eulerProduct (shifted P θ) (s - θ) :=
    ((continuous_re.tendsto s).eventually_const_lt hs).mono fun z hz => by rw [completed_eq, (Factors.hasProd a (by linarith)).tprod_eq]
  refine ⟨⟨(sums one).congr fin, int.congr real⟩, ((der.fun_mul ((le.hasDerivAt one).comp_sub_const s θ)).congr_of_eventuallyEq eq).congr_deriv ?_⟩
  rw [eq.eq_of_nhds, lap]
  simp only [logDerivative, dirichlet, integral_eq_zero_of_ae (zero _), integral_congr_ae real, integral_congr_ae fin]
  ring

theorem IsTerms.hasPhase (h : IsTerms P t) (a : P.IsBounded (1 / 2)) (eq : P.HasEquation N) (conv : Converges t 2) :
    HasPhase t fun _ => -Real.log N / 2 - (logDerivative P.rank t 2).re := by
  obtain ⟨pos, Λ, ε, mero, eq, symm⟩ := eq
  replace eq := eventually_right.2 eq
  have ne : ∀ᶠ s in right, Λ s ≠ 0 := by filter_upwards [eq, eventually_completed_ne a] with s e ne using e ▸ ne
  refine ⟨conv, fun s => deriv Λ s / Λ s - logDerivative P.rank t 2, fun z => ((mero z).deriv.div (mero z)).sub (.const _ z), ?_, ?_⟩
  · filter_upwards [eventually_near eq, ne, eventually_gt (3 / 2)] with s e ne hs
    rw [((h.hasDerivAt a hs).2.congr_of_eventuallyEq e).deriv, ← e.self_of_nhds, mul_div_cancel_left₀ _ ne,
      laplace_eq P.rank fun z m => (h.hasDerivAt a (by rcases m with rfl | rfl; exacts [by norm_num, hs])).1]
  filter_upwards [ae_line fun z _ => (mero z).eventually_analyticAt.and <| (exists_hasOrder mero ne z).choose_spec.eventually_ne.and <|
    eventually_nhdsNE_eventually_nhds_iff.2 (of_codiscrete symm z)] with y ⟨an, ne, e⟩
  have line : conj (1 / 2 + y * I) = 1 - (1 / 2 + y * I) := by apply Complex.ext <;> norm_num
  generalize 1 / 2 + y * I = s at *
  have der := an.differentiableAt.hasDerivAt
  have mirror : HasDerivAt (fun s => conj (Λ (1 - conj s))) (-conj (deriv Λ s)) s := by
    have := der.conj_conj
    rw [line] at this
    exact (this.comp_const_sub 1 s).congr_of_eventuallyEq (.of_forall fun z => by simp)
  have d := der.unique ((((((hasDerivAt_id' s).const_sub (1 / 2)).const_cpow (c := N)
    (.inl (mod_cast pos.ne'))).const_mul ε).fun_mul mirror).congr_of_eventuallyEq e)
  have v := e.self_of_nhds
  rw [line, sub_sub_cancel] at d v
  have : deriv Λ s / Λ s + conj (deriv Λ s / Λ s) = -Real.log N := by
    rw [map_div₀, div_add_div _ _ ne (by simpa), div_eq_iff (by simpa), natCast_log]
    linear_combination conj (Λ s) * d + (conj (deriv Λ s) + log N * conj (Λ s)) * v
  have := congrArg re this
  rw [add_re, conj_re, neg_re, ofReal_re] at this
  rw [sub_re]; linarith

theorem placeMeasure_point (p : Nat.Primes) (j : ℕ) : placeMeasure {point p j} = .ofReal (Real.log (p : ℕ)) := by
  rw [point, placeMeasure_log (pow_pos p.2.pos _), ArithmeticFunction.vonMangoldt_apply_pow j.succ_ne_zero,
    ArithmeticFunction.vonMangoldt_apply_prime p.2]

theorem integrableOn_points {δ : ℝ} (pos : 0 < δ) (p : Nat.Primes) :
    IntegrableOn (fun u => u * Real.exp (-δ * u)) (⋃ j, {point p j}) placeMeasure := by
  have l : 0 < Real.log (p : ℕ) := Real.log_pos (mod_cast p.2.one_lt)
  refine integrableOn_iUnion_of_summable_integral_norm (fun j => integrableOn_singleton (by finiteness) (by simp [placeMeasure_point])) ?_
  refine (((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 1 (mul_pos pos l))).mul_left (Real.log (p : ℕ) ^ 2)).congr fun j => ?_
  rw [integral_singleton, Measure.real, placeMeasure_point, ENNReal.toReal_ofReal l.le, point_eq, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  push_cast; ring_nf

theorem norm_sum_le {Z : Multiset ℂ} {f : ℂ → ℂ} {r : ℕ} {C : ℝ} (card : Z.card ≤ r) (pos : 0 ≤ C) (le : ∀ z ∈ Z, ‖f z‖ ≤ C) :
    ‖(Z.map f).sum‖ ≤ r * C :=
  (norm_multiset_sum_le _).trans <| (Multiset.sum_le_card_nsmul _ C (by simpa using le)).trans (by simp; gcongr)

theorem IsTerms.exists_converges (h : IsTerms P t) (meas : Measurable t) (a : P.IsBounded (1 / 2)) (hB : IsCompletion B c m)
    (agree : ∀ᶠ p : Nat.Primes in cofinite, ∀ j, B (point p j) = P.powerSum p (j + 1)) : ∃ σ < 1 / 2, Converges (B - t) σ := by
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 agree).exists_finset
  obtain ⟨C, bound⟩ := hB.bounded
  obtain ⟨θ, lt, pos, real, fin⟩ : ∃ θ < (1 / 2 : ℝ), 0 < θ ∧ (∀ μ ∈ P.gamma, -θ ≤ μ.re) ∧
      ∀ p ∈ S, ∀ α ∈ P.roots p, ‖α‖ ≤ ((p : ℕ) : ℝ) ^ θ :=
    ((eventually_gt_nhds one_half_pos).and <| (P.gamma.finite_toSet.eventually_all.2 fun μ m =>
      (continuous_neg.tendsto _).eventually_le_const (lt_re_gamma a μ m)).and <| (eventually_all_finset S).2 fun p _ =>
      (P.roots p).finite_toSet.eventually_all.2 fun α m =>
        (Real.continuousAt_const_rpow (Nat.cast_ne_zero.2 p.2.ne_zero)).tendsto.eventually_const_le (a.norm_root m)).exists_lt
  obtain ⟨σ, gt, lt⟩ := exists_between lt
  have mB := hB.measurable.sub meas
  have key {u} (u0 : 0 ≤ u) (le : ‖t u‖ ≤ P.rank * Real.exp (θ * u)) :
      ‖u * Real.exp (-σ * u) * ‖(B - t) u‖‖ ≤ (C + P.rank) * (u * Real.exp (-(σ - θ) * u)) := by
    have : ‖B u‖ ≤ C * Real.exp (θ * u) := (bound u).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (bound u)) (Real.one_le_exp (by positivity)))
    grw [Real.norm_of_nonneg (by positivity), Pi.sub_apply, norm_sub_le, le, this, show -(σ - θ) * u = -σ * u + θ * u by ring, Real.exp_add]
    exact le_of_eq (by ring)
  refine ⟨σ, lt, by linarith, mB, .add_measure ?_ ?_⟩
  · refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := ⋃ p ∈ S, ⋃ j, {point p j}) (integrableOn_finset_iUnion.2 fun p m => ?_)
      (ae_prime fun p j out => ?_)
    · refine IntegrableOn.mono_measure (ν := placeMeasure) (((integrableOn_points (sub_pos.2 gt) p).const_mul (C + P.rank)).mono' (by fun_prop)
        (ae_restrict_of_forall_mem (.iUnion fun _ => .singleton _) fun u hu => ?_)) (Measure.le_add_right le_rfl)
      obtain ⟨j, rfl⟩ := mem_iUnion.1 hu
      refine key (Real.log_natCast_nonneg _) ((congrArg norm (h.finite p j)).trans_le (norm_sum_le (a.card_roots p) (by positivity) fun α k => ?_))
      grw [norm_pow, fin p m α k, Real.rpow_def_of_pos (mod_cast p.2.pos), ← Real.exp_nat_mul, point_eq]
      exact le_of_eq (by push_cast; ring_nf)
    · have : ∀ j, B (point p j) = P.powerSum p (j + 1) := by_contra fun n => out (mem_biUnion ((hS p).2 n) (mem_iUnion.2 ⟨j, rfl⟩))
      simp [this, h.finite]
  · refine ((integrable_arch one_pos (sub_pos.2 gt)).const_mul (C + P.rank)).mono' (by fun_prop) ?_
    filter_upwards [ae_arch_pos, h.real] with u u0 e
    rw [Real.rpow_one]
    exact key u0.le (e ▸ norm_sum_le (card_gamma P).le (by positivity) fun μ m => by simpa using norm_cexp_le u0.le (real μ m))

theorem isTerms_of_isCompletion (a : P.IsBounded (1 / 2)) (eq : P.HasEquation N) (hB : IsCompletion B c m)
    (agree : ∀ᶠ p : Nat.Primes in cofinite, ∀ j, B (point p j) = P.powerSum p (j + 1)) : IsTerms P B ∧
    c = Real.log N + 2 * (P.rank * gammaTwo + (∫ u, Real.exp (-2 * u) * (P.rank - (B u).re) ∂archMeasure) - (dirichlet B 2).re) := by
  have two := hB.converges one_lt_two le_rfl
  have terms : IsTerms P B := by
    obtain ⟨t, meas, h⟩ := exists_isTerms P
    obtain ⟨σ, lt, conv⟩ := h.exists_converges meas a hB agree
    obtain ⟨κ, phase⟩ : ∃ κ, HasPhase (B - t) fun _ => κ :=
      ⟨_, hB.hasPhase.sub (h.hasPhase a eq (by simpa using two.sub (conv.mono conv.le le_rfl)))⟩
    exact ⟨fun p j => (sub_eq_zero.1 (phase.prime_eq_zero (S := ∅) conv lt (Submodule.mem_sup_left (const_mem_slow κ)) p.2 id j)).trans (h.finite p j),
      .trans ((phase.arch_eq_zero (S := ∅) (κ := κ) conv lt (by simp)).mono fun _ => sub_eq_zero.1) h.real⟩
  have zero := ((hB.hasPhase.sub (terms.hasPhase a eq two)).eq_zero (κ := -c / 2 - (-Real.log N / 2 - (logDerivative P.rank B 2).re))
    (by rw [sub_self]; exact ⟨by norm_num, measurable_const, by simp⟩) fun _ => rfl).2
  have : ∫ u, Real.exp (-2 * u) * (P.rank - (B u).re) ∂archMeasure = (∫ u : ℝ, P.rank * exp (-2 * u) - exp (-2 * u) * B u ∂archMeasure).re :=
    (integral_congr_ae (.of_forall fun u => by simp [exp_re, exp_im]; ring)).trans (integral_re (terms.hasDerivAt (s := 2) a (by norm_num)).1.2)
  rw [logDerivative, sub_re, add_re, ← this, re_mul_ofReal, natCast_re] at zero
  exact ⟨terms, by linarith⟩

open Polynomial in
theorem norm_le_one {Z : Multiset ℂ} {C : ℝ} (h : ∀ j : ℕ, ‖(Z.map (· ^ (j + 1))).sum‖ ≤ C) {α : ℂ} (mem : α ∈ Z) : ‖α‖ ≤ 1 := by
  classical
  have all (f : ℂ[X]) : ∃ C, ∀ j : ℕ, ‖(Z.map fun z => f.eval z * z ^ (j + 1)).sum‖ ≤ C := by
    induction f using Polynomial.induction_on' with
    | add f g a b =>
      exact ⟨_, fun j => by simpa only [eval_add, add_mul, Multiset.sum_map_add] using norm_add_le_of_le (a.choose_spec j) (b.choose_spec j)⟩
    | monomial n a =>
      refine ⟨‖a‖ * C, fun j => ?_⟩
      simp only [eval_monomial, mul_assoc, ← pow_add, Multiset.sum_map_mul_left]
      exact norm_mul_le_of_le le_rfl (h (n + j))
  obtain ⟨C, le⟩ := all (Lagrange.basis Z.toFinset id α)
  by_contra! lt
  obtain ⟨j, big⟩ := pow_unbounded_of_one_lt C lt
  have := le j
  have m := Multiset.mem_toFinset.2 mem
  rw [Finset.sum_multiset_map_count, Finset.sum_eq_single_of_mem α m fun z k ne => by
    rw [show eval z _ = 0 from Lagrange.eval_basis_of_ne (v := id) ne.symm k]; simp,
    show eval α _ = 1 from Lagrange.eval_basis_self (v := id) (injOn_id _) m, one_mul, nsmul_eq_mul, norm_mul, norm_pow, norm_natCast] at this
  exact big.not_ge ((pow_le_pow_right₀ lt.le j.le_succ).trans
    ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Multiset.count_pos.2 mem))).trans this))

theorem IsTerms.norm_root_le (h : IsTerms P B) {C : ℝ} (le : ∀ u, ‖B u‖ ≤ C) (p) : ∀ α ∈ P.roots p, ‖α‖ ≤ 1 :=
  fun _ => norm_le_one fun j => (congrArg norm (h.finite p j)).ge.trans (le _)

theorem IsTerms.re_nonneg (h : IsTerms P B) {C : ℝ} (le : ∀ u, ‖B u‖ ≤ C) : ∀ μ ∈ P.gamma, 0 ≤ μ.re := fun μ m => by
  have all := Measure.eqOn_open_of_ae_eq (μ := volume) (f := fun u => max ‖P.realTerm u‖ C) (g := fun _ => C) (U := Ioi 0)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_archMeasure_iff.1 (h.real.mono fun u e => max_eq_right (e ▸ le u)))) isOpen_Ioi
    ((continuous_realTerm P).norm.max continuous_const).continuousOn continuousOn_const
  simpa [norm_exp] using norm_le_one (C := C) (fun j => by
    simpa [realTerm, ← exp_nat_mul, mul_comm] using all (Nat.cast_add_one_pos (α := ℝ) j)) (Multiset.mem_map_of_mem (fun μ => exp (-μ)) m)

end FontaineMazurTheory.Local.Parameters.Phase
