import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Euler
import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Phase
import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.ExplicitFormula
import Gln.Reciprocity.FontaineMazur.Character.Equidistribution

noncomputable section

open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Completion

open Character Zeros

structure Completes (b : ℕ → ℕ → ℂ) (B : ℝ → ℂ) (c : ℝ) : Prop where
  isCompletion : ∃ m, IsCompletion B c m
  agrees : ∀ᶠ p in cofinite, p.Prime → ∀ j, B (point p j) = b p (j + 1)

def terms (b : ℕ → ℕ → ℂ) : ℝ → ℂ := Classical.epsilon fun B => ∃ c, Completes b B c

def conductor (b : ℕ → ℕ → ℂ) : ℝ := Classical.epsilon (Completes b (terms b))

def HasCompletion (b : ℕ → ℕ → ℂ) : Prop := Completes b (terms b) (conductor b)

def excess (b : ℕ → ℕ → ℂ) : ℝ → ℂ := terms b - atoms b

structure EulerPhase (b : ℕ → ℕ → ℂ) (θ : ℝ → ℝ) : Prop where
  bounded : ∃ C, SumsLE b C
  hasPhase : HasPhase (atoms b) fun t => θ t + (dirichlet (atoms b) 2).re

def IsRegular (b : ℕ → ℕ → ℂ) (p : ℕ) : Prop :=
  ∀ j, terms b (point p j) = b p (j + 1) ∧ terms (b * star b) (point p j) = b p (j + 1) * conj (b p (j + 1))

variable {a b b' : ℕ → ℕ → ℂ} {B B' : ℝ → ℂ} {c c' κ C : ℝ} {θ θ' : ℝ → ℝ} {S : Set ℕ} {p : ℕ}

theorem HasPhase.eq_zero (h : HasPhase B θ) (conv : Converges B 4⁻¹) (const : ∀ t, θ t = κ) : B =ᵐ[placeMeasure] 0 ∧ κ = 0 := by
  obtain rfl : θ = fun _ => κ := funext const
  have zero : B =ᵐ[placeMeasure] 0 := ae_of_points
    (fun p hp => h.prime_eq_zero (S := ∅) conv (by norm_num) (Submodule.mem_sup_left (const_mem_slow κ)) hp id)
    (h.arch_eq_zero (S := ∅) (κ := κ) conv (by norm_num) (by simp))
  obtain ⟨t, ht⟩ := (h.re_laplace conv (by norm_num)).exists
  rw [laplace_congr zero] at ht
  exact ⟨zero, by simpa [laplace] using ht.symm⟩

theorem Completes.unique (h : Completes b B c) (h' : Completes b B' c') : B =ᵐ[placeMeasure] B' ∧ c = c' := by
  obtain ⟨m, k⟩ := h.1
  obtain ⟨m', k'⟩ := h'.1
  obtain ⟨h1, h2⟩ := (k.hasPhase.sub k'.hasPhase).eq_zero (κ := -c / 2 - -c' / 2) (.of_finite (k.1.sub k'.1)
    (fun u => norm_sub_le_of_le (k.2.choose_spec u) (k'.2.choose_spec u))
    ((h.2.and h'.2).mono fun p e hp j => by simp [e.1 hp, e.2 hp])) fun _ => rfl
  exact ⟨h1.mono fun _ => sub_eq_zero.1, by linarith⟩

theorem Completes.hasCompletion (h : Completes b B c) : HasCompletion b :=
  Classical.epsilon_spec (Classical.epsilon_spec (p := fun B => ∃ c, Completes b B c) ⟨B, c, h⟩)

theorem excess_point (hp : p.Prime) (j : ℕ) : excess b (point p j) = terms b (point p j) - b p (j + 1) := by
  rw [excess, Pi.sub_apply, atoms_point b hp]

theorem excess_arch (b : ℕ → ℕ → ℂ) : excess b =ᵐ[archMeasure] terms b := (atoms_arch b).mono fun u h => by simp [excess, h]

namespace HasCompletion

theorem measurable (h : HasCompletion b) : Measurable (excess b) := h.1.choose_spec.1.sub (measurable_atoms b)

theorem bounded (h : HasCompletion b) (hb : SumsLE b C) : ∃ C, ∀ u, ‖excess b u‖ ≤ C :=
  ⟨_, fun u => norm_sub_le_of_le (h.1.choose_spec.2.choose_spec u) (hb.norm_atoms u)⟩

private theorem converges (h : HasCompletion b) (e : EulerPhase b θ) : Converges (excess b) 4⁻¹ :=
  .of_finite h.measurable (h.bounded e.1.choose_spec).choose_spec (h.2.mono fun p e hp j => by rw [excess_point hp, e hp, sub_self])

private theorem hasPhase (h : HasCompletion b) (e : EulerPhase b θ) :
    HasPhase (excess b) ((fun _ => -conductor b / 2 - (dirichlet (atoms b) 2).re) - θ) := by
  refine Eq.subst (motive := HasPhase _) ?_ (h.1.choose_spec.hasPhase.sub e.2)
  ext t; simp; ring

theorem terms_eq (h : HasCompletion b) (e : EulerPhase b θ) (mem : θ ∈ slow ⊔ periodic S) (hp : p.Prime) (off : p ∉ S) (j : ℕ) :
    terms b (point p j) = b p (j + 1) :=
  sub_eq_zero.1 ((excess_point hp j).symm.trans ((hasPhase h e).prime_eq_zero (converges h e) (by norm_num)
    (sub_mem (Submodule.mem_sup_left (const_mem_slow _)) mem) hp off j))

theorem excess_eq_off (h : HasCompletion b) (h' : HasCompletion b') (e : EulerPhase b θ) (e' : EulerPhase b' θ')
    (mem : θ' - θ ∈ periodic S) :
    excess b =ᵐ[archMeasure] excess b' ∧ ∀ p ∉ S, p.Prime → ∀ j, excess b (point p j) = excess b' (point p j) := by
  obtain ⟨κ, k⟩ : ∃ κ : ℝ, HasPhase (excess b - excess b') ((fun _ => κ) + (θ' - θ)) := by
    have k := (hasPhase h e).sub (hasPhase h' e')
    rw [sub_sub_sub_comm, sub_eq_add_neg _ (θ - θ'), neg_sub] at k
    exact ⟨_, k⟩
  have conv := (converges h e).sub (converges h' e')
  exact ⟨(k.arch_eq_zero (S := S) (κ := κ) conv (by norm_num) (by simpa)).mono fun _ => sub_eq_zero.1, fun p off hp j =>
    sub_eq_zero.1 (k.prime_eq_zero conv (by norm_num) (Submodule.add_mem_sup (const_mem_slow κ) mem) hp off j)⟩

theorem excess_eq {κ' : ℝ} (h : HasCompletion b) (h' : HasCompletion b') (e : EulerPhase b fun t => θ t - κ / 2)
    (e' : EulerPhase b' fun t => θ t - κ' / 2) : excess b =ᵐ[placeMeasure] excess b' ∧
      conductor b + 2 * (dirichlet (atoms b) 2).re - κ = conductor b' + 2 * (dirichlet (atoms b') 2).re - κ' := by
  obtain ⟨h1, h2⟩ := ((hasPhase h e).sub (hasPhase h' e')).eq_zero
    (κ := (conductor b' + 2 * (dirichlet (atoms b') 2).re - κ' - (conductor b + 2 * (dirichlet (atoms b) 2).re - κ)) / 2)
    ((converges h e).sub (converges h' e')) fun t => by simp only [Pi.sub_apply]; ring
  exact ⟨h1.mono fun _ => sub_eq_zero.1, by linarith⟩

end HasCompletion

variable {K : Type} [Group K] [SheetGroup K] {law : Cover.FrobeniusLaw K} {χ χ' : K → ℂ}

theorem IsCharacter.exists_degree (h : IsCharacter χ) : ∃ n : ℕ, χ 1 = n ∧ ∀ k, ‖χ k‖ ≤ n ∧ χ k⁻¹ = conj (χ k) := by
  obtain ⟨N, U, -, hU⟩ := h.isTrace.exists_unitary h.continuous
  refine ⟨N, by simp [hU], fun k => ⟨?_, by simp [hU, Matrix.star_eq_conjTranspose]⟩⟩
  rw [hU]
  exact (norm_sum_le_of_le _ fun i _ => entry_norm_bound_of_unitary (U k).2 i i).trans (by simp)

variable (law) in
structure Shows (χ : K → ℂ) (b : ℕ → ℕ → ℂ) : Prop extends IsCharacter χ where
  eq : ∀ᶠ p in cofinite, ∀ᵐ k ∂law.measure p, ∀ j, χ (k ^ j) = b p j

theorem integral_norm_sq (hχ : Continuous χ) (μ : Measure K) [IsFiniteMeasure μ] (hχ' : Continuous χ') :
    (∫ k, ‖χ k - χ' k‖ ^ 2 ∂μ : ℝ) =
      (∫ k, χ k * conj (χ k) ∂μ) - (∫ k, χ k * conj (χ' k) ∂μ) - ((∫ k, χ' k * conj (χ k) ∂μ) - ∫ k, χ' k * conj (χ' k) ∂μ) := by
  rw [← integral_sub, ← integral_sub, ← integral_sub, ← integral_complex_ofReal]
  · congr 1; ext k; rw [ofReal_pow, ← mul_conj', map_sub]; ring
  all_goals exact integrable_of_sheet (by fun_prop) μ

theorem ae_eq_of_integral_norm_sq {μ : Measure K} [IsFiniteMeasure μ] (hχ : Continuous χ) (hχ' : Continuous χ')
    (h : ∫ k, ‖χ k - χ' k‖ ^ 2 ∂μ = 0) : χ =ᵐ[μ] χ' :=
  ((integral_eq_zero_iff_of_nonneg (f := fun k => ‖χ k - χ' k‖ ^ 2) (fun _ => sq_nonneg _)
    (integrable_of_sheet (by fun_prop) μ)).1 h).mono fun k h => by
    simpa [sub_eq_zero] using h

namespace Shows

theorem one : Shows law 1 1 := ⟨⟨continuous_const, isTrace_monoidHom 1⟩, by simp⟩

theorem mul (h : Shows law χ b) (h' : Shows law χ' b') : Shows law (χ * χ') (b * b') :=
  ⟨⟨h.continuous.mul h'.continuous, h.isTrace.mul h'.isTrace⟩,
    (h.2.and h'.2).mono fun _ e => (e.1.and e.2).mono fun _ e j => congrArg₂ (· * ·) (e.1 j) (e.2 j)⟩

protected theorem star (h : Shows law χ b) : Shows law (star χ) (star b) :=
  ⟨⟨h.continuous.star, Eq.subst (motive := IsTrace ⊤) (funext fun k => (h.exists_degree.choose_spec.2 k).2) h.isTrace.dual⟩,
    h.2.mono fun _ e => e.mono fun _ e j => congrArg star (e j)⟩

theorem eventually_integral (h : Shows law χ b) :
    ∀ᶠ p in cofinite, p.Prime → law.Good p ∧ ∀ j, ∫ k, χ (k ^ j) ∂law.measure p = b p j := by
  filter_upwards [h.2, law.bad.eventually_cofinite_notMem] with p e good hp
  exact ⟨⟨hp, good⟩, fun j => integral_law_eq law ⟨hp, good⟩ (e.mono fun _ e => e j)⟩

theorem exists_apply_one (h : Shows law χ b) : ∃ p : ℕ, p.Prime ∧ χ 1 = b p 0 := by
  obtain ⟨p, hp, e⟩ := (Nat.infinite_setOf_prime.frequently_cofinite.and_eventually h.eventually_integral).exists
  exact ⟨p, hp, (integral_law_eq law (e hp).1 (by simp)).symm.trans ((e hp).2 0)⟩

theorem completes (h : Shows law χ b) (X : ExplicitFormula law) : Completes b (fun u => ∫ k, χ k ∂X.σ u) (X.c fun k => (χ k).re) :=
  ⟨(X.completion h.1).imp fun _ h => h.2, h.eventually_integral.mono fun _ e hp j => (X.good (e hp).1 (X.smooth h.1) j).trans ((e hp).2 _)⟩

theorem hasCompletion (h : Shows law χ b) (X : ExplicitFormula law) : HasCompletion b := (h.completes X).hasCompletion

theorem terms_eq (h : Shows law χ b) (X : ExplicitFormula law) : ∀ᵐ u ∂placeMeasure, terms b u = ∫ k, χ k ∂X.σ u :=
  (Completes.unique (h.hasCompletion X) (h.completes X)).1

theorem conductor_eq (h : Shows law χ b) (X : ExplicitFormula law) : conductor b = X.c fun k => (χ k).re :=
  (Completes.unique (h.hasCompletion X) (h.completes X)).2

theorem isCompletion (h : Shows law χ b) (X : ExplicitFormula law) (zero : ∫ k, χ k = 0) : IsCompletion (terms b) (conductor b) 0 := by
  obtain ⟨m, hm, k⟩ := X.completion h.1
  obtain rfl : m = 0 := mod_cast hm.trans zero
  obtain ⟨_, k'⟩ := (h.hasCompletion X).1
  exact ⟨k'.1, k'.2, by rw [h.conductor_eq X, laplace_congr (h.terms_eq X)]; exact k.3⟩

theorem eventually_isRegular (h : Shows law χ b) (X : ExplicitFormula law) : ∀ᶠ p in cofinite, p.Prime → IsRegular b p :=
  ((h.hasCompletion X).2.and ((h.mul h.star).hasCompletion X).2).mono fun _ e hp j => ⟨e.1 hp j, e.2 hp j⟩

theorem terms_mul (h : Shows law χ a) (h' : Shows law χ' b) (X : ExplicitFormula law) (hp : p.Prime) (reg : IsRegular a p) (j : ℕ) :
    terms (a * b) (point p j) = a p (j + 1) * terms b (point p j) := by
  have val {χ b} (h : Shows law χ b) := point_of_ae (h.terms_eq X) hp j
  have h1 := (val h).symm.trans (reg j).1
  have h2 : ∫ k, χ k * conj (χ k) ∂X.σ (point p j) = _ := (val (h.mul h.star)).symm.trans (reg j).2
  have const := ae_eq_of_integral_norm_sq (μ := X.σ (point p j)) h.continuous (continuous_const (y := a p (j + 1))) <| ofReal_eq_zero.1 <| by
    rw [integral_norm_sq h.continuous _ continuous_const, h2, integral_mul_const, integral_const_mul, integral_conj, h1]; simp
  rw [val (h.mul h'), val h', ← integral_const_mul]
  exact integral_congr_ae (const.mul .rfl)

theorem conductor_mul_le (h : Shows law χ a) (h' : Shows law χ' b) (X : ExplicitFormula law) :
    conductor (a * b) ≤ 2 * ‖χ 1‖ * conductor b + ‖χ' 1‖ * (2 * conductor a - 3 * ‖χ 1‖ * conductor 1) := by
  obtain ⟨n, hn, le⟩ := h.exists_degree
  obtain ⟨N, hN, le'⟩ := h'.exists_degree
  have sm {χ b} (h : Shows law χ b) : IsSmoothInEntries fun k => (χ k).re := (X.smooth h.1).comp reCLM.contDiff
  have key := X.sign _ ((((sm (h.mul h')).sub ((sm h').smul (2 * n))).sub ((sm h).smul (2 * N))).add ((sm one).smul (3 * n * N)))
    (fun k => by
      have h1 := (le k).1; have h2 := (le' k).1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul]
      generalize χ k = z at h1; generalize χ' k = w at h2
      rcases n.eq_zero_or_pos with rfl | n0
      · simp [show z = 0 by simpa using h1]
      rcases N.eq_zero_or_pos with rfl | N0
      · simp [show w = 0 by simpa using h2]
      have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg (N : ℝ))
      have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg (n : ℝ))
      rw [Complex.sq_norm, normSq_apply] at s1 s2
      refine nonneg_of_mul_nonneg_left ?_ (by positivity : (0 : ℝ) < n * N)
      rw [mul_re, one_re]
      linarith [sq_nonneg (N * (n - z.re) + n * (N - w.re)), sq_nonneg (N * z.im - n * w.im)])
    (by simp [hn, hN]; ring)
  simp only [map_add, map_sub, map_smul, ← (h.mul h').conductor_eq X, ← h.conductor_eq X, ← h'.conductor_eq X, ← one.conductor_eq X,
    smul_eq_mul] at key
  rw [hn, hN, Complex.norm_natCast, Complex.norm_natCast]
  linarith

theorem continues (h : Shows law χ b) (curve : HasCurve law) (hb : SumsLE b C) : ∃ m : ℕ, m = ∫ k, χ k ∧ Continues b m := by
  obtain ⟨N, U, cont, hU⟩ := h.isTrace.exists_unitary h.continuous
  obtain ⟨m, hm, k⟩ := curve.continues U cont
  obtain ⟨n, -, le⟩ := h.exists_degree
  simp only [← hU] at hm k
  refine ⟨m, hm, k.congr (eventually_cofinite.1 h.eventually_integral).toFinset ⟨n, fun p _ j _ => ?_⟩ ⟨C, hb⟩
    fun p e hp j _ => by_contra fun ne => e ((Finite.mem_toFinset _).2 fun k => ne ((k hp).2 j))⟩
  by_cases good : law.Good p
  · have : IsProbabilityMeasure (law.measure p) := ⟨(law.measure_univ p).trans (if_pos good)⟩
    simpa using norm_integral_le_of_norm_le_const (μ := law.measure p) (.of_forall fun k => (le (k ^ j)).1)
  · simp [law.measure_eq_zero good]

end Shows

end FontaineMazurTheory.Automorphy.Completion
