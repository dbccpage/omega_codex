import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.ConverseTheorem

noncomputable section
namespace AutomorphicGLn.Converse.Automorphy
open Complex ComplexConjugate Filter Topology AutomorphicGLn.Statement
open Cover.Statement (factor)

section
variable {f g : ℂ → ℂ} {s : ℂ}

theorem eventually_codiscrete {P : ℂ → Prop} : (∀ᶠ s in codiscrete ℂ, P s) ↔ ∀ s, ∀ᶠ z in 𝓝[≠] s, P z := by
  simp [codiscrete, eventually_codiscreteWithin_iff_forall_eventually_nhdsNE]

theorem tendsto_punctured (c : Continuous g) (i : g.Injective) (s : ℂ) : Tendsto g (𝓝[≠] s) (𝓝[≠] g s) :=
  c.continuousWithinAt.tendsto_nhdsWithin fun _ h e => h (i e)

theorem eventuallyEq_of_right {U : Set ℂ} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (hU : IsPreconnected U)
    (three : 3 ∈ U) (h : ∀ s : ℂ, 2 < s.re → f s = g s) (hs : s ∈ U) : f =ᶠ[𝓝[≠] s] g := by
  refine (meromorphicOrderAt_eq_top_iff.1 ((hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU three hs
    (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds ?_)))).mono fun _ => sub_eq_zero.1
  filter_upwards [(continuous_re.tendsto 3).eventually_const_lt (show 2 < (3 : ℂ).re by norm_num)] with z hz
  exact sub_eq_zero.2 (h z hz)

theorem analyticAt_conj (h : AnalyticAt ℂ f (conj s)) : AnalyticAt ℂ (fun z => conj (f (conj z))) s := by
  rw [analyticAt_iff_eventually_differentiableAt] at h ⊢
  exact ((continuous_conj.tendsto s).eventually h).mono fun _ => differentiableAt_conj_conj_iff.2

theorem meromorphic_conj (h : Meromorphic f) : Meromorphic fun z => conj (f (conj z)) := fun s =>
  (h (conj s)).imp fun n h => by simpa using analyticAt_conj h

theorem order_conj (h : Meromorphic f) (s : ℂ) :
    meromorphicOrderAt (fun z => conj (f (conj z))) s = meromorphicOrderAt f (conj s) := by
  have t := tendsto_punctured continuous_conj (RingHom.injective _) s
  cases e : meromorphicOrderAt f (conj s) with
  | top => exact meromorphicOrderAt_eq_top_iff.2 (by simpa using t.eventually (meromorphicOrderAt_eq_top_iff.1 e))
  | coe n =>
    obtain ⟨g, a, ne, eq⟩ := (meromorphicOrderAt_eq_int_iff (h _)).1 e
    exact (meromorphicOrderAt_eq_int_iff (meromorphic_conj h s)).2
      ⟨_, analyticAt_conj a, by simpa, (t.eventually eq).mono fun z e => by simp [e]⟩

theorem meromorphic_comp (h : Meromorphic f) (hg : Differentiable ℂ g) : Meromorphic fun z => f (g z) :=
  fun s => (h _).comp_analyticAt (hg.analyticAt s)

theorem order_reflect (h : Meromorphic f) {ε : ℂ} (e : f =ᶠ[codiscrete ℂ] fun s => ε * conj (f (1 - conj s))) (s : ℂ) :
    meromorphicOrderAt f (1 - conj s) = meromorphicOrderAt f s := by
  have m := meromorphic_comp h (g := (1 - ·)) (by fun_prop)
  have le (s) : meromorphicOrderAt f (1 - conj s) ≤ meromorphicOrderAt f s := by
    rw [meromorphicOrderAt_congr (eventually_codiscrete.1 e s), fun_meromorphicOrderAt_mul (.const ε s) (meromorphic_conj m s),
      order_conj m, ← meromorphicOrderAt_comp_of_deriv_ne_zero (g := (1 - ·)) (x := conj s) (by fun_prop) (by simp)]
    exact le_add_of_nonneg_left analyticAt_const.meromorphicOrderAt_nonneg
  exact (le s).antisymm (by simpa using le (1 - conj s))
end

variable {d d' f f' p : ℕ} {α α' : ℕ → Multiset ℂ} {μ μ' : Multiset ℂ} {Λ Λ' : ℂ → ℂ} {s z : ℂ}

def recip (f : ℕ) (μ : Multiset ℂ) (s : ℂ) : ℂ := ((f : ℂ) ^ (s / 2) * (μ.map fun m => Gammaℝ (s + m)).prod)⁻¹

theorem differentiable_prod {g : ℂ → ℂ → ℂ} (h : ∀ m, Differentiable ℂ (g m)) (μ : Multiset ℂ) :
    Differentiable ℂ fun s => (μ.map (g · s)).prod := by
  induction μ using Multiset.induction with
  | empty => simp
  | cons m μ ih => simpa using (h m).fun_mul ih

theorem differentiable_recip (h : 0 < f) : Differentiable ℂ (recip f μ) := by
  unfold recip
  simp only [mul_inv, ← cpow_neg, ← Multiset.prod_map_inv]
  exact .fun_mul (.const_cpow (by fun_prop) (.inl (mod_cast h.ne')))
    (differentiable_prod (fun m => differentiable_Gammaℝ_inv.comp (differentiable_id.add_const m)) μ)

theorem inv_factor : (factor α p s)⁻¹ = ((α p).map fun z => 1 - z * (p : ℂ) ^ (-s)).prod := by
  rw [factor, Multiset.prod_map_inv, inv_inv]

theorem norm_term_le (hp : p.Prime) (h : ‖z‖ ≤ √p) : ‖z * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (1 / 2 + -s.re) := by
  rw [norm_mul, norm_natCast_cpow_of_pos hp.pos, Real.rpow_add (mod_cast hp.pos), ← Real.sqrt_eq_rpow, neg_re]
  gcongr

theorem norm_prod_sub_one_le {r : ℝ} {x : ℂ} (h0 : 0 ≤ r) (hr : r ≤ 1 / 2) (h : ∀ z ∈ μ, ‖z * x‖ ≤ r) :
    ‖(μ.map fun z => (1 - z * x)⁻¹).prod - 1‖ ≤ 4 ^ μ.card * r := by
  induction μ using Multiset.induction with
  | empty => simpa
  | cons z μ ih =>
    obtain ⟨a, b⟩ := Multiset.forall_mem_cons.1 h
    have low : 1 / 2 ≤ ‖1 - z * x‖ := by linarith [norm_sub_norm_le 1 (z * x), norm_one (α := ℂ)]
    have ne : 1 - z * x ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [Multiset.map_cons, Multiset.prod_cons, inv_mul_eq_div, div_sub_one ne, ← sub_add, norm_div, Multiset.card_cons, pow_succ]
    grw [norm_add_le, ih b, a, ← low]
    nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 4) (n := μ.card) (by norm_num)]

theorem multipliable_factor (card : ∀ p : ℕ, p.Prime → (α p).card = d) (h : ∀ p : ℕ, p.Prime → ∀ z ∈ α p, ‖z‖ ≤ √p)
    (hs : 2 < s.re) : Multipliable fun p : Nat.Primes => factor α p s := by
  suffices Summable fun p : Nat.Primes => ‖factor α p s - 1‖ by simpa using _root_.multipliable_one_add_of_summable this
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    (((Nat.Primes.summable_rpow (r := 1 / 2 + -s.re)).2 (by linarith)).mul_left (4 ^ d))
  refine card p p.2 ▸ norm_prod_sub_one_le (by positivity) ?_ fun z hz => norm_term_le p.2 (h p p.2 z hz)
  refine (Real.rpow_le_rpow_of_exponent_le (z := -1) (mod_cast p.2.pos) (by linarith)).trans ?_
  rw [Real.rpow_neg_one, one_div]
  exact inv_anti₀ two_pos (mod_cast p.2.two_le)

structure IsStandard (d : ℕ) (α : ℕ → Multiset ℂ) (f : ℕ) (μ : Multiset ℂ) (Λ : ℂ → ℂ) : Prop where
  card_α (p : ℕ) : p.Prime → (α p).card = d
  card_μ : μ.card = d
  pos : 0 < f
  bound_α (p : ℕ) : p.Prime → ∀ z ∈ α p, ‖z‖ ≤ √p
  bound_μ : ∀ m ∈ μ, -1 / 2 ≤ m.re
  hasProd (s : ℂ) : 2 < s.re → HasProd (fun p : Nat.Primes => factor α p s) (recip f μ s * Λ s)
  meromorphic : Meromorphic Λ
  poles (s : ℂ) : meromorphicOrderAt Λ s < 0 → s.re = 0 ∨ s.re = 1
  equation : ∃ ε : ℂ, Λ =ᶠ[codiscrete ℂ] fun s => ε * conj (Λ (1 - conj s))

theorem recip_ne_zero (h : 0 < f) (hμ : ∀ m ∈ μ, -1 / 2 ≤ m.re) (hs : 1 ≤ s.re) : recip f μ s ≠ 0 := by
  simpa [recip, h.ne'] using fun m hm => Gammaℝ_ne_zero_of_re_pos (s := s + m) (by rw [add_re]; linarith [hμ m hm])

theorem IsStandard.mul (h : IsStandard d α f μ Λ) (h' : IsStandard d' α' f' μ' Λ') :
    IsStandard (d + d') (fun p => α p + α' p) (f * f') (μ + μ') fun s => Λ s * Λ' s where
  card_α p hp := by simp [h.card_α p hp, h'.card_α p hp]
  card_μ := by simp [h.card_μ, h'.card_μ]
  pos := mul_pos h.pos h'.pos
  bound_α p hp z m := (Multiset.mem_add.1 m).elim (h.bound_α p hp z) (h'.bound_α p hp z)
  bound_μ z m := (Multiset.mem_add.1 m).elim (h.bound_μ z) (h'.bound_μ z)
  hasProd s hs := by
    convert (h.hasProd s hs).mul (h'.hasProd s hs) using 1
    · simp only [factor, Multiset.map_add, Multiset.prod_add]
    · simp only [recip, Multiset.map_add, Multiset.prod_add, Nat.cast_mul, natCast_mul_natCast_cpow]; ring
  meromorphic := h.meromorphic.mul h'.meromorphic
  poles s lt := by
    rw [fun_meromorphicOrderAt_mul (h.meromorphic s) (h'.meromorphic s)] at lt
    by_contra n
    exact lt.not_ge (add_nonneg (not_lt.1 (mt (h.poles s) n)) (not_lt.1 (mt (h'.poles s) n)))
  equation := by
    obtain ⟨ε, e⟩ := h.equation
    obtain ⟨ε', e'⟩ := h'.equation
    exact ⟨ε * ε', (e.fun_mul e').mono fun s e => e.trans (by simp only [map_mul]; ring)⟩

theorem isStandard {Q : RationalCuspForms} (P : Q.RationalCuspFormHypotheses) (l : Multiset Q.Form) :
    IsStandard (l.map Q.rank).sum (Q.params l) (l.map Q.cond).prod (l.bind Q.μ) fun s => (l.map (Q.Λ · s)).prod := by
  classical
  unfold RationalCuspForms.params
  induction l using Multiset.induction with
  | empty =>
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp [factor, recip], fun s => .const 1 s,
      by simp [meromorphicOrderAt_const], 1, by simp⟩
  | cons π l ih =>
    have : IsStandard (Q.rank π) (Q.α π) (Q.cond π) (Q.μ π) (Q.Λ π) := by
      have le (p hp z hz) := ((P.bound π).1 p hp z hz).le
      refine ⟨P.card_α π, P.card_μ π, P.cond_pos π, le, (P.bound π).2, fun s hs => ?_, P.meromorphic π, P.poles π,
        P.equation π⟩
      rw [P.completed π s hs, recip,
        inv_mul_cancel_left₀ (mt inv_eq_zero.2 (recip_ne_zero (P.cond_pos π) (P.bound π).2 (by linarith)))]
      exact (multipliable_factor (P.card_α π) le hs).hasProd
    simpa using this.mul ih

def strip (α : ℕ → Multiset ℂ) (f : ℕ) (μ : Multiset ℂ) (S : Finset ℕ) (s : ℂ) : ℂ :=
  (∏ p ∈ S with p.Prime, (factor α p s)⁻¹) * recip f μ s

namespace IsStandard
variable (h : IsStandard d α f μ Λ) (S : Finset ℕ)
include h

theorem factor_ne_zero (hp : p.Prime) (hs : 1 ≤ s.re) : factor α p s ≠ 0 := by
  suffices ∀ z ∈ α p, 1 ≠ z * (p : ℂ) ^ (-s) by simpa [factor, sub_eq_zero]
  intro z hz e
  have := (norm_term_le (s := s) hp (h.bound_α p hp z hz)).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.one_lt) (by linarith))
  simp [← e] at this

theorem differentiable_strip : Differentiable ℂ (strip α f μ S) := by
  refine .fun_mul (.fun_finsetProd fun p hp => ?_) (differentiable_recip h.pos)
  have : Differentiable ℂ fun s : ℂ => (p : ℂ) ^ (-s) :=
    .const_cpow (by fun_prop) (.inl (mod_cast (Finset.mem_filter.1 hp).2.ne_zero))
  simp only [inv_factor]
  exact differentiable_prod (fun z => (this.const_mul z).const_sub 1) _

theorem hasProd_strip (hs : 2 < s.re) :
    HasProd (fun p : {p : ℕ // p.Prime ∧ p ∉ S} => factor α p s) (strip α f μ S s * Λ s) := by
  have a := hasProd_subtype_iff_mulIndicator.1 ({p ∈ S | p.Prime}.hasProd fun p => (factor α p s)⁻¹)
  have b := (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime}) (f := (factor α · s))).1 (h.hasProd s hs)
  refine (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime ∧ p ∉ S}) (f := (factor α · s))).2 ?_
  rw [strip, mul_assoc]
  refine (a.mul b).congr_fun fun p => ?_
  by_cases hp : p.Prime
  · by_cases m : p ∈ S <;> simp [hp, m, h.factor_ne_zero hp (s := s) (by linarith)]
  · simp [hp]

end IsStandard
end AutomorphicGLn.Converse.Automorphy
