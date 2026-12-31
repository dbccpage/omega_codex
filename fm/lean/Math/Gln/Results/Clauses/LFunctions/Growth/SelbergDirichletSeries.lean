import Gln.Results.Clauses.LFunctions.Growth.SelbergStatement
import Gln.Results.Clauses.LFunctions.Growth.IsobaricSums
import Gln.Results.Clauses.LFunctions.Growth.EulerProductSeries
import Gln.Results.Clauses.LFunctions.Growth.LindelofHypothesis
import Gln.Results.Clauses.LFunctions.Growth.SelbergClassMembership
import Gln.Results.Clauses.AutomorphicForms.Transfer.Main
import Gln.Results.Clauses.AutomorphicForms.Newforms.DeligneSerreComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Growth
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

theorem exists_roots (x : Pt) (φ : WeilDeligneTheory.Par x) (h0 : ∀ a ∈ φ, a.2 = 0) : ∃ β : Multiset ℂ, (β.card ≤ parameterDim φ ∧ ∀ z ∈ β, ‖z‖ ≤ 1) ∧
    (∀ s, ParameterLFactorInv φ s = (β.map fun z => 1 - z * (x.q : ℂ) ^ (-s)).prod) ∧ (Unr φ → β = sat φ) := by
  have q1 : 1 < x.q := (LocalCoefficients.wlf.weil.phi x).2.2.1
  have L := LocalCoefficients.wlf.laws x
  by_cases u : Unr φ
  · refine ⟨sat φ, ⟨(Multiset.card_map ..).trans_le (L.card_le_parameterDim φ), fun z m => ?_⟩, Loc.L_unr u, fun _ => rfl⟩
    obtain ⟨a, m, e⟩ := L.norm_sat (Nat.cast_pos.2 (by omega : 0 < x.q)) u m
    rw [e, h0 a m, neg_zero, Real.rpow_zero]
  refine ⟨φ.map fun a => if IsUnramifiedIrreducible a.1.1 then a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-((a.1.2 : ℂ) / 2)) else 0,
    ⟨(Multiset.card_map ..).trans_le (L.card_le_parameterDim φ), fun z m => ?_⟩, fun s => ?_, fun h => (u h).elim⟩
  · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 m
    split_ifs with u
    · rw [norm_mul, u.norm LocalCoefficients.wlf.weil x, one_mul, norm_natCast_cpow_of_pos (by omega)]
      refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast q1.le) ?_
      have : (0 : ℝ) ≤ a.1.2 := Nat.cast_nonneg _
      simp only [neg_re, div_ofNat_re, natCast_re]
      linarith
    · exact norm_zero.trans_le zero_le_one
  · rw [Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a m => ?_)
    show (if IsUnramifiedIrreducible a.1.1 then 1 - a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℝ) + (a.1.2 : ℂ) / 2)) else 1) =
      1 - (if IsUnramifiedIrreducible a.1.1 then a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-((a.1.2 : ℂ) / 2)) else 0) * (x.q : ℂ) ^ (-s)
    split_ifs
    · rw [h0 a m, ofReal_zero, add_zero, neg_add, cpow_add _ _ (Loc.q_ne x)]
      ring
    · rw [zero_mul, sub_zero]

variable {k K : Fld} [NumberField k] [NumberField K] {A : Isob k} {B : Isob K} {a a' b : ℕ → ℂ}

structure Expands (L : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (a b : ℕ → ℂ) (d : ℝ) : Prop where
  one : a 1 = 1
  ramanujan : ∀ ε : ℝ, 0 < ε → a =O[atTop] fun n => (n : ℝ) ^ ε
  support : ∀ n, ¬IsPrimePow n → b n = 0
  bound : ∀ n, ‖b n‖ ≤ d
  series : IsSeries L a
  log : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ LSeries a s = exp (LSeries b s)

theorem IsSeries.unique {L : AutomorphicTensorProduct.Pl k → ℂ → ℂ} (h : IsSeries L a) (h' : IsSeries L a') {n : ℕ} (ne : n ≠ 0) : a n = a' n :=
  LSeries.eq_of_LSeries_eventually_eq ((h 2 (by norm_num)).1.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    ((h' 2 (by norm_num)).1.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)) ((eventually_gt_atTop 1).mono fun x hx => (h x hx).2.unique (h' x hx).2) ne

section
variable (one : Module.finrank ℚ k = 1)
include one

theorem exists_primes : ∃ e : AutomorphicTensorProduct.Pl k ≃ Nat.Primes, ∀ v, (e v : ℕ) = (ptV k v).q := by
  have σ : k ≃+* ℚ := ((IntermediateField.equivOfEq (IntermediateField.finrank_eq_one_iff.1 one)).trans (IntermediateField.botEquiv ℚ CharactersWithLocalConditions.Qb)).toRingEquiv
  refine ⟨.ofBijective (fun v => ⟨_, (Newform.nm_prime_and_mem_asIdeal σ v).1⟩) ⟨fun v w e => Newform.nm_injective₂ σ (congrArg Subtype.val e), fun p => ?_⟩,
    fun v => (WeilDeligneTheory.weil.phi (ptV k v)).2.2.2.symm⟩
  have h := Newform.span_prime σ p.2
  exact ⟨⟨_, h.1.isPrime, h.2.1⟩, Subtype.ext h.2.2⟩

theorem expands_rational (u : AutomorphicTensorProduct.Unit A) : ∃ a b, Expands (localLFactorInv A) a b (AutomorphicTensorProduct.rank A) ∧
    ∀ᶠ v in cofinite, a (ptV k v).q = (AutomorphicTensorProduct.satI A v).sum ∧ b (ptV k v).q = (AutomorphicTensorProduct.satI A v).sum := by
  obtain ⟨e, he⟩ := exists_primes one
  choose β h1 h2 h3 using fun v => exists_roots (ptV k v) (finiteParameter (ptV k v) A) (Pairs.bounded group u v)
  obtain ⟨a, b, a1, a2, a3, a4, a5, a6⟩ := series (AutomorphicTensorProduct.rank A) (fun p => β (e.symm p)) fun p => Grand.dim A (e.symm p) ▸ h1 _
  refine ⟨a, b, ⟨a1, a2, a3, a4, fun s hs => ⟨(a6 s hs).1, ?_⟩, fun s hs => ⟨(a6 s hs).2.1, (a6 s hs).2.2.1⟩⟩, (Transfer.Finite.unr_ae A).mono fun v h => ?_⟩
  · convert e.hasProd_iff.2 (a6 s hs).2.2.2 using 2 with v
    simp only [Function.comp, Equiv.symm_apply_apply, he]
    exact congrArg _ (h2 v s)
  · have := a5 (e v)
    rwa [Equiv.symm_apply_apply, he, h3 v h.1, h.2] at this

theorem exists_induced (u : AutomorphicTensorProduct.Unit B) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ (A = 0 → B = 0) ∧ ∀ a, IsSeries (localLFactorInv A) a ↔ IsSeries (localLFactorInv B) a := by
  have h : k ≤ K := (IntermediateField.finrank_eq_one_iff.1 one).trans_le bot_le
  obtain ⟨⟨A, i, -⟩, all⟩ := transfers_holds.2.2.2.1 k K h B
  obtain ⟨-, sh, inf, -, more⟩ := transfers_holds.2.2.2.2.1 k K h B A i
  obtain ⟨p, ⟨Ξ, x, x'⟩, -⟩ := more u
  refine ⟨A, ((all A).2 i).2 u, fun z => Multiset.eq_zero_of_forall_notMem fun π m => ?_, fun a => forall₂_congr fun s hs => and_congr_right fun _ => ?_⟩
  · have := card_shifts A
    rw [sh, card_shifts, z] at this
    have r : AutomorphicTensorProduct.rank B = 0 := (mul_eq_zero.1 (this.trans (zero_mul _))).resolve_right Module.finrank_pos.ne'
    exact π.2.ne' (Multiset.sum_eq_zero_iff.1 r _ (Multiset.mem_map_of_mem _ m))
  · have y := (x.2.2 s (by simpa using hs)).2
    have y' := (x'.2.2 s (by simpa using hs)).2
    rw [inf, p] at y
    exact ⟨fun c => y.unique c ▸ y', fun c => y'.unique c ▸ y⟩
end

theorem exists_rational : ∃ (k : Fld) (_ : NumberField k), Module.finrank ℚ k = 1 :=
  ⟨⊥, { to_finiteDimensional := Subalgebra.finite_bot }, IntermediateField.finrank_bot⟩

theorem expands (u : AutomorphicTensorProduct.Unit B) : ∃ a b d, Expands (localLFactorInv B) a b d := by
  obtain ⟨k, _, one⟩ := exists_rational
  obtain ⟨A, u', -, iff⟩ := exists_induced one u
  obtain ⟨a, b, h, -⟩ := expands_rational one u'
  exact ⟨a, b, _, h.1, h.2, h.3, h.4, (iff a).1 h.5, h.6⟩

theorem one_le_norm (T : Multiset ℝ) {s : ℂ} (h : (T.map abs).sum + 1 < |s.im|) : 1 ≤ ‖(T.map fun τ : ℝ => s - 1 - τ * I).prod‖ := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons τ T ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at h
    have p : 0 ≤ (T.map abs).sum := Multiset.sum_nonneg fun y m => by
      obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 m
      exact abs_nonneg _
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    refine one_le_mul_of_one_le_of_one_le (le_trans ?_ (abs_im_le_norm _)) (ih (by linarith [abs_nonneg τ]))
    rw [show (s - 1 - τ * I).im = s.im - τ by simp]
    linarith [abs_sub_abs_le_abs_sub s.im τ]

theorem isSelberg (A : Isob k) (u : AutomorphicTensorProduct.Unit A) : IsSelberg k (localLFactorInv A) (poles A) (AutomorphicTensorProduct.rank A) := by
  obtain ⟨⟨C, η, Λ, c, z⟩, -, f, df, poly, ne, hf⟩ := poles_main.2.1 k A u
  obtain ⟨a, b, d, h⟩ := expands u
  have eq (s : ℂ) (hs : 1 < s.re) := (h.series s hs).2.unique (hf s hs)
  refine ⟨⟨a, h.series, h.ramanujan⟩, ⟨f, df, hf, ?_⟩, fun m e => ?_⟩
  · have n {s : ℂ} (h : ((poles A).map abs).sum + 1 < |s.im|) := norm_pos_iff.1 (one_pos.trans_le (one_le_norm _ h))
    refine lindelof _ (((poles A).map abs).sum + 1) _ (Real.exp_pos (∑' n, ‖LSeries.term b 2 n‖))
      (df.differentiableOn.div (Two.differentiable_multiset_prod₂ _ (fun (τ : ℝ) s => s - 1 - τ * I) fun _ _ => by fun_prop).differentiableOn fun s => n)
      (fun x y => ?_) (fun s hs t => div_ne_zero (ne s hs) (n t)) fun s hs => ?_
    · obtain ⟨D, N, p⟩ := poly x y
      exact ⟨D, N, fun s lo hi t => ((norm_div _ _).trans_le (div_le_self (norm_nonneg _) (one_le_norm _ t))).trans (p s lo hi)⟩
    · have h1 : 1 < s.re := by linarith
      have bd : |(LSeries b s).re| ≤ ∑' n, ‖LSeries.term b 2 n‖ := (abs_re_le_norm _).trans
        (tsum_of_norm_bounded (Summable.norm (h.log 2 (by norm_num)).1).hasSum fun n => LSeries.norm_term_le_of_re_le_re b (by simpa using hs) n)
      rw [← eq s h1, (h.log s h1).2, norm_exp, ← Real.exp_neg]
      exact ⟨Real.exp_le_exp.2 (abs_le.1 bd).1, Real.exp_le_exp.2 (abs_le.1 bd).2⟩
  · have D := completed_functional_equation_of_unitary_sum u c df poly hf
    obtain ⟨F, rfl, m', -, g, dg, rfl, rh⟩ := member _ m C η Λ f a b d (e ▸ D) (strips _ _ _ _ _ _ D).2.1 z h.one h.ramanujan h.support h.bound fun s hs =>
      ⟨(h.series s hs).1, (h.log s hs).1, (h.log s hs).2, by simpa [e] using eq s hs⟩
    refine ⟨F, h.series, m', by rw [dg, card_shifts, Nat.cast_mul], rh, ⟨_, η, Λ, c⟩, fun μ C' η' Λ' c' => ?_⟩
    have root := ((ofInterface group).2.rootNumber k A u).2.2
    have r (s) := ((root _ _ _ _ _ c').2 s).trans ((root _ _ _ _ _ c).2 s).symm
    have r0 := r (1 / 2)
    have r1 := r (1 / 2 - 1)
    rw [sub_self, cpow_zero, cpow_zero, mul_one, mul_one] at r0
    rw [sub_sub_cancel, cpow_one, cpow_one, r0] at r1
    exact ⟨ofReal_injective (mul_left_cancel₀ (norm_ne_zero_iff.1 (c.2.2.1.trans_ne one_ne_zero)) r1), (root _ _ _ _ _ c').1.symm ▸ g⟩

end MainClauses.ArithmeticGeometry.Growth
