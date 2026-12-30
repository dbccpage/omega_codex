import Gln.Results.Clauses.LFunctions.Growth.ExponentsAndPoles
import Gln.Results.Clauses.LFunctions.Growth.Bounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Growth
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

variable {k : Fld} [NumberField k] {A B : Isob k} {x : ℝ} {T : Multiset ℝ} {Ξ Ξ' f f' : ℂ → ℂ}

theorem xi_unique (a : IsEntireCompletedLFunction A x T Ξ) (b : IsEntireCompletedLFunction A x T Ξ') : Ξ = Ξ' := Two.half a.1 b.1 (1 - x) fun s hs => by
  have n : polar T (s + x) ≠ 0 := Two.R_ne T (by rw [add_re, ofReal_re]; linarith)
  exact mul_right_cancel₀ (a.2.2 s hs).1 ((div_left_inj' n).1 ((a.2.2 s hs).2.unique (b.2.2 s hs).2))

theorem single (S : St_strips) {π : CF k} (u : π.f.Unitary) (a : IsEntireCompletedLFunction {normTwist x π} x (poles {π}) Ξ) : ∃ f, IsContinuation {normTwist x π} Ξ f := by
  have u' := Pairs.unit u
  obtain ⟨⟨C, η, Λ, c, z⟩, -, f, df, poly, -, hf⟩ := poles_main.2.1 k _ u'
  have h : Grand.Shift {π} {normTwist x π} x := Grand.shift_twist {π} x
  have p : allPoles {normTwist x π} = _ := allPoles_twist u' x
  have c0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 c.2.1.ne'
  obtain rfl := xi_unique a (Grand.isXi Grand.euler Grand.order group poles_main.2.1 u' h c)
  have D := completed_functional_equation_of_unitary_sum u' c df poly hf
  have rapid (N : ℕ) : BoundedInStrips fun s => s ^ N * (Λ (s + x) / (C : ℂ) ^ ((s + x) / 2)) := by
    have := (BoundedInStrips.pow_shift (((moderate S _ u').complete _ _ _ _ c).2.2 (by simpa [AutomorphicTensorProduct.rank] using π.2)) x N).mul ((BoundedInStrips.cpow c.2.1).shift x)
    simpa only [div_eq_mul_inv (Λ _), mul_assoc] using this
  refine ⟨fun s => f (s + x), fun s hs => ?_, fun s => ?_, ⟨df.comp (differentiable_id.add_const _), (S _ _ _ _ _ _ D).2.1.shift _, poly_shift poly x⟩,
    ⟨a.1, a.2.1, by simpa using rapid 0, fun _ => rapid⟩, fun s e => ⟨x, ⟨π, u, Multiset.mem_singleton_self _⟩, ?_⟩⟩
  · have hs := hs x ⟨π, u, Multiset.mem_singleton_self _⟩
    refine ⟨(a.2.2 s hs).1, ?_⟩
    simp only [(h.factors s).1, p, Multiset.map_map]
    convert hf (s + x) (by rw [add_re, ofReal_re]; linarith) using 4
    simp only [Function.comp]
    ring
  · have n : (C : ℂ) ^ ((s + x) / 2) ≠ 0 := cpow_ne_zero_iff.2 (.inl c0)
    rw [(h.factors s).2.2.1, ← LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf, div_mul_eq_mul_div, D.product, mul_right_comm, mul_div_cancel_right₀ _ n, p, Multiset.map_map]
    exact congrArg (_ * Multiset.prod ·) (Multiset.map_congr rfl fun τ _ => by simp only [Function.comp]; ring)
  · have := z _ ((div_eq_zero_iff.1 e).resolve_right (cpow_ne_zero_iff.2 (.inl c0)))
    rw [add_re, ofReal_re] at this
    linarith

theorem localLFactorInv_isobaric_add (A B : Isob k) (v s) : localLFactorInv (A + B) v s = localLFactorInv A v s * localLFactorInv B v s := by
  rw [(Loc.prods _ v s).1, Multiset.map_add, Multiset.prod_add, ← (Loc.prods _ v s).1, ← (Loc.prods _ v s).1]
theorem hasProd_add {s a b : ℂ} (p : HasProd (fun v => (localLFactorInv A v s)⁻¹) a) (p' : HasProd (fun v => (localLFactorInv B v s)⁻¹) b) :
    HasProd (fun v => (localLFactorInv (A + B) v s)⁻¹) (a * b) := by
  simp only [localLFactorInv_isobaric_add]
  exact hasProd_inv_mul p p'
theorem epsF_add (A B : Isob k) (v s) : localEpsilonFactor (A + B) v s = localEpsilonFactor A v s * localEpsilonFactor B v s := by
  rw [(Loc.prods _ v s).2.2, Multiset.map_add, Multiset.prod_add, ← (Loc.prods _ v s).2.2, ← (Loc.prods _ v s).2.2]
theorem linvInf_add (A B : Isob k) (s) : inverseArchimedeanLFactor (A + B) s = inverseArchimedeanLFactor A s * inverseArchimedeanLFactor B s := by
  rw [← LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf, LocalLanglandsTheory.Arch.shifts_bind, Multiset.add_bind, ← LocalLanglandsTheory.Arch.shifts_bind, ← LocalLanglandsTheory.Arch.shifts_bind, Multiset.map_add, Multiset.prod_add,
    LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf, LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf]
theorem epsilon_add (a : ∀ᶠ v in cofinite, localEpsilonFactor A v = 1) (b : ∀ᶠ v in cofinite, localEpsilonFactor B v = 1) (s) : epsilon (A + B) s = epsilon A s * epsilon B s := by
  simp only [epsilon, epsF_add]
  rw [finprod_mul_distrib ((eventually_cofinite.1 a).subset fun v j e => j (congrFun e s)) ((eventually_cofinite.1 b).subset fun v j e => j (congrFun e s)),
    LocalLanglandsTheory.Arch.eps_prod, Multiset.map_add, Multiset.prod_add, ← LocalLanglandsTheory.Arch.eps_prod, ← LocalLanglandsTheory.Arch.eps_prod, mul_mul_mul_comm]

theorem IsContinuation.zero : IsContinuation (0 : Isob k) 1 1 := by
  have l (s) : inverseArchimedeanLFactor (0 : Isob k) s = 1 := by rw [← LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf, LocalLanglandsTheory.Arch.shifts_bind]; rfl
  refine ⟨fun s _ => ⟨l s ▸ one_ne_zero, ?_⟩, fun s => by simp [l, allPoles], ⟨differentiable_const 1, .const 1, fun _ _ => ⟨1, 0, fun _ _ _ => by simp⟩⟩,
    ⟨differentiable_const 1, .const 1, .const 1, fun h => (h rfl).elim⟩, fun s e => (one_ne_zero e).elim⟩
  simp only [fun v => (Loc.prods (0 : Isob k) v s).1, Multiset.map_zero, Multiset.prod_zero, inv_one, allPoles, Multiset.zero_bind, Pi.one_apply, div_one]
  exact hasProd_one

theorem IsContinuation.add (a : IsContinuation A Ξ f) (b : IsContinuation B Ξ' f') (ne : A ≠ 0) : IsContinuation (A + B) (Ξ * Ξ') (f * f') := by
  refine ⟨fun s hs => ?_, fun s => ?_, ⟨a.finite.1.mul b.finite.1, a.finite.2.1.mul b.finite.2.1, LFunctionPoles.poly_mul a.finite.2.2 b.finite.2.2⟩,
    ⟨a.complete.1.mul b.complete.1, a.complete.2.1.mul b.complete.2.1, a.complete.2.2.1.mul b.complete.2.2.1, fun _ N => ?_⟩, fun s e => ?_⟩
  · rw [exponents_add] at hs
    obtain ⟨n, p⟩ := a.product s fun x m => hs x (.inl m)
    obtain ⟨n', p'⟩ := b.product s fun x m => hs x (.inr m)
    rw [linvInf_add, allPoles_add, Multiset.map_add, Multiset.prod_add, Pi.mul_apply, mul_div_mul_comm]
    exact ⟨mul_ne_zero n n', hasProd_add p p'⟩
  · rw [linvInf_add, allPoles_add, Multiset.map_add, Multiset.prod_add, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, a.gamma, b.gamma, mul_mul_mul_comm]
  · simpa only [Pi.mul_apply, mul_assoc] using (a.complete.2.2.2 ne N).mul b.complete.2.2.1
  · rw [exponents_add]
    exact (mul_eq_zero.1 e).elim (fun e => (a.zeros s e).imp fun _ h => ⟨.inl h.1, h.2⟩) fun e => (b.zeros s e).imp fun _ h => ⟨.inr h.1, h.2⟩

theorem allSums (S : St_strips) : AllSums := fun k _ A => by
  suffices h : (∃ Ξ f Ξ' f', IsContinuation A Ξ f ∧ IsContinuation (dualI A) Ξ' f' ∧ ∀ s, Ξ s = epsilon A s * Ξ' (1 - s)) ∧ (∀ᶠ v in cofinite, localEpsilonFactor A v = 1) ∧
      (∀ s, epsilon A s = (A.map fun π => epsilon {π} s).prod) ∧ ∃ (C : ℝ) (η : ℂ), 0 < C ∧ η ≠ 0 ∧ ∀ s, epsilon A s = η * (C : ℂ) ^ (1 / 2 - s) by
    obtain ⟨a, unr, b, C, η, pos, ne, eps⟩ := h
    have c0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 pos.ne'
    refine ⟨a, unr, b, C, η, Grand.artin TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds unr ?_ ?_, ne, eps⟩
    · rw [eps]
      exact mul_ne_zero ne (cpow_ne_zero_iff.2 (.inl c0))
    · rw [eps, eps, show (1 / 2 - -1 : ℂ) = 1 / 2 - 0 + 1 by ring, cpow_add _ _ c0, cpow_one, mul_assoc]
  induction A using Multiset.induction_on with
  | empty =>
    have e (v) : localEpsilonFactor (0 : Isob k) v = 1 := funext fun s => (Loc.prods 0 v s).2.2
    have e' (s) : epsilon (0 : Isob k) s = 1 := by simp [epsilon, e, LocalLanglandsTheory.Arch.eps_prod (0 : Isob k)]
    exact ⟨⟨1, 1, 1, 1, .zero, .zero, by simp [e']⟩, .of_forall e, e', 1, 1, one_pos, one_ne_zero, by simp [e']⟩
  | cons π A ih =>
    obtain ⟨⟨Ξ, f, Ξ', f', a, a', fe⟩, unr, pr, C, η, pos, ne, eps⟩ := ih
    obtain ⟨π, x, u, rfl⟩ := exists_twist π
    have u' := Pairs.unit u
    obtain ⟨-, ud, pd, R⟩ := grand_riemann_hypothesis_holds.2.2.2.1 k _ u'
    replace R : Riemann {normTwist x π} x (poles {π}) := R x
    obtain ⟨X, X', b, b', fe', -⟩ := R.equation
    have d : dualI {normTwist x π} = {normTwist (-x : ℝ) (contragredient π)} := by
      rw [ofReal_neg, ← dual_twist]
      rfl
    rw [← pd, d] at b'
    obtain ⟨g, b⟩ := single S u b
    obtain ⟨g', b'⟩ := single S (π := contragredient π) (ud _ (Multiset.mem_singleton_self _)) b'
    obtain ⟨C', η', Λ, c, -⟩ := (poles_main.2.1 k _ u').1
    have h : Grand.Shift {π} {normTwist x π} x := Grand.shift_twist {π} x
    have c0 : (C' : ℂ) ≠ 0 := ofReal_ne_zero.2 c.2.1.ne'
    have eps' (s) : epsilon {normTwist x π} s = η' * (C' : ℂ) ^ (1 / 2 - (s + x)) := by
      rw [(((ofInterface group).2.rootNumber k _ u').2.2 _ _ _ _ _ c).2, epsilon, (h.factors s).2.2.2, funext (h.factors s).2.1]
    have add := epsilon_add R.unramified unr
    rw [← Multiset.singleton_add]
    refine ⟨⟨_, _, X' * Ξ', g' * f', b.add a (Multiset.singleton_ne_zero _), ?_, fun s => ?_⟩, (R.unramified.and unr).mono fun v e => funext fun s => ?_, fun s => ?_,
      C' * C, η' * (C' : ℂ) ^ (-x : ℂ) * η, mul_pos c.2.1 pos,
      mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.1 (c.2.2.1.trans_ne one_ne_zero)) (cpow_ne_zero_iff.2 (.inl c0))) ne, fun s => ?_⟩
    · rw [show dualI ({normTwist x π} + A) = dualI {normTwist x π} + dualI A from Multiset.map_add .., d]
      exact b'.add a' (Multiset.singleton_ne_zero _)
    · rw [Pi.mul_apply, Pi.mul_apply, add, fe, fe', mul_mul_mul_comm]
    · rw [epsF_add, e.1, e.2, Pi.one_apply, one_mul]
    · rw [add, pr, Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton]
    · rw [add, eps, eps', ofReal_mul, mul_cpow_ofReal_nonneg c.2.1.le pos.le, show (1 / 2 - (s + x) : ℂ) = -x + (1 / 2 - s) by ring, cpow_add _ _ c0]
      ring

end MainClauses.ArithmeticGeometry.Growth
