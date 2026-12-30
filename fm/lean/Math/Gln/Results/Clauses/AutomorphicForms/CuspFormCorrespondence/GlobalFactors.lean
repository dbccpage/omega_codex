import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.CuspidalBijection
import Gln.Results.Clauses.LFunctions.SerreFactors.Conductor

set_option autoImplicit false

open NumberField Filter Complex Asymptotics
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Dict
open WeilDeligneTheory LocalLanglandsTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI SphI cf)
open GeneralLinearForms.MainStatements₂ (CuspidalRep Isobaric Foundations IsCompletion Satake PrimeSum radius)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)

variable {k : Fld} [NumberField k]

def Factors (P : Isobaric k) (A : Isob k) : Prop := ∀ v s, (localLFactorInv A v s = eulerFactorPolynomial (P.roots v) (qs v s) ∧ dualLFactorInv A v s = eulerFactorPolynomial ((P.roots v).map conj) (qs v s)) ∧
  localEpsilonFactor A v s = P.rootNumber v * ((RamanujanSelberg.q v ^ P.conductor v * radius v ^ P.rank : ℝ) : ℂ) ^ (1 / 2 - s)

theorem Factors.add (C : Characters k) {P Q : Isobaric k} {A B : Isob k} (h : Factors P A) (h' : Factors Q B) : Factors (P + Q) (A + B) := fun v s => by
  have r : finiteParameter (ptV k v) (A + B) = finiteParameter (ptV k v) A + finiteParameter (ptV k v) B := Multiset.add_bind ..
  have q0 : 0 ≤ RamanujanSelberg.q v := (one_pos.trans (one_lt_q v)).le
  have r0 : 0 ≤ radius v := (C v).2 ▸ zpow_nonneg q0 _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [localLFactorInv, r, ParameterLFactorInv, Multiset.map_add, Multiset.prod_add, Isobaric.roots, Multiset.add_bind, eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add]
    exact congrArg₂ (· * ·) (h v s).1.1 (h' v s).1.1
  · rw [dualLFactorInv, r, dualP, Multiset.map_add, ParameterLFactorInv, Multiset.map_add, Multiset.prod_add, Isobaric.roots, Multiset.add_bind, Multiset.map_add, eulerFactorPolynomial, Multiset.map_add,
      Multiset.prod_add]
    exact congrArg₂ (· * ·) (h v s).1.2 (h' v s).1.2
  · rw [localEpsilonFactor, r, epsPsi, Multiset.map_add, Multiset.prod_add]
    refine (congrArg₂ (· * ·) (h v s).2 (h' v s).2).trans ?_
    have a : (P + Q).rootNumber v = P.rootNumber v * Q.rootNumber v := by simp [Isobaric.rootNumber]
    have b : (P + Q).conductor v = P.conductor v + Q.conductor v := by simp [Isobaric.conductor]
    have c : (P + Q).rank = P.rank + Q.rank := by simp [Isobaric.rank]
    rw [a, b, c, pow_add, pow_add, mul_mul_mul_comm (RamanujanSelberg.q v ^ _), ofReal_mul (_ * _), mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    ring

theorem PrimeSum.congr {a b : RamanujanSelberg.Pl k → ℂ} {M : ℝ → ℂ} (h : PrimeSum b M) (e : a =ᶠ[cofinite] b) : PrimeSum a M := by
  have fin (x : ℝ) : {v : RamanujanSelberg.Pl k | RamanujanSelberg.q v ≤ x}.Finite :=
    ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) ⌊x⌋₊).preimage (Function.Injective.injOn
      fun _ _ => IsDedekindDomain.HeightOneSpectrum.ext)).subset fun v (m : RamanujanSelberg.q v ≤ x) => Nat.le_floor m
  let S := (eventually_cofinite.1 e).toFinset
  let c := ∑ v ∈ S, (a v - b v) * Real.log (RamanujanSelberg.q v)
  have big : (fun _ : ℝ => c) =O[atTop] fun x => √x * Real.log x ^ 2 :=
    (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (Real.tendsto_sqrt_atTop.atTop_mul_atTop₀
      ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop))))).isBigO
  refine (IsBigO.add h big).congr' ?_ .rfl
  filter_upwards [(eventually_all_finset S).2 fun v _ => eventually_ge_atTop (RamanujanSelberg.q v)] with x hx
  have : c = ∑ v ∈ (fin x).toFinset, (a v - b v) * Real.log (RamanujanSelberg.q v) :=
    Finset.sum_subset (fun v m => (fin x).mem_toFinset.2 (hx v m)) fun v _ no => by
      rw [by_contra fun ne => no ((eventually_cofinite.1 e).mem_toFinset.2 ne), sub_self, zero_mul]
  have sum (f : RamanujanSelberg.Pl k → ℂ) : ∑ᶠ (v) (_ : RamanujanSelberg.q v ≤ x), f v = ∑ v ∈ (fin x).toFinset, f v := finsum_mem_eq_finite_toFinset_sum f (fin x)
  rw [sum, sum, this]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

variable (I : AutomorphicTensorProduct.In) (O : GeneralLinearForms.MainStatements₂.OverField k) (C : Characters k) (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) (J : GrandRiemannIsobaric) (H : GrandRiemannWithPoles) (R : RootNumber)
  (F : ∀ (π : CuspidalRep k) (σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n)), Same {π} {cf σ π.pos} → Factors {π} {cf σ π.pos})
include I O C F

theorem sums {P : Isobaric k} {A : Isob k} (h : Same P A) : AutomorphicTensorProduct.rank A = P.rank ∧ (∀ τ, isobaricInfinityType₂ A τ = P.exponents τ) ∧
    (∀ v, (P.conductor v = 0 ↔ SphI A v) ∧ (P.conductor v = 0 → satI A v = P.roots v)) ∧ Factors P A := by
  have r := rel_of_same I O.foundations h
  clear h
  induction r with
  | zero => exact ⟨rfl, fun _ => rfl, fun v => ⟨⟨fun _ _ m => absurd m (Multiset.notMem_zero _), fun _ => rfl⟩, fun _ => rfl⟩, fun v s => ⟨⟨rfl, rfl⟩, by
      show (1 : ℂ) = 1 * ((RamanujanSelberg.q v ^ 0 * radius v ^ 0 : ℝ) : ℂ) ^ (1 / 2 - s)
      simp⟩⟩
  | @cons π _ P A a _ ih =>
    obtain ⟨σ, rfl, s⟩ := a
    obtain ⟨a, b, c, d⟩ := ih
    refine ⟨?_, fun τ => ?_, fun v => ?_, (F π σ s).add C d⟩
    · rw [AutomorphicTensorProduct.rank, Isobaric.rank, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
      exact congrArg _ a
    · rw [isobaricInfinityType₂, Isobaric.exponents, Multiset.cons_bind, Multiset.cons_bind]
      exact congrArg₂ _ (exponents I O.foundations s τ) (b τ)
    · have u := unramified I O.foundations s v
      have z : Isobaric.conductor (π ::ₘ P) v = 0 ↔ π.conductor v = 0 ∧ Isobaric.conductor P v = 0 := by
        rw [Isobaric.conductor, Multiset.map_cons, Multiset.sum_cons]
        exact Nat.add_eq_zero_iff
      rw [z]
      refine ⟨(and_congr u.1 (c v).1).trans (Multiset.forall_mem_cons (p := fun ρ : CF k => (ρ.f.loc v).Sph) (a := cf σ π.pos) (s := A)).symm, fun e => ?_⟩
      rw [satI, Isobaric.roots, Multiset.cons_bind, Multiset.cons_bind]
      exact congrArg₂ _ (u.2 e.1) ((c v).2 e.2)

include art J H R

theorem isobaric (P : Isobaric k) (A : Isob k) (h : Same P A) : SameLocalInvariants P A := by
  obtain ⟨rank, inf, unr, fac⟩ := sums I O C F h
  obtain ⟨_, -, ⟨_, -, wd, -⟩, -⟩ := (J k A h.1).1.conductor
  have q0 (v : RamanujanSelberg.Pl k) : 0 < RamanujanSelberg.q v := one_pos.trans (one_lt_q v)
  have cond (v) (V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A)) (e : V.par = finiteParameter (ptV k v) A) : IsArtinExponent V (P.conductor v) := by
    obtain ⟨N, l⟩ := Factor.exists_isLevel (x := ptV k v) V
    obtain ⟨_, -, ne, -⟩ := Factor.exponent_at _ art l
    refine Factor.isArtinExponent _ art ⟨ne, ?_⟩
    have q : (((ptV k v).q : ℕ) : ℂ) = (RamanujanSelberg.q v : ℝ) := by
      rw [show (ptV k v).q = Ideal.absNorm v.asIdeal from (WeilDeligneTheory.weil.phi _).2.2.2, RamanujanSelberg.q, ofReal_natCast]
    have pos : ((RamanujanSelberg.q v ^ P.conductor v * radius v ^ P.rank : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by
      rw [(C v).2]
      exact (mul_pos (pow_pos (q0 v) _) (pow_pos (zpow_pos (q0 v) _) _)).ne')
    rw [← ((wd v).2 V e).2.2, (fac v _).2, (fac v _).2, sub_neg_eq_add, sub_zero, cpow_add _ _ pos, cpow_one, ← mul_assoc, q, rank, (C v).2, ← ofReal_zpow,
      zpow_add₀ (q0 v).ne', zpow_natCast, mul_comm (P.rank : ℤ), _root_.zpow_mul, zpow_natCast]
  have fin : (Function.support P.conductor).Finite := eventually_cofinite.1 ((LocalLanglandsTheory.Dict.sph_ae I.glob A).mono fun v s => (unr v).1.2 s)
  have sub {M : Type} [CommMonoid M] (f : RamanujanSelberg.Pl k → M) : ∏ᶠ v, f v ^ P.conductor v = ∏ v ∈ fin.toFinset, f v ^ P.conductor v :=
    finprod_eq_prod_of_mulSupport_subset _ fun v m => Finset.mem_coe.2 (fin.mem_toFinset.2 fun z => m (by simp [z]))
  have done (μ T Λ) (c : IsCompletion P μ T Λ) : μ = shifts A ∧ T = poles A ∧ Completes (localLFactorInv A) μ T P.level (epsilon A (1 / 2)) Λ := by
    obtain ⟨j, -, eq⟩ := c.equation
    generalize Complex.I ^ (j - P.rank * InfinitePlace.nrComplexPlaces k) * ∏ᶠ v, P.rootNumber v = η at eq
    have unit : ‖η‖ = 1 := by
      have ne : ‖Λ 2‖ ≠ 0 := norm_ne_zero_iff.2 fun z => by have := c.zeros 2 z; norm_num at this
      have a := congrArg norm (eq 2)
      rw [eq (1 - conj 2), map_sub, map_one, conj_conj, sub_sub_cancel, norm_mul, norm_conj, norm_mul, norm_conj, ← mul_assoc] at a
      exact (mul_self_eq_one_iff.1 (mul_right_cancel₀ ne (a.symm.trans (one_mul _).symm))).resolve_right (by linarith [norm_nonneg η])
    have pos : 0 < P.level := by
      rw [Isobaric.level, sub]
      exact mul_pos (pow_pos (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero k))) _) (Finset.prod_pos fun v _ => pow_pos (q0 v) _)
    have d : Completes (localLFactorInv A) μ T P.level η Λ := ⟨c.shifts.2, pos, unit, c.entire.1, eq, fun s hs => by
      simp only [fun v => (fac v s).1.1]
      exact c.euler s hs⟩
    obtain ⟨a, b⟩ := (R k A h.1).2.2 _ _ _ _ _ d
    have e := b (1 / 2)
    rw [sub_self, cpow_zero, mul_one] at e
    refine ⟨a, (H k A h.1).2.1 _ _ _ _ _ d fun s z o => ?_, by rwa [epsilon, ← e]⟩
    have := c.zeros s z
    rw [o] at this
    norm_num at this
  obtain ⟨μ, T, Λ, c, -⟩ := O.riemann.completion P
  refine ⟨rank, inf, fun v a => ⟨fun s => ⟨(unr v).1.1 s.1, ((unr v).2 s.1).trans s.2⟩, fun s => ⟨(unr v).1.2 s.1, ((unr v).2 ((unr v).1.2 s.1)).symm.trans s.2⟩⟩,
    fun v s => (fac v s).1, fun v s => (fac v s).2, fun v => ⟨(wd v).1, cond v⟩, ⟨P.conductor, fin, fun v => ⟨(wd v).1, fun V e => ⟨cond v V e, ((wd v).2 V e).2⟩⟩, ?_⟩,
    fun u => (done μ T Λ c).2.1 ▸ c.poles u, ⟨μ, T, Λ, c⟩, done⟩
  rw [Isobaric.level, sub, sub, rank, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, Nat.cast_prod]
  exact congrArg _ (Finset.prod_congr rfl fun v _ => (Nat.cast_pow _ _).symm)

theorem primes (W : Vectors k) : Primes k := fun A u a e => by
  obtain ⟨P, h, -⟩ := (bijection I O.foundations W).2 A u
  obtain ⟨μ, T, Λ, c, p⟩ := O.riemann.completion P
  rw [← ((isobaric I O C art J H R F P A h).completion.2 μ T Λ c).2.1]
  exact PrimeSum.congr p (e.trans (h.2.mono fun v s => congrArg Multiset.sum s))

end MainClauses.ArithmeticGeometry.Dict
