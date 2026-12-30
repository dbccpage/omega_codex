import Gln.Results.Clauses.AutomorphicForms.Newforms.Steps
import Gln.Results.Clauses.LFunctions.SerreFactors.Conductor
import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter Complex

namespace MainClauses.ArithmeticGeometry.Newform
open Factor

variable {k : CharactersWithLocalConditions.Fld} [NumberField k]

theorem exists_par (π : AutomorphicTensorProduct.CF k) (v : AutomorphicTensorProduct.Pl k) :
    ∃ V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ (AutomorphicTensorProduct.rank {π}), WeilDeligneTheory.WeilDeligneRep₂.par V = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) {π} := by
  have dim : SymmetricPowerDeduction.Loc.parameterDim (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV k v)) (LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) {π}) = AutomorphicTensorProduct.rank {π} := by
    refine (congrArg _ (Multiset.singleton_bind ..)).trans (((LocalLanglandsTheory.localGlobal.1.1 (WeilDeligneTheory.ptV k v)).dim _ _ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π.f v)).trans ?_)
    simp [AutomorphicTensorProduct.rank]
  rw [← dim]
  exact (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.surj _ _).imp fun _ => And.right

theorem epsF_eq_weilDeligne_eps {A : AutomorphicTensorProduct.Isob k} {v : AutomorphicTensorProduct.Pl k} {r : ℕ} {V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ r} (h : WeilDeligneTheory.WeilDeligneRep₂.par V = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A) :
    LocalLanglandsTheory.localEpsilonFactor A v = WeilDeligneTheory.WeilDeligneRep₂.eps (WeilDeligneTheory.ptV k v) V (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) := funext fun s =>
  (congrArg (WeilDeligneTheory.epsPsi _ _ · s) h.symm).trans
    ((WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 (WeilDeligneTheory.ptV k v) r V _ s (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std _).2)

theorem s_level : St_level := fun k _ ⟨i⟩ one π N w _ pos w0 fin root => by
  have ex (v) : ∃ a : ℕ, HasExponent (WeilDeligneTheory.ptV k v).q (LocalLanglandsTheory.localEpsilonFactor {π} v) (a + AutomorphicTensorProduct.rank {π} * TotallyRealModularity.nP v) := by
    obtain ⟨V, h⟩ := exists_par π v
    obtain ⟨L, l⟩ := exists_isLevel (x := WeilDeligneTheory.ptV k v) V
    rw [epsF_eq_weilDeligne_eps h]
    exact (exponent_at _ TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds l).imp fun _ => And.right
  choose a ha using ex
  have lt (v) : 1 < (WeilDeligneTheory.ptV k v).q := (WeilDeligneTheory.weil.phi _).2.2.1
  have norm (v) : (WeilDeligneTheory.ptV k v).q = Ideal.absNorm v.asIdeal := (WeilDeligneTheory.weil.phi _).2.2.2
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 k)), ∀ v ∉ S, LocalLanglandsTheory.localEpsilonFactor {π} v = 1 ∧ TotallyRealModularity.nP v = 0 := by
    have f := (eventually_cofinite.1 fin).union (TotallyRealModularity.ConductorDiscriminantProduct.finite_nP_ne_zero k)
    exact ⟨f.toFinset, fun v no => ⟨by_contra fun h => no (f.mem_toFinset.2 (.inl h)), by_contra fun h => no (f.mem_toFinset.2 (.inr h))⟩⟩
  have zero (v) (no : v ∉ S) : a v = 0 := by
    have := (ha v).unique (n := 0) (lt v) (by rw [(hS v no).1]; exact ⟨one_ne_zero, by simp⟩)
    rw [(hS v no).2] at this
    omega
  have N0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  have e (s) : ∏ᶠ v, LocalLanglandsTheory.localEpsilonFactor {π} v s = ∏ v ∈ S, LocalLanglandsTheory.localEpsilonFactor {π} v s :=
    finprod_eq_prod_of_mulSupport_subset _ fun v h => by_contra fun no => h (congrFun (hS v no).1 s)
  have e0 := root 0
  have e1 := root (-1)
  rw [e, sub_zero] at e0
  rw [e, Finset.prod_congr rfl fun v _ => (ha v).2, Finset.prod_mul_distrib, ← mul_assoc, ← e0, sub_neg_eq_add, cpow_add _ _ N0, cpow_one,
    ← mul_assoc] at e1
  have key := mul_left_cancel₀ (mul_ne_zero w0 fun h => N0 (cpow_eq_zero_iff _ _ |>.1 h).1) e1
  have real : (N : ℝ) = ∏ v ∈ S, ((WeilDeligneTheory.ptV k v).q : ℝ) ^ (a v + AutomorphicTensorProduct.rank {π} * TotallyRealModularity.nP v : ℤ) := ofReal_injective (by
    rw [ofReal_prod]
    simp only [ofReal_zpow, ofReal_natCast]
    exact key)
  have disc := TotallyRealModularity.ConductorDiscriminantProduct.disc_psi k
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v h => by_contra fun no => h (by simp [(hS v no).2]),
    discr_eq_discr_of_ringEquiv k i, discr_rat, Int.cast_one, abs_one] at disc
  have prod : N = ∏ v ∈ S, Ideal.absNorm v.asIdeal ^ a v := Nat.cast_injective (R := ℝ) (by
    refine real.trans (.trans ?_ ((congrArg (· * _) ((congrArg (· ^ AutomorphicTensorProduct.rank {π}) disc).trans (one_pow _))).trans (one_mul _)))
    rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have q0 : ((WeilDeligneTheory.ptV k v).q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := lt v; omega)
    rw [Real.rpow_intCast, zpow_add₀ q0, zpow_natCast, mul_comm (AutomorphicTensorProduct.rank {π} : ℤ), _root_.zpow_mul, zpow_natCast, ← norm, Nat.cast_pow, mul_comm])
  have val (v : HeightOneSpectrum (𝓞 k)) : N.factorization (Ideal.absNorm v.asIdeal) = a v := by
    have p (u : HeightOneSpectrum (𝓞 k)) : (Ideal.absNorm u.asIdeal).Prime := (one.1 u).1
    rw [prod, Nat.factorization_prod fun u _ => pow_ne_zero _ (p u).ne_zero, Finsupp.finset_sum_apply,
      Finset.sum_eq_single v (fun u _ ne => ?_) fun no => by simp [zero v no], (p v).factorization_pow, Finsupp.single_eq_same]
    rw [(p u).factorization_pow, Finsupp.single_apply, if_neg fun h => ne (one.2 h)]
  refine fun v => ⟨exists_par π v, fun V h => ?_⟩
  have := ha v
  rw [epsF_eq_weilDeligne_eps h, ← val v] at this
  exact isArtinExponent _ TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds this

end MainClauses.ArithmeticGeometry.Newform
