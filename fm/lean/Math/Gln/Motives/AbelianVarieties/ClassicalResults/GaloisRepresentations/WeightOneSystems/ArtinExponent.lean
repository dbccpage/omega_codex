import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.LocalStatements
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

open MainClauses.ArithmeticGeometry SymmetricPowerDeduction.Loc Complex

theorem exponent_iff (x : WeilDeligneTheory.Pt) : ∃ K : WeilDeligneTheory.IrrF x → ℂ, ∀ (n a : ℕ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n),
    IsArtinExponent V a ↔ (V.par.map fun b => K b.1).prod = (x.q : ℂ) ^ a := by
  choose c A ne pos shape using (WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.1.shape x
  have q0 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (WeilDeligneTheory.weil.phi x).2.2.1; omega)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (x.q : ℂ) ^ WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x) := ⟨_, rfl⟩
  have Q0 : Q ≠ 0 := hQ ▸ zpow_ne_zero _ q0
  refine ⟨fun b => (A b * Q ^ (WeilDeligneTheory.locOf x).dim b)⁻¹, fun n a V => ?_⟩
  have step (φ : WeilDeligneTheory.Par x) : parameterEpsilon φ 0 ≠ 0 ∧ parameterEpsilon φ (-1) = parameterEpsilon φ 0 * ((φ.map fun b => (A b.1 * Q ^ (WeilDeligneTheory.locOf x).dim b.1)⁻¹).prod * Q ^ parameterDim φ) := by
    induction φ using Multiset.induction_on with
    | empty => simp [parameterEpsilon, parameterDim]
    | cons b φ ih =>
      have A0 : (A b.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (pos _).ne'
      simp only [parameterEpsilon, parameterDim, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at ih ⊢
      rw [ih.2, shape, shape, zero_add, cpow_add _ _ A0, cpow_neg_one, pow_add]
      exact ⟨mul_ne_zero (mul_ne_zero (ne _) fun k => A0 ((cpow_eq_zero_iff _ _).1 k).1) ih.1, by field_simp⟩
  have same : WeilDeligneTheory.WeilDeligneRep₂.eps x V (WeilDeligneTheory.psi x) = parameterEpsilon (l := WeilDeligneTheory.locOf x) V.par := funext fun s =>
    ((WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 x n V _ s (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std _).2).symm
  have has (a : ℕ) : Factor.HasExponent x.q (WeilDeligneTheory.WeilDeligneRep₂.eps x V (WeilDeligneTheory.psi x)) (a + n * WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x)) ↔
      (V.par.map fun b => (A b.1 * Q ^ (WeilDeligneTheory.locOf x).dim b.1)⁻¹).prod = (x.q : ℂ) ^ a := by
    obtain ⟨z, e⟩ := step V.par
    rw [Factor.HasExponent, same, e, WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.dim, zpow_add₀ q0, zpow_natCast, mul_comm (n : ℤ), zpow_mul, zpow_natCast, ← hQ,
      mul_right_inj' z, mul_left_inj' (pow_ne_zero _ Q0)]
    exact and_iff_right z
  refine ⟨fun h => ?_, fun h => Factor.isArtinExponent V TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds ((has a).2 h)⟩
  obtain ⟨N, l⟩ := h.1
  obtain ⟨b, e, k⟩ := Factor.exponent_at V TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds l
  obtain rfl : a = b := Nat.cast_injective (R := ℂ) ((h.2 N l).trans e.symm)
  exact (has a).1 k

theorem l_exponent : LExponent where
  one x n V := by
    obtain ⟨N, l⟩ := Factor.exists_isLevel V
    obtain ⟨b, e, k⟩ := Factor.exponent_at V TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds l
    exact ⟨b, Factor.isArtinExponent V TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds k, fun a h => Nat.cast_injective (R := ℂ) ((h.2 N l).trans e.symm)⟩
  shift x n m a y V U e h := by
    obtain ⟨K, hK⟩ := exponent_iff x
    rw [hK] at h ⊢
    rw [e, ← h]
    exact congrArg Multiset.prod (Multiset.map_map _ _ _)
  sum x I _ n m d a V U e h := by
    obtain ⟨K, hK⟩ := exponent_iff x
    simp only [hK] at h ⊢
    rw [e, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    refine (congrArg Multiset.prod (map_sum (Multiset.mapAddMonoidHom _) _ _)).trans ((Multiset.prod_sum _ _).trans (Finset.prod_congr rfl fun i _ => ?_))
    rw [map_nsmul, Multiset.prod_nsmul, mul_comm, pow_mul, ← h i]
    rfl

end AbelianMotives.ClassicalResults₂.WeightOneSystems
