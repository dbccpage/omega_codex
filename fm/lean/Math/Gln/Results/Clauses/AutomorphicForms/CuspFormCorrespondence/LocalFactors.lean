import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Steps
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GlobalFactors

set_option autoImplicit false

open NumberField Filter Complex
open scoped Classical ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Dict
open WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (cf)
open GeneralLinearForms.MainStatements₂ (CuspidalRep Isobaric Foundations)

variable {k : Fld} [NumberField k]

theorem coefficients_eq {π : CuspidalRep k} {v : RamanujanSelberg.Pl k} (c : π.Component v) {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin π.n) v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ⟨c.V, c.σ⟩ ρ) :
    WeightedShifting.coeffs (F := v.adicCompletion k) (n := π.n) ρ.π = c.coefficients := by
  obtain ⟨e, he⟩ : ∃ e : c.V ≃ₗ[ℂ] ρ.Y, ∀ g y, e (c.σ g y) = ρ.π g (e y) := h
  have st (l : Module.Dual ℂ ρ.Y) : {g | ρ.π.dual g l = l} = {g | c.σ.dual g (l.comp e.toLinearMap) = l.comp e.toLinearMap} :=
    Set.ext fun g => ⟨fun a => LinearMap.ext fun y => (congrArg l (he g⁻¹ y)).trans (LinearMap.congr_fun a (e y)), fun a => LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := e.surjective y
      exact (congrArg l (he g⁻¹ y)).symm.trans (LinearMap.congr_fun a y)⟩
  refine Set.ext fun f => ⟨fun ⟨x, l, s, eq⟩ => ?_, fun ⟨x, l, s, eq⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    exact ⟨x, l.comp e.toLinearMap, (congrArg IsOpen (st l)).mp s, eq.trans (funext fun g => (congrArg l (he g x)).symm)⟩
  · obtain ⟨l, rfl⟩ : ∃ m : Module.Dual ℂ ρ.Y, l = m.comp e.toLinearMap :=
      ⟨l.comp e.symm.toLinearMap, LinearMap.ext fun y => congrArg l (e.symm_apply_apply y).symm⟩
    exact ⟨e x, l, (congrArg IsOpen (st l)).mpr s, eq.trans (funext fun g => congrArg l (he g x))⟩

theorem eval_eulP (β : Multiset ℂ) (X : ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ β).eval X = GeneralLinearForms.SatakeSystemBackground.eulerFactorPolynomial β X := by
  rw [AutomorphicTensorProduct.eulerPolynomial₂, Polynomial.eval_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => by simp)

theorem factors (I : AutomorphicTensorProduct.In) (O : Foundations k) (C : Characters k) (Z : St_zeta) (G : GodementJacquetRec) (π : CuspidalRep k) (σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n))
    (h : Same {π} {cf σ π.pos}) : Factors {π} {cf σ π.pos} := fun v s => by
  have inv := O.invariants π
  obtain ⟨c⟩ := (inv.component v).1
  have e := coefficients_eq c (component I O h v c)
  have gj := Z k C v π.n (σ.loc v) (π.roots v) (π.conductor v) (π.rootNumber v) (by rw [e]; exact (inv.factor v c _).1.2 rfl)
    (by rw [e]; exact (inv.factor v c _).2.2 rfl) (by rw [e]; exact (inv.epsilon v c _ _).2 ⟨rfl, rfl⟩)
  obtain ⟨good, gen, ψ, -⟩ := I.glob k π.n σ v π.pos
  obtain ⟨a, b, d⟩ := (G (ptV k v) π.n (σ.loc v) _ π.pos good ψ gen).2 _ _ _ gj s
  have r : finiteParameter (ptV k v) {cf σ π.pos} = AutomorphicRepresentationsGL.rec' (ptV k v) _ (σ.loc v) := Multiset.singleton_bind ..
  have r1 : Isobaric.roots {π} v = π.roots v := Multiset.singleton_bind ..
  have r2 : Isobaric.rootNumber {π} v = π.rootNumber v := by simp [Isobaric.rootNumber]
  have r3 : Isobaric.conductor {π} v = π.conductor v := by simp [Isobaric.conductor]
  have r4 : Isobaric.rank {π} = π.n := by simp [Isobaric.rank]
  rw [r1, r2, r3, r4, ← zpow_natCast (RamanujanSelberg.q v)]
  exact ⟨⟨(congrArg (fun φ => SymmetricPowerDeduction.Loc.ParameterLFactorInv φ s) r).trans (a.symm.trans (eval_eulP ..)),
    (congrArg (fun φ => SymmetricPowerDeduction.Loc.ParameterLFactorInv (SymmetricPowerDeduction.Loc.dualP φ) s) r).trans (b.symm.trans (eval_eulP ..))⟩, (congrArg (fun φ => epsPsi _ _ φ s) r).trans d.symm⟩

theorem glue (I : AutomorphicTensorProduct.In) (E : Edition) (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) (J : Grand) (H : GrandRiemannWithPoles) (R : RootNumber) (G : GodementJacquetRec)
    (T : ∀ (k : Fld) [NumberField k] (A : AutomorphicTensorProduct.Isob k), AutomorphicTensorProduct.Unit A → TemperedFin A ∧ TemperedInf A) (W : St_vector) (C : St_characters) (Z : St_zeta)
    (a : St_products) (b : St_lifts) (c : St_baseChange) (d : St_induction) : AutomorphicFormDictionary := ⟨J.1, fun k _ =>
  have O := E k
  have F := factors I O.foundations (C k) Z G
  ⟨⟨O.foundations, O.functoriality.1, O.extension.1⟩, bijection I O.foundations (W k), members I O.foundations, cuspidal I O.foundations (W k) O.ramanujan.1 (T k),
    isobaric I O (C k) art J.2.2.2.1 H R F, C k, a E k, b E k, c E k, d E k, primes I O (C k) art J.2.2.2.1 H R F (W k)⟩⟩

end MainClauses.ArithmeticGeometry.Dict
