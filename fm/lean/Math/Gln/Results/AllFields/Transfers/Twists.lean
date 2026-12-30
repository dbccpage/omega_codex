import Gln.Results.AllFields.LHomomorphisms.HeckeCharacters
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.HeckeCentralCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts LiftsAlongModels Weil Twist
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob twI)

namespace Twist
variable {n m : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {d : ℤ}

theorem tr_abs {x : LocalCorrespondence.LF} (M : LocalCorrespondence.LocalFieldModel x) {y : WeilDeligneTheory.Pt} (h : M.pt = y) {V : LocalCorrespondence.WD x 1} {z : ℂ} (e : h ▸ M.par V = LocalLanglandsTheory.finiteParameter y (LocalLanglandsTheory.isobaricOfHecke (.abs y.k z))) : V.tr = LocalCorrespondence.LF.nrm z := by
  subst h
  funext w
  have := (congrFun (WeilDeligneTheory.P.character_par (M.fl V)) _).trans ((dite_eq_left (M.θ w).2).trans (congrArg V.tr (M.θ.symm_apply_apply w)))
  rw [← this, show (M.fl V).par = _ from e, Param.Chars.par_hecke LocalLanglandsTheory.compatibilityPrerequisites_holds, WeilDeligneTheory.parameterCharacter_eq_invariant WeilDeligneTheory.weil, AutomorphicRepresentationsGL.Z_parQ LocalCoefficients.wlf _ (AutomorphicRepresentationsGL.Hecke.loc_cont _ _), AutomorphicRepresentationsGL.Hecke.loc_apply]
  show (AutomorphicRepresentationsGL.abI _ : ℂ) ^ z = _
  rw [AutomorphicRepresentationsGL.La.abs_W LocalCoefficients.wlf.rc, M.deg, M.q, LocalCorrespondence.LF.nrm, ← Real.rpow_intCast, ← ofReal_intCast, ← ofReal_natCast, cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]

theorem step (D : FunctorialOperations.HasDegree r d) {c : ℂ} (ne : c ≠ 0) {g g' Y : GL (Fin n) ℂ} {X Z : GL (Fin m) ℂ} {a a' : LocalCorrespondence.Mat m} (p : a * X.val = X.val * (r g).val)
    (q : g'.val * Y.val = c • (Y.val * g.val)) : a' * Z.val = Z.val * (r g').val ↔ a' * (Z * (r Y * X⁻¹)).val = c ^ d • ((Z * (r Y * X⁻¹)).val * a) := by
  have e : (r (g' * Y * (Y * g)⁻¹)).val = c ^ d • 1 := D c _ ne (by rw [Units.val_mul, Units.val_mul, q, smul_mul_assoc, ← Units.val_mul, Units.mul_inv])
  rw [map_mul, map_inv, Units.val_mul, Units.mul_inv_eq_iff_eq_mul, map_mul, map_mul, smul_one_mul, Units.val_mul, Units.val_mul] at e
  rw [← (r Y * X⁻¹).mul_left_inj, Units.val_mul Z, Units.val_mul, mul_assoc Z.val, mul_assoc Z.val, mul_assoc (r Y).val, ← swap p, ← mul_assoc (r g').val, e,
    smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc]

variable {F : Type} [Field F] [NumberField F] {η : Fam F 1} {ψ ψ' : Fam F n} {χ χ' : Fam F m}

theorem lift (D : FunctorialOperations.HasDegree r d) (l : IsLift r ψ χ) (t : IsTwisted ![η] 1 ψ ψ') : IsLift r ψ' χ' ↔ IsTwisted ![η] ![d] χ χ' := by
  have unit {P : GL (Fin n) ℂ → Prop} (u : GL (Fin n) ℂ) : (∀ g, g.val = u.val → P g) ↔ P u := by simp only [Units.val_inj, forall_eq]
  rw [twisted_one] at t
  simp only [twisted_iff, Fin.prod_univ_one, cons_val_zero]
  refine .trans ⟨fun h => And.intro h.1 h.2, fun h => ⟨h.1, h.2⟩⟩ (and_congr (forall_congr' fun v => ?_) (forall_congr' fun τ => ?_))
  · obtain ⟨X, p, p'⟩ := l.fin v
    obtain ⟨Y, q', q⟩ := t.1 v
    refine (Equiv.mulRight (r Y * X⁻¹)).exists_congr fun Z => and_comm.trans (and_congr (.trans (forall_congr' fun c => ?_) ⟨FinitePlaceParameters.of_exp, FinitePlaceParameters.exp_comm⟩) (forall_congr' fun w => ?_))
    · have := step (Z := Z) (a' := NormedSpace.exp (c • (χ'.fin v).N)) (g' := (isUnit_exp _).unit) D one_ne_zero (p' c (isUnit_exp _).unit rfl) ((FinitePlaceParameters.exp_comm q' c).trans (one_smul ℂ _).symm)
      rw [_root_.one_zpow, one_smul] at this
      exact (unit (isUnit_exp _).unit).trans this
    · exact (unit ((ψ'.fin v).ρ.toHomUnits w)).trans (step D (one_ne ((η.fin v).ρ.toHomUnits w)) (p w ((ψ.fin v).ρ.toHomUnits w) rfl) (q w))
  · obtain ⟨X, p⟩ := l.inf τ
    obtain ⟨Y, q⟩ := t.2 τ
    refine (Equiv.mulRight (r Y * X⁻¹)).exists_congr fun Z => forall_congr' fun w => ?_
    exact .trans ⟨fun h => (intertwine_iff ..).1 (h _ (mat_lin _ w)), fun h g e => eq_mat _ e ▸ (intertwine_iff ..).2 h⟩
      (step D ((det_eq _ w).trans_ne (one_ne _)) ((intertwine_iff ..).1 (p w _ (mat_lin _ w))) (q w))
end Twist

theorem a_twists : A_twists := by
  intro x ε rec H F _ _
  obtain ⟨k, _, ⟨σ⟩⟩ := LiftsAlongModels.exists_model F
  refine ⟨fun ι _ η d n ψ I J => ?_, fun η _ => tensor η, fun z => ?_, fun _ _ _ _ _ _ _ _ _ _ => lift⟩
  · choose ξ p using fun i => exists_hecke σ H (I i)
    obtain ⟨A, h, -⟩ := has_of H σ J
    obtain ⟨ζ, e⟩ := exists_prod ξ d
    have M := Twist.has_iff H h p e
    exact ⟨one_of_has H ((LawsOfLifts.Tw.rank_tw ζ A).trans (has_rank H h)) M, fun χ t => isobaric_univ H ((M χ).1 t)⟩
  obtain ⟨η, p⟩ := exists_has H σ (rank_one1 (.abs k z))
  refine ⟨η, (isobaric_one H p _).2 ?_, fun v => ?_, fun y n ψ χ e J => ?_⟩
  · have := Transfer.Global.unit_power (k := k) (-z.im)
    rwa [LocalLanglandsTheory.isobaricOfHecke, ← LFunctionPoles.power_eq, Multiset.map_singleton, normPower, LFunctionPoles.twist_twist, show z + (-z.re : ℝ) = -((-z.im : ℝ) * I) from Complex.ext (by simp) (by simp)]
  · obtain ⟨M, e, c⟩ := ((forms H σ).places v).2.2
    exact tr_abs M e (p.1 v M e c)
  · obtain ⟨A, h, -⟩ := has_of H σ J
    subst e
    exact (one_iff H h p χ).trans (twist_iff h y χ).symm

end SectionsAndComplements.Close.Gq
