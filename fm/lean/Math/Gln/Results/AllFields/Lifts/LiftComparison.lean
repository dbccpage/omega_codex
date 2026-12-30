import Gln.Results.AllFields.Lifts.Defs
import Gln.Results.AllFields.Lifts.ArchimedeanWeilGroups
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.Lifting
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model ArchimedeanWeilGroup.WeilGroupStructure Weil
open ArchimedeanLanglandsParameter (W)
open LocalLanglandsTheory (characterOnComplexUnits characterOnNontrivialCoset)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Fam)

variable {n m : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ}

theorem join {a b c : LocalCorrespondence.Mat m} {X Y : GL (Fin m) ℂ} (h : a * X.val = X.val * c) (h' : b * Y.val = Y.val * c) : b * (Y * X⁻¹).val = (Y * X⁻¹).val * a := by
  rw [Units.val_mul, ← mul_assoc, h', mul_assoc, mul_assoc, (Units.eq_mul_inv_iff_mul_eq X).2 h, mul_assoc, Units.inv_mul_cancel_left]

theorem exp_conj (X : GL (Fin m) ℂ) (N : LocalCorrespondence.Mat m) (c : ℂ) : NormedSpace.exp (c • (X.val * N * X⁻¹.val)) = X.val * NormedSpace.exp (c • N) * X⁻¹.val := by
  rw [← Matrix.exp_units_conj, mul_smul_comm, smul_mul_assoc]

theorem finite {x : LocalCorrespondence.LF} (M : LocalCorrespondence.LocalFieldModel x) {y : WeilDeligneTheory.Pt} (h : M.pt = y) {V : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD x m} {φ φ' : WeilDeligneTheory.Par y} (a : h ▸ M.par V = φ) (b : h ▸ M.par U = φ')
    (c : ∀ V : FunctorialOperations.ComplexWeilDeligne y n, V.IsFrobeniusSemisimple ∧ V.par = φ → ∃ T, FunctorialOperations.IsWeilDeligneComposite r V T ∧ T.IsFrobeniusSemisimple ∧ T.par = φ') :
    ∃ X : GL (Fin m) ℂ, (∀ w g, g.val = V.ρ w → U.ρ w * X.val = X.val * (r g).val) ∧
      ∀ (c : ℂ) g, g.val = NormedSpace.exp (c • V.N) → NormedSpace.exp (c • U.N) * X.val = X.val * (r g).val := by
  subst h
  obtain ⟨T, t, f, p⟩ := c (M.fl V) ⟨WeilDeligneDictionary.WeilDeligneTransport.fl_isFSS M V, a⟩
  obtain ⟨X, i, j⟩ := (WeilDeligneTheory.P.parFacts.inj M.pt m T (M.fl U)).2 f (WeilDeligneDictionary.WeilDeligneTransport.fl_isFSS M U) (p.trans b.symm)
  refine ⟨X, fun w g e => ?_, fun c g e => ?_⟩
  · rw [t.1 (M.θ w) g (e.trans (WeilDeligneDictionary.WeilDeligneTransport.flat_rho_weilIso M V w).symm), j, WeilDeligneDictionary.WeilDeligneTransport.flat_rho_weilIso]
  · rw [t.2 c g e, show U.N = X.val * T.N * X⁻¹.val from (Units.eq_mul_inv_iff_mul_eq X).2 i.symm, exp_conj, Units.inv_mul_cancel_right]

variable {k : Fld} [NumberField k] {A Y : Isob k} {F : Type} [Field F]

theorem complex (y : FunctorialOperations.IsLift r A Y) (t : k →+* ℂ) (l : ℂˣ →* GL (Fin n) ℂ) (h : ∀ u, (l u).val.trace = characterOnComplexUnits A t u) (u) : (r (l u)).val.trace = characterOnComplexUnits Y t u := by
  have c := y.complex (.mk t)
  obtain e | e := InfinitePlace.embedding_mk_eq t <;> simp only [FunctorialOperations.IsLocalReciprocityComplex, e] at c
  · exact c l h u
  · have := c (l.comp (starMulAut (R := ℂˣ)).toMonoidHom) (fun u => (h (star u)).trans ((trace_conjugate_star A t _).symm.trans (congrArg _ (star_star u)))) (star u)
    rw [trace_conjugate_star] at this
    exact (congrArg (fun u => (r (l u)).val.trace) (star_star u)).symm.trans this

theorem character (y : FunctorialOperations.IsLift r A Y) {τ : F →+* ℂ} {t : k →+* ℂ} (re : ArchimedeanWeilGroup.IsRealEmbedding τ → ArchimedeanWeilGroup.IsRealEmbedding t) {L : W τ →* GL (Fin n) ℂ} (h : HasCharacter L A t) : HasCharacter (r.comp L) Y t := by
  refine ⟨fun w u e => ?_, fun w u e => ?_⟩
  · obtain rfl : w = toW τ u := Subtype.ext e
    exact complex y t (L.comp (toW τ)) (fun u => h.1 _ u rfl) u
  have p := real e
  let j : W τ := ⟨_, j_mem τ p⟩
  have c := y.real ⟨.mk t, InfinitePlace.isReal_mk_iff.2 (re p)⟩ (L.comp (toW τ)) (L j)
  simp only [FunctorialOperations.IsLocalReciprocityReal, FunctorialOperations.IsLocalReciprocityComplex, InfinitePlace.embedding_mk_eq_of_isReal (re p), MonoidHom.comp_apply, ← map_mul] at c
  obtain rfl : w = j * toW τ u := Subtype.ext e
  refine (c ⟨fun u => h.1 _ u rfl, congrArg L (Subtype.ext j_sq), fun u u' e => congrArg L (Subtype.ext ?_), fun u => h.2 _ u rfl⟩).2.2.2 u
  obtain rfl : u' = star u := Units.ext e
  exact j_mul u

variable [NumberField F] {σ : k ≃+* F} {ψ : Fam F n} {χ χ' : Fam F m}

theorem equiv {τ : F →+* ℂ} {a b : Representation ℂ (W τ) (Fin m → ℂ)} (X : GL (Fin m) ℂ) (h : ∀ w, (mat b w).val * X.val = X.val * (mat a w).val) : Nonempty (a.Equiv b) :=
  ⟨.mk (LinearEquiv.ofLinearMap X.val.mulVecLin X⁻¹.val.mulVecLin (by rw [← mulVecLin_mul, Units.mul_inv, mulVecLin_one]) (by rw [← mulVecLin_mul, Units.inv_mul, mulVecLin_one]))
    fun w => by rw [LinearEquiv.toLinearMap_ofLinearMap, ← mat_lin, ← mat_lin, ← mulVecLin_mul, ← mulVecLin_mul, h]⟩

theorem iso (a : IsLift r ψ χ) (b : IsLift r ψ χ') : χ.Iso χ' := by
  refine ⟨fun v => ?_, fun τ => ?_⟩
  · obtain ⟨X, p, q⟩ := a.fin v
    obtain ⟨X', p', q'⟩ := b.fin v
    refine ⟨X' * X⁻¹, (Units.eq_mul_inv_iff_mul_eq _).1 (FunctorialOperations.Local.eq_of_exp fun c => ?_), fun w => join (p w ((ψ.fin v).ρ.toHomUnits w) rfl) (p' w _ rfl)⟩
    rw [exp_conj]
    exact (Units.eq_mul_inv_iff_mul_eq _).2 (join (q c (Matrix.isUnit_exp _).unit rfl) (q' c _ rfl))
  · obtain ⟨X, p⟩ := a.inf τ
    obtain ⟨X', p'⟩ := b.inf τ
    exact equiv (X' * X⁻¹) fun w => join ((intertwine_iff ..).1 (p w _ (mat_lin _ w))) ((intertwine_iff ..).1 (p' w _ (mat_lin _ w)))

theorem lift (h : Has σ ψ A) (alg : FunctorialOperations.IsAlgebraic r) : IsLift r ψ χ ↔ ∃ Y, Has σ χ Y ∧ FunctorialOperations.IsLift r A Y := by
  obtain ⟨a, ε, rec, L⟩ := MainClauses.ArithmeticGeometry.models.2.1.2.2.1
  have f : Forms rec σ := s_forms inputs a ε rec L k F σ
  have E := inputs.transfers.2.1
  obtain ⟨ex, -, -, ⟨Z, z, -⟩, rk⟩ := exactLifts.2.2.2.2.2.1 k n m r A alg (f.unique n ψ A h).1
  have go {χ : Fam F m} {Y} (p : Has σ χ Y) (y : FunctorialOperations.IsLift r A Y) : IsLift r ψ χ := by
    refine ⟨fun v => ?_, fun τ => ?_⟩
    · obtain ⟨M, e, x⟩ := (f.places v).2.2
      exact finite M e (h.1 v M e x) (p.1 v M e x) fun V q => ((ex _).2 V q).exists.imp fun T t => ⟨t, y.fin _ V T q t⟩
    · obtain ⟨s, c⟩ := has E h τ
      obtain ⟨X, x⟩ := conjugate E p ((FunctorialOperations.Local.semisimple_iff (r.comp _)).2 (FunctorialOperations.st_alg.semisimple _ n m r _ alg ((FunctorialOperations.Local.semisimple_iff _).1 s)))
        (character y (ComplexEmbedding.isReal_comp_iff (f := σ)).2 c)
      exact ⟨X, fun w g e => eq_mat _ e ▸ x w⟩
  refine ⟨fun l => ⟨Z, ?_, z⟩, fun ⟨_, p, y⟩ => go p y⟩
  obtain ⟨χ₀, p⟩ : ∃ χ₀ : Fam F m, Has σ χ₀ Z := ((rk Z).2 z).1 ▸ f.exist Z
  exact ((f.unique m χ₀ Z p).2.1 χ).2 (iso (go p z) l)

end SectionsAndComplements.Close.FunctorialLifts.Lifting
