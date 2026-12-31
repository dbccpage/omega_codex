import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.InductionCases
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.ProductFormula
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace RayClassLocalComponents
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
variable {L : Fld} [NumberField L] [IsCMField L] {A : Type} [CommRing A]
def localComponentHom (η : LocalGlobalTorsion.RC L A) (w : Pl L) : (Fv L w)ˣ →* Aˣ := η.η.comp ((MonoidHom.snd _ _).comp (AutomorphicRepresentationsGL.jIH w))
theorem loc_eq (η : LocalGlobalTorsion.RC L A) (w : Pl L) (y : (Fv L w)ˣ) : η.loc w (y : Fv L w) = localComponentHom η w y := by
  unfold LocalGlobalTorsion.RC.loc localComponentHom
  rw [dif_neg y.ne_zero]
  simp [AutomorphicRepresentationsGL.jIH]
theorem val_ord (w : Pl L) (x : (Fv L w)ˣ) :
    Valued.v (x : Fv L w) = WithZero.exp (Multiplicative.toAdd (AdelicOrderCharacter.unitsValuationHom w x)) := by
  have : ((AdelicOrderCharacter.unitsValuationHom w x : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = Valued.v (x : Fv L w) := by
    simp [AdelicOrderCharacter.unitsValuationHom]
  rw [← this]; rfl
theorem val_unit (w : Pl L) (x : (Fv L w)ˣ) :
    Valued.v ((x * SymplecticTransfer.unif w ^ Multiplicative.toAdd (AdelicOrderCharacter.unitsValuationHom w x) : (Fv L w)ˣ) : Fv L w) = 1 := by
  rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, QuaternionJacquetLanglands.CMQuadraticNormCharacter.val_unif, val_ord, ← WithZero.exp_zsmul,
    ← WithZero.exp_add]
  simp
theorem unr_pow {l : ℕ} [Fact l.Prime] (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ) (w : Pl L)
    (hun : ∀ y : Fv L w, Valued.v y = 1 → ψ (η.loc w y) = 1) (x : (Fv L w)ˣ) :
    ψ (localComponentHom η w x) = ψ (localComponentHom η w (SymplecticTransfer.unif w)) ^ (-(Multiplicative.toAdd (AdelicOrderCharacter.unitsValuationHom w x))) := by
  have hx : x = (x * SymplecticTransfer.unif w ^ Multiplicative.toAdd (AdelicOrderCharacter.unitsValuationHom w x)) *
      SymplecticTransfer.unif w ^ (-(Multiplicative.toAdd (AdelicOrderCharacter.unitsValuationHom w x))) := by
    rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  conv_lhs => rw [hx]
  rw [map_mul, map_mul, map_zpow, map_zpow, ← loc_eq, hun _ (val_unit w x), one_mul]
end RayClassLocalComponents
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace UnramifiedDeterminantCharacter
open AdelicOrderCharacter NormCharacterStatements
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem finite_mulSupport_zpow_exponent (c : Pl F → (Ol p)ˣ) (S : Finset (Pl F)) (n : ℕ) (g : GLa F n) :
    (Function.mulSupport fun w => c w ^ expo S 1 n w g).Finite :=
  (finite_detValuation_ne_one n g).subset fun w hw h => hw (by simp [expo, h])
def nuC (c : Pl F → (Ol p)ˣ) (n : ℕ) (S : Finset (Pl F)) : GLa F n →* (Ol p)ˣ where
  toFun g := ∏ᶠ w, c w ^ expo S 1 n w g
  map_one' := by simp [expo]
  map_mul' g h := by
    rw [← finprod_mul_distrib (finite_mulSupport_zpow_exponent c S n g) (finite_mulSupport_zpow_exponent c S n h)]
    exact finprod_congr fun w => by rw [exponent_mul_eq_add, zpow_add]
theorem unramifiedDetCharacter_eq_one_of_forall (c : Pl F → (Ol p)ˣ) {n : ℕ} {S : Finset (Pl F)} {g : GLa F n} (h : ∀ w ∉ S, dW n w g = 1) :
    nuC c n S g = 1 := by
  show ∏ᶠ w, c w ^ expo S 1 n w g = 1
  exact finprod_eq_one_of_forall_eq_one fun w => by
    unfold expo; split_ifs with hw
    · simp
    · simp [h w hw]
theorem unramifiedDetCharacter_eq_one_of_mem_level (c : Pl F → (Ol p)ˣ) {n : ℕ} {S : Finset (Pl F)} (u : GLa F n) (hu : u ∈ (hyperspecialAwayLevel p n S).K) :
    nuC c n S u = 1 := by
  apply unramifiedDetCharacter_eq_one_of_forall
  intro w hw
  unfold hyperspecialAwayLevel ArithmeticGroupCohomology.Level.triv ArithmeticGroupCohomology.prodGL at hu
  have := (Subgroup.mem_iInf.1 hu) w
  simp only [Subgroup.mem_comap, if_neg hw] at this
  simp only [dW, MonoidHom.comp_apply]; exact LocalDeterminantOrder.unitsValuationHom_det_eq_one this
theorem nuC_integralGLSubgroup (c : Pl F → (Ol p)ˣ) {n : ℕ} {S : Finset (Pl F)} (w : Pl F) (h : GL (Fin n) (Fv F w))
    (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) : nuC c n S (localToAdelicGL w h) = 1 :=
  unramifiedDetCharacter_eq_one_of_forall c fun w' _ => LocalDeterminantOrder.dW_locGL_of_mem_integralGL hh w'
theorem unramifiedDetCharacter_minusculeDiagonal (c : Pl F → (Ol p)ˣ) {n : ℕ} {S : Finset (Pl F)} (x : IxG n S) :
    nuC c n S (localToAdelicGL x.1.1 (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹)) =
      c x.1.1 ^ (-(if x.2.2 then ((x.2.1 : ℕ) : ℤ) else -((x.2.1 : ℕ) : ℤ))) := by
  obtain ⟨⟨w, hwS, -⟩, i, b⟩ := x
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.2
  show ∏ᶠ w', c w' ^ expo S 1 n w' _ = _
  rw [finprod_eq_single _ w (fun w' hne => by
    unfold expo; split_ifs <;> simp [LocalDeterminantOrder.dW_locGL_of_ne hne])]
  cases b
  · simp only [Bool.false_eq_true, if_false, map_inv, expo, if_neg hwS, LocalDeterminantOrder.dW_locGL_tk hi]
    congr 1; simp
  · simp only [if_true, expo, if_neg hwS, LocalDeterminantOrder.dW_locGL_tk hi]
    congr 1; simp
theorem unramifiedDetCharacter_rational (c : Pl F → (Ol p)ˣ) {n : ℕ} {S : Finset (Pl F)} (γ : GLq F n) : nuC c n S (rationalToAdelicGL₅ F n γ) =
    ∏ᶠ w, c w ^ (if w ∈ S then 0 else valuationExponent w (Matrix.GeneralLinearGroup.det γ)) := by
  show ∏ᶠ w, c w ^ expo S 1 n w (rationalToAdelicGL₅ F n γ) = _
  refine finprod_congr fun w => ?_
  unfold expo valuationExponent; split_ifs
  · rfl
  · simp only [dW, MonoidHom.comp_apply, NormCharacterRational.det_rat, one_mul]
end UnramifiedDeterminantCharacter
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace RayClassProductFormula
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
variable {L : Fld} [NumberField L]
def evU (w : Pl L) : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ →* (Fv L w)ˣ := Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom
theorem eval_localIdele_self (w : Pl L) (X : (Fv L w)ˣ) : evU w (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w X).2 = X := by
  apply Units.ext
  show AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd w 1 X.val) = X.val
  exact AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem eval_localIdele_of_ne {w w' : Pl L} (h : w' ≠ w) (X : (Fv L w)ˣ) : evU w' (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w X).2 = 1 := by
  apply Units.ext
  show AutomorphicRepresentationsGL.ev w' (AutomorphicRepresentationsGL.upd w 1 X.val) = 1
  rw [AutomorphicRepresentationsGL.ev_update_ne h, map_one]
theorem eval_principalIdele (w : Pl L) (x : Lˣ) : evU w (AutomorphicRepresentationsGL.principalIdele₂ L x).2 = Units.map (algebraMap L (Fv L w)).toMonoidHom x := by
  apply Units.ext; rfl
theorem eval_prod_localIdele (T2 : Finset (Pl L)) (X : ∀ w : Pl L, (Fv L w)ˣ) (w : Pl L) :
    evU w (∏ v ∈ T2, (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (X v)).2) = if w ∈ T2 then X w else 1 := by
  rw [map_prod]
  split_ifs with h
  · rw [Finset.prod_eq_single_of_mem w h (fun b _ hb => eval_localIdele_of_ne (Ne.symm hb) _), eval_localIdele_self]
  · exact Finset.prod_eq_one fun b hb => eval_localIdele_of_ne (fun e => h (by rw [e]; exact hb)) _
theorem rcProd_of (hK : RayClassStatements.KerNbhd) : RayClassStatements.RcProd := by
  intro L _ _ A _ η hA x
  obtain ⟨T, hT⟩ := hK L η.η.ker η.op
  let X : ∀ w : Pl L, (Fv L w)ˣ := fun w => Units.map (algebraMap L (Fv L w)).toMonoidHom x
  have hfin := AdelicOrderCharacter.fin_unit (AutomorphicRepresentationsGL.principalIdele₂ L x).2
  let T2 := T ∪ hfin.toFinset
  have hloc : ∀ w, η.loc w (algebraMap L (Fv L w) (x : L)) = η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (X w)).2 :=
    fun w => RayClassLocalComponents.loc_eq η w (X w)
  have hev : ∀ (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ) (w : Pl L), AutomorphicRepresentationsGL.ev w z.val = (evU w z : Fv L w) := fun _ _ => rfl
  have hv : ∀ w ∉ T2, Valued.v ((X w : Fv L w)) = 1 := by
    intro w hw
    have h1 : w ∉ hfin.toFinset := fun h => hw (Finset.mem_union_right _ h)
    rw [Set.Finite.mem_toFinset] at h1
    have h2 : Valued.v (AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.principalIdele₂ L x).2.val) = 1 := by simpa using h1
    rwa [hev, eval_principalIdele] at h2
  have hoff : ∀ w ∉ T2, η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (X w)).2 = 1 := by
    intro w hw
    apply hT
    · intro w' hw'
      have hne : w' ≠ w := fun e => hw (e ▸ Finset.mem_union_left _ hw')
      rw [hev, eval_localIdele_of_ne hne]; rfl
    · intro w' hw'
      by_cases e : w' = w
      · subst e; rw [hev, eval_localIdele_self]; exact hv w' hw
      · rw [hev, eval_localIdele_of_ne e]; simp
  have hsupp : Function.mulSupport (fun w => η.loc w (algebraMap L (Fv L w) (x : L))) ⊆ T2 := by
    intro w hw
    by_contra h
    exact hw (by simp only; rw [hloc]; exact hoff w h)
  refine ⟨T2.finite_toSet.subset hsupp, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
  simp_rw [hloc]
  rw [← map_prod]
  have hz : η.η ((∏ v ∈ T2, (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (X v)).2)⁻¹ * (AutomorphicRepresentationsGL.principalIdele₂ L x).2) = 1 := by
    apply hT
    · intro w hw
      rw [hev, map_mul, map_inv, eval_principalIdele, eval_prod_localIdele, if_pos (Finset.mem_union_left _ hw)]
      simp [X]
    · intro w hw
      rw [hev, map_mul, map_inv, eval_principalIdele, eval_prod_localIdele]
      split_ifs with h
      · simp [X]
      · simp only [inv_one, one_mul]; exact hv w h
  have e1 := η.triv x
  have e2 : (AutomorphicRepresentationsGL.principalIdele₂ L x).2 = (∏ v ∈ T2, (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (X v)).2) *
      ((∏ v ∈ T2, (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (X v)).2)⁻¹ * (AutomorphicRepresentationsGL.principalIdele₂ L x).2) := by group
  rw [e2, map_mul, hz, mul_one] at e1
  exact e1
end RayClassProductFormula
end WeightedShifting
end
end
section
open scoped NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace MonicAnnihilatingPolynomial
variable [Rank]
theorem monic_A (p k : ℕ) [Fact p.Prime] :
    (∑ i ∈ Finset.range (p ^ k), Polynomial.X ^ i : Polynomial (Ol p)).Monic :=
  Polynomial.monic_geom_sum_X (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
theorem coefficientsContinuousFreeFinite_holds₂ : LiftingSubstatements.CoefficientsContinuousFreeFinite := by
  intro E _ _ p _ S₀ J k r₀ w₀ lam X lam' ρ hw₀ hfsp hlam hrep
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨r₁, hr₁⟩ := hfsp.deep
    refine ⟨r₁, fun γ hγ v => ⟨0, ?_⟩⟩
    obtain ⟨h, hl⟩ := hr₁ _ (hγ w₀ hw₀)
    have h1 : lam' γ = 1 := (hlam γ h).trans hl
    rw [hrep γ v, h1]
    simp
  · exact Module.Free.of_basis (AdjoinRoot.powerBasis' (monic_A p k)).basis
  · exact Module.Finite.of_basis (AdjoinRoot.powerBasis' (monic_A p k)).basis
end MonicAnnihilatingPolynomial
end AutomorphicCohomology
end
end
