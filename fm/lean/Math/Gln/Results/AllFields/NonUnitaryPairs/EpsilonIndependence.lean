import Gln.Results.Clauses.LFunctions.Growth.IsobaricSums
import Gln.Results.Clauses.NumberFields.ReciprocityModels.CuspForms
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RootNumbers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.NonUnitaryPairs
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)
open CompletedLFunctionTheory (InfinitePlaceLFactor eW eF eI eG HasCharacterIndependentEpsilon)

variable {k : Fld} [NumberField k] {A B : Isob k} {x : ℝ}

theorem prod_bind_add {α β : Type} (A B : Multiset α) (f : α → Multiset β) (g : β → ℂ) :
    (((A + B).bind f).map g).prod = ((A.bind f).map g).prod * ((B.bind f).map g).prod := by
  rw [Multiset.add_bind, Multiset.map_add, Multiset.prod_add]

theorem lFactor_family_zero (w s) : InfinitePlaceLFactor (family (0 : Isob k)) w s = 1 := by
  unfold InfinitePlaceLFactor
  split_ifs <;> rfl

theorem lFactor_family_add (A B : Isob k) (w s) : InfinitePlaceLFactor (family (A + B)) w s = InfinitePlaceLFactor (family A) w s * InfinitePlaceLFactor (family B) w s := by
  unfold InfinitePlaceLFactor
  split_ifs <;> exact prod_bind_add A B _ _

theorem eW_family_zero_eq_one (c w s) : eW c (family (0 : Isob k)) w s = 1 := by
  unfold eW
  split_ifs <;> rfl

theorem epsilonFactor_family_add (A B : Isob k) (c w s) : eW c (family (A + B)) w s = eW c (family A) w s * eW c (family B) w s := by
  unfold eW
  split_ifs <;> exact prod_bind_add A B _ _

theorem finiteEpsilonFactor_family_add (A B : Isob k) (c v s) : eF c (family (A + B)) v s = eF c (family A) v s * eF c (family B) v s := prod_bind_add A B _ _

theorem finiteEpsilonFactor_one_family (A : Isob k) (v) : eF 1 (family A) v = localEpsilonFactor A v := funext fun s => congrArg (epsPsi _ · _ s) (CompletedLFunctionTheory.LocalConductor.scaledAddChar_one v)

theorem shift_eps (h : MainClauses.ArithmeticGeometry.Grand.Shift A B x) (c s) : (∀ v, eF c (family B) v s = eF c (family A) v (s + x)) ∧ ∀ w, eW c (family B) w s = eW c (family A) w (s + x) := by
  have e (y : ℝ) : s + ((y + x : ℝ) : ℂ) = s + x + y := by push_cast; ring
  refine ⟨fun v => ?_, fun w => ?_⟩
  · refine (congrArg (epsPsi _ _ · s) (h.1 v)).trans ?_
    exact congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => congrArg (indecomposableEpsilon _ _ a.1) (e _)))
  unfold eW
  split_ifs
  · refine (congrArg (CompletedLFunctionTheory.eR _ · s) (h.2.1 _)).trans ?_
    refine congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))
    have e' (y t : ℝ) : ((y + x : ℝ) : ℂ) + t * I + s - 1 / 2 = y + t * I + (s + x) - 1 / 2 := by push_cast; ring
    rcases a with ⟨a | a, y⟩
    · exact congrArg (fun z => I ^ a.1.toNat * chR a.1.toNat z _) (e' y a.2)
    · exact congrArg (fun z => I ^ ((a.1 : ℕ) + 1) * chR ((a.1 : ℕ) + 1) (2 * z) _) (e' y a.2)
  · refine (congrArg (CompletedLFunctionTheory.eC _ · s) (h.2.2 _)).trans ?_
    refine congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))
    exact congrArg (fun z => I ^ a.1.natAbs * chC a.1 z _) (show a.2 + x + s - 1 / 2 = a.2 + (s + x) - 1 / 2 by ring)

theorem ind_shift (h : MainClauses.ArithmeticGeometry.Grand.Shift A B x) (a : HasCharacterIndependentEpsilon (family A)) : HasCharacterIndependentEpsilon (family B) := by
  have g (c s) : eG c (family B) s = eG c (family A) (s + x) :=
    congrArg₂ (· * ·) (finprod_congr (shift_eps h c s).1) (Finset.prod_congr rfl fun w _ => (shift_eps h c s).2 w)
  exact fun c => ⟨(a c).1.mono fun v e => funext fun s => ((shift_eps h c s).1 v).trans (congrFun e _), funext fun s => by rw [g, g, (a c).2]⟩

theorem ind_add (a : HasCharacterIndependentEpsilon (family A)) (b : HasCharacterIndependentEpsilon (family B)) : HasCharacterIndependentEpsilon (family (A + B)) := by
  have g (c s) : eG c (family (A + B)) s = eG c (family A) s * eG c (family B) s := by
    simp only [eG, eI, finiteEpsilonFactor_family_add, epsilonFactor_family_add]
    rw [finprod_mul_distrib ((eventually_cofinite.1 (a c).1).subset fun v j e => j (congrFun e s))
      ((eventually_cofinite.1 (b c).1).subset fun v j e => j (congrFun e s)), Finset.prod_mul_distrib, mul_mul_mul_comm]
  refine fun c => ⟨((a c).1.and (b c).1).mono fun v e => funext fun s => ?_, funext fun s => by rw [g, g, (a c).2, (b c).2]⟩
  rw [finiteEpsilonFactor_family_add, e.1, e.2, Pi.one_apply, one_mul]

theorem ind_all (A : Isob k) : HasCharacterIndependentEpsilon (family A) := by
  induction A using Multiset.induction_on with
  | empty =>
    have e (c v) : eF c (family (0 : Isob k)) v = 1 := rfl
    exact fun c => ⟨.of_forall (e c), funext fun s => by simp only [eG, eI, e, eW_family_zero_eq_one]⟩
  | cons π A ih =>
    obtain ⟨π, x, u, rfl⟩ := MainClauses.ArithmeticGeometry.Growth.exists_twist π
    refine ind_add (A := {normTwist x π}) (ind_shift (MainClauses.ArithmeticGeometry.Grand.shift_twist {π} x) ?_) ih
    obtain ⟨o, ou, ten, -⟩ := (CompletedLFunctionTheory.duD compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ k).2.2.2
    have := CompletedLFunctionTheory.indep CompletedLFunctionTheory.indF compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ k _ 1 π.f o π.2 one_pos u ou
    rw [ten, ← family_one] at this
    exact this ((grand_riemann_hypothesis_holds.2.2.2.1 k _ (Pairs.unit u)).1.unramified.mono fun v e => (finiteEpsilonFactor_one_family _ v).trans e)

end SectionsAndComplements.Close.NonUnitaryPairs
