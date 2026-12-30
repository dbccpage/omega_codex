import Gln.Results.Clauses.NumberFields.ReciprocityModels.Steps
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Assembly
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient

set_option autoImplicit false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob dualI)
open AutomorphicRepresentation (Fam)
open CompletedLFunctionResults (Aux epsAt)
open CompletedLFunctionTheory (InfinitePlaceLFactor eW cOf)

namespace Local
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n : ℕ} {ψ : Fam F n} (A : Isob k)

theorem family_dual : family (dualI A) = CompletedLFunctionTheory.dualF (family A) := by
  obtain ⟨a, b, c⟩ := Grand.dual_par A
  exact congr (congr (congrArg TotallyRealAndCMFunctoriality.Fam.mk (funext a)) (funext b)) (funext c)

theorem real (w : RP k) (s : ℂ) : InfinitePlaceLFactor (family A) w.1 s = ParameterLFactorInv (l := locR) (realParameter A w) s ∧ eW 1 (family A) w.1 s = ((realParameter A w).map fun a => realEpsilon a.1 0).prod := by
  refine ⟨dif_pos w.2, (dif_pos w.2).trans (congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_))⟩
  rcases a with ⟨a | a, x⟩ <;> simp [chR, realEpsilon]

theorem complex (w : CP k) (s : ℂ) : InfinitePlaceLFactor (family A) w.1 s = ((complexParameter A w).map fun a => (Gammaℂ (s + a.2 + (a.1.natAbs : ℂ) / 2))⁻¹).prod ∧
    eW 1 (family A) w.1 s = ((complexParameter A w).map fun a => I ^ a.1.natAbs).prod := by
  have h := InfinitePlace.not_isReal_iff_isComplex.2 w.2
  refine ⟨dif_neg h, (dif_neg h).trans (congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_))⟩
  simp [chC]

variable {A}

omit [NumberField k] in
theorem cOf_one {X : Aux F} (h : X.c = 1) : cOf σ X = 1 := (congrArg _ h).trans (map_one _)

theorem eps_infinite (h : Has σ ψ A) (ε : LocalCorrespondence.EpsilonFactorFunction) {X : Aux F} (c : X.c = 1) (w : InfinitePlace F) (s : ℂ) :
    epsAt ε X ψ (.inr w) s = eW 1 (family A) (w.comap σ.toRingHom) s := by
  have r := AutomorphicRepComparison.TransferCuspidality₂.real_comp σ (X.t w)
  have p : InfinitePlace.mk ((X.t w).comp σ.toRingHom) = w.comap σ.toRingHom := by rw [← InfinitePlace.comap_mk, X.pl]
  have q : w.IsReal = (InfinitePlace.mk ((X.t w).comp σ.toRingHom)).IsReal := by rw [← r, ← InfinitePlace.isReal_mk_iff, X.pl]
  rw [← p, ← (CompletedLFunctionTheory.ArchimedeanComparison.atW (CompletedLFunctionTheory.dA CompletedLFunctionTheory.coord CompletedLFunctionTheory.coordW) r (h.2 _) s).2 1 (X.t w X.c) (by simp [c]), ← q]
  rfl

theorem dual_iso {χ χ' : Fam F n} (d : CompletedLFunctionResults.IsDualParameterFamily ψ χ) (i : χ'.Iso χ) : CompletedLFunctionResults.IsDualParameterFamily ψ χ' := by
  refine ⟨fun v => ?_, fun τ => (i.2 τ).elim fun a => (d.2 τ).elim fun b => ⟨a.trans b⟩⟩
  obtain ⟨B, a, b⟩ := d.1 v
  obtain ⟨X, c, e⟩ := i.1 v
  refine ⟨B * X, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, a, neg_mul, mul_assoc, c, mul_assoc]
  · rw [Units.val_mul, ← mul_assoc, mul_assoc _ X.val, ← e, ← mul_assoc, b]

end Local

open Local in
theorem s_local : St_local := fun H _ a ε r L k _ F _ _ σ n ψ A h => by
  have D := CompletedLFunctionTheory.finiteFactors_statement_holds H.auxiliaryHypotheses₂ k F σ
  have E := (CompletedLFunctionTheory.dIc k F σ n ψ _ h).2.2.2
  refine ⟨fun X v => ?_, fun X w w' s e => ⟨((E X s).1 w).trans (e ▸ (real A w' s).1), fun c => (eps_infinite h ε c w s).trans (e ▸ (real A w' s).2)⟩,
    fun X w w' s e => ⟨((E X s).1 w).trans (e ▸ (complex A w' s).1), fun c => (eps_infinite h ε c w s).trans (e ▸ (complex A w' s).2)⟩,
    fun X => ⟨funext fun s => (E X s).2.1.trans ?_, fun c s => ((E X s).2.2 ε).trans ?_⟩, fun ψ' => ?_, fun n' ψ' B χ Y hB hY => ⟨fun t => ?_, fun t => ?_⟩⟩
  · have f := CompletedLFunctionTheory.dFc H.auxiliaryHypotheses₂.sch a ε r L k F σ X n ψ _ h v
    refine ⟨funext fun s => (f s).1, fun c => funext fun s => (f s).2.trans ?_⟩
    rw [cOf_one c, CompletedLFunctionTheory.eF, CompletedLFunctionTheory.scaledAddChar, Units.val_one, map_one]
    exact congrArg (epsPsi _ · _ s) (AddChar.ext _ _ fun y => congrArg (psi _) (one_mul y))
  · exact (InfinitePlace.prod_eq_prod_mul_prod _).trans (congrArg₂ (· * ·)
      (Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun w _ => (real A w s).1)
      (Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun w _ => (complex A w s).1))
  · rw [cOf_one c]
    exact (InfinitePlace.prod_eq_prod_mul_prod _).trans (congrArg₂ (· * ·)
      (Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun w _ => (real A w s).2)
      (Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun w _ => (complex A w s).2))
  · rw [Has, family_dual]
    refine ⟨(D n ψ _ h).1 ψ', fun j => ?_⟩
    obtain ⟨χ, d⟩ := (H.xh.2.2.1 F).2.1 n ψ
    exact dual_iso d (((D n ψ' _ j).2.1 χ).2 ((D n ψ _ h).1 χ d))
  · have e := (D _ χ _ hY).2.2.1 _ ((D n ψ _ h).2.2.2 n' ψ' _ χ hB t)
    exact ⟨fun v => congrArg (·.fin v) e, fun w => congrArg (·.re w) e, fun w => congrArg (·.co w) e⟩
  · exact ⟨fun v => ((H.auxiliaryHypotheses₂.df.lc k F σ v).2.1 _ _ _ _ _ _ _ _ _ (h.1 v) (hB.1 v) (hY.1 v)).1.1 (t.1 _),
      fun τ => (H.auxiliaryHypotheses₂.di.lc k F σ τ).2.1 _ _ _ _ _ _ _ _ _ (h.2 τ) (hB.2 τ) (hY.2 τ) t⟩

end MainClauses.ArithmeticGeometry.Model
