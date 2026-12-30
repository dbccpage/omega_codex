import Gln.Results.AllFields.WeilForm.Reduction
import Gln.Results.Clauses.LFunctions.LanglandsLifts.FromLanglandsGroup
import Gln.Results.Clauses.AutomorphicForms.Transfer.GlobalParameter
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LocalParameterCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open MainClauses.ArithmeticGeometry.Lift (U)
open MainClauses.ArithmeticGeometry.Transfer (Grp)
open MainClauses.ArithmeticGeometry.Lift (IsSum IsComplexWeilSum s_inf s_artin)

theorem grandRiemann (H : Inputs) (T : LanglandsGroupOverWeilGroup) (K : St_core) : GrandRiemann := by
  intro F hF k _ s E _ f hf
  obtain ⟨lp, ⟨l₀⟩, un, gl⟩ := K F hF k s E f hf
  obtain ⟨⟨Λ₀, D, θ, q, t1, t2, t3⟩, t⟩ := T F hF
  obtain ⟨hD, t⟩ := t Λ₀ D θ q t1 t2 t3
  obtain ⟨w, -, -, hw⟩ := t k
  obtain ⟨Φ, hΦ, -⟩ := (gl D hD).1 w hw
  have B := Pairs.base hD
  have cA := (localGlobal.2 D hD).1
  have key (m : ℕ) (r : L F k f →* U m) (hr : IsContinuous r) : ∃ (ρ : D.Z → LocalLanglandsTheory.Mat m) (Y : Isob k), IsAttachedParameter Y D ρ ∧ (∀ z : Grp D k, ρ z = (r (Φ z)).val) ∧
      ∀ Y', IsLift (fun a => (r a).val) Y' ↔ Y' = Y := by
    obtain ⟨ρ, e⟩ : ∃ ρ : D.Z → LocalLanglandsTheory.Mat m, ∀ z : Grp D k, ρ z = (r (Φ z)).val :=
      ⟨Function.extend Subtype.val (fun z : Grp D k => (r (Φ z)).val) 0, fun z => Subtype.val_injective.extend_apply _ _ z⟩
    obtain ⟨Y, a⟩ := (B.lawsA k).aut m ρ ((gl D hD).2 Φ m r ρ 0 hΦ hr e).1
    have i := ((gl D hD).2 Φ m r ρ Y hΦ hr e).2 (cA k Y _ ρ a)
    exact ⟨ρ, Y, a, e, fun Y' => ⟨fun i' => un m _ _ _ i' i, fun y => y ▸ i⟩⟩
  refine ⟨lp, ⟨l₀⟩, fun m r hr => ?_, fun m r hr => ?_⟩
  · obtain ⟨ρ, Y, a, -, only⟩ := key m r hr
    have hY := a.1
    have i := (only Y).2 rfl
    have c := cA k Y _ ρ a
    obtain ⟨C, η, Λ, hc, hz⟩ := (H.poles k Y hY).1
    obtain ⟨r1, r2, r3⟩ := (localGlobal.2 D hD).2.2.rootNumber k Y hY
    have sF : ∀ (v : AutomorphicTensorProduct.Pl k) l, IsFin (ptV k v).P l → IsSum (ptV k v) (r.comp l) (finiteParameter (ptV k v) Y) := fun v l h => by
      refine ⟨((s_small B.prerequisites₃ k Y).2 v).2.2 c.temperedFin, fun g => ?_⟩
      rw [← ((s_small B.prerequisites₃ k Y).2 v).2.1]
      exact (i.fin _ l g (ptV k v).max h).trans (FunctorialOperations.characterAt_tempered _ _ _ c.temperedFin)
    have sC : ∀ e l, IsInf e l → IsComplexWeilSum (r.comp l) (BaseChangeAndInduction.pE Y (along e 1 k)) := fun e l h => ⟨LocalLanglandsTheory.Inf.re_eq_zero_of_mem_pE_of_tempered c.temperedInf _, fun u => i.complex e l u h⟩
    have sR : ∀ e l J, IsReal e l J → ∀ u, (r J * r.comp l u).val.trace = characterOnNontrivialCoset Y (along e 1 k) u := fun e l J h u =>
      (congrArg (fun x : U m => x.val.trace) (map_mul r J (l u))).symm.trans (i.real e l J u h)
    let b : AutomorphicTensorProduct.Pl k → Multiset (ℂ × ℕ) := fun v => ((finiteParameter (ptV k v) Y).filter fun a => IsUnramifiedIrreducible a.1.1).map fun a => (a.1.1.1 (Phi k (ptV k v).P), a.1.2)
    have eb : ∀ v z, euler (RamanujanSelberg.q v) (b v) z = localLFactorInv Y v z := fun v z => by
      rw [((B.bridge k).1 v).1]
      exact (s_artin m _ _ _ (sF v _ (l₀.isFin v))).2.2 z
    have own : ∀ l : Parameters F k f, Lists ⟨b, fun v => finiteParameter (ptV k v) Y, realParameter Y, complexParameter Y⟩ r l := fun l => by
      refine ⟨fun v => ⟨((s_artin m _ _ _ (sF v _ (l.isFin v))).2.1 _).2 rfl, sF v _ (l.isFin v)⟩, fun w => ⟨?_, fun u => ?_⟩, fun w => ?_⟩
      · have := sC _ _ (l.isInf w.1)
        rwa [l.lies, LocalLanglandsTheory.Inf.pE_real_eq_resRC_recR₂] at this
      · obtain ⟨h, e⟩ := LocalLanglandsTheory.Inf.mk_w w
        rw [sR _ _ _ (l.isReal w), l.lies, characterOnNontrivialCoset, dif_pos h, e]
      · have := sC _ _ (l.isInf w.1)
        rwa [l.lies, LocalLanglandsTheory.Inf.pE_complex_eq_recC₂] at this
    refine ⟨⟨b, fun v => finiteParameter (ptV k v) Y, realParameter Y, complexParameter Y⟩, Y, shifts Y, C, η, Λ, fun l c' => ⟨fun h => ?_, fun e => e ▸ own l⟩,
      (funext₂ eb : (fun v => euler (RamanujanSelberg.q v) (b v)) = localLFactorInv Y) ▸ hc, r2, hz, r1, (r3 _ _ _ _ _ hc).2, eb, hY, ((B.lawsA k).dim _ _ _ a).symm, fun _ => rfl, rfl, rfl,
      (H.grand.2.2.2.1 k Y hY).1, fun Y' hY' h => Lift.strong_multiplicity_one_unitary B cA hY hY' h, only⟩
    obtain ⟨b', φ, φR, φC⟩ := c'
    have o := own l
    obtain rfl : b' = b := funext fun v => ((s_artin m _ _ _ (o.1 v).2).2.1 _).1 (h.1 v).1
    obtain rfl : φ = fun v => finiteParameter (ptV k v) Y := funext fun v => (s_artin m _ _ _ (o.1 v).2).1 _ (h.1 v).2
    obtain rfl : φR = realParameter Y := funext fun w => (s_inf m _).2 _ _ _ (h.2.1 w) (o.2.1 w)
    obtain rfl : φC = complexParameter Y := funext fun w => (s_inf m _).1 _ _ (h.2.2 w) (o.2.2 w)
    rfl
  · have g : Continuous (toGal F k) := ((map_continuous F.gal).comp continuous_subtype_val).subtype_mk _
    have c : IsContinuous fun a : L F k f => r (galois a) := (Continuous.comp hr (continuous_id.prodMap g) :)
    obtain ⟨ρ, Y, a, e, only⟩ := key m (r.comp galois) c
    exact ⟨c, fun Y' => (only Y').trans (Transfer.Global.lift_iff B cA hf H.lifts hΦ.1 hr a e Y').symm⟩

end SectionsAndComplements.Close.WeilForm
