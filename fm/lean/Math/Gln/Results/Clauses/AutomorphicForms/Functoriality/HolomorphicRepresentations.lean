import Gln.Results.Clauses.AutomorphicForms.Functoriality.LocalParameterCharacters
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CompactForm
import Gln.Reciprocity.LocalLanglands.Consequences.ShapiroParameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

theorem exp_deg (x : Pt) (σ : GQ) (y : ℝ) : exp (deg x.k x.P σ * Real.log x.q * y) = nrm x.k x.P y σ := by
  rw [nrm, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (one_pos.trans (weil.phi x).2.2.1).ne'), natCast_log]
  exact congrArg _ (by ring)

theorem exp_norm (u : ℂˣ) (y : ℝ) : exp (2 * Real.log ‖(u : ℂ)‖ * y) = (‖(u : ℂ)‖ : ℂ) ^ (2 * y : ℂ) := by
  rw [cpow_def_of_ne_zero (norm_ne u), ofReal_log (norm_nonneg _)]
  exact congrArg _ (by ring)

variable {k : Fld} [NumberField k] {s m : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)} (x : Fin s → ℝ) (l : Lift.Parameters k f)

theorem tempered (G : LanglandsGroup) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) : TemperedFin A ∧ TemperedInf A :=
  G.elim fun D h => let c := (((localGlobal.2 D h).2.1 k).1 A u).choose_spec.2; ⟨c.temperedFin, c.temperedInf⟩

theorem twistR_eq (w u) : normTwistReal x l w u = compact (l.J w * l.inf w.1 u) * central x (2 * Real.log ‖(u : ℂ)‖) := by
  rw [normTwistReal, normTwistComplex, map_mul, mul_assoc]

theorem isParameter (le : ∀ i, k ≤ E i) (b : ∀ i, TemperedFin (f i)) : IsParameter x l where
  fin v g i t h := by
    have hP := WeilDeligneTheory.max_smul (t : GQ)⁻¹ (ptV k v).max
    have o : WeilDeligneTheory.Ov (ptV k v) (ptP (E i) inferInstance _ hP) (t : GQ)⁻¹ := ⟨le i, inv_mem t.2, rfl⟩
    have e := o.nrm weil (x i) (FunctorialityConsequences.conj_mem_weilGroup (le i) (ptV k v).max hP t.2 g.1.2 h)
    rw [show (t : GQ)⁻¹⁻¹ * ((t : GQ)⁻¹ * g.1 * t) * (t : GQ)⁻¹ = g.1 by group] at e
    rw [normTwistFinite, mul_central, trace_smul, characterAt_twist, characterAt_tempered _ _ _ (b i), ← (l.isFin v g).2 i t h]
    exact congrArg₂ (· * ·) ((exp_deg (ptV k v) _ _).trans e.symm) rfl
  real w u i t h := by
    rw [twistR_eq, mul_central, trace_smul, trR_normTwist, ← (l.isReal w).2.2.2.2 u i t h, exp_norm]
    rfl
  complex w u i t := by
    rw [normTwistComplex, mul_central, trace_smul, trC_normTwist, ← (l.isInf w u).2 i t, exp_norm]
    rfl

theorem lift_trace {r : Lift.L k f →* Lift.U m} {Y : Isob k} (h : Transfer.IsLift r Y) :
    (∀ v g, (r (l.fin v g)).val.trace = characterAt Y (ptV k v).P g.1 g.2) ∧ (∀ w u, (r (l.J w * l.inf w.1 u)).val.trace = characterOnNontrivialCoset Y w.1.embedding u) ∧
    ∀ w u, (r (l.inf w u)).val.trace = characterOnComplexUnits Y w.embedding u := by
  obtain ⟨-, F, o, a, b, c⟩ := h
  obtain ⟨o₁, o₂, o₃⟩ := (o l F).2 rfl
  refine ⟨fun v g => ?_, fun w u => ?_, fun w u => ?_⟩
  · rw [characterAt_ptV, a, character_bounded _ (o₁ v).2.1]
    exact (o₁ v).2.2 g
  · obtain ⟨p, e⟩ := Inf.mk_w w
    rw [characterOnNontrivialCoset, dif_pos p, e, b, map_mul]
    exact (o₂ w).2 u
  · rcases w.isReal_or_isComplex with p | p
    · rw [characterOnComplexUnits, Inf.pE_real_eq_resRC_recR₂ Y ⟨w, p⟩, b]
      exact (o₂ ⟨w, p⟩).1.2 u
    · rw [characterOnComplexUnits, Inf.pE_complex_eq_recC₂ Y ⟨w, p⟩, c]
      exact (o₃ ⟨w, p⟩).2 u

variable {x} {r : ComplexLGroup k E (fun i => AutomorphicTensorProduct.rank (f i)) →* GL (Fin m) ℂ}

theorem isComplexLift_sum {ι : Type} [Fintype ι] {d : ι → ℕ} {y : ι → ℝ} {T : ∀ j, Lift.L k f →* Lift.U (d j)} {Y : ι → Isob k} (h : ∀ j, Transfer.IsLift (T j) (Y j))
    (e : ∀ a z, (r (compact a * central x z)).val.trace = ∑ j, exp (z * y j) * (T j a).val.trace) : IsComplexLift f x r (∑ j, (Y j).map (normTwist (y j))) := by
  refine fun l => ⟨fun v g => ?_, fun w u => ?_, fun w u => ?_⟩
  · rw [normTwistFinite, e, characterAt_sum]
    exact Finset.sum_congr rfl fun j _ => (congrArg₂ (· * ·) (exp_deg (ptV k v) _ _) ((lift_trace l (h j)).1 v g)).trans (characterAt_twist ..).symm
  · rw [twistR_eq, e, trR_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [exp_norm, trR_normTwist, (lift_trace l (h j)).2.1]
  · rw [normTwistComplex, e, trC_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [exp_norm, trC_normTwist, (lift_trace l (h j)).2.2]

include l in
theorem IsComplexLift.unique {Y Y' : Isob k} (a : IsComplexLift f x r Y) (b : IsComplexLift f x r Y') : Y = Y' :=
  eq_of_characterAt fun v σ p c => ((a l).1 v (⟨σ, p⟩, c)).symm.trans ((b l).1 v (⟨σ, p⟩, c))

theorem complexLifts (B : St_blocks) (R : Lift.GrandRiemann) (S : GrandRiemannIsobaric) (G : LanglandsGroup) : ComplexLifts := fun k _ s E _ f hf => by
  obtain ⟨p, ⟨l⟩, ex⟩ := R.2 k s E f hf
  have lift (m) (r : Lift.L k f →* Lift.U m) (c : Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) : ∃ Y, Transfer.IsLift r Y ∧ AutomorphicTensorProduct.rank Y = m := by
    obtain ⟨F, Y, -, -, -, -, o, -, -, -, -, -, -, u, n, a, b, c, -⟩ := ex m r c
    exact ⟨Y, ⟨u, F, o, a, b, c⟩, n⟩
  refine ⟨fun i => tempered G (hf i).2, p, ⟨l⟩, fun x => ⟨fun l => isParameter x l (fun i => (hf i).1) fun i => (tempered G (hf i).2).1, fun m r h => ?_⟩⟩
  obtain ⟨u, ⟨c, d, y, T, cT, hd, e⟩, i⟩ := blocks x B h
  choose X hX n using fun j => lift _ (T j) (cT j)
  have a := isComplexLift_sum hX e
  refine ⟨⟨_, a, fun Y b => b.unique l a⟩, u, i, fun Y b => ⟨?_, fun r₀ y ⟨c₀, M, e₀⟩ z₀ => ?_⟩⟩
  · rw [b.unique l a, rank_sum, ← hd]
    exact Finset.sum_congr rfl fun j _ => (rank_twist ..).trans (n j)
  · obtain ⟨Y₀, h₀, -⟩ := lift _ r₀ c₀
    obtain rfl : Y = Y₀.map (normTwist y) := by
      refine (b.unique l (isComplexLift_sum (ι := Unit) (y := fun _ => y) (fun _ => h₀) fun a z => ?_)).trans (Fintype.sum_unique _)
      rw [Fintype.sum_unique, map_mul, Units.val_mul, z₀, e₀, Matrix.mul_smul, Matrix.mul_one, trace_smul, Units.val_mul, Units.val_mul, trace_units_conj]
      rfl
    exact ⟨Y₀, h₀, (tempered G h₀.1).1, (tempered G h₀.1).2, rfl, (S k Y₀ h₀.1).2.2.2 y⟩

end MainClauses.ArithmeticGeometry.FunctorialOperations
