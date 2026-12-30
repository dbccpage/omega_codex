import Gln.Results.Clauses.LFunctions.LanglandsLifts.Statement
import Gln.Results.Clauses.LFunctions.LanglandsLifts.ContinuousParameters
import Gln.Reciprocity.LocalLanglands.Archimedean.Temperedness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Lift
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

variable {D : Datum} (B : Base D) (cA : Compatibility D) (un : St_unitary) (fu : Functoriality) {k : Fld} [NumberField k]
  {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)} (hf : ∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i))
include B cA un fu hf

theorem localParameters : LocalParameters k f where
  fin P hP := by
    obtain ⟨l₀, h₀, c₀⟩ := (exists_cont B cA hf).1 P hP
    refine ⟨⟨l₀, h₀⟩, fun l h => ⟨?_, fun l' h' => fin_conj un h h'⟩⟩
    obtain ⟨a, ha, e⟩ := fin_conj un h₀ h
    simp only [e]
    exact cont_move ha c₀ (continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_fst).congr fun g => (h₀ g).1.symm))
  inf e := by
    obtain ⟨l₀, h₀, c₀⟩ := (exists_cont B cA hf).2 e
    refine ⟨⟨l₀, h₀⟩, fun l h => ⟨?_, fun re => ?_, fun l' h' => inf_conj un h h'⟩⟩
    · obtain ⟨a, ha, e⟩ := inf_conj un h₀ h
      simp only [e]
      exact continuousOn_univ.1 (cont_move ha c₀.continuousOn (continuous_const.congr fun g => (h₀ g).1.symm))
    · obtain ⟨c, hc⟩ := exists_conj B e re
      obtain ⟨Y, -, -, -, H⟩ := fu k s E f hf 0 1 continuous_const
      obtain ⟨l₁, h₁, H⟩ := H e
      obtain ⟨J, rfl, j1, j2, j3⟩ := H c hc
      have i₁ : IsInf k f e l₁ := fun u => ⟨(h₁ u).1, (h₁ u).2.1⟩
      obtain ⟨a, ha, e⟩ := inf_conj un i₁ h
      exact ⟨_, real_move ⟨i₁, hc, j1, j2, fun u => (j3 u).1⟩ h ha e⟩
  real _ _ _ _ _ := real_conj un

theorem nonempty : Nonempty (Parameters k f) := by
  have H := localParameters B cA un fu hf
  choose l hl using fun v : AutomorphicTensorProduct.Pl k => (H.fin _ (ptV k v).max).1
  choose e he using fun w : InfinitePlace k => exists_over B w.embedding
  choose c hc using fun w : InfinitePlace k => (H.inf (e w)).1
  choose J hJ using fun w : RP k => ((H.inf (e w.1)).2 _ (hc w.1)).2.1 (by rw [he]; exact InfinitePlace.isReal_iff.1 w.2)
  exact ⟨⟨l, hl, e, he, c, hc, J, hJ⟩⟩

omit hf in
theorem glue (inf : St_inf) (ar : St_artin) (rn : RootNumber) (po : GrandRiemannWithPoles) : GrandRiemann := by
  refine ⟨LocalCoefficients.recs B.prerequisites₃.supercuspidalCorrespondence₅, fun k _ s E _ f hf => ⟨localParameters B cA un fu hf, nonempty B cA un fu hf, fun m r hr => ?_⟩⟩
  obtain ⟨Y, hY, rk, HF, HI⟩ := fu k s E f hf m r hr
  obtain ⟨ρ, at'⟩ := (B.lawsA k).par Y hY
  have c := cA k Y _ ρ at'
  obtain ⟨C, η, Λ, hc, hz⟩ := (po k Y hY).1
  obtain ⟨r1, r2, r3⟩ := rn k Y hY
  have tr : ∀ a g : L k f, (r (a * g * a⁻¹)).val.trace = (r g).val.trace := fun a g => by rw [map_mul, map_mul, map_inv, trace_conj]
  have sF : ∀ (v : AutomorphicTensorProduct.Pl k) l, IsFin k f (ptV k v).P l → IsSum (ptV k v) (r.comp l) (finiteParameter (ptV k v) Y) := fun v l h => by
    obtain ⟨l₀, h₀⟩ := HF _ (ptV k v).max
    obtain ⟨a, -, e⟩ := fin_conj un (fun g => ⟨(h₀ g).1, (h₀ g).2.1⟩) h
    refine ⟨((s_small B.prerequisites₃ k Y).2 v).2.2 c.temperedFin, fun g => ?_⟩
    rw [← ((s_small B.prerequisites₃ k Y).2 v).2.1]
    exact (congrArg (fun a => (r a).val.trace) (e g)).trans ((tr _ _).trans (h₀ g).2.2)
  have sC : ∀ e l, IsInf k f e l → IsComplexWeilSum (r.comp l) (BaseChangeAndInduction.pE Y (along e 1 k)) := fun e l h => by
    obtain ⟨l₀, h₀, -⟩ := HI e
    obtain ⟨a, -, e⟩ := inf_conj un (fun g => ⟨(h₀ g).1, (h₀ g).2.1⟩) h
    exact ⟨Inf.re_eq_zero_of_mem_pE_of_tempered c.temperedInf _, fun u => (congrArg (fun a => (r a).val.trace) (e u)).trans ((tr _ _).trans (h₀ u).2.2)⟩
  have sR : ∀ e l J, IsReal k f e l J → ∀ u, (r J * r.comp l u).val.trace = characterOnNontrivialCoset Y (along e 1 k) u := fun e l J h u => by
    obtain ⟨l₀, h₀, H⟩ := HI e
    obtain ⟨J₀, j0, j1, j2, j3⟩ := H J.right h.2.1
    rw [← j0] at j3
    obtain ⟨a, -, e1, e2⟩ := real_conj un ⟨fun g => ⟨(h₀ g).1, (h₀ g).2.1⟩, by rw [j0]; exact h.2.1, j1, j2, fun u => (j3 u).1⟩ h
    rw [← (j3 u).2, ← tr a, MonoidHom.comp_apply, ← map_mul, e2, e1]
    congr 3
    group
  let b : AutomorphicTensorProduct.Pl k → Multiset (ℂ × ℕ) := fun v => ((finiteParameter (ptV k v) Y).filter fun a => IsUnramifiedIrreducible a.1.1).map fun a => (a.1.1.1 (Phi k (ptV k v).P), a.1.2)
  obtain ⟨l₀⟩ := nonempty B cA un fu hf
  have eb : ∀ v z, euler (RamanujanSelberg.q v) (b v) z = localLFactorInv Y v z := fun v z => by
    rw [((B.bridge k).1 v).1]
    exact (ar m _ _ _ (sF v _ (l₀.isFin v))).2.2 z
  have own : ∀ l : Parameters k f, Constituents.ListsConstituents ⟨b, fun v => finiteParameter (ptV k v) Y, realParameter Y, complexParameter Y⟩ r l := fun l => by
    refine ⟨fun v => ⟨((ar m _ _ _ (sF v _ (l.isFin v))).2.1 _).2 rfl, sF v _ (l.isFin v)⟩, fun w => ⟨?_, fun u => ?_⟩, fun w => ?_⟩
    · have := sC _ _ (l.isInf w.1)
      rwa [l.lies, Inf.pE_real_eq_resRC_recR₂] at this
    · obtain ⟨h, e⟩ := Inf.mk_w w
      rw [sR _ _ _ (l.isReal w), l.lies, characterOnNontrivialCoset, dif_pos h, e]
    · have := sC _ _ (l.isInf w.1)
      rwa [l.lies, Inf.pE_complex_eq_recC₂] at this
  refine ⟨⟨b, fun v => finiteParameter (ptV k v) Y, realParameter Y, complexParameter Y⟩, Y, shifts Y, C, η, Λ, fun l F' => ⟨fun h => ?_, fun e => e ▸ own l⟩,
    (funext₂ eb : (fun v => euler (RamanujanSelberg.q v) (b v)) = localLFactorInv Y) ▸ hc, r2, hz, r1, (r3 _ _ _ _ _ hc).2, eb, hY, rk, fun _ => rfl, rfl, rfl,
    fun Y' hY' h => strong_multiplicity_one_unitary B cA hY hY' h⟩
  obtain ⟨b', φ, φR, φC⟩ := F'
  have o := own l
  obtain rfl : b' = b := funext fun v => ((ar m _ _ _ (o.1 v).2).2.1 _).1 (h.1 v).1
  obtain rfl : φ = fun v => finiteParameter (ptV k v) Y := funext fun v => (ar m _ _ _ (o.1 v).2).1 _ (h.1 v).2
  obtain rfl : φR = realParameter Y := funext fun w => (inf m _).2 _ _ _ (h.2.1 w) (o.2.1 w)
  obtain rfl : φC = complexParameter Y := funext fun w => (inf m _).1 _ _ (h.2.2 w) (o.2.2 w)
  rfl

end MainClauses.ArithmeticGeometry.Lift
