import Gln.Results.AllFields.WeilForm.Reduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)

theorem AtInfinity.unique {K : Type} [Field K] [NumberField K] {τ : K →+* ℂ} {z : ℂ} {c c' : IdeleClass K} (h : AtInfinity τ z c) (h' : AtInfinity τ z c') : c = c' := by
  obtain ⟨t, y, ct, e, a, rfl⟩ := h
  obtain ⟨t', y', ct', e', a', rfl⟩ := h'
  have : ∀ x, t x = t' x := fun x => by
    induction x using InfinitePlace.Completion.induction_on with
    | hp => exact isClosed_eq ct ct'
    | ih b => exact (e (WithAbs.equiv _ b)).trans (e' _).symm
  rw [show y = y' from Units.ext (t.injective (a.trans (a'.symm.trans (this _).symm)))]

variable {F : Candidate}

theorem Same.mem_sub {K : Fld} {u : F.W} (h : F.gal u ∈ Gal K) : u ∈ F.sub (inc K) :=
  Subgroup.mem_comap.2 (Subgroup.mem_iInf.2 fun a => CharactersWithLocalConditions.mem_Gal.1 h a a.2)

theorem Same.eq (hF : F.IsWeil) {k : Fld} [NumberField k] (w w' : Weil F k) (s : Same w w') (g : F.gal w = 1) : w = w' := by
  refine Subtype.ext (inv_mul_eq_one.1 (hF.limit _ fun E _ _ i => ?_))
  have : FiniteDimensional ℚ k := inferInstance
  have : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ E Qb) := normalClosure.is_finiteDimensional ..
  let K : Fld := k ⊔ IntermediateField.normalClosure ℚ E Qb
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup ..
  have : NumberField K := {}
  have A := hF.abelian K (inc K)
  have o : F.gal w ∈ Gal K := g ▸ one_mem _
  have m := mem_sub o
  have m' : (w' : F.W) ∈ F.sub (inc K) := mem_sub (s.1 ▸ o)
  have le : F.sub (inc K) ≤ F.sub i := fun u h => Subgroup.mem_comap.2 (Subgroup.mem_iInf.2 fun a =>
    Subgroup.mem_iInf.1 (Subgroup.mem_comap.1 h) ⟨i a, (i.toRatAlgHom.fieldRange_le_normalClosure.trans le_sup_right) ⟨a, rfl⟩⟩)
  refine ((hF.abelian E i).ker _).2 (Subgroup.topologicalClosure_mono (Subgroup.commutator_mono le le) ((A.ker _).1 ⟨mul_mem (inv_mem m) m', ?_⟩))
  rw [A.mul _ (inv_mem m) _ m', ← s.2 K le_sup_left o, ← A.mul _ (inv_mem m) _ m, inv_mul_cancel]
  exact ((A.ker 1).2 (one_mem _)).2

theorem s_same (H : Inputs) : LocalWeilMapsAgree := fun F hF k _ => by
  have inf {e} {ι ι' : _ →* Weil F k} (h : IsInfMap e ι) (h' : IsInfMap e ι') : ι = ι' := MonoidHom.ext fun u =>
    Same.eq hF _ _ ⟨(h.gal u).trans (h'.gal u).symm, fun K _ le _ => inv_injective ((h.artin K u le).unique (h'.artin K u le))⟩ (h.gal u)
  refine ⟨Same.eq hF, fun P ι ι' hP h h' σ => ⟨(h.gal σ).trans (h'.gal σ).symm, fun K _ le m => ?_⟩, fun e ι ι' => ⟨inf, fun j j' hj hj' u => ?_⟩⟩
  · have e : WW K P = WW k P ⊓ Gal K := (H.global.1.2.2.1.2.1.sub (ptP k inferInstance P hP) (ptP K inferInstance P hP) ⟨le, rfl⟩).1
    have s : (σ : GQ) ∈ WW K P := e ▸ ⟨σ.2, h.gal σ ▸ m⟩
    exact inv_injective ((h.artin (ptP K inferInstance P hP) σ ⟨σ, s⟩ le rfl rfl).trans (h'.artin (ptP K inferInstance P hP) σ ⟨σ, s⟩ le rfl rfl).symm)
  · obtain rfl := inf hj.inf hj'.inf
    have g : F.gal j = F.gal j' := AlgEquiv.ext fun a => e.injective ((hj.gal a).trans (hj'.gal a).symm)
    refine ⟨by rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, g], fun K _ le m => ?_⟩
    rw [Subgroup.coe_mul, map_mul, hj.inf.gal, mul_one] at m
    have r : ComplexEmbedding.IsReal (along e 1 K) := ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => (hj.gal a).symm.trans (congrArg e (CharactersWithLocalConditions.mem_Gal.1 m a a.2)))
    have o : (ι u : F.W) ∈ F.sub (inc K) := Same.mem_sub (hj.inf.gal u ▸ one_mem _)
    have m' : F.gal j' ∈ Gal K := g ▸ m
    have A := (hF.abelian K (inc K)).mul
    rw [Subgroup.coe_mul, Subgroup.coe_mul, A _ (Same.mem_sub m) _ o, A _ (Same.mem_sub m') _ o, inv_injective ((hj.artin K le r).unique (hj'.artin K le r))]

end SectionsAndComplements.Close.WeilForm
