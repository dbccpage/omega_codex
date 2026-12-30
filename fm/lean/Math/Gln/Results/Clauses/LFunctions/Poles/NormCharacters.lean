import Gln.Results.Clauses.LFunctions.Poles.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Reciprocity.LocalLanglands.Characters.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LFunctionPoles
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob cf)

variable {k : Fld} [NumberField k]

theorem twist_twist (a b : ℂ) (π : CF k) : normTwist b (normTwist a π) = normTwist (a + b) π := congrArg (cf · π.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add π.f a b)
theorem twist_zero (π : CF k) : normTwist 0 π = π := congrArg (cf · π.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero π.f)
theorem twist_eq_iff (z : ℂ) (π π' : CF k) : π = normTwist z π' ↔ normTwist (-z) π = π' := by
  constructor <;> rintro rfl
  · rw [twist_twist, add_neg_cancel, twist_zero]
  · rw [twist_twist, neg_add_cancel, twist_zero]
theorem dual_dual (π : CF k) : contragredient (contragredient π) = π := BaseChangeAndInduction.UnitarityOfLifts.D_D π
theorem dual_power (z : ℂ) : contragredient (normPower k z) = normPower k (-z) :=
  congrArg (cf · one_pos) ((BaseChangeAndInduction.CuspFormLocalComponents₂.dual_twAbs _ z).trans (congrArg (Cusp.twAbs · (-z)) Hecke.one_dual))
theorem dual_eq_iff (z : ℂ) (π : CF k) : contragredient π = normPower k z ↔ π = normPower k (-z) :=
  ⟨fun h => by rw [← dual_power, ← h, dual_dual], fun h => by rw [h, dual_power, neg_neg]⟩
theorem twist_unitary {π : CF k} (u : π.f.Unitary) (t : ℝ) : (normTwist (t * I) π).f.Unitary := u.abs t
theorem one_unitary : (Hecke.one k).cusp.Unitary := (UC.one k).2.2

theorem parE_one (e : k →+* ℂ) : (Hecke.one k).cusp.parameterAtEmbedding e = {(0, 0)} := by
  have d : (Hecke.one k).cusp.dual.parameterAtEmbedding e = ((Hecke.one k).cusp.parameterAtEmbedding e).map fun a => (-a.1, -a.2) := by
    have C := fun w => ((LocalCoefficients.locInf k 1 (Hecke.one k).cusp).2 w).2.1
    rcases GaloisRepresentationBasics.emb_cases e with h | ⟨w, rfl | rfl⟩
    · rw [GaloisRepresentationBasics.embeddingParam_real _ h, GaloisRepresentationBasics.embeddingParam_real _ h, ((LocalCoefficients.locInf k 1 _).1 _).2.1, GaloisRepresentationBasics.res_dual]
    · rw [GaloisRepresentationBasics.embeddingParam_complex, GaloisRepresentationBasics.embeddingParam_complex, C]
    · rw [GaloisRepresentationBasics.embeddingParam_conj_complex, GaloisRepresentationBasics.embeddingParam_conj_complex, C, Multiset.map_map, Multiset.map_map]
      rfl
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 (ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter (Hecke.one k).cusp e)
  rw [Hecke.one_dual, ha, Multiset.map_singleton, Multiset.singleton_inj, Prod.ext_iff] at d
  rw [ha]
  exact congrArg _ (Prod.ext (by have : a.1 = -a.1 := d.1; show a.1 = 0; omega) (by linear_combination d.2 / 2))
theorem inf_power (z : ℂ) (e : k →+* ℂ) : (normPower k z).f.inf e = {z} := by
  refine (ReciprocityAllWeights.GaloisAwayFromEll.inf_twAbs (P := (Hecke.one k).cusp) one_pos z e).trans ?_
  rw [ReciprocityAllWeights.GaloisAwayFromEll.infinitesimalCharacter_eq_of_archimedeanParameter, parE_one]
  simp [pz]
theorem power_inj {a b : ℂ} (h : normPower k a = normPower k b) : a = b := by
  obtain ⟨e⟩ : Nonempty (k →+* ℂ) := inferInstance
  have := congrArg (fun π : CF k => π.f.inf e) h
  simpa only [inf_power, Multiset.singleton_inj] using this
theorem power_inj' {a b : ℝ} (h : normPower k (-(a * I)) = normPower k (-(b * I))) : a = b := by
  simpa using power_inj h

theorem poles_cons (π : CF k) (A : Isob k) : poles (π ::ₘ A) = poles {π} + poles A := by
  simp only [poles, Multiset.cons_bind, Multiset.singleton_bind]
theorem poles_power (t : ℝ) : poles {normPower k (-(t * I))} = {t} := by
  have h : ∃ τ : ℝ, normPower k (-(t * I)) = normPower k (-(τ * I)) := ⟨t, rfl⟩
  rw [poles, Multiset.singleton_bind, dif_pos h, ← power_inj' h.choose_spec]
theorem poles_other {π : CF k} (h : ∀ τ : ℝ, π ≠ normPower k (-(τ * I))) : poles {π} = 0 := by
  rw [poles, Multiset.singleton_bind, dif_neg (not_exists.2 h)]
theorem count_poles (τ : ℝ) (A : Isob k) : (poles A).count τ = A.count (normPower k (-(τ * I))) := by
  induction A using Multiset.induction_on with
  | empty => simp [poles]
  | cons π A ih =>
    rw [poles_cons, Multiset.count_add, ih, Multiset.count_cons, add_comm]
    congr 1
    by_cases h : ∃ t : ℝ, π = normPower k (-(t * I))
    · obtain ⟨t, rfl⟩ := h
      rw [poles_power, Multiset.count_singleton]
      exact if_congr ⟨fun e => e ▸ rfl, power_inj'⟩ rfl rfl
    · rw [poles_other (not_exists.1 h), Multiset.count_zero, if_neg fun e => h ⟨τ, e.symm⟩]

theorem power_eq (z : ℂ) : normPower k z = cf (Hecke.abs k z).cusp one_pos := congrArg (cf · one_pos) (Hecke.one_tw (Hecke.abs k z))

theorem normPowers : NormPowers := fun k _ => by
  refine ⟨fun z π => Cusp.twAbs_val π.f z, fun π => π.f.dual_val, fun z => congrArg Subtype.val (Hecke.one_tw (Hecke.abs k z)), fun τ => ⟨?_, count_poles τ⟩⟩
  have := (one_unitary (k := k)).abs (-τ)
  rwa [ofReal_neg, neg_mul] at this

theorem dual_one_iff_eq_normPower (π : CF k) (t : ℝ) : RankinSelbergTheory.Du π.f (Hecke.one k).cusp t ↔ π = normPower k (-(t * I)) :=
  (BaseChangeAndInduction.UnitarityOfLifts.cf_dual_eq_iff π (normPower k (t * I))).symm.trans (dual_eq_iff _ π)

theorem tens_assoc (a b c : Multiset ℂ) : AutomorphicTensorProduct.tens (AutomorphicTensorProduct.tens a b) c = AutomorphicTensorProduct.tens a (AutomorphicTensorProduct.tens b c) := by
  simp only [AutomorphicTensorProduct.tens, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_assoc]

theorem count_product (K : LocalLanglandsTheory.CompatibilityPrerequisites) {A B Y : Isob k} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uY : AutomorphicTensorProduct.Unit Y) (h : AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y) (τ : ℝ) :
    (poles Y).count τ = (A.map fun π => B.count (normTwist (-(τ * I)) (contragredient π))).sum := by
  have u1 : AutomorphicTensorProduct.Unit {normPower k (τ * I)} := fun π m => Multiset.mem_singleton.1 m ▸ (one_unitary (k := k)).abs τ
  have u2 : AutomorphicTensorProduct.Unit (B.map (normTwist (τ * I))) := fun π m => by
    obtain ⟨π', m', rfl⟩ := Multiset.mem_map.1 m
    exact twist_unitary (uB π' m') τ
  have w : AutomorphicTensorProduct.IsWeakTensorProduct₂ B {normPower k (τ * I)} (B.map (normTwist (τ * I))) := by
    rw [power_eq]
    exact LocalLanglandsTheory.Chars.weakTensor_heckeTwist₂ K.inn.glob (Hecke.abs k (τ * I)) B
  have p := BaseChangeAndInduction.poleOrderAtOneComparison_of_partial K.inn.part K.inn.glob k _ _ (BaseChangeAndInduction.UnitarityOfLifts.fam Y _ uY u1) (BaseChangeAndInduction.UnitarityOfLifts.fam A _ uA u2) ((h.and w).mono fun v hv => by
    rw [BaseChangeAndInduction.UnitarityOfLifts.fam_eul, BaseChangeAndInduction.UnitarityOfLifts.fam_eul, hv.1, hv.2, tens_assoc])
  have e : BaseChangeAndInduction.UnitarityOfLifts.N Y {normPower k (τ * I)} = BaseChangeAndInduction.UnitarityOfLifts.N A (B.map (normTwist (τ * I))) :=
    (BaseChangeAndInduction.UnitarityOfLifts.fam_card Y _ uY u1).symm.trans (p.trans (BaseChangeAndInduction.UnitarityOfLifts.fam_card A _ uA u2))
  simp only [BaseChangeAndInduction.UnitarityOfLifts.N, BaseChangeAndInduction.UnitarityOfLifts.isobaricDual_singleton_iff, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_map, Function.comp_def] at e
  rw [count_poles, BaseChangeAndInduction.UnitarityOfLifts.count_eq_sum]
  refine (congrArg Multiset.sum (Multiset.map_congr rfl fun π _ => if_congr (eq_comm.trans (dual_eq_iff _ π).symm) rfl rfl)).trans (e.trans ?_)
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun π _ => ?_)
  rw [BaseChangeAndInduction.UnitarityOfLifts.count_eq_sum]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun π' _ => if_congr (twist_eq_iff _ _ π') rfl rfl)

theorem poles_twist {A : Isob k} (alg : IsLAlgebraic A) (w : ℤ) :
    poles (A.map (normTwist ((w : ℂ) / 2))) = Multiset.replicate (A.count (normPower k (-((w : ℂ) / 2)))) 0 ∧
      (Odd w → A.count (normPower k (-((w : ℂ) / 2))) = 0) := by
  obtain ⟨e⟩ : Nonempty (k →+* ℂ) := inferInstance
  have int : ∀ z, normPower k z ∈ A → ∃ a : ℤ, z = a := fun z m => alg _ m e z (by rw [inf_power]; exact Multiset.mem_singleton_self _)
  have inj : Function.Injective (normTwist (k := k) ((w : ℂ) / 2)) := fun a b h =>
    ((twist_eq_iff _ _ _).1 rfl).symm.trans ((twist_eq_iff _ _ _).1 h)
  refine ⟨Multiset.ext.2 fun τ => ?_, fun ⟨c, hc⟩ => Multiset.count_eq_zero.2 fun m => ?_⟩
  · have t : normPower k (-(τ * I)) = normTwist ((w : ℂ) / 2) (normPower k (-(τ * I) - (w : ℂ) / 2)) := by
      rw [normPower, normPower, twist_twist, sub_add_cancel]
    rw [count_poles, t, Multiset.count_map_eq_count' _ _ inj, Multiset.count_replicate]
    split_ifs with h
    · rw [← h]
      simp
    · refine Multiset.count_eq_zero.2 fun m => h ?_
      obtain ⟨a, ha⟩ := int _ m
      have := congrArg im ha
      simp at this
      exact this.symm
  · obtain ⟨a, ha⟩ := int _ m
    have : ((-w : ℤ) : ℂ) = (2 * a : ℤ) := by push_cast; linear_combination 2 * ha
    have := Int.cast_injective this
    omega

end MainClauses.ArithmeticGeometry.LFunctionPoles
