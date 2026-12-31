import Gln.Results.AllFields.Rationality.Steps
import Gln.Reciprocity.LocalLanglands.Conjugates.Main
import Gln.Reciprocity.LocalLanglands.Conjugates.Parameters
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.IsobaricSum
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LocalParameterCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter
open scoped Classical

namespace SectionsAndComplements.Close.RationalityOfParameters
open WeilDeligneTheory (Pt Par ptV IrrF)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp IsAutC rationalityField IsIsomorphicRep)
open AutomorphicTensorProduct (CF Isob Pl rank satI SphI cf)
open LocalLanglandsTheory (finiteParameter)
open LocalLanglandsTheory.ConjugatesUnderAutComplex (recTateNormalised IsConjParameter St_all top aut_iff aut_iso recTateNormalised_eq_shift rationalityField_le parameters IsConjugateForm)
open ReciprocityAllWeights.GaloisConjugates (fixes_adjoin map_eq_self_iff)

namespace IsobaricRationality
theorem rel_bind {α β X Y : Type} {r : α → β → Prop} {s : Multiset α} {t : Multiset β} (h : Multiset.Rel r s t) {f : α → Multiset X} {g : β → Multiset Y}
    (P : Multiset X → Multiset Y → Prop) (z : P 0 0) (add : ∀ a b c d, P a b → P c d → P (a + c) (b + d)) (one : ∀ a ∈ s, ∀ b, r a b → P (f a) (g b)) :
    P (s.bind f) (t.bind g) := by
  induction h with
  | zero => exact z
  | cons k _ ih =>
    rw [Multiset.cons_bind, Multiset.cons_bind]
    exact add _ _ _ _ (one _ (Multiset.mem_cons_self ..) _ k) (ih fun a m => one a (Multiset.mem_cons_of_mem m))

def Graded {x : Pt} (γ : ℂ ≃+* ℂ) (φ φ' : Multiset (IrrF x × ℝ)) : Prop :=
  ∀ S : Set ℝ, IsConjParameter (x := x) γ (φ.filter fun a => a.2 ∈ S) (φ'.filter fun a => a.2 ∈ S)

theorem isConjParameter_zero {x : Pt} (γ : ℂ ≃+* ℂ) : IsConjParameter (x := x) γ 0 0 := fun j => funext fun g => by simp [top]

theorem Graded.add {x : Pt} {γ : ℂ ≃+* ℂ} (a b c d : Multiset (IrrF x × ℝ)) (h : Graded γ a b) (k : Graded γ c d) : Graded γ (a + c) (b + d) := fun S j => by
  have e (u w : Multiset (IrrF x × ℝ)) : top (u + w) j = top u j + top w j := by rw [top, Multiset.map_add, Multiset.sum_add]; rfl
  rw [Multiset.filter_add, Multiset.filter_add, e, e, h S j, k S j]
  exact funext fun g => (map_add γ _ _).symm

theorem Graded.of_pure {x : Pt} {γ : ℂ ≃+* ℂ} {φ φ' : Multiset (IrrF x × ℝ)} (h : IsConjParameter (x := x) γ φ φ') {t : ℝ} (a : ∀ c ∈ φ, c.2 = t) (b : ∀ c ∈ φ', c.2 = t) :
    Graded γ φ φ' := fun S => by
  by_cases m : t ∈ S
  · rwa [Multiset.filter_eq_self.2 fun c k => (a c k).symm ▸ m, Multiset.filter_eq_self.2 fun c k => (b c k).symm ▸ m]
  · rw [Multiset.filter_eq_nil.2 fun c k => (a c k).symm ▸ m, Multiset.filter_eq_nil.2 fun c k => (b c k).symm ▸ m]
    exact isConjParameter_zero γ

theorem Graded.whole {x : Pt} {γ : ℂ ≃+* ℂ} {φ φ' : Multiset (IrrF x × ℝ)} (h : Graded γ φ φ') : IsConjParameter (x := x) γ φ φ' := by
  obtain ⟨S, all⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S := ⟨_, Set.mem_univ⟩
  have := h S
  rwa [Multiset.filter_eq_self.2 fun c _ => all c.2, Multiset.filter_eq_self.2 fun c _ => all c.2] at this

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {A A' : Isob F} {γ : ℂ ≃+* ℂ} {v : Pl F}

theorem rank_pos (ne : A ≠ 0) : 0 < rank A := by
  obtain ⟨π, m⟩ := Multiset.exists_mem_of_ne_zero ne
  exact π.2.trans_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem CF.rk m))

theorem lTwist_cTwist {r : ℕ} (Q : Cusp F (Fin r)) : LocalLanglandsTheory.ConjugatesUnderAutComplex.lTwist (cTwist A Q) = Q.twAbs ((1 - (rank A : ℂ)) / 2) :=
  (BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add ..).trans (congrArg Q.twAbs (by ring))

theorem component_iff {n : ℕ} (e : rank A = n) {σ : Rp (GLv (Fin n) v)} (g : σ.Good) : IsComponent A v σ ↔ recTateNormalised (ptV F v) σ = finiteParameter (ptV F v) (lTwist A) := by
  rw [recTateNormalised_eq_shift (x := ptV F v) LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal g, lTwist, e, show (1 - (n : ℂ)) / 2 = ((1 - (n : ℝ)) / 2 : ℝ) by push_cast; rfl, MainClauses.ArithmeticGeometry.FunctorialOperations.recF_twist (ptV F v)]
  refine ⟨fun h => congrArg _ h.2, fun h => ⟨g, Multiset.map_injective ?_ h⟩⟩
  exact fun a b k => Prod.ext (Prod.mk.inj k).1 (add_right_cancel (Prod.mk.inj k).2)

theorem sat_recF (s : SphI A v) : SymmetricPowerDeduction.Loc.sat (finiteParameter (ptV F v) A) = satI A v := by
  refine (Multiset.map_bind _ _ _).trans (Multiset.bind_congr fun π mem => ?_)
  obtain ⟨α, a⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM (s π mem)
  exact (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (x := ptV F v) (LocalCoefficients.locF_holds _ _ π.f v).1.1 a).2.trans (MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums.sat_eq a).symm

theorem esymm_mem {E : IntermediateField ℚ ℂ} {Z : Multiset ℂ} (h : ∀ n, (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Z).coeff n ∈ E) (k : ℕ) : Z.esymm k ∈ E := by
  by_cases le : k ≤ Z.card
  · have e : (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Z).coeff (Z.card - k) = _ := Z.prod_X_sub_C_coeff (Nat.sub_le _ k)
    rw [Nat.sub_sub_self le] at e
    have := mul_mem (pow_mem (neg_mem E.one_mem) k) (h (Z.card - k))
    rwa [e, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at this
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (not_le.1 le)]
    exact zero_mem E

abbrev Members (γ : ℂ ≃+* ℂ) (A A' : Isob F) : Prop :=
  Multiset.Rel (fun π π' => ∃ Q : Cusp F (Fin π.rk), π' = cf Q π.2 ∧ IsConjugateForm γ (cTwist A π.f) (cTwist A Q)) A A'

theorem Members.rank_eq (h : Members γ A A') : rank A' = rank A :=
  congrArg Multiset.sum (Multiset.rel_eq.1 (Multiset.rel_map.2 (h.mono fun _ _ _ _ ⟨_, e, _⟩ => e ▸ rfl))).symm

variable (all : St_all) (G : LocalLanglandsTheory.ConjugatesUnderAutComplex.Global)
include all G

theorem Members.graded (h : Members γ A A') (alg : ∀ π ∈ A, LocalLanglandsTheory.ConjugatesUnderAutComplex.IsCAlgebraic (cTwist A π.f)) (v) :
    Graded (x := ptV F v) γ (finiteParameter (ptV F v) (lTwist A)) (finiteParameter (ptV F v) (lTwist A')) := by
  rw [lTwist, lTwist, h.rank_eq, finiteParameter, finiteParameter, Multiset.bind_map, Multiset.bind_map]
  refine rel_bind h (Graded (x := ptV F v) γ) (fun _ => isConjParameter_zero γ) Graded.add ?_
  rintro π m _ ⟨Q, rfl, c⟩
  obtain ⟨C, R⟩ := G F _ (cTwist A π.f) π.2
  obtain ⟨C', R'⟩ := G F _ (cTwist A Q) π.2
  obtain ⟨w, i, f⟩ := (R (alg π m)).pure
  obtain ⟨w', i', f'⟩ := (R' c.algebraic).pure
  obtain rfl : w' = w := by
    obtain ⟨e⟩ : Nonempty (F →+* ℂ) := inferInstance
    obtain ⟨a, k⟩ := Multiset.card_pos_iff_exists_mem.1 (π.2.trans_eq (ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter (LocalLanglandsTheory.ConjugatesUnderAutComplex.lTwist (cTwist A π.f)) e).symm)
    have := (i e a k).symm.trans (i' _ a ((c.twist.2.infinite e).symm ▸ k))
    exact_mod_cast (show (w' : ℂ) = w by linear_combination (2 : ℂ) * this)
  have := Graded.of_pure (all (ptV F v) γ _ _ _ π.2 (C.components v).1 (c.components v)) (f v).1 (f' v).1
  rwa [← C.parameters, ← C'.parameters, lTwist_cTwist, lTwist_cTwist] at this

theorem Members.conjugate (loc : LocalLanglandsTheory.ConjugatesUnderAutComplex.Local) (ch : St_choices) (p : St_product) (ne : A ≠ 0) (alg : IsCAlgebraic A) (h : Members γ A A') : IsConjugateSum γ A A' := by
  have C := ch F A ne
  have pos := rank_pos ne
  have back (π') (m : π' ∈ A') := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 h) m
  have comp (v) (σ σ' : Rp (GLv (Fin (rank A)) v)) (c : IsComponent A v σ) : IsComponent A' v σ' ↔ IsAutC γ σ σ' := by
    have cj := (h.graded all G (C.algebraic.2.1 alg) v).whole
    rw [← (component_iff rfl c.1).1 c] at cj
    refine ⟨fun c' => (aut_iff (x := ptV F v) LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal parameters all pos c.1 c'.1).2 ?_, fun a => (component_iff h.rank_eq (((loc (ptV F v) _ σ pos c.1).conjugate γ).2 σ' a)).2 ?_⟩
    · rwa [(component_iff h.rank_eq c'.1).1 c']
    · exact (parameters (ptV F v)).2.1 _ _ fun j => (all (ptV F v) γ _ σ σ' pos c.1 a j).trans (cj j).symm
  have hecke (v) (s : SphI (lTwist A) v) (π) (m : π ∈ A) (Q) (c : IsConjugateForm γ (cTwist A π.f) (cTwist A Q)) :
      ((Q.twAbs ((1 - (rank A : ℂ)) / 2)).loc v).Sph ∧
        AutomorphicTensorProduct.sat ((Q.twAbs ((1 - (rank A : ℂ)) / 2)).loc v) = (AutomorphicTensorProduct.sat ((π.f.twAbs ((1 - (rank A : ℂ)) / 2)).loc v)).map γ := by
    obtain ⟨α, a⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM (P := π.f.twAbs ((1 - (rank A : ℂ)) / 2)) (s _ (Multiset.mem_map_of_mem _ m))
    have u := c.twist.2.unramified v α
    rw [lTwist_cTwist, lTwist_cTwist] at u
    obtain ⟨α', a', e⟩ := u a
    exact ⟨a'.1, by rw [MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums.sat_eq a, MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums.sat_eq a', e]⟩
  refine ⟨(ch F A' ?_).algebraic.2.2 fun π' m => ?_, h.rank_eq, comp, fun ρ ρ' ⟨σ, c, f⟩ => ?_, fun e => ?_, fun v s => ⟨?_, ?_⟩, h⟩
  · rintro rfl
    exact ne (Multiset.rel_zero_right.1 h)
  · obtain ⟨π, -, Q, rfl, c⟩ := back π' m
    rw [cTwist, h.rank_eq]
    exact c.algebraic
  · have k := (p F _ σ ρ pos (fun v => (c v).1) (C.unramified.1.mono fun v s => ((C.unramified.2 v).2 _ (c v)).1.2 s) f).1 γ
    exact ⟨fun ⟨σ', c', f'⟩ => (k σ' ρ' fun v => (comp v _ _ (c v)).1 (c' v)).1 f',
      fun a => ⟨_, fun v => (comp v _ _ (c v)).2 (DefiniteUnitaryGroup.isConjugateRep_conjugate γ (σ v)), (k _ ρ' fun v => DefiniteUnitaryGroup.isConjugateRep_conjugate γ (σ v)).2 a⟩⟩
  · refine rel_bind h (fun a b => b = a) rfl (fun _ _ _ _ a b => a ▸ b ▸ rfl) ?_
    rintro π - _ ⟨Q, rfl, c⟩
    have := (c.exponents e).1
    rw [cTwist, cTwist, ReciprocityAllWeights.GaloisAwayFromEll.archimedeanParameter_twist_abs, ReciprocityAllWeights.GaloisAwayFromEll.archimedeanParameter_twist_abs] at this
    exact Multiset.map_injective (fun a b k => Prod.ext (Prod.mk.inj k).1 (add_right_cancel (Prod.mk.inj k).2)) this
  · rw [lTwist, h.rank_eq]
    refine Multiset.forall_mem_map_iff.2 fun π' m => ?_
    obtain ⟨π, k, Q, rfl, c⟩ := back π' m
    exact (hecke v s π k Q c).1
  · rw [lTwist, lTwist, h.rank_eq, satI, satI, Multiset.bind_map, Multiset.bind_map]
    refine rel_bind h (fun a b => b = a.map γ) rfl (fun _ _ _ _ a b => by rw [a, b, Multiset.map_add]) ?_
    rintro π m _ ⟨Q, rfl, c⟩
    exact (hecke v s π m Q c).2
end IsobaricRationality

open IsobaricRationality in
theorem sums (all : St_all) (loc : LocalLanglandsTheory.ConjugatesUnderAutComplex.Local) (G : LocalLanglandsTheory.ConjugatesUnderAutComplex.Global) (rc : ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic) (ch : St_choices) (p : St_product) (model : St_model) : ClozelConjectureIsobaricSums :=
  fun F _ A ne => ⟨ch F A ne, fun alg => by
  have C := ch F A ne
  have pos := rank_pos ne
  have mem (π) (m : π ∈ A) := (G F _ (cTwist A π.f) π.2).2 (C.algebraic.2.1 alg π m)
  have conj (γ) : ∃ A', IsConjugateSum γ A A' ∧ ∀ A₁ : Isob F,
      (∀ᶠ v in cofinite, ∃ σ σ₁ : Rp (GLv (Fin (rank A)) v), IsComponent A v σ ∧ IsComponent A₁ v σ₁ ∧ IsAutC γ σ σ₁) → A₁ = A' := by
    have (π : CF F) : ∃ Q : Cusp F (Fin π.rk), π ∈ A → IsConjugateForm γ (cTwist A π.f) (cTwist A Q) := by
      by_cases m : π ∈ A
      · obtain ⟨Q, c, -⟩ := (mem π m).conjugate γ
        refine ⟨Q.twAbs (-(((π.rk : ℂ) - rank A) / 2)), fun _ => ?_⟩
        rwa [cTwist.eq_1 A (Q.twAbs _), BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, neg_add_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]
      · exact ⟨π.f, fun k => (m k).elim⟩
    choose Q c using this
    have k := Members.conjugate all G loc ch p ne alg (γ := γ) (A' := A.map fun π => cf (Q π) π.2)
      (Multiset.rel_map_right.2 (Multiset.rel_refl_of_refl_on fun π m => ⟨Q π, rfl, c π m⟩))
    exact ⟨_, k, fun A₁ h => MainClauses.ArithmeticGeometry.FunctorialOperations.eq_of_recF (h.mono fun v ⟨σ, σ₁, a, b, d⟩ => b.2.symm.trans ((k.components v σ σ₁ a).2 d).2)⟩
  obtain ⟨E, fin, cen, coeff⟩ := MainClauses.ArithmeticGeometry.System.exists_field rc (C.algebraic.1.1 alg)
  have le : heckeField (lTwist A) ≤ E := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨v, k, s, rfl⟩; exact esymm_mem (coeff v s) k)
  have finite : FiniteDimensional ℚ (heckeField (lTwist A)) := .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have stab (γ) : IsConjugateSum γ A A ↔ ∀ a ∈ heckeField (lTwist A), γ a = a := by
    refine ⟨fun h => fixes_adjoin γ ?_, fun h => ?_⟩
    · rintro _ ⟨v, k, s, rfl⟩
      exact (map_eq_self_iff γ _).1 (h.satake v s).2 k
    · obtain ⟨A', a, -⟩ := conj γ
      have e : lTwist A' = lTwist A := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds LocalLanglandsTheory.compatibilityPrerequisites_holds.inn F _ _ (C.unramified.1.mono fun v s =>
        have s := (C.unramified.2 v).1.2 s
        (a.satake v s).2.trans ((map_eq_self_iff γ _).2 fun k => h _ (IntermediateField.subset_adjoin _ _ ⟨v, k, s, rfl⟩)).symm)
      rwa [(ch F (lTwist A) (mt Multiset.map_eq_zero.1 ne)).onto.unique e rfl] at a
  have fields (σ : ∀ v : Pl F, Rp (GLv (Fin (rank A)) v)) (c : ∀ v, IsComponent A v (σ v)) :
      (⨆ v, rationalityField (σ v)) = heckeField (lTwist A) ∧ ∀ v, LocalLanglandsTheory.ConjugatesUnderAutComplex.IsDefinedOver (σ v) (rationalityField (σ v)) := by
    have same (v γ) (h : IsAutC γ (σ v) (σ v)) : ∃ A', IsConjugateSum γ A A' ∧ finiteParameter (ptV F v) (lTwist A') = finiteParameter (ptV F v) (lTwist A) :=
      let ⟨A', a, _⟩ := conj γ
      ⟨A', a, ((component_iff a.rank_eq (c v).1).1 ((a.components v _ _ (c v)).2 h)).symm.trans ((component_iff rfl (c v).1).1 (c v))⟩
    refine ⟨le_antisymm (iSup_le fun v => rationalityField_le _ fun γ fix => (((stab γ).2 fix).components v _ _ (c v)).1 (c v)) (IntermediateField.adjoin_le_iff.2 ?_),
      fun v => model (ptV F v) _ _ pos (c v).1 fun γ h t => ?_⟩
    · rintro _ ⟨v, k, s, rfl⟩
      refine le_iSup (fun v => rationalityField (σ v)) v (IntermediateField.subset_adjoin _ _ fun γ h => (map_eq_self_iff γ _).1 ?_ k)
      obtain ⟨A', a, e⟩ := same v γ h
      rw [← (a.satake v s).2, ← sat_recF s, ← sat_recF (a.satake v s).1, e]
    · obtain ⟨A', a, e⟩ := same v γ h
      have := Members.graded all G a.members (C.algebraic.2.1 alg) v {t}
      rw [e, ← (component_iff rfl (c v).1).1 (c v)] at this
      convert this using 2 <;> rfl
  refine ⟨conj, finite, ReciprocityAllWeights.GaloisConjugates.realOrCM ReciprocityAllWeights.GaloisConjugates.extension _ (le.trans cen), stab, fun ρ a => ?_, fields, mem⟩
  obtain ⟨σ, c, f⟩ := id a
  obtain ⟨-, uniq, mod⟩ := p F _ σ ρ pos (fun v => (c v).1) (C.unramified.1.mono fun v s => ((C.unramified.2 v).2 _ (c v)).1.2 s) f
  have iff (γ) : IsAutC γ ρ ρ ↔ ∀ a ∈ heckeField (lTwist A), γ a = a := by
    refine ⟨fun h => (stab γ).1 ?_, fun h => (((stab γ).2 h).finitePart ρ ρ a).1 a⟩
    obtain ⟨A', k, u⟩ := conj γ
    obtain ⟨σ', c', f'⟩ := (k.finitePart ρ ρ a).2 h
    rwa [← u A (.of_forall fun v => ⟨σ v, σ v, c v, c v,
      aut_iso ((k.components v _ _ (c v)).1 (c' v)) (AutomorphicRepresentationsGL.Lc.RIso.symm (uniq σ' (fun v => (c' v).1) f' v))⟩)] at k
  have e : rationalityField ρ = heckeField (lTwist A) :=
    le_antisymm (rationalityField_le _ fun γ => (iff γ).2) fun z k => IntermediateField.subset_adjoin _ _ fun γ h => (iff γ).1 h z k
  exact ⟨e, e ▸ iff, e ▸ mod _ finite fun v => ⟨(le_iSup (fun v => rationalityField (σ v)) v).trans (fields σ c).1.le, (fields σ c).2 v⟩⟩⟩

end SectionsAndComplements.Close.RationalityOfParameters
