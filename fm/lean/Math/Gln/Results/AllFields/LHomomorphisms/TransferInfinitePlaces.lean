import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry ArchimedeanWeilGroup.WeilGroupStructure FunctorialLifts.Weil FunctorialLifts.Infinite
open ArchimedeanLanglandsParameter (W)
open CharactersWithLocalConditions (Fld Qb Gal)
open AutomorphicTensorProduct (Isob)

namespace CoreInf

section
open FunctorialOperations Rest.Hom
variable {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)} (x : Fin s → ℝ) (e : Qb →+* ℂ) {F : Type} [Field F] {τ : F →+* ℂ}

theorem exists_model (h : ∀ i, k ≤ E i) (p : Lift.LocalParameters k f) (P : Lift.Parameters k f) (re : ArchimedeanWeilGroup.IsRealEmbedding τ → ArchimedeanWeilGroup.IsRealEmbedding (LocalLanglandsTheory.along e 1 k)) : ∃ L : W τ →* _, Rest.Hom.Over k fun E' _ _ =>
    ∀ n (v : _ →* ComplexLGroup k E' n) B (S : BlockLifts.Splitting k B n) L', LGroupGaloisRepresentations.IsLHomomorphism v → LGroupGaloisRepresentations.IsTransfer f x v B → IsModel S e L' → IsDualConjugate (S.β ∘ L') (v ∘ L) := by
  obtain ⟨P, v, c, nc, tc, rc⟩ := exists_along p P e
  obtain ⟨L, a, b⟩ := exists_hom (τ := τ) ((P.inf v).comp c) (if h : v.IsReal then P.J ⟨v, h⟩ else 1) fun r => by
    obtain ⟨-, rfl, h⟩ := rc (re r)
    rw [dite_eq_left h]
    exact ⟨(P.isReal ⟨v, h⟩).2.2.1, fun u => (P.isReal ⟨v, h⟩).2.2.2.1 u _ rfl⟩
  let M := Std.twist x L (fun w => 2 * Real.log ‖w.1.val‖) fun a b => by
    rw [Subgroup.coe_mul, Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 a.1.ne_zero) (norm_ne_zero_iff.2 b.1.ne_zero), ofReal_add, mul_add]
  have val (w) : M w = compact (L w) * central x (2 * Real.log ‖w.1.val‖) := rfl
  replace a (w u) (q : w.1 = complexUnitToQuat u) : M w = normTwistComplex x P v (c u) := by
    rw [val, a w u q, q, norm_complexUnitToQuat, ← nc]
    rfl
  replace b (w u) (q : w.1 = quatJUnit * complexUnitToQuat u) : P.e v = e ∧ ∃ h, M w = normTwistReal x P ⟨v, h⟩ u := by
    obtain ⟨z, rfl, h⟩ := rc (re (real q))
    refine ⟨z, h, ?_⟩
    rw [val, b w u q, q, Units.val_mul, norm_mul, norm_j, one_mul, norm_complexUnitToQuat, twistR_eq, dite_eq_left h]
    rfl
  refine ⟨M, fun _ E' _ h' n u B S L' hu t m => ?_⟩
  have right (w) : (M w).right = (L' w).right := by
    obtain ⟨z, q⟩ | ⟨z, q⟩ := split w
    · rw [a w z q, twistC_right, (m.complex w z q).1]
    · obtain ⟨rfl, r, y⟩ := b w z q
      rw [y, twistR_right]
      exact Subtype.ext (AlgEquiv.ext fun d => (P.e v).injective (((P.isReal ⟨v, r⟩).2.1 d).trans ((m.real w z q).1 d).symm))
  refine Rest.Hom.conj (fun _ => h' _) h' h (LawsOfLifts.Tr.lHom S) hu L' M (fun w => (m.form w).elim fun _ ⟨_, y⟩ => ⟨_, _, _, y⟩) (fun w => ⟨_, _, _, val w⟩) right fun w j y o => ?_
  obtain ⟨z, q⟩ | ⟨z, q⟩ := split w
  · rw [(m.complex w z q).2, a w z q, (t P j y).2.2, tc]
  · rw [(m.real w z q).2 j y o]
    obtain ⟨rfl, r, d⟩ := b w z q
    rw [← right, d, twistR_right] at o
    rw [d, (t P j y).2.1 _ _ o]
end

open FunctorialLifts Model
variable {F : Type} [Field F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {ψ : ∀ i, AutomorphicRepresentation.Fam (E i) (n i)} {θ : AlgebraicClosure F →+* ℂ}

theorem of_conj {l l' : W _ →* _} (h : IsInf ψ θ l) (c : IsConjugate l l') : IsInf ψ θ l' := by
  obtain ⟨⟨a, _⟩, rfl, c⟩ := c
  exact (MonoidHom.ext c : l' = (MulAut.conj ⟨a, 1⟩).toMonoidHom.comp l) ▸ isInf_conj a h

variable [NumberField F] (C : Chart F E n) (θ)

theorem re (r : ArchimedeanWeilGroup.IsRealEmbedding (θ.comp (algebraMap F _))) : ArchimedeanWeilGroup.IsRealEmbedding (LocalLanglandsTheory.along (θ.comp C.J.toRingHom) 1 C.k) := (along_one θ C).symm ▸ (ComplexEmbedding.isReal_comp_iff (f := C.σ)).2 r

theorem isInf {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) {A} (h : ∀ i, Has (C.τ i) (ψ i) (A i)) (l : W _ →* _)
    (c : ∀ (S : BlockLifts.Splitting C.k A n) l', IsModel S (θ.comp C.J.toRingHom) l' → Rest.Hom.IsDualConjugate (S.β ∘ l') l) : IsInf ψ θ (C.Φ.toMonoidHom.comp l) := by
  obtain ⟨S⟩ := LawsOfLifts.Tr.split C.le fun j => LiftsAlongModels.has_rank L (h j)
  obtain ⟨-, p, ⟨P⟩, -⟩ := exactLifts.2.2.2.2.2.2.1 C.k _ _ S.f fun j => ⟨C.le _, S.isSplitting.1 j⟩
  obtain ⟨l', m⟩ := Infinite.exists_model S _ p P (fun l => ((BlockLifts.result.2.2.1 C.k s C.K C.le A n).1 S l).1) (re θ C)
  obtain ⟨a, o, e⟩ := c S l' m
  refine of_conj (Infinite.isInf h m) ⟨C.Φ a, AlgEquiv.ext (C.J.surjective.forall.2 fun z => by rw [C.right, o]; rfl), fun w => (congrArg C.Φ (e w)).trans ?_⟩
  rw [map_mul, map_mul, map_inv]
  rfl

end CoreInf
open CoreInf

theorem st_coreInf : St_coreInf := fun _ _ _ L F _ _ s E _ _ _ n s' E' _ _ _ n' k _ σ J K _ τ Φ K' _ τ' Φ' u u₀ ψ A φ B c c' e a b hu t θ l q => by
  obtain ⟨S⟩ := LawsOfLifts.Tr.split c.le t.1
  obtain ⟨-, p, ⟨P⟩, -⟩ := exactLifts.2.2.2.2.2.2.1 k _ _ S.f fun j => ⟨c.le _, S.isSplitting.1 j⟩
  obtain ⟨M, m⟩ := exists_model S.x _ (fun _ => c.le _) p P (re θ c.chart)
  obtain ⟨d, o, y⟩ := unique (isInf θ c.chart L a (S.β.comp M) fun T l' => m _ _ c.le _ _ _ T l' (LawsOfLifts.Tr.lHom S) (LawsOfLifts.Tr.transfer c.le S)) q
  obtain ⟨d, rfl⟩ := Φ.surjective d
  refine of_conj (isInf θ c'.chart L b ((u₀.comp S.β).comp M) fun T l' => m _ _ c'.le _ _ _ T l' (LawsOfLifts.Tr.comp hu (LawsOfLifts.Tr.lHom S)) (t.2 S))
    ⟨u (Φ d), AlgEquiv.ext (J.surjective.forall.2 fun z => by rw [e, c'.right, hu.1, ← c.right, o]), fun w => (congrArg u (y w)).trans ?_⟩
  rw [map_mul, map_mul, map_inv]
  exact congrArg (_ * · * _) (e _)

end SectionsAndComplements.Close.Gq
