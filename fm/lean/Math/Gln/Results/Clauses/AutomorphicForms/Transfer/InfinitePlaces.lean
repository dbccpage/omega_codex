import Gln.Results.Clauses.AutomorphicForms.Transfer.IntermediateStatements
import Gln.Results.Clauses.LFunctions.RankinSelberg.ArchimedeanParameters
import Gln.Reciprocity.LocalLanglands.Consequences.BaseChange
import Gln.Reciprocity.LocalLanglands.Archimedean.GammaFactors
import Gln.Reciprocity.LocalLanglands.WeilGroups.LocalMaps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
open AutomorphicRepresentationsGL hiding tR
open WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory LocalLanglandsTheory.Inf InfinitePlace
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open BaseChangeAndInduction (pE)
open ComplexEmbedding (conjugate)
namespace Inf
variable {k K : Fld} [NumberField k] [NumberField K] {M : Type} [AddCommMonoid M]

theorem ne_conj (w : CP k) : conjugate w.1.embedding ≠ w.1.embedding := fun e => isComplex_iff.1 w.2 (ComplexEmbedding.isReal_iff.2 e)

theorem pE_conjugate_embedding (A : Isob k) (w : CP k) : pE A (conjugate w.1.embedding) = (complexParameter A w).map fun a => (-a.1, a.2) := by
  have e : InfinitePlace.mk (conjugate w.1.embedding) = w.1 := by rw [mk_conjugate_eq, mk_embedding]
  rw [complexParameter, Multiset.map_bind]
  refine Multiset.bind_congr fun π _ => ?_
  rw [Cusp.parameterAtEmbedding, dif_neg (by rw [e]; exact not_isReal_iff_isComplex.2 w.2), if_neg (by rw [e]; exact ne_conj w)]
  exact congrArg (fun x => Multiset.map _ (π.f.parC x)) (Subtype.ext e)

theorem lift (τ : K →+* ℂ) : ∃ e : Qb →+* ℂ, along e 1 K = τ :=
  ⟨ComplexEmbedding.lift Qb τ, RingHom.ext fun a => DFunLike.congr_fun (ComplexEmbedding.lift_comp_algebraMap Qb τ) a⟩

theorem sum_over (h : k ≤ K) (e : Qb →+* ℂ) (f : (K →+* ℂ) → M) :
    ∑ᶠ t : Emb k K, f (along e t.out K) = ∑ τ : K →+* ℂ with τ.comp (incl h) = along e 1 k, f τ := by
  rw [← finsum_mem_univ, ← finsum_mem_coe_finset]
  have eq (s t : Gal k) : along e s K = along e t K ↔ (s : Emb k K) = t := by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, RingHom.ext_iff, Subtype.forall]
    refine Iff.trans (forall₂_congr fun a _ => ?_) (IntermediateField.mem_fixingSubgroup_iff K _).symm
    show e ((s : GQ) a) = e ((t : GQ) a) ↔ (s : GQ)⁻¹ ((t : GQ) a) = a
    rw [WeilAux.inv_apply_eq, e.injective.eq_iff, eq_comm]
  refine finsum_mem_eq_of_bijOn (fun t => along e t.out K) ⟨fun t _ => ?_, fun s _ t _ H => ?_, fun τ hτ => ?_⟩ fun _ _ => rfl
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact RingHom.ext fun a => congrArg e ((IntermediateField.mem_fixingSubgroup_iff _ _).1 t.out.2 a a.2)
  · simpa only [QuotientGroup.out_eq'] using (eq _ _).1 H
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hτ
    obtain ⟨e', rfl⟩ := lift τ
    have := WeilAux.galoisQ
    obtain ⟨σ, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) e e' (Subsingleton.elim _ _)
    let s : Gal k := ⟨σ.symm, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => e.injective (DFunLike.congr_fun hτ ⟨a, ha⟩)⟩
    exact ⟨s, trivial, ((eq _ s).2 (QuotientGroup.out_eq' _)).trans (RingHom.ext fun _ => rfl)⟩

theorem sum_emb (f : (K →+* ℂ) → M) : ∑ τ, f τ = ∑ w : RP K, f w.1.embedding + ∑ w : CP K, (f w.1.embedding + f (conjugate w.1.embedding)) := by
  have fb (w : InfinitePlace K) : ({τ | InfinitePlace.mk τ = w} : Finset (K →+* ℂ)) = {w.embedding, conjugate w.embedding} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · exact (mk_eq_iff.1 ((mk_embedding w).trans e.symm)).imp Eq.symm Eq.symm
    · rcases e with rfl | rfl
      · exact mk_embedding w
      · rw [mk_conjugate_eq, mk_embedding]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk, sum_eq_sum_add_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr (by ext; simp) fun w _ => ?_) (Finset.sum_congr (by ext; simp) fun w _ => ?_)
  · rw [fb, conjugate_embedding_eq_of_isReal w.2, Finset.pair_eq_singleton, Finset.sum_singleton]
  · rw [fb, Finset.sum_pair (ne_conj w).symm]

theorem comap_eq (h : k ≤ K) (w : InfinitePlace K) (v : InfinitePlace k) :
    w.comap (incl h) = v ↔ w.embedding.comp (incl h) = v.embedding ∨ (conjugate w.embedding).comp (incl h) = v.embedding := by
  rw [ComplexEmbedding.conjugate_comp, ← mk_eq_iff, ← comap_mk, mk_embedding, mk_embedding]

theorem over_real (h : k ≤ K) (w : InfinitePlace K) (v : RP k) :
    (w.embedding.comp (incl h) = v.1.embedding ↔ w.comap (incl h) = v.1) ∧ ((conjugate w.embedding).comp (incl h) = v.1.embedding ↔ w.comap (incl h) = v.1) := by
  have : (conjugate w.embedding).comp (incl h) = v.1.embedding ↔ w.embedding.comp (incl h) = v.1.embedding := by
    rw [ComplexEmbedding.conjugate_comp]
    conv_lhs => rw [← conjugate_embedding_eq_of_isReal v.2]
    exact star_inj
  rw [comap_eq, this, or_self]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem sum_over_real (h : k ≤ K) (v : RP k) (f : (K →+* ℂ) → M) : ∑ τ : K →+* ℂ with τ.comp (incl h) = v.1.embedding, f τ =
    ∑ w : RP K with w.1.comap (incl h) = v.1, f w.1.embedding + ∑ w : CP K with w.1.comap (incl h) = v.1, (f w.1.embedding + f (conjugate w.1.embedding)) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, sum_emb]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_) (Finset.sum_congr rfl fun w _ => ?_)
  · simp only [(over_real h _ v).1]
  · simp only [(over_real h _ v).1, (over_real h _ v).2]
    split_ifs <;> simp

theorem sum_complex (h : k ≤ K) (v : CP k) (f : (K →+* ℂ) → M) (hf : ∀ w : CP K, f (conjugate w.1.embedding) = f w.1.embedding) :
    ∑ τ : K →+* ℂ with τ.comp (incl h) = v.1.embedding, f τ = ∑ w : CP K, if w.1.comap (incl h) = v.1 then f w.1.embedding else 0 := by
  rw [Finset.sum_filter, sum_emb, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [comap_eq, hf]
    by_cases a : w.1.embedding.comp (incl h) = v.1.embedding
    · have b : ¬ (conjugate w.1.embedding).comp (incl h) = v.1.embedding := by
        rw [ComplexEmbedding.conjugate_comp, a]; exact ne_conj v
      rw [if_pos a, if_neg b, if_pos (.inl a), add_zero]
    · simp only [a, false_or, if_false, zero_add]
  · exact fun w _ => if_neg fun e => isComplex_iff.1 v.2 (by rw [← e]; exact (isReal_iff.1 w.2).comp _)

theorem fib (p : InfinitePlace k → Prop) [Fintype {v // p v}] (x : InfinitePlace k) (m : M) :
    (∑ v : {v // p v}, if x = v.1 then m else 0) = if p x then m else 0 := by
  split_ifs with hp
  · rw [Finset.sum_eq_single ⟨x, hp⟩ (fun v _ n => if_neg fun e => n (Subtype.ext e.symm)) (by simp), if_pos rfl]
  · exact Finset.sum_eq_zero fun v _ => if_neg fun e => hp (by rw [e]; exact v.2)

def hom {α : Type} (f : α → M) : Multiset α →+ M := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)
theorem hom_apply {α : Type} (f : α → M) (φ) : hom f φ = (φ.map f).sum := rfl

theorem gen {h : k ≤ K} {A : Isob k} {B : Isob K} (H : IsInduction h B A) (f : SymmetricPowerDeduction.RI × ℝ → M) (g : ℤ × ℂ → M) (c : M) (hg : ∀ a, g (-a.1, a.2) = g a)
    (hf : ∀ a, hom f (Arch.ind a) = c + g a) :
    ∑ v, hom f (realParameter A v) + ∑ v, hom g (complexParameter A v) =
      (Nat.card {w : CP K // (w.1.comap (incl h)).IsReal} * AutomorphicTensorProduct.rank B) • c + (∑ w, hom f (realParameter B w) + ∑ w, hom g (complexParameter B w)) := by
  have card (w) : (complexParameter B w).card = AutomorphicTensorProduct.rank B := by
    rw [complexParameter, Multiset.card_bind, AutomorphicTensorProduct.rank]
    refine congrArg _ (Multiset.map_congr rfl fun π _ => ?_)
    obtain ⟨a, -, e, -⟩ := ((((LocalCoefficients.locInf K _ π.f).2 w).1 _).2 rfl)
    show (π.f.parC w).card = _
    rw [e]; simp
  have i (w) : hom f (weilInductionComplexReal (complexParameter B w)) = AutomorphicTensorProduct.rank B • c + hom g (complexParameter B w) := by
    rw [← card w, hom_apply, weilInductionComplexReal, Multiset.map_bind, Multiset.sum_bind]
    refine (congrArg _ (Multiset.map_congr rfl fun a _ => hf a)).trans ?_
    rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, hom_apply]
  have a1 : ∑ v, hom f (realParameter A v) = ∑ w, hom f (realParameter B w) + ∑ w : CP K, if (w.1.comap (incl h)).IsReal then AutomorphicTensorProduct.rank B • c + hom g (complexParameter B w) else 0 := by
    have (v : RP k) : hom f (realParameter A v) = (∑ w : RP K, if w.1.comap (incl h) = v.1 then hom f (realParameter B w) else 0) +
        ∑ w : CP K, if w.1.comap (incl h) = v.1 then AutomorphicTensorProduct.rank B • c + hom g (complexParameter B w) else 0 := by
      rw [H.real, map_add, map_sum, map_sum, Finset.sum_filter, Finset.sum_filter]
      simp only [i]
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => ?_)) (Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => fib _ _ _))
    exact (fib _ _ _).trans (if_pos (w.2.comap _))
  have a2 : ∑ v, hom g (complexParameter A v) = ∑ w : CP K, if (w.1.comap (incl h)).IsComplex then hom g (complexParameter B w) else 0 := by
    have (v : CP k) : hom g (complexParameter A v) = ∑ w : CP K, if w.1.comap (incl h) = v.1 then hom g (complexParameter B w) else 0 := by
      rw [← pE_complex_eq_recC₂, H.complex, map_sum, sum_complex h v (fun τ => hom g (pE B τ)) fun w => ?_]
      · simp only [pE_complex_eq_recC₂]
      · rw [pE_conjugate_embedding, pE_complex_eq_recC₂, hom_apply, hom_apply, Multiset.map_map]
        exact congrArg _ (Multiset.map_congr rfl fun a _ => hg a)
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => fib _ _ _
  rw [a1, a2, add_assoc, add_left_comm (_ • c), ← Finset.sum_add_distrib, mul_smul, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_const, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  simp only [← not_isReal_iff_isComplex]
  split_ifs <;> simp

theorem complexPlaceCharacter_sum {ι : Type} (s : Finset ι) (φ : ι → Multiset (ℤ × ℂ)) (u : ℂˣ) : Arch.complexParameterCharacter (∑ i ∈ s, φ i) u = ∑ i ∈ s, Arch.complexParameterCharacter (φ i) u :=
  map_sum (hom fun a : ℤ × ℂ => chC a.1 a.2 u) φ s

theorem res_ind (φ : Multiset (ℤ × ℂ)) : restrictRealParameterToComplex (weilInductionComplexReal φ) = φ + φ.map fun a => (-a.1, a.2) := by
  refine Arch.complex_parameter_eq_of_character_eq _ _ fun u => (Arch.tC_resRC_eq_sum_tI _ u).trans ?_
  rw [weilInductionComplexReal, Multiset.map_bind, Multiset.sum_bind, Multiset.map_add, Multiset.sum_add, Multiset.map_map, ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rw [Multiset.map_map]
  refine (Arch.sum_tI_D_eq_chC_add u a.1 a.2.im a.2.re).trans ?_
  rw [re_add_im]
  rfl

theorem tR_ind (φ : Multiset (ℤ × ℂ)) (s : ℝ) : tR (weilInductionComplexReal φ) s = 0 := by
  rw [tR, weilInductionComplexReal, Multiset.map_bind, Multiset.sum_bind]
  refine Multiset.sum_eq_zero fun y hy => ?_
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hy
  simp only [SymmetricPowerDeduction.RI.D]
  split_ifs <;> simp

end Inf
open Inf

theorem s_inf : St_inf := by
  refine ⟨fun k _ A => ⟨pE_real_eq_resRC_recR₂ A, fun w => ⟨pE_complex_eq_recC₂ A w, pE_conjugate_embedding A w⟩⟩, fun k K _ _ h A B => ⟨fun H => ?_, fun H => ?_, fun H => ⟨?_, ?_⟩⟩⟩
  · have c (τ : K →+* ℂ) : pE B τ = pE A (τ.comp (incl h)) := by
      obtain ⟨e, rfl⟩ := lift τ
      exact Arch.complex_parameter_eq_of_character_eq _ _ fun u => (H e u).1
    refine ⟨fun v w e => Arch.parR_ext _ _ ?_ fun s => ?_, c⟩
    · rw [← pE_real_eq_resRC_recR₂, ← pE_real_eq_resRC_recR₂, c, (over_real h _ v).1.2 e]
    · obtain ⟨f, -, hf, -⟩ := ray 1
      obtain ⟨x, hx⟩ := lift w.1.embedding
      rw [← characterOnNontrivialCoset_eq _ w _ s (hf s), ← characterOnNontrivialCoset_eq _ v _ s (hf s), ← (over_real h _ v).1.2 e, ← hx]
      exact (H x _).2 (hx ▸ isReal_iff.1 w.2)
  · have c (τ : k →+* ℂ) : pE A τ = ∑ τ' : K →+* ℂ with τ'.comp (incl h) = τ, pE B τ' := by
      obtain ⟨e, rfl⟩ := lift τ
      exact Arch.complex_parameter_eq_of_character_eq _ _ fun u => (H e u).1.trans ((sum_over h e fun τ => characterOnComplexUnits B τ u).trans (complexPlaceCharacter_sum _ _ u).symm)
    refine ⟨fun v => Arch.parR_ext _ _ ?_ fun s => ?_, c⟩
    · obtain ⟨r, hr⟩ : ∃ r : Multiset (SymmetricPowerDeduction.RI × ℝ) →+ Multiset (ℤ × ℂ), ∀ φ, restrictRealParameterToComplex φ = r φ := ⟨hom _, fun _ => rfl⟩
      rw [← pE_real_eq_resRC_recR₂, c, sum_over_real, hr, map_add, map_sum, map_sum]
      simp only [← hr, pE_real_eq_resRC_recR₂, pE_complex_eq_recC₂, pE_conjugate_embedding, res_ind]
    · obtain ⟨r, hr⟩ : ∃ r : Multiset (SymmetricPowerDeduction.RI × ℝ) →+ ℂ, ∀ φ, tR φ s = r φ := ⟨hom _, fun _ => rfl⟩
      obtain ⟨f, -, hf, -⟩ := ray 1
      obtain ⟨x, hx⟩ := lift v.1.embedding
      have z (w : CP K) : characterOnNontrivialCoset B w.1.embedding (f s) + characterOnNontrivialCoset B (conjugate w.1.embedding) (f s) = 0 := by
        rw [Tr.characterOnNontrivialCoset_of_not_isReal _ (isComplex_iff.1 w.2), Tr.characterOnNontrivialCoset_of_not_isReal _ fun e => isComplex_iff.1 w.2 (ComplexEmbedding.isReal_conjugate_iff.1 e), add_zero]
      rw [← characterOnNontrivialCoset_eq _ v _ s (hf s), ← hx, (H x _).2, sum_over h x fun τ => characterOnNontrivialCoset B τ (f s), hx, sum_over_real, hr, map_add, map_sum, map_sum]
      simp only [← hr, z, tR_ind, characterOnNontrivialCoset_eq _ _ _ s (hf s)]
  · have := gen H LocalLanglandsTheory.Arch.shR LocalLanglandsTheory.Arch.shC 0 (fun a => by simp only [LocalLanglandsTheory.Arch.shC, Int.natAbs_neg]) fun a => by
      simp only [hom_apply, Arch.ind, SymmetricPowerDeduction.RI.D, LocalLanglandsTheory.Arch.shC]
      split_ifs with p
      · simp [LocalLanglandsTheory.Arch.shR]
      · have : a.1.natAbs = 0 := by omega
        simp [LocalLanglandsTheory.Arch.shR, this]
    rw [smul_zero, zero_add] at this
    exact this
  · exact gen (M := Additive ℂ) H (fun a => .ofMul (realEpsilon a.1 0)) (fun a => .ofMul (I ^ a.1.natAbs)) (.ofMul I) (fun a => by simp only [Int.natAbs_neg]) fun a => by
      show ((Arch.ind a).map fun a => realEpsilon a.1 0).prod = I * I ^ a.1.natAbs
      simp only [Arch.ind, SymmetricPowerDeduction.RI.D]
      split_ifs with p
      · simp [realEpsilon, pow_succ']
      · have : a.1.natAbs = 0 := by omega
        simp [realEpsilon, this]

end MainClauses.ArithmeticGeometry.Transfer
