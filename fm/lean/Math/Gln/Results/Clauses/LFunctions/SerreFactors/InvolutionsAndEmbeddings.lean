import Gln.Results.Clauses.LFunctions.SerreFactors.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.HodgeTateWeights
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix

namespace MainClauses.ArithmeticGeometry.Factor

theorem finrank_eigenspace {E : Type} [Field E] [CharZero E] {r : ℕ} {M : Matrix (Fin r) (Fin r) E} {u : E} (hu : u * u = 1)
    (hM : M * M = 1) : (Module.finrank E (Module.End.eigenspace M.mulVecLin u) : E) = 2⁻¹ * (r + u * M.trace) := by
  have hf : ∀ x, M *ᵥ (M *ᵥ x) = x := fun x => by rw [mulVec_mulVec, hM, one_mulVec]
  have h : LinearMap.IsProj (Module.End.eigenspace M.mulVecLin u) (Matrix.toLin' ((2 : E)⁻¹ • (1 + u • M))) := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      simp only [toLin'_apply, mulVecLin_apply, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, hf]
      rw [smul_comm u, smul_add u, smul_smul u u, hu, one_smul, add_comm]
    · rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hx
      simp only [toLin'_apply, smul_mulVec, add_mulVec, one_mulVec, hx]
      rw [smul_smul u u, hu, one_smul, ← two_smul E x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [← h.trace, trace_toLin'_eq, trace_smul, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]

theorem involution : St_involution := by
  intro E _ _ r p m M u hu hM hr ht
  have e : (r : E) = p + m := by rw [← hr, Nat.cast_add]
  constructor
  · apply Nat.cast_injective (R := E)
    rw [finrank_eigenspace hu hM, ht, e]
    linear_combination (2⁻¹ * (p - m) : E) * hu
  · apply Nat.cast_injective (R := E)
    rw [finrank_eigenspace (by rw [neg_mul_neg, hu]) hM, ht, e]
    linear_combination (-(2⁻¹ * (p - m)) : E) * hu

theorem embeddings : St_embeddings := by
  intro F _
  have : IsGalois ℚ CharactersWithLocalConditions.Qb := inferInstance
  have : IsGalois F CharactersWithLocalConditions.Qb := .tower_top_of_isGalois ℚ F _
  refine ⟨fun ℓ _ σ τ => ⟨σ.symm.toRingHom.comp (ComplexEmbedding.lift CharactersWithLocalConditions.Qb τ), RingHom.ext fun x => ?_⟩, fun v => ?_,
    fun e c h => AlgEquiv.ext fun x => ComplexEmbedding.isConj_apply_apply h x⟩
  · exact (σ.apply_symm_apply _).trans (ComplexEmbedding.lift_algebraMap_apply CharactersWithLocalConditions.Qb τ x)
  · have hv := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 v.2)
    have he := ComplexEmbedding.lift_comp_algebraMap CharactersWithLocalConditions.Qb v.1.embedding
    obtain ⟨c, hc⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := F) (ComplexEmbedding.lift CharactersWithLocalConditions.Qb v.1.embedding)
      (ComplexEmbedding.conjugate (ComplexEmbedding.lift CharactersWithLocalConditions.Qb v.1.embedding)) (by
        refine RingHom.ext fun x => ?_
        rw [RingHom.comp_apply, RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq, ComplexEmbedding.lift_algebraMap_apply,
          ← ComplexEmbedding.conjugate_coe_eq, hv])
    exact ⟨_, c.symm, by rw [he, InfinitePlace.mk_embedding], hc.symm⟩

theorem unique : St_unique := by
  intro F _ ℓ _ σ r R D D' w w' h h'
  obtain ⟨ext, real, -⟩ := embeddings F
  have hodge : D.hodge = D'.hodge := funext fun τ => by
    obtain ⟨e, rfl⟩ := ext ℓ σ τ
    exact (h.weights e).unique (h'.weights e)
  refine ⟨fun hr => ?_, ?_⟩
  · obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have key : (D.hodge τ).map (w - ·) = (D.hodge τ).map (w' - ·) := by rw [← h.symm τ, hodge, h'.symm τ]
    obtain ⟨e, rfl⟩ := ext ℓ σ τ
    obtain ⟨-, a, ha, -⟩ := h.weights e
    rw [← ha, Multiset.map_map, Multiset.map_map] at key
    have k : ∑ i, (w - a i) = ∑ i, (w' - a i) := congrArg Multiset.sum key
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_left_inj] at k
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hr.ne') k
  · rintro rfl
    have fin : ∀ v, D.linv v = D'.linv v ∧ D.eps v = D'.eps v := fun v => by
      obtain ⟨V, hV⟩ := (h.finite v).1
      exact ⟨((h.finite v).2 V hV).1.trans ((h'.finite v).2 V hV).1.symm, ((h.finite v).2 V hV).2.trans ((h'.finite v).2 V hV).2.symm⟩
    have inf : ∀ v, D.plus v = D'.plus v ∧ D.minus v = D'.minus v := fun v => by
      obtain ⟨e, c, he, hc⟩ := real v
      have l : D.lower w v = D'.lower w v := by unfold LocalFactors.lower; rw [hodge]
      have a := h.sign v e c he hc
      have b := h'.sign v e c he hc
      rw [l] at a
      exact ⟨Nat.add_right_cancel (a.1.symm.trans b.1), Nat.add_right_cancel (a.2.symm.trans b.2)⟩
    have e1 : D.linv = D'.linv := funext fun v => (fin v).1
    have e2 : D.eps = D'.eps := funext fun v => (fin v).2
    have e3 : D.plus = D'.plus := funext fun v => (inf v).1
    have e4 : D.minus = D'.minus := funext fun v => (inf v).2
    cases D
    cases D'
    rw [LocalFactors.mk.injEq]
    exact ⟨e1, e2, hodge, e3, e4⟩

theorem deligne : MainClauses.ArithmeticGeometry.LocalConstantsAreDeligne := by
  have hW : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  have hP : WeilDeligneTheory.T.Psi := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1
  have hR : WeilDeligneTheory.T.Rec := (WeilDeligneTheory.mainCFT ClassFieldsTheory.reciprocity_main_statements.classFieldTheory_of_inputs).1
  refine ⟨Classical.epsilon_spec ClassFieldsTheory.reciprocity_main_statements.d41.1, fun x => ⟨Classical.epsilon_spec (ClassFieldsTheory.reciprocity_main_statements.lr x).exists, hR.spec x,
    Classical.epsilon_spec (hP.std x).1.exists, (hP.std x).2, (hP.sd x _ (hP.std x).2).1, (hP.sd x _ (hP.std x).2).2, ?_,
    fun u => Classical.epsilon_spec ((hW.mem x u).1 u.2)⟩⟩
  obtain ⟨m, d, -⟩ := hW.phi x
  have one := hW.mul x 1 (one_mem _) 1 (one_mem _)
  have inv := hW.mul x _ m _ (inv_mem m)
  rw [mul_one] at one
  rw [mul_inv_cancel] at inv
  exact (hW.ker x _ (inv_mem m)).2.1 (by omega)

end MainClauses.ArithmeticGeometry.Factor
