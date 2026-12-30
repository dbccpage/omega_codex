import Gln.Results.Clauses.GaloisRepresentations.Artin.Steps

set_option autoImplicit false

open Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Artin
open LocalLanglandsTheory WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal)

section
variable {G : Type} [Group G] {n n' : ℕ}

theorem mem_invariants (r : G →* LocalLanglandsTheory.Mat n) (v : Fin n → ℂ) : v ∈ invariants r ↔ ∀ g, r g *ᵥ v = v := by
  simp only [invariants, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

def directSumRep₃ (r : G →* LocalLanglandsTheory.Mat n) (r' : G →* LocalLanglandsTheory.Mat n') : G →* LocalLanglandsTheory.Mat (n + n') where
  toFun g := (Matrix.fromBlocks (r g) 0 0 (r' g)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  map_one' := by rw [map_one, map_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  map_mul' g h := by
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, map_mul, map_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem directSumRep_apply (r : G →* LocalLanglandsTheory.Mat n) (r' : G →* LocalLanglandsTheory.Mat n') (g : G) :
    directSumRep₃ r r' g = (Matrix.fromBlocks (r g) 0 0 (r' g)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

theorem trace_dsum_eq_add (r : G →* LocalLanglandsTheory.Mat n) (r' : G →* LocalLanglandsTheory.Mat n') (g : G) : (directSumRep₃ r r' g).trace = (r g).trace + (r' g).trace := by
  simp [directSumRep_apply, Matrix.trace, Fin.sum_univ_add]

theorem mem_invariants_directSumRep_iff (r : G →* LocalLanglandsTheory.Mat n) (r' : G →* LocalLanglandsTheory.Mat n') (x : Fin n ⊕ Fin n' → ℂ) :
    x ∘ finSumFinEquiv.symm ∈ invariants (directSumRep₃ r r') ↔ x ∘ Sum.inl ∈ invariants r ∧ x ∘ Sum.inr ∈ invariants r' := by
  have e : (x ∘ finSumFinEquiv.symm) ∘ (finSumFinEquiv (m := n) (n := n')).symm.symm = x := by
    funext i; simp
  simp only [mem_invariants, directSumRep_apply, Matrix.submatrix_mulVec_equiv, e, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  constructor
  · intro h
    refine ⟨fun g => funext fun i => ?_, fun g => funext fun i => ?_⟩
    · have := congrFun (h g) (finSumFinEquiv (Sum.inl i))
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using this
    · have := congrFun (h g) (finSumFinEquiv (Sum.inr i))
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using this
  · rintro ⟨h, h'⟩ g
    rw [h g, h' g, Sum.elim_comp_inl_inr]

theorem mem_invariants_of_mem_directSumRep (r : G →* LocalLanglandsTheory.Mat n) (r' : G →* LocalLanglandsTheory.Mat n') (v : Fin (n + n') → ℂ) (hv : v ∈ invariants (directSumRep₃ r r')) :
    (v ∘ finSumFinEquiv) ∘ Sum.inl ∈ invariants r ∧ (v ∘ finSumFinEquiv) ∘ Sum.inr ∈ invariants r' := by
  refine (mem_invariants_directSumRep_iff r r' _).1 ?_
  have e : (v ∘ finSumFinEquiv) ∘ (finSumFinEquiv (m := n) (n := n')).symm = v := by
    funext i; simp
  rw [e]; exact hv

def invariantsDirectSumEquiv (r : G →* LocalLanglandsTheory.Mat n) (r' : G →* LocalLanglandsTheory.Mat n') : invariants (directSumRep₃ r r') ≃ₗ[ℂ] invariants r × invariants r' where
  toFun v := (⟨_, (mem_invariants_of_mem_directSumRep r r' v.1 v.2).1⟩, ⟨_, (mem_invariants_of_mem_directSumRep r r' v.1 v.2).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨Sum.elim x.1.1 x.2.1 ∘ finSumFinEquiv.symm, (mem_invariants_directSumRep_iff r r' _).2 ⟨x.1.2, x.2.2⟩⟩
  left_inv v := by
    refine Subtype.ext (funext fun i => ?_)
    show Sum.elim ((v.1 ∘ finSumFinEquiv) ∘ Sum.inl) ((v.1 ∘ finSumFinEquiv) ∘ Sum.inr) (finSumFinEquiv.symm i) = v.1 i
    rw [Sum.elim_comp_inl_inr, Function.comp_apply, Equiv.apply_symm_apply]
  right_inv x := by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
    · show Sum.elim x.1.1 x.2.1 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = x.1.1 i
      rw [Equiv.symm_apply_apply, Sum.elim_inl]
    · show Sum.elim x.1.1 x.2.1 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = x.2.1 i
      rw [Equiv.symm_apply_apply, Sum.elim_inr]

theorem finrank_invariants_directSumRep (r : G →* LocalLanglandsTheory.Mat n) (r' : G →* LocalLanglandsTheory.Mat n') :
    Module.finrank ℂ (invariants (directSumRep₃ r r')) = Module.finrank ℂ (invariants r) + Module.finrank ℂ (invariants r') := by
  rw [(invariantsDirectSumEquiv r r').finrank_eq, Module.finrank_prod]

theorem finrank_le_of_intertwine (r r' : G →* LocalLanglandsTheory.Mat n) (a b : LocalLanglandsTheory.Mat n) (hab : b * a = 1) (h : ∀ g, r g * a = a * r' g) :
    Module.finrank ℂ (invariants r') ≤ Module.finrank ℂ (invariants r) := by
  have hm : ∀ v ∈ invariants r', a.mulVecLin v ∈ invariants r := by
    intro v hv
    rw [mem_invariants] at hv ⊢
    intro g
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h g, ← Matrix.mulVec_mulVec, hv g]
  refine LinearMap.finrank_le_finrank_of_injective (f := a.mulVecLin.restrict hm) fun x y hxy => Subtype.ext ?_
  have h1 : a *ᵥ x.1 = a *ᵥ y.1 := congrArg Subtype.val hxy
  have h2 := congrArg (fun v => b *ᵥ v) h1
  simpa only [Matrix.mulVec_mulVec, hab, Matrix.one_mulVec] using h2

theorem finrank_eq_of_intertwine (r r' : G →* LocalLanglandsTheory.Mat n) (a : LocalLanglandsTheory.Mat n) (ha : a * aᴴ = 1) (h : ∀ g, r g * a = a * r' g) :
    Module.finrank ℂ (invariants r) = Module.finrank ℂ (invariants r') := by
  have ha' : aᴴ * a = 1 := mul_eq_one_comm.1 ha
  refine le_antisymm (finrank_le_of_intertwine r' r aᴴ a ha fun g => ?_) (finrank_le_of_intertwine r r' a aᴴ ha' h)
  calc r' g * aᴴ = (aᴴ * a) * r' g * aᴴ := by rw [ha', one_mul]
    _ = aᴴ * (a * r' g) * aᴴ := by simp only [mul_assoc]
    _ = aᴴ * r g * (a * aᴴ) := by rw [← h g]; simp only [mul_assoc]
    _ = aᴴ * r g := by rw [ha, mul_one]

theorem finrank_irred (r : G →* LocalLanglandsTheory.Mat n) (hr : Irred r) :
    Module.finrank ℂ (invariants r) = if ∀ g, (r g).trace = 1 then 1 else 0 := by
  obtain ⟨hn, hV⟩ := hr
  split_ifs with h
  · have h1 : n = 1 := by
      have := h 1
      rw [map_one, Matrix.trace_one, Fintype.card_fin] at this
      exact_mod_cast this
    subst h1
    have ht : invariants r = ⊤ := by
      refine eq_top_iff.2 fun v _ => (mem_invariants r v).2 fun g => ?_
      have e : r g = 1 := by
        ext i j
        have := h g
        rw [Matrix.trace_fin_one] at this
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, this, Matrix.one_apply_eq]
      rw [e, Matrix.one_mulVec]
    rw [ht]; simp
  · rcases hV (invariants r) (fun g v hv => by rw [(mem_invariants r v).1 hv g]; exact hv) with hb | ht
    · rw [hb]; simp
    · exfalso
      have hf : ∀ g v, r g *ᵥ v = v := fun g v => (mem_invariants r v).1 (by rw [ht]; trivial) g
      have h0 : (fun _ : Fin n => (1 : ℂ)) ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0, hn⟩)
      have h1 : n = 1 := by
        have hs := finrank_span_singleton (K := ℂ) h0
        rcases hV (Submodule.span ℂ {fun _ : Fin n => (1 : ℂ)}) (fun g v hv => by rw [hf g v]; exact hv) with hb | hb
        · rw [hb] at hs; simp at hs
        · rw [hb] at hs; simpa using hs
      subst h1
      refine h fun g => ?_
      have := congrFun (hf g fun _ => 1) 0
      rw [Matrix.trace_fin_one]
      simpa [Matrix.mulVec, dotProduct] using this
end

theorem isArtin_directSum {k : Fld} {n n' : ℕ} (r : Gal k →* LocalLanglandsTheory.Mat n) (r' : Gal k →* LocalLanglandsTheory.Mat n') (h : IsArtin r) (h' : IsArtin r') : IsArtin (directSumRep₃ r r') := by
  obtain ⟨u, N, hN, t⟩ := h
  obtain ⟨u', N', hN', t'⟩ := h'
  refine ⟨fun g => ?_, N ⊔ N', inferInstance, fun g hg => ?_⟩
  · rw [directSumRep_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, u g, u' g, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  · rw [directSumRep_apply, t g (IntermediateField.fixingSubgroup_le le_sup_left hg), t' g (IntermediateField.fixingSubgroup_le le_sup_right hg),
      Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

theorem s_sums : St_sums := fun _ _ r =>
  ⟨fun _ r' h h' => ⟨directSumRep₃ r r', isArtin_directSum r r' h h', trace_dsum_eq_add r r', finrank_invariants_directSumRep r r'⟩, finrank_eq_of_intertwine r, finrank_irred r⟩

end MainClauses.ArithmeticGeometry.Artin
