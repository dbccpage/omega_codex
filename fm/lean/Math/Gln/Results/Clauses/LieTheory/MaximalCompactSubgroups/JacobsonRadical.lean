import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.BurnsideBlocks

set_option autoImplicit false

noncomputable section

open Matrix

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Split

theorem exists_killed {R : Type} [Ring R] (I : Ideal R) [I.IsTwoSided] (h0 : I ≠ ⊥) (hn : IsNilpotent I) :
    ∃ x ∈ I, x ≠ 0 ∧ ∀ y ∈ I, y * x = 0 := by
  by_contra h
  push Not at h
  have key (k : ℕ) : ∃ x ∈ I, x ≠ 0 ∧ x ∈ I ^ k := by
    induction k with
    | zero =>
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact ⟨x, hx, hx0, by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial⟩
    | succ k ih =>
      obtain ⟨x, hx, hx0, hk⟩ := ih
      obtain ⟨y, hy, hy0⟩ := h x hx hx0
      exact ⟨y * x, I.mul_mem_left y hx, hy0, by rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hy hk⟩
  obtain ⟨k, hk⟩ := hn
  obtain ⟨x, -, hx0, hx⟩ := key k
  rw [hk] at hx
  exact hx0 hx

theorem finrank_lt {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (D : E →ₗ[ℂ] E) (W : Submodule ℂ E) {x : E}
    (hx : x ∈ W) (h0 : x ≠ 0) (hD : D x = 0) : Module.finrank ℂ (W.map D) < Module.finrank ℂ W := by
  have h := LinearMap.finrank_range_add_finrank_ker (D.domRestrict W)
  rw [LinearMap.range_domRestrict] at h
  have : Nontrivial (LinearMap.ker (D.domRestrict W)) :=
    ⟨⟨⟨⟨x, hx⟩, hD⟩, 0, fun h => h0 (congrArg (fun z => z.1.1) h)⟩⟩
  have := Module.finrank_pos (R := ℂ) (M := LinearMap.ker (D.domRestrict W))
  omega

end Split

open Blocks Split in
theorem st_split : St_Split := by
  intro n _ _ H ns
  obtain ⟨B, hB⟩ := exists_alg (S := subgroupMatrices H) ⟨1, H.one_mem, rfl⟩ (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, H.mul_mem ha hb, rfl⟩)
  have : IsArtinianRing B := IsArtinianRing.of_finite ℂ B
  have h0 : Ring.jacobson B ≠ ⊥ := fun h => by
    have := IsArtinianRing.isSemisimpleRing_iff_jacobson.2 h
    exact ns ((semisimple_iff hB).2 inferInstance)
  obtain ⟨x, hx, hx0, hk⟩ := exists_killed _ h0 IsSemiprimaryRing.isNilpotent
  let U : Submodule ℂ (n → ℂ) :=
    { carrier := {v | ∀ y ∈ Ring.jacobson B, y.1 *ᵥ v = 0}
      add_mem' := fun ha hb y hy => by rw [mulVec_add, ha y hy, hb y hy, add_zero]
      zero_mem' := fun y _ => mulVec_zero _
      smul_mem' := fun c v hv y hy => by rw [mulVec_smul, hv y hy, smul_zero] }
  obtain ⟨q, hq⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨e, he1, he2⟩ : ∃ e : Matrix n n ℂ, (∀ v, e *ᵥ v ∈ U) ∧ ∀ v ∈ U, e *ᵥ v = v := by
    refine ⟨LinearMap.toMatrix' (U.subtype ∘ₗ q), fun v => ?_, fun v hv => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
    · exact (q v).2
    · exact congrArg Subtype.val (LinearMap.congr_fun hq ⟨v, hv⟩)
  have hxe : x.1 * e = 0 := ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, zero_mulVec]; exact he1 v x hx
  have hex : e * x.1 = x.1 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec]
    refine he2 _ fun y hy => ?_
    have h : y.1 * x.1 = 0 := congrArg Subtype.val (hk y hy)
    rw [mulVec_mulVec, h, zero_mulVec]
  refine ⟨e, ⟨ext_iff_mulVec.2 fun v => ?_, fun h hh => ext_iff_mulVec.2 fun v => ?_⟩, ?_⟩
  · rw [← mulVec_mulVec, he2 _ (he1 v)]
  · have hm : h.val *ᵥ (e *ᵥ v) ∈ U := fun y hy => by
      have hb : h.val ∈ B := (hB _).2 (Submodule.subset_span ⟨h, hh, rfl⟩)
      have hj : y * ⟨h.val, hb⟩ ∈ Ring.jacobson B := Ideal.mul_mem_right _ _ hy
      have h1 : (y * ⟨h.val, hb⟩ : B).1 *ᵥ (e *ᵥ v) = 0 := he1 v _ hj
      rw [MulMemClass.coe_mul, ← mulVec_mulVec] at h1
      exact h1
    rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, he2 _ hm, sub_self, zero_mulVec]
  · let D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
      { toFun := diag e
        map_add' := fun a b => by simp only [diag, mul_add, add_mul]; abel
        map_smul' := fun c a => by simp only [diag, mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply] }
    have hD : D x.1 = 0 := by
      change e * x.1 * e + (1 - e) * x.1 * (1 - e) = 0
      rw [sub_mul, one_mul, hex, hxe, sub_self, zero_mul, add_zero]
    have h := finrank_lt D _ ((hB _).1 x.2) (fun h => hx0 (Subtype.ext h)) hD
    rw [Submodule.map_span] at h
    exact h

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
