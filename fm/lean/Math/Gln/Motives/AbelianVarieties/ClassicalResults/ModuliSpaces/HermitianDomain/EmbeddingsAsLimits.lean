import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.PrincipleBLemmas

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Polynomial IntermediateField

namespace PrincipleBLemmas

theorem finite_of_bound {K E : Type} [Field K] [CharZero K] [Field E] [Algebra K E] (C : ℕ)
    (h : ∀ x : E, ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ C ∧ aeval x p = 0) : FiniteDimensional K E := by
  have : Algebra.IsAlgebraic K E := ⟨fun x => let ⟨p, a, _, b⟩ := h x; ⟨p, a, b⟩⟩
  by_contra hn
  obtain ⟨M, _, hM⟩ := exists_lt_finrank_of_infinite_dimensional hn C
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K M
  rw [Field.primitive_element_iff_minpoly_natDegree_eq] at hα
  obtain ⟨p, h0, h1, h2⟩ := h α
  have h3 : aeval α p = 0 := by
    apply (algebraMap M E).injective
    rw [← aeval_algebraMap_apply, map_zero]; exact h2
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K α h0 h3)
  omega

theorem primitive {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] (M : IntermediateField K L) [FiniteDimensional K M] :
    ∃ z : L, K⟮z⟯ = M := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K M
  exact ⟨α, by rw [← lift_adjoin_simple, hα, lift_top]⟩

theorem eq_on_adjoin {K L Ω : Type} [Field K] [Field L] [Algebra K L] [Field Ω] (f g : L →+* Ω) (S : Set L)
    (h : ∀ k, f (algebraMap K L k) = g (algebraMap K L k)) (h' : ∀ x ∈ S, f x = g x) {x : L} (hx : x ∈ adjoin K S) : f x = g x :=
  adjoin_le_subfield K S (K := f.eqLocusField g) (by rintro _ ⟨k, rfl⟩; exact h k) h' hx

theorem exists_of_orbit {G L Ω : Type} [Group G] [Field L] [Algebra ℂ L] [Field Ω] (act : G →* (L ≃ₐ[ℂ] L)) (f g : L →+* Ω)
    (h : ∀ x, (∀ γ, act γ x = x) → f x = g x) (z : L) (hz : (Set.range fun γ => act γ z).Finite) : ∃ γ, f z = g (act γ z) := by
  classical
  let p : L[X] := ∏ y ∈ hz.toFinset, (X - C y)
  have h1 (γ : G) : p.map (act γ : L →+* L) = p := by
    simp only [p, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_nbij (fun y => act γ y) ?_ (act γ).injective.injOn ?_ fun _ _ => rfl
    · intro y hy
      obtain ⟨γ', rfl⟩ := hz.mem_toFinset.1 hy
      exact hz.mem_toFinset.2 ⟨γ * γ', by simp⟩
    · intro y hy
      obtain ⟨γ', rfl⟩ := hz.mem_toFinset.1 hy
      refine ⟨act (γ⁻¹ * γ') z, hz.mem_toFinset.2 ⟨_, rfl⟩, ?_⟩
      show (act γ * act (γ⁻¹ * γ')) z = act γ' z
      rw [← map_mul, mul_inv_cancel_left]
  have h2 : p.map f = p.map g := by
    ext n
    rw [coeff_map, coeff_map]
    refine h _ fun γ => ?_
    have := congrArg (coeff · n) (h1 γ)
    simp only [coeff_map] at this
    exact this
  have h3 : (p.map f).eval (f z) = 0 := by
    simp only [p, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (hz.mem_toFinset.2 ⟨1, by simp⟩) (sub_self _)
  rw [h2] at h3
  simp only [p, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at h3
  obtain ⟨y, hy, h4⟩ := Finset.prod_eq_zero_iff.1 h3
  obtain ⟨γ, rfl⟩ := hz.mem_toFinset.1 hy
  exact ⟨γ, sub_eq_zero.1 h4⟩

end PrincipleBLemmas
open PrincipleBLemmas

theorem stLimit : StLimit := by
  classical
  intro g D F
  let K := adjoin ℂ (F.s : Set F.L)
  have : CharZero K := algebraRat.charZero _
  have le : Algebra.adjoin ℂ (F.s : Set F.L) ≤ K.toSubalgebra := algebra_adjoin_le_adjoin _ _
  let j : Algebra.adjoin ℂ (F.s : Set F.L) →+* K := (Subalgebra.inclusion le).toRingHom
  have hj : Function.Injective j := Subalgebra.inclusion_injective le
  have hp (x : F.L) (p : (Algebra.adjoin ℂ (F.s : Set F.L))[X]) : aeval x (p.map j) = aeval x p := by
    rw [aeval_def, eval₂_map, aeval_def]; rfl
  have hK (γ) (k : K) : F.act γ (algebraMap K F.L k) = algebraMap K F.L k :=
    eq_on_adjoin (F.act γ : F.L →+* F.L) (RingHom.id _) _ (F.act γ).commutes (F.fixed γ) k.2
  let E : IntermediateField K F.L :=
    (⨅ γ, (F.act γ : F.L →+* F.L).eqLocusField (RingHom.id _)).toIntermediateField fun k => Subfield.mem_iInf.2 fun γ => hK γ k
  have hE (x) : x ∈ E ↔ ∀ γ, F.act γ x = x := Subfield.mem_iInf
  obtain ⟨C, hC⟩ := F.degree
  have : FiniteDimensional K E := finite_of_bound C fun x => by
    obtain ⟨p, h0, h1, h2⟩ := hC x ((hE _).1 x.2)
    refine ⟨p.map j, (Polynomial.map_ne_zero_iff hj).2 h0, natDegree_map_le.trans h1, ?_⟩
    apply (algebraMap E F.L).injective
    rw [← aeval_algebraMap_apply, map_zero, hp]; exact h2
  obtain ⟨α, hα⟩ := primitive E
  refine ⟨insert α F.s, fun Ω _ _ δ h1 h2 w => ?_⟩
  have h3 (k : K) : δ (algebraMap K F.L k) = algebraMap F.L Ω (algebraMap K F.L k) :=
    eq_on_adjoin δ (algebraMap F.L Ω) _ h1 (fun x hx => h2 x (Finset.mem_insert_of_mem hx)) k.2
  have : FiniteDimensional K (adjoin K (w : Set F.L)) := finiteDimensional_adjoin fun x _ => by
    obtain ⟨p, h0, h⟩ := fld_algebraic F x
    exact IsAlgebraic.isIntegral ⟨p.map j, (Polynomial.map_ne_zero_iff hj).2 h0, (hp x p).trans h⟩
  obtain ⟨z, hz⟩ := primitive (adjoin K (w : Set F.L))
  obtain ⟨γ, hγ⟩ := exists_of_orbit F.act δ (algebraMap F.L Ω)
    (fun x hx => eq_on_adjoin δ (algebraMap F.L Ω) {α} h3 (by rintro _ rfl; exact h2 _ (Finset.mem_insert_self _ _))
      (hα.ge ((hE x).2 hx))) z
    ((finite_conj _ (fld_algebraic F z)).subset (by
      rintro _ ⟨γ, rfl⟩; exact ⟨(F.act γ : F.L →+* F.L), (F.act γ).commutes, F.fixed γ, rfl⟩))
  refine ⟨γ, fun x hx => eq_on_adjoin δ ((algebraMap F.L Ω).comp (F.act γ : F.L →+* F.L)) {z}
    (fun k : K => (h3 k).trans (congrArg _ (hK γ k).symm)) (by rintro _ rfl; exact hγ) (hz.ge (subset_adjoin _ _ hx))⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
