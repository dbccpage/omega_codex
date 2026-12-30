import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Defs

noncomputable section

open NumberField IsDedekindDomain Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.FrobeniusRootsLocalRing

local notation "Qb" => AlgebraicClosure ℚ

theorem exists_factor {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* C) (i : B →+* C)
    (hi : Function.Injective i) (h : ∀ a, ∃ b, i b = f a) : ∃ s : A →+* B, i.comp s = f := by
  choose s hs using h
  refine ⟨⟨⟨⟨s, hi ?_⟩, fun x y => hi ?_⟩, hi ?_, fun x y => hi ?_⟩, RingHom.ext hs⟩
  · simp only [hs, map_one]
  · simp only [hs, map_mul]
  · simp only [hs, map_zero]
  · simp only [hs, map_add]

theorem exists_eq_of_pow_card {K F : Type} [Field K] [Finite K] [CommRing F] [IsDomain F] (j : K →+* F) {x : F}
    (hx : x ^ Nat.card K = x) : ∃ y, j y = x := by
  classical
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hx
  have hd := FiniteField.X_pow_card_sub_X_natDegree_eq K (Fintype.one_lt_card (α := K))
  have hm : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Fintype.one_lt_card)
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [FiniteField.roots_X_pow_card_sub_X, hd]; rfl)
  rw [FiniteField.roots_X_pow_card_sub_X] at hp
  have hp' : (∏ a : K, (X - C a) : K[X]) = X ^ Fintype.card K - X := hp
  have h0 := congrArg (eval₂RingHom j x) hp'
  simp only [map_prod, map_sub, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C, hx, sub_self] at h0
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.1 h0
  exact ⟨a, (sub_eq_zero.1 ha).symm⟩

theorem eq_of_pow_eq {A : Type} [CommRing A] [IsDomain A] {P : Ideal A} (hP : P ≠ ⊤) {q : ℕ} (hq : (q : A) ∈ P) {a b : A}
    (ha : a ^ q = a) (hb : b ^ q = b) (h : a - b ∈ P) : a = b := by
  by_contra hne
  have h1 := geom_sum₂_mul a b q
  rw [ha, hb] at h1
  have h2 : (∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i)) = 1 :=
    mul_right_cancel₀ (sub_ne_zero.2 hne) (by rw [h1, one_mul])
  have h3 := congrArg (Ideal.Quotient.mk P) h2
  have hq' : (q : A ⧸ P) = 0 := by rw [← map_natCast (Ideal.Quotient.mk P)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hq
  simp only [map_sum, map_mul, map_pow] at h3
  rw [Ideal.Quotient.eq.2 h, geom_sum₂_self, hq', zero_mul] at h3
  exact hP ((Ideal.eq_top_iff_one P).2 (Ideal.Quotient.eq_zero_iff_mem.1 h3.symm))

theorem exists_root_of_unity {P : Ideal (𝓞 Qb)} (hP : P.IsPrime) {n : ℕ} (hn : 0 < n) {x : 𝓞 Qb ⧸ P} (hx : x ^ n = 1) :
    ∃ τ : 𝓞 Qb, τ ^ n = 1 ∧ Ideal.Quotient.mk P τ = x := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  have hζ' : IsPrimitiveRoot (⟨ζ, hζ.isIntegral hn⟩ : 𝓞 Qb) n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 Qb) Qb) hζ RingOfIntegers.coe_injective
  have h0 := congrArg (eval₂RingHom (Ideal.Quotient.mk P) x) (X_pow_sub_one_eq_prod hn hζ')
  simp only [map_prod, map_sub, map_pow, map_one, coe_eval₂RingHom, eval₂_X, eval₂_C, hx, sub_self] at h0
  obtain ⟨a, h, ha⟩ := Finset.prod_eq_zero_iff.1 h0.symm
  exact ⟨a, (mem_nthRootsFinset hn 1).1 h, (sub_eq_zero.1 ha).symm⟩

theorem coe_smul (g : Gal(Qb/ℚ)) (x : 𝓞 Qb) : ((g • x : 𝓞 Qb) : Qb) = g (x : Qb) := rfl

theorem coe_algebraMap (k : IntermediateField ℚ Qb) (a : 𝓞 k) :
    ((algebraMap (𝓞 k) (𝓞 Qb) a : 𝓞 Qb) : Qb) = ((a : k) : Qb) := rfl

theorem card_mem {K : Type} [Field K] [Finite K] {P : Ideal (𝓞 Qb)} (j : K →+* 𝓞 Qb ⧸ P) : (Nat.card K : 𝓞 Qb) ∈ P := by
  have := Fintype.ofFinite K
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← map_natCast j, Nat.card_eq_fintype_card,
    FiniteField.cast_card_eq_zero, map_zero]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.FrobeniusRootsLocalRing
