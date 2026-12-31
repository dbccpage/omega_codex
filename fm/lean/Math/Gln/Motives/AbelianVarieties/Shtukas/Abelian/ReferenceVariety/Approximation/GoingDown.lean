import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.Family
open Filter MvPolynomial

section General
variable {σ O S : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem isIntegrallyClosed : IsIntegrallyClosed (MvPolynomial σ O) := by
  let K := FractionRing O
  have : IsIntegrallyClosed (MvPolynomial σ K) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have inj := map_injective (σ := σ) _ (IsFractionRing.injective O K)
  have : FaithfulSMul (MvPolynomial σ O) (MvPolynomial σ K) := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  suffices IsIntegrallyClosedIn (MvPolynomial σ O) (MvPolynomial σ K) from
    .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (MvPolynomial σ K)
  refine isIntegrallyClosedIn_iff.2 ⟨inj, fun {p} hp => mem_range_map_iff_coeffs_subset.2 fun c hc => ?_⟩
  obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_iff_isIntegral_coeff.1 hp n)

theorem exists_hom (split : ∀ q : Polynomial O, q.Monic → q.Splits) [CommRing S] [IsDomain S] (a : MvPolynomial σ O →+* S)
    (inj : Function.Injective a) (int : a.IsIntegral) (Q : Ideal S) [Q.IsPrime] (t : σ → O) (h : ∀ i, a (X i - C (t i)) ∈ Q) :
    ∃ ψ : S →+* O, (∀ i, ψ (a (X i)) = t i) ∧ ∀ s, a (C (ψ s)) - s ∈ Q := by
  have := isIntegrallyClosed (σ := σ) (O := O)
  algebraize [a]
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial σ O) S).2 inj
  have := RingHom.ker_isPrime (eval t)
  have k (J : Ideal S) (h : ∀ i, a (X i - C (t i)) ∈ J) :
      (Ideal.Quotient.mk J).comp a = (((Ideal.Quotient.mk J).comp a).comp C).comp (eval t) :=
    ringHom_ext (by simp) fun i => by simpa [Ideal.Quotient.eq] using h i
  obtain ⟨P, le, _, o⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := RingHom.ker (eval t)) (q := Q.under _) Q
    fun f (e : _ = 0) => Ideal.Quotient.eq_zero_iff_mem (I := Q) |>.1 <| (RingHom.congr_fun (k Q h) f).trans (by simp [e])
  have o (f) : a f ∈ P ↔ eval t f = 0 := (P.mem_of_liesOver (RingHom.ker (eval t)) f).symm
  replace k := k P fun i => (o _).2 (by simp)
  set j := ((Ideal.Quotient.mk P).comp a).comp C
  have bij : Function.Bijective j := by
    refine ⟨(injective_iff_map_eq_zero j).2 fun c e => by simpa using (o _).1 (Ideal.Quotient.eq_zero_iff_mem.1 e), fun s => ?_⟩
    have i : ((Ideal.Quotient.mk P).comp a).IsIntegral := Algebra.IsIntegral.isIntegral (R := MvPolynomial σ O) (A := S ⧸ P)
    rw [k] at i
    obtain ⟨q, mon, e⟩ := i.tower_top _ _ s
    rw [(split q mon).eq_prod_roots_of_monic mon, Polynomial.eval₂_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at e
    obtain ⟨c, -, e⟩ := Multiset.mem_map.1 e
    exact ⟨c, Eq.symm (by simpa [sub_eq_zero] using e)⟩
  let E := RingEquiv.ofBijective j bij
  refine ⟨(E.symm : S ⧸ P →+* O).comp (Ideal.Quotient.mk P), fun i => E.symm_apply_eq.2 ?_,
    fun s => le (Ideal.Quotient.eq.1 (E.apply_symm_apply _))⟩
  exact (RingHom.congr_fun k (X i)).trans (congrArg j (eval_X i))

end General

variable {σ ι B : Type} [CommRing B] [Algebra ℚ B]

theorem aeval_eq_zero {S : Type} [CommRing S] (j : S →+* B) (inj : Function.Injective j) (ψ : S →+* Qbar) (z : ι → S)
    {f : MvPolynomial ι ℚ} (h : aeval (j ∘ z) f = 0) : aeval (ψ ∘ z) f = 0 := by
  obtain ⟨n, s, n0, a, b⟩ : ∃ (n : ℕ) (s : S), n ≠ 0 ∧ j s = n * aeval (j ∘ z) f ∧ ψ s = n * aeval (ψ ∘ z) f := by
    clear h
    induction f using MvPolynomial.induction_on with
    | C q =>
      have k (K : Type) [CommRing K] [Algebra ℚ K] : (q.num : K) = q.den * algebraMap ℚ K q := by
        rw [← map_natCast (algebraMap ℚ K), ← map_mul, Rat.den_mul_eq_num, map_intCast]
      exact ⟨q.den, q.num, q.den_nz, by rw [map_intCast, aeval_C, k], by rw [map_intCast, aeval_C, k]⟩
    | add f g a b =>
      obtain ⟨n, s, n0, a, a'⟩ := a
      obtain ⟨k, r, k0, b, b'⟩ := b
      refine ⟨n * k, k * s + n * r, mul_ne_zero n0 k0, ?_, ?_⟩ <;>
        simp only [map_add, map_mul, map_natCast, a, a', b, b', Nat.cast_mul] <;> ring
    | mul_X f i a =>
      obtain ⟨n, s, n0, a, a'⟩ := a
      exact ⟨n, s * z i, n0, by simp [a, mul_assoc], by simp [a', mul_assoc]⟩
  obtain rfl : s = 0 := inj (by simp [a, h])
  simpa [n0] using b

variable [Algebra Qbar B]

theorem large_mem (u : σ → B) (f : MvPolynomial σ ℚ) :
    ∀ᶠ v in large, ∀ S : Subring B, (∀ a, v.abs a ≤ 1 → algebraMap Qbar B a ∈ S) → (∀ i, u i ∈ S) → aeval u f ∈ S := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    refine (large_abs_le (algebraMap ℚ Qbar q)).mono fun v h S a _ => ?_
    simpa only [aeval_C, RingHom.map_rat_algebraMap] using a _ h
  | add f g a b => filter_upwards [a, b] with v a b S x y; simpa using add_mem (a S x y) (b S x y)
  | mul_X f i a => filter_upwards [a] with v a S x y; simpa using mul_mem (a S x y) (y i)

theorem exists_lift {S : Type} [CommRing S] [IsDomain S] (O : ValuationSubring Qbar) (a : MvPolynomial σ O →+* S)
    (inj : Function.Injective a) (int : a.IsIntegral) (φ : S →+* Qbar) (t : σ → O) (hC : ∀ c : O, φ (a (C c)) = c)
    (hX : ∀ i, φ (a (X i)) - t i ∈ O.nonunits) : ∃ ψ : S →+* O, (∀ i, ψ (a (X i)) = t i) ∧ ∀ s, ψ s - φ s ∈ O.nonunits := by
  have closed {c : Qbar} (h : IsIntegral O c) : c ∈ O := by
    obtain ⟨d, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
    exact d.2
  have hφ (s) : φ s ∈ O := by
    obtain ⟨q, m, e⟩ := (int s).map φ
    obtain ⟨w, hw⟩ : ∃ w : σ → O, ∀ i, φ (a (X i)) = w i :=
      ⟨fun i => ⟨_, add_mem (O.nonunits_subset (hX i)) (t i).2⟩, fun i => (sub_add_cancel _ _).symm⟩
    have k : (algebraMap O Qbar).comp (eval w) = φ.comp a := ringHom_ext (by simp [hC]) (by simp [hw])
    exact closed ⟨q.map (eval w), m.map _, by rwa [Polynomial.eval₂_map, k]⟩
  have hQ (s) : s ∈ (IsLocalRing.maximalIdeal O).comap (φ.codRestrict O hφ) ↔ φ s ∈ O.nonunits := O.coe_mem_nonunits_iff.symm
  obtain ⟨ψ, ht, hψ⟩ := exists_hom (O := O) (fun q m => Polynomial.Splits.of_splits_map_of_injective (i := algebraMap O Qbar)
      Subtype.val_injective (IsAlgClosed.splits _) fun c h =>
        ⟨⟨c, closed ⟨q, m, (Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots h)⟩⟩, rfl⟩)
    a inj int ((IsLocalRing.maximalIdeal O).comap (φ.codRestrict O hφ)) t fun i => by rw [hQ, a.map_sub, φ.map_sub, hC]; exact hX i
  refine ⟨ψ, ht, fun s => ?_⟩
  have := hψ s
  rwa [hQ, φ.map_sub, hC] at this

omit [Algebra ℚ B] [Algebra Qbar B] in
theorem exists_closure [IsDomain B] {R : Type} [CommRing R] (a : R →+* B) : ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S)
    (b : R →+* S) (j : S →+* B), Function.Injective j ∧ b.IsIntegral ∧ (∀ r, j (b r) = a r) ∧
      ∀ (P : Polynomial B) x, P.Monic → P.eval x = 0 → (∀ n, P.coeff n ∈ j.range) → ∃ s, j s = x := by
  let _ := a.toAlgebra
  refine ⟨integralClosure R B, _, inferInstance, algebraMap _ _, (Subalgebra.val _).toRingHom, Subtype.val_injective,
    integralClosure.isIntegral, fun _ => rfl, fun P x mon r c => ⟨⟨x, ?_⟩, rfl⟩⟩
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff mon (fun d => by simp [mon.natDegree_eq_zero.1 d] at r)
    (r ▸ isIntegral_zero) fun n => ?_
  obtain ⟨s, e⟩ := c n
  exact e ▸ s.2

theorem exists_near [Finite ι] [IsDomain B] {u : σ → B} {x : ι → B} (ind : AlgebraicIndependent Qbar u)
    (int : ∀ k, (aeval (R := ℚ) u).toRingHom.IsIntegralElem (x k)) :
    ∀ᶠ v in large, ∀ (φ : B →ₐ[Qbar] Qbar) (t : σ → ℤ), Near v.abs (φ ∘ u) (fun i => (t i : Qbar)) → ∃ y, Near v.abs y (φ ∘ x) ∧
      ∀ f : MvPolynomial (σ ⊕ ι) ℚ, aeval (Sum.elim u x) f = 0 → aeval (Sum.elim (fun i => (t i : Qbar)) y) f = 0 := by
  choose P mon root using int
  filter_upwards [large_prime, eventually_all.2 fun k => (P k).support.eventually_all.2 fun n _ => large_mem u ((P k).coeff n)]
    with v p mem φ t near
  obtain ⟨O, hO⟩ : ∃ O : ValuationSubring Qbar, ∀ c, c ∈ O ↔ v.abs c ≤ 1 := ⟨v.valuationRingAtPrime p, fun _ => .rfl⟩
  have small (c) : c ∈ O.nonunits ↔ v.abs c < 1 := by
    rw [O.mem_nonunits_iff_or, hO]
    by_cases z : c = 0 <;> simp [z, one_lt_inv_iff₀]
  obtain ⟨S, _, _, a, j, inj, int, ha, closed⟩ := exists_closure ((aeval (R := Qbar) u).toRingHom.comp (map O.subtype))
  replace ha (f) : j (a f) = aeval u (map O.subtype f) := ha f
  have aC (c : O) : j (a (C c)) = algebraMap Qbar B c := by rw [ha, map_C, aeval_C]; rfl
  have aX (i) : j (a (X i)) = u i := by rw [ha, map_X, aeval_X]
  have hx (k) : ∃ s, j s = x k := closed _ _ ((mon k).map _) ((Polynomial.eval_map _ _).trans (root k)) fun n => by
    rw [Polynomial.coeff_map]
    by_cases z : (P k).coeff n = 0
    · rw [z, map_zero]; exact zero_mem _
    · exact mem k n (Polynomial.mem_support_iff.2 z) _ (fun c h => ⟨_, aC ⟨c, (hO c).2 h⟩⟩) fun i => ⟨_, aX i⟩
  choose s hs using hx
  obtain ⟨ψ, ht, hψ⟩ := exists_lift O a (fun f g e => map_injective O.subtype Subtype.val_injective (ind (by rw [← ha, ← ha, e]))) int
    (φ.toRingHom.comp j) (fun i => (t i : O)) (fun c => (congrArg φ (aC c)).trans (φ.commutes _))
    fun i => by rw [RingHom.comp_apply, aX, small]; exact (near i).2
  refine ⟨fun k => ψ (s k), fun k => ⟨(hO _).1 (ψ _).2, by simpa [small, hs] using hψ (s k)⟩, fun f e => ?_⟩
  have := aeval_eq_zero j inj (O.subtype.comp ψ) (Sum.elim (fun i => a (X i)) s) (f := f)
  refine Eq.trans (congrArg (aeval · f) ?_) (this (Eq.trans (congrArg (aeval · f) ?_) e))
  · ext (i | k)
    exacts [(congrArg Subtype.val (ht i)).symm, rfl]
  · ext (i | k)
    exacts [aX i, hs k]

end ShtukaTheory.Abelian.Reference.Approx.Family
