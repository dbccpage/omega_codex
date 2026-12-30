import Mathlib

noncomputable section

open PowerSeries IntermediateField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Taylor

section General

variable {R Ω K : Type} [CommRing R] [Field Ω] [Algebra R Ω] [Field K]

theorem mk_eq_mk_iff (f g : K⟦X⟧) :
    Ideal.Quotient.mk (Ideal.span {(X : K⟦X⟧)}) f = Ideal.Quotient.mk _ g ↔
      constantCoeff f = constantCoeff g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero]

theorem exists_lift [Algebra.FormallySmooth R Ω] (ι : Ω →+* K) (φ : R →+* K⟦X⟧)
    (hφ : ∀ r, constantCoeff (φ r) = ι (algebraMap R Ω r)) :
    ∃ θ : Ω →+* K⟦X⟧, (∀ r, θ (algebraMap R Ω r) = φ r) ∧ ∀ x, constantCoeff (θ x) = ι x := by
  letI : Algebra R K⟦X⟧ := φ.toAlgebra
  let f : Ω →ₐ[R] K⟦X⟧ ⧸ Ideal.span {(X : K⟦X⟧)} :=
    { (Ideal.Quotient.mk _).comp ((C : K →+* K⟦X⟧).comp ι) with
      commutes' := fun r => by
        change Ideal.Quotient.mk _ (C (ι (algebraMap R Ω r))) = Ideal.Quotient.mk _ (φ r)
        rw [mk_eq_mk_iff, constantCoeff_C, hφ] }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g.toRingHom, fun r => g.commutes r, fun x => ?_⟩
  have h : Ideal.Quotient.mk (Ideal.span {(X : K⟦X⟧)}) (g x) = Ideal.Quotient.mk _ (C (ι x)) :=
    AlgHom.congr_fun hg x
  rw [mk_eq_mk_iff, constantCoeff_C] at h
  exact h

theorem lift_unique [Algebra.FormallyUnramified R Ω] {θ θ' : Ω →+* K⟦X⟧}
    (h : ∀ r, θ' (algebraMap R Ω r) = θ (algebraMap R Ω r))
    (h0 : ∀ x, constantCoeff (θ x) = constantCoeff (θ' x)) : θ = θ' := by
  letI : Algebra R K⟦X⟧ := (θ.comp (algebraMap R Ω)).toAlgebra
  let g : Ω →ₐ[R] K⟦X⟧ := { θ with commutes' := fun r => rfl }
  let g' : Ω →ₐ[R] K⟦X⟧ := { θ' with commutes' := fun r => h r }
  have hI : Ideal.span {(X : K⟦X⟧)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact X_prime.not_unit
  have : g = g' := Algebra.FormallyUnramified.ext_of_iInf _
    (Ideal.iInf_pow_eq_bot_of_isDomain _ hI) fun x => (mk_eq_mk_iff _ _).2 (h0 x)
  exact RingHom.ext fun x => AlgHom.congr_fun this x

variable (F : Type) [Field F] [Algebra R F] [Algebra F Ω] [IsScalarTower R F Ω]
  [IsFractionRing R F] [Algebra.IsSeparable F Ω]

include F in
theorem formallyEtale : Algebra.FormallyEtale R Ω := by
  have : Algebra.FormallyEtale R F := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale F Ω := .of_isSeparable F Ω
  exact .comp R F Ω

include F in
theorem exists_simple_root (x : Ω) : ∃ Q : Polynomial R, Polynomial.aeval x Q = 0 ∧
    Polynomial.aeval x (Polynomial.derivative Q) ≠ 0 := by
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) (minpoly F x)
  refine ⟨_, IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors R) (minpoly F x)
    (minpoly.aeval F x), ?_⟩
  rw [← Polynomial.aeval_map_algebraMap F, ← Polynomial.derivative_map, hQ,
    ← IsScalarTower.algebraMap_smul F b, map_smul, map_smul]
  refine smul_ne_zero ?_
    ((Algebra.IsSeparable.isSeparable F x).aeval_derivative_ne_zero (minpoly.aeval F x))
  exact (IsLocalization.map_units F (⟨b, hb⟩ : nonZeroDivisors R)).ne_zero

end General

variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {τ : Ω}

theorem transcendental (out : τ ∉ Set.range (algebraMap k Ω)) : Transcendental k τ := by
  intro h
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)
  exact out (minpoly.degree_eq_one_iff.1 h1)

theorem structure_poly [CharZero k] [Algebra.IsAlgebraic k⟮τ⟯ Ω]
    (out : τ ∉ Set.range (algebraMap k Ω)) :
    letI : Algebra (Polynomial k) Ω := (Polynomial.aeval τ).toRingHom.toAlgebra
    Algebra.FormallyEtale (Polynomial k) Ω ∧
      ∀ x : Ω, ∃ Q : Polynomial (Polynomial k), Polynomial.aeval x Q = 0 ∧
        Polynomial.aeval x (Polynomial.derivative Q) ≠ 0 := by
  letI : Algebra (Polynomial k) Ω := (Polynomial.aeval τ).toRingHom.toAlgebra
  letI : Algebra (Polynomial k) k⟮τ⟯ :=
    (Polynomial.aeval (AdjoinSimple.gen k τ)).toRingHom.toAlgebra
  have hc : ∀ p : Polynomial k, algebraMap k⟮τ⟯ Ω (algebraMap (Polynomial k) k⟮τ⟯ p) =
      Polynomial.aeval τ p := fun p => by
    change algebraMap k⟮τ⟯ Ω (Polynomial.aeval (AdjoinSimple.gen k τ) p) = _
    rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  haveI : IsScalarTower (Polynomial k) k⟮τ⟯ Ω :=
    IsScalarTower.of_algebraMap_eq fun p => (hc p).symm
  haveI : FaithfulSMul (Polynomial k) k⟮τ⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro p q hpq
    apply transcendental_iff_injective.1 (transcendental out)
    rw [← hc, ← hc, hpq]
  haveI : IsFractionRing (Polynomial k) k⟮τ⟯ := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff k (z : Ω)).1 z.2
    refine ⟨r, s, (algebraMap k⟮τ⟯ Ω).injective ?_⟩
    rw [map_div₀, hc, hc]
    exact h
  haveI : CharZero k⟮τ⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮τ⟯).injective
  haveI : Algebra.IsSeparable k⟮τ⟯ Ω := inferInstance
  exact ⟨formallyEtale k⟮τ⟯, exists_simple_root k⟮τ⟯⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Taylor

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [Algebra k Ω] {K : Type} [Field K] {ι : Ω →+* K} {τ : Ω} {s : K}

variable (k ι τ s) in
structure IsTaylor (θ : Ω →+* K⟦X⟧) : Prop where
  const : ∀ x : k, θ (algebraMap k Ω x) = C (ι (algebraMap k Ω x))
  gen : θ τ = C (ι τ) + C s * X
  zero : ∀ x, constantCoeff (θ x) = ι x

variable [Algebra.IsAlgebraic k⟮τ⟯ Ω]

variable (ι s) in
theorem exists_isTaylor (out : τ ∉ Set.range (algebraMap k Ω)) : ∃ θ, IsTaylor k ι τ s θ := by
  letI : Algebra (Polynomial k) Ω := (Polynomial.aeval τ).toRingHom.toAlgebra
  have := (Taylor.structure_poly out).1
  let φ : Polynomial k →+* K⟦X⟧ :=
    Polynomial.eval₂RingHom ((C : K →+* K⟦X⟧).comp (ι.comp (algebraMap k Ω))) (C (ι τ) + C s * X)
  have hφ : (constantCoeff : K⟦X⟧ →+* K).comp φ = ι.comp (Polynomial.aeval τ).toRingHom :=
    Polynomial.ringHom_ext (fun a => by simp [φ]) (by simp [φ])
  obtain ⟨θ, h1, h2⟩ := Taylor.exists_lift ι φ fun r => RingHom.congr_fun hφ r
  have h1' : ∀ r, θ (Polynomial.aeval τ r) = φ r := h1
  refine ⟨θ, fun x => ?_, ?_, h2⟩
  · simpa [φ] using h1' (Polynomial.C x)
  · simpa [φ] using h1' Polynomial.X

theorem IsTaylor.unique {θ θ' : Ω →+* K⟦X⟧} (out : τ ∉ Set.range (algebraMap k Ω)) (h : IsTaylor k ι τ s θ) (h' : IsTaylor k ι τ s θ') : θ = θ' := by
  letI : Algebra (Polynomial k) Ω := (Polynomial.aeval τ).toRingHom.toAlgebra
  have := (Taylor.structure_poly out).1
  have e : θ'.comp (Polynomial.aeval (R := k) τ).toRingHom =
      θ.comp (Polynomial.aeval (R := k) τ).toRingHom :=
    Polynomial.ringHom_ext (fun a => by simp [h.const, h'.const]) (by simp [h.gen, h'.gen])
  exact Taylor.lift_unique (R := Polynomial k) (fun r => RingHom.congr_fun e r)
    fun x => by rw [h.zero, h'.zero]

theorem IsTaylor.exists_equation {θ : Ω →+* K⟦X⟧} (out : τ ∉ Set.range (algebraMap k Ω)) (h : IsTaylor k ι τ s θ) (x : Ω) : ∃ P : Polynomial (Polynomial K),
    P.eval₂ Polynomial.coeToPowerSeries.ringHom (θ x) = 0 ∧
      (Polynomial.derivative P).eval₂ (Polynomial.evalRingHom 0) (constantCoeff (θ x)) ≠ 0 := by
  letI : Algebra (Polynomial k) Ω := (Polynomial.aeval τ).toRingHom.toAlgebra
  obtain ⟨Q, hQ, hQ'⟩ := (Taylor.structure_poly out).2 x
  replace hQ : Q.eval₂ (Polynomial.aeval (R := k) τ).toRingHom x = 0 := hQ
  replace hQ' : (Polynomial.derivative Q).eval₂ (Polynomial.aeval (R := k) τ).toRingHom x ≠ 0 := hQ'
  let ψ : Polynomial k →+* Polynomial K :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (ι.comp (algebraMap k Ω)))
      (Polynomial.C (ι τ) + Polynomial.C s * Polynomial.X)
  have e1 : Polynomial.coeToPowerSeries.ringHom.comp ψ =
      θ.comp (Polynomial.aeval (R := k) τ).toRingHom :=
    Polynomial.ringHom_ext (fun a => by simp [ψ, h.const]) (by simp [ψ, h.gen])
  have e2 : (Polynomial.evalRingHom 0).comp ψ =
      ι.comp (Polynomial.aeval (R := k) τ).toRingHom :=
    Polynomial.ringHom_ext (fun a => by simp [ψ]) (by simp [ψ])
  refine ⟨Q.map ψ, ?_, ?_⟩
  · rw [Polynomial.eval₂_map, e1, ← Polynomial.hom_eval₂, hQ, map_zero]
  · rw [Polynomial.derivative_map, Polynomial.eval₂_map, e2, h.zero, ← Polynomial.hom_eval₂]
    exact (map_ne_zero ι).2 hQ'

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
