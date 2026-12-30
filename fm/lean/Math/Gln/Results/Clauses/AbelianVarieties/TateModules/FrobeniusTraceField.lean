import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField Filter Matrix Polynomial
open scoped ComplexConjugate Classical

namespace FrobeniusTraceField

theorem real_or_cm {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E) (hσ : ∀ φ : E →+* ℂ, ComplexEmbedding.IsConj φ σ) :
    IsTotallyReal E ∨ IsCMField E := by
  by_cases h : σ = 1
  · left
    refine ⟨fun w => ?_⟩
    rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff]
    exact ComplexEmbedding.isConj_one_iff.mp (h ▸ hσ w.embedding)
  · right
    have : IsTotallyComplex E := ⟨fun w => by
      rw [← InfinitePlace.not_isReal_iff_isComplex, ← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff]
      exact (ComplexEmbedding.isConj_ne_one_iff (hσ _)).mp h⟩
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    let L := IntermediateField.fixedField (Subgroup.zpowers σ)
    have : IsTotallyReal L := ⟨fun w => by
      obtain ⟨W, rfl⟩ := w.comap_surjective (K := E)
      dsimp only
      rw [← InfinitePlace.mk_embedding W, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
      ext x
      have hx : σ (x : E) = x := (IntermediateField.mem_fixedField_iff _ _).mp x.2 σ (Subgroup.mem_zpowers σ)
      have := (hσ W.embedding).eq (x : E)
      rw [hx] at this
      exact this.symm⟩
    have : Algebra.IsQuadraticExtension L E := ⟨by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, ComplexEmbedding.orderOf_isConj_two_of_ne_one (hσ φ) h]⟩
    exact IsCMField.ofCMExtension L E

abbrev AlgebraicNumbersComplex : Type := algebraicClosure ℚ ℂ

theorem exists_conj : ∃ c : AlgebraicNumbersComplex ≃ₐ[ℚ] AlgebraicNumbersComplex, ∀ x : AlgebraicNumbersComplex, (c x : ℂ) = conj (x : ℂ) := by
  obtain ⟨s, hs⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) (algebraMap AlgebraicNumbersComplex ℂ)
    (ComplexEmbedding.conjugate (algebraMap AlgebraicNumbersComplex ℂ)) (by ext; simp)
  exact ⟨s.symm, fun x => RingHom.congr_fun hs x⟩

theorem weil_conj (c : AlgebraicNumbersComplex ≃ₐ[ℚ] AlgebraicNumbersComplex) (hc : ∀ x : AlgebraicNumbersComplex, (c x : ℂ) = conj (x : ℂ)) (x : AlgebraicNumbersComplex) (q : ℕ)
    (h : ∀ z' ∈ (minpoly ℚ (x : ℂ)).aroots ℂ, ‖z'‖ = √(q : ℝ)) (τ : AlgebraicNumbersComplex →+* ℂ) : τ (c x) = conj (τ x) := by
  have hi : IsIntegral ℚ (x : ℂ) := x.2
  have key : ∀ ρ : AlgebraicNumbersComplex →+* ℂ, ρ x * conj (ρ x) = q := fun ρ => by
    have : ‖ρ x‖ = √(q : ℝ) := by
      refine h _ (mem_aroots.mpr ⟨minpoly.ne_zero hi, ?_⟩)
      rw [← IntermediateField.minpoly_eq]
      have := aeval_algHom_apply ρ.toRatAlgHom x (minpoly ℚ x)
      rw [minpoly.aeval, map_zero] at this
      exact this
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, this, Real.sq_sqrt (Nat.cast_nonneg q)]
    simp
  have h1 : x * c x = q := by
    apply (algebraMap AlgebraicNumbersComplex ℂ).injective
    rw [map_mul, map_natCast, ← key (algebraMap AlgebraicNumbersComplex ℂ)]
    exact congrArg _ (hc x)
  by_cases h0 : x = 0
  · simp [h0]
  · apply mul_left_cancel₀ ((map_ne_zero τ).mpr h0)
    rw [← map_mul, h1, map_natCast, key]

theorem closure_conj (c : AlgebraicNumbersComplex ≃ₐ[ℚ] AlgebraicNumbersComplex) (hc : ∀ x : AlgebraicNumbersComplex, (c x : ℂ) = conj (x : ℂ)) (x : AlgebraicNumbersComplex)
    (hx : (x : ℂ) ∈ Subfield.closure {z : ℂ | IsIntegral ℤ z ∧ ∃ q : ℕ, ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = √(q : ℝ)})
    (τ : AlgebraicNumbersComplex →+* ℂ) : τ (c x) = conj (τ x) := by
  have : Subfield.closure {z : ℂ | IsIntegral ℤ z ∧ ∃ q : ℕ, ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = √(q : ℝ)} ≤
      ((τ.comp (c : AlgebraicNumbersComplex →+* AlgebraicNumbersComplex)).eqLocusField ((starRingEnd ℂ).comp τ)).map (algebraMap AlgebraicNumbersComplex ℂ) := by
    rw [Subfield.closure_le]
    rintro z ⟨hz, q, hq⟩
    exact ⟨⟨z, hz.tower_top⟩, weil_conj c hc ⟨z, hz.tower_top⟩ q hq τ, rfl⟩
  obtain ⟨y, hy, e⟩ := this hx
  obtain rfl : y = x := Subtype.ext e
  exact hy

theorem eq_top_of_embeddings {E k : Type} [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] (F : Subfield E)
    (h : ∀ ψ ψ' : E →+* k, (∀ x ∈ F, ψ x = ψ' x) → ψ = ψ') : F = ⊤ := by
  let ψ₀ : E →ₐ[ℚ] k := IsAlgClosed.lift
  let : Algebra F k := ((ψ₀ : E →+* k).comp F.subtype).toAlgebra
  have : Module.Finite F E := Module.Finite.right ℚ F E
  have : Subsingleton (E →ₐ[F] k) := ⟨fun a b => AlgHom.coe_ringHom_injective <| h _ _ fun x hx =>
    (a.commutes ⟨x, hx⟩).trans (b.commutes ⟨x, hx⟩).symm⟩
  have h1 : Module.finrank F E = 1 := by
    refine le_antisymm ?_ Module.finrank_pos
    rw [← AlgHom.card F E k]
    exact Fintype.card_le_one_iff_subsingleton.mpr this
  refine top_unique fun x _ => ?_
  obtain ⟨y, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1).2 x
  exact y.2

variable {K : Type} [Field K] [NumberField K]

theorem polynomial_eq (α : System K) (v : Place K) :
    polynomial α 1 v = (((α v).map fun z => (√(ResidueFieldCard₂ v : ℝ) : ℂ) * z).map fun a => X - C a).prod := by
  simp [polynomial, ResidueFieldCard₂, Multiset.map_map]

theorem nextCoeff_polynomial (α : System K) (v : Place K) :
    (polynomial α 1 v).nextCoeff = -((√(ResidueFieldCard₂ v : ℝ) : ℂ) * (α v).sum) := by
  rw [polynomial_eq, multiset_prod_X_sub_C_nextCoeff, Multiset.sum_map_mul_left, Multiset.map_id']

theorem equivalent_of_nextCoeff (hD : FrobeniusDense) (hS : IntegralRep.St_split_unique) {ℓ n n' : ℕ} [Fact ℓ.Prime] (t : Rep K ℓ n) (t' : Rep K ℓ n')
    (ht : Irreducible t) (ht' : Irreducible t')
    (h : ∀ᶠ v in cofinite, ∃ P P', HasPolynomial t v P ∧ HasPolynomial t' v P' ∧ P.nextCoeff = P'.nextCoeff) : Equivalent t t' := by
  have hc : Continuous fun σ => (t σ).val.trace := (Units.continuous_val.comp t.continuous).matrix_trace
  have hc' : Continuous fun σ => (t' σ).val.trace := (Units.continuous_val.comp t'.continuous).matrix_trace
  have e : (fun σ => (t σ).val.trace) = fun σ => (t' σ).val.trace := by
    refine Continuous.ext_on (hD K _ (eventually_cofinite.mp h)) hc hc' ?_
    rintro σ ⟨v, hv, 𝔓, h1, h2, h3⟩
    obtain ⟨P, P', a, b, c⟩ := not_not.mp hv
    dsimp only
    rw [trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff, (a 𝔓 h1 h2 σ).2 h3, (b 𝔓 h1 h2 σ).2 h3, c]
  obtain ⟨_, hi⟩ := hS (GaloisGroup K) (PadicAlgCl ℓ) Unit Unit (fun _ => n) (fun _ => n')
    (fun _ => (Units.coeHom _).comp t.toMonoidHom) (fun _ => (Units.coeHom _).comp t'.toMonoidHom) (fun _ => ht) (fun _ => ht')
    (fun g => by simpa using congrFun e g)
  exact hi ()

omit [NumberField K] in
theorem ext_lam {k : Type} [Field k] (P : Pair K ℂ) (ψ ψ' : P.E →+* k) (h : ∀ e, ψ (P.toImageField e) = ψ' (P.toImageField e)) : ψ = ψ' := by
  have : P.E ≤ (ψ.eqLocusField ψ').map P.E.subtype := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨e, rfl⟩
    exact ⟨P.toImageField e, h e, rfl⟩
  ext x
  obtain ⟨y, hy, e⟩ := this x.2
  obtain rfl : y = x := Subtype.ext e
  exact hy

end FrobeniusTraceField
open FrobeniusTraceField

theorem cm : St_cm := by
  intro E _ hE
  obtain ⟨c, hc⟩ := exists_conj
  let i : E →+* AlgebraicNumbersComplex := E.subtype.codRestrict (algebraicClosure ℚ ℂ) fun x =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) x).map E.subtype.toRatAlgHom
  let : Algebra E AlgebraicNumbersComplex := i.toAlgebra
  have : IsScalarTower ℚ E AlgebraicNumbersComplex := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsGalois E AlgebraicNumbersComplex := IsGalois.tower_top_of_isGalois ℚ E AlgebraicNumbersComplex
  have : Algebra.IsAlgebraic E AlgebraicNumbersComplex := inferInstance
  have key : ∀ (x : E) (τ : AlgebraicNumbersComplex →+* ℂ), τ (c (i x)) = conj (τ (i x)) := fun x => closure_conj c hc (i x) (hE x.2)
  have hr : ∀ x : E, c (i x) ∈ i.range := fun x => by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) (c (i x))).mpr fun g => ?_
    apply (algebraMap AlgebraicNumbersComplex ℂ).injective
    have h1 := key x ((algebraMap AlgebraicNumbersComplex ℂ).comp (g : AlgebraicNumbersComplex →+* AlgebraicNumbersComplex))
    have h2 : g (i x) = i x := g.commutes x
    simp only [RingHom.comp_apply, RingHom.coe_coe, h2] at h1
    exact h1.trans (key x _).symm
  choose s hs using hr
  let s' : E →+* E :=
    { toFun := s
      map_one' := i.injective (by simp [hs])
      map_mul' := fun a b => i.injective (by simp [hs])
      map_zero' := i.injective (by simp [hs])
      map_add' := fun a b => i.injective (by simp [hs]) }
  refine real_or_cm (AlgEquiv.ofBijective s'.toRatAlgHom (Algebra.IsAlgebraic.algHom_bijective _)) fun φ => ?_
  ext x
  have h1 := key x (ComplexEmbedding.lift AlgebraicNumbersComplex φ)
  rw [← hs] at h1
  have h2 : ∀ y, ComplexEmbedding.lift AlgebraicNumbersComplex φ (i y) = φ y := fun y => ComplexEmbedding.lift_algebraMap_apply AlgebraicNumbersComplex φ y
  rw [h2, h2] at h1
  exact h1.symm

theorem traces (hD : FrobeniusDense) (h₁ : St_distinct) (h₂ : St_index) (h₃ : IntegralRep.St_split_unique) : St_traces := by
  intro K _ _ P α ⟨Q, hQ, hM⟩ F
  have hQ' : ∀ᶠ v in cofinite, (√(ResidueFieldCard₂ v : ℝ) : ℂ) * (α v).sum = -((Q v).nextCoeff : P.E) := by
    filter_upwards [hQ] with v hv
    have := nextCoeff_polynomial α v
    rw [← hv, nextCoeff_map_eq] at this
    rw [← neg_eq_iff_eq_neg, ← this]
    rfl
  constructor
  · intro hF
    have := (h₂ K P).1
    have h : F.comap P.E.subtype = ⊤ := by
      refine eq_top_of_embeddings (k := PadicAlgCl 2) _ fun ψ ψ' hψ => ?_
      obtain ⟨n, d, t, ht, a⟩ := hM 2 ψ
      obtain ⟨n', d', t', ht', a'⟩ := hM 2 ψ'
      refine ext_lam P ψ ψ' (congrFun (h₁ K 2 P.A _ _ n n' d d' t t' ht ht' (equivalent_of_nextCoeff hD h₃ t t' ht.2.1 ht'.2.1 ?_)))
      filter_upwards [a, a', hF, hQ'] with v b b' c c'
      refine ⟨_, _, b, b', ?_⟩
      rw [nextCoeff_map_eq, nextCoeff_map_eq]
      rw [c'] at c
      exact hψ _ (neg_mem_iff.mp c)
    intro x hx
    have : (⟨x, hx⟩ : P.E) ∈ F.comap P.E.subtype := h ▸ Subfield.mem_top _
    exact this
  · intro hF
    filter_upwards [hQ'] with v hv
    rw [hv]
    exact neg_mem (hF (Q v).nextCoeff.2)

theorem centre (h₁ : St_traces) (h₂ : St_cm) (h₃ : St_system) (h₄ : St_index) : St_centre := by
  intro K _ _ P
  have := (h₄ K P).1
  refine ⟨this, h₂ P.E ?_⟩
  obtain ⟨α, n, hM, ⟨E, -, hW⟩, -⟩ := h₃ K P
  refine (h₁ K P α hM _).mp ?_
  filter_upwards [hW] with v hv
  have e : (√(ResidueFieldCard₂ v : ℝ) : ℂ) * (α v).sum = (polynomial α 1 v).roots.sum := by
    rw [polynomial_eq, roots_multiset_prod_X_sub_C, Multiset.sum_map_mul_left, Multiset.map_id']
  rw [e]
  refine multiset_sum_mem _ fun z hz => Subfield.subset_closure ⟨(hv.2 z hz).1, ResidueFieldCard₂ v, fun z' hz' => ?_⟩
  rw [(hv.2 z hz).2 z' hz', pow_one]
  rfl

end MainClauses.AbelianCuspForms
