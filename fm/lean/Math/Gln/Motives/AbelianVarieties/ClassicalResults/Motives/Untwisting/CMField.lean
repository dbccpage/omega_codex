import Gln.Results.Clauses.AbelianVarieties.TateModules.FrobeniusTraceField
import Gln.Motives.Shtukas.AbelianVarieties.Statement.TateModule

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge.FlipField
open ShtukaTheory.Abelian NumberField Filter Topology
open scoped ComplexConjugate

theorem exists_gal_top (ε τ : Qbar →+* ℂ) : ∃ c : GalQ, ∀ a, τ a = ε (c a) := by
  obtain ⟨σ, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) ε τ (Subsingleton.elim _ _)
  exact ⟨σ.symm, fun a => by rw [← h]; rfl⟩

theorem exists_gal (ε : Qbar →+* ℂ) {F : Type} [Field F] [NumberField F] (lam : F →+* Qbar) (φ : F →+* ℂ) :
    ∃ c : GalQ, ∀ x, φ x = ε (c (lam x)) := by
  let : Algebra F Qbar := lam.toAlgebra
  have : IsScalarTower ℚ F Qbar := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic F Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨c, h⟩ := exists_gal_top ε (ComplexEmbedding.lift Qbar φ)
  exact ⟨c, fun x => (ComplexEmbedding.lift_algebraMap_apply Qbar φ x).symm.trans (h _)⟩

theorem exists_lam (ε : Qbar →+* ℂ) {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) :
    ∃ lam : F →+* Qbar, ∀ x, ε (lam x) = φ x := by
  let l : F →ₐ[ℚ] Qbar := IsAlgClosed.lift
  obtain ⟨c, h⟩ := exists_gal ε (l : F →+* Qbar) φ
  exact ⟨(c : Qbar →+* Qbar).comp l, fun x => (h x).symm⟩

theorem exists_conj (τ : Qbar →+* ℂ) : ∃ ι : GalQ, ∀ a, τ (ι a) = conj (τ a) := by
  obtain ⟨c, h⟩ := exists_gal_top τ ((starRingEnd ℂ).comp τ)
  exact ⟨c, fun a => (h a).symm⟩

theorem real_or_cm {E : Type} [Field E] [NumberField E] (i : E →+* Qbar) (c : GalQ)
    (key : ∀ (x : E) (τ : Qbar →+* ℂ), τ (c (i x)) = conj (τ (i x))) : IsTotallyReal E ∨ IsCMField E := by
  let : Algebra E Qbar := i.toAlgebra
  have : IsScalarTower ℚ E Qbar := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsGalois E Qbar := IsGalois.tower_top_of_isGalois ℚ E Qbar
  have : Algebra.IsAlgebraic E Qbar := inferInstance
  let ε : Qbar →+* ℂ := ((IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ) : Qbar →+* ℂ)
  have hr : ∀ x : E, c (i x) ∈ i.range := fun x => by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) (c (i x))).mpr fun g => ?_
    apply ε.injective
    have h1 := key x (ε.comp (g : Qbar →+* Qbar))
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
  refine MainClauses.AbelianCuspForms.FrobeniusTraceField.real_or_cm
    (AlgEquiv.ofBijective s'.toRatAlgHom (Algebra.IsAlgebraic.algHom_bijective _)) fun φ => ?_
  ext x
  have h1 := key x (ComplexEmbedding.lift Qbar φ)
  rw [← hs] at h1
  have h2 : ∀ y, ComplexEmbedding.lift Qbar φ (i y) = φ y := fun y => ComplexEmbedding.lift_algebraMap_apply Qbar φ y
  rw [h2, h2] at h1
  exact h1.symm

def conjField (c : GalQ) : IntermediateField ℚ Qbar where
  carrier := {a | ∀ τ : Qbar →+* ℂ, τ (c a) = conj (τ a)}
  mul_mem' ha hb τ := by simp only [map_mul, ha τ, hb τ]
  add_mem' ha hb τ := by simp only [map_add, ha τ, hb τ]
  algebraMap_mem' q τ := by simp
  inv_mem' a ha τ := by simp only [map_inv₀, ha τ]

theorem eventually_fix {M : Type} [Field M] [NumberField M] (f : M →+* Qbar) :
    ∀ᶠ γ : GalQ in 𝓝 1, ∀ x, γ (f x) = f x := by
  have : FiniteDimensional ℚ f.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finiteDimensional
  filter_upwards [f.toRatAlgHom.fieldRange.fixingSubgroup_isOpen.mem_nhds (one_mem _)] with γ h x
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ ⟨x, rfl⟩

theorem exists_cm (ε : Qbar →+* ℂ) (E : Subfield ℂ) [NumberField E] (hE : IsTotallyReal E ∨ IsCMField E) (k : GalQ → ℤ)
    (h₁ : ∀ᶠ g in 𝓝 (1 : GalQ), ∀ c, k (c * g) = k c)
    (h₂ : ∀ (e : Qbar →+* ℂ) (ι c : GalQ), (∀ a, e (ι a) = starRingEnd ℂ (e a)) → k (c * ι) = -k c) :
    ∃ (F : Subfield ℂ) (_ : NumberField F) (_ : IsCMField F) (lam : F →+* Qbar), E ≤ F ∧ (∀ x, ε (lam x) = x) ∧
      ∀ c c' : GalQ, (∀ x, c (lam x) = c' (lam x)) → k c = k c' := by
  obtain ⟨ι₀, h₀⟩ := exists_conj ε
  let H : Subgroup GalQ :=
    { carrier := {g | ∀ c, k (c * g) = k c}
      one_mem' := fun c => by rw [mul_one]
      mul_mem' := fun {a b} ha hb c => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha c => by rw [← ha (c * a⁻¹), inv_mul_cancel_right] }
  have o : IsOpen (H : Set GalQ) := H.isOpen_of_mem_nhds h₁
  have fix : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
  have : FiniteDimensional ℚ (IntermediateField.fixedField H) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (by rw [fix]; exact o)
  obtain ⟨l, hl⟩ := exists_lam ε E.subtype
  have : FiniteDimensional ℚ l.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField l.toRatAlgHom).toLinearEquiv.finiteDimensional
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : Qbar)
  have ci (τ : Qbar →+* ℂ) : conj (τ i) = -τ i := by
    have : τ i * τ i = Complex.I * Complex.I := by rw [← map_mul, ← hi]; simp
    rcases mul_self_eq_mul_self_iff.1 this with h | h <;> simp [h]
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {i}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  let N := (IntermediateField.fixedField H ⊔ l.toRatAlgHom.fieldRange) ⊔ IntermediateField.adjoin ℚ {i}
  have le : N ≤ conjField ι₀ := by
    refine sup_le (sup_le ?_ ?_) ?_
    · intro a ha τ
      obtain ⟨ι, hι⟩ := exists_conj τ
      have m : ι⁻¹ * ι₀ ∈ H := fun c => by
        rw [← mul_assoc, h₂ ε ι₀ _ h₀, ← h₂ τ ι _ hι, inv_mul_cancel_right]
      have e : (ι⁻¹ * ι₀) a = a := (IntermediateField.mem_fixedField_iff _ _).1 ha _ m
      have e' : ι₀ a = ι a := by
        conv_rhs => rw [← e, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
      rw [e', hι]
    · rintro _ ⟨x, rfl⟩ τ
      obtain ⟨y, hy⟩ : ∃ y : E, ∀ φ : E →+* ℂ, φ y = conj (φ x) := by
        rcases hE with h | h
        · exact ⟨x, fun φ => (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1
            (IsTotallyReal.complexEmbedding_isReal φ)) x).symm⟩
        · exact ⟨IsCMField.complexConj E x, fun φ => IsCMField.complexEmbedding_complexConj E φ x⟩
      have e : ι₀ (l x) = l y := ε.injective ((h₀ _).trans (hy (ε.comp l)).symm)
      change τ (ι₀ (l x)) = conj (τ (l x))
      rw [e]
      exact hy (τ.comp l)
    · refine IntermediateField.adjoin_simple_le_iff.2 fun τ => ?_
      have e : ι₀ i = -i := ε.injective (by rw [h₀, ci, map_neg])
      rw [e, map_neg, ci]
  have : FiniteDimensional ℚ N := inferInstance
  have : NumberField N := ⟨⟩
  let f : N →+* ℂ := ε.comp (algebraMap N Qbar)
  let q : N ≃+* f.fieldRange := f.rangeRestrictFieldEquiv
  have : NumberField f.fieldRange := NumberField.of_ringEquiv N _ q
  let lam : f.fieldRange →+* Qbar := (algebraMap N Qbar).comp (q.symm : f.fieldRange →+* N)
  have lq (a : N) : lam (q a) = a := by simp [lam]
  have mi : i ∈ N := (le_sup_right : _ ≤ N) (IntermediateField.mem_adjoin_simple_self ℚ i)
  refine ⟨f.fieldRange, this, ?_, lam, ?_, ?_, ?_⟩
  · refine (real_or_cm lam ι₀ fun x => le (q.symm x).2).resolve_left fun h => ?_
    have e := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1
      (IsTotallyReal.complexEmbedding_isReal (ε.comp lam))) (q ⟨i, mi⟩)
    change conj (ε (lam (q ⟨i, mi⟩))) = ε (lam (q ⟨i, mi⟩)) at e
    rw [lq] at e
    change conj (ε i) = ε i at e
    rw [ci, neg_eq_self, map_eq_zero] at e
    simp [e] at hi
  · intro x hx
    exact ⟨⟨l ⟨x, hx⟩, (le_sup_left : _ ≤ N) ((le_sup_right : l.toRatAlgHom.fieldRange ≤ _) ⟨_, rfl⟩)⟩, hl _⟩
  · intro x
    obtain ⟨a, rfl⟩ := q.surjective x
    rw [lq]
    rfl
  · intro c c' h
    have m : c⁻¹ * c' ∈ H := by
      rw [← fix, IntermediateField.mem_fixingSubgroup_iff]
      intro a ha
      have e := h (q ⟨a, (le_sup_left : _ ≤ N) ((le_sup_left : IntermediateField.fixedField H ≤ _) ha)⟩)
      rw [lq] at e
      change c a = c' a at e
      rw [AlgEquiv.mul_apply, ← e, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    rw [← m c, mul_inv_cancel_left]

end AbelianMotives.ClassicalResults₂.Hodge.FlipField
