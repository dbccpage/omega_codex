import Gln.Results.AllFields.Purity.Steps
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter

namespace MainClauses.ArithmeticGeometry.Purity
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)
open AutomorphicRepresentation (Fam)
open Model (Geometric Isobaric Matching Has)
open _root_.MainClauses.ArithmeticGeometry.Field (Factors IsChart inputs st_galois st_factors)

variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F} {ℓ ℓ₁ ℓ₂ r : ℕ} [Fact ℓ.Prime] [Fact ℓ₁.Prime] [Fact ℓ₂.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} {ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ} {ι₂ : PadicAlgCl ℓ₂ ≃+* ℂ} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)} {ρ₂ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₂)}
  {ψ : Fam F r} {A : AutomorphicTensorProduct.Isob k} {w : ℤ} {D : Factors F} {m : ℕ} {Λ : ℂ → ℂ}

theorem IsCompanion.symm (h : IsCompanion ι ρ ι₁ ρ₁) : IsCompanion ι₁ ρ₁ ι ρ := h.mono fun _ ⟨b, x, y⟩ => ⟨b, y, x⟩

theorem IsCompanion.trans (h : IsCompanion ι ρ ι₁ ρ₁) (h' : IsCompanion ι₁ ρ₁ ι₂ ρ₂) : IsCompanion ι ρ ι₂ ρ₂ :=
  (h.and h').mono fun _ ⟨⟨b, x, y⟩, _, z, u⟩ => ⟨b, x, fun 𝔓 p q g f => (u 𝔓 p q g f).trans ((z 𝔓 p q g f).symm.trans (y 𝔓 p q g f))⟩

theorem IsCompanion.matching (h : IsCompanion ι ρ ι₁ ρ₁) : Matching ι ρ ψ → Matching ι₁ ρ₁ ψ := fun ⟨b, f, e⟩ =>
  ⟨b, f, (h.and e).mono fun _ ⟨⟨_, x, y⟩, z⟩ 𝔓 p q g f => (y 𝔓 p q g f).trans ((x 𝔓 p q g f).symm.trans (z 𝔓 p q g f))⟩

theorem IsCompanion.isPure (h : IsCompanion ι ρ ι₁ ρ₁) (p : Field.IsPure ι ρ w) : Field.IsPure ι₁ ρ₁ w :=
  (p.and_eventually h).mono fun _ ⟨z, _, x, y⟩ 𝔓 p q g f α root => by
    have mem := (Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 (root.map (f := ι₁.toRingHom))
    rw [y 𝔓 p q g f, ← x 𝔓 p q g f] at mem
    obtain ⟨β, e⟩ := ι.surjective (ι₁ α)
    rw [← e]
    refine z 𝔓 p q g f β (Polynomial.IsRoot.of_map (f := ι.toRingHom) ?_ ι.injective)
    exact (show ι.toRingHom β = ι₁.toRingHom α from e) ▸ Polynomial.isRoot_of_mem_roots mem

theorem companion_of (h : Has σ ψ A) : Matching ι ρ ψ → Matching ι₁ ρ₁ ψ → IsCompanion ι ρ ι₁ ρ₁ := fun ⟨b, f, e⟩ ⟨_, f', e'⟩ => by
  filter_upwards [CompletedLFunctionTheory.FrobeniusEigenvalues.sat_frob σ h.1 f, CompletedLFunctionTheory.FrobeniusEigenvalues.sat_frob σ h.1 f', e, e'] with v c c' d d'
  exact ⟨b v, d, (c'.2.symm.trans c.2) ▸ d'⟩

theorem isLambda_iff (s : D.Symmetric w) : IsLambda (D.along σ) w m Λ ↔ Differentiable ℂ Λ ∧
    (∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re → HasProd (fun v => (D.linv v s)⁻¹) (Λ s / (((s - w / 2) * (s - w / 2 - 1)) ^ m * D.gamma w s))) ∧
    ∀ s, Λ s = 0 → s.re = (w + 1) / 2 := by
  rw [← (((st_factors F k σ).2 D w).1 s).1]
  exact ⟨fun h => ⟨h.1, fun s p => (plE σ).symm.hasProd_iff.1 (h.2 s p), h.3⟩, fun h => ⟨h.1, fun s p => (plE σ).symm.hasProd_iff.2 (h.2.1 s p), h.2.2⟩⟩

theorem epsilon_eq (h : D.Symmetric w) (s : ℂ) : (D.along σ).epsilon w s = D.epsInf w * ∏ᶠ v, D.eps v s := by
  rw [← (((st_factors F k σ).2 D w).1 h).2.1, ← finprod_comp_equiv (plE σ).symm]
  rfl

theorem symmetric {θ} (t : IsChart σ θ) (h : IsSerreFactors ι (ρ.comp θ.toMonoidHom) (D.along σ) w) : D.Symmetric w :=
  (((((st_galois F k σ).2.2.2.2 θ t).2.2 ℓ r ρ).2.2.2.2 ι D w).1 h).1.symm

theorem st_pure : St_pure := fun a ε rec L F _ _ ℓ r _ ι ρ w geo p => by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have W := ((st_galois F k σ).2.2.2.2 θ t).2.2
  have g := (Field.geometric_iff st_galois t c).1 geo
  obtain ⟨g', -, a', ⟨A, ex, ex', sat, sat'⟩, -⟩ := functionalEquation.2.2.2.2.1 k c ℓ ι r _ w g (((W ℓ r ρ).2.1 ι w).1 p)
  obtain ⟨B, alg, -, one⟩ := pureMotives.2.2.2.2.2 k ℓ ι r _ g
  obtain rfl := one A sat
  obtain ⟨B, alg', -, one'⟩ := pureMotives.2.2.2.2.2 k ℓ ι r _ g'
  obtain rfl := one' _ sat'
  obtain ⟨m, -, has⟩ := serrePolesOfExact k ℓ ι r _ _ A w ex g.continuous alg sat
  obtain ⟨m', -, has'⟩ := serrePolesOfExact k ℓ ι r _ _ _ _ ex' g'.continuous alg' sat'
  obtain ⟨D, D', Λ, Λ', fe⟩ := DualFunctionalEquation.equation LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal Collection.Top.langlandsGroup.2.2.rootNumber serreFactorsAreAutomorphic artinConductor ex ex' has a'.serre
  obtain ⟨D, rfl⟩ := (st_factors F k σ).1.2 D
  obtain ⟨D', rfl⟩ := (st_factors F k σ).1.2 D'
  obtain ⟨ψ, h⟩ := Field.exists_family inputs L σ ex.rank
  obtain ⟨ψ', h'⟩ := Field.exists_family inputs L σ ex'.rank
  have mt := (Field.matching_iff st_galois t c h).2 sat
  have s := symmetric t fe.factors.1
  have s' := symmetric (ρ := dual ρ) t fe.factors_dual.1
  have key (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ρ₁) (geo₁ : Geometric ρ₁) (q : IsCompanion ι ρ ι₁ ρ₁) : Belongs rec ι₁ ρ₁ ⟨w, ψ, D, D', m, Λ, Λ'⟩ := by
    have g₁ := (Field.geometric_iff st_galois t c).1 geo₁
    obtain ⟨g₁', -, -, ⟨A₁, ex₁, ex₁', sat₁, -⟩, -⟩ := functionalEquation.2.2.2.2.1 k c ℓ₁ ι₁ r _ w g₁ (((W ℓ₁ r ρ₁).2.1 ι₁ w).1 (q.isPure p))
    obtain rfl := (isobaricReciprocity.2 k c ℓ₁ ι₁).form_unique r _ _ _ ((Field.matching_iff st_galois t c h).1 (q.matching mt)) sat₁
    have side := (Field.core inputs st_galois st_factors L t c h g₁ ex₁
      ((serreFactorsAreAutomorphic k ℓ ι r _ _ _ ex _ fe.factors.1).2.2 ℓ₁ ι₁ _ ex₁) (has.2 _ fe.factors.1)).2
    have side' := (Field.core (ρ := dual ρ₁) inputs st_galois st_factors L t c h' g₁' ex₁'
      ((serreFactorsAreAutomorphic k ℓ ι r _ _ _ ex' _ fe.factors_dual.1).2.2 ℓ₁ ι₁ _ ex₁') (has'.2 _ fe.factors_dual.1)).2
    refine ⟨side, fun k₂ _ σ₂ θ₂ t₂ => ?_⟩
    obtain ⟨c₂⟩ := Etale.nonempty_equiv k₂
    obtain ⟨-, -, -, -, _, _, _, _, _, -, fe₂⟩ := functionalEquation.2.2.2.2.1 k₂ c₂ ℓ₁ ι₁ r _ w ((Field.geometric_iff st_galois t₂ c₂).1 geo₁)
      (((((st_galois F k₂ σ₂).2.2.2.2 θ₂ t₂).2.2 ℓ₁ r ρ₁).2.1 ι₁ w).1 side.geometric.2)
    obtain ⟨_, x⟩ := side.models k₂ σ₂ θ₂ t₂
    obtain ⟨_, x'⟩ := side'.models k₂ σ₂ θ₂ t₂
    obtain rfl := fe₂.factors.2 _ x.factors
    obtain rfl := fe₂.factors_dual.2 _ x'.factors
    exact ⟨fe₂.factors, fe₂.factors_dual, (isLambda_iff s).2 ((isLambda_iff s).1 fe.lambda), (isLambda_iff s').2 ((isLambda_iff s').1 fe.lambda_dual),
      fe₂.epsilon, fun z => (fe.equation z).trans (by rw [epsilon_eq s, epsilon_eq s])⟩
  have main := (Field.core inputs st_galois st_factors L t c h g ex fe.factors.1 (has.2 _ fe.factors.1)).1
  refine ⟨_, rfl, main, key ℓ ι ρ geo (companion_of h mt mt), fun ℓ₁ _ ι₁ => ⟨?_, key ℓ₁ ι₁⟩⟩
  obtain ⟨ρ₁, x, y, z⟩ := (modelsAdic.2 a ε rec L F ℓ₁ r ι₁).galois ψ (((Field.forms inputs L σ).isobaric r ψ).2.1.2 ⟨A, h⟩) main.isobaric.2
  exact ⟨ρ₁, x, y, companion_of h mt z⟩

end MainClauses.ArithmeticGeometry.Purity
